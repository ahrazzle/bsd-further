#!/usr/bin/env python3
"""Find declarations that the weak BSD theorem never uses, and optionally delete them.

    lake build OAI.NumberTheory.BSD.WeakBSD
    lake env lean --run tools/Reach.lean OAI.NumberTheory.BSD.WeakBSD reach.txt
    python3 tools/prune.py reach.txt [--keep KEEP] [--apply]

reach.txt lists every kernel constant of every project module, the project constants that its
type and value mention, and the source range of each declaration.  The script also reads the
.ilean files of the same build.  They record each place where the source names a constant, and
the declaration that place lies in.

A declaration is kept when the theorem reaches it through either kind of edge.  It is also kept
when something this script does not follow could need it: notation, a metaprogram, a command
outside any declaration, a name written as a quoted name or a string, the check scripts.  An
instance, or a lemma that an attribute hands to a tactic, is kept once every project constant
in its conclusion is kept (for a rewrite rule, in its left side), because only then can
elaboration meet a goal it applies to.  Everything else is unused.  An `example` is never part
of the proof, and nothing records which lemmas its tactics found, so every example goes too.

Without --apply the script only prints counts and writes the unused declarations to
reach.txt.unused.  With --apply it deletes them, removes the files left without declarations,
and gives the public imports of a removed file to the files that imported it.

The result is a claim about source text.  Only a complete rebuild checks it.  If the rebuild
fails, restore the sources, list the declarations it missed in KEEP and apply again.

To rehearse on part of the project, dump the closure of any built module and pass
--test-roots FILE, where FILE lists modules whose declarations all count as used.
"""
import collections, json, os, re, subprocess, sys

ROOT_THM = 'WeierstrassCurve.Affine.Rat.weakBSD'
ROOT_MOD = 'OAI.NumberTheory.BSD.WeakBSD'
# tools/check_join.sh reads Part24 and Service one declaration at a time, and
# scripts/check-endpoint.sh rewrites the file of the theorem.  Their declarations stay.
FROZEN = {ROOT_MOD, 'OAI.NumberTheory.BSD.RADCOM.Join.Part24',
          'OAI.NumberTheory.BSD.RADCOM.C02.TPM.Service'}
NOTICE = '/- Modified by the bsd-further project from OpenAI Math, result 386. -/\n'
BASELINE = '8ba50cc1611ea809033a20e2b382a9972ad6be52'
QUOTED_ANYWHERE = os.environ.get('PRUNE_QUOTED_ANYWHERE') == '1'
LIB = os.environ.get('PRUNE_LIB', '.lake/build/lib/lean')

DELETABLE = {'theorem', 'lemma', 'def', 'abbrev', 'structure', 'inductive', 'class', 'instance'}
TYPE_KINDS = {'structure', 'inductive', 'class'}
MODIFIERS = {'private', 'protected', 'public', 'noncomputable', 'unsafe', 'partial', 'nonrec', 'meta'}
# Commands whose text Lean elaborates when it reads them.  Elsewhere a name can sit in syntax
# that is only elaborated where a macro or notation is used.
ELABORATED = DELETABLE | {'elab', 'elab_rules', 'initialize', 'builtin_initialize', 'opaque', 'alias'}
# Attributes that only matter where the declaration is named or applied.  A lemma that `simp`,
# `gcongr`, `fun_prop`, `rfl`, `symm` or `trans` applies stays in the proof term.
SAFE_ATTRS = {'expose', 'no_expose', 'inline', 'noinline', 'reducible', 'semireducible',
              'irreducible', 'instance_reducible', 'implicit_reducible', 'deprecated',
              'elab_as_elim', 'gcongr', 'fun_prop', 'symm', 'refl', 'trans', 'simp', 'specialize',
              'coe'}
# Attributes that put the declaration in a table a tactic searches by the shape of the goal:
# simp sets, extensionality, casts, eliminators, and the rule tables of this project's tactics.
# A `simp` lemma is treated this way only when it is proved by reflexivity, because `dsimp`
# uses such a lemma without leaving its name in the proof.
COND_ATTRS = {'instance', 'ext', 'norm_cast', 'push_cast', 'congr', 'cases_eliminator',
              'induction_eliminator', 'match_pattern',
              'internal', 'internal_eq', 'legal', 'wt', 'wt_fwd', 'wt_comp', 'trop_trigger',
              'trop_unfold', 'trop_nat_chain', 'trop_order_unfold', 'wire_rule', 'rich',
              'rich_side', 'rich_unfold', 'rich_reduce', 'rich_pull', 'rich_pred', 'rich_legal',
              'oom_inline', 'oom_hint', 'cash_rule', 'lcash_rule', 'slot_simp', 'brief',
              'mist_rule', 'money_unfold', 'money_add', 'avg_pull', 'labEval', 'g_pull',
              'whisk_ops', 'relay', 'hx_mem', 'chase_on', 'chase_iff', 'layer_val',
              'layer_integral', 'lane_reduce', 'hblock_proj', 'hblock_expand', 'expand_bichar',
              'xderive', 'xderive_first'}
PREFIX_KW = ('set_option', 'open', 'omit', 'include', 'variable', 'unseal', 'seal', 'universe')
META_RE = re.compile(r'^\s*(?:public\s+)?(?:meta\s+import\b|meta\s+section\b|meta\s+def\b|import\s+Lean\b|'
                     r'open\s+Lean\b|syntax\b|macro\b|macro_rules\b|elab\b|elab_rules\b|initialize\b|'
                     r'declare_\w+|register_\w+|run_cmd\b|run_meta\b)', re.M)
IDENT_RE = re.compile(r"[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'!?\u00a0-\uffff]*")
CHAIN_RE = re.compile(r"[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'!?\u00a0-\uffff]*"
                      r"(?:\.[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'!?\u00a0-\uffff]*)*")
IMPORT_RE = re.compile(r'^((?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?)([A-Za-z0-9_.]+)\s*$')
OPEN_RE = re.compile(r'\b(?:open|export)\s+(?:scoped\s+)?((?:[A-Za-z_][\w\']*(?:\.[A-Za-z_][\w\']*)*[ \t]*)+)')
NS_RE = re.compile(r'^\s*namespace\s+([A-Za-z_][\w\'.]*)', re.M)
GAP_RE = re.compile(r'(?:@\[expose\]\s+)?(?:public\s+|private\s+)?(?:noncomputable\s+)?(?:meta\s+)?'
                    r'(module|import|namespace|section|end|variable|universe|set_option|open|export|'
                    r'omit|include|suppress_compilation|mutual)\b')
# a binder with a default tactic, `(h : P := by tac)`: the tactic runs where the lemma is used
AUTO_RE = re.compile(r"\([A-Za-z_][\w' ]*:[^()]*(?:\([^()]*\)[^()]*)*:=\s*by\s([^()]*)\)")
EXAMPLE_RE = re.compile(r'(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*example\b')
# a line that can only begin a new command
COMMAND_RE = re.compile(r'(?:@\[|/-|--|#|(?:theorem|lemma|def|abbrev|example|instance|structure|inductive|'
                        r'class|end|namespace|section|open|variable|set_option|omit|include|universe|'
                        r'private|protected|noncomputable|public|attribute|macro|macro_rules|syntax|'
                        r'notation|scoped|local|elab|elab_rules|initialize|export|mutual|unseal|seal|'
                        r'opaque|alias|suppress_compilation|infix|infixl|infixr|prefix|postfix|'
                        r'nonrec|unsafe|partial|meta|run_cmd|irreducible_def)\b)')
EMPTY_LINE_RE = re.compile(r'^(module|(public\s+)?(meta\s+)?import\b.*|namespace\b.*|end\b.*|section\b.*|'
                           r'(@\[expose\]\s+)?(public\s+)?(noncomputable\s+)?(meta\s+)?section\b.*|'
                           r'open\b.*|universe\b.*|set_option\b.*|suppress_compilation|variable\b.*|\s+.*)$')


def split_name(n):
    out, cur, q = [], '', False
    for ch in n:
        if ch == '«': q = True
        elif ch == '»': q = False
        if ch == '.' and not q:
            out.append(cur); cur = ''
        else:
            cur += ch
    out.append(cur)
    return out


def strip_comments(s):
    """Blank out comments and string literals, keeping every offset."""
    out = list(s); i = 0; n = len(s); depth = 0
    while i < n:
        if s.startswith('/-', i):
            depth += 1; out[i] = out[i + 1] = ' '; i += 2; continue
        if depth and s.startswith('-/', i):
            depth -= 1; out[i] = out[i + 1] = ' '; i += 2; continue
        if depth:
            if s[i] != '\n': out[i] = ' '
            i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i)
            if j < 0: j = n
            for k in range(i, j): out[k] = ' '
            i = j; continue
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            for k in range(i + 1, min(j, n)):
                if out[k] != '\n': out[k] = ' '
            i = j + 1; continue
        i += 1
    return ''.join(out)


class Module:
    pass


def header_imports(src):
    """The import lines of a file: (line number, prefix, module)."""
    out = []
    depth = 0
    for i, line in enumerate(src.split('\n')):
        s = line.strip()
        if depth:
            if '-/' in s: depth = 0
            continue
        if s.startswith('/-'):
            if '-/' not in s: depth = 1
            continue
        if not s or s.startswith('--') or s == 'module': continue
        m = IMPORT_RE.match(s)
        if not m: break
        out.append((i, re.sub(r'\s+', ' ', m.group(1)), m.group(2)))
    return out


def hidden_names(text, raw):
    """Text of syntax quotations, quoted names and string literals: names Lean does not resolve
    where they are written.  `text` has comments and strings blanked, `raw` is the source."""
    out = []
    for mm in re.finditer(r'`\(|(?<![A-Za-z0-9_])[qQ]\(', text):
        i = mm.end(); depth = 1
        while i < len(text) and depth:
            if text[i] in '([{': depth += 1
            elif text[i] in ')]}': depth -= 1
            i += 1
        out.append(text[mm.end():i])
    lits = re.findall(r"`+[A-Za-z_«][\w.'»!?]*", text)
    # A name with one backquote is unchecked: a tactic can complete it later, anywhere.
    # So can a name written as a string.  Lean resolves a name with two backquotes at once.
    late = [w for w in lits if not w.startswith('``')] + \
        [w for w in re.findall(r'"((?:[^"\\\n]|\\.)*)"', raw) if re.fullmatch(r"[\w.'!?]+", w)]
    return ' '.join(out), ' '.join(w for w in lits if w.startswith('``')), ' '.join(late)


def prefix_start(m, l0):
    """Line where the command starting on line l0 begins, counting `open X in` style prefixes."""
    k = l0
    while k > 0 and m.lines[k - 1].strip():
        j = k - 1
        while j >= 0 and m.lines[j].strip() and not m.lines[j].startswith(PREFIX_KW):
            j -= 1
        if j < 0 or not m.lines[j].startswith(PREFIX_KW): break
        if not re.search(r'\bin$', strip_comments('\n'.join(m.lines[j:k])).rstrip()): break
        k = j
    return k


def find_examples(m, a, b):
    """Examples in the text between two declarations, as [first line, line after the last)."""
    tl = m.tlines
    l = m.src.count('\n', 0, a)
    if a > m.line_off[l]: l += 1
    stop = m.src.count('\n', 0, b)
    if stop < len(m.lines) and b >= len(m.src): stop = len(m.lines)
    out = []
    while l < stop:
        if not EXAMPLE_RE.match(tl[l]):
            l += 1; continue
        e = l + 1
        while e < stop and (not tl[e].strip() or tl[e][0].isspace()): e += 1
        if e < stop and not COMMAND_RE.match(m.lines[e]):
            l = e; continue                    # cannot tell where it ends: leave it alone
        while not m.lines[e - 1].strip(): e -= 1
        s0 = prefix_start(m, l)
        k = s0                                  # a doc comment directly above belongs to it
        while k > 0 and m.lines[k - 1].strip() and not tl[k - 1].strip():
            k -= 1
            if m.lines[k].lstrip().startswith('/--'): s0 = k; break
        if s0 == 0 or not re.search(r'(^|\s)in$', '\n'.join(tl[:s0]).rstrip()):
            out.append((s0, e))
        l = e
    return out


def main():
    dump = sys.argv[1]
    apply = '--apply' in sys.argv
    mods = {}; consts = {}; refs = {}; trefs = {}; ranges = {}; name2id = {}; rfl = set()
    cur = None; cid = None
    with open(dump, encoding='utf-8') as f:
        for line in f:
            t = line[0]
            if t == 'C':
                _, i, kind, name = line.rstrip('\n').split(' ', 3)
                cid = int(i)
                if kind.endswith('!'): rfl.add(cid); kind = kind[:-1]
                consts[cid] = (name, kind, cur.name); cur.consts.append(cid); name2id[name] = cid
            elif t == 'R':
                refs[cid] = [int(x) for x in line.split()[1:]]
            elif t == 'T':
                trefs[cid] = [int(x) for x in line.split()[1:]]
            elif t == 'D':
                p = line.split(); ranges[int(p[1])] = tuple(int(x) for x in p[2:6])
            elif t == 'M':
                cur = Module(); cur.name = line.split()[1]; cur.consts = []
                cur.path = cur.name.replace('.', '/') + '.lean'
                mods[cur.name] = cur
    print(f'{len(mods)} modules, {len(consts)} constants, {len(ranges)} declaration ranges')
    test_roots = None
    if '--test-roots' in sys.argv:      # rehearsal on a partial build
        test_roots = set(open(sys.argv[sys.argv.index('--test-roots') + 1]).read().split())

    # ---- declarations ---------------------------------------------------------------------
    unit_of = {}; units = {}
    for m in mods.values():
        m.src = open(m.path, encoding='utf-8').read()
        m.lines = m.src.split('\n')
        off = 0; m.line_off = []
        for ln in m.lines:
            m.line_off.append(off); off += len(ln) + 1
        m.text = strip_comments(m.src)
        m.tlines = m.text.split('\n')
        m.examples = []
        m.meta = bool(META_RE.search(m.text))
        rs = collections.defaultdict(list)
        for c in m.consts:
            if c in ranges:
                l1, c1, l2, c2 = ranges[c]
                rs[(m.line_off[l1 - 1] + c1, m.line_off[l2 - 1] + c2)].append(c)
        tops = []
        for (a, b) in sorted(rs, key=lambda r: (r[0], -r[1])):
            if tops and a < units[tops[-1]]['b']:
                key = tops[-1]
                units[key]['b'] = max(units[key]['b'], b)
            else:
                key = (m.name, a); tops.append(key)
                units[key] = dict(mod=m.name, a=a, b=b, consts=[], root=None, cond=None,
                                  main=min(rs[(a, b)], key=lambda c: len(consts[c][0])))
            for c in rs[(a, b)]:
                unit_of[c] = key; units[key]['consts'].append(c)
        m.units = tops
        ranged = {consts[c][0]: c for c in m.consts if c in ranges}
        for c in m.consts:
            if c in unit_of: continue
            parts = split_name(consts[c][0])
            while len(parts) > 1:
                parts.pop()
                p = '.'.join(parts)
                if p in ranged:
                    unit_of[c] = unit_of[ranged[p]]; units[unit_of[c]]['consts'].append(c); break

    special = set()
    for m in mods.values():
        for _, pre, dep in header_imports(m.src):
            if 'meta' in pre or ' all' in pre: special.add(dep)
    for i, m in enumerate(mods.values()):       # the dump lists imports first
        m.index = i
        m.sees = 1 << i
        for _, _, dep in header_imports(m.src):
            if dep in mods: m.sees |= mods[dep].sees
    everywhere = (1 << len(mods)) - 1
    by_last = collections.defaultdict(list)     # last name component -> declarations
    defined = collections.defaultdict(int)      # last name component -> files declaring it
    for c in ranges:
        if c not in unit_of: continue
        comps = tuple(x.strip('«»') for x in split_name(consts[c][0]))
        i = mods[consts[c][2]].index
        by_last[comps[-1]].append((comps, unit_of[c], i))
        defined[comps[-1]] |= 1 << i
    # Names found in text that Lean does not elaborate where it stands, by last component.
    # A written name `A.b` can only mean a declaration whose name ends in `A.b`, in the same
    # file or in one of its imports.  Inside syntax `x.b` may be field notation, so there each
    # component counts on its own.
    # The .ilean files: where the source names each constant.  Names of library constants
    # are collected too, so that `map` in a macro is not taken for a later project lemma.
    library = set()
    for m in mods.values():
        m.uses = []
        d = json.load(open(os.path.join(LIB, m.name.replace('.', '/') + '.ilean'), encoding='utf-8'))
        for k, v in d['references'].items():
            kk = json.loads(k)
            if 'c' not in kk: continue
            t = name2id.get(kk['c']['n'])
            if t is None: library.add(split_name(kk['c']['n'])[-1].strip('«»'))
            else: m.uses.append((t, v.get('usages', [])))
    loose = collections.defaultdict(dict)

    def note(ch, sees, why):
        e = loose[ch[-1]].setdefault(ch, [0, why])
        e[0] |= sees

    def add_loose(text, sees, why):
        # Unelaborated syntax is resolved where it is used.  A name that neither a visible
        # file nor the library declares can only be meant for a declaration that comes later.
        for w in IDENT_RE.findall(text):
            note((w,), sees if defined.get(w, 0) & sees or w in library else everywhere, why)

    def add_chains(text, sees, why):
        for w in CHAIN_RE.findall(text): note(tuple(w.split('.')), sees, why)

    def loose_reason(name, index):
        comps = [x.strip('«»') for x in split_name(name)]
        for ch, (sees, why) in loose.get(comps[-1], {}).items():
            if sees >> index & 1 and tuple(comps[-len(ch):]) == ch: return why

    def add_gap(m, a, b):
        # Text between declarations.  Commands that elaborate their identifiers at once leave
        # them in the .ilean file, and names of namespaces, sections and bound variables are
        # not references, so only the remaining commands are scanned for names.
        text = m.text[a:b]
        if m.name not in FROZEN:
            for (s0, e) in find_examples(m, a, b):
                m.examples.append((s0, e))
                x, y = max(a, m.line_off[s0]), min(b, m.line_off[e] if e < len(m.lines) else len(m.src))
                text = text[:x - a] + re.sub(r'[^\n]', ' ', text[x - a:y - a]) + text[y - a:]
        skip = False
        for line in text.split('\n'):
            if not line.strip(): continue
            if line[0].isspace():
                if not skip: add_loose(line, m.sees, 'continuation line')
                continue
            skip = bool(GAP_RE.match(line))
            if re.match(r'(local\s+|scoped\s+)?attribute\b', line):
                skip = True; add_chains(line, m.sees, 'attribute')   # arguments are plain names
            if not skip: add_loose(line, m.sees, (IDENT_RE.findall(line) or ['?'])[0])

    for d in ('checks', 'tools', 'scripts'):
        for fn in sorted(os.listdir(d)):
            if fn in ('prune.py', 'Reach.lean') or not os.path.isfile(os.path.join(d, fn)): continue
            text = open(os.path.join(d, fn), encoding='utf-8').read()
            if fn.endswith(('.lean', '.lean.in')):
                if re.search(r'^import OAI\b', text, re.M):
                    add_loose(strip_comments(text), everywhere, 'check scripts')
            else:               # a shell script names a declaration only with its namespace
                for chain in re.findall(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)+", text):
                    add_chains(chain, everywhere, 'check scripts')
    attr_args = collections.defaultdict(set)
    for m in mods.values():
        has_mutual = bool(re.search(r'^\s*mutual\b', m.text, re.M))
        prev = 0
        for key in m.units:
            u = units[key]
            add_gap(m, prev, u['a']); prev = u['b']
            head = m.text[u['a']:u['b']]
            i = 0; attrs = set(); kw = None
            while True:
                while i < len(head) and head[i].isspace(): i += 1
                if head.startswith('@[', i):
                    j = i; depth = 0
                    while j < len(head):
                        if head[j] == '[': depth += 1
                        elif head[j] == ']':
                            depth -= 1
                            if depth == 0: break
                        j += 1
                    for part in re.split(r',(?![^()\[\]]*[)\]])', head[i + 2:j]):
                        ws = [w for w in CHAIN_RE.findall(part) if w not in ('local', 'scoped')]
                        attrs.add(ws[0].split('.')[0] if ws else '?')
                        attr_args[key].update(tuple(w.split('.')) for w in ws[1:])
                    i = j + 1; continue
                mm = IDENT_RE.match(head, i)
                if not mm: break
                if mm.group(0) in MODIFIERS: i = mm.end(); continue
                kw = mm.group(0); break
            u['kw'] = kw; u['attrs'] = attrs
            quoted, literals, late = hidden_names(head, m.src[u['a']:u['b']])
            quoted += ' ' + ' '.join(mm.group(1) for mm in AUTO_RE.finditer(head))
            add_loose(quoted, everywhere if QUOTED_ANYWHERE else m.sees, 'quoted in a ' + str(kw))
            add_chains(literals, m.sees, 'quoted in a ' + str(kw))
            add_chains(late, everywhere, 'unchecked name in a ' + str(kw))
            if kw not in ELABORATED: add_loose(head, m.sees, 'in a ' + str(kw))
            other = attrs - SAFE_ATTRS - COND_ATTRS
            cond = attrs & COND_ATTRS
            if m.name in FROZEN: u['root'] = 'frozen file'
            elif m.meta or m.name in special: u['root'] = 'metaprogram file'
            elif test_roots is not None and m.name in test_roots: u['root'] = 'test root'
            elif kw not in DELETABLE: u['root'] = 'kind ' + str(kw)
            elif other: u['root'] = 'attribute ' + sorted(other)[0]
            elif has_mutual: u['root'] = 'file has a mutual block'
            elif kw == 'instance': u['cond'] = 'instance'
            elif kw in TYPE_KINDS: pass     # such attributes act only where the type is named
            elif cond: u['cond'] = 'attribute ' + sorted(cond)[0]
            elif 'simp' in attrs and any(c in rfl for c in u['consts'] if c in ranges):
                u['cond'] = 'simp lemma by reflexivity'
            l0 = m.src.count('\n', 0, u['a'])
            u['del_a'] = u['a']
            if m.src[m.line_off[l0]:u['a']].strip():
                u['root'] = u['root'] or 'text before it on the line'
            else:
                u['del_a'] = m.line_off[prefix_start(m, l0)]
                if re.search(r'(^|\s)in$', m.text[:u['del_a']].rstrip()):
                    u['root'] = u['root'] or 'unrecognised prefix'
            eol = m.src.find('\n', u['b'])
            rest = m.src[u['b']:eol if eol >= 0 else len(m.src)].strip()
            if rest and not rest.startswith('--'):
                u['root'] = u['root'] or 'text after it on the line'
        add_gap(m, prev, len(m.text))

    # ---- edges ----------------------------------------------------------------------------
    def node(c): return unit_of.get(c, ('const', c))
    edges = collections.defaultdict(set)
    for c, rs in refs.items():
        a = node(c)
        for r in rs:
            b = node(r)
            if a != b: edges[a].add(b)
    # An attribute can name a constant in its argument, as in `@[trop_trigger price]`.
    for key, chains in attr_args.items():
        sees = mods[units[key]['mod']].sees
        for ch in chains:
            for comps, target, i in by_last.get(ch[-1], ()):
                if sees >> i & 1 and comps[-len(ch):] == ch and target != key:
                    edges[key].add(target)
    roots = {}
    for m in mods.values():
        for t, usages in m.uses:
            tn = node(t)
            for us in usages:
                if any(s0 <= us[0] < e for s0, e in m.examples): continue
                par = name2id.get(us[4]) if len(us) > 4 else None
                if par is None: roots.setdefault(tn, 'named outside a declaration')
                elif node(par) != tn: edges[node(par)].add(tn)
    for key, u in units.items():
        if u['root']: roots[key] = u['root']; continue
        for c in u['consts']:
            why = loose_reason(consts[c][0], mods[u['mod']].index) if c in ranges else None
            if why:
                roots[key] = 'name appears outside declarations: ' + why; break
    if test_roots is None:
        roots[node(name2id[ROOT_THM])] = 'the theorem'
    # Declarations that a rebuild showed to be needed in a way this script cannot see.
    # KEEP lists one declaration name per line.  A line `implicit MODULE` keeps every instance
    # and every declaration with an attribute among the imports of MODULE.
    if '--keep' in sys.argv:
        for line in open(sys.argv[sys.argv.index('--keep') + 1], encoding='utf-8'):
            w = line.split('#')[0].split()
            if not w: continue
            if w[0] == 'implicit':
                seen = set(); stack = [w[1]]
                while stack:
                    n = stack.pop()
                    if n in seen or n not in mods: continue
                    seen.add(n); stack.extend(dep for _, _, dep in header_imports(mods[n].src))
                for key, u in units.items():
                    if u['mod'] in seen and (u['attrs'] or u['kw'] == 'instance'):
                        roots.setdefault(key, 'kept by hand')
            else:
                roots.setdefault(node(name2id[w[0]]), 'kept by hand')
    # what the statement of a conditionally kept declaration mentions
    sig = {}
    for key, u in units.items():
        if u['cond'] and key not in roots:
            sig[key] = {node(t) for t in trefs.get(u['main'], ())} - {key}

    def compute_live():
        live = set(); stack = list(roots); pending = dict(sig); woke = {}
        while True:
            while stack:
                x = stack.pop()
                if x in live: continue
                live.add(x); stack.extend(edges.get(x, ()))
            ready = [k for k, s in pending.items() if k in live or s <= live]
            if not ready: return live, woke
            for k in ready:
                del pending[k]
                if k not in live: woke[k] = units[k]['cond']; stack.append(k)

    # ---- namespaces that `open` still needs ----------------------------------------------
    # `open A.B` needs some declaration or `namespace` command for A.B in a file the opener
    # can see.  Names are compared by their last components, as Lean resolves them relative to
    # the enclosing namespaces.
    opened = set()
    for m in mods.values():
        m.opens = set()
        for mm in OPEN_RE.finditer(m.text):
            for w in mm.group(1).split():
                if w not in ('in', 'hiding', 'renaming'): m.opens.add(tuple(w.split('.')))
        opened |= m.opens
    maxlen = max((len(o) for o in opened), default=0)

    def provided(comps):
        got = set()
        for k in range(1, len(comps)):
            for L in range(1, min(maxlen, k) + 1):
                t = tuple(comps[k - L:k])
                if t in opened: got.add(t)
        return got

    prov = {}                                    # constant -> opened namespaces it provides
    for c in consts:
        g = provided([x.strip('«»') for x in split_name(consts[c][0])])
        if g: prov[c] = g
    ns_cmd = collections.defaultdict(int)        # namespace commands, by file
    for m in mods.values():
        for mm in NS_RE.finditer(m.text):
            ns = mm.group(1).split('.')
            for L in range(1, min(maxlen, len(ns)) + 1):
                if tuple(ns[-L:]) in opened: ns_cmd[tuple(ns[-L:])] |= 1 << m.index
    before = collections.defaultdict(int, ns_cmd)
    for c, g in prov.items():
        for t in g: before[t] |= 1 << mods[consts[c][2]].index
    while True:
        live, woke = compute_live()
        dead = [k for k in units if k not in live]
        deadset = set(dead)
        after = collections.defaultdict(int)
        for m in mods.values():
            if m.units and all(k in deadset for k in m.units): continue
            for t, mask in ns_cmd.items():
                if mask >> m.index & 1: after[t] |= 1 << m.index
        for c, g in prov.items():
            if unit_of.get(c) not in deadset:
                for t in g: after[t] |= 1 << mods[consts[c][2]].index
        n = 0
        for m in mods.values():
            for t in m.opens:
                if m.sees & before[t] and not m.sees & after[t]:
                    for k in dead:
                        if k not in roots and m.sees >> mods[units[k]['mod']].index & 1 and \
                                any(t in prov.get(c, ()) for c in units[k]['consts']):
                            roots[k] = 'keeps an opened namespace'; n += 1
        if not n: break
        print(f'kept {n} declarations so that opened namespaces still exist')

    klive = set(); stack = [name2id[ROOT_THM]] if test_roots is None else \
        [c for c in consts if consts[c][2] in test_roots]
    while stack:
        x = stack.pop()
        if x in klive: continue
        klive.add(x); stack.extend(refs.get(x, ()))
    kdead = [k for k in units if not any(c in klive for c in units[k]['consts'])]
    reasons = collections.Counter()
    for k in kdead:
        if k in deadset: reasons['deleted'] += 1
        elif k in roots: reasons[roots[k]] += 1
        elif k in woke: reasons[woke[k] + ', and its statement is in use'] += 1
        else: reasons['used by a kept declaration'] += 1
    print(f'{len(units)} declarations; the kernel term of the theorem reaches {len(units) - len(kdead)}')
    print(f'{len(kdead)} are outside it:')
    for r, n in reasons.most_common(): print(f'  {n:7d}  {r}')
    print('to delete by kind:', dict(collections.Counter(units[k]['kw'] for k in dead)))
    print(sum(len(m.examples) for m in mods.values()), 'examples to delete')
    nolive = [m for m in mods if not any(c in klive for c in mods[m].consts)]
    print(f'{len(nolive)} modules hold no constant the theorem reaches')

    with open(dump + '.unused', 'w', encoding='utf-8') as f:
        for k in sorted(dead):
            u = units[k]
            f.write(u['mod'] + '\t' + ' '.join(consts[c][0] for c in u['consts'] if c in ranges) + '\n')
    if not apply: return

    # ---- delete ---------------------------------------------------------------------------
    per = collections.defaultdict(list)
    for k in dead: per[units[k]['mod']].append(units[k])
    for m in mods.values():
        for (s0, e) in m.examples:
            last = m.line_off[e - 1] + len(m.lines[e - 1])
            per[m.name].append(dict(a=m.line_off[s0], del_a=m.line_off[s0], b=last - 1))
    new_src = {}
    for name, us in per.items():
        s = mods[name].src
        for u in sorted(us, key=lambda u: -u['a']):
            p = u['del_a']; e = s.find('\n', u['b'])
            e = len(s) if e < 0 else e + 1
            s = s[:p] + s[e:]
            while s.startswith('\n', p) and (p == 0 or s.endswith('\n\n', 0, p)):
                s = s[:p] + s[p + 1:]
        new_src[name] = s

    def cur_src(n): return new_src.get(n, mods[n].src)

    def is_empty(n):
        for line in strip_comments(cur_src(n)).split('\n'):
            if line.strip() and not EMPTY_LINE_RE.match(line): return False
        return True

    check_imports = set()
    for d in ('checks', 'tools', 'scripts'):
        for fn in os.listdir(d):
            if fn in ('prune.py', 'Reach.lean') or not os.path.isfile(os.path.join(d, fn)): continue
            for w in re.findall(r'OAI(?:\.[A-Za-z0-9_]+)+', open(os.path.join(d, fn), encoding='utf-8').read()):
                if w in mods: check_imports.add(w)
    start = [ROOT_MOD] if test_roots is None else sorted(test_roots)
    empty = {n for n, m in mods.items()
             if n not in FROZEN and n not in check_imports and n not in special and not m.meta
             and n not in start and all(k in deadset for k in m.units) and is_empty(n)}
    orig_deps = {n: [dep for _, _, dep in header_imports(m.src) if dep in mods] for n, m in mods.items()}

    def survivors():
        # modules still imported, directly or through public imports of emptied files
        seen = set(); stack = list(start)
        while stack:
            n = stack.pop()
            if n in seen: continue
            seen.add(n)
            for _, pre, dep in header_imports(cur_src(n)):
                if dep not in mods: continue
                if n in empty and 'public' not in pre: continue
                stack.append(dep)
        return seen - empty

    # a file the check scripts import must stay imported by the theorem
    while True:
        lost = sorted(check_imports - survivors())
        if not lost: break
        parent = {s0: None for s0 in start}; queue = list(start)
        while queue:
            n = queue.pop(0)
            for dep in orig_deps[n]:
                if dep not in parent: parent[dep] = n; queue.append(dep)
        n = lost[0]
        while n is not None:
            empty.discard(n); n = parent[n]

    # give each importer the public imports of an emptied file
    public = {}
    def public_imports(n):
        if n in public: return public[n]
        out = []
        for _, pre, dep in header_imports(cur_src(n)):
            if 'public' not in pre: continue
            if dep in empty: out.extend(public_imports(dep))
            else: out.append((pre.replace('public ', ''), dep))
        public[n] = out
        return out
    for n in mods:
        if n in empty: continue
        s = cur_src(n); lines = s.split('\n'); imps = header_imports(s)
        if not any(dep in empty for _, _, dep in imps): continue
        have = {dep: pre for _, pre, dep in imps if dep not in empty}
        for i, pre, dep in reversed(imps):
            if dep not in empty: continue
            add = []
            for p2, d2 in public_imports(dep):
                newpre = ('public ' if 'public' in pre else '') + ('meta ' if 'meta' in pre or 'meta' in p2 else '') + 'import '
                if d2 == n: continue
                if d2 in have and ('public' in have[d2] or 'public' not in newpre): continue
                have[d2] = newpre; add.append(newpre + d2)
            lines[i:i + 1] = add
        # drop a private import that a public import of the same module now repeats
        final = {}
        for i, pre, dep in header_imports('\n'.join(lines)):
            final.setdefault(dep, []).append((i, pre))
        drop = set()
        for dep, lst in final.items():
            if len(lst) > 1:
                keep = next((i for i, pre in lst if 'public' in pre), lst[0][0])
                drop.update(i for i, _ in lst if i != keep)
        new_src[n] = '\n'.join(l for i, l in enumerate(lines) if i not in drop)
    # files no longer imported by the theorem
    reach = set(); stack = list(start)
    while stack:
        n = stack.pop()
        if n in reach or n in empty: continue
        reach.add(n)
        stack.extend(dep for _, _, dep in header_imports(cur_src(n)) if dep in mods)
    removed = [n for n in mods if n not in reach]
    assert not (check_imports & set(removed))
    ls = subprocess.run(['git', 'ls-tree', '-r', '--name-only', BASELINE, '--', 'OAI'],
                        capture_output=True, text=True)
    if ls.returncode:
        raise SystemExit(f'the first commit {BASELINE} is not in this clone; fetch it and run again')
    in_base = set(ls.stdout.split('\n'))
    for n in removed: os.remove(mods[n].path)
    changed = 0
    for n, s in new_src.items():
        if n in removed or s == mods[n].src: continue
        if mods[n].path in in_base and 'Modified by the bsd-further project' not in s[:400]: s = NOTICE + s
        open(mods[n].path, 'w', encoding='utf-8').write(s); changed += 1
    print(f'deleted {len(dead)} declarations in {len(per)} files; removed {len(removed)} files '
          f'({len(empty)} left without declarations); rewrote {changed} files')
    gone = {mods[n].path for n in removed}
    for doc in ('README.md', 'STATUS.md', 'CONTRIBUTING.md'):
        for w in sorted(set(re.findall(r'OAI/[\w/]+\.lean', open(doc, encoding='utf-8').read())) & gone):
            print(f'{doc} links to removed file {w}')


if __name__ == '__main__':
    main()
