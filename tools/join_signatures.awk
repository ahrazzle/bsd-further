# Read the fixed, generated Join grammar. Model each interface by a distinct
# proposition, with the original universe arity and ordered argument types.
# The bodies are trivial. This fixture tests wiring only and never enters the build.
BEGIN { RS=""; FS="\n"; print "module\npublic section" }

function base(s) { sub(/[.]\{.*/, "", s); return s }
function levels(s) { if (s !~ /[.]\{/) return ""; sub(/^.*[.]\{/, "", s); sub(/\}$/, "", s); return s }

function instantiate(ref,   name,t,n,i,v) {
  name=base(ref)
  if (!(name in type)) { print "unknown reference " ref > "/dev/stderr"; exit 1 }
  t=type[name]
  n=split(levels(ref),v,", ")
  gsub(/jv/,"LV",t)
  for (i=1; i<=n; i++) gsub("LV" (i-1),v[i],t)
  return t
}
$1 ~ /^public theorem / {
  name=base($1)
  sub(/^public theorem /,"",name)
  sub(/ :$/,"",name)
  c=p=inputs=binders=""
  for (i=2; i<=NF; i++) {
    r=$i
    sub(/ :=$/,"",r)
    sub(/^ +\(?@_root_[.]/,"",r)
    sub(/\)$/,"",r)
    if (i==2) { c=r; type[name]="@" c }
    else if ($(i-1) ~ / :=$/) p=r
    else if (p=="") {
      inputs=inputs " [" instantiate(r) "]"
      type[name]=type[name] " @" provider[base(r)] substr(r,length(base(r))+1)
    } else if (r ~ /[.]Join[.](RankCircuits[.]Arithmetic|Variation[.]Matcher)$/) {
      # C09 takes the arithmetic estimates explicitly, and C10 takes the matcher.
      binders=binders " (_ : " instantiate(r) ")"
    } else binders=binders " [" instantiate(r) "]"
  }
  provider[name]=base(p)
  print "class " c inputs " : Prop where"
  n=split(levels(c),vs,", ")
  lhs=rhs=""
  for (i=1; i<=n; i++) {
    lhs=lhs "∀ (_ : Sort " vs[i] "), "
    rhs=rhs "fun _ => "
  }
  print "  mark : " lhs "True"
  print "theorem " p binders " : " type[name] " := ⟨" rhs "True.intro⟩"
  count++
}
# 282 retained upstream interfaces. Arithmetic also supplies the rational zero bound.
END { if (count != 282) exit 1 }
