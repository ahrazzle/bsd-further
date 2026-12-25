/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.HorizontalProof
import OAI.NumberTheory.BSD.RADCOM.Mix.Register
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Horizontal
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignAPI
public import OAI.NumberTheory.BSD.RADCOM.C15.Stage
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API

/-!
# Uniform comparison at all large second primes

Choose the horizontal pairing before the frequency. Choose the drum
after center and posts but before any n, second prime or admissible cuts.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Compare
open C14 Mix Coh Sheet Filter Translation
attribute [local instance] Coh.blFrac

variable
  {T : Tower} {W : Coh} [W.Zonal]
  {a : ℕ} {M : Mix T W a} {Ps : GoodSet} {x y z : Post a} {p p' : Nat.Primes} {C R : ℝ} {c : ℚ}
  {k : Bank W T.E} {i : Fin a}

private lemma surrogate_post (xy : x.Twin y) : ∃ z, x.Twin z ∧ y.Twin z := by
  let z : Post a := ⟨x.idx+y.idx+1, x.lane.1, x.lane.2+y.lane.2+1⟩
  refine ⟨z, ⟨?_,rfl⟩, ⟨?_,xy.axis.symm⟩⟩
  all_goals
    rw [Post.apart_iff]
    dsimp [z]
    refine ⟨by omega,fun e => ?_⟩
    replace e := congrArg Prod.snd e
    dsimp at e
    omega

omit [W.Zonal] in
private lemma ready {v : W.Place} {n : ℚ} {U}
    (h : M.Admissible v R c x n U) :
    Ready (M.wing c x n) v (1/10^13 * R * n) U :=
  ⟨h.toRegular,h.rank, h.cost.trans (le_of_eq (by ring)),h.gap⟩

variable [BackAPI] [Duo.API] [M.Energy]

private lemma side (o : k.Output M Ps C i 1 (fun _ : Fin 1 => c))
    (g : (k.packets Ps p p' 1).Good 1)
    (ax : x.lane.1 = i) {B : Box} {n : ℚ} (hn : 0 < n) (t : Thin B n) :
    Side (k.packets Ps p p' 1) C n B (M.wing c x n) := by
  have r := M.register_ray x c hn
  have a : Positive (M.host c x n) := ⟨r.bundle,r.pos⟩
  refine ⟨r, ?_, BeamAux.exists_beam o g ax hn r t⟩
  intro q h _ hh
  exact ⟨a.bred (Drum.normal q) hh, fun _ _ =>
    a.bar (Drum.normal q) hh (M.dualPacket_le ..)⟩

variable [BackLocal] [DrumAPI] [C14.PacketAPI] [OneTest] [M.Laws]

/-- Outside one finite set of primes, the same duration works for every
positive frequency in the displayed range, including both admissible cuts. -/
public theorem windowCompares [LitMult.Arithmetic] [M.Action] [M.Alignment] [M.Transfer]
    (t : Translation.At M Ps C)
    (l : Large C (1/10^13 * R)) (hp : p ∈ Ps)
    (xy : x.Twin y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 0.0001 ∧ ∀ᶠ (q : Nat.Primes) in cofinite,
      ∀ n : ℕ, 0 < n → 9001 * (1/10^13 * R) * ((n : ℚ) : ℝ) ≤ ρ * logPrime q →
      ∀ X Y : W.G.Back.Cut,
        M.Admissible (W.place p) R c x n X →
        M.Admissible (W.place p) R c y (q.val * (n : ℚ)) Y →
        ∀ d, M.Hit c x y n q (ρ * logPrime q) X Y d := by
  obtain ⟨z,xz,yz⟩ := surrogate_post xy
  obtain ⟨k,o⟩ := t x.lane.1 (d := 1) (w := 1) zero_lt_one zero_lt_one (fun _ => c)
  obtain ⟨p',hp',ne⟩ := Ps.exists_mem_ne p
  have g := C14.PacketAPI.good o.toVertical zero_lt_one hp hp' ne.symm
  rw [Rat.cast_one] at g
  obtain ⟨K⟩ := criterion l g
  obtain ⟨ρ, rp, rs, pairs⟩ := l.uniformPair g.drum (show (0 : ℝ) < 1 by norm_num)
  refine ⟨ρ, rp, rs, ?_⟩
  filter_upwards [Ps.eventually_mem, commonPairing T.E] with q hq hpair n hn hwindow U U' xadm yadm d
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨B, tb, link⟩ := pairs ((n : ℚ) : ℝ) (by exact_mod_cast hn : (1 : ℝ) ≤ ((n : ℚ) : ℝ))
  have sm := K.inWindow g l tb rp q hwindow
  obtain ⟨good, R', r, high, low⟩ := hpair
  have ht := horizontalAt (M := M) good high low c xy.apart xz.symm.apart yz.symm.apart
    (by exact_mod_cast hn : (1 : ℚ) ≤ n) rp rs
  obtain ⟨kle,test⟩ := ht d
  obtain ⟨A,ta,dn⟩ := link q hq
  rw [show q.val * ((n : ℚ) : ℝ) = ((q.val*n : ℚ) : ℝ) by simp] at ta
  have hqn : (0 : ℚ) < q.val*n := mul_pos (by exact_mod_cast q.prop.pos) hnq
  have xx := (x.ok_ray c hnq).ok
  have yy := (y.ok_ray c hqn).ok
  have zz := (z.ok_ray c hnq).ok
  exact second g ta tb (mul_pos rp (logPrime_pos q)) dn l K sm
    (side (x := x) o g rfl hnq tb.toThin)
    (side o g xy.axis.symm hqn ta.toThin)
    (side o g xz.axis.symm hnq tb.toThin)
    (M.apart xy.apart.fr xx yy) (M.apart xz.symm.apart.fr zz xx) (M.apart yz.symm.apart.fr zz yy)
    (ready xadm) (ready yadm) kle r test

public theorem comparison [AlignAPI] [LitMult.Arithmetic]
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) [W.RRegular Ps]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] [M.Translates Ps]
    : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ p ∈ Ps, ∀ (c : ℚ) {l h : Post a},
      l.Twin h → M.Comparable (W.place p) R c l h := by
  obtain ⟨C, one, t⟩ := M.translation Ps
  refine ⟨10 ^ 93 * C, ?_⟩
  intro R hR p hp c x y xy
  have l : Large C (1/10^13 * R) := ⟨one, by linear_combination (1/10^13) * hR⟩
  obtain ⟨ρ, rp, rs, h⟩ := windowCompares (M := M) (c := c) (R := R) t l hp xy
  intro n hn
  refine ⟨ρ, rp, rs, ?_⟩
  filter_upwards [h, (tendsto_logPrime.const_mul_atTop rp).eventually
    (eventually_ge_atTop (9001 * (1/10^13 * R) * ((n : ℚ) : ℝ)))] with q hh hq
  exact hh n hn hq

end OAI.NumberTheory.BSD.RADCOM.Compare
