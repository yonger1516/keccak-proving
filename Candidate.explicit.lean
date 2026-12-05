import Init
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi

namespace B_dc6cb78059ddc1677ce5aff8694fcdc3a5ad1fedbe3620103c40cbde226d446d
namespace PerfectWidth
open Polynomial
abbrev F := ZMod 2
abbrev P := Polynomial F
abbrev V (k : ℕ) := Fin k → F

def Recovers {k : ℕ} (e : V k → P) (p : P → V k) : Prop :=
  ∀ u v, p (e u * e v) = u * v

private theorem slot : ∀ a b c d : F, b*b = a*c → c*c = b*d → b=c := by decide

private theorem injective_encoding {k : ℕ} {e : V k → P} {p : P → V k}
    (h : Recovers e p) : Function.Injective e := by
  intro u v huv
  have he : p (e u * e 1) = p (e v * e 1) := by rw [huv]
  rw [h u 1, h v 1] at he
  simpa only [mul_one] using he

/-- Four consecutive monomials cannot all be in the range of a binary product packing. -/
theorem four_powers {k : ℕ} {e : V k → P} {p : P → V k} (h : Recovers e p)
    (s : ℕ) : ¬ (∀ i : Fin 4, (X : P)^(s+i.val) ∈ Set.range e) := by
  intro hr
  obtain ⟨a, ha⟩ := hr 0
  obtain ⟨b, hb⟩ := hr 1
  obtain ⟨c, hc⟩ := hr 2
  obtain ⟨d, hd⟩ := hr 3
  change e a = X^(s+0) at ha
  change e b = X^(s+1) at hb
  change e c = X^(s+2) at hc
  change e d = X^(s+3) at hd
  have h1 : b * b = a * c := by
    rw [← h, ← h, hb, ha, hc, ← pow_add, ← pow_add]
    congr 2; omega
  have h2 : c * c = b * d := by
    rw [← h, ← h, hc, hb, hd, ← pow_add, ← pow_add]
    congr 2; omega
  have heq : b = c := funext fun i => slot (a i) (b i) (c i) (d i)
    (congrFun h1 i) (congrFun h2 i)
  have he := hb.symm.trans ((congrArg e heq).trans hc)
  have hdg := congrArg Polynomial.natDegree he
  simp only [natDegree_X_pow] at hdg
  omega

private theorem all_short {k : ℕ} {e : V k → P} (inj : Function.Injective e)
    (bound : ∀ u, (e u).degree < (k : WithBot ℕ)) (f : P) (hf : f.degree < (k : WithBot ℕ)) :
    f ∈ Set.range e := by
  let record (u : V k) (i : Fin k) := (e u).coeff i.val
  have hrec : Function.Injective record := by
    intro u v huv
    apply inj
    ext n
    by_cases hn : n < k
    · exact congrFun huv ⟨n, hn⟩
    · have hnk : k ≤ n := by omega
      rw [(Polynomial.degree_lt_iff_coeff_zero (e u) k).mp (bound u) n hnk,
        (Polynomial.degree_lt_iff_coeff_zero (e v) k).mp (bound v) n hnk]
  obtain ⟨u, hu⟩ := (Finite.surjective_of_injective hrec) (fun i => f.coeff i.val)
  refine ⟨u, ?_⟩
  ext n
  by_cases hn : n < k
  · exact congrFun hu ⟨n, hn⟩
  · have hnk : k ≤ n := by omega
    rw [(Polynomial.degree_lt_iff_coeff_zero (e u) k).mp (bound u) n hnk,
      (Polynomial.degree_lt_iff_coeff_zero f k).mp hf n hnk]

/-- The perfect-width obstruction needs only exact product recovery. -/
theorem width {k : ℕ} {e : V k → P} {p : P → V k} (h : Recovers e p)
    (bound : ∀ u, (e u).degree < (k : WithBot ℕ)) : k ≤ 3 := by
  by_contra! hlarge
  apply four_powers h 0
  intro i
  apply all_short (injective_encoding h) bound
  simp only [Nat.zero_add, degree_X_pow]
  exact_mod_cast (show i.val < k by omega)

/-- Interpolation at zero, one and infinity realizes three channels with degree below three. -/
private def coordinate (i : Fin 3) : V 3 →ₗ[F] F := LinearMap.proj i

noncomputable def enc3 : V 3 →ₗ[F] P :=
  (monomial 0 : F →ₗ[F] P).comp (coordinate 0) +
  (monomial 1 : F →ₗ[F] P).comp (coordinate 0 + coordinate 1 + coordinate 2) +
  (monomial 2 : F →ₗ[F] P).comp (coordinate 2)

private theorem enc3_apply (u : V 3) : enc3 u =
    monomial 0 (u 0) + monomial 1 (u 0 + u 1 + u 2) + monomial 2 (u 2) := by
  rfl

noncomputable def dec3 : P →ₗ[F] V 3 :=
  LinearMap.pi fun i => if i=0 then lcoeff F 0 else if i=1 then leval (1:F) else lcoeff F 4

private theorem enc3_bound (u : V 3) : (enc3 u).degree < (3 : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ 3).mpr
  intro n hn
  simp only [enc3_apply, coeff_add, coeff_monomial_apply]
  split_ifs <;> first | omega | simp_all


private theorem at_one : ∀ a b c : F, a+(a+b+c)+c = b := by decide

private theorem enc3_one (u : V 3) : (enc3 u).eval 1 = u 1 := by
  simpa [enc3_apply, eval_monomial] using at_one (u 0) (u 1) (u 2)

private theorem recovers3 : Recovers enc3 dec3 := by
  intro u v
  funext i
  fin_cases i
  · simp [dec3, enc3_apply, mul_add, add_mul, monomial_mul_monomial, coeff_monomial]
  · simp [dec3, leval_apply, eval_mul, enc3_one]
  · simp [dec3, enc3_apply, mul_add, add_mul, monomial_mul_monomial, coeff_monomial]

def AttainsThree : Prop :=
  ∃ (e : V 3 → P) (p : P → V 3), IsLinearMap F e ∧ IsLinearMap F p ∧
    Recovers e p ∧ ∀ u, (e u).degree < (3 : WithBot ℕ)

theorem result :
    (∀ (k : ℕ) (e : V k → P) (p : P → V k), Recovers e p →
      ∀ s : ℕ, ¬ (∀ i : Fin 4, (X : P)^(s+i.val) ∈ Set.range e)) ∧
    (∀ (k : ℕ) (e : V k → P) (p : P → V k), Recovers e p →
      (∀ u, (e u).degree < (k : WithBot ℕ)) → k ≤ 3) ∧ AttainsThree :=
  ⟨fun _ _ _ h s => four_powers h s, fun _ _ _ h bound => width h bound,
    enc3, dec3, enc3.isLinear, dec3.isLinear, recovers3, enc3_bound⟩

end PerfectWidth

end B_dc6cb78059ddc1677ce5aff8694fcdc3a5ad1fedbe3620103c40cbde226d446d

namespace B_b0bd905b166d281e2fa61a95773a0d5413c0e3513aabea5418a32b5e0ceca79f
namespace GapOne
open Polynomial Finset
open _root_.B_dc6cb78059ddc1677ce5aff8694fcdc3a5ad1fedbe3620103c40cbde226d446d.PerfectWidth
abbrev W := BitVec 7
abbrev Poly := P
def scalar (b : Bool) : F := if b then 1 else 0
private theorem scalar_false : scalar false = 0 := rfl
private theorem scalar_true : scalar true = 1 := rfl

private theorem scalar_xor (b c : Bool) : scalar (b ^^ c) = scalar b + scalar c := by
  cases b <;> cases c <;> decide

noncomputable def synth {w : Nat} (n : Nat) (x : BitVec w) : Poly :=
  ∑ k ∈ range n, monomial k (scalar (x.getLsbD k))

theorem synth_coeff {w : Nat} (n : Nat) (x : BitVec w) (i : Nat) :
    (synth n x).coeff i = if i < n then scalar (x.getLsbD i) else 0 := by
  simp only [synth, finsetSum_coeff, coeff_monomial_apply]
  rw [sum_ite_eq']; simp

theorem outside {w : Nat} (x : BitVec w) (k : Nat) (h : w ≤ k) :
    x.getLsbD k = false := by
  rw [← BitVec.testBit_toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))

private theorem synth_full {w : Nat} (x : BitVec w) (k : Nat) :
    (synth w x).coeff k = scalar (x.getLsbD k) := by
  rw [synth_coeff]
  split <;> rename_i h
  · rfl
  · rw [outside _ _ (by omega)]; rfl

theorem synth_xor {w : Nat} (x y : BitVec w) :
    synth w (x ^^^ y) = synth w x + synth w y := by
  ext k
  simp only [coeff_add, synth_full, BitVec.getLsbD_xor, scalar_xor]

private theorem synth_zero (w : Nat) : synth w (0 : BitVec w) = 0 := by
  ext k
  simp [synth_full, scalar]

theorem synth_shift (x : BitVec 7) (n : Nat) (hn : n < 7) :
    synth 13 (x.setWidth 13 <<< n) = X^n * synth 7 x := by
  ext k
  rw [synth_full, coeff_X_pow_mul']
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hk : k < n
  · simp [hk, show ¬ n ≤ k by omega, scalar]
  · have hnk : n ≤ k := by omega
    by_cases hw : k < 13
    · simp [hk, hnk, hw, synth_full, show k-n<13 by omega]
    · simp [hk, hnk, hw,synth_full,outside x (k-n) (by omega), scalar]

def mulSteps (x y : BitVec 7) : Nat → BitVec 13
  | 0 => 0
  | n+1 => if x.getLsbD n then mulSteps x y n ^^^ (y.setWidth 13 <<< n) else mulSteps x y n

private theorem mulSteps_spec (x y : BitVec 7) (n : Nat) (hn : n ≤ 7) :
    synth 13 (mulSteps x y n) = synth n x * synth 7 y := by
  induction n with
  | zero =>
    rw [mulSteps, synth_zero, show synth 0 x = 0 by simp [synth], zero_mul]
  | succ n ih =>
    have h := ih (by omega)
    have hs : synth (n+1) x = synth n x + monomial n (scalar (x.getLsbD n)) := by
      simp only [synth, sum_range_succ]
    rw [hs, add_mul, mulSteps]
    cases hx : x.getLsbD n
    · simp only [Bool.false_eq_true, ite_false, scalar_false, map_zero, zero_mul, add_zero, h]
    · simp only [ite_true, scalar_true, monomial_one_right_eq_X_pow, synth_xor, h,
        synth_shift y n (by omega)]

def bnk0 : Array Nat := #[0x0, 0x81080104082010c, 0x1021002040840094, 0x1021002081040218, 0xa14881102080418, 0x2041008102080430, 0x2041008102080430, 0x1e3d9832851e0c28]
def bnk1 : Array Nat := #[0x408400820410086, 0x3f7facd922490492, 0x1021002040840094, 0x1021002204100830, 0xf1ecc19e24b461e, 0x152bac38e1248392, 0x3021006204100830, 0xc12702860a28186]
def bnk2 : Array Nat := #[0x408201020410086, 0xe146c2040820106, 0x3f37044a44920936, 0x2449209152bac392, 0xa14881142888414, 0x810801142888414, 0x274d3898811000870c48086, 0x394794b9a34d06ae]
def bnk3 : Array Nat := #[0x608600820410086, 0x22451089122cc7a2, 0x365504e1c2490724, 0x151ca83922490492, 0x1b1d0410e1d5008c065008c, 0x3a634cb162cb05ba, 0xc18603070c48086, 0xf1e442860a2818a]
def bnk4 : Array Nat := #[0x408400820410086, 0x1e3ccc60a147830a, 0x1021002040840094, 0xc0840188104020c, 0x2c056008811000922490492, 0x2449209152bac392, 0x18129031e228879e, 0x2c4f38b162cb05ba]
def bnk5 : Array Nat := #[0x408400820410086, 0x1021002285110828, 0x1021002040840094, 0x1e3c8850a12d818a, 0x365504e1224d8712, 0x121c903922490492, 0x2e4718b9a34d06ae, 0xc18402860a28186]
def bnk6 : Array Nat := #[0x408201020410086, 0xa14442040820106, 0x3c4510f1b370429e, 0x22451089e22887a2, 0x151504108110008a045008a, 0xa0a4410f1e4428a, 0x1427a83070c48092, 0x2a39507244920924]
def bnk7 : Array Nat := #[0x608600820410086, 0x2e4718b972ee46ae, 0x2c4f38b1d2ce85ba, 0x152bac38e1248392, 0x1828a060e189010c, 0x1828a060e189010c, 0xc14503070c48086, 0xf14881860a2818a]
def bnk8 : Array Nat := #[0x408400820410086, 0x81080104082010c, 0x40840088104020c, 0xc18c019428f0614, 0x810801102080418, 0x810801102080418, 0x1810803102080418, 0x1810803102080418]
def bnk9 : Array Nat := #[0x408400820410086, 0x3f6d0491b36b44b6, 0x4084008a144420a, 0x2e4718b9a2eb86ae, 0xc18c019e24b461e, 0x3c4510f1b370429e, 0x2c4f38b1d3a9c5ba, 0xc12702860a28186]
def bnk10 : Array Nat := #[0x408201020410086, 0xe146c2040820106, 0x1b36b44bf4950da4, 0x2c4f38b1d3a9c5ba, 0x810801142888414, 0x1b370428f1e4429e, 0x1427a83070c48092, 0x1425b03285140a28]
def bnk11 : Array Nat := #[0x608600820410086, 0x1e12b431e228879e, 0x2439207244920924, 0x152bac3a44920924, 0x2e4718b9a2eb86ae, 0x1423102a245108a2, 0xc14503070c48086, 0xf1e442860a2818a]
def bnk12 : Array Nat := #[0x408400820410086, 0x1e24b460a147830a, 0x40840088104020c, 0xc0840188104020c, 0x3f4950d922490492, 0x39732cb9a2eb86ae, 0x22451089122cc7a2, 0x3c4510f1b370429e]
def bnk13 : Array Nat := #[0x408400820410086, 0x315988b1d3a9c5ba, 0x4084008a144420a, 0x1428a050a12d818a, 0x24052008e1d5009224d8712, 0x152bac3b66d68936, 0x28231052245108a2, 0xc18402860a28186]
def bnk14 : Array Nat := #[0x408201020410086, 0xa14442040820106, 0x39732cb9a2eb86ae, 0xc18c019e24b461e, 0x3a634cb1d3a9c5ba, 0xa0a4410f1e4428a, 0xf105031428884070c48092, 0x2a55ace1c2490712]
def bnk15 : Array Nat := #[0x608600820410086, 0x305140c1c3120218, 0x305140c1c3120218, 0x305140c1c3120218, 0xe1ca811828a0614, 0x1830c060e189010c, 0x1427a83070c48092, 0xf14881860a2818a]
def columns : Array (BitVec 128) := #[0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def parity (m : W) : Nat → Bool
  | 0 => false
  | n+1 => parity m n ^^ m.getLsbD n
def dot (a b : W) := parity (a &&& b) 7
def tableN (m : W) : Nat → BitVec 128
  | 0 => 0
  | n+1 => tableN m n ^^^ (if m.getLsbD n then columns.getD n 0 else 0)
def truth (m : W) := tableN m 7
private theorem column_read : ∀ i : Fin 7, ∀ y : Fin 128,
    (columns.getD i.val 0).getLsbD y.val = y.val.testBit i.val := by decide
private theorem truth_read (m y : W) (n : Nat) (hn : n≤7) :
    (tableN m n).getLsbD y.toNat = parity (m &&& y) n := by
  induction n with
  | zero => simp [tableN,parity]
  | succ n ih =>
    rw [tableN,parity,BitVec.getLsbD_xor,ih (by omega),BitVec.getLsbD_and]
    have hc := column_read ⟨n,by omega⟩ ⟨y.toNat,y.isLt⟩
    change (columns.getD n 0).getLsbD y.toNat=y.getLsbD n at hc
    cases hm : m.getLsbD n
    · simp
    · simp only [ite_true,Bool.true_and,hc]
def field (c n : Nat) : W := BitVec.ofNat 7 (c >>> (7*n))
def ticket (h : W) :=
  let bank := match h.toNat/8 with
    | 0 => bnk0
    | 1 => bnk1
    | 2 => bnk2
    | 3 => bnk3
    | 4 => bnk4
    | 5 => bnk5
    | 6 => bnk6
    | 7 => bnk7
    | 8 => bnk8
    | 9 => bnk9
    | 10 => bnk10
    | 11 => bnk11
    | 12 => bnk12
    | 13 => bnk13
    | 14 => bnk14
    | _ => bnk15
  bank.getD (h.toNat%8) 0
def atRow (c j n : Nat) := field c (1+4*j+n)
def walls (h : W) (c j : Nat) : Prop :=
  (∀ i : Fin 4, dot (atRow c j i.val) h=false) ∧
  mulSteps (atRow c j 0) (atRow c j 1) 7 = mulSteps (atRow c j 2) (atRow c j 3) 7
instance (h : W) (c j : Nat) : Decidable (walls h c j) := by unfold walls; infer_instance
def mismatch (c j : Nat) : BitVec 128 :=
  (truth (atRow c j 0) &&& truth (atRow c j 1)) ^^^
  (truth (atRow c j 2) &&& truth (atRow c j 3))
def Checked (h : W) : Prop :=
  let c := ticket h
  field c 0 ≠ 0 ∧ dot (field c 0) h=false ∧ (∀ j : Fin 3, walls h c j.val) ∧
  truth (field c 0) &&& ~~~(mismatch c 0 ||| mismatch c 1 ||| mismatch c 2)=0
instance (h : W) : Decidable (Checked h) := by unfold Checked; infer_instance
/-- The gap-one obstruction only needs seven adjacent low-degree monomials.
The zero parity check is excluded separately by the credited four-powers theorem. -/
private theorem block0 : ∀ i : Fin 8, (BitVec.ofNat 7 (0*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (0*8+i.val)) := by decide
private theorem block1 : ∀ i : Fin 8, (BitVec.ofNat 7 (1*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (1*8+i.val)) := by decide
private theorem block2 : ∀ i : Fin 8, (BitVec.ofNat 7 (2*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (2*8+i.val)) := by decide
private theorem block3 : ∀ i : Fin 8, (BitVec.ofNat 7 (3*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (3*8+i.val)) := by decide
private theorem block4 : ∀ i : Fin 8, (BitVec.ofNat 7 (4*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (4*8+i.val)) := by decide
private theorem block5 : ∀ i : Fin 8, (BitVec.ofNat 7 (5*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (5*8+i.val)) := by decide
private theorem block6 : ∀ i : Fin 8, (BitVec.ofNat 7 (6*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (6*8+i.val)) := by decide
private theorem block7 : ∀ i : Fin 8, (BitVec.ofNat 7 (7*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (7*8+i.val)) := by decide
private theorem block8 : ∀ i : Fin 8, (BitVec.ofNat 7 (8*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (8*8+i.val)) := by decide
private theorem block9 : ∀ i : Fin 8, (BitVec.ofNat 7 (9*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (9*8+i.val)) := by decide
private theorem block10 : ∀ i : Fin 8, (BitVec.ofNat 7 (10*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (10*8+i.val)) := by decide
private theorem block11 : ∀ i : Fin 8, (BitVec.ofNat 7 (11*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (11*8+i.val)) := by decide
private theorem block12 : ∀ i : Fin 8, (BitVec.ofNat 7 (12*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (12*8+i.val)) := by decide
private theorem block13 : ∀ i : Fin 8, (BitVec.ofNat 7 (13*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (13*8+i.val)) := by decide
private theorem block14 : ∀ i : Fin 8, (BitVec.ofNat 7 (14*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (14*8+i.val)) := by decide
private theorem block15 : ∀ i : Fin 8, (BitVec.ofNat 7 (15*8+i.val) : W)≠0 → Checked (BitVec.ofNat 7 (15*8+i.val)) := by decide
private theorem verified (h : W) (hn : h≠0) : Checked h := by
  have chunks : ∀ a : Fin 16, ∀ i : Fin 8, (BitVec.ofNat 7 (a.val*8+i.val) : W)≠0 →
      Checked (BitVec.ofNat 7 (a.val*8+i.val)) := by
    intro a
    fin_cases a
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
  let a : Fin 16 := ⟨h.toNat/8,by have := h.isLt; omega⟩
  let i : Fin 8 := ⟨h.toNat%8,by omega⟩
  have eq : BitVec.ofNat 7 (a.val*8+i.val) = h := by
    apply BitVec.eq_of_toNat_eq
    simp [a,i,Nat.div_add_mod',Nat.mod_eq_of_lt h.isLt]
  have ok := chunks a i
  rw [eq] at ok
  exact ok hn
private theorem inj_enc {k : ℕ} (e : V k →ₗ[F] P) {p : P → V k} (rec : Recovers e p) :
    Function.Injective e := by
  intro u v huv
  have eq : p (e u * e 1) = p (e v * e 1) := by rw [huv]
  rw [rec u 1,rec v 1] at eq
  simpa only [mul_one] using eq

private theorem eq_short {n : ℕ} {a b : P} (ha : a.degree < (n : WithBot ℕ))
    (hb : b.degree < (n : WithBot ℕ)) (hc : ∀ i : Fin n, a.coeff i.val=b.coeff i.val) : a=b := by
  ext j
  by_cases hj : j<n
  · exact hc ⟨j,hj⟩
  · rw [(degree_lt_iff_coeff_zero a n).mp ha j (by omega),(degree_lt_iff_coeff_zero b n).mp hb j (by omega)]

private theorem complement {k : ℕ} (hk : 6≤k) (e : V k →ₗ[F] P) (p : P → V k)
    (rec : Recovers e p) (bound : ∀ u, (e u).degree < (↑(k+1) : WithBot ℕ)) :
    ∃ (m : P) (u : Fin 7 → V k) (t : Fin 7 → F), (∃ i, t i≠0) ∧
      ∀ i, e (u i) + t i • m = X^i.val := by
  have gap := _root_.B_dc6cb78059ddc1677ce5aff8694fcdc3a5ad1fedbe3620103c40cbde226d446d.PerfectWidth.result.1 k e p rec 0
  obtain ⟨s,hs⟩ : ∃ s : Fin 4, (X : P)^s.val ∉ Set.range e := by
    by_contra! h
    exact gap (by simpa using h)
  let m : P := X^s.val
  let extE (a : V (k+1)) : P := e (fun i : Fin k => a i.succ) + a 0 • m
  have binary : ∀ t : F, t=0 ∨ t=1 := by decide
  have emb := inj_enc e rec
  have ie : Function.Injective extE := by
    intro a b eq
    change e (fun i : Fin k => a i.succ)+a 0 • m=e (fun i : Fin k => b i.succ)+b 0 • m at eq
    have same : a 0=b 0 := by
      by_contra hn
      rcases binary (a 0) with ha|ha <;> rcases binary (b 0) with hb|hb
      · exact hn (ha.trans hb.symm)
      · apply hs
        refine ⟨(fun i : Fin k => a i.succ)-(fun i : Fin k => b i.succ),?_⟩
        simp only [ha,hb,zero_smul,one_smul,add_zero] at eq
        rw [map_sub]
        exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm,m] using eq)
      · apply hs
        refine ⟨(fun i : Fin k => b i.succ)-(fun i : Fin k => a i.succ),?_⟩
        simp only [ha,hb,zero_smul,one_smul,add_zero] at eq
        rw [map_sub]
        exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm,m] using eq.symm)
      · exact hn (ha.trans hb.symm)
    rw [same] at eq
    have tail := emb (add_right_cancel eq)
    funext j
    exact Fin.cases same (fun i => congrFun tail i) j
  have em (a : V (k+1)) : (extE a).degree < (↑(k+1) : WithBot ℕ) := by
    have low : m.degree < (↑(k+1) : WithBot ℕ) := by
      dsimp [m]; rw [degree_X_pow]; exact_mod_cast (show s.val<k+1 by omega)
    dsimp [extE]
    rcases binary (a 0) with h|h
    · simpa only [h,zero_smul,add_zero] using bound (fun i : Fin k => a i.succ)
    · rw [h,one_smul]
      exact (degree_add_le _ _).trans_lt (max_lt (bound _) low)
  let record (a : V (k+1)) (i : Fin (k+1)) := (extE a).coeff i.val
  have ir : Function.Injective record := fun a b eq => ie (eq_short (em a) (em b) (fun i => congrFun eq i))
  have onto := Finite.surjective_of_injective ir
  have any (i : Fin 7) : ∃ a : V (k+1), extE a=X^i.val := by
    obtain ⟨a,ha⟩ := onto (fun j => ((X : P)^i.val).coeff j.val)
    exact ⟨a,eq_short (em a) (by rw [degree_X_pow]; exact_mod_cast (show i.val<k+1 by omega))
      (fun j => congrFun ha j)⟩
  choose a ha using any
  refine ⟨m,fun i j => a i j.succ,fun i => a i 0,?_,ha⟩
  let i : Fin 7 := ⟨s.val,by omega⟩
  refine ⟨i,fun h => hs ⟨fun j : Fin k => a i j.succ,?_⟩⟩
  have eq := ha i
  change e (fun j : Fin k => a i j.succ) + a i 0 • m = X^s.val at eq
  simpa only [h,zero_smul,add_zero] using eq
private def pack (v : Fin 7 → F) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 7 => decide (v i=1))).cast (by simp)

private theorem pack_eq (v : Fin 7 → F) (i : Fin 7) : scalar ((pack v).getLsbD i.val)=v i := by
  have hc : ∀ a : F, a=0 ∨ a=1 := by decide
  rw [pack,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  have rd : (List.ofFn fun z : Fin 7 => decide (v z=1)).getD i.val false=decide (v i=1) := by
    fin_cases i <;> rfl
  rw [rd]
  rcases hc (v i) with h|h <;> simp [scalar,h]

private def combo {A : Type*} [AddMonoid A] (u : Nat → A) (a : W) : Nat → A
  | 0 => 0
  | n+1 => if a.getLsbD n then combo u a n+u n else combo u a n

private theorem combo_encoding {k : ℕ} (e : V k →ₗ[F] P) (u : Nat → V k) (h a : W) (m : P)
    (bounds : ∀ i : Fin 7, e (u i.val)+scalar (h.getLsbD i.val) • m=X^i.val)
    (n : Nat) (hn : n≤7) :
    e (combo u a n)+scalar (parity (a &&& h) n) • m=synth n a := by
  induction n with
  | zero => simp [combo,parity,scalar,synth]
  | succ n ih =>
    have prev := ih (by omega)
    have step := bounds ⟨n,by omega⟩
    change e (u n) + scalar (h.getLsbD n) • m=X^n at step
    have rhs : synth (n+1) a=synth n a+monomial n (scalar (a.getLsbD n)) := by
      simp only [synth,sum_range_succ]
    rw [combo,parity,BitVec.getLsbD_and,rhs]
    cases ha : a.getLsbD n
    · simpa only [Bool.false_eq_true,ite_false,Bool.false_and,Bool.xor_false,scalar_false,map_zero,add_zero] using prev
    · simp only [ite_true,Bool.true_and,map_add,scalar_xor,add_smul,scalar_true,monomial_one_right_eq_X_pow]
      rw [← prev,← step]
      ac_rfl

private theorem combo_coordinate {k : ℕ} (u : Nat → V k) (a : W) (l : Fin k)
    (y : W) (hy : ∀ i : Fin 7, scalar (y.getLsbD i.val)=u i.val l)
    (n : Nat) (hn : n≤7) : (combo u a n) l = scalar (parity (a &&& y) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (by omega)
    have step := hy ⟨n,by omega⟩
    change scalar (y.getLsbD n) = u n l at step
    rw [combo,parity,BitVec.getLsbD_and]
    cases ha : a.getLsbD n <;> simp [prev,scalar_xor,step]

private theorem vanish (h y : W) (hc : Checked h)
    (same : ∀ j : Fin 3,
      (dot (atRow (ticket h) j.val 0) y && dot (atRow (ticket h) j.val 1) y) =
      (dot (atRow (ticket h) j.val 2) y && dot (atRow (ticket h) j.val 3) y)) :
    dot (field (ticket h) 0) y=false := by
  have test (u : W) : (truth u).getLsbD y.toNat=dot u y := truth_read u y 7 (by decide)
  have miss (j : Fin 3) : (mismatch (ticket h) j.val).getLsbD y.toNat=false := by
    rw [mismatch,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_and,test,test,test,test,same j]
    simp
  have eq := congrArg (fun w : BitVec 128 => w.getLsbD y.toNat) hc.2.2.2
  have hm0 := miss 0
  have hm1 := miss 1
  have hm2 := miss 2
  change (mismatch (ticket h) 0).getLsbD y.toNat=false at hm0
  change (mismatch (ticket h) 1).getLsbD y.toNat=false at hm1
  change (mismatch (ticket h) 2).getLsbD y.toNat=false at hm2
  have zbit : (0 : BitVec 128).getLsbD y.toNat=false := by simp
  simpa only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_or,zbit,hm0,hm1,hm2,test,
    Bool.false_or,Bool.not_false,decide_eq_true y.isLt,Bool.true_and,Bool.and_true,BitVec.getLsbD_zero] using eq

private theorem scalar_and (a b : Bool) : scalar (a && b)=scalar a*scalar b := by
  cases a <;> cases b <;> decide
private theorem scalar_inj : Function.Injective scalar := by decide
private theorem nonzero_poly (w : W) (h : w≠0) : synth 7 w≠0 := by
  intro eq
  apply h
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  have hcoef := congrArg (fun f : P => f.coeff n) eq
  rw [synth_full,coeff_zero] at hcoef
  have := scalar_inj (a₁:=w.getLsbD n) (a₂:=false) hcoef
  simpa using this

/-- Linear encoding is sufficient. The decoder only needs to recover products on encoded pairs. -/
theorem obstruction (k : ℕ) (e : V k →ₗ[F] P) (p : P → V k)
    (rec : Recovers e p) (bound : ∀ u, (e u).degree < (↑(k+1) : WithBot ℕ)) : k≤5 := by
  by_contra! hlarge
  obtain ⟨m,u,t,nonzero,rel⟩ := complement (by omega) e p rec bound
  let h := pack t
  have hn : h≠0 := by
    obtain ⟨i,hi⟩ := nonzero
    intro hz
    have he := pack_eq t i
    change scalar (h.getLsbD i.val)=t i at he
    rw [hz] at he
    exact hi (by simpa [scalar] using he.symm)
  let c := ticket h
  let u' (n : Nat) := u ⟨n%7,by omega⟩
  let U (w : W) := combo u' w 7
  have he (w : W) (hw : dot w h=false) : e (U w)=synth 7 w := by
    have enc := combo_encoding e u' h w m (by
      intro i
      simpa only [h,pack_eq,u',Nat.mod_eq_of_lt i.isLt] using rel i) 7 (by decide)
    change e (U w)+scalar (dot w h) • m=synth 7 w at enc
    simpa only [hw,scalar_false,zero_smul,add_zero] using enc
  have hc := verified h hn
  have z : U (field c 0)=0 := by
    funext l
    let y := pack (fun i => u i l)
    have coords (w : W) : (U w) l=scalar (dot w y) :=
      combo_coordinate u' w l y (by intro i; simpa [y,u',Nat.mod_eq_of_lt i.isLt] using pack_eq (fun i => u i l) i) 7 (by decide)
    have same (j : Fin 3) :=
      (show (dot (atRow c j.val 0) y && dot (atRow c j.val 1) y)=
        (dot (atRow c j.val 2) y && dot (atRow c j.val 3) y) by
        obtain ⟨good,prod_eq⟩ := hc.2.2.1 j
        let a := atRow c j.val
        have lift (i : Fin 4) : e (U (a i.val)) = synth 7 (a i.val) := he _ (good i)
        have prod := congrArg (synth 13) prod_eq
        rw [mulSteps_spec _ _ 7 (by decide),mulSteps_spec _ _ 7 (by decide)] at prod
        change synth 7 (a 0)*synth 7 (a 1)=synth 7 (a 2)*synth 7 (a 3) at prod
        have li0 : e (U (a 0))=synth 7 (a 0) := lift 0
        have li1 : e (U (a 1))=synth 7 (a 1) := lift 1
        have li2 : e (U (a 2))=synth 7 (a 2) := lift 2
        have li3 : e (U (a 3))=synth 7 (a 3) := lift 3
        rw [← li0,← li1,← li2,← li3] at prod
        have decoded : U (a 0)*U (a 1)=U (a 2)*U (a 3) :=
          (rec _ _).symm.trans ((congrArg p prod).trans (rec _ _))
        have v := congrFun decoded l
        simp only [Pi.mul_apply,coords,← scalar_and] at v
        exact scalar_inj v)
    change (U (field c 0)) l=0
    rw [coords,vanish h y hc same]
    rfl
  have out := he (field c 0) hc.2.1
  rw [z,map_zero] at out
  exact nonzero_poly _ hc.1 out.symm
/-- The CRT places are zero, one, infinity, and the cubic X³+X+1.
At the cubic, the input residue has degree at most one. -/
def basis (i : Fin 5) : W := (#[29,22,58,10,20] : Array W).getD i.val 0
def column (n : Nat) : BitVec 5 := (#[11,2,18,10,18,26,26,10,2,18,14] : Array (BitVec 5)).getD n 0
/-- Accumulate all selected coefficient columns with XOR. -/
def projectSteps (x : BitVec 13) : Nat → BitVec 5
  | 0 => 0
  | n+1 => if x.getLsbD n then projectSteps x n ^^^ column n else projectSteps x n

noncomputable def projection : Poly →ₗ[F] V 5 :=
  LinearMap.pi fun j => ∑ n ∈ range 13, scalar ((column n).getLsbD j.val) • lcoeff F n

private theorem projectSteps_spec (x : BitVec 13) (j : Fin 5) (n : Nat) :
    scalar ((projectSteps x n).getLsbD j.val) =
      ∑ k ∈ range n, scalar ((column k).getLsbD j.val) * scalar (x.getLsbD k) := by
  induction n with
  | zero => simp [projectSteps,scalar]
  | succ n ih =>
    rw [sum_range_succ]
    rw [projectSteps]
    cases hx : x.getLsbD n <;> simp only [Bool.false_eq_true, ite_true, ite_false, scalar_false,
      scalar_true, mul_zero, mul_one, add_zero, BitVec.getLsbD_xor, scalar_xor, ih]

private theorem projection_synth (x : BitVec 13) (j : Fin 5) :
    projection (synth 13 x) j = scalar ((projectSteps x 13).getLsbD j.val) := by
  rw [projectSteps_spec]
  simp [projection, LinearMap.sum_apply, synth_full, smul_eq_mul]

private def rowValid (i : Fin 5) : Prop := ∀ j : Fin 5,
    projectSteps (mulSteps (basis i) (basis j) 7) 13 =
      if i=j then (1 : BitVec 5) <<< i.val else 0

private theorem certificate : ∀ i, rowValid i := by unfold rowValid; decide
private theorem onehot (i k : Fin 5) :
    scalar (((1 : BitVec 5) <<< i.val).getLsbD k.val) = if i=k then 1 else 0 := by
  by_cases e : i=k
  · subst k; simp [i.isLt,scalar]
  · have ne : i.val ≠ k.val := fun h => e (Fin.ext h)
    by_cases h : k.val < i.val
    · simp [k.isLt,h,e,scalar]
    · have hpos : k.val-i.val ≠ 0 := by omega
      simp [k.isLt,h,hpos,e,scalar]

private theorem basis_product (i j k : Fin 5) :
    projection (synth 7 (basis i) * synth 7 (basis j)) k =
      if i=j then (if i=k then 1 else 0) else 0 := by
  rw [← mulSteps_spec _ _ 7 (by decide), projection_synth, certificate i j]
  split
  · exact onehot i k
  · simp [scalar]

noncomputable def embedding : V 5 →ₗ[F] Poly :=
  ∑ i : Fin 5, (LinearMap.proj i : V 5 →ₗ[F] F).smulRight (synth 7 (basis i))

private theorem embedding_apply (u : V 5) :
    embedding u = ∑ i, u i • synth 7 (basis i) := by
  simp [embedding,LinearMap.sum_apply,LinearMap.smulRight_apply]

private theorem degree_bound (u : V 5) : (embedding u).degree < (6 : WithBot Nat) := by
  apply (degree_lt_iff_coeff_zero _ 6).mpr
  intro n hn
  have stop : ∀ i : Fin 5, (basis i).getLsbD 6=false := by decide
  have hz (i : Fin 5) : (synth 7 (basis i)).coeff n=0 := by
    rcases Nat.eq_or_lt_of_le hn with eq|lt
    · rw [← eq,synth_full,stop,scalar_false]
    · rw [synth_coeff,if_neg (by omega)]
  simp [embedding_apply,hz]
private theorem multiply (u v : V 5) (k : Fin 5) :
    projection (embedding u * embedding v) k = u k * v k := by
  simp only [embedding_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, basis_product]
  simp [mul_ite, mul_comm]

def FiveInSix : Prop :=
  ∃ (e : V 5 → P) (p : P → V 5), IsLinearMap F e ∧ IsLinearMap F p ∧
    Recovers e p ∧ ∀ u, (e u).degree < (6 : WithBot ℕ)

/-- Sharp one-extra-coefficient threshold, including a lower bound for arbitrary decoders. -/
theorem result :
    (∀ (k : ℕ) (e : V k → P) (p : P → V k), IsLinearMap F e → Recovers e p →
      (∀ u, (e u).degree < (↑(k+1) : WithBot ℕ)) → k≤5) ∧ FiveInSix :=
  ⟨fun k e p he rec bound => obstruction k (IsLinearMap.mk' e he) p rec bound,
    embedding,projection,embedding.isLinear,projection.isLinear,fun u v => funext (multiply u v),degree_bound⟩

end GapOne

end B_b0bd905b166d281e2fa61a95773a0d5413c0e3513aabea5418a32b5e0ceca79f

namespace B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
namespace Apolar
noncomputable section
open Module Polynomial LinearMap
abbrev F := ZMod 2
abbrev P := Polynomial F
abbrev D (s : ℕ) := degreeLT F (s+1)
instance (s : ℕ) : Module.Finite F (D s) :=
  Module.Finite.of_surjective (degreeLTEquiv F (s+1)).symm.toLinearMap (degreeLTEquiv F (s+1)).symm.surjective
abbrev Func := P →ₗ[F] F

noncomputable def pair (f : Func) (s t : ℕ) : D s →ₗ[F] (D t →ₗ[F] F) :=
  ((LinearMap.mul F P).compl₁₂ (D s).subtype (D t).subtype).compr₂ f

def kerP (f : Func) (s t : ℕ) : Submodule F P :=
  (ker (pair f s t)).map (D s).subtype

private theorem memK {f : Func} {s t : ℕ} {a : P} :
    a∈kerP f s t ↔ a∈D s ∧ ∀ b∈D t, f (a*b)=0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v.property,?_⟩
    intro b hb
    have eq : pair f s t v=0 := LinearMap.mem_ker.mp hv
    exact LinearMap.congr_fun eq (⟨b,hb⟩ : D t)
  · rintro ⟨ha,h⟩
    refine ⟨⟨a,ha⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext1 b; exact h b b.property

private instance (f : Func) (s t : ℕ) : Module.Finite F (kerP f s t) :=
  Module.Finite.of_injective (Submodule.inclusion (show kerP f s t ≤ D s from fun _ h => (memK.mp h).1))
    (Submodule.inclusion_injective _)

noncomputable def width (f : Func) (s t : ℕ) := finrank F (range (pair f s t))

private theorem total (f : Func) (s t : ℕ) : width f s t + finrank F (kerP f s t) = s+1 := by
  have rank := (pair f s t).finrank_range_add_finrank_ker
  have dim := (degreeLTEquiv F (s+1)).finrank_eq
  have mapped := (Submodule.equivMapOfInjective (D s).subtype (D s).subtype_injective (ker (pair f s t))).finrank_eq.symm
  change finrank F (range (pair f s t)) + finrank F ((ker (pair f s t)).map (D s).subtype) = _
  rw [mapped,rank,dim,finrank_fin_fun]

private theorem symmetry (f : Func) (s t : ℕ) : width f s t=width f t s := by
  let A := pair f s t
  let E := Module.evalEquiv F (D t)
  have he : pair f t s = A.dualMap.comp E.toLinearMap := by
    ext1 u; ext1 v
    change f ((u:P)*(v:P))=f ((v:P)*(u:P))
    rw [mul_comm]
  unfold width
  rw [he,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr E.surjective)]
  exact (LinearMap.finrank_range_dualMap_eq_finrank_range A).symm

private theorem widen {s : ℕ} {a : P} (ha : a∈D s) : a∈D (s+1) :=
  degreeLT_mono (by omega) ha

private theorem shift {s : ℕ} {a : P} (ha : a∈D s) : X*a∈D (s+1) := by
  apply mem_degreeLT.mpr
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  rw [coeff_X_mul]
  exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp ha) _ (by omega)

private theorem drop (f : Func) (s t : ℕ) (nz : kerP f s (t+1)≠⊥) :
    width f (s+1) t ≤ width f s (t+1) := by
  let U := kerP f s (t+1)
  let W := kerP f (s+1) t
  have sub : U≤W := by
    intro a ha
    obtain ⟨ha,kill⟩ := memK.mp ha
    exact memK.mpr ⟨widen ha,fun b hb => kill b (widen hb)⟩
  have shifted {a : P} (ha : a∈U) : X*a∈W := by
    obtain ⟨ha,kill⟩ := memK.mp ha
    apply memK.mpr; refine ⟨shift ha,?_⟩
    intro b hb
    rw [show (X*a)*b=a*(X*b) by ring]; exact kill _ (shift hb)
  have strict : U<W := by
    apply lt_of_le_of_ne sub
    intro eq
    obtain ⟨a,ha,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    have iter (m : ℕ) : X^m*a∈U := by
      induction m with
      | zero => simpa using ha
      | succ m ih => rw [pow_succ',mul_assoc,eq]; exact shifted ih
    have no := (memK.mp (iter (s+1))).1
    have bound := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp no) (a.natDegree+(s+1)) (by omega)
    rw [coeff_X_pow_mul] at bound
    exact (leadingCoeff_ne_zero.mpr nonzero) bound
  have dim := Submodule.finrank_lt_finrank_of_lt (K:=F) (s:=kerP f s (t+1)) (t:=kerP f (s+1) t) strict
  have first := total f s (t+1)
  have next := total f (s+1) t
  change finrank F (kerP f s (t+1)) < finrank F (kerP f (s+1) t) at dim
  omega

private theorem nonzero_of_width (f : Func) {s t : ℕ} (hm : width f s t≤s) : kerP f s t≠⊥ := by
  intro he
  have h := total f s t
  rw [he,finrank_bot] at h; omega

/-- A deficient square Hankel pairing has a homogeneous relation of degree at most its rank. -/
theorem annihilator (f : Func) (n r : ℕ) (hr : width f n n=r) (hn : r≤n) :
    ∃ g : P, g≠0 ∧ g∈D r ∧ ∀ q∈D (2*n-r), f (g*q)=0 := by
  have run (j : ℕ) (hj : j≤n) : width f (n+j) (n-j)≤r := by
    induction j with
    | zero => simpa [hr]
    | succ j ih =>
      have old := ih (by omega)
      have pred : n-j=(n-(j+1))+1 := by omega
      rw [pred] at old
      have hd := drop f (n+j) (n-(j+1)) (nonzero_of_width _ (by omega : width f (n+j) (n-(j+1)+1)≤n+j))
      simpa only [Nat.add_assoc] using hd.trans old
  have h := run (n-r) (by omega)
  rw [show n+(n-r)=2*n-r by omega,show n-(n-r)=r by omega,symmetry f] at h
  obtain ⟨g,hg,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (nonzero_of_width _ h)
  exact ⟨g,hne,memK.mp hg⟩

private theorem product {s t : ℕ} {a b : P} (ha : a∈D s) (hb : b∈D t) : a*b∈D (s+t) := by
  by_cases az : a=0
  · simp [az]
  by_cases bz : b=0
  · simp [bz]
  have aa := mem_degreeLT.mp ha
  have bb := mem_degreeLT.mp hb
  rw [degree_eq_natDegree az] at aa
  rw [degree_eq_natDegree bz] at bb
  have aa' : a.natDegree<s+1 := WithBot.coe_lt_coe.mp aa
  have bb' : b.natDegree<t+1 := WithBot.coe_lt_coe.mp bb
  apply mem_degreeLT.mpr
  rw [degree_eq_natDegree (mul_ne_zero az bz)]
  have h := natDegree_mul_le (p:=a) (q:=b)
  exact WithBot.coe_lt_coe.mpr (show (a*b).natDegree < s+t+1 by omega)

noncomputable def times (g : P) (s : ℕ) : D s →ₗ[F] P :=
  (LinearMap.mul F P g).comp (D s).subtype

theorem principal (f : Func) (n r : ℕ) (hr : width f n n=r) (hn : r≤n) :
    ∃ g : P, g≠0 ∧ g∈D r ∧ range (times g (n-r))=kerP f n n := by
  obtain ⟨g,nonzero,deg,kill⟩ := annihilator f n r hr hn
  refine ⟨g,nonzero,deg,?_⟩
  have sub : range (times g (n-r))≤kerP f n n := by
    rintro a ⟨q,rfl⟩
    apply memK.mpr
    change g*(q:P)∈D n ∧ _
    refine ⟨by simpa only [show r+(n-r)=n by omega] using product deg q.property,?_⟩
    intro b hb
    change f ((g*(q:P))*b)=0
    rw [mul_assoc]
    exact kill _ (by simpa only [show (n-r)+n=2*n-r by omega] using product q.property hb)
  have inj : Function.Injective (times g (n-r)) := by
    intro a b equal
    exact Subtype.ext (mul_left_cancel₀ nonzero equal)
  have size := finrank_range_of_inj inj
  have dim := (degreeLTEquiv F (n-r+1)).finrank_eq
  rw [finrank_fin_fun] at dim
  have full := total f n n
  apply Submodule.eq_of_le_of_finrank_le sub
  change finrank F ↥(D (n-r))=n-r+1 at dim
  omega

end
end Apolar

namespace ReaderCompression
open Module LinearMap
abbrev F := ZMod 2
variable {U A : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup A] [Module F A] [FiniteDimensional F A]

theorem restrict_rank (B : LinearMap.BilinForm F A) (symm : ∀ a b, B a b=B b a)
    (e : U →ₗ[F] A) (l : U →ₗ[F] F) (one : ∀ u v,B (e u) (e v)=l u*l v) :
    2*finrank F (range (LinearMap.comp B e)) ≤ finrank F (range B)+1 := by
  let T := range B
  letI : AddCommGroup ↥T := by dsimp only [T]; infer_instance
  let L : U →ₗ[F] T := B.rangeRestrict.comp e
  let R : T →ₗ[F] (U →ₗ[F] F) := e.dualMap.comp T.subtype
  have LL : finrank F (range L)=finrank F (range (LinearMap.comp B e)) := by
    have eq : T.subtype.comp L = LinearMap.comp B e := rfl
    calc
      _ = finrank F ((range L).map T.subtype) :=
        (Submodule.equivMapOfInjective T.subtype T.subtype_injective (range L)).finrank_eq
      _ = _ := by rw [←LinearMap.range_comp,eq]
  have RR : finrank F (range R)=finrank F (range (LinearMap.comp B e)) := by
    let E := Module.evalEquiv F A
    have eq : R.comp B.rangeRestrict=(LinearMap.comp B e).dualMap.comp E.toLinearMap := by
      ext1 a; ext1 u
      change B a (e u)=B (e u) a
      exact symm _ _
    have same := congrArg (fun z : A →ₗ[F] (U →ₗ[F] F) => range z) eq
    rw [LinearMap.range_comp_of_range_eq_top _ (range_eq_top.mpr B.surjective_rangeRestrict),
      LinearMap.range_comp_of_range_eq_top _ (range_eq_top.mpr E.surjective)] at same
    rw [same,LinearMap.finrank_range_dualMap_eq_finrank_range]
  let S := range L
  letI : AddCommGroup ↥S := by dsimp only [S]; infer_instance
  let Q := R.comp S.subtype
  have obs : range Q ≤ Submodule.span F {l} := by
    rintro z ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := w.property
    have eq : Q w = l u • l := by
      ext1 v
      change (w.val.val) (e v) = l u*l v
      rw [←hu]; exact one u v
    rw [eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  classical
  have bound : finrank F (Submodule.span F {l})≤1 := by
    simpa using (finrank_span_le_card (R:=F) ({l} : Set (U →ₗ[F] F)))
  have small := (Submodule.finrank_mono obs).trans bound
  let inc : ker Q →ₗ[F] ker R :=
    (S.subtype.comp (ker Q).subtype).codRestrict (ker R) (fun u => u.property)
  have inj : Function.Injective inc := by
    intro a b eq
    exact Subtype.ext (Subtype.ext (congrArg (fun w : ker R => (w:T)) eq))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  have left := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=↥S) Q
  have right := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=↥T) R
  change finrank F (range Q)+finrank F (ker Q)=finrank F (range L) at left
  change finrank F (range R)+finrank F (ker R)=finrank F (range B) at right
  omega
end ReaderCompression

namespace PackingCoordinates
open Module LinearMap Submodule
abbrev F := ZMod 2
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
theorem select {m : ℕ} (bits : U →ₗ[F] (Fin m → F)) (sep : Function.Injective bits) :
    ∃ (pick : Fin (finrank F U) → Fin m) (t : U ≃ₗ[F] (Fin (finrank F U) → F)),
       ∀ u i, t u i=bits u (pick i) := by
  classical
  let row : Fin m → (U →ₗ[F] F) := fun j => (LinearMap.proj j).comp bits
  obtain ⟨ι,p,inj,sp,ind⟩ := exists_linearIndependent' F row
  letI : Fintype ι := Fintype.ofInjective p inj
  let f : U →ₗ[F] (ι → F) := LinearMap.pi (row ∘ p)
  have fi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    let atX := Dual.eval F U x
    have kill : Submodule.span F (Set.range (row ∘ p))≤ker atX := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun (LinearMap.mem_ker.mp hx) i
    rw [sp] at kill
    change x=0
    apply sep; rw [map_zero]; funext j
    exact kill (Submodule.subset_span (Set.mem_range_self j))
  have small := ind.fintype_card_le_finrank
  have large := LinearMap.finrank_le_finrank_of_injective fi
  rw [Module.finrank_pi] at large
  have d : finrank F (U →ₗ[F] F)=finrank F U := Subspace.dual_finrank_eq
  have card : Fintype.card ι=finrank F U := by omega
  let idx := Fintype.equivFinOfCardEq card
  let g : U →ₗ[F] (Fin (finrank F U) → F) := LinearMap.pi fun i => row (p (idx.symm i))
  have gi : Function.Injective g := by
    intro a b eq
    apply fi; funext j
    have hh := congrFun eq (idx j)
    change row (p (idx.symm (idx j))) a=row (p (idx.symm (idx j))) b at hh
    change row (p j) a=row (p j) b
    simpa only [Equiv.symm_apply_apply] using hh
  have gs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_fin_fun]) : Function.Injective g ↔ Function.Surjective g).mp gi
  exact ⟨fun i => p (idx.symm i),LinearEquiv.ofBijective g ⟨gi,gs⟩,fun _ _ => rfl⟩
end PackingCoordinates

namespace PackingShorten
noncomputable section
open LinearMap Module Polynomial Apolar
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]

structure Code (U : Type) [AddCommGroup U] [Module F U] (m n : ℕ) where
  enc : U →ₗ[F] D n
  enc_inj : Function.Injective enc
  bits : U →ₗ[F] (Fin m → F)
  bits_inj : Function.Injective bits
  read : Fin m → Func
  exact_prod : ∀ i u v, read i ((enc u:P)*(enc v:P))=bits u i*bits v i

variable {m n : ℕ}
private abbrev toPoly (c : Code U m n) : U →ₗ[F] P := (D n).subtype.comp c.enc

theorem upper (c : Code U m n) : finrank F U≤n+1 := by
  have h := LinearMap.finrank_le_finrank_of_injective c.enc_inj
  have dim := (degreeLTEquiv F (n+1)).finrank_eq
  rw [finrank_fin_fun] at dim
  exact h.trans dim.le

theorem shrink (c : Code U m n) (i : Fin m) (r : ℕ) (hr : width (c.read i) n n=r) (hn : r≤n) :
    ∃ (S : Submodule F U) (_ : Code S m (n-r)), 2*finrank F U ≤ 2*finrank F S+r+1 := by
  let B := pair (c.read i) n n
  let L := LinearMap.comp B c.enc
  let S := ker L
  let l : U →ₗ[F] F := (LinearMap.proj i).comp c.bits
  have rank := ReaderCompression.restrict_rank B (fun a b => by
    change c.read i ((a:P)*(b:P))=c.read i ((b:P)*(a:P)); rw [mul_comm])
    c.enc l (c.exact_prod i)
  have size := L.finrank_range_add_finrank_ker
  change 2*finrank F (range L) ≤ width (c.read i) n n+1 at rank
  change finrank F (range L)+finrank F S=finrank F U at size
  obtain ⟨g,gnz,_,he⟩ := principal (c.read i) n r hr hn
  let old : S →ₗ[F] P := (toPoly c).comp S.subtype
  have sub (x : S) : old x∈range (times g (n-r)) := by
    rw [he]; refine ⟨c.enc x,?_,rfl⟩
    exact x.property
  have gi : Function.Injective (times g (n-r)) := by
    intro a b eq; exact Subtype.ext (mul_left_cancel₀ gnz eq)
  let inv := LinearEquiv.ofInjective (times g (n-r)) gi
  let extract : S →ₗ[F] D (n-r) := inv.symm.toLinearMap.comp (old.codRestrict _ sub)
  have restore (x : S) : g*(extract x:P)=old x :=
    congrArg Subtype.val (inv.apply_symm_apply ((old.codRestrict _ sub) x))
  have ei : Function.Injective extract := by
    intro a b eq; apply Subtype.ext; apply c.enc_inj; apply Subtype.ext
    exact (restore a).symm.trans ((congrArg (fun q : D (n-r) => g*(q:P)) eq).trans (restore b))
  let p (j : Fin m) : Func := (c.read j).comp (LinearMap.mul F P (g*g))
  refine ⟨S,⟨extract,ei,c.bits.comp S.subtype,c.bits_inj.comp S.subtype_injective,p,?_⟩,by omega⟩
  intro j u v
  change c.read j ((g*g)*((extract u:P)*(extract v:P)))=_
  rw [show (g*g)*((extract u:P)*(extract v:P))=(g*(extract u:P))*(g*(extract v:P)) by ring,
    restore,restore]
  exact c.exact_prod j u v

theorem rank_cap (c : Code U m n) (i : Fin m) :
    width (c.read i) n n+2*finrank F U ≤ 2*(n+1)+1 := by
  let B := pair (c.read i) n n
  let L := LinearMap.comp B c.enc
  let q := ker L
  have size := L.finrank_range_add_finrank_ker
  have dim := (degreeLTEquiv F (n+1)).finrank_eq
  rw [finrank_fin_fun] at dim
  let inc : q →ₗ[F] ker B := (c.enc.comp q.subtype).codRestrict (ker B) (fun u => u.property)
  have inj : Function.Injective inc := by
    intro a b eq; exact Subtype.ext (c.enc_inj (congrArg (fun t : ker B => (t:D n)) eq))
  have lo := LinearMap.finrank_le_finrank_of_injective inj
  have ambient := B.finrank_range_add_finrank_ker
  have rank := ReaderCompression.restrict_rank B (fun a b => by
    change c.read i ((a:P)*(b:P))=c.read i ((b:P)*(a:P)); rw [mul_comm])
    c.enc ((LinearMap.proj i).comp c.bits) (c.exact_prod i)
  change 2*finrank F (range L)≤finrank F (range B)+1 at rank
  change finrank F q ≤ finrank F (ker B) at lo
  change finrank F (range L)+finrank F q=finrank F U at size
  change finrank F (range B)+2*finrank F U ≤ 2*(n+1)+1
  change finrank F ↥(D n)=n+1 at dim
  omega

end
end PackingShorten

namespace PackingReduction
noncomputable section
open Module LinearMap Polynomial Apolar PackingShorten
abbrev V (k : ℕ) := Fin k → F

def Short (d : ℕ) (u : P) := ∀ j, d≤j → u.coeff j=0
def Additive {A B : Type} [Add A] [Add B] (f : A → B) := ∀ a b, f (a+b)=f a+f b
def Works {k : ℕ} (d : ℕ) (e : V k → P) (p : P → V k) :=
  Additive e ∧ (∀ u,Short d (e u)) ∧ ∀ u v i, p (e u*e v) i=u i*v i
def Pack (k d : ℕ) := ∃ (e : V k → P) (p : P → V k), Works d e p ∧ Additive p
/-- Each output has a nonzero homogeneous cubic annihilator, allowing a root at infinity. -/
def Cubic (k d : ℕ) := ∃ (e : V k → P) (p : P → V k), Works d e p ∧ Additive p ∧
  ∀ i, ∃ g : P, g≠0 ∧ Short 4 g ∧ ∀ q, Short (2*d-4) q → p (g*q) i=0

def casesList : List (ℕ × ℕ) :=
  [(16,23),(14,19),(13,18),(13,17),(12,16),(12,15),(11,14),(10,13),(10,12),(9,11),(9,10),(8,9),(7,8),(7,7),(6,6)]

def linearize {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module F A] [Module F B]
    (f : A → B) (h : Additive f) : A →ₗ[F] B where
  toFun := f
  map_add' := h
  map_smul' t a := by
    have hz : f 0=0 := by have v := h 0 0; rw [zero_add] at v; exact add_eq_left.mp v.symm
    have two : ∀ t : F,t=0 ∨ t=1 := by decide
    rcases two t with rfl|rfl <;> simp [hz]

theorem code_of_pack {k n : ℕ} (hp : Pack k (n+1)) : Nonempty (Code (V k) k n) := by
  obtain ⟨e,p,⟨he,short,prod⟩,hp⟩ := hp
  let en := linearize e he
  let enc := en.codRestrict (D n) (fun u => mem_degreeLT.mpr ((degree_lt_iff_coeff_zero _ _).mpr (short u)))
  have inj : Function.Injective enc := by
    intro u v eq; funext j
    have ee : e u=e v := congrArg Subtype.val eq
    simpa only [prod,Pi.one_apply,mul_one] using congrArg (fun z => p (z*e 1) j) ee
  exact ⟨⟨enc,inj,LinearMap.id,Function.injective_id,fun j => (LinearMap.proj j).comp (linearize p hp),prod |> fun h j u v => h u v j⟩⟩

private def extend {w k : ℕ} (u : V k) (j : Fin w) : F :=
  if h : j.val<k then u ⟨j.val,h⟩ else 0
private theorem extend_add {k w : ℕ} (x y : V k) : extend (w:=w) (x+y)=extend x+extend y := by
  funext j; by_cases h : j.val<k <;> simp [extend,h]
private theorem extend_at {k w : ℕ} (le : k≤w) (x : V k) (j : Fin k) :
    extend x (j.castLE le)=x j := by simp [extend,j.isLt]

/-- Restrict to k independent measured coordinates, preserving their actual scalar decoders. -/
theorem normalize {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m n k : ℕ} (c : Code U m n) (hk : k≤finrank F U) :
    ∃ (e : V k → P) (p : P → V k) (pick : Fin k → Fin m),
      Works (n+1) e p ∧ Additive p ∧ ∀ a j,p a j=c.read (pick j) a := by
  obtain ⟨sel,t,ht⟩ := PackingCoordinates.select c.bits c.bits_inj
  let pick (j : Fin k) := sel (j.castLE hk)
  let u (x : V k) := t.symm (extend x)
  let e (x : V k) : P := c.enc (u x)
  let p (x : P) (j : Fin k) := c.read (pick j) x
  have readout (x : V k) (j : Fin k) : c.bits (u x) (pick j)=x j := by
    rw [←ht (u x) (j.castLE hk)]
    change (t (t.symm (extend x))) (j.castLE hk)=x j
    rw [t.apply_symm_apply,extend_at]
  refine ⟨e,p,pick,⟨?_,?_,?_⟩,?_,fun _ _ => rfl⟩
  · intro x y
    change (c.enc (t.symm (extend (x+y))):P)=_
    rw [extend_add,map_add,map_add]; rfl
  · intro x; exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp (c.enc (u x)).property)
  · intro x y j; exact (c.exact_prod (pick j) (u x) (u y)).trans (by rw [readout,readout])
  · intro x y; funext j; exact map_add (c.read (pick j)) x y

private def allowed (z : ℕ × ℕ) (r : ℕ) : Bool :=
  let n := z.2-1
  let k := z.1
  let low := k-(r+1)/2
  !(decide (4≤r ∧ r+2*k≤2*(n+1)+1 ∧ low≤n-r+1)) ||
    casesList.any (fun q => decide (q.2=n-r+1 ∧ q.1≤low))

private theorem numeric : casesList.all (fun z => (List.range 48).all (allowed z))=true := by decide

private theorem next {k n s r : ℕ} (h : (k,n+1)∈casesList) (r4 : 4≤r)
    (cap : r+2*k≤2*(n+1)+1) (loss : 2*k≤2*s+r+1) (dim : s≤n-r+1) :
    ∃ j, (j,n-r+1)∈casesList ∧ j≤s := by
  have hb : n≤22 := by
    simp only [casesList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    omega
  have step := List.all_eq_true.mp (List.all_eq_true.mp numeric _ h) r (List.mem_range.mpr (by omega))
  have low : k-(r+1)/2≤s := by omega
  have yes : 4≤r ∧ r+2*k≤2*(n+1)+1 ∧ k-(r+1)/2≤n-r+1 := by omega
  simp only [allowed,Nat.add_sub_cancel,yes] at step
  obtain ⟨z,hz,ok⟩ := List.any_eq_true.mp step
  have he : z.2=n-r+1 ∧ z.1≤k-(r+1)/2 := of_decide_eq_true ok
  exact ⟨z.1,by simpa only [←he.1,Prod.mk.eta] using hz,he.2.trans low⟩

theorem cubic_of_code {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m k n : ℕ} (c : Code U m n) (enough : k≤finrank F U) (floor : 3≤n)
    (small : ∀ i,width (c.read i) n n≤3) : Cubic k (n+1) := by
  obtain ⟨e,p,pick,hw,hp,atp⟩ := normalize c enough
  refine ⟨e,p,hw,hp,?_⟩
  intro i
  let r := width (c.read (pick i)) n n
  have small : r≤3 := small _
  obtain ⟨g,nz,deg,kill⟩ := annihilator (c.read (pick i)) n r rfl (by omega)
  have deg4 : g∈degreeLT F 4 := degreeLT_mono (by omega : r+1≤4) deg
  refine ⟨g,nz,(degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp deg4),?_⟩
  intro q hq; rw [atp]
  apply kill
  have hq' := mem_degreeLT.mpr ((degree_lt_iff_coeff_zero q (2*(n+1)-4)).mpr hq)
  exact degreeLT_mono (by omega : 2*(n+1)-4≤(2*n-r)+1) hq'

private theorem descend
    (n : ℕ) : ∀ {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      {m k}, (k,n+1)∈casesList → (c : Code U m n) → k≤finrank F U →
      ∃ q∈casesList,Cubic q.1 q.2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ m k target c enough
    have big : 4≤n ∧ n+1+1<2*k := by
      simp only [casesList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at target
      omega
    by_cases large : ∃ i : Fin m, 4≤width (c.read i) n n
    · obtain ⟨i,hi⟩ := large
      let r := width (c.read i) n n
      have cap := rank_cap c i
      change r+2*finrank F U≤2*(n+1)+1 at cap
      change 4≤r at hi
      have rn : r≤n := by omega
      obtain ⟨S,smaller,loss⟩ := shrink c i r rfl rn
      obtain ⟨j,target',enough'⟩ := next target hi (by omega) (by omega) (upper smaller)
      exact ih (n-r) (by omega) target' smaller enough'
    · exact ⟨(k,n+1),target,cubic_of_code c enough (by omega) (fun i => by
        have h : ¬4≤width (c.read i) n n := fun h => large ⟨i,h⟩
        omega)⟩

theorem reduction
    (h : Pack 16 23) : ∃ q∈casesList,Cubic q.1 q.2 := by
  obtain ⟨c⟩ := code_of_pack (n:=22) h
  exact descend 22 (k:=16) (by decide) c (by rw [finrank_fin_fun])
end
end PackingReduction

namespace CubicCap
open Module LinearMap Polynomial Apolar PackingReduction
noncomputable section
private def locator : P := (X^8-X)*(X^4-X)

private theorem dividesLocator (g : P) (nz : g≠0) (short : Short 4 g) : g ∣ locator*locator := by
  let a := g.coeff 0
  let b := g.coeff 1
  let c := g.coeff 2
  let d := g.coeff 3
  have rep : g=C a + C b*X^1 + C c*X^2 + C d*X^3 := by
    ext j
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    by_cases small : j<4
    · interval_cases j <;> simp [a,b,c,d]
    · have h0 : j≠0 := by omega
      have h1 : j≠1 := by omega
      have h2 : j≠2 := by omega
      have h3 : j≠3 := by omega
      simp [short j (by omega),h0,h1,h2,h3,Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3]
  have binary : ∀ x : F,x=0 ∨ x=1 := by decide
  have two : (2:P)=0 := CharP.cast_eq_zero P 2
  have three : (3:P)=1 := by calc
    (3:P)=2+1 := by norm_num
    _ = 1 := by rw [two,zero_add]
  have four : (4:P)=0 := by calc
    (4:P)=2+2 := by norm_num
    _ = 0 := by rw [two,zero_add]
  rw [rep] at nz ⊢
  rcases binary a with ha|ha <;> rcases binary b with hb|hb <;>
    rcases binary c with hc|hc <;> rcases binary d with hd|hd <;>
    simp only [ha,hb,hc,hd,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,pow_one] at nz ⊢
  case' inl.inl.inl.inl => exact (nz rfl).elim
  case' inl.inl.inl.inr => refine ⟨X+X^7+X^15+X^21,?_⟩
  case' inl.inl.inr.inl => refine ⟨X^2+X^8+X^16+X^22,?_⟩
  case' inl.inl.inr.inr => refine ⟨X^2+X^3+X^4+X^5+X^6+X^7+X^16+X^17+X^18+X^19+X^20+X^21,?_⟩
  case' inl.inr.inl.inl => refine ⟨X^3+X^9+X^17+X^23,?_⟩
  case' inl.inr.inl.inr => refine ⟨X^3+X^5+X^7+X^17+X^19+X^21,?_⟩
  case' inl.inr.inr.inl => refine ⟨X^3+X^4+X^5+X^6+X^7+X^8+X^17+X^18+X^19+X^20+X^21+X^22,?_⟩
  case' inl.inr.inr.inr => refine ⟨X^3+X^4+X^6+X^7+X^17+X^18+X^20+X^21,?_⟩
  case' inr.inl.inl.inl => refine ⟨X^4+X^10+X^18+X^24,?_⟩
  case' inr.inl.inl.inr => refine ⟨X^4+X^7+X^18+X^21,?_⟩
  case' inr.inl.inr.inl => refine ⟨X^4+X^6+X^8+X^18+X^20+X^22,?_⟩
  case' inr.inl.inr.inr => refine ⟨X^4+X^6+X^7+X^8+X^10+X^11+X^12+X^15+X^17+X^19+X^20+X^21,?_⟩
  case' inr.inr.inl.inl => refine ⟨X^4+X^5+X^6+X^7+X^8+X^9+X^18+X^19+X^20+X^21+X^22+X^23,?_⟩
  case' inr.inr.inl.inr => refine ⟨X^4+X^5+X^6+X^8+X^10+X^13+X^14+X^15+X^17+X^18+X^19+X^21,?_⟩
  case' inr.inr.inr.inl => refine ⟨X^4+X^5+X^7+X^8+X^18+X^19+X^21+X^22,?_⟩
  case' inr.inr.inr.inr => refine ⟨X^4+X^5+X^8+X^9+X^10+X^11+X^12+X^13+X^14+X^15+X^16+X^17+X^20+X^21,?_⟩
  all_goals unfold locator; ring_nf <;> simp only [two,three,four,mul_zero,mul_one,add_zero,zero_add,sub_zero]

private theorem locatorMonic : locator.Monic :=
  (monic_X_pow_sub (show (X:P).degree < (8:ℕ) by rw [degree_X]; decide)).mul
    (monic_X_pow_sub (show (X:P).degree < (4:ℕ) by rw [degree_X]; decide))

/-- Two top coefficients and twelve coefficients of remainder distinguish every input. -/
theorem cubicCap {k d : ℕ} (min : 3≤d) (h : Cubic k d) : k≤14 := by
  obtain ⟨e,p,⟨he,short,prod⟩,hp,rec⟩ := h
  let E := PackingReduction.linearize e he
  let low := ((toFn 12).comp (linearize (fun q : P => q %ₘ locator) add_modByMonic)).comp E
  let top := ((lcoeff F (d-1)).comp E).prod ((lcoeff F (d-2)).comp E)
  let code := low.prod top
  have locdeg : locator.degree=12 := by
    unfold locator
    rw [degree_mul,degree_sub_eq_left_of_degree_lt,degree_sub_eq_left_of_degree_lt] <;> norm_num
  have inject : Function.Injective code := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have low0 : low x=0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have top0 : top x=0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    have u1 : (e x).coeff (d-1)=0 := congrArg Prod.fst top0
    have u2 : (e x).coeff (d-2)=0 := congrArg Prod.snd top0
    have rem : e x %ₘ locator=0 := by
      ext j; rw [coeff_zero]
      by_cases hj : j<12
      · exact congrFun low0 ⟨j,hj⟩
      · have deg := degree_modByMonic_lt (e x) locatorMonic
        rw [locdeg] at deg
        exact (degree_lt_iff_coeff_zero _ 12).mp deg j (by omega)
    have dvd := (modByMonic_eq_zero_iff_dvd locatorMonic).mp rem
    have shorter (j : ℕ) (hj : d-2≤j) : (e x).coeff j=0 := by
      by_cases b : d≤j
      · exact short x j b
      · rcases (show j=d-2 ∨ j=d-1 by omega) with rfl|rfl <;> assumption
    have total : (e x*e x).degree < ((2*d-4 : ℕ) : WithBot ℕ) := by
      by_cases zero : e x=0
      · simp [zero]
      have de := (degree_lt_iff_coeff_zero _ (d-2)).mpr shorter
      rw [degree_eq_natDegree zero] at de
      have de' : (e x).natDegree<d-2 := WithBot.coe_lt_coe.mp de
      rw [degree_eq_natDegree (mul_ne_zero zero zero),natDegree_mul zero zero]
      exact WithBot.coe_lt_coe.mpr (show (e x).natDegree+(e x).natDegree<2*d-4 by omega)
    change x=0; funext i
    obtain ⟨g,nz,sg,kill⟩ := rec i
    obtain ⟨q,hq⟩ := dvd_trans (dividesLocator g nz sg) (mul_dvd_mul dvd dvd)
    have bound : Short (2*d-4) q := by
      by_cases z : q=0
      · simp [z,Short]
      apply (degree_lt_iff_coeff_zero _ _).mp
      rw [hq,degree_mul] at total
      exact lt_of_le_of_lt (by
        rw [degree_eq_natDegree nz,degree_eq_natDegree z]
        exact WithBot.coe_le_coe.mpr (show q.natDegree≤g.natDegree+q.natDegree by omega)) total
    have bit := kill q bound
    rw [←hq,prod] at bit
    exact (mul_eq_zero.mp bit).elim id id
  have dimension := LinearMap.finrank_le_finrank_of_injective inject
  simpa only [V,finrank_fin_fun,finrank_prod,finrank_self] using dimension

end
end CubicCap

namespace PackingEndpoint
open Module LinearMap Polynomial Apolar PackingShorten PackingReduction

/-- Proper residual cases, listed as (channel count, coefficient width). -/
def smaller : List (ℕ × ℕ) :=
  [(14,19),(13,18),(13,17),(12,16),(12,15),(11,14),(10,13),(10,12),(9,11),(9,10),(8,9),(7,8),(7,7),(6,6)]

def DescentLaw := ∀ k n, 3≤n → n+3≤2*k → Pack k (n+1) →
  Cubic k (n+1) ∨ ∃ r s, 4≤r ∧ r≤n ∧ r+2*k≤2*(n+1)+1 ∧
    2*k≤2*s+r+1 ∧ s≤n-r+1 ∧ Pack s (n-r+1)

theorem split : DescentLaw := by
  intro k n hn hk h
  obtain ⟨c⟩ := code_of_pack (n:=n) h
  by_cases large : ∃ i : Fin k, 4≤width (c.read i) n n
  · obtain ⟨i,hi⟩ := large
    let r := width (c.read i) n n
    have cap := rank_cap c i
    change r+2*finrank F (V k)≤2*(n+1)+1 at cap
    rw [finrank_fin_fun] at cap
    have rn : r≤n := by omega
    obtain ⟨S,sub,loss⟩ := shrink c i r rfl rn
    rw [finrank_fin_fun] at loss
    obtain ⟨e,p,_,hw,ha,_⟩ := normalize sub (le_refl (finrank F S))
    exact Or.inr ⟨r,finrank F S,hi,rn,cap,loss,upper sub,e,p,hw,ha⟩
  · exact Or.inl (cubic_of_code c (by rw [finrank_fin_fun]) hn (fun i => by
      have h : ¬4≤width (c.read i) n n := fun h => large ⟨i,h⟩
      omega))

theorem finiteWindow
    (h : Pack 16 23) : ∃ q∈smaller,Cubic q.1 q.2 := by
  obtain ⟨q,mem,hc⟩ := reduction h
  change q∈(16,23)::smaller at mem
  rcases List.mem_cons.mp mem with rfl|hs
  · have limit := CubicCap.cubicCap (by decide : 3≤23) hc
    omega
  · exact ⟨q,hs,hc⟩
end PackingEndpoint

namespace PackingAnswer
open PackingReduction
def CubicCapBound := ∀ k d, 3≤d → Cubic k d → k≤14
theorem result : PackingEndpoint.DescentLaw ∧ CubicCapBound ∧
    (Pack 16 23 → ∃ q∈PackingEndpoint.smaller,Cubic q.1 q.2) :=
  ⟨PackingEndpoint.split,fun _ _ => CubicCap.cubicCap,PackingEndpoint.finiteWindow⟩
end PackingAnswer

end B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914

namespace B_5de1725c22113e88752f01172a8b1971e54581f9
namespace Contribution

set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open Polynomial Finset
open _root_.B_b0bd905b166d281e2fa61a95773a0d5413c0e3513aabea5418a32b5e0ceca79f.GapOne
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction

noncomputable section

lemma embedding_apply (u : GapOne.V 5) :
    GapOne.embedding u = ∑ i : Fin 5, u i • GapOne.synth 7 (GapOne.basis i) := by
  simp [GapOne.embedding, LinearMap.sum_apply, LinearMap.smulRight_apply]

lemma basis_bit6 (i : Fin 5) : (GapOne.basis i).getLsbD 6 = false := by
  fin_cases i <;> decide

lemma basis_product (i j k : Fin 5) :
    GapOne.projection (GapOne.synth 7 (GapOne.basis i) * GapOne.synth 7 (GapOne.basis j)) k =
      if i = j then (if i = k then 1 else 0) else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

lemma multiply (u v : GapOne.V 5) (k : Fin 5) :
    GapOne.projection (GapOne.embedding u * GapOne.embedding v) k = u k * v k := by
  simp only [embedding_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, basis_product]
  simp [mul_ite, mul_comm]

lemma short_embedding (u : GapOne.V 5) : PackingReduction.Short 6 (GapOne.embedding u) := by
  intro j hj
  rw [embedding_apply]
  simp only [Polynomial.coeff_sum, Polynomial.coeff_smul, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hcoef : (GapOne.synth 7 (GapOne.basis i)).coeff j = 0 := by
    rw [GapOne.synth_coeff 7 (GapOne.basis i) j]
    by_cases h7 : j < 7
    · have h6 : j = 6 := by omega
      rw [if_pos h7, h6]
      simp [GapOne.scalar, basis_bit6 i]
    · rw [if_neg h7]
  simp [hcoef]

def annBits : Array (BitVec 4) := #[10, 15, 7, 11, 11]

def ann (i : Fin 5) : P := GapOne.synth 4 (annBits.getD i.val 0)

lemma ann_short (i : Fin 5) : PackingReduction.Short 4 (ann i) := by
  intro j hj
  rw [ann, GapOne.synth_coeff 4 (annBits.getD i.val 0) j]
  have h4 : ¬ j < 4 := by omega
  simp [h4]

lemma ann_ne_zero (i : Fin 5) : ann i ≠ 0 := by
  fin_cases i <;> decide

lemma mono_zero_0 (j : Fin 5) (k : Fin 8) :
    GapOne.projection (ann 0 * X (k : Nat)) j = 0 := by
  fin_cases j <;> fin_cases k <;> decide

lemma mono_zero_1 (j : Fin 5) (k : Fin 8) :
    GapOne.projection (ann 1 * X (k : Nat)) j = 0 := by
  fin_cases j <;> fin_cases k <;> decide

lemma mono_zero_2 (j : Fin 5) (k : Fin 8) :
    GapOne.projection (ann 2 * X (k : Nat)) j = 0 := by
  fin_cases j <;> fin_cases k <;> decide

lemma mono_zero_3 (j : Fin 5) (k : Fin 8) :
    GapOne.projection (ann 3 * X (k : Nat)) j = 0 := by
  fin_cases j <;> fin_cases k <;> decide

lemma mono_zero_4 (j : Fin 5) (k : Fin 8) :
    GapOne.projection (ann 4 * X (k : Nat)) j = 0 := by
  fin_cases j <;> fin_cases k <;> decide

lemma mono_zero (i j : Fin 5) (k : Fin 8) :
    GapOne.projection (ann i * X (k : Nat)) j = 0 := by
  fin_cases i
  · exact mono_zero_0 j k
  · exact mono_zero_1 j k
  · exact mono_zero_2 j k
  · exact mono_zero_3 j k
  · exact mono_zero_4 j k

lemma q_eq_sum (q : P) (hq : PackingReduction.Short 8 q) :
    q = ∑ k in Finset.range 8, q.coeff k • (X ^ k : P) := by
  ext n
  rw [Polynomial.coeff_sum]
  simp only [Polynomial.coeff_smul, Polynomial.coeff_X_pow]
  by_cases hn : n < 8
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b hb hbn
      simp [hbn]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hn)).elim
  · have hq0 : q.coeff n = 0 := hq n (by omega)
    simp [hn, hq0]

lemma annihilator (i j : Fin 5) (q : P) (hq : PackingReduction.Short 8 q) :
    GapOne.projection (ann i * q) j = 0 := by
  rw [q_eq_sum q hq]
  simp only [mul_sum, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro k hk
  rw [mul_smul_comm]
  rw [map_smul]
  rw [mono_zero i j k]
  simp

theorem result : _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction.Cubic 5 6 := by
  refine ⟨GapOne.embedding, GapOne.projection, ?_, GapOne.projection.map_add, ?_⟩
  · refine ⟨GapOne.embedding.map_add, ?_, ?_⟩
    · intro u
      exact short_embedding u
    · intro u v i
      exact multiply u v i
  · intro i
    refine ⟨ann i, ann_ne_zero i, ann_short i, ?_⟩
    intro q hq
    exact annihilator i i q hq

end

end Contribution

end B_5de1725c22113e88752f01172a8b1971e54581f9
