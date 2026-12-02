import Sunflower.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Successive Lagrange Interpolation for Staircase $k$-Sunflower Testers

Clean-room formalization of the successive interpolation construction:
for every $k \ge 1$, alphabet size $D \ge 1$, and any field $K$ with an injective embedding
`val : Fin D → K` (in particular `Nat.cast : Fin D → K` over any field of characteristic `0`),
there exists a local $k$-sunflower tester `q : (Fin k → Fin D) → K` such that:
1. `q a = 1` whenever `a` is monochromatic,
2. `q a ≠ 0` whenever `a` is rainbow,
3. `q a = 0` whenever `a` is neither monochromatic nor rainbow,
4. `q` admits a polynomial-slice decomposition of staircase profile `(0, 1, 2, ..., k - 1)`.
-/

namespace Sunflower

open scoped BigOperators
open Polynomial

section Interpolation

variable {K : Type*} [Field K] {D : ℕ}

/-- Prefix rainbow predicate: the first `h + 1` entries `a 0, ..., a h` are pairwise distinct. -/
def PrefixRainbow {k : ℕ} (h : ℕ) (a : Fin k → Fin D) : Prop :=
  ∀ i j : Fin k, i.val ≤ h → j.val ≤ h → a i = a j → i = j

instance {k : ℕ} (h : ℕ) (a : Fin k → Fin D) : Decidable (PrefixRainbow h a) := by
  unfold PrefixRainbow; infer_instance

/-- Indicator `e_{a₀}(t) = 1` if `t = a₀`, else `0`. -/
def eqInd (a₀ t : Fin D) : K :=
  if t = a₀ then 1 else 0

/-- Tail monochromatic indicator `Δ_h(a) = ∏_{i ≥ h} 1_{a i = a 0}`. -/
def deltaTail {k : ℕ} (hk : 0 < k) (h : ℕ) (a : Fin k → Fin D) : K :=
  ∏ i : Fin k, if h ≤ i.val then eqInd (a ⟨0, hk⟩) (a i) else 1

/-- The Lagrange interpolation polynomial at stage `h` (`1 ≤ h < k`):
if `(a 0, ..., a (h-1))` is rainbow, `P_h(a; t) = ∏_{1 ≤ i < h} (t - val(a i)) / (val(a 0) - val(a i))`,
and `0` otherwise. -/
noncomputable def stagePoly {k : ℕ} (hk : 0 < k) (val : Fin D → K)
    (h : ℕ) (a : Fin k → Fin D) : K[X] :=
  if PrefixRainbow (h - 1) a then
    ∏ i ∈ Finset.univ.filter (fun i : Fin k => 1 ≤ i.val ∧ i.val < h),
      C ((val (a ⟨0, hk⟩) - val (a i))⁻¹) * (X - C (val (a i)))
  else 0

lemma stagePoly_natDegree_lt {k : ℕ} (hk : 0 < k) (val : Fin D → K)
    {h : ℕ} (hh : 1 ≤ h) (a : Fin k → Fin D) :
    (stagePoly hk val h a).natDegree < h := by
  unfold stagePoly
  split_ifs with hpre
  · let S := Finset.univ.filter (fun i : Fin k => 1 ≤ i.val ∧ i.val < h)
    have hdeg_le : (∏ i ∈ S, C ((val (a ⟨0, hk⟩) - val (a i))⁻¹) * (X - C (val (a i)))).natDegree ≤
        ∑ i ∈ S, (C ((val (a ⟨0, hk⟩) - val (a i))⁻¹) * (X - C (val (a i)))).natDegree :=
      Polynomial.natDegree_prod_le S _
    have hterm : ∀ i ∈ S,
        (C ((val (a ⟨0, hk⟩) - val (a i))⁻¹) * (X - C (val (a i)))).natDegree ≤ 1 := by
      intro i _
      calc (C ((val (a ⟨0, hk⟩) - val (a i))⁻¹) * (X - C (val (a i)))).natDegree
          ≤ (C ((val (a ⟨0, hk⟩) - val (a i))⁻¹)).natDegree + (X - C (val (a i))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by
            simp only [natDegree_C, zero_add]
            exact natDegree_X_sub_C_le _
        _ = 1 := by norm_num
    have hsum_le : ∑ i ∈ S, (C ((val (a ⟨0, hk⟩) - val (a i))⁻¹) * (X - C (val (a i)))).natDegree ≤
        S.card := by
      calc ∑ i ∈ S, _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum hterm
        _ = S.card := by simp
    have hcard : S.card ≤ h - 1 := by
      have hinj : Finset.image Fin.val S ⊆ Finset.Ico 1 h := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hmem := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr hmem
      have h1 : S.card = (Finset.image Fin.val S).card :=
        (Finset.card_image_of_injective S Fin.val_injective).symm
      rw [h1]
      exact (Finset.card_le_card hinj).trans (by simp)
    have hlt : (∏ i ∈ S, C ((val (a ⟨0, hk⟩) - val (a i))⁻¹) * (X - C (val (a i)))).natDegree < h := by
      omega
    exact hlt
  · simp; omega

lemma stagePoly_depends_only_lt {k : ℕ} (hk : 0 < k) (val : Fin D → K)
    {h : ℕ} (a b : Fin k → Fin D) (hab : ∀ l : Fin k, l.val < h → a l = b l) :
    stagePoly hk val h a = stagePoly hk val h b := by
  unfold stagePoly
  have hpre_iff : PrefixRainbow (h - 1) a ↔ PrefixRainbow (h - 1) b := by
    by_cases hh0 : h = 0
    · subst hh0
      constructor <;> intro hpr i j hi hj hEq
      · have hi0 : i = j := Fin.ext (by omega)
        exact hi0
      · have hi0 : i = j := Fin.ext (by omega)
        exact hi0
    · constructor <;> intro hpr i j hi hj hEq
      · apply hpr i j hi hj
        rw [hab i (by omega), hab j (by omega)]; exact hEq
      · apply hpr i j hi hj
        rw [← hab i (by omega), ← hab j (by omega)]; exact hEq
  by_cases ha : PrefixRainbow (h - 1) a
  · have hb : PrefixRainbow (h - 1) b := hpre_iff.mp ha
    simp only [ha, hb, ite_true]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi_lt : i.val < h := (Finset.mem_filter.mp hi).2.2
    have h0_lt : (⟨0, hk⟩ : Fin k).val < h := by
      have := (Finset.mem_filter.mp hi).2.1
      dsimp; omega
    rw [hab ⟨0, hk⟩ h0_lt, hab i hi_lt]
  · have hb : ¬ PrefixRainbow (h - 1) b := fun h => ha (hpre_iff.mpr h)
    simp only [ha, hb, ite_false]

lemma stagePoly_eval_at_zero {k : ℕ} (hk : 0 < k) {val : Fin D → K}
    (hval : Function.Injective val) {h : ℕ} (hh : 1 ≤ h)
    (a : Fin k → Fin D) (hpre : PrefixRainbow (h - 1) a) :
    (stagePoly hk val h a).eval (val (a ⟨0, hk⟩)) = 1 := by
  unfold stagePoly
  simp only [hpre, ite_true, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  refine Finset.prod_eq_one (fun i hi => ?_)
  have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
  have hne_idx : (⟨0, hk⟩ : Fin k) ≠ i := by
    intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
  have hne_a : a ⟨0, hk⟩ ≠ a i := by
    intro hEq
    exact hne_idx (hpre ⟨0, hk⟩ i (by dsimp; omega) (by omega) hEq)
  have hne_v : val (a ⟨0, hk⟩) - val (a i) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne_a (hval h))
  exact inv_mul_cancel₀ hne_v

lemma stagePoly_eval_at_earlier {k : ℕ} (hk : 0 < k) (val : Fin D → K)
    {h : ℕ} (a : Fin k → Fin D) (hpre : PrefixRainbow (h - 1) a)
    {i : Fin k} (hi1 : 1 ≤ i.val) (hi2 : i.val < h) :
    (stagePoly hk val h a).eval (val (a i)) = 0 := by
  unfold stagePoly
  simp only [hpre, ite_true, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  refine Finset.prod_eq_zero (i := i) ?_ ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1, hi2⟩
  · simp

lemma stagePoly_eval_ne_zero_of_fresh {k : ℕ} (hk : 0 < k) {val : Fin D → K}
    (hval : Function.Injective val) {h : ℕ} (hh : 1 ≤ h)
    (a : Fin k → Fin D) (hpre : PrefixRainbow (h - 1) a)
    (t : Fin D) (ht : ∀ i : Fin k, i.val < h → t ≠ a i) :
    (stagePoly hk val h a).eval (val t) ≠ 0 := by
  unfold stagePoly
  simp only [hpre, ite_true, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  refine Finset.prod_ne_zero_iff.mpr (fun i hi => ?_)
  have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
  have hne_idx : (⟨0, hk⟩ : Fin k) ≠ i := by
    intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
  have hne_a : a ⟨0, hk⟩ ≠ a i :=
    fun hEq => hne_idx (hpre ⟨0, hk⟩ i (by dsimp; omega) (by omega) hEq)
  have h1' : (val (a ⟨0, hk⟩) - val (a i))⁻¹ ≠ 0 :=
    inv_ne_zero (sub_ne_zero.mpr (fun h => hne_a (hval h)))
  have h2' : val t - val (a i) ≠ 0 :=
    sub_ne_zero.mpr (fun h => ht i h2 (hval h))
  exact mul_ne_zero h1' h2'

/-- Inductive remainder `R_h(a)`: `R_0 = 1`, `R_h = R_{h-1} * (e_{a_0}(a_h) - P_h(a; val(a_h)))`. -/
noncomputable def remFun {k : ℕ} (hk : 0 < k) (val : Fin D → K) :
    ∀ h : ℕ, h < k → (Fin k → Fin D) → K
  | 0, _, _ => 1
  | h + 1, hh, a =>
      remFun hk val h (Nat.lt_of_succ_lt hh) a *
        (eqInd (a ⟨0, hk⟩) (a ⟨h + 1, hh⟩) -
          (stagePoly hk val (h + 1) a).eval (val (a ⟨h + 1, hh⟩)))

lemma remFun_depends_only_le {k : ℕ} (hk : 0 < k) (val : Fin D → K) :
    ∀ (h : ℕ) (hh : h < k) (a b : Fin k → Fin D),
      (∀ l : Fin k, l.val ≤ h → a l = b l) →
      remFun hk val h hh a = remFun hk val h hh b
  | 0, _, _, _, _ => rfl
  | h + 1, hh, a, b, hab => by
    simp only [remFun]
    have hrec := remFun_depends_only_le hk val h (Nat.lt_of_succ_lt hh) a b
      (fun l hl => hab l (Nat.le_succ_of_le hl))
    have h0 : a ⟨0, hk⟩ = b ⟨0, hk⟩ := hab ⟨0, hk⟩ (Nat.zero_le _)
    have hh' : a ⟨h + 1, hh⟩ = b ⟨h + 1, hh⟩ := hab ⟨h + 1, hh⟩ le_rfl
    have hpoly : stagePoly hk val (h + 1) a = stagePoly hk val (h + 1) b :=
      stagePoly_depends_only_lt hk val a b (fun l hl => hab l (Nat.le_of_lt hl))
    rw [hrec, h0, hh', hpoly]

lemma remFun_ne_zero_iff {k : ℕ} (hk : 0 < k) {val : Fin D → K}
    (hval : Function.Injective val) :
    ∀ (h : ℕ) (hh : h < k) (a : Fin k → Fin D),
      remFun hk val h hh a ≠ 0 ↔ PrefixRainbow h a
  | 0, _, a => by
    simp only [remFun, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    intro i j hi hj _
    exact Fin.ext (by omega)
  | h + 1, hh, a => by
    simp only [remFun, mul_ne_zero_iff]
    have ih := remFun_ne_zero_iff hk hval h (Nat.lt_of_succ_lt hh) a
    rw [ih]
    constructor
    · rintro ⟨hpre, hdiff⟩ i j hi hj hEq
      by_cases hi' : i.val ≤ h
      · by_cases hj' : j.val ≤ h
        · exact hpre i j hi' hj' hEq
        · have hjeq : j = ⟨h + 1, hh⟩ := Fin.ext (show j.val = h + 1 by omega)
          subst hjeq
          exfalso; apply hdiff
          by_cases hi0 : i.val = 0
          · have hieq : i = ⟨0, hk⟩ := Fin.ext hi0
            subst hieq
            rw [← hEq]
            simp only [eqInd, ite_true]
            rw [stagePoly_eval_at_zero hk hval (Nat.succ_pos h) a hpre, sub_self]
          · have hi1 : 1 ≤ i.val := by omega
            have hne0 : a ⟨h + 1, hh⟩ ≠ a ⟨0, hk⟩ := by
              intro h0
              have := hpre i ⟨0, hk⟩ hi' (by dsimp; omega) (hEq.trans h0)
              have := congrArg Fin.val this; dsimp at this; omega
            simp only [eqInd, hne0, ite_false]
            rw [← hEq, stagePoly_eval_at_earlier hk val (h := h + 1) a hpre hi1 (by omega), sub_self]
      · have hieq : i = ⟨h + 1, hh⟩ := Fin.ext (show i.val = h + 1 by omega)
        subst hieq
        by_cases hj' : j.val ≤ h
        · exfalso; apply hdiff
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, hk⟩ := Fin.ext hj0
            subst hjeq
            rw [hEq]
            simp only [eqInd, ite_true]
            rw [stagePoly_eval_at_zero hk hval (Nat.succ_pos h) a hpre, sub_self]
          · have hj1 : 1 ≤ j.val := by omega
            have hne0 : a ⟨h + 1, hh⟩ ≠ a ⟨0, hk⟩ := by
              intro h0
              have := hpre j ⟨0, hk⟩ hj' (by dsimp; omega) (hEq.symm.trans h0)
              have := congrArg Fin.val this; dsimp at this; omega
            simp only [eqInd, hne0, ite_false]
            rw [hEq, stagePoly_eval_at_earlier hk val (h := h + 1) a hpre hj1 (by omega), sub_self]
        · exact Fin.ext (show (⟨h + 1, hh⟩ : Fin k).val = j.val by dsimp; omega)
    · intro hpre1
      have hpre : PrefixRainbow h a := fun i j hi hj =>
        hpre1 i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj)
      refine ⟨hpre, ?_⟩
      have hfresh : ∀ i : Fin k, i.val < h + 1 → a ⟨h + 1, hh⟩ ≠ a i := by
        intro i hi hEq
        have := hpre1 ⟨h + 1, hh⟩ i le_rfl (by omega) hEq
        have := congrArg Fin.val this; dsimp at this; omega
      have hne0 : a ⟨h + 1, hh⟩ ≠ a ⟨0, hk⟩ := hfresh ⟨0, hk⟩ (Nat.succ_pos h)
      simp only [eqInd, hne0, ite_false, zero_sub, neg_ne_zero]
      exact stagePoly_eval_ne_zero_of_fresh hk hval (Nat.succ_pos h) a hpre _ hfresh

/-- Main successive interpolation identity for `h < k`. -/
lemma deltaTail_step {k : ℕ} (hk : 0 < k) {h : ℕ} (hh : h + 1 < k) (a : Fin k → Fin D) :
    deltaTail (K := K) hk (h + 1) a =
      eqInd (a ⟨0, hk⟩) (a ⟨h + 1, hh⟩) * deltaTail (K := K) hk (h + 2) a := by
  unfold deltaTail
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨h + 1, hh⟩ : Fin k))]
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k => if h + 2 ≤ i.val then eqInd (a ⟨0, hk⟩) (a i) else 1)
    (Finset.mem_univ (⟨h + 1, hh⟩ : Fin k))]
  have h1 : h + 1 ≤ (⟨h + 1, hh⟩ : Fin k).val := le_rfl
  have h2 : ¬ (h + 2 ≤ (⟨h + 1, hh⟩ : Fin k).val) := by dsimp; omega
  simp only [h1, h2, ite_true, ite_false, one_mul]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hne : i ≠ ⟨h + 1, hh⟩ := (Finset.mem_erase.mp hi).1
  have hval_ne : i.val ≠ h + 1 := fun hEq => hne (Fin.ext hEq)
  by_cases hge : h + 1 ≤ i.val
  · have hge2 : h + 2 ≤ i.val := by omega
    simp [hge, hge2]
  · have hnge2 : ¬ (h + 2 ≤ i.val) := by omega
    simp [hge, hnge2]

/-- Existence of the staircase polynomial-slice $k$-sunflower tester of profile `(0, 1, ..., k-1)`
for all `k ≥ 2`. -/
theorem exists_staircase_tester {k : ℕ} (hk2 : 2 ≤ k) {val : Fin D → K}
    (hval : Function.Injective val) :
    ∃ q : (Fin k → Fin D) → K,
      (∀ a, IsMonochromatic a → q a = 1) ∧
      (∀ a, IsRainbow a → q a ≠ 0) ∧
      VanishesOffSunflower q ∧
      HasPolySliceDecomp val q (fun i => i.val) := by
  have hk : 0 < k := by omega
  -- Define F_i_j for i : Fin k, j : Fin i.val
  let F : ∀ i : Fin k, Fin i.val → (Fin k → Fin D) → K :=
    fun i j a =>
      if hi : 0 < i.val then
        remFun hk val (i.val - 1) (by omega) a *
          (stagePoly hk val i.val a).coeff j.val *
          deltaTail hk (i.val + 1) a
      else 0
  let q : (Fin k → Fin D) → K :=
    fun a => deltaTail hk 1 a - remFun hk val (k - 1) (by omega) a
  -- Key inductive identity: for every h < k,
  -- deltaTail 1 a = (∑ i with i.val ≤ h, ∑ j : Fin i.val, val(a i)^j * F i j a) + remFun h a * deltaTail (h+1) a
  have hind : ∀ (h : ℕ) (hh : h < k) (a : Fin k → Fin D),
      deltaTail (K := K) hk 1 a =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val ≤ h),
          ∑ j : Fin i.val, (val (a i)) ^ (j : ℕ) * F i j a) +
        remFun hk val h hh a * deltaTail (K := K) hk (h + 1) a := by
    intro h
    induction h with
    | zero =>
      intro hh a
      have hfilt : Finset.univ.filter (fun i : Fin k => i.val ≤ 0) = {⟨0, hk⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      simp [remFun]
    | succ h ih =>
      intro hh a
      have hh' : h < k := Nat.lt_of_succ_lt hh
      rw [ih hh' a]
      have hfilt : Finset.univ.filter (fun i : Fin k => i.val ≤ h + 1) =
          insert ⟨h + 1, hh⟩ (Finset.univ.filter (fun i : Fin k => i.val ≤ h)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨h + 1, hh⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k => i.val ≤ h) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem]
      have hstage_sum :
          (∑ j : Fin (⟨h + 1, hh⟩ : Fin k).val,
            (val (a ⟨h + 1, hh⟩)) ^ (j : ℕ) * F ⟨h + 1, hh⟩ j a) =
          remFun hk val h hh' a *
            (stagePoly hk val (h + 1) a).eval (val (a ⟨h + 1, hh⟩)) *
            deltaTail hk (h + 2) a := by
        have hpos : 0 < (⟨h + 1, hh⟩ : Fin k).val := Nat.succ_pos h
        have heval : (stagePoly hk val (h + 1) a).eval (val (a ⟨h + 1, hh⟩)) =
            ∑ j : Fin (h + 1), (stagePoly hk val (h + 1) a).coeff j.val *
              (val (a ⟨h + 1, hh⟩)) ^ (j : ℕ) := by
          rw [Polynomial.eval_eq_sum_range' (stagePoly_natDegree_lt hk val (Nat.succ_pos h) a)]
          rw [← Fin.sum_univ_eq_sum_range]
        rw [heval, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [F, hpos, dite_true, Nat.add_sub_cancel]
        ring
      rw [hstage_sum]
      rw [deltaTail_step hk hh a]
      simp only [remFun]
      ring
  have hdelta_zero_of_not_mono : ∀ a : Fin k → Fin D, ¬ IsMonochromatic a →
      deltaTail (K := K) hk 1 a = 0 := by
    intro a hnotmono
    have hex : ∃ i : Fin k, 1 ≤ i.val ∧ a i ≠ a ⟨0, hk⟩ := by
      by_contra hall
      push Not at hall
      apply hnotmono
      intro i j
      have hi : a i = a ⟨0, hk⟩ := by
        by_cases h0 : i.val = 0
        · rw [show i = ⟨0, hk⟩ from Fin.ext h0]
        · exact hall i (by omega)
      have hj : a j = a ⟨0, hk⟩ := by
        by_cases h0 : j.val = 0
        · rw [show j = ⟨0, hk⟩ from Fin.ext h0]
        · exact hall j (by omega)
      exact hi.trans hj.symm
    rcases hex with ⟨i, hi1, hne⟩
    unfold deltaTail
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi1, eqInd, hne]
  have hpre_iff_rain : ∀ a : Fin k → Fin D, PrefixRainbow (k - 1) a ↔ IsRainbow a := by
    intro a
    constructor
    · intro hpr i j hEq
      exact hpr i j (by omega) (by omega) hEq
    · intro hrain i j _ _ hEq
      exact hrain hEq
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · -- Monochromatic: q a = 1
    intro a hmono
    dsimp only [q]
    have hdelta : deltaTail (K := K) hk 1 a = 1 := by
      unfold deltaTail
      refine Finset.prod_eq_one (fun i _ => ?_)
      split_ifs
      · simp [eqInd, hmono i ⟨0, hk⟩]
      · rfl
    have hrem : remFun hk val (k - 1) (by omega) a = 0 := by
      by_contra hne
      have hrain : IsRainbow a :=
        (hpre_iff_rain a).mp ((remFun_ne_zero_iff hk hval (k - 1) (by omega) a).mp hne)
      have h01 := hrain (hmono ⟨0, hk⟩ ⟨1, by omega⟩)
      have := congrArg Fin.val h01; dsimp at this; omega
    rw [hdelta, hrem, sub_zero]
  · -- Rainbow: q a ≠ 0
    intro a hrain
    dsimp only [q]
    have hnotmono : ¬ IsMonochromatic a := by
      intro hmono
      have h01 := hrain (hmono ⟨0, hk⟩ ⟨1, by omega⟩)
      have := congrArg Fin.val h01; dsimp at this; omega
    rw [hdelta_zero_of_not_mono a hnotmono, zero_sub, neg_ne_zero]
    exact (remFun_ne_zero_iff hk hval (k - 1) (by omega) a).mpr ((hpre_iff_rain a).mpr hrain)
  · -- Off-sunflower: q a = 0
    intro a hnotmono hnotrain
    dsimp only [q]
    rw [hdelta_zero_of_not_mono a hnotmono]
    have hrem0 : remFun hk val (k - 1) (by omega) a = 0 := by
      by_contra hne
      exact hnotrain ((hpre_iff_rain a).mp ((remFun_ne_zero_iff hk hval (k - 1) (by omega) a).mp hne))
    rw [hrem0, sub_zero]
  · -- HasPolySliceDecomp val q (fun i => i.val)
    refine ⟨F, ?_, ?_⟩
    · intro i j a b hab
      dsimp only [F]
      split_ifs with hi
      · have hrem_eq : remFun hk val (i.val - 1) (by omega) a =
            remFun hk val (i.val - 1) (by omega) b :=
          remFun_depends_only_le hk val (i.val - 1) (by omega) a b
            (fun l hl => hab l (fun hEq => by subst hEq; omega))
        have hpoly_eq : stagePoly hk val i.val a = stagePoly hk val i.val b :=
          stagePoly_depends_only_lt hk val a b
            (fun l hl => hab l (fun hEq => by subst hEq; omega))
        have hdelta_eq : deltaTail (K := K) hk (i.val + 1) a =
            deltaTail (K := K) hk (i.val + 1) b := by
          unfold deltaTail
          refine Finset.prod_congr rfl (fun l _ => ?_)
          split_ifs with hl
          · have h0ne : (⟨0, hk⟩ : Fin k) ≠ i := fun hEq => by
              have := congrArg Fin.val hEq; dsimp at this; omega
            have hlne : l ≠ i := fun hEq => by subst hEq; omega
            rw [hab ⟨0, hk⟩ h0ne, hab l hlne]
          · rfl
        rw [hrem_eq, hpoly_eq, hdelta_eq]
      · rfl
    · intro a
      have hfinal := hind (k - 1) (by omega) a
      have hfilt_univ : Finset.univ.filter (fun i : Fin k => i.val ≤ k - 1) = Finset.univ := by
        ext i; simp; omega
      have hdelta_k : deltaTail (K := K) hk ((k - 1) + 1) a = 1 := by
        unfold deltaTail
        refine Finset.prod_eq_one (fun i _ => ?_)
        have : ¬ ((k - 1) + 1 ≤ i.val) := by omega
        simp [this]
      rw [hfilt_univ, hdelta_k, mul_one] at hfinal
      dsimp only [q]
      rw [hfinal, add_sub_cancel_right]

end Interpolation

end Sunflower
