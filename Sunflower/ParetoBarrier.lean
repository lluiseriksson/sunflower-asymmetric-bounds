import Sunflower.Interpolation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card

/-!
# Exact Staircase Universality and Optimality Barrier for $k$-Sunflower Testers

We prove our main structural impossibility theorem (**Theorem 3**):
1. **Lagrange Annihilator Lemma** (`lagrange_annihilator_sum_pow_eq_zero`) and
   **Fundamental Diagonal Annihilator Equation** (`fundamental_diagonal_annihilator`).
2. **Fixed-Reference Staircase Barrier** (`staircase_barrier_fixed_ref`): for EVERY $k \ge 3$,
   over ANY field $K$, any polynomial-slice tester of sorted profile $0 = d_0 \le d_1 \le \dots \le d_{k-1} < D$
   with $d_r < r$ for some $r$ must vanish identically on the monochromatic diagonal.
3. **General Profile Staircase Barrier** (`staircase_barrier_general`): for EVERY $k \ge 4$,
   over ANY field $K$ of characteristic $0$, any sorted profile $d_0 \le d_1 \le \dots \le d_{k-1}$
   with $D \ge \max(d_{k-1} + k - 1, k(k - 2))$ admits a diagonally nonvanishing polynomial-slice
   $k$-sunflower tester **if and only if** $d_r \ge r$ for every $r \in \{0, \dots, k - 1\}$.
   Thus the staircase `(0, 1, ..., k - 1)` is the unique componentwise minimum for every $k \ge 4$.
4. **Sharpness Witness at $k = 4, D = 4$** (`sharpness_witness_k4_D4`): at $D = d_3 + 1 = 4$,
   the non-staircase profile `(1, 1, 1, 3)` DOES admit a genuine $4$-sunflower tester,
   demonstrating that the alphabet-size lower bound is sharp.
-/

namespace Sunflower

open scoped BigOperators
open Polynomial

section LagrangeAnnihilator

variable {K : Type*} [Field K] [DecidableEq K]

/-- The Lagrange annihilator weight `w_A(x) = (∏_{y ∈ A \ {x}} (x - y))⁻¹` on `A`, and `0` outside. -/
noncomputable def lagrangeWeight (A : Finset K) (x : K) : K :=
  if x ∈ A then (∏ y ∈ A.erase x, (x - y))⁻¹ else 0

lemma lagrangeWeight_ne_zero {A : Finset K} {x : K} (hx : x ∈ A) :
    lagrangeWeight A x ≠ 0 := by
  unfold lagrangeWeight
  simp only [hx, ite_true]
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
  intro y hy
  exact sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm

lemma lagrangeWeight_mul_prod {A : Finset K} {x : K} (hx : x ∈ A) :
    lagrangeWeight A x * (∏ y ∈ A.erase x, (x - y)) = 1 := by
  unfold lagrangeWeight
  simp only [hx, ite_true]
  refine inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr ?_)
  intro y hy
  exact sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm

/-- For any finite set `A ⊆ K` of cardinality `d + 1` and any `j < d`,
`∑ x ∈ A, lagrangeWeight A x * x ^ j = 0`. -/
lemma lagrange_annihilator_sum_pow_eq_zero {A : Finset K} {d j : ℕ}
    (hcard : A.card = d + 1) (hj : j < d) :
    ∑ x ∈ A, lagrangeWeight A x * x ^ j = 0 := by
  -- Construct the Lagrange interpolant L(X) of X^j on A.
  let P : K → K[X] := fun x => ∏ y ∈ A.erase x, (X - C y)
  let L : K[X] := ∑ x ∈ A, C (lagrangeWeight A x * x ^ j) * P x
  have hP_monic : ∀ x ∈ A, (P x).Monic := fun x _ =>
    Polynomial.monic_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)
  have hP_deg : ∀ x ∈ A, (P x).natDegree = d := by
    intro x hx
    have hcard_erase : (A.erase x).card = d := by
      rw [Finset.card_erase_of_mem hx, hcard]; omega
    calc (P x).natDegree
        = ∑ y ∈ A.erase x, (X - C y).natDegree :=
          Polynomial.natDegree_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)
      _ = ∑ _y ∈ A.erase x, 1 := Finset.sum_congr rfl (fun y _ => Polynomial.natDegree_X_sub_C y)
      _ = d := by simp [hcard_erase]
  have hL_deg : L.natDegree ≤ d := by
    refine (Polynomial.natDegree_sum_le A _).trans ?_
    refine Finset.sup_le (fun x hx => ?_)
    calc (C (lagrangeWeight A x * x ^ j) * P x).natDegree
        ≤ (C (lagrangeWeight A x * x ^ j)).natDegree + (P x).natDegree :=
          Polynomial.natDegree_mul_le
      _ = d := by rw [Polynomial.natDegree_C, zero_add, hP_deg x hx]
  have hdiff_deg : (L - X ^ j).natDegree < A.card := by
    have h1 : (L - X ^ j).natDegree ≤ max L.natDegree (X ^ j : K[X]).natDegree :=
      Polynomial.natDegree_sub_le L (X ^ j)
    have h2 : (X ^ j : K[X]).natDegree = j := Polynomial.natDegree_X_pow j
    omega
  have hdiff_eval : ∀ z ∈ A, (L - X ^ j).eval z = 0 := by
    intro z hz
    simp only [eval_sub, eval_pow, eval_X, sub_eq_zero]
    dsimp only [L]
    rw [Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single z]
    · simp only [P, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      calc (lagrangeWeight A z * z ^ j) * ∏ y ∈ A.erase z, (z - y)
          = (lagrangeWeight A z * ∏ y ∈ A.erase z, (z - y)) * z ^ j := by ring
        _ = 1 * z ^ j := by rw [lagrangeWeight_mul_prod hz]
        _ = z ^ j := one_mul _
    · intro x hx hxz
      simp only [P, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      have hz_mem : z ∈ A.erase x := Finset.mem_erase.mpr ⟨hxz.symm, hz⟩
      rw [Finset.prod_eq_zero hz_mem (sub_self z), mul_zero]
    · intro hnot; exact (hnot hz).elim
  have hdiff_zero : L - X ^ j = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (L - X ^ j) A hdiff_eval hdiff_deg
  have hL_eq : L = X ^ j := sub_eq_zero.mp hdiff_zero
  have hcoeff := congrArg (fun p : K[X] => p.coeff d) hL_eq
  rw [Polynomial.coeff_X_pow, if_neg (Nat.ne_of_gt hj)] at hcoeff
  dsimp only [L] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ x ∈ A, (C (lagrangeWeight A x * x ^ j) * P x).coeff d =
      lagrangeWeight A x * x ^ j := by
    intro x hx
    rw [Polynomial.coeff_C_mul, ← hP_deg x hx, (hP_monic x hx).coeff_natDegree, mul_one]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  exact hcoeff

end LagrangeAnnihilator

section DiagonalAnnihilator

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- Product rule for `Polynomial.derivative` over a `Finset`. -/
lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K[X]) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * Polynomial.derivative (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.mul_sum,
      Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    · exact mul_comm _ _
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne
      have ha' : a ∉ s.erase i := fun h => ha (Finset.mem_erase.mp h).2
      rw [her, Finset.prod_insert ha', mul_assoc]

omit [DecidableEq K] in
/-- Monotonicity of polynomial-slice decompositions: increasing `d` preserves `HasPolySliceDecomp`. -/
lemma hasPolySliceDecomp_mono {k : ℕ} {α : Type*} {val : α → K} {q : (Fin k → α) → K}
    {d d' : Fin k → ℕ} (hle : ∀ i, d i ≤ d' i) (h : HasPolySliceDecomp val q d) :
    HasPolySliceDecomp val q d' := by
  rcases h with ⟨F, hFindep, hq⟩
  let F' : ∀ i : Fin k, Fin (d' i) → (Fin k → α) → K :=
    fun i j a => if hj : j.val < d i then F i ⟨j.val, hj⟩ a else 0
  refine ⟨F', ?_, ?_⟩
  · intro i j a b hab
    dsimp only [F']
    split_ifs with hj
    · exact hFindep i ⟨j.val, hj⟩ a b hab
    · rfl
  · intro a
    rw [hq a]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    symm
    have hrhs : (∑ j : Fin (d' i), (val (a i)) ^ (j : ℕ) * F' i j a) =
        ∑ j ∈ Finset.range (d' i),
          if hj : j < d i then (val (a i)) ^ j * F i ⟨j, hj⟩ a else 0 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun j => if hj : j < d i then (val (a i)) ^ j * F i ⟨j, hj⟩ a else 0)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [F']
      split_ifs <;> simp
    rw [hrhs]
    have hsub : Finset.range (d i) ⊆ Finset.range (d' i) := Finset.range_mono (hle i)
    rw [← Finset.sum_subset hsub]
    · rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < d i then (val (a i)) ^ j * F i ⟨j, hj⟩ a else 0)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [j.isLt]
    · intro x _ hxnot
      have : ¬ (x < d i) := by simpa [Finset.mem_range] using hxnot
      simp [this]

/-- **Fundamental Diagonal Annihilator Equation**:
If `q` has polynomial-slice profile `d`, vanishes off monochromatic/rainbow tuples, and
`A : Fin k → Finset (Fin D)` satisfies `(A i).card = d i + 1` with NO rainbow tuple in `∏ A i`,
then `∑_{x ∈ ⋂ A i} (∏ i, w_{val(A i)}(val x)) * q(x, ..., x) = 0`. -/
theorem fundamental_diagonal_annihilator {k D : ℕ} {val : Fin D → K}
    (hval : Function.Injective val) {q : (Fin k → Fin D) → K} {d : Fin k → ℕ}
    (hdecomp : HasPolySliceDecomp val q d) (hvan : VanishesOffSunflower q)
    (A : Fin k → Finset (Fin D)) (hcard : ∀ i, (A i).card = d i + 1)
    (hnorain : ∀ a : Fin k → Fin D, (∀ i, a i ∈ A i) → ¬ IsRainbow a) :
    ∑ x : Fin D, (if ∀ i, x ∈ A i then
      (∏ i : Fin k, lagrangeWeight ((A i).image val) (val x)) * q (fun _ => x)
      else 0) = 0 := by
  let w : Fin k → Fin D → K := fun i x => lagrangeWeight ((A i).image val) (val x)
  have hw_zero : ∀ i x, x ∉ A i → w i x = 0 := by
    intro i x hx
    unfold w lagrangeWeight
    have hnot : val x ∉ (A i).image val := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨y, hy, hEq⟩
      exact hx (hval hEq ▸ hy)
    simp [hnot]
  have hw_annih : ∀ (i : Fin k) (j : Fin (d i)),
      ∑ x : Fin D, w i x * (val x) ^ (j : ℕ) = 0 := by
    intro i j
    have hsub : ∑ x : Fin D, w i x * (val x) ^ (j : ℕ) =
        ∑ x ∈ A i, w i x * (val x) ^ (j : ℕ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
      rw [hw_zero i x hx, zero_mul]
    rw [hsub]
    have himg : ∑ x ∈ A i, w i x * (val x) ^ (j : ℕ) =
        ∑ y ∈ (A i).image val, lagrangeWeight ((A i).image val) y * y ^ (j : ℕ) := by
      rw [Finset.sum_image (fun x₁ _ x₂ _ h => hval h)]
    rw [himg]
    have hcard_img : ((A i).image val).card = d i + 1 := by
      rw [Finset.card_image_of_injective _ hval, hcard i]
    exact lagrange_annihilator_sum_pow_eq_zero hcard_img j.isLt
  -- Step 1: Total tensor contraction ∑_{a : Fin k → Fin D} (∏ i, w i (a i)) * q a = 0
  have htotal_zero : ∑ a : Fin k → Fin D, (∏ i : Fin k, w i (a i)) * q a = 0 := by
    rcases hdecomp with ⟨F, hFindep, hq⟩
    simp_rw [hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    -- Split a : Fin k → Fin D into a i and the remaining coordinates
    let e : (Fin k → Fin D) ≃ Fin D × ({l : Fin k // l ≠ i} → Fin D) :=
      { toFun := fun a => (a i, fun l => a l.1)
        invFun := fun z l => if hl : l = i then z.1 else z.2 ⟨l, hl⟩
        left_inv := fun a => by
          funext l; by_cases hl : l = i
          · subst hl; simp
          · simp [hl]
        right_inv := fun ⟨v, rest⟩ => by
          ext
          · simp
          · rename_i l; simp [l.2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero (fun rest _ => ?_)
    -- Fix a0 = e.symm (a_ref, rest) using any x0 : Fin D (actually if D = 0 sum is empty)
    by_cases hD0 : D = 0
    · subst hD0; simp
    · let x0 : Fin D := ⟨0, Nat.pos_of_ne_zero hD0⟩
      let a0 : Fin k → Fin D := e.symm (x0, rest)
      have hF_const : ∀ x : Fin D, F i j (e.symm (x, rest)) = F i j a0 := by
        intro x
        apply hFindep i j
        intro l hl
        simp [e, a0, hl]
      have hprod_split : ∀ x : Fin D,
          (∏ l : Fin k, w l (e.symm (x, rest) l)) =
          w i x * ∏ l : Fin k, (if l = i then (1 : K) else w l (a0 l)) := by
        intro x
        rw [← Finset.mul_prod_erase Finset.univ (fun l => w l (e.symm (x, rest) l)) (Finset.mem_univ i)]
        have hxi : e.symm (x, rest) i = x := by simp [e]
        rw [hxi]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ (fun l => if l = i then (1 : K) else w l (a0 l))
          (Finset.mem_univ i)]
        simp only [ite_true, one_mul]
        refine Finset.prod_congr rfl (fun l hl => ?_)
        have hli : l ≠ i := (Finset.mem_erase.mp hl).1
        simp [e, a0, hli]
      have hfac : ∀ x : Fin D,
          (∏ l : Fin k, w l (e.symm (x, rest) l)) * ((val (e.symm (x, rest) i)) ^ (j : ℕ) *
            F i j (e.symm (x, rest))) =
          (w i x * (val x) ^ (j : ℕ)) *
            (F i j a0 * ∏ l : Fin k, (if l = i then (1 : K) else w l (a0 l))) := by
        intro x
        have hxi : e.symm (x, rest) i = x := by simp [e]
        rw [hxi, hF_const x, hprod_split x]
        ring
      simp_rw [hfac, ← Finset.sum_mul, hw_annih i j, zero_mul]
  -- Step 2: Only monochromatic tuples in ∏ A i contribute to the total sum!
  have hdiag_eq :
      (∑ a : Fin k → Fin D, (∏ i : Fin k, w i (a i)) * q a) =
      ∑ x : Fin D, (if ∀ i, x ∈ A i then
        (∏ i : Fin k, w i x) * q (fun _ => x) else 0) := by
    by_cases hk0 : k = 0
    · subst hk0
      -- If k = 0, (∀ a, IsRainbow a) holds vacuously, contradicting hnorain if D > 0.
      exfalso
      exact hnorain (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let diag : Fin D → (Fin k → Fin D) := fun x _ => x
      have hdiag_inj : Function.Injective diag := fun x y h => congrFun h ⟨0, hkpos⟩
      have hsum_img :
          (∑ a ∈ Finset.univ.image diag, (∏ i : Fin k, w i (a i)) * q a) =
          ∑ x : Fin D, (if ∀ i, x ∈ A i then (∏ i : Fin k, w i x) * q (fun _ => x) else 0) := by
        rw [Finset.sum_image (fun x _ y _ h => hdiag_inj h)]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hall : ∀ i, x ∈ A i
        · simp [diag, hall]
        · simp only [hall, ite_false]
          push Not at hall
          rcases hall with ⟨i0, hi0⟩
          have hp0 : (∏ i : Fin k, w i (diag x i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i0) (hw_zero i0 x hi0)
          rw [hp0, zero_mul]
      rw [← hsum_img]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun a _ hnot_img => ?_)
      by_cases hin : ∀ i, a i ∈ A i
      · have hnotmono : ¬ IsMonochromatic a := by
          intro hmono
          apply hnot_img
          refine Finset.mem_image.mpr ⟨a ⟨0, hkpos⟩, Finset.mem_univ _, ?_⟩
          funext i; exact (hmono i ⟨0, hkpos⟩).symm
        have hnotrain : ¬ IsRainbow a := hnorain a hin
        rw [hvan a hnotmono hnotrain, mul_zero]
      · push Not at hin
        rcases hin with ⟨i0, hi0⟩
        have hp0 : (∏ i : Fin k, w i (a i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (hw_zero i0 (a i0) hi0)
        rw [hp0, zero_mul]
  rw [← hdiag_eq]
  exact htotal_zero

end DiagonalAnnihilator

section StaircaseBarriers

variable {K : Type*} [Field K] [DecidableEq K]

/-- Helper: given a finset `S` with `a ∈ S` and `1 ≤ m ≤ S.card`, there exists `A ⊆ S` with
`a ∈ A` and `A.card = m`. -/
lemma exists_subset_mem_card {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ S.card) :
    ∃ A : Finset α, A ⊆ S ∧ a ∈ A ∧ A.card = m := by
  have hle : m - 1 ≤ (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨insert a B, ?_, Finset.mem_insert_self a B, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · exact ha
    · exact (Finset.mem_erase.mp (hBsub hxB)).2
  · have ha_not : a ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
    rw [Finset.card_insert_of_notMem ha_not, hBcard]
    omega

/-- Helper: if `A 0, ..., A r ⊆ S` and `S.card ≤ r`, then no tuple in `∏ A i` is rainbow. -/
lemma not_rainbow_of_prefix_subset {k D : ℕ} {A : Fin k → Finset (Fin D)}
    {r : Fin k} {S : Finset (Fin D)} (hScard : S.card ≤ r.val)
    (hsub : ∀ i : Fin k, i.val ≤ r.val → A i ⊆ S) :
    ∀ a : Fin k → Fin D, (∀ i, a i ∈ A i) → ¬ IsRainbow a := by
  intro a ha hrain
  let prefixIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.val ≤ r.val)
  have hcard_pre : prefixIdx.card = r.val + 1 := by
    have hinj : Finset.image Fin.val prefixIdx = Finset.range (r.val + 1) := by
      ext x
      simp only [Finset.mem_image, prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
    rw [← Finset.card_image_of_injective prefixIdx Fin.val_injective, hinj, Finset.card_range]
  have himg_sub : prefixIdx.image a ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    exact hsub i (Finset.mem_filter.mp hi).2 (ha i)
  have hle1 : (prefixIdx.image a).card ≤ S.card := Finset.card_le_card himg_sub
  have hcard_eq : (prefixIdx.image a).card = prefixIdx.card :=
    Finset.card_image_of_injective prefixIdx hrain
  omega

/-- **Theorem 3A (Fixed-Reference Staircase Barrier — all fields, all `k ≥ 3`, `d 0 = 0`)**:
If `d` is monotone with `d 0 = 0`, `∀ i, d i < D`, and `∃ r, d r < r`, then every polynomial-slice
tester `q` of profile `d` vanishes on the entire monochromatic diagonal. -/
theorem staircase_barrier_fixed_ref {k D : ℕ} (hk : 1 ≤ k) {val : Fin D → K}
    (hval : Function.Injective val) {q : (Fin k → Fin D) → K} {d : Fin k → ℕ}
    (hd_mono : Monotone d) (hd0 : d ⟨0, hk⟩ = 0) (hd_lt : ∀ i, d i < D)
    (hdecomp : HasPolySliceDecomp val q d) (hvan : VanishesOffSunflower q)
    (hviol : ∃ r : Fin k, d r < r.val) :
    ∀ a : Fin D, q (fun _ => a) = 0 := by
  rcases hviol with ⟨r, hdr⟩
  intro a
  have hr_pos : 1 ≤ r.val := by omega
  -- Take S of size min(r, D) containing a
  have hS_exists : ∃ S : Finset (Fin D), a ∈ S ∧ S.card ≤ r.val ∧
      ∀ i : Fin k, i.val ≤ r.val → d i + 1 ≤ S.card := by
    by_cases hle : r.val ≤ D
    · obtain ⟨S, _, haS, hScard⟩ :=
        exists_subset_mem_card (S := Finset.univ) (Finset.mem_univ a) hr_pos
          (by simpa using hle)
      refine ⟨S, haS, le_of_eq hScard, fun i hi => ?_⟩
      have hdi : d i ≤ d r := hd_mono (show i ≤ r from hi)
      omega
    · refine ⟨Finset.univ, Finset.mem_univ a, ?_, fun i _ => ?_⟩
      · simp; omega
      · simp; exact hd_lt i
  rcases hS_exists with ⟨S, haS, hScard, hSbig⟩
  -- For each i, choose A i of size d i + 1 containing a, with A 0 = {a} and A i ⊆ S for i ≤ r
  have hA_exists : ∀ i : Fin k, ∃ Ai : Finset (Fin D),
      a ∈ Ai ∧ Ai.card = d i + 1 ∧ (i.val ≤ r.val → Ai ⊆ S) ∧ (i.val = 0 → Ai = {a}) := by
    intro i
    by_cases hi0 : i.val = 0
    · have hdi0 : d i = 0 := by
        have : i = ⟨0, hk⟩ := Fin.ext hi0
        subst this; exact hd0
      refine ⟨{a}, Finset.mem_singleton_self a, by simp [hdi0], fun _ => Finset.singleton_subset_iff.mpr haS, fun _ => rfl⟩
    · by_cases hir : i.val ≤ r.val
      · obtain ⟨Ai, hsub, haA, hcardA⟩ :=
          exists_subset_mem_card haS (Nat.succ_pos _) (hSbig i hir)
        exact ⟨Ai, haA, hcardA, fun _ => hsub, fun h => (hi0 h).elim⟩
      · obtain ⟨Ai, _, haA, hcardA⟩ :=
          exists_subset_mem_card (S := Finset.univ) (Finset.mem_univ a) (Nat.succ_pos _)
            (by simpa using hd_lt i)
        exact ⟨Ai, haA, hcardA, fun h => (hir h).elim, fun h => (hi0 h).elim⟩
  choose A hAa hAcard hAsub hA0 using hA_exists
  have hnorain := not_rainbow_of_prefix_subset hScard hAsub
  have hEq := fundamental_diagonal_annihilator hval hdecomp hvan A hAcard hnorain
  -- The sum collapses to the single term x = a since A 0 = {a}!
  have hsingle : (∑ x : Fin D, if ∀ i, x ∈ A i then
      (∏ i : Fin k, lagrangeWeight ((A i).image val) (val x)) * q (fun _ => x) else 0) =
      (∏ i : Fin k, lagrangeWeight ((A i).image val) (val a)) * q (fun _ => a) := by
    rw [Finset.sum_eq_single a]
    · simp [hAa]
    · intro x _ hxa
      have hnot : ¬ (∀ i, x ∈ A i) := by
        intro hall
        have hx0 := hall ⟨0, hk⟩
        rw [hA0 ⟨0, hk⟩ rfl] at hx0
        exact hxa (Finset.mem_singleton.mp hx0)
      simp [hnot]
    · intro hnot; exact (hnot (Finset.mem_univ a)).elim
  rw [hsingle] at hEq
  have hprod_ne : (∏ i : Fin k, lagrangeWeight ((A i).image val) (val a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ =>
      lagrangeWeight_ne_zero (Finset.mem_image_of_mem val (hAa i)))
  exact (mul_eq_zero.mp hEq).resolve_left hprod_ne

/-- **Theorem 3B (General Profile Exact Staircase Barrier — all `k ≥ 4`, char 0)**:
Over any field `K` of characteristic `0`, let `k ≥ 4`, let `d : Fin k → ℕ` be monotone, and let
`D ≥ max (d ⟨k - 1, _⟩ + k - 1) (k * (k - 2))`.
If `∃ r : Fin k, d r < r.val`, then every polynomial-slice `k`-sunflower tester `q` of profile `d`
vanishes on the entire monochromatic diagonal. -/
theorem staircase_barrier_general [CharZero K] {k D : ℕ} (hk4 : 4 ≤ k)
    {val : Fin D → K} (hval : Function.Injective val)
    {q : (Fin k → Fin D) → K} {d : Fin k → ℕ}
    (hd_mono : Monotone d)
    (hD_tail : d ⟨k - 1, by omega⟩ + (k - 1) ≤ D)
    (hD_quad : k * (k - 2) ≤ D)
    (hdecomp : HasPolySliceDecomp val q d) (hvan : VanishesOffSunflower q)
    (hviol : ∃ r : Fin k, d r < r.val) :
    ∀ a : Fin D, q (fun _ => a) = 0 := by
  rcases hviol with ⟨r, hdr⟩
  -- Case 1: r.val ≤ k - 2 (disjoint-tail singleton collapse, 15 lines!)
  by_cases hr_small : r.val ≤ k - 2
  · intro a
    have hr_pos : 1 ≤ r.val := by omega
    have hr_le_D : r.val ≤ D := by omega
    obtain ⟨S, _, haS, hScard⟩ :=
      exists_subset_mem_card (S := Finset.univ) (Finset.mem_univ a) hr_pos (by simpa using hr_le_D)
    let T : Finset (Fin D) := insert a (Finset.univ \ S)
    have hTcard : T.card = D - r.val + 1 := by
      have ha_not : a ∉ Finset.univ \ S := by simp [haS]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hScard]
    have hA_exists : ∀ i : Fin k, ∃ Ai : Finset (Fin D),
        a ∈ Ai ∧ Ai.card = d i + 1 ∧ (i.val ≤ r.val → Ai ⊆ S) ∧ (r.val < i.val → Ai ⊆ T) := by
      intro i
      by_cases hir : i.val ≤ r.val
      · have hdi : d i ≤ d r := hd_mono (show i ≤ r from hir)
        obtain ⟨Ai, hsub, haA, hcardA⟩ :=
          exists_subset_mem_card (m := d i + 1) haS (Nat.succ_pos _) (by omega)
        exact ⟨Ai, haA, hcardA, fun _ => hsub, fun h => by omega⟩
      · have hdi : d i ≤ d ⟨k - 1, by omega⟩ := hd_mono (show i ≤ ⟨k - 1, by omega⟩ by
          change i.val ≤ k - 1; omega)
        have hleT : d i + 1 ≤ T.card := by omega
        obtain ⟨Ai, hsub, haA, hcardA⟩ :=
          exists_subset_mem_card (m := d i + 1) (Finset.mem_insert_self a _) (Nat.succ_pos _) hleT
        exact ⟨Ai, haA, hcardA, fun h => (hir h).elim, fun _ => hsub⟩
    choose A hAa hAcard hAsubS hAsubT using hA_exists
    have hnorain := not_rainbow_of_prefix_subset (le_of_eq hScard) hAsubS
    have hEq := fundamental_diagonal_annihilator hval hdecomp hvan A hAcard hnorain
    have hsingle : (∑ x : Fin D, if ∀ i, x ∈ A i then
        (∏ i : Fin k, lagrangeWeight ((A i).image val) (val x)) * q (fun _ => x) else 0) =
        (∏ i : Fin k, lagrangeWeight ((A i).image val) (val a)) * q (fun _ => a) := by
      rw [Finset.sum_eq_single a]
      · simp [hAa]
      · intro x _ hxa
        have hnot : ¬ (∀ i, x ∈ A i) := by
          intro hall
          have hxS : x ∈ S := hAsubS ⟨0, by omega⟩ (by dsimp; omega) (hall ⟨0, by omega⟩)
          have hxT : x ∈ T := hAsubT ⟨k - 1, by omega⟩ (by dsimp; omega) (hall ⟨k - 1, by omega⟩)
          rcases Finset.mem_insert.mp hxT with rfl | hxDiff
          · exact hxa rfl
          · exact (Finset.mem_sdiff.mp hxDiff).2 hxS
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    rw [hsingle] at hEq
    have hprod_ne : (∏ i : Fin k, lagrangeWeight ((A i).image val) (val a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ =>
        lagrangeWeight_ne_zero (Finset.mem_image_of_mem val (hAa i)))
    exact (mul_eq_zero.mp hEq).resolve_left hprod_ne
  -- Case 2: r.val = k - 1, so ∀ i, d i ≤ k - 2!
  · have hr_eq : r.val = k - 1 := by omega
    have hd_le : ∀ i : Fin k, d i ≤ k - 2 := by
      intro i
      have h1 : d i ≤ d r := hd_mono (show i ≤ r by change i.val ≤ r.val; omega)
      omega
    have hdecomp_const : HasPolySliceDecomp val q (fun _ => k - 2) :=
      hasPolySliceDecomp_mono hd_le hdecomp
    -- Fundamental equation for EVERY (k - 1)-element subset S ⊆ Fin D:
    -- ∑_{x ∈ S} (lagrangeWeight (S.image val) (val x))^k * q (fun _ => x) = 0
    have hS_eq : ∀ S : Finset (Fin D), S.card = k - 1 →
        ∑ x ∈ S, (lagrangeWeight (S.image val) (val x)) ^ k * q (fun _ => x) = 0 := by
      intro S hScard
      have hnorain : ∀ tup : Fin k → Fin D, (∀ i, tup i ∈ S) → ¬ IsRainbow tup := by
        intro tup htup hrain
        have h1 : (Finset.univ.image tup).card ≤ S.card :=
          Finset.card_le_card (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact htup i)
        rw [Finset.card_image_of_injective _ hrain, Finset.card_univ, Fintype.card_fin] at h1
        omega
      have hEq := fundamental_diagonal_annihilator hval hdecomp_const hvan
        (fun _ => S) (fun _ => by omega) hnorain
      have hrew : (∑ x : Fin D, if ∀ _i : Fin k, x ∈ S then
          (∏ _i : Fin k, lagrangeWeight (S.image val) (val x)) * q (fun _ => x) else 0) =
          ∑ x ∈ S, (lagrangeWeight (S.image val) (val x)) ^ k * q (fun _ => x) := by
        have hsub : (∑ x : Fin D, if x ∈ S then
            (lagrangeWeight (S.image val) (val x)) ^ k * q (fun _ => x) else 0) =
            ∑ x ∈ S, (lagrangeWeight (S.image val) (val x)) ^ k * q (fun _ => x) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [← hsub]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hiff : (∀ _i : Fin k, x ∈ S) ↔ x ∈ S :=
          ⟨fun h => h ⟨0, by omega⟩, fun h _ => h⟩
        simp [hiff, Finset.prod_const]
      rw [hrew] at hEq
      exact hEq
    -- For any (k - 2)-element subset M ⊆ Fin D, define the polynomial P_M(X) of degree ≤ k*(k - 3)
    -- such that for every t ∉ M, P_M.eval (val t) = q (fun _ => t)!
    let polyFor : Finset (Fin D) → K[X] := fun M =>
      -(C ((-1 : K) ^ k) * ∑ x ∈ M,
        C (q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
          ∏ y ∈ M.erase x, (X - C (val y)) ^ k)
    have hpoly_deg : ∀ M : Finset (Fin D), M.card = k - 2 →
        (polyFor M).natDegree ≤ k * (k - 3) := by
      intro M hMcard
      dsimp only [polyFor]
      rw [Polynomial.natDegree_neg]
      calc (C ((-1 : K) ^ k) * ∑ x ∈ M,
              C (q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
                ∏ y ∈ M.erase x, (X - C (val y)) ^ k).natDegree
          ≤ (C ((-1 : K) ^ k)).natDegree +
              (∑ x ∈ M, C (q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
                ∏ y ∈ M.erase x, (X - C (val y)) ^ k).natDegree :=
            Polynomial.natDegree_mul_le
        _ = (∑ x ∈ M, C (q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
              ∏ y ∈ M.erase x, (X - C (val y)) ^ k).natDegree := by
            rw [Polynomial.natDegree_C, zero_add]
        _ ≤ _ := by
          refine (Polynomial.natDegree_sum_le M _).trans ?_
          refine Finset.sup_le (fun x hx => ?_)
          have hcard_e : (M.erase x).card = k - 3 := by
            rw [Finset.card_erase_of_mem hx, hMcard]; omega
          calc (C (q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
                  ∏ y ∈ M.erase x, (X - C (val y)) ^ k).natDegree
              ≤ (C _).natDegree + (∏ y ∈ M.erase x, (X - C (val y)) ^ k).natDegree :=
                Polynomial.natDegree_mul_le
            _ = (∏ y ∈ M.erase x, (X - C (val y)) ^ k).natDegree := by
                rw [Polynomial.natDegree_C, zero_add]
            _ ≤ ∑ y ∈ M.erase x, ((X - C (val y)) ^ k).natDegree := Polynomial.natDegree_prod_le _ _
            _ = ∑ _y ∈ M.erase x, k := Finset.sum_congr rfl (fun y _ => by
                rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])
            _ = k * (k - 3) := by rw [Finset.sum_const, hcard_e, smul_eq_mul]; ring
    have hpoly_eval : ∀ (M : Finset (Fin D)), M.card = k - 2 →
        ∀ t : Fin D, t ∉ M → (polyFor M).eval (val t) = q (fun _ => t) := by
      intro M hMcard t ht
      have hcard_ins : (insert t M).card = k - 1 := by
        rw [Finset.card_insert_of_notMem ht, hMcard]; omega
      have hEq := hS_eq (insert t M) hcard_ins
      rw [Finset.sum_insert ht] at hEq
      -- Compute lagrangeWeight ((insert t M).image val) (val x) for x = t and x ∈ M
      have ht_prod : (∏ y ∈ ((insert t M).image val).erase (val t), (val t - y)) =
          ∏ y ∈ M, (val t - val y) := by
        have heq_set : ((insert t M).image val).erase (val t) = M.image val := by
          rw [Finset.image_insert, Finset.erase_insert]
          intro hm; rcases Finset.mem_image.mp hm with ⟨y, hy, hEq'⟩; exact ht (hval hEq' ▸ hy)
        rw [heq_set, Finset.prod_image (fun x₁ _ x₂ _ h => hval h)]
      have ht_prod_ne : (∏ y ∈ M, (val t - val y)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun y hy => sub_ne_zero.mpr (fun h => ht (hval h ▸ hy)))
      have hw_t : lagrangeWeight ((insert t M).image val) (val t) =
          (∏ y ∈ M, (val t - val y))⁻¹ := by
        unfold lagrangeWeight
        rw [if_pos (Finset.mem_image_of_mem val (Finset.mem_insert_self t M)), ht_prod]
      have hw_x : ∀ x ∈ M, lagrangeWeight ((insert t M).image val) (val x) =
          (val x - val t)⁻¹ * (∏ y ∈ M.erase x, (val x - val y))⁻¹ := by
        intro x hx
        unfold lagrangeWeight
        rw [if_pos (Finset.mem_image_of_mem val (Finset.mem_insert_of_mem hx))]
        have heq_set : ((insert t M).image val).erase (val x) =
            insert (val t) ((M.erase x).image val) := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro ⟨hzx, y, rfl | hyM, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨y, ⟨fun h => hzx (congrArg val h), hyM⟩, rfl⟩
          · rintro (rfl | ⟨y, ⟨hyx, hyM⟩, rfl⟩)
            · exact ⟨fun h => ht (hval h ▸ hx), t, Or.inl rfl, rfl⟩
            · exact ⟨fun h => hyx (hval h), y, Or.inr hyM, rfl⟩
        have hnot_mem : val t ∉ (M.erase x).image val := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨y, hy, hEq'⟩
          exact ht (hval hEq' ▸ (Finset.mem_erase.mp hy).2)
        rw [heq_set, Finset.prod_insert hnot_mem,
          Finset.prod_image (fun x₁ _ x₂ _ h => hval h), mul_inv]
      -- Multiply hEq by (∏ y ∈ M, (val t - val y)) ^ k
      have hmul := congrArg (fun z : K => ((∏ y ∈ M, (val t - val y)) ^ k) * z) hEq
      simp only [mul_zero, mul_add] at hmul
      rw [hw_t, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_prod_ne, one_pow, one_mul] at hmul
      have hsum_rew : ((∏ y ∈ M, (val t - val y)) ^ k) *
          (∑ x ∈ M, (lagrangeWeight ((insert t M).image val) (val x)) ^ k * q (fun _ => x)) =
          (-1 : K) ^ k * ∑ x ∈ M, (q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
            ∏ y ∈ M.erase x, (val t - val y) ^ k := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [hw_x x hx, mul_pow]
        have hsplit : (∏ y ∈ M, (val t - val y)) = (val t - val x) * ∏ y ∈ M.erase x, (val t - val y) :=
          (Finset.mul_prod_erase M (fun y => val t - val y) hx).symm
        have hne_tx : val t - val x ≠ 0 := sub_ne_zero.mpr (fun h => ht (hval h ▸ hx))
        have hneg : (val t - val x) * (val x - val t)⁻¹ = -1 := by
          rw [show val x - val t = -(val t - val x) by ring, inv_neg, mul_neg,
            mul_inv_cancel₀ hne_tx]
        rw [hsplit, mul_pow, ← Finset.prod_pow]
        calc ((val t - val x) ^ k * ∏ y ∈ M.erase x, (val t - val y) ^ k) *
              (((val x - val t)⁻¹ ^ k * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) * q (fun _ => x))
            = ((val t - val x) * (val x - val t)⁻¹) ^ k *
                ((q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
                  ∏ y ∈ M.erase x, (val t - val y) ^ k) := by rw [mul_pow]; ring
          _ = (-1 : K) ^ k * ((q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
                ∏ y ∈ M.erase x, (val t - val y) ^ k) := by rw [hneg]
      rw [hsum_rew] at hmul
      have hqt : q (fun _ => t) = -((-1 : K) ^ k * ∑ x ∈ M,
          (q (fun _ => x) * (∏ y ∈ M.erase x, (val x - val y))⁻¹ ^ k) *
            ∏ y ∈ M.erase x, (val t - val y) ^ k) := eq_neg_of_add_eq_zero_left hmul
      rw [hqt]
      dsimp only [polyFor]
      simp only [eval_neg, eval_mul, eval_C, Polynomial.eval_finsetSum, eval_prod, eval_pow,
        eval_sub, eval_X]
    -- Formal derivative of polyFor M at val a for any a ∈ M:
    have hpoly_deriv : ∀ (M : Finset (Fin D)) (a : Fin D), a ∈ M →
        (Polynomial.derivative (polyFor M)).eval (val a) =
        -((-1 : K) ^ k * ((k : K) * q (fun _ => a) *
          ∑ y ∈ M.erase a, (val a - val y)⁻¹)) := by
      intro M a haM
      dsimp only [polyFor]
      rw [map_neg, Polynomial.derivative_C_mul, map_sum, eval_neg, eval_mul, eval_C,
        Polynomial.eval_finsetSum]
      congr 1; congr 1
      rw [Finset.sum_eq_single a]
      · rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
        -- Derivative of ∏ y ∈ M.erase a, (X - C (val y))^k evaluated at val a
        have hderiv_prod :
            (Polynomial.derivative (∏ y ∈ M.erase a, (X - C (val y)) ^ k)).eval (val a) =
            (∏ y ∈ M.erase a, (val a - val y) ^ k) *
              ∑ y ∈ M.erase a, (k : K) * (val a - val y)⁻¹ := by
          rw [derivative_finset_prod, Polynomial.eval_finsetSum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y hy => ?_)
          have hne_ay : val a - val y ≠ 0 :=
            sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hy).1 (hval h).symm)
          rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one,
            eval_mul, eval_prod, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C]
          have hsplit : (∏ z ∈ M.erase a, (val a - val z) ^ k) =
              (val a - val y) ^ k * ∏ z ∈ (M.erase a).erase y, (val a - val z) ^ k :=
            (Finset.mul_prod_erase (M.erase a) (fun z => (val a - val z) ^ k) hy).symm
          have hkpow : (val a - val y) ^ k * (val a - val y)⁻¹ = (val a - val y) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [mul_assoc, mul_inv_cancel₀ hne_ay, mul_one]
          have hprod_eval : (∏ z ∈ (M.erase a).erase y, ((X - C (val z)) ^ k).eval (val a)) =
              ∏ z ∈ (M.erase a).erase y, (val a - val z) ^ k := by
            refine Finset.prod_congr rfl (fun z _ => by simp)
          rw [hprod_eval, hsplit]
          calc (∏ z ∈ (M.erase a).erase y, (val a - val z) ^ k) *
                ((k : K) * (val a - val y) ^ (k - 1))
              = ((val a - val y) ^ k * (val a - val y)⁻¹) *
                  ((∏ z ∈ (M.erase a).erase y, (val a - val z) ^ k) * (k : K)) := by
                rw [hkpow]; ring
            _ = ((val a - val y) ^ k * ∏ z ∈ (M.erase a).erase y, (val a - val z) ^ k) *
                  ((k : K) * (val a - val y)⁻¹) := by ring
        rw [hderiv_prod]
        have hprod_ne : (∏ y ∈ M.erase a, (val a - val y)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun y hy =>
            sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hy).1 (hval h).symm))
        rw [Finset.prod_pow, ← Finset.mul_sum]
        calc (q (fun _ => a) * (∏ y ∈ M.erase a, (val a - val y))⁻¹ ^ k) *
              ((∏ y ∈ M.erase a, (val a - val y)) ^ k *
                ((k : K) * ∑ y ∈ M.erase a, (val a - val y)⁻¹))
            = q (fun _ => a) * (((∏ y ∈ M.erase a, (val a - val y))⁻¹ *
                (∏ y ∈ M.erase a, (val a - val y))) ^ k) *
                ((k : K) * ∑ y ∈ M.erase a, (val a - val y)⁻¹) := by rw [mul_pow]; ring
          _ = q (fun _ => a) * (1 ^ k) * ((k : K) * ∑ y ∈ M.erase a, (val a - val y)⁻¹) := by
              rw [inv_mul_cancel₀ hprod_ne]
          _ = (k : K) * q (fun _ => a) * ∑ y ∈ M.erase a, (val a - val y)⁻¹ := by ring
      · intro x hx hxa
        rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
          derivative_finset_prod, Polynomial.eval_finsetSum]
        have ha_mem : a ∈ M.erase x := Finset.mem_erase.mpr ⟨hxa.symm, haM⟩
        have hsum0 : ∑ y ∈ M.erase x,
            ((∏ z ∈ (M.erase x).erase y, (X - C (val z)) ^ k) *
              Polynomial.derivative ((X - C (val y)) ^ k)).eval (val a) = 0 := by
          refine Finset.sum_eq_zero (fun y hy => ?_)
          by_cases hya : y = a
          · subst hya
            rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one,
              eval_mul, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, sub_self,
              zero_pow (by omega), mul_zero, mul_zero]
          · rw [eval_mul, eval_prod]
            have ha_er : a ∈ (M.erase x).erase y := Finset.mem_erase.mpr ⟨Ne.symm hya, ha_mem⟩
            have hp0 : (∏ z ∈ (M.erase x).erase y, ((X - C (val z)) ^ k).eval (val a)) = 0 :=
              Finset.prod_eq_zero ha_er (by simp [zero_pow (by omega : k ≠ 0)])
            rw [hp0, zero_mul]
        rw [hsum0, mul_zero]
      · intro hnot; exact (hnot haM).elim
    -- Now fix any a : Fin D, pick S0 of size k - 2 with a ∈ S0, pick z ∈ S0 \ {a}, u ∉ S0,
    -- set S1 = insert u (S0.erase z), deduce polyFor S0 = polyFor S1, differentiate at val a!
    intro a
    have hk2_le_D : k - 2 ≤ D := by
      have : k - 2 ≤ k * (k - 2) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    obtain ⟨S0, _, haS0, hS0card⟩ :=
      exists_subset_mem_card (m := k - 2) (S := Finset.univ) (Finset.mem_univ a) (by omega)
        (by simpa using hk2_le_D)
    have hS0_erase_pos : 0 < (S0.erase a).card := by
      rw [Finset.card_erase_of_mem haS0, hS0card]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hS0_erase_pos
    have hza : z ≠ a := (Finset.mem_erase.mp hz).1
    have hzS0 : z ∈ S0 := (Finset.mem_erase.mp hz).2
    have hcompl_pos : 0 < (Finset.univ \ S0).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS0card]
      have : k - 2 < k * (k - 2) := lt_mul_of_one_lt_left (by omega) (by omega)
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcompl_pos
    have huS0 : u ∉ S0 := (Finset.mem_sdiff.mp hu).2
    have hua : u ≠ a := fun h => huS0 (h ▸ haS0)
    have huz : u ≠ z := fun h => huS0 (h ▸ hzS0)
    let S1 : Finset (Fin D) := insert u (S0.erase z)
    have hu_not_er : u ∉ S0.erase z := fun h => huS0 (Finset.mem_erase.mp h).2
    have hS1card : S1.card = k - 2 := by
      rw [Finset.card_insert_of_notMem hu_not_er, Finset.card_erase_of_mem hzS0, hS0card]
      omega
    have haS1 : a ∈ S1 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza.symm, haS0⟩)
    -- Agreement set: W = univ \ insert u S0 has cardinality D - (k - 1) > k*(k - 3)
    let W : Finset (Fin D) := Finset.univ \ insert u S0
    have hWcard : W.card = D - (k - 1) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem huS0, hS0card]
      have : k - 2 + 1 = k - 1 := by omega
      rw [this]
    have hP_eq : polyFor S0 = polyFor S1 := by
      have hdeg : (polyFor S0 - polyFor S1).natDegree < (W.image val).card := by
        have h1 : (polyFor S0 - polyFor S1).natDegree ≤
            max (polyFor S0).natDegree (polyFor S1).natDegree :=
          Polynomial.natDegree_sub_le _ _
        have h2 := hpoly_deg S0 hS0card
        have h3 := hpoly_deg S1 hS1card
        rw [Finset.card_image_of_injective _ hval, hWcard]
        have hquad : k * (k - 3) + (k - 1) < k * (k - 2) := by
          have hk3 : k - 2 = (k - 3) + 1 := by omega
          rw [hk3, Nat.mul_add, mul_one]; omega
        omega
      have heval0 : ∀ w ∈ W.image val, (polyFor S0 - polyFor S1).eval w = 0 := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
        have ht_not : t ∉ insert u S0 := (Finset.mem_sdiff.mp ht).2
        have htS0 : t ∉ S0 := fun h => ht_not (Finset.mem_insert_of_mem h)
        have htS1 : t ∉ S1 := by
          intro h
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact ht_not (Finset.mem_insert_self t S0)
          · exact htS0 (Finset.mem_erase.mp h').2
        rw [eval_sub, hpoly_eval S0 hS0card t htS0, hpoly_eval S1 hS1card t htS1, sub_self]
      exact sub_eq_zero.mp
        (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ heval0 hdeg)
    -- Compare derivatives at val a!
    have hderiv_eq := congrArg (fun p : K[X] => (Polynomial.derivative p).eval (val a)) hP_eq
    rw [hpoly_deriv S0 a haS0, hpoly_deriv S1 a haS1] at hderiv_eq
    -- Cancel -((-1)^k) and k
    have hneg_inj : (-1 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_eq : (k : K) * q (fun _ => a) * ∑ y ∈ S0.erase a, (val a - val y)⁻¹ =
        (k : K) * q (fun _ => a) * ∑ y ∈ S1.erase a, (val a - val y)⁻¹ := by
      have h1 := neg_inj.mp hderiv_eq
      exact mul_left_cancel₀ hneg_inj h1
    -- Express S0.erase a = insert z ((S0.erase a).erase z) and S1.erase a = insert u ((S0.erase a).erase z)
    have hS0_split : S0.erase a = insert z ((S0.erase a).erase z) :=
      (Finset.insert_erase hz).symm
    have hS1_split : S1.erase a = insert u ((S0.erase a).erase z) := by
      ext y
      simp only [S1, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hya, rfl | ⟨hyz, hyS0⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyz, hya, hyS0⟩
      · rintro (rfl | ⟨hyz, hya, hyS0⟩)
        · exact ⟨hua, Or.inl rfl⟩
        · exact ⟨hya, Or.inr ⟨hyz, hyS0⟩⟩
    have hz_not : z ∉ (S0.erase a).erase z := Finset.notMem_erase z _
    have hu_not : u ∉ (S0.erase a).erase z := fun h =>
      huS0 (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    rw [hS0_split, hS1_split, Finset.sum_insert hz_not, Finset.sum_insert hu_not] at hsum_eq
    have hdiff0 : (k : K) * q (fun _ => a) * ((val a - val z)⁻¹ - (val a - val u)⁻¹) = 0 := by
      calc (k : K) * q (fun _ => a) * ((val a - val z)⁻¹ - (val a - val u)⁻¹)
          = (k : K) * q (fun _ => a) * ((val a - val z)⁻¹ + ∑ x ∈ (S0.erase a).erase z, (val a - val x)⁻¹) -
            (k : K) * q (fun _ => a) * ((val a - val u)⁻¹ + ∑ x ∈ (S0.erase a).erase z, (val a - val x)⁻¹) := by
            ring
        _ = 0 := sub_eq_zero.mpr hsum_eq
    have hinv_ne : (val a - val z)⁻¹ - (val a - val u)⁻¹ ≠ 0 := by
      intro h0
      have heq_inv : (val a - val z)⁻¹ = (val a - val u)⁻¹ := sub_eq_zero.mp h0
      have heq_sub : val a - val z = val a - val u := inv_injective heq_inv
      have heq_val : val z = val u := by
        have h1 : val a - (val a - val z) = val a - (val a - val u) := congrArg (val a - ·) heq_sub
        simpa [sub_sub_cancel] using h1
      exact huz (hval heq_val).symm
    have hkq0 : (k : K) * q (fun _ => a) = 0 := (mul_eq_zero.mp hdiff0).resolve_right hinv_ne
    exact (mul_eq_zero.mp hkq0).resolve_left hk_ne

/-- **Complete Staircase Characterization (`↔`) for `k ≥ 4`**:
Under `k ≥ 4`, `CharZero K`, monotone `d`, and `D ≥ max (d (k-1) + k - 1) (k*(k-2))`,
a diagonally nonvanishing polynomial-slice `k`-sunflower tester of profile `d` exists
if and only if `∀ r : Fin k, r.val ≤ d r`. -/
theorem staircase_iff [CharZero K] {k D : ℕ} (hk4 : 4 ≤ k)
    {val : Fin D → K} (hval : Function.Injective val)
    {d : Fin k → ℕ} (hd_mono : Monotone d)
    (hD_tail : d ⟨k - 1, by omega⟩ + (k - 1) ≤ D)
    (hD_quad : k * (k - 2) ≤ D) :
    (∃ q : (Fin k → Fin D) → K,
      HasPolySliceDecomp val q d ∧ VanishesOffSunflower q ∧
      ∃ a : Fin D, q (fun _ => a) ≠ 0) ↔
    (∀ r : Fin k, r.val ≤ d r) := by
  constructor
  · rintro ⟨q, hdec, hvan, a, ha⟩
    by_contra hnot
    push Not at hnot
    have h0 := staircase_barrier_general hk4 hval hd_mono hD_tail hD_quad hdec hvan hnot a
    exact ha h0
  · intro hge
    obtain ⟨q, hmono, _, hvan, hdec⟩ := exists_staircase_tester (by omega : 2 ≤ k) hval
    have hDpos : 0 < D := by
      have : 0 < k * (k - 2) := Nat.mul_pos (by omega) (by omega)
      omega
    refine ⟨q, hasPolySliceDecomp_mono hge hdec, hvan, ⟨0, hDpos⟩, ?_⟩
    rw [hmono _ (fun _ _ => rfl)]
    exact one_ne_zero

end StaircaseBarriers

section SharpnessWitness

/-- Integer-valued closed-form `(1, 1, 1, 3)` $4$-sunflower tester on `Fin 4` ($D = 4 = d_3 + 1$). -/
private def qWitMono : Fin 4 → ℤ
  | 0 => -6
  | 1 => 2
  | 2 => -2
  | 3 => 6

private def qWitRain : Fin 4 → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | 3 => -3

private def qWitInt (a : Fin 4 → Fin 4) : ℤ :=
  if a 0 = a 1 ∧ a 0 = a 2 ∧ a 0 = a 3 then qWitMono (a 3)
  else if a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 0 ≠ a 3 ∧ a 1 ≠ a 2 ∧ a 1 ≠ a 3 ∧ a 2 ≠ a 3 then qWitRain (a 3)
  else 0

private def qWitness (a : Fin 4 → Fin 4) : ℚ := (qWitInt a : ℚ)

private def fSymInt (u v x3 : Fin 4) : ℤ :=
  if x3 = 3 then (if u = v then 2 else -1) else 0

private def fSym (u v x3 : Fin 4) : ℚ := (fSymInt u v x3 : ℚ)

private def rRemInt (a0 a1 a2 x3 : Fin 4) : ℤ :=
  qWitInt ![a0, a1, a2, x3] - fSymInt a1 a2 x3 - fSymInt a0 a2 x3 - fSymInt a0 a1 x3

private def g0Int (a0 a1 a2 : Fin 4) : ℤ := 2 * rRemInt a0 a1 a2 0
private def g1Int (a0 a1 a2 : Fin 4) : ℤ :=
  -3 * rRemInt a0 a1 a2 0 + 4 * rRemInt a0 a1 a2 1 - rRemInt a0 a1 a2 2
private def g2Int (a0 a1 a2 : Fin 4) : ℤ :=
  rRemInt a0 a1 a2 0 - 2 * rRemInt a0 a1 a2 1 + rRemInt a0 a1 a2 2

private def g0 (a0 a1 a2 : Fin 4) : ℚ := (g0Int a0 a1 a2 : ℚ) / 2
private def g1 (a0 a1 a2 : Fin 4) : ℚ := (g1Int a0 a1 a2 : ℚ) / 2
private def g2 (a0 a1 a2 : Fin 4) : ℚ := (g2Int a0 a1 a2 : ℚ) / 2

private lemma rRem_int_eq : ∀ x0 x1 x2 x3 : Fin 4,
    2 * qWitInt ![x0, x1, x2, x3] =
      2 * (fSymInt x1 x2 x3 + fSymInt x0 x2 x3 + fSymInt x0 x1 x3) +
      g0Int x0 x1 x2 + (x3.val : ℤ) * g1Int x0 x1 x2 + ((x3.val : ℤ) ^ 2) * g2Int x0 x1 x2 := by
  decide

private lemma rRem_poly_eq : ∀ a : Fin 4 → Fin 4,
    qWitness a = fSym (a 1) (a 2) (a 3) + fSym (a 0) (a 2) (a 3) + fSym (a 0) (a 1) (a 3) +
      g0 (a 0) (a 1) (a 2) + (a 3 : ℚ) * g1 (a 0) (a 1) (a 2) +
      ((a 3 : ℚ) ^ 2) * g2 (a 0) (a 1) (a 2) := by
  intro a
  have ha : a = ![a 0, a 1, a 2, a 3] := by funext i; fin_cases i <;> rfl
  have hint := rRem_int_eq (a 0) (a 1) (a 2) (a 3)
  have hrat : (2 : ℚ) * (qWitInt ![a 0, a 1, a 2, a 3] : ℚ) =
      2 * ((fSymInt (a 1) (a 2) (a 3) : ℚ) + (fSymInt (a 0) (a 2) (a 3) : ℚ) + (fSymInt (a 0) (a 1) (a 3) : ℚ)) +
      (g0Int (a 0) (a 1) (a 2) : ℚ) + ((a 3).val : ℚ) * (g1Int (a 0) (a 1) (a 2) : ℚ) +
      (((a 3).val : ℚ) ^ 2) * (g2Int (a 0) (a 1) (a 2) : ℚ) := by
    exact_mod_cast hint
  dsimp only [qWitness, fSym, g0, g1, g2]
  conv_lhs => rw [ha]
  linarith

/-- **Sharpness Witness at $k = 4, D = 4$**:
At the boundary alphabet size $D = d_3 + 1 = 4$, the non-staircase profile `![1, 1, 1, 3]`
(violating $d_2 \ge 2$) DOES admit a genuine $4$-sunflower tester with `q(a,a,a,a) ≠ 0` for all `a`
and `q(rainbow) ≠ 0`. -/
theorem sharpness_witness_k4_D4 :
    ∃ q : (Fin 4 → Fin 4) → ℚ,
      HasPolySliceDecomp (fun x : Fin 4 => (x.val : ℚ)) q ![1, 1, 1, 3] ∧
      (∀ a : Fin 4, q (fun _ => a) ≠ 0) ∧
      (∀ a : Fin 4 → Fin 4, IsRainbow a → q a ≠ 0) ∧
      VanishesOffSunflower q := by
  refine ⟨qWitness, ?_, ?_, ?_, ?_⟩
  · -- HasPolySliceDecomp with profile ![1, 1, 1, 3]
    let F : ∀ i : Fin 4, Fin ((![1, 1, 1, 3] : Fin 4 → ℕ) i) → (Fin 4 → Fin 4) → ℚ :=
      fun i =>
        match i with
        | ⟨0, _⟩ => fun _ a => fSym (a 1) (a 2) (a 3)
        | ⟨1, _⟩ => fun _ a => fSym (a 0) (a 2) (a 3)
        | ⟨2, _⟩ => fun _ a => fSym (a 0) (a 1) (a 3)
        | ⟨3, _⟩ => fun j a =>
            match j with
            | ⟨0, _⟩ => g0 (a 0) (a 1) (a 2)
            | ⟨1, _⟩ => g1 (a 0) (a 1) (a 2)
            | ⟨2, _⟩ => g2 (a 0) (a 1) (a 2)
    refine ⟨F, ?_, ?_⟩
    · intro i j a b hab
      fin_cases i
      · simp only [F]; rw [hab 1 (by decide), hab 2 (by decide), hab 3 (by decide)]
      · simp only [F]; rw [hab 0 (by decide), hab 2 (by decide), hab 3 (by decide)]
      · simp only [F]; rw [hab 0 (by decide), hab 1 (by decide), hab 3 (by decide)]
      · fin_cases j
        · simp only [F]; rw [hab 0 (by decide), hab 1 (by decide), hab 2 (by decide)]
        · simp only [F]; rw [hab 0 (by decide), hab 1 (by decide), hab 2 (by decide)]
        · simp only [F]; rw [hab 0 (by decide), hab 1 (by decide), hab 2 (by decide)]
    · intro a
      rw [rRem_poly_eq a, Fin.sum_univ_four]
      have h0 : (∑ j : Fin ((![1, 1, 1, 3] : Fin 4 → ℕ) 0),
          ((a 0).val : ℚ) ^ (j : ℕ) * F 0 j a) = fSym (a 1) (a 2) (a 3) := by
        change ∑ j : Fin 1, _ = _; simp [F]
      have h1 : (∑ j : Fin ((![1, 1, 1, 3] : Fin 4 → ℕ) 1),
          ((a 1).val : ℚ) ^ (j : ℕ) * F 1 j a) = fSym (a 0) (a 2) (a 3) := by
        change ∑ j : Fin 1, _ = _; simp [F]
      have h2 : (∑ j : Fin ((![1, 1, 1, 3] : Fin 4 → ℕ) 2),
          ((a 2).val : ℚ) ^ (j : ℕ) * F 2 j a) = fSym (a 0) (a 1) (a 3) := by
        change ∑ j : Fin 1, _ = _; simp [F]
      have h3 : (∑ j : Fin ((![1, 1, 1, 3] : Fin 4 → ℕ) 3),
          ((a 3).val : ℚ) ^ (j : ℕ) * F 3 j a) =
          g0 (a 0) (a 1) (a 2) + ((a 3).val : ℚ) * g1 (a 0) (a 1) (a 2) +
          ((a 3).val : ℚ) ^ 2 * g2 (a 0) (a 1) (a 2) := by
        change ∑ j : Fin 3, _ = _; rw [Fin.sum_univ_three]; simp [F]
      rw [h0, h1, h2, h3]; ring
  · intro a; fin_cases a <;> decide
  · intro a hrain
    have h : ∀ x0 x1 x2 x3 : Fin 4,
        (x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3) →
        qWitness ![x0, x1, x2, x3] ≠ 0 := by decide
    have ha : a = ![a 0, a 1, a 2, a 3] := by funext i; fin_cases i <;> rfl
    rw [ha]
    refine h (a 0) (a 1) (a 2) (a 3) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun he => absurd (hrain he) (by decide)
    · exact fun he => absurd (hrain he) (by decide)
    · exact fun he => absurd (hrain he) (by decide)
    · exact fun he => absurd (hrain he) (by decide)
    · exact fun he => absurd (hrain he) (by decide)
    · exact fun he => absurd (hrain he) (by decide)
  · intro a hnotmono hnotrain
    unfold qWitness qWitInt
    have h1 : ¬ (a 0 = a 1 ∧ a 0 = a 2 ∧ a 0 = a 3) := by
      rintro ⟨h01, h02, h03⟩
      apply hnotmono
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all
    have h2 : ¬ (a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 0 ≠ a 3 ∧ a 1 ≠ a 2 ∧ a 1 ≠ a 3 ∧ a 2 ≠ a 3) := by
      rintro ⟨h01, h02, h03, h12, h13, h23⟩
      apply hnotrain
      intro i j heq
      fin_cases i <;> fin_cases j <;> simp_all
    simp [h1, h2]

end SharpnessWitness

end Sunflower
