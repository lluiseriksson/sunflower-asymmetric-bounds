import Sunflower.LinearRank
import Sunflower.Interpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymmetric Stage-Dimension Weighted Bounds for Vector $k$-Sunflowers

We prove **Theorem 1A** (`vector_sunflower_tilted_bound`) and **Corollary 1B**
(`vector_sunflower_closed_form`):
1. Exploiting the exact staircase stage subspaces $U_i = \mathrm{Span}\{1, t, \dots, t^{i-1}\}$
   ($\dim U_i = i$ for $i = 1, \dots, k - 1$) via weighted pigeonhole and exponential tilting
   (`Fintype.prod_sum`), we obtain for every $k$-sunflower-free $V \subseteq [D]^n$, every
   nonnegative weight vector $\sum_{i=1}^{k-1} \alpha_i = 1$, and every tilt vector $u_i \ge 1$:
   $$|V| \le \sum_{i=1}^{k-1} \left(\frac{u_i \cdot i + (D - i)}{u_i^{\alpha_i}}\right)^n.$$
2. Specializing to a uniform tilt $u \ge 1$ and $D = \frac{5}{2} k(k - 1)$ with $u = 5$ gives
   the closed-form exponential saving $|V| \le (k - 1) (D \cdot e^{-\lambda})^n$ with
   $\lambda = \frac{\log 5 - 4/5}{k - 1}$.
-/

namespace Sunflower

open scoped BigOperators
open Polynomial

section MonomialBasis

/-- Every function `g : Fin D → ℚ` is a linear combination of the `D` monomials
`x ↦ (x.val : ℚ) ^ j` for `j : Fin D` (Lagrange interpolation on `Fin D`). -/
lemma exists_poly_repr_fin (D : ℕ) (g : Fin D → ℚ) :
    ∃ c : Fin D → ℚ, ∀ x : Fin D, g x = ∑ j : Fin D, c j * (x.val : ℚ) ^ (j : ℕ) := by
  by_cases hD : D = 0
  · subst hD; exact ⟨fun i => i.elim0, fun x => x.elim0⟩
  · -- Construct Lagrange interpolant P(X) of degree < D agreeing with g on Fin D
    let L : ℚ[X] := ∑ y : Fin D,
      C (g y * (∏ z ∈ Finset.univ.erase y, ((y.val : ℚ) - (z.val : ℚ)))⁻¹) *
        ∏ z ∈ Finset.univ.erase y, (X - C (z.val : ℚ))
    have hdeg : L.natDegree < D := by
      have hle : L.natDegree ≤ D - 1 := by
        refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
        refine Finset.sup_le (fun y _ => ?_)
        have hcard : (Finset.univ.erase y).card = D - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
        calc (C _ * ∏ z ∈ Finset.univ.erase y, (X - C (z.val : ℚ))).natDegree
            ≤ (C _).natDegree + (∏ z ∈ Finset.univ.erase y, (X - C (z.val : ℚ))).natDegree :=
              Polynomial.natDegree_mul_le
          _ = (∏ z ∈ Finset.univ.erase y, (X - C (z.val : ℚ))).natDegree := by
              rw [Polynomial.natDegree_C, zero_add]
          _ ≤ ∑ z ∈ Finset.univ.erase y, (X - C (z.val : ℚ)).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ = ∑ _z ∈ Finset.univ.erase y, 1 :=
              Finset.sum_congr rfl (fun z _ => Polynomial.natDegree_X_sub_C _)
          _ = D - 1 := by simp [hcard]
      omega
    refine ⟨fun j => L.coeff j.val, fun x => ?_⟩
    have heval : L.eval (x.val : ℚ) = g x := by
      dsimp only [L]
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single x]
      · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        have hne : (∏ z ∈ Finset.univ.erase x, ((x.val : ℚ) - (z.val : ℚ))) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr (fun z hz => ?_)
          have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
          exact sub_ne_zero.mpr (fun h => hzx (Fin.ext (Nat.cast_injective h.symm)))
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      · intro y _ hyx
        simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        have hx_mem : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hyx.symm, Finset.mem_univ x⟩
        have hp0 : (∏ z ∈ Finset.univ.erase y, ((x.val : ℚ) - (z.val : ℚ))) = 0 :=
          Finset.prod_eq_zero hx_mem (sub_self (x.val : ℚ))
        rw [hp0, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ x)).elim
    rw [← heval, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]

/-- Multivariate extension: every function `g : (Fin n → Fin D) → ℚ` (or in fact any function on
`Fin k → Fin D`) is a linear combination of monomials `x ↦ ∏ r, (x r : ℚ) ^ (e r)` with
`e : Fin n → Fin D`. -/
lemma exists_multivar_poly_repr {m D : ℕ} (g : (Fin m → Fin D) → ℚ) :
    ∃ c : (Fin m → Fin D) → ℚ, ∀ x : Fin m → Fin D,
      g x = ∑ e : Fin m → Fin D, c e * ∏ r : Fin m, (x r : ℚ) ^ (e r : ℕ) := by
  induction m with
  | zero =>
    refine ⟨fun _ => g (fun i => i.elim0), fun x => ?_⟩
    have hx : x = (fun i => i.elim0) := funext (fun i => i.elim0)
    rw [hx]
    simp
  | succ m ih =>
    -- For each fixed head value y : Fin D, expand g (Fin.cons y ·) in the tail variables
    have htail : ∀ y : Fin D, ∃ c : (Fin m → Fin D) → ℚ, ∀ t : Fin m → Fin D,
        g (Fin.cons y t) = ∑ e : Fin m → Fin D, c e * ∏ r : Fin m, (t r : ℚ) ^ (e r : ℕ) :=
      fun y => ih (fun t => g (Fin.cons y t))
    choose ctail hctail using htail
    -- For each tail exponent e, expand y ↦ ctail y e in the head variable y
    have hhead : ∀ e : Fin m → Fin D, ∃ d : Fin D → ℚ, ∀ y : Fin D,
        ctail y e = ∑ j : Fin D, d j * (y.val : ℚ) ^ (j : ℕ) :=
      fun e => exists_poly_repr_fin D (fun y => ctail y e)
    choose chead hchead using hhead
    refine ⟨fun e => chead (fun r => e r.succ) (e 0), fun x => ?_⟩
    have hx : x = Fin.cons (x 0) (fun r => x r.succ) := (Fin.cons_self_tail x).symm
    conv_lhs => rw [hx]
    rw [hctail (x 0) (fun r => x r.succ)]
    simp_rw [hchead _ (x 0), Finset.sum_mul]
    -- Reindex ∑ e : Fin m → Fin D, ∑ j : Fin D as ∑ E : Fin (m + 1) → Fin D
    let eqv : (Fin (m + 1) → Fin D) ≃ Fin D × (Fin m → Fin D) :=
      { toFun := fun E => (E 0, fun r => E r.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun E => Fin.cons_self_tail E
        right_inv := fun ⟨j, e⟩ => by ext <;> simp }
    symm
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hprod : (∏ r : Fin (m + 1), (x r : ℚ) ^ (((Fin.cons j e : Fin (m + 1) → Fin D) r : Fin D) : ℕ)) =
        (x 0 : ℚ) ^ (j : ℕ) * ∏ r : Fin m, (x r.succ : ℚ) ^ (e r : ℕ) := by
      rw [Fin.prod_univ_succ]; simp
    change chead (fun r => (Fin.cons j e : Fin (m + 1) → Fin D) r.succ)
        ((Fin.cons j e : Fin (m + 1) → Fin D) 0) *
        ∏ r : Fin (m + 1), (x r : ℚ) ^ (((Fin.cons j e : Fin (m + 1) → Fin D) r : Fin D) : ℕ) =
      (chead e j * (x 0 : ℚ) ^ (j : ℕ)) * ∏ r : Fin m, (x r.succ : ℚ) ^ (e r : ℕ)
    rw [hprod]
    simp [mul_assoc]

end MonomialBasis

section TiltedAsymmetricBound

/-- Tilted counting lemma via `Fintype.prod_sum` (5-line binomial-theorem bound!):
for any `d ≤ D`, threshold `α : ℝ`, and tilt `u ≥ 1`, the number of tuples `e : Fin n → Fin D`
having at least `α * n` coordinates with `(e r).val < d` is at most
`((u * d + (D - d)) / u ^ α) ^ n`. -/
lemma card_low_deg_tuples_le {D n d : ℕ} (hd : d ≤ D)
    {α u : ℝ} (hu : 1 ≤ u) :
    ((Finset.univ.filter (fun e : Fin n → Fin D =>
        α * (n : ℝ) ≤ ((Finset.univ.filter (fun r : Fin n => (e r).val < d)).card : ℝ))).card : ℝ) ≤
      ((u * (d : ℝ) + ((D - d : ℕ) : ℝ)) / u ^ α) ^ n := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hupow_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu_pos α
  let S := Finset.univ.filter (fun e : Fin n → Fin D =>
    α * (n : ℝ) ≤ ((Finset.univ.filter (fun r : Fin n => (e r).val < d)).card : ℝ))
  let cnt : (Fin n → Fin D) → ℕ := fun e =>
    (Finset.univ.filter (fun r : Fin n => (e r).val < d)).card
  -- Step 1: |S| = ∑_{e ∈ S} 1 ≤ ∑_{e ∈ S} u^(cnt e - α n) ≤ ∑_{e} u^(cnt e - α n)
  have h1 : (S.card : ℝ) ≤ ∑ e : Fin n → Fin D, u ^ ((cnt e : ℝ) - α * (n : ℝ)) := by
    calc (S.card : ℝ)
        = ∑ _e ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ S, u ^ ((cnt e : ℝ) - α * (n : ℝ)) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          have hge : 0 ≤ (cnt e : ℝ) - α * (n : ℝ) := by
            have := (Finset.mem_filter.mp he).2
            dsimp only [cnt]; linarith
          exact Real.one_le_rpow hu hge
      _ ≤ ∑ e : Fin n → Fin D, u ^ ((cnt e : ℝ) - α * (n : ℝ)) := by
          refine Finset.sum_le_univ_sum_of_nonneg (fun e => (Real.rpow_pos_of_pos hu_pos _).le)
  -- Step 2: Factor out u^(-(α n)) and write u^(cnt e) = ∏ r, (if (e r).val < d then u else 1)
  have hprod_eq : ∀ e : Fin n → Fin D,
      u ^ ((cnt e : ℝ) - α * (n : ℝ)) =
      (u ^ α)⁻¹ ^ n * ∏ r : Fin n, (if (e r).val < d then u else (1 : ℝ)) := by
    intro e
    have hsplit : u ^ ((cnt e : ℝ) - α * (n : ℝ)) = u ^ (cnt e : ℝ) / u ^ (α * (n : ℝ)) :=
      Real.rpow_sub hu_pos _ _
    rw [hsplit, div_eq_inv_mul]
    have hden : (u ^ (α * (n : ℝ)))⁻¹ = (u ^ α)⁻¹ ^ n := by
      rw [Real.rpow_mul hu_pos.le, Real.rpow_natCast, inv_pow]
    have hnum : u ^ (cnt e : ℝ) = ∏ r : Fin n, (if (e r).val < d then u else (1 : ℝ)) := by
      rw [Real.rpow_natCast, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hden, hnum]
  simp_rw [hprod_eq, ← Finset.mul_sum] at h1
  -- Step 3: Apply Fintype.prod_sum!
  have hdist : (∑ e : Fin n → Fin D, ∏ r : Fin n, (if (e r).val < d then u else (1 : ℝ))) =
      ∏ _r : Fin n, ∑ x : Fin D, (if x.val < d then u else (1 : ℝ)) :=
    (Fintype.prod_sum (fun (_r : Fin n) (x : Fin D) => if x.val < d then u else (1 : ℝ))).symm
  rw [hdist] at h1
  -- Step 4: Evaluate ∑ x : Fin D, (if x.val < d then u else 1) = u * d + (D - d)
  have hinner : (∑ x : Fin D, (if x.val < d then u else (1 : ℝ))) =
      u * (d : ℝ) + ((D - d : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hcard_lt : (Finset.univ.filter (fun x : Fin D => x.val < d)).card = d := by
      have hinj : (Finset.univ.filter (fun x : Fin D => x.val < d)).image Fin.val = Finset.range d := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
    have hcard_ge : (Finset.univ.filter (fun x : Fin D => ¬ x.val < d)).card = D - d := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D)))
        (p := fun x : Fin D => x.val < d)
      rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [hcard_lt, hcard_ge]; ring
  rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  calc (S.card : ℝ)
      ≤ (u ^ α)⁻¹ ^ n * (u * (d : ℝ) + ((D - d : ℕ) : ℝ)) ^ n := h1
    _ = ((u * (d : ℝ) + ((D - d : ℕ) : ℝ)) / u ^ α) ^ n := by
        rw [div_eq_inv_mul, mul_pow]

/-- **Theorem 1A (Asymmetric Stage-Dimension Weighted Vector Bound)**:
For every $k \ge 3$ (written `k + 1` with `1 ≤ k`), alphabet size $D \ge k$, dimension $n \ge 1$,
every $(k + 1)$-sunflower-free subset $V \subseteq [D]^n$, every weight vector
$\alpha : \mathrm{Fin}\ k \to \mathbb{R}$ summing to $1$, and every tilt vector $u_i \ge 1$:
$$|V| \le \sum_{i : \mathrm{Fin}\ k} \left(\frac{u_i \cdot (i + 1) + (D - (i + 1))}{u_i^{\alpha_i}}\right)^n.$$ -/
theorem vector_sunflower_tilted_bound {k D n : ℕ} (hk : 1 ≤ k) (hD : k ≤ D)
    (V : Finset (Fin n → Fin D)) (hV : IsVectorSunflowerFree (k + 1) V)
    (α u : Fin k → ℝ) (hα_sum : ∑ i : Fin k, α i = 1) (hu : ∀ i, 1 ≤ u i) :
    (V.card : ℝ) ≤
      ∑ i : Fin k, ((u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / u i ^ α i) ^ n := by
  -- Step 1: Obtain the staircase local tester q : (Fin (k + 1) → Fin D) → ℚ of profile (0, 1, ..., k)
  have hval_inj : Function.Injective (fun x : Fin D => (x.val : ℚ)) := fun x y h =>
    Fin.ext (Nat.cast_injective h)
  obtain ⟨q, hq_mono, hq_rain, hq_van, hq_dec⟩ :=
    exists_staircase_tester (k := k + 1) (by omega) hval_inj
  -- Define global product sunflower tester T
  let T : (Fin (k + 1) → Fin n → Fin D) → ℚ := fun x => ∏ r : Fin n, q (fun i => x i r)
  have hT_tester : IsSunflowerTester T := by
    intro x
    dsimp only [T]
    rw [Finset.prod_ne_zero_iff]
    constructor
    · intro h r
      by_contra hnot
      push Not at hnot
      exact h r (Finset.mem_univ r) (hq_van _ hnot.1 hnot.2)
    · intro h r _
      rcases h r with hmono | hrain
      · rw [hq_mono _ hmono]; exact one_ne_zero
      · exact hq_rain _ hrain
  have hT_diag : IsKDiagonalOn V T := isSunflowerTester_isKDiagonalOn hV hT_tester
  -- Step 2: Expand q into monomials over (Fin (k + 1) → Fin D) such that every active monomial
  -- has some i : Fin k with exponent at coordinate i.succ strictly less than i.val + 1!
  rcases hq_dec with ⟨F, hFindep, hq_eq⟩
  -- For each i : Fin k and j : Fin (i.val + 1), expand F i.succ j in all (k + 1) variables
  -- (since F i.succ j is independent of coordinate i.succ, setting coordinate i.succ to 0
  -- gives a function of the remaining k variables, expanded into monomials with exponent 0 at i.succ).
  have hF_poly : ∀ (i : Fin k) (j : Fin (i.val + 1)),
      ∃ c : (Fin (k + 1) → Fin D) → ℚ,
        (∀ e, c e ≠ 0 → e i.succ = ⟨0, by omega⟩) ∧
        ∀ a : Fin (k + 1) → Fin D,
          F i.succ j a = ∑ e : Fin (k + 1) → Fin D, c e * ∏ l : Fin (k + 1), (a l : ℚ) ^ (e l : ℕ) := by
    intro i j
    -- Reindex coordinates other than i.succ via Fin.succAbove i.succ / Fin.predAbove
    -- Define the inverse of succAbove i.succ on l ≠ i.succ directly using Fin.predAbove!
    let predOf : ∀ l : Fin (k + 1), l ≠ i.succ → Fin k := fun l hl =>
      if hlt : l.val < i.succ.val then ⟨l.val, by omega⟩
      else ⟨l.val - 1, by
        have hne : l.val ≠ i.succ.val := fun h => hl (Fin.ext h)
        omega⟩
    have hpred_succAbove : ∀ r : Fin k, predOf (i.succ.succAbove r) (Fin.succAbove_ne i.succ r) = r := by
      intro r
      dsimp only [predOf, Fin.succAbove]
      split_ifs with h1 h2 h3
      · exact Fin.ext rfl
      · exfalso
        have hlt : r.castSucc < i.succ := h1
        exact h2 hlt
      · exfalso
        have hge : i.succ ≤ r.castSucc := le_of_not_gt h1
        have : i.succ.val ≤ r.val := hge
        have : r.succ.val = r.val + 1 := rfl
        omega
      · exact Fin.ext (by simp)
    have hsuccAbove_pred : ∀ (l : Fin (k + 1)) (hl : l ≠ i.succ),
        i.succ.succAbove (predOf l hl) = l := by
      intro l hl
      have hne : l.val ≠ i.succ.val := fun h => hl (Fin.ext h)
      dsimp only [predOf, Fin.succAbove]
      split_ifs with h1 h2 h3
      · exact Fin.ext rfl
      · exfalso; apply h2; exact Fin.lt_def.mpr h1
      · exfalso
        have : (⟨l.val - 1, by omega⟩ : Fin k).castSucc < i.succ := h3
        have : l.val - 1 < i.succ.val := this
        omega
      · exact Fin.ext (by dsimp; omega)
    let gRest : (Fin k → Fin D) → ℚ :=
      fun b => F i.succ j (fun l =>
        if hl : l = i.succ then ⟨0, by omega⟩
        else b (predOf l hl))
    obtain ⟨cRest, hcRest⟩ := exists_multivar_poly_repr gRest
    let eLift : (Fin k → Fin D) → (Fin (k + 1) → Fin D) :=
      fun e l => if hl : l = i.succ then ⟨0, by omega⟩ else e (predOf l hl)
    have heLift_inj : Function.Injective eLift := by
      intro e₁ e₂ hEq
      funext r
      have h1 := congrFun hEq (i.succ.succAbove r)
      have hne : i.succ.succAbove r ≠ i.succ := Fin.succAbove_ne i.succ r
      simp only [eLift, hne, dite_false, hpred_succAbove] at h1
      exact h1
    let c : (Fin (k + 1) → Fin D) → ℚ :=
      fun e => if h : e i.succ = ⟨0, by omega⟩ then cRest (fun r => e (i.succ.succAbove r)) else 0
    refine ⟨c, ?_, ?_⟩
    · intro e hne
      by_contra h0
      exact hne (by simp [c, h0])
    · intro a
      let b : Fin k → Fin D := fun r => a (i.succ.succAbove r)
      have ha_eq : F i.succ j a = gRest b := by
        dsimp only [gRest]
        apply hFindep i.succ j
        intro l hl
        simp only [hl, dite_false, b, hsuccAbove_pred l hl]
      rw [ha_eq, hcRest b]
      have hsum_img : (∑ E ∈ Finset.univ.image eLift,
          c E * ∏ l : Fin (k + 1), (a l : ℚ) ^ (E l : ℕ)) =
          ∑ e : Fin k → Fin D, cRest e * ∏ r : Fin k, (b r : ℚ) ^ (e r : ℕ) := by
        rw [Finset.sum_image (fun x _ y _ h => heLift_inj h)]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hc_eq : c (eLift e) = cRest e := by
          dsimp only [c, eLift]
          simp [Fin.succAbove_ne, hpred_succAbove]
        have hprod_eq : (∏ l : Fin (k + 1), (a l : ℚ) ^ ((eLift e l : Fin D) : ℕ)) =
            ∏ r : Fin k, (b r : ℚ) ^ (e r : ℕ) := by
          rw [Fin.prod_univ_succAbove _ i.succ]
          have h0 : (eLift e i.succ : Fin D) = ⟨0, by omega⟩ := by simp [eLift]
          rw [h0]; simp only [pow_zero, one_mul]
          refine Finset.prod_congr rfl (fun r _ => ?_)
          simp [eLift, Fin.succAbove_ne, hpred_succAbove, b]
        rw [hc_eq, hprod_eq]
      rw [← hsum_img]
      refine Finset.sum_subset (Finset.subset_univ _) (fun E _ hnot => ?_)
      have hc0 : c E = 0 := by
        by_contra hne
        have hE0 : E i.succ = ⟨0, by omega⟩ := by
          by_contra h0; exact hne (by simp [c, h0])
        apply hnot
        refine Finset.mem_image.mpr ⟨fun r => E (i.succ.succAbove r), Finset.mem_univ _, ?_⟩
        funext l
        by_cases hl : l = i.succ
        · subst hl; simp [eLift, hE0]
        · simp [eLift, hl, hsuccAbove_pred l hl]
      rw [hc0, zero_mul]
  choose cF hcF_zero hcF_eq using hF_poly
  -- Combine into a single monomial expansion of q with coeff cq : (Fin (k + 1) → Fin D) → ℚ
  -- where cq e ≠ 0 implies ∃ i : Fin k, (e i.succ).val < i.val + 1!
  let cq : (Fin (k + 1) → Fin D) → ℚ := fun e =>
    ∑ i : Fin k, if hj : (e i.succ).val < i.val + 1 then
      cF i ⟨(e i.succ).val, hj⟩ (Function.update e i.succ ⟨0, by omega⟩)
    else 0
  have hcq_supp : ∀ e : Fin (k + 1) → Fin D, cq e ≠ 0 → ∃ i : Fin k, (e i.succ).val < i.val + 1 := by
    intro e hne
    by_contra hall
    push Not at hall
    apply hne
    dsimp only [cq]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hi := hall i
    have hnot : ¬ ((e i.succ).val < i.val + 1) := by omega
    simp [hnot]
  have hq_monom : ∀ a : Fin (k + 1) → Fin D,
      q a = ∑ e : Fin (k + 1) → Fin D, cq e * ∏ l : Fin (k + 1), (a l : ℚ) ^ (e l : ℕ) := by
    intro a
    rw [hq_eq a, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    simp_rw [hcF_eq, Finset.mul_sum]
    dsimp only [cq]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    -- Bijection between {(j, e) | e i.succ = 0} and {E | (E i.succ).val < i.val + 1}
    -- Simply rewrite LHS by restricting e to {e | e i.succ = 0} (since cF i j e = 0 otherwise)
    have hlhs : (∑ j : Fin (i.val + 1), ∑ e : Fin (k + 1) → Fin D,
        (a i.succ : ℚ) ^ (j : ℕ) *
          (cF i j e * ∏ l : Fin (k + 1), (a l : ℚ) ^ (e l : ℕ))) =
        ∑ E : Fin (k + 1) → Fin D,
          (if hj : (E i.succ).val < i.val + 1 then
            cF i ⟨(E i.succ).val, hj⟩ (Function.update E i.succ ⟨0, by omega⟩) else 0) *
            ∏ l : Fin (k + 1), (a l : ℚ) ^ (E l : ℕ) := by
      -- For each fixed E, match the single (j, e) pair with j = E i.succ and e = update E i.succ 0
      -- Express LHS as ∑ e0 ∈ {e | e i.succ = 0}, ∑ j : Fin (i.val + 1), ...
      let Z := Finset.univ.filter (fun e : Fin (k + 1) → Fin D => e i.succ = ⟨0, by omega⟩)
      have h1 : (∑ j : Fin (i.val + 1), ∑ e : Fin (k + 1) → Fin D,
          (a i.succ : ℚ) ^ (j : ℕ) *
            (cF i j e * ∏ l : Fin (k + 1), (a l : ℚ) ^ (e l : ℕ))) =
          ∑ j : Fin (i.val + 1), ∑ e ∈ Z,
            cF i j e * ∏ l : Fin (k + 1),
              (a l : ℚ) ^ ((Function.update e i.succ ⟨j.val, by omega⟩ l : Fin D) : ℕ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_subset (Finset.subset_univ Z)]
        · refine Finset.sum_congr rfl (fun e he => ?_)
          have he0 : e i.succ = ⟨0, by omega⟩ := (Finset.mem_filter.mp he).2
          have hprod : (a i.succ : ℚ) ^ (j : ℕ) * ∏ l : Fin (k + 1), (a l : ℚ) ^ (e l : ℕ) =
              ∏ l : Fin (k + 1),
                (a l : ℚ) ^ ((Function.update e i.succ ⟨j.val, by omega⟩ l : Fin D) : ℕ) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun l => (a l : ℚ) ^ (e l : ℕ)) (Finset.mem_univ i.succ)]
            rw [← Finset.mul_prod_erase Finset.univ
              (fun l => (a l : ℚ) ^ ((Function.update e i.succ ⟨j.val, by omega⟩ l : Fin D) : ℕ))
              (Finset.mem_univ i.succ)]
            simp only [he0, pow_zero, one_mul, Function.update_self]
            congr 1
            refine Finset.prod_congr rfl (fun l hl => ?_)
            have hne : l ≠ i.succ := (Finset.mem_erase.mp hl).1
            simp [Function.update_of_ne hne]
          calc (a i.succ : ℚ) ^ (j : ℕ) * (cF i j e * ∏ l : Fin (k + 1), (a l : ℚ) ^ (e l : ℕ))
              = cF i j e * ((a i.succ : ℚ) ^ (j : ℕ) * ∏ l : Fin (k + 1), (a l : ℚ) ^ (e l : ℕ)) := by ring
            _ = cF i j e * _ := by rw [hprod]
        · intro e _ hnot
          have hne0 : e i.succ ≠ ⟨0, by omega⟩ := by simpa [Z] using hnot
          have hc0 : cF i j e = 0 := by by_contra h; exact hne0 (hcF_zero i j e h)
          rw [hc0, zero_mul, mul_zero]
      rw [h1]
      -- Now match ∑ (j, e) ∈ univ ×ˢ Z with ∑ E ∈ {E | (E i.succ).val < i.val + 1}
      let W := Finset.univ.filter (fun E : Fin (k + 1) → Fin D => (E i.succ).val < i.val + 1)
      have hrhs : (∑ E : Fin (k + 1) → Fin D,
          (if hj : (E i.succ).val < i.val + 1 then
            cF i ⟨(E i.succ).val, hj⟩ (Function.update E i.succ ⟨0, by omega⟩) else 0) *
            ∏ l : Fin (k + 1), (a l : ℚ) ^ (E l : ℕ)) =
          ∑ E ∈ W,
            (if hj : (E i.succ).val < i.val + 1 then
              cF i ⟨(E i.succ).val, hj⟩ (Function.update E i.succ ⟨0, by omega⟩) else 0) *
              ∏ l : Fin (k + 1), (a l : ℚ) ^ (E l : ℕ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ W) (fun E _ hnot => ?_)
        have hlt : ¬ ((E i.succ).val < i.val + 1) := by simpa [W] using hnot
        simp [hlt]
      rw [hrhs, ← Finset.sum_product']
      refine Finset.sum_nbij (fun p : Fin (i.val + 1) × (Fin (k + 1) → Fin D) =>
          Function.update p.2 i.succ ⟨p.1.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        exact p.1.isLt
      · intro p₁ hp₁ p₂ hp₂ hEq
        have he1 : p₁.2 i.succ = ⟨0, by omega⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
        have he2 : p₂.2 i.succ = ⟨0, by omega⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
        have hjEq : p₁.1 = p₂.1 := by
          have h := congrFun hEq i.succ
          simp only [Function.update_self, Fin.mk.injEq] at h
          exact Fin.ext h
        have heEq : p₁.2 = p₂.2 := by
          funext l
          by_cases hl : l = i.succ
          · subst hl; rw [he1, he2]
          · have h := congrFun hEq l
            simp only [Function.update_of_ne hl] at h
            exact h
        exact Prod.ext hjEq heEq
      · intro E hE
        have hlt : (E i.succ).val < i.val + 1 := (Finset.mem_filter.mp hE).2
        refine ⟨(⟨(E i.succ).val, hlt⟩, Function.update E i.succ ⟨0, by omega⟩), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self _ _ _⟩⟩
        · funext l
          by_cases hl : l = i.succ
          · subst hl; simp
          · simp [Function.update_of_ne hl]
      · intro p hp
        have he0 : p.2 i.succ = ⟨0, by omega⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        have hupd : Function.update (Function.update p.2 i.succ ⟨p.1.val, by omega⟩) i.succ ⟨0, by omega⟩ = p.2 := by
          funext l
          by_cases hl : l = i.succ
          · subst hl; simp [he0]
          · simp [Function.update_of_ne hl]
        simp only [Function.update_self, p.1.isLt, dite_true, Fin.eta, hupd]
    exact hlhs
  -- Step 3: Expand T(x) = ∏ r, q(x · r) via Fintype.prod_sum and apply weighted pigeonhole!
  let lowSet : Fin k → Finset (Fin n → Fin D) := fun i =>
    Finset.univ.filter (fun e : Fin n → Fin D =>
      α i * (n : ℝ) ≤ ((Finset.univ.filter (fun r : Fin n => (e r).val < i.val + 1)).card : ℝ))
  let monom : (Fin n → Fin D) → ((Fin n → Fin D) → ℚ) :=
    fun e v => ∏ r : Fin n, (v r : ℚ) ^ (e r : ℕ)
  let P : Fin k → Submodule ℚ ((Fin n → Fin D) → ℚ) :=
    fun i => Submodule.span ℚ ((lowSet i).image monom : Set ((Fin n → Fin D) → ℚ))
  -- Every active global exponent table E : Fin n → Fin (k + 1) → Fin D (with ∏ r, cq (E r) ≠ 0)
  -- satisfies ∃ i : Fin k, (fun r => E r i.succ) ∈ lowSet i!
  have hwpig : ∀ E : Fin n → Fin (k + 1) → Fin D,
      (∏ r : Fin n, cq (E r)) ≠ 0 →
      ∃ i : Fin k, (fun r => E r i.succ) ∈ lowSet i := by
    intro E hne
    have hEach : ∀ r : Fin n, ∃ i : Fin k, (E r i.succ).val < i.val + 1 := by
      intro r
      exact hcq_supp (E r) (Finset.prod_ne_zero_iff.mp hne r (Finset.mem_univ r))
    choose idx hidx using hEach
    -- Sum of |{r | idx r = i}| over i : Fin k equals n = ∑ i, α i * n
    have hsum_cnt : (∑ i : Fin k, ((Finset.univ.filter (fun r : Fin n => idx r = i)).card : ℝ)) =
        ∑ i : Fin k, α i * (n : ℝ) := by
      rw [← Finset.sum_mul, hα_sum, one_mul]
      norm_cast
      have hpart := Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ) (t := Finset.univ)
        (fun r _ => Finset.mem_univ (idx r))
      rw [← hpart, Finset.card_univ, Fintype.card_fin]
    have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin k)),
        α i * (n : ℝ) ≤ ((Finset.univ.filter (fun r : Fin n => idx r = i)).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt := Finset.sum_lt_sum_of_nonempty hne_univ hall
      linarith
    rcases hex with ⟨i, _, hi⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hsub_r : Finset.univ.filter (fun r : Fin n => idx r = i) ⊆
        Finset.univ.filter (fun r : Fin n => (E r i.succ).val < i.val + 1) := by
      intro r hr
      have hri : idx r = i := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hri ▸ hidx r⟩
    have hcard_le : ((Finset.univ.filter (fun r : Fin n => idx r = i)).card : ℝ) ≤
        ((Finset.univ.filter (fun r : Fin n => (E r i.succ).val < i.val + 1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_r)
    exact hi.trans hcard_le
  -- Assign each active E to a single slice owner(E) : Fin k
  let owner : (Fin n → Fin (k + 1) → Fin D) → Fin k := fun E =>
    if h : (∏ r : Fin n, cq (E r)) ≠ 0 then Classical.choose (hwpig E h) else ⟨0, by omega⟩
  have howner_mem : ∀ E, (∏ r : Fin n, cq (E r)) ≠ 0 →
      (fun r => E r (owner E).succ) ∈ lowSet (owner E) := by
    intro E hne
    dsimp only [owner]
    rw [dif_pos hne]
    exact Classical.choose_spec (hwpig E hne)
  let m : Fin k → ℕ := fun i => (lowSet i).card
  let p : ∀ i : Fin k, Fin (m i) → (Fin n → Fin D) → ℚ :=
    fun i j => monom ((lowSet i).equivFin.symm j).1
  have hp : ∀ i j, p i j ∈ P i := by
    intro i j
    exact Submodule.subset_span (Finset.mem_image_of_mem monom ((lowSet i).equivFin.symm j).2)
  let G : ∀ i : Fin k, Fin (m i) → (Fin (k + 1) → Fin n → Fin D) → ℚ :=
    fun i j x =>
      ∑ E ∈ Finset.univ.filter (fun E : Fin n → Fin (k + 1) → Fin D =>
          (∏ r : Fin n, cq (E r)) ≠ 0 ∧ owner E = i ∧
            (fun r => E r i.succ) = ((lowSet i).equivFin.symm j).1),
        (∏ r : Fin n, cq (E r)) *
          ∏ l ∈ Finset.univ.erase i.succ, ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ)
  have hGindep : ∀ (i : Fin k) (j : Fin (m i)) (x y : Fin (k + 1) → Fin n → Fin D),
      (∀ l, l ≠ i.succ → x l = y l) → G i j x = G i j y := by
    intro i j x y hxy
    dsimp only [G]
    refine Finset.sum_congr rfl (fun E _ => ?_)
    congr 1
    refine Finset.prod_congr rfl (fun l hl => ?_)
    have hne : l ≠ i.succ := (Finset.mem_erase.mp hl).1
    rw [hxy l hne]
  have hT_decomp : ∀ x : Fin (k + 1) → Fin n → Fin D,
      T x = ∑ i : Fin k, ∑ j : Fin (m i), p i j (x i.succ) * G i j x := by
    intro x
    have hexp : T x = ∑ E : Fin n → Fin (k + 1) → Fin D,
        (∏ r : Fin n, cq (E r)) *
          ∏ l : Fin (k + 1), ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ) := by
      dsimp only [T]
      simp_rw [hq_monom]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun E _ => ?_)
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
    rw [hexp]
    -- Restrict to active E (where ∏ r, cq (E r) ≠ 0)
    let Act := Finset.univ.filter (fun E : Fin n → Fin (k + 1) → Fin D => (∏ r : Fin n, cq (E r)) ≠ 0)
    have hact : (∑ E : Fin n → Fin (k + 1) → Fin D,
        (∏ r : Fin n, cq (E r)) *
          ∏ l : Fin (k + 1), ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ)) =
        ∑ E ∈ Act, (∏ r : Fin n, cq (E r)) *
          ∏ l : Fin (k + 1), ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Act) (fun E _ hnot => ?_)
      have h0 : (∏ r : Fin n, cq (E r)) = 0 := by simpa [Act] using hnot
      rw [h0, zero_mul]
    rw [hact]
    -- Partition Act by (owner E, (lowSet (owner E)).equivFin ⟨fun r => E r (owner E).succ, _⟩)
    -- Rewrite RHS by distributing p i j (x i.succ) into G i j x
    have hrhs : (∑ i : Fin k, ∑ j : Fin (m i), p i j (x i.succ) * G i j x) =
        ∑ i : Fin k, ∑ j : Fin (m i),
          ∑ E ∈ Act.filter (fun E => owner E = i ∧
            (fun r => E r i.succ) = ((lowSet i).equivFin.symm j).1),
            (∏ r : Fin n, cq (E r)) *
              ∏ l : Fin (k + 1), ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      dsimp only [G]
      rw [Finset.mul_sum]
      have hfilt_eq : Finset.univ.filter (fun E : Fin n → Fin (k + 1) → Fin D =>
          (∏ r : Fin n, cq (E r)) ≠ 0 ∧ owner E = i ∧
            (fun r => E r i.succ) = ((lowSet i).equivFin.symm j).1) =
          Act.filter (fun E => owner E = i ∧
            (fun r => E r i.succ) = ((lowSet i).equivFin.symm j).1) := by
        ext E; simp [Act]
      rw [hfilt_eq]
      refine Finset.sum_congr rfl (fun E hE => ?_)
      have hEs : (fun r => E r i.succ) = ((lowSet i).equivFin.symm j).1 :=
        (Finset.mem_filter.mp hE).2.2
      have hprod_split : (∏ l : Fin (k + 1), ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ)) =
          p i j (x i.succ) * ∏ l ∈ Finset.univ.erase i.succ, ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i.succ)]
        congr 1
        dsimp only [p, monom]
        rw [← hEs]
      rw [hprod_split]; ring
    rw [hrhs]
    -- Show ∑ E ∈ Act, f E = ∑ i, ∑ j, ∑ E ∈ Act.filter ..., f E via fiberwise sum
    symm
    have hinner_part : ∀ i : Fin k,
        (∑ j : Fin (m i),
          ∑ E ∈ Act.filter (fun E => owner E = i ∧
            (fun r => E r i.succ) = ((lowSet i).equivFin.symm j).1),
            (∏ r : Fin n, cq (E r)) *
              ∏ l : Fin (k + 1), ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ)) =
        ∑ E ∈ Act.filter (fun E => owner E = i),
          (∏ r : Fin n, cq (E r)) *
            ∏ l : Fin (k + 1), ∏ r : Fin n, (x l r : ℚ) ^ (E r l : ℕ) := by
      intro i
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext E
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, hAct, hown, _⟩; exact ⟨hAct, hown⟩
        · rintro ⟨hAct, hown⟩
          have hne : (∏ r : Fin n, cq (E r)) ≠ 0 := (Finset.mem_filter.mp hAct).2
          have hmem : (fun r => E r i.succ) ∈ lowSet i := hown ▸ howner_mem E hne
          refine ⟨(lowSet i).equivFin ⟨fun r => E r i.succ, hmem⟩, hAct, hown, ?_⟩
          simp
      · intro j₁ _ j₂ _ hjne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro E hE₁ hE₂
        have h1 := (Finset.mem_filter.mp hE₁).2.2
        have h2 := (Finset.mem_filter.mp hE₂).2.2
        have hsub_eq : ((lowSet i).equivFin.symm j₁ : {e // e ∈ lowSet i}) =
            (lowSet i).equivFin.symm j₂ := Subtype.ext (h1.symm.trans h2)
        exact hjne ((lowSet i).equivFin.symm.injective hsub_eq)
    simp_rw [hinner_part]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext E
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hAct, _⟩ => hAct, fun hAct => ⟨owner E, hAct, rfl⟩⟩
    · intro i₁ _ i₂ _ hine
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro E hE₁ hE₂
      exact hine ((Finset.mem_filter.mp hE₁).2.symm.trans (Finset.mem_filter.mp hE₂).2)
  -- Step 4: Apply card_le_sum_finrank and bound finrank (P i) ≤ (lowSet i).card!
  have hcard_nat : V.card ≤ ∑ i : Fin k, Module.finrank ℚ (P i) :=
    card_le_sum_finrank V T hT_diag P m p hp G hGindep hT_decomp
  have hfin_le : ∀ i : Fin k, Module.finrank ℚ (P i) ≤ (lowSet i).card := by
    intro i
    dsimp only [P]
    have h1 := finrank_span_le_card (R := ℚ) (M := (Fin n → Fin D) → ℚ)
      ((lowSet i).image monom : Set ((Fin n → Fin D) → ℚ))
    have h2 : (((lowSet i).image monom : Finset _).card) ≤ (lowSet i).card :=
      Finset.card_image_le
    have h3 : (((lowSet i).image monom : Set ((Fin n → Fin D) → ℚ)).toFinset).card =
        ((lowSet i).image monom).card := by simp
    exact h1.trans (h3.symm ▸ h2)
  have hcard_low : V.card ≤ ∑ i : Fin k, (lowSet i).card :=
    hcard_nat.trans (Finset.sum_le_sum (fun i _ => hfin_le i))
  calc (V.card : ℝ)
      ≤ ((∑ i : Fin k, (lowSet i).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard_low
    _ = ∑ i : Fin k, ((lowSet i).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ i : Fin k, ((u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / u i ^ α i) ^ n := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact card_low_deg_tuples_le (by omega) (hu i)

/-- **Corollary 1B (Uniform-Tilt Closed-Form Vector Bound)**:
Choosing uniform tilt `u = 5` and `D = 5 * k * (k - 1) / 2` (for any `k ≥ 3`), every
`k`-sunflower-free subset `V ⊆ [D]^n` satisfies
`(|V| : ℝ) ≤ (k - 1) * (D * Real.exp (-((Real.log 5 - 4 / 5) / (k - 1)))) ^ n`. -/
theorem vector_sunflower_closed_form {k n : ℕ} (hk : 3 ≤ k)
    (V : Finset (Fin n → Fin (5 * k * (k - 1) / 2)))
    (hV : IsVectorSunflowerFree k V) :
    (V.card : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) *
        (((5 * k * (k - 1) / 2 : ℕ) : ℝ) *
          Real.exp (-((Real.log 5 - (4 : ℝ) / 5) / ((k - 1 : ℕ) : ℝ)))) ^ n := by
  let D : ℕ := 5 * k * (k - 1) / 2
  have h2dvd : 2 ∣ 5 * k * (k - 1) := by
    have heven : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · refine ⟨(2 * m + 1) * m, ?_⟩
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this]; ring
    rcases heven with ⟨q, hq⟩
    exact ⟨5 * q, by rw [mul_assoc, hq]; ring⟩
  have hD_real : (D : ℝ) = (5 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
    have hmul : 2 * D = 5 * k * (k - 1) := Nat.mul_div_cancel' h2dvd
    have hmulR : (2 : ℝ) * (D : ℝ) = (5 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    rw [hD_real]
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1R : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 0 < k - 1 := by omega
      exact_mod_cast this
    positivity
  have hlog5_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  let lam : ℝ := (Real.log 5 - (4 : ℝ) / 5) / ((k - 1 : ℕ) : ℝ)
  let α : Fin (k - 1) → ℝ := fun i =>
    (lam + 4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ)) / Real.log 5
  have hsum_i : (∑ i : Fin (k - 1), ((i.val + 1 : ℕ) : ℝ)) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
    have h2 : 2 * ∑ i : Fin (k - 1), (i.val + 1) = k * (k - 1) := by
      have hm : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have h1 : ∑ i : Fin (k - 1), (i.val + 1) = ∑ j ∈ Finset.range (k - 1), (j + 1) :=
        Fin.sum_univ_eq_sum_range (fun j => j + 1) (k - 1)
      rw [h1]
      have := hm (k - 1)
      have hksub : k - 1 + 1 = k := by omega
      rw [hksub] at this
      linarith
    have h2R : (2 : ℝ) * ∑ i : Fin (k - 1), ((i.val + 1 : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hα_sum : ∑ i : Fin (k - 1), α i = 1 := by
    dsimp only [α]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum_i]
    have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < k - 1 := by omega
      exact_mod_cast (ne_of_gt this)
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    have hlog5_ne : Real.log 5 ≠ 0 := ne_of_gt hlog5_pos
    have h1 : ((k - 1 : ℕ) : ℝ) * lam = Real.log 5 - (4 : ℝ) / 5 := by
      dsimp only [lam]; field_simp [hk1_ne]
    have h2 : 4 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) * (D : ℝ)⁻¹ = (4 : ℝ) / 5 := by
      rw [hD_real]; field_simp [hk1_ne]
    rw [h1, h2]
    field_simp [hlog5_ne]
    ring
  -- Apply Theorem 1A with k' = k - 1 (so k' + 1 = k) and u_i = 5
  have hk_eq : (k - 1) + 1 = k := by omega
  have hV' : IsVectorSunflowerFree ((k - 1) + 1) V := hk_eq.symm ▸ hV
  have hD_ge : k - 1 ≤ D := by
    have : 2 * (k - 1) ≤ 5 * k * (k - 1) := by nlinarith
    have hmul : 2 * D = 5 * k * (k - 1) := Nat.mul_div_cancel' h2dvd
    omega
  have hbound := vector_sunflower_tilted_bound (k := k - 1) (D := D) (n := n)
    (by omega) hD_ge V hV' α (fun _ => 5) hα_sum (fun _ => by norm_num)
  -- Show each term in the sum is ≤ (D * exp (-lam)) ^ n
  have hterm : ∀ i : Fin (k - 1),
      ((5 * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / (5 : ℝ) ^ α i) ^ n ≤
      ((D : ℝ) * Real.exp (-lam)) ^ n := by
    intro i
    have hle_D : i.val + 1 ≤ D := by omega
    have hsubR : ((D - (i.val + 1) : ℕ) : ℝ) = (D : ℝ) - ((i.val + 1 : ℕ) : ℝ) :=
      Nat.cast_sub hle_D
    have hnum : (5 : ℝ) * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ) =
        (D : ℝ) * (1 + 4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ)) := by
      rw [hsubR]; field_simp [ne_of_gt hD_pos]; ring
    have hbase_nonneg : 0 ≤ (5 * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / (5 : ℝ) ^ α i := by
      positivity
    refine pow_le_pow_left₀ hbase_nonneg ?_ n
    rw [hnum, mul_div_assoc]
    have h5pow : (5 : ℝ) ^ α i = Real.exp (α i * Real.log 5) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5), mul_comm]
    have hα_mul : α i * Real.log 5 = lam + 4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ) := by
      dsimp only [α]; exact div_mul_cancel₀ _ (ne_of_gt hlog5_pos)
    rw [h5pow, hα_mul, div_eq_mul_inv, ← Real.exp_neg]
    have h1x : 1 + 4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤
        Real.exp (4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ)) := by
      linarith [Real.add_one_le_exp (4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ))]
    calc (D : ℝ) * ((1 + 4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ)) *
            Real.exp (-(lam + 4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ))))
        ≤ (D : ℝ) * (Real.exp (4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ)) *
            Real.exp (-(lam + 4 * ((i.val + 1 : ℕ) : ℝ) / (D : ℝ)))) := by
          gcongr
      _ = (D : ℝ) * Real.exp (-lam) := by
          rw [← Real.exp_add]
          congr 2; ring
  calc (V.card : ℝ)
      ≤ ∑ i : Fin (k - 1),
          ((5 * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / (5 : ℝ) ^ α i) ^ n := hbound
    _ ≤ ∑ _i : Fin (k - 1), ((D : ℝ) * Real.exp (-lam)) ^ n := Finset.sum_le_sum (fun i _ => hterm i)
    _ = ((k - 1 : ℕ) : ℝ) * ((D : ℝ) * Real.exp (-lam)) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end TiltedAsymmetricBound

end Sunflower

