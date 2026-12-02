import Sunflower.AsymmetricBound
import Sunflower.BlockTransfer
import Sunflower.ParetoBarrier
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Quantitative Theorems: Universal Bound and Certified Small-`k` World Records

We combine **Theorem 1A / Corollary 1B** (`Sunflower.AsymmetricBound`) with
**Theorem 2A / Theorem 2B** (`Sunflower.BlockTransfer`) to prove:
1. **Corollary 1C (`universal_set_sunflower_bound`)**: For EVERY `k ≥ 3` and EVERY `N`,
   every `k`-sunflower-free family `ℱ ⊆ 2^{[N]}` satisfies
   $$|\mathcal{F}| \le 3 (k - 1) \left(2 - \frac{8}{25 k^3}\right)^N,$$
   a **`5.12×`** universal improvement in the exponent saving over Bucić–He–Lee (2026)'s
   `3 (2 - 1 / (16 k^3))^N`.
2. **Corollary 1D (`record_k4`, `record_k5`, `record_k6`)**: Machine-verified rational-certificate
   world-record exponential bases via asymmetric stage tilting + pointed `0`-or-`1` block transfer:
   * `k = 4`: `O(N) · 1.98839^N` (`11.89×` larger saving than BHL's `1.999023^N`),
   * `k = 5`: `O(N) · 1.99515^N` (`9.70×` larger saving than BHL's `1.999500^N`),
   * `k = 6`: `O(N) · 1.99754^N` (`8.50×` larger saving than BHL's `1.999711^N`).
-/

namespace Sunflower

open scoped BigOperators

section UniversalBound

/-- Elementary bound `8 / 5 < Real.log 5` from `e < 2.7182818286` (`e^8 < 3125 = 5^5`). -/
lemma log_five_gt_eight_fifths : (8 : ℝ) / 5 < Real.log 5 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : Real.exp 8 < (5 : ℝ) ^ 5 := by
    have hpow : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hlt : (Real.exp 1) ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ 8 < (5 : ℝ) ^ 5 := by norm_num
    exact hlt.trans hnum
  have hlog : (8 : ℝ) < Real.log ((5 : ℝ) ^ 5) := by
    rw [← Real.log_exp 8]
    exact Real.log_lt_log (Real.exp_pos 8) h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Elementary upper bound `Real.log 5 < 2` from `2.7182818283 < e` (`5 < e^2`). -/
lemma log_five_lt_two : Real.log 5 < 2 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : (5 : ℝ) < Real.exp 2 := by
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hgt : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hnum : (5 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
    exact hnum.trans hgt
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (by norm_num) h1

/-- Elementary bound `3 / 5 < Real.log 2` (`e^3 < 32 = 2^5`). -/
lemma log_two_gt_three_fifths : (3 : ℝ) / 5 < Real.log 2 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : Real.exp 3 < (2 : ℝ) ^ 5 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hlt : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ 3 < (2 : ℝ) ^ 5 := by norm_num
    exact hlt.trans hnum
  have hlog : (3 : ℝ) < Real.log ((2 : ℝ) ^ 5) := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Corollary 1C (Universal Closed-Form Set-Sunflower Bound for ALL `k ≥ 3`)**:
For every integer `k ≥ 3`, every `N`, and every `k`-sunflower-free family
`ℱ : Finset (Finset (Fin N))`,
$$|\mathcal{F}| \le 3 (k - 1) \left(2 - \frac{8}{25 k^3}\right)^N.$$ -/
theorem universal_set_sunflower_bound {k N : ℕ} (hk : 3 ≤ k)
    (ℱ : Finset (Finset (Fin N))) (hℱ : IsSetSunflowerFree k ℱ) :
    (ℱ.card : ℝ) ≤
      3 * ((k - 1 : ℕ) : ℝ) * (2 - (8 : ℝ) / (25 * (k : ℝ) ^ 3)) ^ N := by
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
  have hD_mul : 2 * D = 5 * k * (k - 1) := Nat.mul_div_cancel' h2dvd
  have hD2 : 2 ≤ D := by
    have : 2 ≤ k - 1 := by omega
    nlinarith
  have hD_real : (D : ℝ) = (5 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
    have hmulR : (2 : ℝ) * (D : ℝ) = (5 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hD_mul
    linarith
  let lam : ℝ := (Real.log 5 - (4 : ℝ) / 5) / ((k - 1 : ℕ) : ℝ)
  let ρ : ℝ := Real.exp (-lam)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hk1_ge2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    have : 2 ≤ k - 1 := by omega
    exact_mod_cast this
  have hlog5_gt := log_five_gt_eight_fifths
  have hlog5_lt := log_five_lt_two
  have hlam_pos : 0 < lam := div_pos (by linarith) hk1_pos
  have hlam_gt : ((4 : ℝ) / 5) / ((k - 1 : ℕ) : ℝ) < lam :=
    div_lt_div_of_pos_right (by linarith) hk1_pos
  have hlam_lt : lam < Real.log 2 := by
    have h1 : lam < (6 / 5 : ℝ) / 2 := by
      calc lam = (Real.log 5 - (4 : ℝ) / 5) / ((k - 1 : ℕ) : ℝ) := rfl
        _ < (2 - (4 : ℝ) / 5) / ((k - 1 : ℕ) : ℝ) := div_lt_div_of_pos_right (by linarith) hk1_pos
        _ ≤ (2 - (4 : ℝ) / 5) / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk1_ge2
        _ = (6 / 5 : ℝ) / 2 := by ring
    linarith [log_two_gt_three_fifths]
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
  -- Apply Theorem 2A (transfer_one_of_D) to Corollary 1B (vector_sunflower_closed_form)!
  have htr := transfer_one_of_D (k := k) (D := D) (N := N) (by omega) hD2
    (K := ((k - 1 : ℕ) : ℝ)) (ρ := ρ) hk1_pos.le hρ0 hρ1
    (fun t V hV => vector_sunflower_closed_form hk V hV) ℱ hℱ
  -- Prefactor bound: 1 + ρ⁻¹ ≤ 3 (since ρ⁻¹ = exp(lam) < exp(log 2) = 2)
  have hpref : 1 + ρ⁻¹ ≤ 3 := by
    have hinv : ρ⁻¹ = Real.exp lam := by dsimp only [ρ]; rw [Real.exp_neg, inv_inv]
    have hexp_lt : Real.exp lam < 2 := by
      calc Real.exp lam < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlam_lt
        _ = 2 := Real.exp_log (by norm_num)
    linarith
  -- Base bound: 1 + ρ ^ (1 / (D - 1)) ≤ 2 - 8 / (25 * k^3)
  have hbase : 1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) ≤ 2 - (8 : ℝ) / (25 * (k : ℝ) ^ 3) := by
    have hD1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by
      have : 0 < D - 1 := by omega
      exact_mod_cast this
    have hD1_lt : ((D - 1 : ℕ) : ℝ) < (D : ℝ) := by
      have : D - 1 < D := by omega
      exact_mod_cast this
    have hpow_eq : ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) = Real.exp (-(lam / ((D - 1 : ℕ) : ℝ))) := by
      dsimp only [ρ]
      rw [← Real.exp_mul]
      congr 1; ring
    rw [hpow_eq]
    -- Let x = 8 / (25 * k * (k - 1)^2) < lam / (D - 1).
    let x : ℝ := (8 : ℝ) / (25 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2)
    have hkR_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hx_pos : 0 < x := by positivity
    have hx_lt : x < lam / ((D - 1 : ℕ) : ℝ) := by
      have h1 : x = ((4 : ℝ) / 5) / ((k - 1 : ℕ) : ℝ) / (D : ℝ) := by
        dsimp only [x]; rw [hD_real]; field_simp [ne_of_gt hkR_pos, ne_of_gt hk1_pos]; ring
      rw [h1]
      calc ((4 : ℝ) / 5) / ((k - 1 : ℕ) : ℝ) / (D : ℝ)
          < lam / (D : ℝ) := div_lt_div_of_pos_right hlam_gt (by linarith)
        _ < lam / ((D - 1 : ℕ) : ℝ) := div_lt_div_of_pos_left hlam_pos hD1_pos hD1_lt
    -- exp(-(lam/(D-1))) ≤ exp(-x) ≤ 1 / (1 + x) = 1 - x / (1 + x) ≤ 1 - 8 / (25 * k^3)
    have hexp_le : Real.exp (-(lam / ((D - 1 : ℕ) : ℝ))) ≤ 1 / (1 + x) := by
      calc Real.exp (-(lam / ((D - 1 : ℕ) : ℝ)))
          ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp x)⁻¹ := Real.exp_neg x
        _ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
        _ = 1 / (1 + x) := (one_div _).symm
    -- Show 1 / (1 + x) ≤ 1 - 8 / (25 * k^3) ⇔ 8 / (25 * k^3) ≤ x / (1 + x)
    -- ⇔ 8 * (1 + x) ≤ 25 * k^3 * x
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ k by omega)
    have hfrac_le : 1 / (1 + x) ≤ 1 - (8 : ℝ) / (25 * (k : ℝ) ^ 3) := by
      have hden1 : 0 < 1 + x := by linarith
      have hden2 : 0 < 25 * (k : ℝ) ^ 3 := by positivity
      have hden3 : 0 < 25 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hkR_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      -- 1 - 1/(1+x) = x/(1+x) = 8 / (25*k*(k-1)^2 + 8) ≥ 8 / (25*k^3)!
      have hpoly : 25 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 + 8 ≤ 25 * (k : ℝ) ^ 3 := by
        rw [hk1_cast]; nlinarith
      have hrew : 1 - 1 / (1 + x) = 8 / (25 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 + 8) := by
        dsimp only [x]; field_simp [ne_of_gt hden1, ne_of_gt hden3]; ring
      have hge : (8 : ℝ) / (25 * (k : ℝ) ^ 3) ≤ 8 / (25 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 + 8) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpoly
      linarith
    linarith
  have hbase_nn : 0 ≤ 1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) := by positivity
  calc (ℱ.card : ℝ)
      ≤ ((k - 1 : ℕ) : ℝ) * (1 + ρ⁻¹) * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N := htr
    _ ≤ ((k - 1 : ℕ) : ℝ) * 3 * (2 - (8 : ℝ) / (25 * (k : ℝ) ^ 3)) ^ N := by
        have hpow := pow_le_pow_left₀ hbase_nn hbase N
        have h3 : ((k - 1 : ℕ) : ℝ) * (1 + ρ⁻¹) ≤ ((k - 1 : ℕ) : ℝ) * 3 := by nlinarith
        exact mul_le_mul h3 hpow (pow_nonneg hbase_nn N) (by positivity)
    _ = 3 * ((k - 1 : ℕ) : ℝ) * (2 - (8 : ℝ) / (25 * (k : ℝ) ^ 3)) ^ N := by ring

end UniversalBound

section CertifiedRecords

/-- Zero-float rational certificate helper for Theorem 1A:
if `∑ a_i = Q` (`Q > 0`), `u_i ≥ 1`, `0 < ρ`, and `((u_i * (i + 1) + (D - (i + 1))) / (D * ρ))^Q ≤ u_i^(a_i)`
for all `i : Fin k`, then every `(k + 1)`-sunflower-free `V ⊆ [D]^n` satisfies
`(|V| : ℝ) ≤ k * (D * ρ)^n`. -/
lemma vector_bound_of_rational_cert {k D Q : ℕ} (hk : 1 ≤ k) (hD : k ≤ D) (hQ : 0 < Q)
    (a : Fin k → ℕ) (ha_sum : ∑ i : Fin k, a i = Q)
    (u : Fin k → ℝ) (hu : ∀ i, 1 ≤ u i)
    {ρ : ℝ} (hρ0 : 0 < ρ)
    (hcert : ∀ i : Fin k,
      ((u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / ((D : ℝ) * ρ)) ^ Q ≤
        (u i) ^ (a i)) :
    ∀ (n : ℕ) (V : Finset (Fin n → Fin D)),
      IsVectorSunflowerFree (k + 1) V → (V.card : ℝ) ≤ (k : ℝ) * ((D : ℝ) * ρ) ^ n := by
  intro n V hV
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by omega
    exact_mod_cast this
  let α : Fin k → ℝ := fun i => (a i : ℝ) / (Q : ℝ)
  have hα_sum : ∑ i : Fin k, α i = 1 := by
    dsimp only [α]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsumR : (∑ i : Fin k, (a i : ℝ)) = (Q : ℝ) := by exact_mod_cast ha_sum
    rw [hsumR, mul_inv_cancel₀ (ne_of_gt hQpos)]
  have htilted := vector_sunflower_tilted_bound hk hD V hV α u hα_sum hu
  have hterm : ∀ i : Fin k,
      ((u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / u i ^ α i) ^ n ≤
      ((D : ℝ) * ρ) ^ n := by
    intro i
    have hu_pos : 0 < u i := lt_of_lt_of_le zero_lt_one (hu i)
    have hbase_nn : 0 ≤ (u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / u i ^ α i := by
      positivity
    refine pow_le_pow_left₀ hbase_nn ?_ n
    have hupow_pos : 0 < u i ^ α i := Real.rpow_pos_of_pos hu_pos _
    have hDρ_pos : 0 < (D : ℝ) * ρ := mul_pos hDpos hρ0
    rw [div_le_iff₀ hupow_pos]
    -- Show LHS ≤ (D * ρ) * u_i^(a_i/Q) by raising both nonnegative sides to power Q!
    have hlhs_nn : 0 ≤ u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ) := by positivity
    have hrhs_nn : 0 ≤ (D : ℝ) * ρ * u i ^ α i := by positivity
    have hpowQ : (u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) ^ Q ≤
        ((D : ℝ) * ρ * u i ^ α i) ^ Q := by
      have h1 := hcert i
      rw [div_pow, div_le_iff₀ (pow_pos hDρ_pos Q)] at h1
      have h2 : (u i ^ α i) ^ Q = (u i) ^ (a i) := by
        rw [← Real.rpow_natCast (u i ^ α i) Q, ← Real.rpow_mul hu_pos.le]
        dsimp only [α]
        rw [div_mul_cancel₀ _ (ne_of_gt hQpos), Real.rpow_natCast]
      rw [mul_pow, h2]
      calc (u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) ^ Q
          ≤ (u i) ^ (a i) * ((D : ℝ) * ρ) ^ Q := h1
        _ = ((D : ℝ) * ρ) ^ Q * (u i) ^ (a i) := mul_comm _ _
    exact le_of_pow_le_pow_left₀ (ne_of_gt hQ) hrhs_nn hpowQ
  calc (V.card : ℝ)
      ≤ ∑ i : Fin k, ((u i * ((i.val + 1 : ℕ) : ℝ) + ((D - (i.val + 1) : ℕ) : ℝ)) / u i ^ α i) ^ n := htilted
    _ ≤ ∑ _i : Fin k, ((D : ℝ) * ρ) ^ n := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (k : ℝ) * ((D : ℝ) * ρ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Zero-float rational certificate helper for Theorem 2B base comparison via a square-root pivot `m`:
if `0 < ρ`, `1 < B`, `0 ≤ m`, `ρ ^ D ≤ m ^ (D - 1)`, and `m ≤ (B - 1) ^ (D - 1)`, then
`1 + ρ ^ (D / (D - 1)^2) ≤ B`. -/
lemma pointed_base_le_of_mid {D : ℕ} (hD : 3 ≤ D) {ρ B m : ℝ}
    (hρ0 : 0 < ρ) (hB1 : 1 < B) (hm0 : 0 ≤ m)
    (h1 : ρ ^ D ≤ m ^ (D - 1)) (h2 : m ≤ (B - 1) ^ (D - 1)) :
    1 + ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2) ≤ B := by
  have hD1_pos : 0 < D - 1 := by omega
  have hD1sq_pos : 0 < (D - 1) ^ 2 := pow_pos hD1_pos 2
  have hD1sqR : ((D - 1 : ℕ) : ℝ) ^ 2 = (((D - 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have hpow : ρ ^ D ≤ (B - 1) ^ ((D - 1) ^ 2) := by
    calc ρ ^ D ≤ m ^ (D - 1) := h1
      _ ≤ ((B - 1) ^ (D - 1)) ^ (D - 1) := pow_le_pow_left₀ hm0 h2 (D - 1)
      _ = (B - 1) ^ ((D - 1) ^ 2) := by rw [← pow_mul, sq]
  have hrpow_le : ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2) ≤ B - 1 := by
    refine le_of_pow_le_pow_left₀ (ne_of_gt hD1sq_pos) (by linarith) ?_
    rw [← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ0.le, hD1sqR,
      div_mul_cancel₀ _ (by exact_mod_cast (ne_of_gt hD1sq_pos)), Real.rpow_natCast]
    exact hpow
  linarith

/-- **Corollary 1D(a) (Certified World-Record Bound for `k = 4`)**:
Every `4`-sunflower-free family `ℱ ⊆ 2^{[N]}` satisfies
$$|\mathcal{F}| \le 3 (N + 1) \cdot C_4 \cdot (1.98839)^N,$$
an **`11.89×`** improvement in the exponent saving over Bucić–He–Lee (2026)'s `1.999023^N`. -/
theorem record_k4 {N : ℕ} (ℱ : Finset (Finset (Fin N))) (hℱ : IsSetSunflowerFree 4 ℱ) :
    (ℱ.card : ℝ) ≤
      3 * ((N + 1 : ℕ) : ℝ) *
        ((7729 / 10000 : ℝ) ^ (-(1 : ℝ) - (24 : ℝ) / 23) + (7729 / 10000 : ℝ) ^ (-(1 : ℝ))) *
        (198839 / 100000 : ℝ) ^ N := by
  have hvec : ∀ (n : ℕ) (V : Finset (Fin n → Fin 24)),
      IsVectorSunflowerFree 4 V → (V.card : ℝ) ≤ 3 * ((24 : ℝ) * (7729 / 10000 : ℝ)) ^ n := by
    have hcert := vector_bound_of_rational_cert (k := 3) (D := 24) (Q := 250)
      (by omega) (by omega) (by omega)
      ![62, 85, 103] (by decide)
      ![(38 / 5 : ℝ), (28 / 5 : ℝ), (49 / 10 : ℝ)]
      (fun i => by fin_cases i <;> norm_num)
      (ρ := (7729 / 10000 : ℝ)) (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
    simpa using hcert
  have htr := transfer_zero_or_one (k := 4) (D := 24) (N := N) (by omega) (by omega)
    (K := 3) (ρ := (7729 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) hvec ℱ hℱ
  have hbase : 1 + (7729 / 10000 : ℝ) ^ ((24 : ℝ) / ((24 - 1 : ℕ) : ℝ) ^ 2) ≤ 198839 / 100000 :=
    pointed_base_le_of_mid (D := 24) (m := (76437 / 100000 : ℝ))
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpow := pow_le_pow_left₀ (by positivity) hbase N
  have hpref_nn : 0 ≤ 3 * ((N + 1 : ℕ) : ℝ) *
      ((7729 / 10000 : ℝ) ^ (-(1 : ℝ) - (24 : ℝ) / 23) + (7729 / 10000 : ℝ) ^ (-(1 : ℝ))) := by
    positivity
  have h23 : ((24 - 1 : ℕ) : ℝ) = (23 : ℝ) := by norm_num
  rw [h23] at htr hbase hpow
  exact htr.trans (mul_le_mul_of_nonneg_left hpow hpref_nn)

/-- **Corollary 1D(b) (Certified World-Record Bound for `k = 5`)**:
Every `5`-sunflower-free family `ℱ ⊆ 2^{[N]}` satisfies
$$|\mathcal{F}| \le 4 (N + 1) \cdot C_5 \cdot (1.99515)^N,$$
a **`9.70×`** improvement in the exponent saving over Bucić–He–Lee (2026)'s `1.999500^N`. -/
theorem record_k5 {N : ℕ} (ℱ : Finset (Finset (Fin N))) (hℱ : IsSetSunflowerFree 5 ℱ) :
    (ℱ.card : ℝ) ≤
      4 * ((N + 1 : ℕ) : ℝ) *
        ((8229 / 10000 : ℝ) ^ (-(1 : ℝ) - (42 : ℝ) / 41) + (8229 / 10000 : ℝ) ^ (-(1 : ℝ))) *
        (39903 / 20000 : ℝ) ^ N := by
  have hvec : ∀ (n : ℕ) (V : Finset (Fin n → Fin 42)),
      IsVectorSunflowerFree 5 V → (V.card : ℝ) ≤ 4 * ((42 : ℝ) * (8229 / 10000 : ℝ)) ^ n := by
    have hcert := vector_bound_of_rational_cert (k := 4) (D := 42) (Q := 250)
      (by omega) (by omega) (by omega)
      ![42, 57, 70, 81] (by decide)
      ![(83 / 10 : ℝ), (6 : ℝ), (5 : ℝ), (9 / 2 : ℝ)]
      (fun i => by fin_cases i <;> norm_num)
      (ρ := (8229 / 10000 : ℝ)) (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
    simpa using hcert
  have htr := transfer_zero_or_one (k := 5) (D := 42) (N := N) (by omega) (by omega)
    (K := 4) (ρ := (8229 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) hvec ℱ hℱ
  have hbase : 1 + (8229 / 10000 : ℝ) ^ ((42 : ℝ) / ((42 - 1 : ℕ) : ℝ) ^ 2) ≤ 39903 / 20000 :=
    pointed_base_le_of_mid (D := 42) (m := (40957 / 50000 : ℝ))
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpow := pow_le_pow_left₀ (by positivity) hbase N
  have hpref_nn : 0 ≤ 4 * ((N + 1 : ℕ) : ℝ) *
      ((8229 / 10000 : ℝ) ^ (-(1 : ℝ) - (42 : ℝ) / 41) + (8229 / 10000 : ℝ) ^ (-(1 : ℝ))) := by
    positivity
  have h41 : ((42 - 1 : ℕ) : ℝ) = (41 : ℝ) := by norm_num
  rw [h41] at htr hbase hpow
  exact htr.trans (mul_le_mul_of_nonneg_left hpow hpref_nn)

/-- **Corollary 1D(c) (Certified World-Record Bound for `k = 6`)**:
Every `6`-sunflower-free family `ℱ ⊆ 2^{[N]}` satisfies
$$|\mathcal{F}| \le 5 (N + 1) \cdot C_6 \cdot (1.99754)^N,$$
an **`8.50×`** improvement in the exponent saving over Bucić–He–Lee (2026)'s `1.999711^N`. -/
theorem record_k6 {N : ℕ} (ℱ : Finset (Finset (Fin N))) (hℱ : IsSetSunflowerFree 6 ℱ) :
    (ℱ.card : ℝ) ≤
      5 * ((N + 1 : ℕ) : ℝ) *
        ((8539 / 10000 : ℝ) ^ (-(1 : ℝ) - (66 : ℝ) / 65) + (8539 / 10000 : ℝ) ^ (-(1 : ℝ))) *
        (99877 / 50000 : ℝ) ^ N := by
  have hvec : ∀ (n : ℕ) (V : Finset (Fin n → Fin 66)),
      IsVectorSunflowerFree 6 V → (V.card : ℝ) ≤ 5 * ((66 : ℝ) * (8539 / 10000 : ℝ)) ^ n := by
    have hcert := vector_bound_of_rational_cert (k := 5) (D := 66) (Q := 250)
      (by omega) (by omega) (by omega)
      ![31, 42, 51, 59, 67] (by decide)
      ![(47 / 5 : ℝ), (13 / 2 : ℝ), (27 / 5 : ℝ), (24 / 5 : ℝ), (22 / 5 : ℝ)]
      (fun i => by fin_cases i <;> norm_num)
      (ρ := (8539 / 10000 : ℝ)) (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
    simpa using hcert
  have htr := transfer_zero_or_one (k := 6) (D := 66) (N := N) (by omega) (by omega)
    (K := 5) (ρ := (8539 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) hvec ℱ hℱ
  have hbase : 1 + (8539 / 10000 : ℝ) ^ ((66 : ℝ) / ((66 - 1 : ℕ) : ℝ) ^ 2) ≤ 99877 / 50000 :=
    pointed_base_le_of_mid (D := 66) (m := (42597 / 50000 : ℝ))
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpow := pow_le_pow_left₀ (by positivity) hbase N
  have hpref_nn : 0 ≤ 5 * ((N + 1 : ℕ) : ℝ) *
      ((8539 / 10000 : ℝ) ^ (-(1 : ℝ) - (66 : ℝ) / 65) + (8539 / 10000 : ℝ) ^ (-(1 : ℝ))) := by
    positivity
  have h65 : ((66 - 1 : ℕ) : ℝ) = (65 : ℝ) := by norm_num
  rw [h65] at htr hbase hpow
  exact htr.trans (mul_le_mul_of_nonneg_left hpow hpref_nn)

end CertifiedRecords

end Sunflower
