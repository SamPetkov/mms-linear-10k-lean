module

public import MMS10k.QuarticMomentsAndWeakMMS

@[expose] public section

/-!
# Module 3: Asymmetric Moment Envelope and Heavy-Positive Energy Reduction (Lemma 5)

Proves Lemma 5: for every `k ≥ 2`, `10k ≤ n ≤ 11k - 1`, and normalized zero-sum vector
`x : Fin n → ℝ` (`∑ x_i = 0`, `∑ x_i^2 = 1`), if `max_i x_i ≤ 5 / 9` then
`C(n - 1, k - 1) ≤ nonnegSubsetCountOn univ k x`, via four exhaustive cases on `q := -min_i x_i`:
- Case 5.1 (`q ≥ 73 / 100`): Negative-Cantelli on `univ.erase i_min` (`q^2 ≥ 9 / 17`).
- Case 5.2 (`q ≤ 5 / 9`): Pure quartic bound (`S_4 ≤ 25 / 81`).
- Case 5.3 (`5 / 9 < q ≤ 16 / 25`): Asymmetric moment envelope `S_4 + r S_3 ≤ B(q, r)` with
  algebraic convexity and skew quartic `P_{173/100}` (`λ = 42 / 25`).
- Case 5.4 (`16 / 25 < q < 73 / 100`): Asymmetric moment envelope with skew quartic `P_{8/5}`
  (`λ = 8 / 5`).

Consequently (`heavy_positive_or_mms`), either MMS already holds, or after rescaling by `1 / x_{i_max}`
we obtain `y i_max = 1`, `∑_{i ≠ i_max} y_i = -1`, and `∑_{i ≠ i_max} y_i^2 ≤ 56 / 25`.
-/

open scoped BigOperators

namespace MMS10k

/-- The asymmetric moment envelope function `B(p0, q, r) = p0 (p0 + r) (1 - q^2) + q^3 (q - r)`. -/
def envelopeB (p0 q r : ℝ) : ℝ :=
  p0 * (p0 + r) * (1 - q ^ 2) + q ^ 3 * (q - r)

/-- Purely algebraic convexity bound for `envelopeB` (zero calculus required). -/
lemma envelopeB_le_max_endpoints {p0 qlo qhi q r : ℝ}
    (hqlo : qlo ≤ q) (hqhi : q ≤ qhi)
    (h4 : r ≤ 4 * qlo)
    (hconv : 0 ≤ 12 * qlo ^ 2 - 6 * r * qlo - 2 * p0 * (p0 + r)) :
    envelopeB p0 q r ≤ max (envelopeB p0 qlo r) (envelopeB p0 qhi r) := by
  by_cases heq : qlo = qhi
  · have hq : q = qlo := by linarith
    subst hq; exact le_max_left _ _
  · have hh : 0 < qhi - qlo := lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
    set h : ℝ := qhi - qlo
    set t : ℝ := (q - qlo) / h
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hh)
    have ht1 : t ≤ 1 := (div_le_one hh).mpr (by linarith)
    have hq_eq : q = qlo + t * h := by
      have hhne : h ≠ 0 := ne_of_gt hh
      simp only [t]
      rw [div_mul_cancel₀ _ hhne]
      ring
    have hqhi_eq : qhi = qlo + h := by simp only [h]; ring
    have hid : (1 - t) * envelopeB p0 qlo r + t * envelopeB p0 qhi r - envelopeB p0 q r =
        t * (1 - t) * h ^ 2 *
          ((6 * qlo ^ 2 - 3 * r * qlo - p0 * (p0 + r)) +
           (1 + t) * h * (4 * qlo - r) +
           (1 + t + t ^ 2) * h ^ 2) := by
      rw [hq_eq, hqhi_eq]
      unfold envelopeB
      ring
    have hbr : 0 ≤ (6 * qlo ^ 2 - 3 * r * qlo - p0 * (p0 + r)) +
        (1 + t) * h * (4 * qlo - r) + (1 + t + t ^ 2) * h ^ 2 := by
      have h1 : 0 ≤ 6 * qlo ^ 2 - 3 * r * qlo - p0 * (p0 + r) := by linarith
      have h2 : 0 ≤ (1 + t) * h * (4 * qlo - r) := by
        have : 0 ≤ 1 + t := by linarith
        have : 0 ≤ 4 * qlo - r := by linarith
        positivity
      have h3 : 0 ≤ (1 + t + t ^ 2) * h ^ 2 := by positivity
      linarith
    have hfac : 0 ≤ t * (1 - t) * h ^ 2 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    have hcomb : envelopeB p0 q r ≤ (1 - t) * envelopeB p0 qlo r + t * envelopeB p0 qhi r := by
      linarith [mul_nonneg hfac hbr]
    have hmax : (1 - t) * envelopeB p0 qlo r + t * envelopeB p0 qhi r ≤
        max (envelopeB p0 qlo r) (envelopeB p0 qhi r) := by
      have hm1 : envelopeB p0 qlo r ≤ max (envelopeB p0 qlo r) (envelopeB p0 qhi r) :=
        le_max_left _ _
      have hm2 : envelopeB p0 qhi r ≤ max (envelopeB p0 qlo r) (envelopeB p0 qhi r) :=
        le_max_right _ _
      have h1t : 0 ≤ 1 - t := by linarith
      linarith [mul_le_mul_of_nonneg_left hm1 h1t, mul_le_mul_of_nonneg_left hm2 ht0]
    exact le_trans hcomb hmax

/-- **Asymmetric Moment Envelope (Lemma 5 Claim):**
For any `x : Fin n → ℝ` with `∑ x_i^2 = 1`, `-q ≤ x_i ≤ p0` for all `i`, `∃ i_min, x i_min = -q`,
and `r ≥ max 0 (q - p0)`, we have `∑ x_i^4 + r ∑ x_i^3 ≤ envelopeB p0 q r`. -/
theorem asymmetric_moment_envelope {n : ℕ} (x : Fin n → ℝ) {p0 q r : ℝ}
    (hp0 : 0 < p0) (hq : 0 < q) (hr0 : 0 ≤ r) (hrqp : q - p0 ≤ r)
    (hsq1 : ∑ i, (x i) ^ 2 = 1)
    (hbounds : ∀ i, -q ≤ x i ∧ x i ≤ p0)
    (hmin : ∃ i_min, x i_min = -q) :
    (∑ i, (x i) ^ 4) + r * (∑ i, (x i) ^ 3) ≤ envelopeB p0 q r := by
  rcases hmin with ⟨i_min, hi_min⟩
  let Pos := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < x i)
  let Nonpos := (Finset.univ : Finset (Fin n)).filter (fun i => ¬ 0 < x i)
  have hpart : ∀ f : Fin n → ℝ, ∑ i, f i = (∑ i ∈ Pos, f i) + (∑ i ∈ Nonpos, f i) := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < x i) f).symm
  let P2 : ℝ := ∑ i ∈ Pos, (x i) ^ 2
  let N2 : ℝ := ∑ i ∈ Nonpos, (x i) ^ 2
  have hPN : P2 + N2 = 1 := by
    have := hpart (fun i => (x i) ^ 2)
    linarith
  have hi_min_mem : i_min ∈ Nonpos := by
    simp only [Nonpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    linarith
  have hN2_ge : q ^ 2 ≤ N2 := by
    have hle : (x i_min) ^ 2 ≤ N2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) hi_min_mem
    rw [hi_min] at hle
    nlinarith
  have hP2_le : P2 ≤ 1 - q ^ 2 := by linarith
  have hsum_rew : (∑ i, (x i) ^ 4) + r * (∑ i, (x i) ^ 3) =
      (∑ i ∈ Pos, ((x i) ^ 4 + r * (x i) ^ 3)) +
      (∑ i ∈ Nonpos, ((x i) ^ 4 + r * (x i) ^ 3)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact hpart (fun i => (x i) ^ 4 + r * (x i) ^ 3)
  rw [hsum_rew]
  have hPos_le : ∑ i ∈ Pos, ((x i) ^ 4 + r * (x i) ^ 3) ≤ p0 * (p0 + r) * P2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hxi_pos : 0 < x i := (Finset.mem_filter.mp hi).2
    have hxi_le : x i ≤ p0 := (hbounds i).2
    have hinner : (x i) ^ 2 + r * x i ≤ p0 * (p0 + r) := by nlinarith
    have hfac : (x i) ^ 4 + r * (x i) ^ 3 = ((x i) ^ 2 + r * x i) * (x i) ^ 2 := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hinner (sq_nonneg _)
  unfold envelopeB
  by_cases hrq : r ≤ q
  · have hNonpos_le : ∑ i ∈ Nonpos, ((x i) ^ 4 + r * (x i) ^ 3) ≤ q * (q - r) * N2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hxi_le0 : x i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
      have hxi_ge : -q ≤ x i := (hbounds i).1
      set y : ℝ := -x i
      have hy0 : 0 ≤ y := by linarith
      have hyq : y ≤ q := by linarith
      have hquad : y ^ 2 - r * y ≤ q * (q - r) := by
        have : q * (q - r) - (y ^ 2 - r * y) = (q - y) * (q + y - r) := by ring
        linarith [mul_nonneg (show 0 ≤ q - y by linarith) (show 0 ≤ q + y - r by linarith)]
      have hfac : (x i) ^ 4 + r * (x i) ^ 3 = (y ^ 2 - r * y) * (x i) ^ 2 := by
        simp only [y]; ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
    have hcoeff_diff : 0 ≤ p0 * (p0 + r) - q * (q - r) := by
      have : p0 * (p0 + r) - q * (q - r) = (p0 + q) * (r - (q - p0)) := by ring
      linarith [mul_nonneg (show 0 ≤ p0 + q by linarith) (show 0 ≤ r - (q - p0) by linarith)]
    have hfinal : p0 * (p0 + r) * P2 + q * (q - r) * N2 ≤
        p0 * (p0 + r) * (1 - q ^ 2) + q ^ 3 * (q - r) := by
      have hN2_eq : N2 = 1 - P2 := by linarith
      rw [hN2_eq]
      have hdiff : (p0 * (p0 + r) * (1 - q ^ 2) + q ^ 3 * (q - r)) -
          (p0 * (p0 + r) * P2 + q * (q - r) * (1 - P2)) =
          (p0 * (p0 + r) - q * (q - r)) * (1 - q ^ 2 - P2) := by ring
      linarith [mul_nonneg hcoeff_diff (show 0 ≤ 1 - q ^ 2 - P2 by linarith)]
    linarith
  · push Not at hrq
    have hNonpos_le : ∑ i ∈ Nonpos, ((x i) ^ 4 + r * (x i) ^ 3) ≤ q ^ 3 * (q - r) := by
      rw [← Finset.add_sum_erase Nonpos (fun i => (x i) ^ 4 + r * (x i) ^ 3) hi_min_mem]
      have hrest : ∑ i ∈ Nonpos.erase i_min, ((x i) ^ 4 + r * (x i) ^ 3) ≤ 0 := by
        apply Finset.sum_nonpos
        intro i hi
        have hiN : i ∈ Nonpos := Finset.mem_of_mem_erase hi
        have hxi_le0 : x i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hiN).2
        have hxi_ge : -q ≤ x i := (hbounds i).1
        set y : ℝ := -x i
        have hy0 : 0 ≤ y := by linarith
        have hyq : y ≤ q := by linarith
        have hfac : (x i) ^ 4 + r * (x i) ^ 3 = y ^ 3 * (y - r) := by
          simp only [y]; ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hmin_val : (x i_min) ^ 4 + r * (x i_min) ^ 3 = q ^ 3 * (q - r) := by
        rw [hi_min]; ring
      linarith
    have hP_bd : p0 * (p0 + r) * P2 ≤ p0 * (p0 + r) * (1 - q ^ 2) :=
      mul_le_mul_of_nonneg_left hP2_le (by positivity)
    linarith

/-- Binomial identity `(n - k) * C(n - 1, k - 1) = k * C(n - 1, k)` in `ℝ` for `1 ≤ k ≤ n`. -/
lemma choose_pred_mul_eq {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n : ℝ) - k) * (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
  have hstep := nat_choose_step_real (by omega : 1 ≤ n) hk
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hadd : Nat.choose (n' + 1) (k' + 1) = Nat.choose n' k' + Nat.choose n' (k' + 1) :=
    Nat.choose_succ_succ n' k'
  have haddR : (Nat.choose (n' + 1) (k' + 1) : ℝ) =
      (Nat.choose n' k' : ℝ) + (Nat.choose n' (k' + 1) : ℝ) := by exact_mod_cast hadd
  simp only [Nat.succ_sub_one] at hstep ⊢
  change (((n' + 1 : ℕ) : ℝ) * (Nat.choose n' k' : ℝ)) =
      ((k' + 1 : ℕ) : ℝ) * (Nat.choose (n' + 1) (k' + 1) : ℝ) at hstep
  rw [haddR] at hstep
  change (((n' + 1 : ℕ) : ℝ) - ((k' + 1 : ℕ) : ℝ)) * (Nat.choose n' k' : ℝ) =
      ((k' + 1 : ℕ) : ℝ) * (Nat.choose n' (k' + 1) : ℝ)
  linarith

/-! ### Leaf Algebraic Certificates for Cases 5.2, 5.3, and 5.4 -/

private lemma case52_poly_cert {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) :
    ((k : ℝ) / n) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k) ≤
      (45 / 97 : ℝ) * (m2Coeff n k) ^ 2 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have hD_pos : 0 < 7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  set w : ℝ := (k : ℝ) - 2
  set d : ℝ := (n : ℝ) - 10 * (k : ℝ)
  have hw : 0 ≤ w := by linarith
  have hd : 0 ≤ d := by linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hn_eq : (n : ℝ) = 10 * (w + 2) + d := by ring
  have ht1 : 7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
      ((45 / 97 : ℝ) * (m2Coeff n k) ^ 2) =
      3645 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((k : ℝ) * ((n : ℝ) - k)) ^ 2 := by
    unfold m2Coeff; field_simp [h0, h1]; ring
  have ht2 : 7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
      (((k : ℝ) / n) * ((25 / 81 : ℝ) * c4Coeff n k)) =
      2425 * ((n : ℝ) - 1) * (k : ℝ) *
        ((k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2)) := by
    unfold c4Coeff; field_simp [h0, h1, h2, h3]; ring
  have ht3 : 7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
      (((k : ℝ) / n) * c22Coeff n k) =
      23571 * ((n : ℝ) - 1) * (k : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) - k) * ((n : ℝ) - k - 1)) := by
    unfold c22Coeff; field_simp [h0, h1, h2, h3]; ring
  have hpoly_eq :
      7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
        ((45 / 97 : ℝ) * (m2Coeff n k) ^ 2 -
          ((k : ℝ) / n) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k)) =
      1220 * d ^ 4 * w ^ 2 + 4880 * d ^ 4 * w + 4880 * d ^ 4 +
      34914 * d ^ 3 * w ^ 3 + 214830 * d ^ 3 * w ^ 2 + 440352 * d ^ 3 * w + 300696 * d ^ 3 +
      337107 * d ^ 2 * w ^ 4 + 2879136 * d ^ 2 * w ^ 3 + 9161401 * d ^ 2 * w ^ 2 +
      12883396 * d ^ 2 * w + 6760564 * d ^ 2 +
      1138919 * d * w ^ 5 + 13394723 * d * w ^ 4 + 61145061 * d * w ^ 3 +
      136534105 * d * w ^ 2 + 149913304 * d * w + 64980516 * d +
      392490 * w ^ 6 + 11892231 * w ^ 5 + 93119850 * w ^ 4 + 332280099 * w ^ 3 +
      615985074 * w ^ 2 + 580393908 * w + 220602744 := by
    have hsplit : 7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
        ((45 / 97 : ℝ) * (m2Coeff n k) ^ 2 -
          ((k : ℝ) / n) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k)) =
        7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
          ((45 / 97 : ℝ) * (m2Coeff n k) ^ 2) -
        7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
          (((k : ℝ) / n) * ((25 / 81 : ℝ) * c4Coeff n k)) -
        7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
          (((k : ℝ) / n) * c22Coeff n k) := by ring
    rw [hsplit, ht1, ht2, ht3, hn_eq, hk_eq]
    ring
  have hpoly_nn : 0 ≤ 7857 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 *
      ((45 / 97 : ℝ) * (m2Coeff n k) ^ 2 -
        ((k : ℝ) / n) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k)) := by
    rw [hpoly_eq]; positivity
  linarith [nonneg_of_mul_nonneg_right hpoly_nn hD_pos]

private lemma strip_homog2 (n k : ℕ) (c2 c1 c0 : ℝ) :
    let w : ℝ := (k : ℝ) - 2
    let a : ℝ := (n : ℝ) - 10 * (k : ℝ)
    let b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
    (a + b) ^ 2 * (c2 * (n : ℝ) ^ 2 + c1 * (n : ℝ) + c0) =
      c2 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 +
      c1 * ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) +
      c0 * (a + b) ^ 2 := by
  intro w a b
  have hnab : (n : ℝ) * (a + b) = (11 * w + 21) * a + (10 * w + 20) * b := by
    simp only [a, b, w]; ring
  calc (a + b) ^ 2 * (c2 * (n : ℝ) ^ 2 + c1 * (n : ℝ) + c0)
      = c2 * ((n : ℝ) * (a + b)) ^ 2 + c1 * ((n : ℝ) * (a + b)) * (a + b) + c0 * (a + b) ^ 2 := by ring
    _ = _ := by rw [hnab]

private lemma strip_homog3 (n k : ℕ) (c3 c2 c1 c0 : ℝ) :
    let w : ℝ := (k : ℝ) - 2
    let a : ℝ := (n : ℝ) - 10 * (k : ℝ)
    let b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
    (a + b) ^ 3 * (c3 * (n : ℝ) ^ 3 + c2 * (n : ℝ) ^ 2 + c1 * (n : ℝ) + c0) =
      c3 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 3 +
      c2 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 * (a + b) +
      c1 * ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) ^ 2 +
      c0 * (a + b) ^ 3 := by
  intro w a b
  have hnab : (n : ℝ) * (a + b) = (11 * w + 21) * a + (10 * w + 20) * b := by
    simp only [a, b, w]; ring
  calc (a + b) ^ 3 * (c3 * (n : ℝ) ^ 3 + c2 * (n : ℝ) ^ 2 + c1 * (n : ℝ) + c0)
      = c3 * ((n : ℝ) * (a + b)) ^ 3 + c2 * ((n : ℝ) * (a + b)) ^ 2 * (a + b) +
        c1 * ((n : ℝ) * (a + b)) * (a + b) ^ 2 + c0 * (a + b) ^ 3 := by ring
    _ = _ := by rw [hnab]

private lemma mul_div_mul_cancel_q {c d Q num : ℝ} (hd : d ≠ 0) (hQ : Q ≠ 0) :
    (c * Q) * (num / (d * Q)) = (c / d) * num := by
  have hdQ : d * Q ≠ 0 := mul_ne_zero hd hQ
  field_simp [hd, hQ, hdQ]

private lemma c4_mul_envelopeB {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) {a lam q : ℝ} (hlam : 0 < lam) :
    c4Coeff n k * envelopeB (5 / 9) q ((2 - a) * c3Coeff n k / (lam * c4Coeff n k)) =
      c4Coeff n k * ((25 / 81 : ℝ) * (1 - q ^ 2) + q ^ 4) +
      ((2 - a) / lam) * c3Coeff n k * ((5 / 9 : ℝ) * (1 - q ^ 2) - q ^ 3) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hc4_pos : 0 < c4Coeff n k := by
    unfold c4Coeff
    have hquad : 0 < (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 := by
      have : (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 =
          (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by ring
      nlinarith
    have : (0 : ℝ) < (n : ℝ) - k := by linarith
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    positivity
  have hc4_ne : c4Coeff n k ≠ 0 := ne_of_gt hc4_pos
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  unfold envelopeB
  field_simp [hc4_ne, hlam_ne]
  ring

private lemma r_formula {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) {a lam : ℝ} (hlam : 0 < lam) :
    (2 - a) * c3Coeff n k / (lam * c4Coeff n k) =
      (2 - a) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3) /
        (lam * ((n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold c3Coeff c4Coeff
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hnk : (n : ℝ) - k ≠ 0 := by linarith
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have hq : (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 ≠ 0 := by
    have : 0 < (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 := by
      have : (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 =
          (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by ring
      nlinarith
    linarith
  field_simp [h0, h1, h2, h3, hk0, hnk, hlam0, hq]

private lemma endpoint_clear_denom {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) {a lam M q : ℝ}
    (hlam : 0 < lam) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * a - 1) * m2Coeff n k * lam ^ 2 -
        lam ^ 4 * (c4Coeff n k * envelopeB (5 / 9) q ((2 - a) * c3Coeff n k / (lam * c4Coeff n k)) +
          c22Coeff n k) - M * ((k : ℝ) / n)) =
    (2 * a - 1) * lam ^ 2 * ((k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) -
    lam ^ 4 * (((k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2)) *
        ((25 / 81 : ℝ) * (1 - q ^ 2) + q ^ 4) +
      ((2 - a) / lam) * ((k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) *
        ((5 / 9 : ℝ) * (1 - q ^ 2) - q ^ 3) +
      3 * (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) - k) * ((n : ℝ) - k - 1)) -
    M * (k : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  rw [c4_mul_envelopeB hk hn hlam]
  unfold m2Coeff c3Coeff c4Coeff c22Coeff
  field_simp [h0, h1, h2, h3]

private lemma c53_r_lb_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (16 / 25 : ℝ) - 5 / 9 ≤
      (2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  set Q : ℝ := (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2
  have hQ_pos : 0 < Q := by
    have : Q = (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by simp only [Q]; ring
    nlinarith
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hr_eq : (2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k) =
      (9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q) := by
    rw [r_formula hk hn1 (by norm_num : (0 : ℝ) < 42 / 25)]
    change (2 - (173 / 100 : ℝ)) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3) / ((42 / 25 : ℝ) * Q) = _
    have h42 : (42 / 25 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    have h56 : (56 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    field_simp [h42, h56]; ring
  rw [hr_eq]
  have hclear : (12600 * Q) * ((9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q) - (16 / 25 - 5 / 9)) =
      961 * (n : ℝ) ^ 2 + (2334 * (k : ℝ) - 7139) * (n : ℝ) + (-6384 * (k : ℝ) ^ 2 + 12150 * k) := by
    rw [mul_sub, mul_div_mul_cancel_q (by norm_num) hQ_ne]
    simp only [Q]; ring
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hhom := strip_homog2 n k 961 (2334 * (k : ℝ) - 7139) (-6384 * (k : ℝ) ^ 2 + 12150 * k)
  dsimp only at hhom
  have hbern : 961 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 +
      (2334 * (k : ℝ) - 7139) * ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) +
      (-6384 * (k : ℝ) ^ 2 + 12150 * k) * (a + b) ^ 2 =
      135571 * a ^ 2 * w ^ 2 + 452429 * a ^ 2 * w + 370674 * a ^ 2 +
      247666 * a * b * w ^ 2 + 843491 * a * b * w + 703457 * a * b +
      113056 * b ^ 2 * w ^ 2 + 392984 * b ^ 2 * w + 333744 * b ^ 2 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 2 * ((12600 * Q) *
      ((9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q) - (16 / 25 - 5 / 9))) := by
    rw [hclear, hhom, hbern]; positivity
  rw [← mul_assoc] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn (show 0 < (a + b) ^ 2 * (12600 * Q) by positivity)]

private lemma c53_4qlo_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k) ≤ 4 * (5 / 9 : ℝ) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  set Q : ℝ := (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2
  have hQ_pos : 0 < Q := by
    have : Q = (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by simp only [Q]; ring
    nlinarith
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hr_eq : (2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k) =
      (9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q) := by
    rw [r_formula hk hn1 (by norm_num : (0 : ℝ) < 42 / 25)]
    change (2 - (173 / 100 : ℝ)) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3) / ((42 / 25 : ℝ) * Q) = _
    have h42 : (42 / 25 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    have h56 : (56 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    field_simp [h42, h56]; ring
  rw [hr_eq]
  have hclear : (504 * Q) * (4 * (5 / 9 : ℝ) - (9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q)) =
      1039 * (n : ℝ) ^ 2 + (1363 - 6558 * (k : ℝ)) * (n : ℝ) + (6720 * (k : ℝ) ^ 2 - 486 * k) := by
    rw [mul_sub, mul_div_mul_cancel_q (by norm_num) hQ_ne]
    simp only [Q]; ring
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hhom := strip_homog2 n k 1039 (1363 - 6558 * (k : ℝ)) (6720 * (k : ℝ) ^ 2 - 486 * k)
  dsimp only at hhom
  have hbern : 1039 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 +
      (1363 - 6558 * (k : ℝ)) * ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) +
      (6720 * (k : ℝ) ^ 2 - 486 * k) * (a + b) ^ 2 =
      60301 * a ^ 2 * w ^ 2 + 239411 * a ^ 2 * w + 237294 * a ^ 2 +
      104302 * a * b * w ^ 2 + 430637 * a * b * w + 442703 * a * b +
      45040 * b ^ 2 * w ^ 2 + 193304 * b ^ 2 * w + 206448 * b ^ 2 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 2 * ((504 * Q) *
      (4 * (5 / 9 : ℝ) - (9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q))) := by
    rw [hclear, hhom, hbern]; positivity
  rw [← mul_assoc] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn (show 0 < (a + b) ^ 2 * (504 * Q) by positivity)]

private lemma c53_Bdd_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    0 ≤ 12 * (5 / 9 : ℝ) ^ 2 -
      6 * ((2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k)) * (5 / 9) -
      2 * (5 / 9 : ℝ) * (5 / 9 + (2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  set Q : ℝ := (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2
  have hQ_pos : 0 < Q := by
    have : Q = (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by simp only [Q]; ring
    nlinarith
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hr_eq : (2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k) =
      (9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q) := by
    rw [r_formula hk hn1 (by norm_num : (0 : ℝ) < 42 / 25)]
    change (2 - (173 / 100 : ℝ)) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3) / ((42 / 25 : ℝ) * Q) = _
    have h42 : (42 / 25 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    have h56 : (56 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    field_simp [h42, h56]; ring
  rw [hr_eq]
  have hclear : (567 * Q) * (12 * (5 / 9 : ℝ) ^ 2 -
      6 * ((9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q)) * (5 / 9) -
      2 * (5 / 9 : ℝ) * (5 / 9 + (9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q))) =
      1345 * (n : ℝ) ^ 2 + (2965 - 9690 * (k : ℝ)) * (n : ℝ) + (10500 * (k : ℝ) ^ 2 - 2430 * k) := by
    have hrew : (567 * Q) * (12 * (5 / 9 : ℝ) ^ 2 -
        6 * ((9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q)) * (5 / 9) -
        2 * (5 / 9 : ℝ) * (5 / 9 + (9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q))) =
        (567 * Q) * (250 / 81) -
        (40 / 9) * ((567 * Q) * ((9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q))) := by ring
    rw [hrew, mul_div_mul_cancel_q (by norm_num) hQ_ne]
    simp only [Q]; ring
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hhom := strip_homog2 n k 1345 (2965 - 9690 * (k : ℝ)) (10500 * (k : ℝ) ^ 2 - 2430 * k)
  dsimp only at hhom
  have hbern : 1345 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 +
      (2965 - 9690 * (k : ℝ)) * ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) +
      (10500 * (k : ℝ) ^ 2 - 2430 * k) * (a + b) ^ 2 =
      66655 * a ^ 2 * w ^ 2 + 276905 * a ^ 2 * w + 285570 * a ^ 2 +
      113410 * a * b * w ^ 2 + 493835 * a * b * w + 531065 * a * b +
      48100 * b ^ 2 * w ^ 2 + 219620 * b ^ 2 * w + 246840 * b ^ 2 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 2 * ((567 * Q) * (12 * (5 / 9 : ℝ) ^ 2 -
      6 * ((9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q)) * (5 / 9) -
      2 * (5 / 9 : ℝ) * (5 / 9 + (9 * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (56 * Q)))) := by
    rw [hclear, hhom, hbern]; positivity
  rw [← mul_assoc] at hnn
  exact nonneg_of_mul_nonneg_right hnn (show 0 < (a + b) ^ 2 * (567 * Q) by positivity)

private lemma c53_Blo_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (1543 / 500 : ℝ) * ((k : ℝ) / n) ≤
      (2 * (173 / 100 : ℝ) - 1) * m2Coeff n k * (42 / 25 : ℝ) ^ 2 -
        (42 / 25 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (5 / 9)
          ((2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k)) + c22Coeff n k) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnd4_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    positivity
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hcl := endpoint_clear_denom hk hn1 (a := (173 / 100 : ℝ)) (lam := (42 / 25 : ℝ))
    (M := (1543 / 500 : ℝ)) (q := (5 / 9 : ℝ)) (by norm_num)
  have hclear : 1562500 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * (173 / 100 : ℝ) - 1) * m2Coeff n k * (42 / 25 : ℝ) ^ 2 -
        (42 / 25 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (5 / 9)
          ((2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k)) + c22Coeff n k) -
        (1543 / 500 : ℝ) * ((k : ℝ) / n))) =
      (1759805 * (k : ℝ)) * (n : ℝ) ^ 3 +
      (-20021792 * (k : ℝ) ^ 2 + 9462962 * k) * (n : ℝ) ^ 2 +
      (27730864 * (k : ℝ) ^ 3 + 16916368 * (k : ℝ) ^ 2 - 25289377 * k) * (n : ℝ) +
      (-14290752 * (k : ℝ) ^ 4 + 2551920 * (k : ℝ) ^ 3 - 27751248 * (k : ℝ) ^ 2 + 28931250 * k) := by
    rw [hcl]; ring
  have hhom := strip_homog3 n k (1759805 * (k : ℝ)) (-20021792 * (k : ℝ) ^ 2 + 9462962 * k)
    (27730864 * (k : ℝ) ^ 3 + 16916368 * (k : ℝ) ^ 2 - 25289377 * k)
    (-14290752 * (k : ℝ) ^ 4 + 2551920 * (k : ℝ) ^ 3 - 27751248 * (k : ℝ) ^ 2 + 28931250 * k)
  dsimp only at hhom
  have hbern :
      (1759805 * (k : ℝ)) * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 3 +
      (-20021792 * (k : ℝ) ^ 2 + 9462962 * k) * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 * (a + b) +
      (27730864 * (k : ℝ) ^ 3 + 16916368 * (k : ℝ) ^ 2 - 25289377 * k) *
        ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) ^ 2 +
      (-14290752 * (k : ℝ) ^ 4 + 2551920 * (k : ℝ) ^ 3 - 27751248 * (k : ℝ) ^ 2 + 28931250 * k) *
        (a + b) ^ 3 =
      210412375 * a ^ 3 * w ^ 4 + 2790888715 * a ^ 3 * w ^ 3 + 11202451136 * a ^ 3 * w ^ 2 +
      18114259748 * a ^ 3 * w + 10379226672 * a ^ 3 +
      405176470 * a ^ 2 * b * w ^ 4 + 6641243574 * a ^ 2 * b * w ^ 3 +
      28832207574 * a ^ 2 * b * w ^ 2 + 48746389914 * a ^ 2 * b * w + 28811074604 * a ^ 2 * b +
      217167588 * a * b ^ 2 * w ^ 4 + 5142315188 * a * b ^ 2 * w ^ 3 +
      24568468977 * a * b ^ 2 * w ^ 2 + 43627539595 * a * b ^ 2 * w + 26645043378 * a * b ^ 2 +
      20643688 * b ^ 3 * w ^ 4 + 1283161304 * b ^ 3 * w ^ 3 + 6922874294 * b ^ 3 * w ^ 2 +
      12983090794 * b ^ 3 * w + 8209675836 * b ^ 3 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 3 * (1562500 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * (173 / 100 : ℝ) - 1) * m2Coeff n k * (42 / 25 : ℝ) ^ 2 -
        (42 / 25 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (5 / 9)
          ((2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k)) + c22Coeff n k) -
        (1543 / 500 : ℝ) * ((k : ℝ) / n)))) := by
    rw [hclear, hhom, hbern]; positivity
  have hfac : 0 < (a + b) ^ 3 * (1562500 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) := by
    positivity
  have hrew : ∀ x y z t : ℝ, x * (y * (z * t)) = (x * (y * z)) * t := fun _ _ _ _ => by ring
  rw [hrew] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn hfac]

private lemma c53_Bhi_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (1543 / 500 : ℝ) * ((k : ℝ) / n) ≤
      (2 * (173 / 100 : ℝ) - 1) * m2Coeff n k * (42 / 25 : ℝ) ^ 2 -
        (42 / 25 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (16 / 25)
          ((2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k)) + c22Coeff n k) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnd4_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    positivity
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hcl := endpoint_clear_denom hk hn1 (a := (173 / 100 : ℝ)) (lam := (42 / 25 : ℝ))
    (M := (1543 / 500 : ℝ)) (q := (16 / 25 : ℝ)) (by norm_num)
  have hclear : 610351562500 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * (173 / 100 : ℝ) - 1) * m2Coeff n k * (42 / 25 : ℝ) ^ 2 -
        (42 / 25 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (16 / 25)
          ((2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k)) + c22Coeff n k) -
        (1543 / 500 : ℝ) * ((k : ℝ) / n))) =
      (601048344301 * (k : ℝ)) * (n : ℝ) ^ 3 +
      (-6757660303632 * (k : ℝ) ^ 2 + 3151370237826 * k) * (n : ℝ) ^ 2 +
      (8649053420112 * (k : ℝ) ^ 3 + 7841141257824 * (k : ℝ) ^ 2 - 9878662890625 * k) * (n : ℝ) +
      (-4375986382656 * (k : ℝ) ^ 4 + 308758035600 * (k : ℝ) ^ 3 - 10840331250000 * (k : ℝ) ^ 2 +
        11301269531250 * k) := by
    rw [hcl]; ring
  have hhom := strip_homog3 n k (601048344301 * (k : ℝ))
    (-6757660303632 * (k : ℝ) ^ 2 + 3151370237826 * k)
    (8649053420112 * (k : ℝ) ^ 3 + 7841141257824 * (k : ℝ) ^ 2 - 9878662890625 * k)
    (-4375986382656 * (k : ℝ) ^ 4 + 308758035600 * (k : ℝ) ^ 3 - 10840331250000 * (k : ℝ) ^ 2 +
      11301269531250 * k)
  dsimp only at hhom
  have hbern :
      (601048344301 * (k : ℝ)) * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 3 +
      (-6757660303632 * (k : ℝ) ^ 2 + 3151370237826 * k) *
        ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 * (a + b) +
      (8649053420112 * (k : ℝ) ^ 3 + 7841141257824 * (k : ℝ) ^ 2 - 9878662890625 * k) *
        ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) ^ 2 +
      (-4375986382656 * (k : ℝ) ^ 4 + 308758035600 * (k : ℝ) ^ 3 - 10840331250000 * (k : ℝ) ^ 2 +
        11301269531250 * k) * (a + b) ^ 3 =
      73082050763735 * a ^ 3 * w ^ 4 + 974372441037019 * a ^ 3 * w ^ 3 +
      3908665453413904 * a ^ 3 * w ^ 2 + 6304548399966308 * a ^ 3 * w +
      3600101702353392 * a ^ 3 +
      141085076569734 * a ^ 2 * b * w ^ 4 + 2324972376687366 * a ^ 2 * b * w ^ 3 +
      10078388173721638 * a ^ 2 * b * w ^ 2 + 16985419129482474 * a ^ 2 * b * w +
      9999703352461580 * a ^ 2 * b +
      76000935906564 * a * b ^ 2 * w ^ 4 + 1806637265818404 * a * b ^ 2 * w ^ 3 +
      8606173043779169 * a * b ^ 2 * w ^ 2 + 15220857405790251 * a * b ^ 2 * w +
      9254105788506034 * a * b ^ 2 +
      7396861756264 * b ^ 3 * w ^ 4 + 453032088446552 * b ^ 3 * w ^ 3 +
      2431040888372726 * b ^ 3 * w ^ 2 + 4535779337863978 * b ^ 3 * w +
      2853302041709244 * b ^ 3 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 3 * (610351562500 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * (173 / 100 : ℝ) - 1) * m2Coeff n k * (42 / 25 : ℝ) ^ 2 -
        (42 / 25 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (16 / 25)
          ((2 - (173 / 100 : ℝ)) * c3Coeff n k / ((42 / 25 : ℝ) * c4Coeff n k)) + c22Coeff n k) -
        (1543 / 500 : ℝ) * ((k : ℝ) / n)))) := by
    rw [hclear, hhom, hbern]; positivity
  have hfac : 0 < (a + b) ^ 3 * (610351562500 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) := by
    positivity
  have hrew : ∀ x y z t : ℝ, x * (y * (z * t)) = (x * (y * z)) * t := fun _ _ _ _ => by ring
  rw [hrew] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn hfac]

private lemma c54_r_lb_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (73 / 100 : ℝ) - 5 / 9 ≤
      (2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  set Q : ℝ := (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2
  have hQ_pos : 0 < Q := by
    have : Q = (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by simp only [Q]; ring
    nlinarith
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hr_eq : (2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k) =
      (((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q) := by
    rw [r_formula hk hn1 (by norm_num : (0 : ℝ) < 8 / 5)]
    change (2 - (8 / 5 : ℝ)) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3) / ((8 / 5 : ℝ) * Q) = _
    have h85 : (8 / 5 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    have h4 : (4 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    field_simp [h85, h4]; ring
  rw [hr_eq]
  have hclear : (900 * Q) * ((((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q) - (73 / 100 - 5 / 9)) =
      68 * (n : ℝ) ^ 2 + (492 * (k : ℝ) - 832) * (n : ℝ) + (-942 * (k : ℝ) ^ 2 + 1350 * k) := by
    rw [mul_sub, mul_div_mul_cancel_q (by norm_num) hQ_ne]
    simp only [Q]; ring
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hhom := strip_homog2 n k 68 (492 * (k : ℝ) - 832) (-942 * (k : ℝ) ^ 2 + 1350 * k)
  dsimp only at hhom
  have hbern : 68 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 +
      (492 * (k : ℝ) - 832) * ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) +
      (-942 * (k : ℝ) ^ 2 + 1350 * k) * (a + b) ^ 2 =
      12698 * a ^ 2 * w ^ 2 + 41002 * a ^ 2 * w + 32112 * a ^ 2 +
      23408 * a * b * w ^ 2 + 77008 * a * b * w + 61216 * a * b +
      10778 * b ^ 2 * w ^ 2 + 36142 * b ^ 2 * w + 29172 * b ^ 2 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 2 * ((900 * Q) *
      ((((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q) - (73 / 100 - 5 / 9))) := by
    rw [hclear, hhom, hbern]; positivity
  rw [← mul_assoc] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn (show 0 < (a + b) ^ 2 * (900 * Q) by positivity)]

private lemma c54_4qlo_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k) ≤ 4 * (16 / 25 : ℝ) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  set Q : ℝ := (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2
  have hQ_pos : 0 < Q := by
    have : Q = (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by simp only [Q]; ring
    nlinarith
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hr_eq : (2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k) =
      (((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q) := by
    rw [r_formula hk hn1 (by norm_num : (0 : ℝ) < 8 / 5)]
    change (2 - (8 / 5 : ℝ)) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3) / ((8 / 5 : ℝ) * Q) = _
    have h85 : (8 / 5 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    have h4 : (4 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    field_simp [h85, h4]; ring
  rw [hr_eq]
  have hclear : (100 * Q) * (4 * (16 / 25 : ℝ) - (((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q)) =
      231 * (n : ℝ) ^ 2 + (331 - 1486 * (k : ℝ)) * (n : ℝ) + (1536 * (k : ℝ) ^ 2 - 150 * k) := by
    rw [mul_sub, mul_div_mul_cancel_q (by norm_num) hQ_ne]
    simp only [Q]; ring
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hhom := strip_homog2 n k 231 (331 - 1486 * (k : ℝ)) (1536 * (k : ℝ) ^ 2 - 150 * k)
  dsimp only at hhom
  have hbern : 231 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 +
      (331 - 1486 * (k : ℝ)) * ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) +
      (1536 * (k : ℝ) ^ 2 - 150 * k) * (a + b) ^ 2 =
      13141 * a ^ 2 * w ^ 2 + 52459 * a ^ 2 * w + 52254 * a ^ 2 +
      22686 * a * b * w ^ 2 + 94261 * a * b * w + 97447 * a * b +
      9776 * b ^ 2 * w ^ 2 + 42264 * b ^ 2 * w + 45424 * b ^ 2 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 2 * ((100 * Q) *
      (4 * (16 / 25 : ℝ) - (((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q))) := by
    rw [hclear, hhom, hbern]; positivity
  rw [← mul_assoc] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn (show 0 < (a + b) ^ 2 * (100 * Q) by positivity)]

private lemma c54_Bdd_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    0 ≤ 12 * (16 / 25 : ℝ) ^ 2 -
      6 * ((2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k)) * (16 / 25) -
      2 * (5 / 9 : ℝ) * (5 / 9 + (2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  set Q : ℝ := (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2
  have hQ_pos : 0 < Q := by
    have : Q = (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by simp only [Q]; ring
    nlinarith
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hr_eq : (2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k) =
      (((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q) := by
    rw [r_formula hk hn1 (by norm_num : (0 : ℝ) < 8 / 5)]
    change (2 - (8 / 5 : ℝ)) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 3) / ((8 / 5 : ℝ) * Q) = _
    have h85 : (8 / 5 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    have h4 : (4 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
    field_simp [h85, h4]; ring
  rw [hr_eq]
  have hclear : (101250 * Q) * (12 * (16 / 25 : ℝ) ^ 2 -
      6 * ((((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q)) * (16 / 25) -
      2 * (5 / 9 : ℝ) * (5 / 9 + (((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q))) =
      309839 * (n : ℝ) ^ 2 + (811139 - 2360334 * (k : ℝ)) * (n : ℝ) +
        (2610984 * (k : ℝ) ^ 2 - 751950 * k) := by
    have hrew : (101250 * Q) * (12 * (16 / 25 : ℝ) ^ 2 -
        6 * ((((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q)) * (16 / 25) -
        2 * (5 / 9 : ℝ) * (5 / 9 + (((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q))) =
        (101250 * Q) * (217582 / 50625) -
        (1114 / 225) * ((101250 * Q) * ((((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q))) := by ring
    rw [hrew, mul_div_mul_cancel_q (by norm_num) hQ_ne]
    simp only [Q]; ring
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hhom := strip_homog2 n k 309839 (811139 - 2360334 * (k : ℝ))
    (2610984 * (k : ℝ) ^ 2 - 751950 * k)
  dsimp only at hhom
  have hbern : 309839 * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 +
      (811139 - 2360334 * (k : ℝ)) * ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) +
      (2610984 * (k : ℝ) ^ 2 - 751950 * k) * (a + b) ^ 2 =
      14137829 * a ^ 2 * w ^ 2 + 60265771 * a ^ 2 * w + 63478926 * a ^ 2 +
      23819534 * a * b * w ^ 2 + 106971709 * a * b * w + 117854143 * a * b +
      9991544 * b ^ 2 * w ^ 2 + 47325616 * b ^ 2 * w + 54685056 * b ^ 2 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 2 * ((101250 * Q) * (12 * (16 / 25 : ℝ) ^ 2 -
      6 * ((((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q)) * (16 / 25) -
      2 * (5 / 9 : ℝ) * (5 / 9 + (((n : ℝ) - 2 * k) * ((n : ℝ) - 3)) / (4 * Q)))) := by
    rw [hclear, hhom, hbern]; positivity
  rw [← mul_assoc] at hnn
  exact nonneg_of_mul_nonneg_right hnn (show 0 < (a + b) ^ 2 * (101250 * Q) by positivity)

private lemma c54_Blo_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (2431 / 1000 : ℝ) * ((k : ℝ) / n) ≤
      (2 * (8 / 5 : ℝ) - 1) * m2Coeff n k * (8 / 5 : ℝ) ^ 2 -
        (8 / 5 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (16 / 25)
          ((2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k)) + c22Coeff n k) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnd4_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    positivity
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hcl := endpoint_clear_denom hk hn1 (a := (8 / 5 : ℝ)) (lam := (8 / 5 : ℝ))
    (M := (2431 / 1000 : ℝ)) (q := (16 / 25 : ℝ)) (by norm_num)
  have hclear : 17578125000 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * (8 / 5 : ℝ) - 1) * m2Coeff n k * (8 / 5 : ℝ) ^ 2 -
        (8 / 5 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (16 / 25)
          ((2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k)) + c22Coeff n k) -
        (2431 / 1000 : ℝ) * ((k : ℝ) / n))) =
      (14051572493 * (k : ℝ)) * (n : ℝ) ^ 3 +
      (-156674571776 * (k : ℝ) ^ 2 + 72365136818 * k) * (n : ℝ) ^ 2 +
      (203574460416 * (k : ℝ) ^ 3 + 172649477632 * (k : ℝ) ^ 2 - 221656640625 * k) * (n : ℝ) +
      (-103683883008 * (k : ℝ) ^ 4 + 11379916800 * (k : ℝ) ^ 3 - 248400000000 * (k : ℝ) ^ 2 +
        256394531250 * k) := by
    rw [hcl]; ring
  have hhom := strip_homog3 n k (14051572493 * (k : ℝ))
    (-156674571776 * (k : ℝ) ^ 2 + 72365136818 * k)
    (203574460416 * (k : ℝ) ^ 3 + 172649477632 * (k : ℝ) ^ 2 - 221656640625 * k)
    (-103683883008 * (k : ℝ) ^ 4 + 11379916800 * (k : ℝ) ^ 3 - 248400000000 * (k : ℝ) ^ 2 +
      256394531250 * k)
  dsimp only at hhom
  have hbern :
      (14051572493 * (k : ℝ)) * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 3 +
      (-156674571776 * (k : ℝ) ^ 2 + 72365136818 * k) *
        ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 * (a + b) +
      (203574460416 * (k : ℝ) ^ 3 + 172649477632 * (k : ℝ) ^ 2 - 221656640625 * k) *
        ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) ^ 2 +
      (-103683883008 * (k : ℝ) ^ 4 + 11379916800 * (k : ℝ) ^ 3 - 248400000000 * (k : ℝ) ^ 2 +
        256394531250 * k) * (a + b) ^ 3 =
      1880654984855 * a ^ 3 * w ^ 4 + 23854490908267 * a ^ 3 * w ^ 3 +
      93846947599072 * a ^ 3 * w ^ 2 + 149851223748644 * a ^ 3 * w +
      85060104609456 * a ^ 3 +
      3784510258262 * a ^ 2 * b * w ^ 4 + 57410662004038 * a ^ 2 * b * w ^ 3 +
      242677751227334 * a ^ 2 * b * w ^ 2 + 404172251137082 * a ^ 2 * b * w +
      236366629264940 * a ^ 2 * b +
      2234082882452 * a * b ^ 2 * w ^ 4 + 45130225625572 * a * b ^ 2 * w ^ 3 +
      207926856501217 * a * b ^ 2 * w ^ 2 + 362626210970843 * a * b ^ 2 * w +
      218841474822162 * a * b ^ 2 +
      316176036552 * b ^ 3 * w ^ 4 + 11503796667336 * b ^ 3 * w ^ 3 +
      58969588720518 * b ^ 3 * w ^ 2 + 108206822574954 * b ^ 3 * w +
      67506847021692 * b ^ 3 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 3 * (17578125000 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * (8 / 5 : ℝ) - 1) * m2Coeff n k * (8 / 5 : ℝ) ^ 2 -
        (8 / 5 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (16 / 25)
          ((2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k)) + c22Coeff n k) -
        (2431 / 1000 : ℝ) * ((k : ℝ) / n)))) := by
    rw [hclear, hhom, hbern]; positivity
  have hfac : 0 < (a + b) ^ 3 * (17578125000 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) := by
    positivity
  have hrew : ∀ x y z t : ℝ, x * (y * (z * t)) = (x * (y * z)) * t := fun _ _ _ _ => by ring
  rw [hrew] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn hfac]

private lemma c54_Bhi_cert {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (2431 / 1000 : ℝ) * ((k : ℝ) / n) ≤
      (2 * (8 / 5 : ℝ) - 1) * m2Coeff n k * (8 / 5 : ℝ) ^ 2 -
        (8 / 5 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (73 / 100)
          ((2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k)) + c22Coeff n k) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnd4_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    positivity
  set w : ℝ := (k : ℝ) - 2
  set a : ℝ := (n : ℝ) - 10 * (k : ℝ)
  set b : ℝ := 11 * (k : ℝ) - 1 - (n : ℝ)
  have hw : 0 ≤ w := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab_pos : 0 < a + b := by simp only [a, b]; linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hcl := endpoint_clear_denom hk hn1 (a := (8 / 5 : ℝ)) (lam := (8 / 5 : ℝ))
    (M := (2431 / 1000 : ℝ)) (q := (73 / 100 : ℝ)) (by norm_num)
  have hclear : 5859375000 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * (8 / 5 : ℝ) - 1) * m2Coeff n k * (8 / 5 : ℝ) ^ 2 -
        (8 / 5 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (73 / 100)
          ((2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k)) + c22Coeff n k) -
        (2431 / 1000 : ℝ) * ((k : ℝ) / n))) =
      (3558298031 * (k : ℝ)) * (n : ℝ) ^ 3 +
      (-36843617792 * (k : ℝ) ^ 2 + 15493829606 * k) * (n : ℝ) ^ 2 +
      (35595631872 * (k : ℝ) ^ 3 + 77431193344 * (k : ℝ) ^ 2 - 73885546875 * k) * (n : ℝ) +
      (-16554452736 * (k : ℝ) ^ 4 - 7460179200 * (k : ℝ) ^ 3 - 82800000000 * (k : ℝ) ^ 2 +
        85464843750 * k) := by
    rw [hcl]; ring
  have hhom := strip_homog3 n k (3558298031 * (k : ℝ))
    (-36843617792 * (k : ℝ) ^ 2 + 15493829606 * k)
    (35595631872 * (k : ℝ) ^ 3 + 77431193344 * (k : ℝ) ^ 2 - 73885546875 * k)
    (-16554452736 * (k : ℝ) ^ 4 - 7460179200 * (k : ℝ) ^ 3 - 82800000000 * (k : ℝ) ^ 2 +
      85464843750 * k)
  dsimp only at hhom
  have hbern :
      (3558298031 * (k : ℝ)) * ((11 * w + 21) * a + (10 * w + 20) * b) ^ 3 +
      (-36843617792 * (k : ℝ) ^ 2 + 15493829606 * k) *
        ((11 * w + 21) * a + (10 * w + 20) * b) ^ 2 * (a + b) +
      (35595631872 * (k : ℝ) ^ 3 + 77431193344 * (k : ℝ) ^ 2 - 73885546875 * k) *
        ((11 * w + 21) * a + (10 * w + 20) * b) * (a + b) ^ 2 +
      (-16554452736 * (k : ℝ) ^ 4 - 7460179200 * (k : ℝ) ^ 3 - 82800000000 * (k : ℝ) ^ 2 +
        85464843750 * k) * (a + b) ^ 3 =
      653014424285 * a ^ 3 * w ^ 4 + 7426453498489 * a ^ 3 * w ^ 3 +
      27653118565024 * a ^ 3 * w ^ 2 + 42562779777548 * a ^ 3 * w +
      23476482494352 * a ^ 3 +
      1442345047154 * a ^ 2 * b * w ^ 4 + 18405337905346 * a ^ 2 * b * w ^ 3 +
      72467310893378 * a ^ 2 * b * w ^ 2 + 115579889672894 * a ^ 2 * b * w +
      65455718260580 * a ^ 2 * b +
      1006227038684 * a * b ^ 2 * w ^ 4 + 15019615554124 * a * b ^ 2 * w ^ 3 +
      63042084657739 * a * b ^ 2 * w ^ 2 + 104462497297481 * a * b ^ 2 * w +
      60813947778054 * a * b ^ 2 +
      213338117784 * b ^ 3 * w ^ 4 + 4022939657112 * b ^ 3 * w ^ 3 +
      18195867647106 * b ^ 3 * w ^ 2 + 31420479315918 * b ^ 3 * w +
      18827595415764 * b ^ 3 := by
    rw [hk_eq]; ring
  have hnn : 0 ≤ (a + b) ^ 3 * (5859375000 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((2 * (8 / 5 : ℝ) - 1) * m2Coeff n k * (8 / 5 : ℝ) ^ 2 -
        (8 / 5 : ℝ) ^ 4 * (c4Coeff n k * envelopeB (5 / 9) (73 / 100)
          ((2 - (8 / 5 : ℝ)) * c3Coeff n k / ((8 / 5 : ℝ) * c4Coeff n k)) + c22Coeff n k) -
        (2431 / 1000 : ℝ) * ((k : ℝ) / n)))) := by
    rw [hclear, hhom, hbern]; positivity
  have hfac : 0 < (a + b) ^ 3 * (5859375000 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) := by
    positivity
  have hrew : ∀ x y z t : ℝ, x * (y * (z * t)) = (x * (y * z)) * t := fun _ _ _ _ => by ring
  rw [hrew] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn hfac]

/-! ### Cases 5.1–5.4 and Lemma 5 Assembly -/

/-- **Case 5.1 (Negative-Cantelli):** For `k ≥ 2`, `n ≥ 10k`, if `q ≥ 73 / 100`
then `C(n - 1, k - 1) ≤ nonnegSubsetCountOn univ k x`. -/
theorem mms_of_large_neg {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (x : Fin n → ℝ) (hsum0 : ∑ i, x i = 0) (hsq1 : ∑ i, (x i) ^ 2 = 1)
    {q : ℝ} (hq : 73 / 100 ≤ q) (hmin : ∃ i_min, x i_min = -q) :
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k x := by
  rcases hmin with ⟨i_min, hi_min⟩
  let V' : Finset (Fin n) := Finset.univ.erase i_min
  have hV'card : V'.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i_min), Finset.card_fin]
  have hV'sum : ∑ i ∈ V', x i = q := by
    have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i_min)
    rw [hi_min] at hadd; linarith
  have hV'sq : ∑ i ∈ V', (x i) ^ 2 = 1 - q ^ 2 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun i => (x i) ^ 2) (Finset.mem_univ i_min)
    rw [hi_min] at hadd; nlinarith
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hV'cardR : (V'.card : ℝ) = (n : ℝ) - 1 := by
    rw [hV'card, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let Ω := V'.powersetCard k
  have hΩcard : Ω.card = Nat.choose (n - 1) k := by
    rw [Finset.card_powersetCard, hV'card]
  have hΩpos_nat : 0 < Ω.card := by
    rw [hΩcard]; exact Nat.choose_pos (by omega)
  have hΩne : Ω.Nonempty := Finset.card_pos.mp hΩpos_nat
  have hCpos : (0 : ℝ) < (Nat.choose (n - 1) k : ℝ) := by
    exact_mod_cast (by rw [← hΩcard]; exact hΩpos_nat : 0 < Nat.choose (n - 1) k)
  let Z : Finset (Fin n) → ℝ := fun U => ∑ i ∈ U, x i
  have hμ_eq : (∑ U ∈ Ω, Z U) / (Ω.card : ℝ) = (k : ℝ) * q / ((n : ℝ) - 1) := by
    have hm1 := subsetSum_moment_1 V' k (by omega) x
    rw [hV'card, hV'sum] at hm1
    rw [hΩcard]
    change (∑ U ∈ V'.powersetCard k, ∑ i ∈ U, x i) / (Nat.choose (n - 1) k : ℝ) = _
    rw [hm1]
    have hCne : (Nat.choose (n - 1) k : ℝ) ≠ 0 := ne_of_gt hCpos
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hn1]; field_simp [hCne]
  have hμ_pos : 0 < (∑ U ∈ Ω, Z U) / (Ω.card : ℝ) := by
    rw [hμ_eq]; have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hvar_eq : (∑ U ∈ Ω, (Z U - (∑ U' ∈ Ω, Z U') / (Ω.card : ℝ)) ^ 2) / (Ω.card : ℝ) =
      ((k : ℝ) * ((n : ℝ) - 1 - k) * ((n : ℝ) - 1 - n * q ^ 2)) /
        (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) := by
    have hv1 := subsetSum_variance V' k (by omega) x
    dsimp only at hv1
    have hμ_match : ((k : ℝ) / (V'.card : ℝ)) * ∑ i ∈ V', x i = (∑ U' ∈ Ω, Z U') / (Ω.card : ℝ) := by
      rw [hμ_eq, hV'cardR, hV'sum]; ring
    rw [hμ_match] at hv1
    have hsum_sq_sub : ∑ i ∈ V', (x i - (∑ j ∈ V', x j) / (V'.card : ℝ)) ^ 2 =
        ((n : ℝ) - 1 - n * q ^ 2) / ((n : ℝ) - 1) := by
      rw [hV'sum, hV'cardR]
      have hpt : ∀ i ∈ V', (x i - q / ((n : ℝ) - 1)) ^ 2 =
          (x i) ^ 2 - (2 * q / ((n : ℝ) - 1)) * x i + (q / ((n : ℝ) - 1)) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hV'sq, hV'sum, hV'cardR]
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn1]; ring
    change (∑ U ∈ V'.powersetCard k, (Z U - (∑ U' ∈ Ω, Z U') / (Ω.card : ℝ)) ^ 2) / (Ω.card : ℝ) = _
    rw [hv1, hsum_sq_sub, hΩcard, hV'card]
    unfold m2Coeff
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hn1]
    have hsub2 : ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 := by ring
    rw [hsub2]
    have hCne : (Nat.choose (n - 1) k : ℝ) ≠ 0 := ne_of_gt hCpos
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hCne, h1, h2]
  have hcant := cantelli_nonneg hΩne Z hμ_pos
  dsimp only at hcant
  rw [hvar_eq, hμ_eq] at hcant
  have hsub_cnt : ((Ω.filter (fun U => 0 ≤ Z U)).card : ℝ) ≤
      (nonnegSubsetCountOn Finset.univ k x : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.powersetCard_mono (Finset.subset_univ V')))
  have hvar_nn : 0 ≤ ((k : ℝ) * ((n : ℝ) - 1 - k) * ((n : ℝ) - 1 - n * q ^ 2)) /
      (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) := by
    rw [← hvar_eq]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hden_pos : 0 < ((k : ℝ) * q / ((n : ℝ) - 1)) ^ 2 +
      ((k : ℝ) * ((n : ℝ) - 1 - k) * ((n : ℝ) - 1 - n * q ^ 2)) /
        (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) := by
    have : 0 < ((k : ℝ) * q / ((n : ℝ) - 1)) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    linarith
  have hratio : (k : ℝ) / ((n : ℝ) - k) ≤
      ((k : ℝ) * q / ((n : ℝ) - 1)) ^ 2 /
        (((k : ℝ) * q / ((n : ℝ) - 1)) ^ 2 +
         ((k : ℝ) * ((n : ℝ) - 1 - k) * ((n : ℝ) - 1 - n * q ^ 2)) /
           (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2))) := by
    have hnk_pos : 0 < (n : ℝ) - k := by linarith
    rw [div_le_div_iff₀ hnk_pos hden_pos]
    set s : ℝ := (k : ℝ) - 2
    set d : ℝ := (n : ℝ) - 10 * (k : ℝ)
    have hs : 0 ≤ s := by linarith
    have hd : 0 ≤ d := by linarith
    have hk_eq : (k : ℝ) = s + 2 := by ring
    have hn_eq : (n : ℝ) = 10 * (s + 2) + d := by ring
    have hpoly : 9 * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2) + (n : ℝ) * ((n : ℝ) - 1 - k)) -
        17 * ((n : ℝ) - 1) * ((n : ℝ) - 1 - k) =
        d ^ 2 + 10 * d * s + 27 * d + 89 * s + 161 := by
      rw [hn_eq, hk_eq]; ring
    have hpoly_pos : 0 < 9 * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2) + (n : ℝ) * ((n : ℝ) - 1 - k)) -
        17 * ((n : ℝ) - 1) * ((n : ℝ) - 1 - k) := by
      rw [hpoly]; positivity
    have hD_pos : 0 < ((n : ℝ) - 2 * k) * ((n : ℝ) - 2) + (n : ℝ) * ((n : ℝ) - 1 - k) := by
      have : 0 < (n : ℝ) - 2 * k := by linarith
      have : 0 < (n : ℝ) - 2 := by linarith
      have : 0 < (n : ℝ) - 1 - k := by linarith
      positivity
    have hq2 : (9 / 17 : ℝ) < q ^ 2 := by
      have h1 : (73 / 100 : ℝ) ^ 2 ≤ q ^ 2 := by nlinarith
      linarith
    have hq_ineq : ((n : ℝ) - 1) * ((n : ℝ) - 1 - k) ≤
        q ^ 2 * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2) + (n : ℝ) * ((n : ℝ) - 1 - k)) := by
      have hmul := mul_lt_mul_of_pos_right hq2 hD_pos
      linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hfac_pos : (0 : ℝ) < (k : ℝ) ^ 2 / (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) := by positivity
    have hrew : ((k : ℝ) * q / ((n : ℝ) - 1)) ^ 2 * ((n : ℝ) - k) -
        (k : ℝ) * (((k : ℝ) * q / ((n : ℝ) - 1)) ^ 2 +
          ((k : ℝ) * ((n : ℝ) - 1 - k) * ((n : ℝ) - 1 - n * q ^ 2)) /
            (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2))) =
        ((k : ℝ) ^ 2 / (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2))) *
          (q ^ 2 * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2) + (n : ℝ) * ((n : ℝ) - 1 - k)) -
           ((n : ℝ) - 1) * ((n : ℝ) - 1 - k)) := by
      have h1ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
      have h2ne : (n : ℝ) - 2 ≠ 0 := ne_of_gt hn2_pos
      field_simp [h1ne, h2ne]; ring
    linarith [mul_nonneg (le_of_lt hfac_pos) (show 0 ≤ q ^ 2 * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2) +
      (n : ℝ) * ((n : ℝ) - 1 - k)) - ((n : ℝ) - 1) * ((n : ℝ) - 1 - k) by linarith)]
  have hreal_bd : (Nat.choose (n - 1) (k - 1) : ℝ) ≤ (nonnegSubsetCountOn Finset.univ k x : ℝ) := by
    have hstep := choose_pred_mul_eq (n := n) (k := k) (by omega) (by omega)
    have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by linarith
    have hch_eq : (Nat.choose (n - 1) (k - 1) : ℝ) =
        ((k : ℝ) / ((n : ℝ) - k)) * (Nat.choose (n - 1) k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hnk_pos)]; linarith
    have hcomb : (k : ℝ) / ((n : ℝ) - k) ≤ ((Ω.filter (fun U => 0 ≤ Z U)).card : ℝ) / (Ω.card : ℝ) :=
      le_trans hratio hcant
    rw [hΩcard] at hcomb
    rw [hch_eq]
    have hmul : ((k : ℝ) / ((n : ℝ) - k)) * (Nat.choose (n - 1) k : ℝ) ≤
        ((Ω.filter (fun U => 0 ≤ Z U)).card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hcomb (le_of_lt hCpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hCpos)] at this
    exact le_trans hmul hsub_cnt
  exact_mod_cast hreal_bd

/-- **Case 5.2 (Small Negative Outlier):** For `k ≥ 2`, `n ≥ 10k`, if `-5/9 ≤ x_i ≤ 5/9` for all `i`,
then `C(n - 1, k - 1) ≤ nonnegSubsetCountOn univ k x`. -/
theorem mms_of_small_extremes {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (x : Fin n → ℝ) (hsum0 : ∑ i, x i = 0) (hsq1 : ∑ i, (x i) ^ 2 = 1)
    (habs : ∀ i, -(5 / 9 : ℝ) ≤ x i ∧ x i ≤ 5 / 9) :
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k x := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hS4_le : ∑ i : Fin n, (x i) ^ 4 ≤ 25 / 81 := by
    calc ∑ i : Fin n, (x i) ^ 4
        = ∑ i : Fin n, (x i) ^ 2 * (x i) ^ 2 := Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ ∑ i : Fin n, (25 / 81 : ℝ) * (x i) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have h1 := habs i
            have hsq : (x i) ^ 2 ≤ 25 / 81 := by nlinarith
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = 25 / 81 := by rw [← Finset.mul_sum, hsq1, mul_one]
  let Ω := (Finset.univ : Finset (Fin n)).powersetCard k
  let Z : Finset (Fin n) → ℝ := fun S => ∑ i ∈ S, x i
  have hZ1 : ∑ S ∈ Ω, Z S = 0 := by
    rw [subsetSum_moment_1 Finset.univ k (by rw [hcard]; omega) x, hsum0, mul_zero]
  have hZ2 : ∑ S ∈ Ω, (Z S) ^ 2 = (Nat.choose n k : ℝ) * m2Coeff n k := by
    have := subsetSum_moment_2_zero_sum Finset.univ k (by rw [hcard]; omega) x hsum0
    rw [hcard, hsq1, mul_one] at this; exact this
  have hZ4 : ∑ S ∈ Ω, (Z S) ^ 4 =
      (Nat.choose n k : ℝ) * (c4Coeff n k * (∑ i, (x i) ^ 4) + c22Coeff n k) := by
    have := subsetSum_moment_4_zero_sum Finset.univ k (by rw [hcard]; omega) x hsum0
    rw [hcard, hsq1, one_pow, mul_one] at this; exact this
  have hCpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hm2_pos : 0 < m2Coeff n k := by
    unfold m2Coeff
    have : (0 : ℝ) < (n : ℝ) - k := by linarith
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hZ2_pos : 0 < ∑ S ∈ Ω, (Z S) ^ 2 := by rw [hZ2]; positivity
  have hq := quartic_nonneg_bound Ω Z hZ1 hZ2_pos
  have hc4_pos : 0 < c4Coeff n k := by
    unfold c4Coeff
    have hquad : 0 < (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 := by
      have : (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 =
          (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by ring
      nlinarith
    have : (0 : ℝ) < (n : ℝ) - k := by linarith
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    positivity
  have hZ4_le : ∑ S ∈ Ω, (Z S) ^ 4 ≤
      (Nat.choose n k : ℝ) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k) := by
    rw [hZ4]
    have hmul := mul_le_mul_of_nonneg_left hS4_le (le_of_lt hc4_pos)
    have hadd : c4Coeff n k * (∑ i, (x i) ^ 4) + c22Coeff n k ≤
        (25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k := by linarith
    exact mul_le_mul_of_nonneg_left hadd (le_of_lt hCpos)
  have hZ4_pos : 0 < ∑ S ∈ Ω, (Z S) ^ 4 := by
    have hhex : ∃ S ∈ Ω, Z S ≠ 0 := by
      by_contra h; push Not at h
      have : ∑ S ∈ Ω, (Z S) ^ 2 = 0 := Finset.sum_eq_zero (fun S hS => by simp [h S hS])
      linarith
    rcases hhex with ⟨S0, hS0, hne⟩
    have : 0 < (Z S0) ^ 4 := by have := sq_pos_of_ne_zero hne; nlinarith
    exact lt_of_lt_of_le this
      (Finset.single_le_sum (f := fun S => (Z S) ^ 4) (fun _ _ => by positivity) hS0)
  have hden_pos : 0 < (25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k := by
    exact pos_of_mul_pos_right (lt_of_lt_of_le hZ4_pos hZ4_le) (le_of_lt hCpos)
  have hcert := case52_poly_cert hk hn
  have hreal_bd : (Nat.choose (n - 1) (k - 1) : ℝ) ≤ (nonnegSubsetCountOn Finset.univ k x : ℝ) := by
    have hstep := nat_choose_step_real (by omega : 1 ≤ n) (by omega : 1 ≤ k)
    have hch_eq : (Nat.choose (n - 1) (k - 1) : ℝ) = ((k : ℝ) / n) * (Nat.choose n k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hn_pos)]; linarith
    have hstep1 : (Nat.choose (n - 1) (k - 1) : ℝ) ≤
        (45 / 97 : ℝ) * (∑ S ∈ Ω, (Z S) ^ 2) ^ 2 /
          ((Nat.choose n k : ℝ) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k)) := by
      rw [hch_eq, hZ2, le_div_iff₀ (mul_pos hCpos hden_pos)]
      have hrew : (k : ℝ) / (n : ℝ) * (Nat.choose n k : ℝ) *
          ((Nat.choose n k : ℝ) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k)) =
          (Nat.choose n k : ℝ) ^ 2 *
            (((k : ℝ) / n) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k)) := by ring
      have hrew2 : (45 / 97 : ℝ) * ((Nat.choose n k : ℝ) * m2Coeff n k) ^ 2 =
          (Nat.choose n k : ℝ) ^ 2 * ((45 / 97 : ℝ) * (m2Coeff n k) ^ 2) := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_left hcert (sq_nonneg _)
    calc (Nat.choose (n - 1) (k - 1) : ℝ)
        ≤ (45 / 97 : ℝ) * (∑ S ∈ Ω, (Z S) ^ 2) ^ 2 /
            ((Nat.choose n k : ℝ) * ((25 / 81 : ℝ) * c4Coeff n k + c22Coeff n k)) := hstep1
      _ ≤ (45 / 97 : ℝ) * (∑ S ∈ Ω, (Z S) ^ 2) ^ 2 / (∑ S ∈ Ω, (Z S) ^ 4) :=
            div_le_div_of_nonneg_left (by positivity) hZ4_pos hZ4_le
      _ ≤ ((Ω.filter (fun S => 0 ≤ Z S)).card : ℝ) := hq
      _ = (nonnegSubsetCountOn Finset.univ k x : ℝ) := rfl
  exact_mod_cast hreal_bd

/-- Shared engine for Cases 5.3 & 5.4. -/
lemma mms_of_skew_quartic {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (x : Fin n → ℝ) (hsum0 : ∑ i, x i = 0) (hsq1 : ∑ i, (x i) ^ 2 = 1)
    {qlo qhi q a lam M : ℝ}
    (ha : a < 2) (hlam : 0 < lam) (hM : 0 < M)
    (hP : ∀ t : ℝ, P_quartic a t ≤ if 0 ≤ t then M else 0)
    (hqlo_pos : 0 < qlo) (hqlo : qlo ≤ q) (hqhi : q ≤ qhi)
    (hbounds : ∀ i, -q ≤ x i ∧ x i ≤ 5 / 9)
    (hmin : ∃ i_min, x i_min = -q)
    (hr_lb : qhi - 5 / 9 ≤ (2 - a) * c3Coeff n k / (lam * c4Coeff n k))
    (h4qlo : (2 - a) * c3Coeff n k / (lam * c4Coeff n k) ≤ 4 * qlo)
    (hBdd : 0 ≤ 12 * qlo ^ 2 - 6 * ((2 - a) * c3Coeff n k / (lam * c4Coeff n k)) * qlo -
        2 * (5 / 9 : ℝ) * (5 / 9 + (2 - a) * c3Coeff n k / (lam * c4Coeff n k)))
    (hBlo : M * ((k : ℝ) / n) ≤ (2 * a - 1) * m2Coeff n k * lam ^ 2 -
        lam ^ 4 * (c4Coeff n k *
          envelopeB (5 / 9) qlo ((2 - a) * c3Coeff n k / (lam * c4Coeff n k)) + c22Coeff n k))
    (hBhi : M * ((k : ℝ) / n) ≤ (2 * a - 1) * m2Coeff n k * lam ^ 2 -
        lam ^ 4 * (c4Coeff n k *
          envelopeB (5 / 9) qhi ((2 - a) * c3Coeff n k / (lam * c4Coeff n k)) + c22Coeff n k)) :
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k x := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hc3_pos : 0 < c3Coeff n k := by
    unfold c3Coeff
    have : (0 : ℝ) < (n : ℝ) - k := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 * k := by linarith
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    positivity
  have hc4_pos : 0 < c4Coeff n k := by
    unfold c4Coeff
    have hquad : 0 < (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 := by
      have : (n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2 =
          (n : ℝ) * ((n : ℝ) - 6 * k) + n + 6 * (k : ℝ) ^ 2 := by ring
      nlinarith
    have : (0 : ℝ) < (n : ℝ) - k := by linarith
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    positivity
  set r : ℝ := (2 - a) * c3Coeff n k / (lam * c4Coeff n k)
  have hr_pos : 0 < r := by
    have : 0 < 2 - a := by linarith
    positivity
  have henv : (∑ i, (x i) ^ 4) + r * (∑ i, (x i) ^ 3) ≤ envelopeB (5 / 9) q r :=
    asymmetric_moment_envelope x (by norm_num) (by linarith) (le_of_lt hr_pos)
      (by linarith) hsq1 hbounds hmin
  have hconv := envelopeB_le_max_endpoints (p0 := 5 / 9) hqlo hqhi h4qlo hBdd
  have hB_le : (∑ i, (x i) ^ 4) + r * (∑ i, (x i) ^ 3) ≤
      max (envelopeB (5 / 9) qlo r) (envelopeB (5 / 9) qhi r) :=
    le_trans henv hconv
  let Ω := (Finset.univ : Finset (Fin n)).powersetCard k
  let Z : Finset (Fin n) → ℝ := fun S => ∑ i ∈ S, x i
  have hZ1 : ∑ S ∈ Ω, Z S = 0 := by
    rw [subsetSum_moment_1 Finset.univ k (by rw [hcard]; omega) x, hsum0, mul_zero]
  have hZ2 : ∑ S ∈ Ω, (Z S) ^ 2 = (Nat.choose n k : ℝ) * m2Coeff n k := by
    have := subsetSum_moment_2_zero_sum Finset.univ k (by rw [hcard]; omega) x hsum0
    rw [hcard, hsq1, mul_one] at this; exact this
  have hZ3 : ∑ S ∈ Ω, (Z S) ^ 3 = (Nat.choose n k : ℝ) * c3Coeff n k * (∑ i, (x i) ^ 3) := by
    have := subsetSum_moment_3_zero_sum Finset.univ k (by rw [hcard]; omega) x hsum0
    rw [hcard] at this; exact this
  have hZ4 : ∑ S ∈ Ω, (Z S) ^ 4 =
      (Nat.choose n k : ℝ) * (c4Coeff n k * (∑ i, (x i) ^ 4) + c22Coeff n k) := by
    have := subsetSum_moment_4_zero_sum Finset.univ k (by rw [hcard]; omega) x hsum0
    rw [hcard, hsq1, one_pow, mul_one] at this; exact this
  have hsk := skew_quartic_nonneg_bound Ω Z hlam hP hZ1
  rw [hZ2, hZ3, hZ4] at hsk
  have hmul_r : lam * (c4Coeff n k * r) = (2 - a) * c3Coeff n k := by
    simp only [r]
    have hne : lam * c4Coeff n k ≠ 0 := ne_of_gt (mul_pos hlam hc4_pos)
    calc lam * (c4Coeff n k * ((2 - a) * c3Coeff n k / (lam * c4Coeff n k)))
        = (lam * c4Coeff n k) * ((2 - a) * c3Coeff n k / (lam * c4Coeff n k)) := by ring
      _ = (2 - a) * c3Coeff n k := mul_div_cancel₀ _ hne
  have hrew : (2 * a - 1) * lam ^ 2 * ((Nat.choose n k : ℝ) * m2Coeff n k) +
      (a - 2) * lam ^ 3 * ((Nat.choose n k : ℝ) * c3Coeff n k * (∑ i, (x i) ^ 3)) -
      lam ^ 4 * ((Nat.choose n k : ℝ) * (c4Coeff n k * (∑ i, (x i) ^ 4) + c22Coeff n k)) =
      (Nat.choose n k : ℝ) * ((2 * a - 1) * m2Coeff n k * lam ^ 2 -
        lam ^ 4 * (c4Coeff n k * ((∑ i, (x i) ^ 4) + r * (∑ i, (x i) ^ 3)) + c22Coeff n k)) := by
    calc _ = (Nat.choose n k : ℝ) * ((2 * a - 1) * m2Coeff n k * lam ^ 2 -
              lam ^ 4 * (c4Coeff n k * (∑ i, (x i) ^ 4) + c22Coeff n k)) -
              (Nat.choose n k : ℝ) * lam ^ 3 * (∑ i, (x i) ^ 3) * ((2 - a) * c3Coeff n k) := by ring
      _ = (Nat.choose n k : ℝ) * ((2 * a - 1) * m2Coeff n k * lam ^ 2 -
              lam ^ 4 * (c4Coeff n k * (∑ i, (x i) ^ 4) + c22Coeff n k)) -
              (Nat.choose n k : ℝ) * lam ^ 3 * (∑ i, (x i) ^ 3) * (lam * (c4Coeff n k * r)) := by
            rw [← hmul_r]
      _ = _ := by ring
  rw [hrew] at hsk
  have hBmax_bd : M * ((k : ℝ) / n) ≤ (2 * a - 1) * m2Coeff n k * lam ^ 2 -
      lam ^ 4 * (c4Coeff n k *
        max (envelopeB (5 / 9) qlo r) (envelopeB (5 / 9) qhi r) + c22Coeff n k) := by
    rcases le_total (envelopeB (5 / 9) qlo r) (envelopeB (5 / 9) qhi r) with hle | hle
    · rw [max_eq_right hle]; exact hBhi
    · rw [max_eq_left hle]; exact hBlo
  have hinner : M * ((k : ℝ) / n) ≤ (2 * a - 1) * m2Coeff n k * lam ^ 2 -
      lam ^ 4 * (c4Coeff n k * ((∑ i, (x i) ^ 4) + r * (∑ i, (x i) ^ 3)) + c22Coeff n k) := by
    have hlam4c4 : 0 ≤ lam ^ 4 * c4Coeff n k := by positivity
    have hmul := mul_le_mul_of_nonneg_left hB_le hlam4c4
    linarith
  have hCnn : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
  have hstep := nat_choose_step_real (by omega : 1 ≤ n) (by omega : 1 ≤ k)
  have hch_eq : (Nat.choose (n - 1) (k - 1) : ℝ) = ((k : ℝ) / n) * (Nat.choose n k : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hn_pos)]; linarith
  have hM_mul : M * (Nat.choose (n - 1) (k - 1) : ℝ) ≤
      M * (nonnegSubsetCountOn Finset.univ k x : ℝ) := by
    have h1 : (Nat.choose n k : ℝ) * (M * ((k : ℝ) / n)) ≤
        M * (nonnegSubsetCountOn Finset.univ k x : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hinner hCnn) hsk
    rw [hch_eq]; linarith
  have hreal_bd : (Nat.choose (n - 1) (k - 1) : ℝ) ≤ (nonnegSubsetCountOn Finset.univ k x : ℝ) :=
    le_of_mul_le_mul_left hM_mul hM
  exact_mod_cast hreal_bd

/-- **Case 5.3 (`5 / 9 ≤ q ≤ 16 / 25`):** Skew quartic `P_{173/100}` on `10k ≤ n ≤ 11k - 1`. -/
theorem mms_of_skew_quartic_I {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    (x : Fin n → ℝ) (hsum0 : ∑ i, x i = 0) (hsq1 : ∑ i, (x i) ^ 2 = 1)
    {q : ℝ} (hqlo : (5 / 9 : ℝ) ≤ q) (hqhi : q ≤ 16 / 25)
    (hbounds : ∀ i, -q ≤ x i ∧ x i ≤ 5 / 9) (hmin : ∃ i_min, x i_min = -q) :
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k x :=
  mms_of_skew_quartic hk hn1 x hsum0 hsq1 (qlo := 5 / 9) (qhi := 16 / 25)
    (a := 173 / 100) (lam := 42 / 25) (M := 1543 / 500)
    (by norm_num) (by norm_num) (by norm_num) quartic_indicator_P173
    (by norm_num) hqlo hqhi hbounds hmin
    (c53_r_lb_cert hk hn1 hn2) (c53_4qlo_cert hk hn1 hn2) (c53_Bdd_cert hk hn1 hn2)
    (c53_Blo_cert hk hn1 hn2) (c53_Bhi_cert hk hn1 hn2)

/-- **Case 5.4 (`16 / 25 ≤ q ≤ 73 / 100`):** Skew quartic `P_{8/5}` on `10k ≤ n ≤ 11k - 1`. -/
theorem mms_of_skew_quartic_II {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    (x : Fin n → ℝ) (hsum0 : ∑ i, x i = 0) (hsq1 : ∑ i, (x i) ^ 2 = 1)
    {q : ℝ} (hqlo : (16 / 25 : ℝ) ≤ q) (hqhi : q ≤ 73 / 100)
    (hbounds : ∀ i, -q ≤ x i ∧ x i ≤ 5 / 9) (hmin : ∃ i_min, x i_min = -q) :
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k x :=
  mms_of_skew_quartic hk hn1 x hsum0 hsq1 (qlo := 16 / 25) (qhi := 73 / 100)
    (a := 8 / 5) (lam := 8 / 5) (M := 2431 / 1000)
    (by norm_num) (by norm_num) (by norm_num) quartic_indicator_P85
    (by norm_num) hqlo hqhi hbounds hmin
    (c54_r_lb_cert hk hn1 hn2) (c54_4qlo_cert hk hn1 hn2) (c54_Bdd_cert hk hn1 hn2)
    (c54_Blo_cert hk hn1 hn2) (c54_Bhi_cert hk hn1 hn2)

/-- **Lemma 5 (Reduction to Heavy Positive Outlier):**
For `k ≥ 2`, `10k ≤ n ≤ 11k - 1`, `∑ x_i = 0`, `∑ x_i^2 = 1`:
if `∀ i, x i ≤ 5 / 9`, then `C(n - 1, k - 1) ≤ nonnegSubsetCountOn univ k x`. -/
theorem mms_of_small_max {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    (x : Fin n → ℝ) (hsum0 : ∑ i, x i = 0) (hsq1 : ∑ i, (x i) ^ 2 = 1)
    (hmax : ∀ i, x i ≤ 5 / 9) :
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ x hne
  set q : ℝ := -x i_min
  have hbounds : ∀ i, -q ≤ x i ∧ x i ≤ 5 / 9 := fun i =>
    ⟨by have := hi_min i (Finset.mem_univ i); simp only [q]; linarith, hmax i⟩
  have hmin_ex : ∃ j, x j = -q := ⟨i_min, by simp only [q]; ring⟩
  by_cases h1 : (73 / 100 : ℝ) ≤ q
  · exact mms_of_large_neg hk hn1 x hsum0 hsq1 h1 hmin_ex
  · by_cases h2 : q ≤ 5 / 9
    · apply mms_of_small_extremes hk hn1 x hsum0 hsq1
      intro i
      have hb := hbounds i
      exact ⟨by linarith, hb.2⟩
    · by_cases h3 : q ≤ 16 / 25
      · exact mms_of_skew_quartic_I hk hn1 hn2 x hsum0 hsq1 (by linarith) h3 hbounds hmin_ex
      · exact mms_of_skew_quartic_II hk hn1 hn2 x hsum0 hsq1 (by linarith) (by linarith) hbounds hmin_ex

/-- **Heavy-Positive Energy Dichotomy:**
For `k ≥ 2`, `10k ≤ n ≤ 11k - 1`, `∑ x_i = 0`, `∑ x_i^2 = 1`:
either MMS already holds, or there exists `i0 : Fin n` and rescaled `y : Fin n → ℝ` with the same
non-negative `k`-subset count such that `y i0 = 1`, `∑_{i ≠ i0} y_i = -1`,
and `∑_{i ≠ i0} y_i^2 ≤ 56 / 25`. -/
theorem heavy_positive_or_mms {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    (x : Fin n → ℝ) (hsum0 : ∑ i, x i = 0) (hsq1 : ∑ i, (x i) ^ 2 = 1) :
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k x ∨
    ∃ (i0 : Fin n) (y : Fin n → ℝ),
      nonnegSubsetCountOn Finset.univ k y = nonnegSubsetCountOn Finset.univ k x ∧
      y i0 = 1 ∧
      ∑ i ∈ Finset.univ.erase i0, y i = -1 ∧
      ∑ i ∈ Finset.univ.erase i0, (y i) ^ 2 ≤ 56 / 25 := by
  by_cases hsmall : ∀ i, x i ≤ 5 / 9
  · exact Or.inl (mms_of_small_max hk hn1 hn2 x hsum0 hsq1 hsmall)
  · right
    push Not at hsmall
    rcases hsmall with ⟨i0, hi0⟩
    have hp : 0 < x i0 := by linarith
    let y : Fin n → ℝ := fun i => (1 / x i0) * x i
    refine ⟨i0, y, nonnegSubsetCountOn_scale Finset.univ k x (one_div_pos.mpr hp), ?_, ?_, ?_⟩
    · simp only [y]; field_simp [ne_of_gt hp]
    · have hy_sum : ∑ i : Fin n, y i = 0 := by
        simp only [y, ← Finset.mul_sum, hsum0, mul_zero]
      have hadd := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i0)
      have hy0 : y i0 = 1 := by simp only [y]; field_simp [ne_of_gt hp]
      linarith
    · have hadd := Finset.add_sum_erase Finset.univ (fun i => (x i) ^ 2) (Finset.mem_univ i0)
      have hVsq_x : ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 = 1 - (x i0) ^ 2 := by linarith
      have hVsq_y : ∑ i ∈ Finset.univ.erase i0, (y i) ^ 2 =
          (1 - (x i0) ^ 2) / (x i0) ^ 2 := by
        have hrew : ∑ i ∈ Finset.univ.erase i0, (y i) ^ 2 =
            (1 / x i0) ^ 2 * ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 := by
          simp only [y, mul_pow, ← Finset.mul_sum]
        rw [hrew, hVsq_x]
        field_simp [ne_of_gt hp]
      rw [hVsq_y, div_le_iff₀ (sq_pos_of_pos hp)]
      have hsq : (25 / 81 : ℝ) < (x i0) ^ 2 := by nlinarith
      nlinarith

end MMS10k
