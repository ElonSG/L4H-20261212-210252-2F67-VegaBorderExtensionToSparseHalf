import Mathlib

theorem crossed_bipartite_product_bound (x y x' y' : ℚ)
    (hx : x' ≤ x) (hy : y' ≤ y) :
    8 * (x * y' + x' * y) ≤ (x + y + x' + y') ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy), sq_nonneg (x + x' - (y + y'))]

theorem bipartite_product_bound (x y x' y' : ℚ) :
    8 * (x * y' + x' * y) ≤ (x + y + x' + y') ^ 2 + (x + y' - (x' + y)) ^ 2 := by
  nlinarith only [sq_nonneg (x - y'), sq_nonneg (x' - y)]

theorem induced_scaled_budget {e E c m b : ℚ}
    (hc : 0 < c) (hm : 0 ≤ m) (hmc : m ≤ c) (hb : 0 ≤ b)
    (scaled : e * c^2 ≤ E * m^2) (edges : 8 * E ≤ c^2 + b) :
    8 * e ≤ m^2 + b := by
  have square : m^2 ≤ c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmc) (add_nonneg hm hc.le)]
  have hpositive : 0 < c^2 := by positivity
  apply le_of_mul_le_mul_right _ hpositive
  calc
    (8 * e) * c^2 = 8 * (e * c^2) := by ring
    _ ≤ 8 * (E * m^2) := mul_le_mul_of_nonneg_left scaled (by norm_num)
    _ ≤ (c^2 + b) * m^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right edges (sq_nonneg m)]
    _ ≤ (m^2 + b) * c^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left square hb]

theorem vega_ordered_final_budget {n m c s b : ℚ}
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hb : n / 10 ≤ b) (hs : s ≤ n / 15)
    (hmHalf : m ≤ n / 2 - b) (hc : c = 2 * n / 3 - 2 * b - s) :
    (m^2 ≤ (2 * n / 5)^2) ∧ (c ≤ m → (2 * m - c)^2 ≤ (2 * n / 5)^2) := by
  constructor
  · have h : m ≤ 2 * n / 5 := by linarith only [hmHalf, hb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 2 * n / 5 + m)]
  · intro hcm
    have h : 2 * m - c ≤ 2 * n / 5 := by linarith only [hmHalf, hc, hs]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 2 * n / 5 + (2 * m - c))]

theorem vega_unordered_final_budget {n m c s b : ℚ}
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hs0 : 0 ≤ s)
    (hb : 5 * n / 48 ≤ b) (hs : s ≤ n / 18)
    (hmHalf : m ≤ n / 2 - b) (hc : c = 2 * n / 3 - 2 * b - s) :
    (m^2 + s^2 ≤ (2 * n / 5)^2) ∧ (c ≤ m → (2 * m - c)^2 + s^2 ≤ (2 * n / 5)^2) := by
  have slackSq : s^2 ≤ (n / 18)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ n / 18 + s)]
  constructor
  · have h : m ≤ 19 * n / 48 := by linarith only [hmHalf, hb]
    have hmSq : m^2 ≤ (19 * n / 48)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 19 * n / 48 + m)]
    nlinarith only [hmSq, slackSq, sq_nonneg n]
  · intro hcm
    have h : 2 * m - c ≤ 7 * n / 18 := by linarith only [hmHalf, hc, hs]
    have hmcSq : (2 * m - c)^2 ≤ (7 * n / 18)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 7 * n / 18 + (2 * m - c))]
    nlinarith only [hmcSq, slackSq, sq_nonneg n]

theorem vega_pair_budget {x y x' y' ax ay s b : ℚ}
    (dl : -s ≤ x + y' - (x' + y)) (du : x + y' - (x' + y) ≤ s)
    (order : (x' ≤ x ∧ y' ≤ y ∧ b = 0) ∨ b = s^2) :
    8 * ((x + ay) * (y' + ax) + (x' + ay) * (y + ax)) ≤
      (x + y + x' + y' + 2 * (ax + ay))^2 + b := by
  rcases order with ⟨hx, hy, rfl⟩ | rfl
  · have h := crossed_bipartite_product_bound (x + ay) (y + ax) (x' + ay) (y' + ax)
        (add_le_add_left hx ay) (add_le_add_left hy ax)
    nlinarith only [h]
  · have h := bipartite_product_bound (x + ay) (y + ax) (x' + ay) (y' + ax)
    have sq := mul_nonneg (sub_nonneg.mpr du) (by linarith only [dl] : 0 ≤ s + (x + y' - (x' + y)))
    nlinarith only [h, sq]
