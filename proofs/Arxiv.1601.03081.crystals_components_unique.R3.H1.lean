import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R3

/-! Classify crystal components by the quotient of the squared sum by the shifted product. -/

open Arxiv.«1601.03081»

/-- The second quadratic root has product (X-1)^2 with Y. -/
private lemma other_root {X Y Q : ℤ} (hx : 2 ≤ X) (hxy : X ≤ Y)
    (eqn : (X+Y-1)^2 = Q*X*Y) :
    ∃ Z : ℤ, 1 ≤ Z ∧ Z < X ∧ Y*Z = (X-1)^2 ∧ Y+Z = (Q-2)*X+2 := by
  let Z := (Q-2)*X+2-Y
  have prod : Y*Z = (X-1)^2 := by dsimp [Z]; nlinarith only [eqn]
  have pos : 0 < Y*Z := by rw [prod]; exact sq_pos_of_pos (by omega)
  have hz : 0 < Z := pos_of_mul_pos_right pos (by omega)
  refine ⟨Z, by omega, ?_, prod, by dsimp [Z]; ring⟩
  by_contra! h
  nlinarith [mul_le_mul hxy h (by omega : 0 ≤ X) (by omega : 0 ≤ Y)]

private lemma crystal_small_quotient {X Y Q : ℤ} (hx : 2 ≤ X) (hxy : X ≤ Y)
    (hq : 0 ≤ Q) (small : Q ≤ 3) (eqn : (X+Y-1)^2 = Q*X*Y) :
    X = 3 ∧ Y = 4 := by
  obtain ⟨Z, hz, _, prod, sum⟩ := other_root hx hxy eqn
  have bound := mul_nonneg (show 0 ≤ 3-Q by omega) (mul_nonneg (by omega : 0 ≤ X) (by omega : 0 ≤ Y))
  have xsmall : X ≤ 3 := by
    by_contra! h
    nlinarith only [eqn, bound, sq_nonneg (X-Y), mul_nonneg (show 0 ≤ X-4 by omega) (show 0 ≤ Y-2 by omega), hxy, h]
  have ysmall : Y ≤ 5 := by nlinarith [mul_nonneg (show 0 ≤ 3-Q by omega) (show 0 ≤ X by omega)]
  interval_cases X <;> interval_cases Y <;> omega

private lemma large_quotient {X Y Q : ℤ} (hx : 2 ≤ X) (hxy : X ≤ Y)
    (hq : 5 ≤ Q) (hsmall : X ≤ Q) (eqn : (X+Y-1)^2 = Q*X*Y) :
    X = Q ∧ Y = (X-1)^2 := by
  obtain ⟨Z, hz, hzx, prod, sum⟩ := other_root hx hxy eqn
  have one : Z = 1 := by
    by_contra! h
    have yz := mul_nonneg (show 0 ≤ Z-2 by omega) (show 0 ≤ Y by omega)
    nlinarith only [prod, sum, yz, hzx, mul_nonneg (show 0 ≤ Q-X by omega) (show 0 ≤ X by omega),
      mul_nonneg (show 0 ≤ Q-5 by omega) (show 0 ≤ X by omega), hx]
  subst Z
  simp at prod
  refine ⟨?_, prod⟩
  have : X * (X-Q) = 0 := by nlinarith only [prod, sum]
  rcases mul_eq_zero.mp this with h | h <;> omega

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R3.H1 := by
  intro n a b h hab
  obtain ⟨odd, ha, hb, hn, q, eqn⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  obtain ⟨x, rfl⟩ := Nat.Odd.of_mul_left (hn ▸ odd)
  obtain ⟨y, rfl⟩ := Nat.Odd.of_mul_right (hn ▸ odd)
  let X : ℤ := x+1
  let Y : ℤ := y+1
  have hx : 2 ≤ X := by dsimp [X]; omega
  have hxy : X ≤ Y := by dsimp [X,Y]; omega
  have eqZ : (X+Y-1)^2 = (q:ℤ)*X*Y := by
    dsimp [X,Y]
    zify at eqn
    nlinarith only [eqn]
  by_cases small : q ≤ 3
  · have := crystal_small_quotient hx hxy (Nat.cast_nonneg q) (by exact_mod_cast small) eqZ
    dsimp [X,Y] at this
    exact Or.inl (by omega)
  by_cases four : q = 4
  · subst q
    obtain ⟨u, hu⟩ : ∃ u : ℕ, y = x+u := ⟨y-x, by omega⟩
    subst y
    dsimp [X,Y] at eqZ
    have sq : u^2 = 4*x+2*u+3 := by exact_mod_cast (show (u:ℤ)^2 = 4*x+2*u+3 by nlinarith only [eqZ])
    have oddU : u % 2 = 1 := by
      have := congrArg (· % 2) sq
      by_contra! he
      have heven : u % 2 = 0 := by omega
      simp [pow_two, Nat.add_mod, Nat.mul_mod, heven] at this
    obtain ⟨j, hj⟩ : ∃ j : ℕ, u = 2*j+3 := by
      refine ⟨(u-3)/2, ?_⟩
      have : 2 ≤ u := by by_contra! hu; interval_cases u <;> omega
      omega
    subst u
    exact Or.inr (Or.inr (Or.inl ⟨j, by nlinarith only [sq], by nlinarith only [sq]⟩))
  by_cases last : 2*q < 2*x+1
  · exact Or.inr (Or.inr (Or.inr ⟨q, by omega, last, by nlinarith only [eqn]⟩))
  have ⟨hX, hY⟩ := large_quotient hx hxy (Q := (q:ℤ)) (by omega) (by dsimp [X]; omega) eqZ
  dsimp [X,Y] at hX hY
  obtain ⟨d, hd⟩ : ∃ d : ℕ, x = d+3 := ⟨x-3, by omega⟩
  subst x
  push_cast at hY
  right; left
  refine ⟨d, by omega, ?_⟩
  exact_mod_cast (show 2*(y:ℤ)+1 = 2*(d:ℤ)^2+12*d+17 by nlinarith only [hY])
