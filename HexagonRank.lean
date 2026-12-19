module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Six directions: a permutation of entries and the obstruction to two linear maps

The row and column labels are residues represented by 0 through 5.
All matrices use the field of rational numbers.
-/

@[expose] public section

namespace HexagonRank

open scoped Matrix

abbrev I := Fin 6
abbrev Mat := Matrix I I ℚ

def A : I → ℚ := ![0, 1, 2, 0, -1, -2]
def B : I → ℚ := ![0, 1, 0, 1, 1, 1]

def T : Mat := Matrix.vecMulVec A B
def M : Mat := Matrix.of fun t k => A k * B (k - t)

theorem T_apply (k s : I) : T k s = A k * B s := rfl
theorem M_apply (t k : I) : M t k = A k * B (k - t) := rfl

theorem residue : ∀ k t : I, (k - t).val = (k.val + 6 - t.val) % 6 := by
  decide

/-- Output coordinates (t,k) select input coordinates (k,k-t). -/
def reindex : Equiv.Perm (I × I) where
  toFun p := (p.2, p.2 - p.1)
  invFun p := (p.1 - p.2, p.1)
  left_inv := by
    rintro ⟨t, k⟩
    exact Prod.ext (sub_sub_cancel k t) rfl
  right_inv := by
    rintro ⟨k, s⟩
    exact Prod.ext rfl (sub_sub_cancel k s)

theorem entries_permuted (p : I × I) :
    M p.1 p.2 = T (reindex p).1 (reindex p).2 := rfl

theorem reverse_entries (p : I × I) :
    T p.1 p.2 = M (reindex.symm p).1 (reindex.symm p).2 := by
  rw [entries_permuted (reindex.symm p), Equiv.apply_symm_apply]

/-- The same permutation acts linearly and invertibly on the entire 36-entry space. -/
def transport : Mat ≃ₗ[ℚ] Mat where
  toFun X := Matrix.of fun t k => X k (k - t)
  invFun Y := Matrix.of fun k s => Y (k - s) k
  left_inv X := by
    ext k s
    change X k (k - (k - s)) = X k s
    rw [sub_sub_cancel]
  right_inv Y := by
    ext t k
    change Y (k - (k - t)) k = Y t k
    rw [sub_sub_cancel]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem transport_T : transport T = M := by
  ext t k
  exact (entries_permuted (t, k)).symm

theorem rank_T : T.rank = 1 := by
  refine Nat.le_antisymm (Matrix.rank_vecMulVec_le A B) ?_
  let i : Fin 1 → I := fun _ => 1
  have h : (T.submatrix i i).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    decide +kernel
  have hr := T.rank_submatrix_le i i
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hr
  exact hr

def rows : Fin 4 → I := ![0, 1, 2, 3]
def cols : Fin 4 → I := ![1, 2, 4, 5]

theorem minor_entries : M.submatrix rows cols =
    !![1, 0, -1, -2; 0, 2, -1, -2; 1, 0, 0, -2; 1, 2, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem minor_det : (M.submatrix rows cols).det = 8 := by
  rw [minor_entries, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  decide +kernel

theorem zero_columns (t : I) : M t 0 = 0 ∧ M t 3 = 0 := by
  constructor
  · change (0 : ℚ) * B (0 - t) = 0
    exact zero_mul _
  · change (0 : ℚ) * B (3 - t) = 0
    exact zero_mul _

theorem rank_M_lower : 4 ≤ M.rank := by
  have h : (M.submatrix rows cols).det ≠ 0 := by rw [minor_det]; norm_num
  have hr := M.rank_submatrix_le rows cols
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hr
  exact hr

theorem rank_M_upper : M.rank ≤ 4 := by
  let s : Finset I := {1, 2, 4, 5}
  have outside : ∀ k : I, k ∉ s → k = 0 ∨ k = 3 := by decide
  rw [← Matrix.rank_transpose M]
  refine (Mᵀ.rank_le_card_of_support_subset s ?_).trans (by decide)
  rw [Function.support_subset_iff']
  intro k hk
  rcases outside k hk with rfl | rfl
  · funext t
    exact (zero_columns t).1
  · funext t
    exact (zero_columns t).2

theorem rank_M : M.rank = 4 := Nat.le_antisymm rank_M_upper rank_M_lower

theorem two_maps_rank_le (L X R : Mat) : (L * X * Rᵀ).rank ≤ X.rank :=
  (Matrix.rank_mul_le_left (L * X) Rᵀ).trans (Matrix.rank_mul_le_right L X)

theorem no_two_maps : ¬ ∃ L R : Mat, M = L * T * Rᵀ := by
  rintro ⟨L, R, h⟩
  have hr := two_maps_rank_le L T R
  rw [← h, rank_M, rank_T] at hr
  exact (by decide : ¬ (4 : ℕ) ≤ 1) hr

theorem no_uniform_two_maps : ¬ ∃ L R : Mat, ∀ X : Mat, transport X = L * X * Rᵀ := by
  rintro ⟨L, R, h⟩
  exact no_two_maps ⟨L, R, transport_T.symm.trans (h T)⟩

theorem hexagon :
    (∀ p : I × I, M p.1 p.2 = T (reindex p).1 (reindex p).2) ∧
    T.rank = 1 ∧ (M.submatrix rows cols).det = 8 ∧
    (∀ t : I, M t 0 = 0 ∧ M t 3 = 0) ∧ M.rank = 4 ∧
    ¬ ∃ L R : Mat, M = L * T * Rᵀ :=
  ⟨entries_permuted, rank_T, minor_det, zero_columns, rank_M, no_two_maps⟩

end HexagonRank
