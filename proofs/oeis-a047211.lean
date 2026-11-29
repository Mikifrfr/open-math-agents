import OMAStatements.S_oeis_a047211

open OMA.S_oeis_a047211 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a047211.main) := by
  intro h
  have hp : (M 1).charpoly = X - C 1 := by
    rw [Matrix.charpoly, Matrix.det_eq_elem_of_subsingleton _ 0, Matrix.charmatrix_apply_eq]
    simp [M]
  exact absurd ((h 1 (by decide)).1 (hp.symm ▸ irreducible_X_sub_C 1)) (by decide)
