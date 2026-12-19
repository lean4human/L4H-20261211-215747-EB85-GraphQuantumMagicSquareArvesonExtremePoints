import Mathlib
import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let : DecidableRel (⊥ : SimpleGraph (Fin 2)).Adj := inferInstance
  have key := h 2 ⊥ inferInstance 1 (by omega)
    (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
  dsimp only at key
  have hR : ∀ (β : Fin 2 → Fin 2 → Fin 1 → ℂ),
      (∀ i j, ∃ v : Fin 1 → ℂ, Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℂ) v = β i j) →
      (∀ i, ∑ k, β i k = 0) →
      (∀ j, ∑ k, β k j = 0) →
      (∀ i j, ∑ k ∈ Finset.univ.filter (fun k => (⊥ : SimpleGraph (Fin 2)).Adj k j), β i k =
        ∑ k ∈ Finset.univ.filter (fun k => (⊥ : SimpleGraph (Fin 2)).Adj k i), β k j) →
      ∀ i j, β i j = 0 := by
    apply key.mp
    intro hm
    exfalso
    have hrow := hm.2.2.1 0
    have := congrFun (congrFun hrow 0) 0
    simp [Fin.sum_univ_two, Matrix.one_apply] at this
  have hzero := hR (fun i j (_ : Fin 1) => if i = j then (1 : ℂ) else -1)
    (fun i j => ⟨fun (_ : Fin 1) => if i = j then (1 : ℂ) else -1, by
      funext a; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.fin_one_eq_zero a]⟩)
    (fun i => by fin_cases i <;> (funext a; fin_cases a) <;> simp [Fin.sum_univ_two])
    (fun j => by fin_cases j <;> (funext a; fin_cases a) <;> simp [Fin.sum_univ_two])
    (fun i j => by simp)
  have := congrFun (hzero 0 0) 0
  simp at this
