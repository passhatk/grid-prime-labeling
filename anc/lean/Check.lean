import GridPrimeLabeling

/-!
# Statement guard and axiom audit

`GridPrimeLabeling.lean` declares

    theorem OMA.solution : type_of% @OMA.S_grid_prime_labeling.main := ...

so the type of `OMA.solution` is, by construction, the type of the theorem `main` that is
stated (with a placeholder proof) in `OMAStatements/S_grid_prime_labeling.lean`.

This file checks three things.

1. With every name resolved from the root namespace, `OMA.solution` has the type of the
   stated theorem. (This excludes the possibility that the proof file shadows the statement
   by a declaration of its own.)
2. `OMA.solution` proves the statement written out in full below, in which the adjacency
   relation `gridAdj` has been replaced by its definition. Thus the statement can be read
   here without reference to any other file of this project.
3. The axioms on which `OMA.solution` depends. The expected output of the last command is

       'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]

   These are the three standard axioms of Lean's classical logic. In particular the
   placeholder `sorry` of the statement file is not used (it would show up as `sorryAx`),
   and no compiler-trusting axiom (`Lean.ofReduceBool`, `Lean.trustCompiler`) occurs.
-/

example : type_of% @_root_.OMA.S_grid_prime_labeling.main := _root_.OMA.solution

example :
    ∀ m n : ℕ, ∃ f : Fin m × Fin n ≃ Fin (m * n),
      ∀ p q : Fin m × Fin n,
        ((p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = (q.2 : ℕ) ∨ (q.2 : ℕ) + 1 = (p.2 : ℕ))) ∨
          (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = (q.1 : ℕ) ∨ (q.1 : ℕ) + 1 = (p.1 : ℕ)))) →
        Nat.Coprime ((f p : ℕ) + 1) ((f q : ℕ) + 1) :=
  _root_.OMA.solution

#print axioms OMA.solution
