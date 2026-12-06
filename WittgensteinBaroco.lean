/-
  Baroco, the reductio step, and Darapti, in core Lean 4.

  What is proved, and what is not, is said in the README.
  No Mathlib. No sorry.
-/

/-! ### 1. Baroco, constructively

  All M are P; some S are not P; therefore some S are not M.
  The witness is the same object. If it were M, it would be P.
-/

/-- Baroco (direct): from `∀ x, M x → P x` and `∃ x, S x ∧ ¬ P x`,
derive `∃ x, S x ∧ ¬ M x`. -/
theorem baroco {α : Type} (M P S : α → Prop)
    (hMP : ∀ x, M x → P x) (hSO : ∃ x, S x ∧ ¬ P x) :
    ∃ x, S x ∧ ¬ M x :=
  match hSO with
  | ⟨x, hs, hnp⟩ => ⟨x, hs, fun hm => hnp (hMP x hm)⟩

#print axioms baroco

/-! ### 2. Aristotle's reductio step, and excluded middle

  The step from "it is not the case that some S is not M"
  to "all S are M" is what the reductio uses to turn the
  contradictory of the conclusion into a universal premise.
  Call that step `ReductioStep`. It is equivalent to excluded
  middle, and to double-negation elimination.
-/

def ReductioStep : Prop :=
  ∀ (α : Type) (S M : α → Prop),
    ¬ (∃ x, S x ∧ ¬ M x) → ∀ x, S x → M x

/-- From the reductio step one gets double-negation elimination. No axioms. -/
theorem reductio_step_imp_dne
    (h : ReductioStep) : ∀ p : Prop, ¬¬ p → p :=
  fun p nnp =>
    h Unit (fun _ => True) (fun _ => p)
      (fun ⟨_, _, hp⟩ => nnp hp) () True.intro

#print axioms reductio_step_imp_dne

/-- From the reductio step one gets excluded middle. No axioms.
Double-negation elimination is applied to `p ∨ ¬ p`. -/
theorem reductio_step_imp_lem
    (h : ReductioStep) : ∀ p : Prop, p ∨ ¬ p :=
  fun p =>
    reductio_step_imp_dne h (p ∨ ¬ p)
      (fun nlem => nlem (Or.inr (fun hp => nlem (Or.inl hp))))

#print axioms reductio_step_imp_lem

/-- From excluded middle, as a hypothesis, the reductio step follows.
This direction uses no axioms of its own; the classical law is assumed. -/
theorem lem_imp_reductio_step
    (h : ∀ p : Prop, p ∨ ¬ p) : ReductioStep :=
  fun _α _S M hnex x hs =>
    match h (M x) with
    | Or.inl hm => hm
    | Or.inr hnm => (hnex ⟨x, hs, hnm⟩).elim

#print axioms lem_imp_reductio_step

/-- From double-negation elimination, as a hypothesis, the same. -/
theorem dne_imp_reductio_step
    (h : ∀ p : Prop, ¬¬ p → p) : ReductioStep :=
  fun _α _S M hnex x hs =>
    h (M x) (fun hnm => hnex ⟨x, hs, hnm⟩)

#print axioms dne_imp_reductio_step

/-- The reductio step is equivalent to excluded middle. Both directions
are axiom-free once excluded middle is written as a hypothesis. -/
theorem reductio_step_iff_lem :
    ReductioStep ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨reductio_step_imp_lem, lem_imp_reductio_step⟩

#print axioms reductio_step_iff_lem

/-- The reductio step is equivalent to double-negation elimination. -/
theorem reductio_step_iff_dne :
    ReductioStep ↔ ∀ p : Prop, ¬¬ p → p :=
  ⟨reductio_step_imp_dne, dne_imp_reductio_step⟩

#print axioms reductio_step_iff_dne

/-- The same step, discharged by Lean's classical library
(`Classical.em`), not taken as a hypothesis. -/
theorem reductio_step : ReductioStep :=
  fun _α _S M hnex x hs =>
    match Classical.em (M x) with
    | Or.inl hm => hm
    | Or.inr hnm => (hnex ⟨x, hs, hnm⟩).elim

#print axioms reductio_step

/-! ### 3. Darapti needs existential import

  All M are P; all M are S; therefore some S is P.
  On an empty type the premises hold and the conclusion fails.
  With `∃ x, M x`, or with `Nonempty { x // M x }`, it goes through.
-/

/-- Darapti, with existential import written as `∃ x, M x`. -/
theorem darapti {α : Type} (P M S : α → Prop)
    (hM : ∃ x, M x)
    (hMP : ∀ x, M x → P x) (hMS : ∀ x, M x → S x) :
    ∃ x, S x ∧ P x :=
  match hM with
  | ⟨x, hm⟩ => ⟨x, hMS x hm, hMP x hm⟩

#print axioms darapti

/-- Darapti, with existential import written as `[Nonempty { x // M x }]`. -/
theorem darapti_of_nonempty {α : Type} {P M S : α → Prop}
    [hN : Nonempty { x // M x }]
    (hMP : ∀ x, M x → P x) (hMS : ∀ x, M x → S x) :
    ∃ x, S x ∧ P x :=
  match hN with
  | ⟨⟨x, hm⟩⟩ => ⟨x, hMS x hm, hMP x hm⟩

#print axioms darapti_of_nonempty

/-- Without import, Darapti fails on the empty type:
the two universals are vacuously true, and nothing is S and P. -/
theorem darapti_fails_on_empty :
    ¬ (∀ (P M S : Empty → Prop),
        (∀ x, M x → P x) → (∀ x, M x → S x) → ∃ x, S x ∧ P x) :=
  fun h =>
    match h (fun _ => True) (fun _ => True) (fun _ => True)
        (fun x => x.elim) (fun x => x.elim) with
    | ⟨x, _⟩ => x.elim

#print axioms darapti_fails_on_empty

/-! ### 4. Names struck

  The same reductio step, with the predicate names written `A` and `B`
  instead of `S` and `M`. The proof is the same proof.
  The kernel treats the two statements as the same.
-/

def ReductioStepStruck : Prop :=
  ∀ (α : Type) (A B : α → Prop),
    ¬ (∃ x, A x ∧ ¬ B x) → ∀ x, A x → B x

theorem reductio_step_eq_struck : ReductioStep = ReductioStepStruck := rfl

#print axioms reductio_step_eq_struck

theorem reductio_step_struck_imp_dne
    (h : ReductioStepStruck) : ∀ p : Prop, ¬¬ p → p :=
  fun p nnp =>
    h Unit (fun _ => True) (fun _ => p)
      (fun ⟨_, _, hp⟩ => nnp hp) () True.intro

#print axioms reductio_step_struck_imp_dne

theorem reductio_step_struck_imp_lem
    (h : ReductioStepStruck) : ∀ p : Prop, p ∨ ¬ p :=
  fun p =>
    reductio_step_struck_imp_dne h (p ∨ ¬ p)
      (fun nlem => nlem (Or.inr (fun hp => nlem (Or.inl hp))))

#print axioms reductio_step_struck_imp_lem

theorem lem_imp_reductio_step_struck
    (h : ∀ p : Prop, p ∨ ¬ p) : ReductioStepStruck :=
  fun _α _A B hnex x ha =>
    match h (B x) with
    | Or.inl hb => hb
    | Or.inr hnb => (hnex ⟨x, ha, hnb⟩).elim

#print axioms lem_imp_reductio_step_struck

theorem dne_imp_reductio_step_struck
    (h : ∀ p : Prop, ¬¬ p → p) : ReductioStepStruck :=
  fun _α _A B hnex x ha =>
    h (B x) (fun hnb => hnex ⟨x, ha, hnb⟩)

#print axioms dne_imp_reductio_step_struck

theorem reductio_step_struck_iff_lem :
    ReductioStepStruck ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨reductio_step_struck_imp_lem, lem_imp_reductio_step_struck⟩

#print axioms reductio_step_struck_iff_lem

theorem reductio_step_struck_iff_dne :
    ReductioStepStruck ↔ ∀ p : Prop, ¬¬ p → p :=
  ⟨reductio_step_struck_imp_dne, dne_imp_reductio_step_struck⟩

#print axioms reductio_step_struck_iff_dne

theorem reductio_step_struck : ReductioStepStruck :=
  fun _α _A B hnex x ha =>
    match Classical.em (B x) with
    | Or.inl hb => hb
    | Or.inr hnb => (hnex ⟨x, ha, hnb⟩).elim

#print axioms reductio_step_struck
