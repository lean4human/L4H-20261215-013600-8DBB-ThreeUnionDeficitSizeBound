import Mathlib
import Target

open Finset

variable {n : ℕ}

def complementFamily (F : Family n) : Family n := F.image fun A => Aᶜ

def commonIntersection {k : ℕ} (B : Fin k → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∀ i, x ∈ B i

def tripleIntersecting (G : Family n) (t : ℕ) : Prop :=
  ∀ B : Fin 3 → Finset (Fin n), (∀ i, B i ∈ G) → t ≤ (commonIntersection B).card

def nontrivialFamily (G : Family n) : Prop :=
  ∀ x : Fin n, ∃ B ∈ G, x ∉ B

theorem complementFamily_card (F : Family n) : (complementFamily F).card = F.card := by
  unfold complementFamily
  apply Finset.card_image_of_injective
  intro x y heq
  simpa using congrArg (fun a : Finset (Fin n) => aᶜ) heq

theorem compl_mem_complementFamily (F : Family n) (A : Finset (Fin n)) :
    Aᶜ ∈ complementFamily F ↔ A ∈ F := by
  classical
  constructor
  · intro H
    obtain ⟨B,hB,heq⟩ := Finset.mem_image.mp H
    have : B=A := by simpa using congrArg (fun a : Finset (Fin n) => aᶜ) heq
    simpa [this] using hB
  · intro hA
    exact Finset.mem_image.mpr ⟨A,hA,rfl⟩

theorem complementFamily_nontrivial (F : Family n) (hF : covering F) :
    nontrivialFamily (complementFamily F) := by
  intro x
  obtain ⟨A,hAF,hx⟩ := hF x
  exact ⟨Aᶜ,(compl_mem_complementFamily F A).2 hAF,by simpa using hx⟩

theorem complement_union_eq_common {k : ℕ} (B : Fin k → Finset (Fin n)) :
    (Finset.univ.biUnion (fun i => (B i)ᶜ))ᶜ = commonIntersection B := by
  classical
  ext x
  simp [commonIntersection]

theorem complementFamily_triple (F : Family n) (hF : unionDeficitAtLeast F 3 3) :
    tripleIntersecting (complementFamily F) 3 := by
  classical
  intro B hB
  let A : Fin 3 → Finset (Fin n) := fun i => (B i)ᶜ
  have hA (i : Fin 3) : A i ∈ F := by
    apply (compl_mem_complementFamily F (B i)ᶜ).1
    simpa using hB i
  have hc := hF A hA
  have hEq := complement_union_eq_common B
  change (Finset.univ.biUnion A)ᶜ = commonIntersection B at hEq
  rw [← hEq,Finset.card_compl,Fintype.card_fin]
  omega
