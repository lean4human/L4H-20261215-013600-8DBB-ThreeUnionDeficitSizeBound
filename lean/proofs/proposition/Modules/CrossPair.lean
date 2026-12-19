import TailFamilies

open Finset

variable {n : ℕ}

def familyWithin (S : Finset (Fin n)) (G : Family n) : Prop := ∀ A ∈ G, A ⊆ S

def crossPair (G H : Family n) : Prop :=
  ∀ A ∈ G, ∀ B ∈ H, (A∩B).Nonempty

noncomputable def relativeComplements (S : Finset (Fin n)) (G : Family n) : Family n :=
  G.image fun A => S\A

private theorem relativeComplements_card (S : Finset (Fin n)) (G : Family n)
    (hG : familyWithin S G) : (relativeComplements S G).card=G.card := by
  classical
  unfold relativeComplements
  apply Finset.card_image_of_injOn
  intro A hA B hB eq
  change S\A=S\B at eq
  ext x
  by_cases hx : x ∈ S
  · have h := Finset.ext_iff.mp eq x
    simp only [Finset.mem_sdiff,hx,true_and] at h
    tauto
  · have ha : x ∉ A := fun m => hx (hG A hA m)
    have hb : x ∉ B := fun m => hx (hG B hB m)
    simp [ha,hb]

theorem crossPair_sum_bound (S : Finset (Fin n)) (G H : Family n)
    (hG : familyWithin S G) (hH : familyWithin S H) (cross : crossPair G H) :
    G.card+H.card ≤ 2^S.card := by
  classical
  have disj : Disjoint G (relativeComplements S H) := by
    apply Finset.disjoint_left.mpr
    intro A hA ha
    obtain ⟨B,hB,eq⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx⟩ := cross A hA B hB
    have hxA := (Finset.mem_inter.mp hx).1
    have hxB := (Finset.mem_inter.mp hx).2
    change S\B=A at eq
    rw [← eq] at hxA
    exact (Finset.mem_sdiff.mp hxA).2 hxB
  have sub : G ∪ relativeComplements S H ⊆ S.powerset := by
    intro A hA
    apply Finset.mem_powerset.mpr
    rcases Finset.mem_union.mp hA with h|h
    · exact hG A h
    · obtain ⟨B,_,eq⟩ := Finset.mem_image.mp h
      change S\B=A at eq
      rw [← eq]
      exact Finset.sdiff_subset
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,relativeComplements_card S H hH,Finset.card_powerset] at h
  exact h
