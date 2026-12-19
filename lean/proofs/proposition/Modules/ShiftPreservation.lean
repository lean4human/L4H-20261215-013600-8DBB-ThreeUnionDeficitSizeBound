import UpwardClosure
import Mathlib.Combinatorics.SetFamily.Compression.UV

open Finset

variable {n : ℕ}

def shiftFamily (G : Family n) (i j : Fin n) : Family n :=
  UV.compression ({i} : Finset (Fin n)) {j} G

def shiftedSet (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  (A ∪ {i}) \ {j}

theorem shiftFamily_card (G : Family n) (i j : Fin n) :
    (shiftFamily G i j).card=G.card := UV.card_compression _ _ _

private theorem shift_outside (i j x : Fin n) (hi : x≠i) (hj : x≠j)
    (A : Finset (Fin n)) : x∈shiftedSet i j A ↔ x∈A := by
  simp [shiftedSet,hi,hj]

private theorem shift_contains (i j : Fin n) (hij : i≠j) (A : Finset (Fin n)) :
    i∈shiftedSet i j A := by simp [shiftedSet,hij]

private theorem shift_excludes (i j : Fin n) (A : Finset (Fin n)) :
    j∉shiftedSet i j A := by simp [shiftedSet]

private theorem new_contains_left (G : Family n) (i j : Fin n) (A : Finset (Fin n))
    (ha : A∈shiftFamily G i j) (hnew : A∉G) : i∈A := by
  have hh := UV.le_of_mem_compression_of_notMem ha hnew
  exact hh (Finset.mem_singleton_self i)

private theorem new_excludes_right (G : Family n) (i j : Fin n) (A : Finset (Fin n))
    (ha : A∈shiftFamily G i j) (hnew : A∉G) : j∉A := by
  have hh := UV.disjoint_of_mem_compression_of_notMem ha hnew
  intro hj
  exact (Finset.disjoint_left.mp hh) (Finset.mem_singleton_self j) hj

private theorem new_original (G : Family n) (i j : Fin n) (A : Finset (Fin n))
    (ha : A∈shiftFamily G i j) (hnew : A∉G) : shiftedSet j i A ∈ G := by
  exact UV.sup_sdiff_mem_of_mem_compression_of_notMem ha hnew

private theorem retained_shift (G : Family n) (i j : Fin n) (A : Finset (Fin n))
    (ha : A∈shiftFamily G i j) (hi : i∉A) (hj : j∈A) : shiftedSet i j A∈G := by
  have old : A∈G := by
    by_contra missing
    exact hi (new_contains_left G i j A ha missing)
  change A ∈ UV.compression ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) G at ha
  have hd : Disjoint ({i} : Finset (Fin n)) A := Finset.disjoint_singleton_left.mpr hi
  have hs : ({j} : Finset (Fin n)) ⊆ A := Finset.singleton_subset_iff.mpr hj
  rcases UV.mem_compression.mp ha with ⟨_,hr⟩ | ⟨hn,_,_,_⟩
  · rw [UV.compress_of_disjoint_of_le hd hs] at hr
    exact hr
  · exact (hn old).elim

theorem shiftFamily_triple (G : Family n) (i j : Fin n) (t : ℕ)
    (hG : tripleIntersecting G t) : tripleIntersecting (shiftFamily G i j) t := by
  classical
  intro B hB
  by_cases allOld : ∀ k, B k∈G
  · exact hG B allOld
  push Not at allOld
  obtain ⟨a,ha⟩ := allOld
  let A : Fin 3 → Finset (Fin n) := fun k => if B k∈G then B k else shiftedSet j i (B k)
  have hA (k : Fin 3) : A k∈G := by
    by_cases hk : B k∈G
    · simp [A,hk]
    · simpa [A,hk] using new_original G i j (B k) (hB k) hk
  have outside (k : Fin 3) (x : Fin n) (hx : x≠i) (hy : x≠j) : x∈A k ↔ x∈B k := by
    by_cases hk : B k∈G
    · simp [A,hk]
    · simp only [A,hk,ite_false]; exact shift_outside j i x hy hx (B k)
  have noI : i∉commonIntersection A := by
    intro h
    have hm := (Finset.mem_filter.mp h).2 a
    simp only [A,ha,ite_false] at hm
    exact shift_excludes j i (B a) hm
  have noJ : j∉commonIntersection B := by
    intro h
    exact new_excludes_right G i j (B a) (hB a) ha ((Finset.mem_filter.mp h).2 a)
  have subOutside : (commonIntersection A).erase j ⊆ commonIntersection B := by
    intro x hx
    obtain ⟨hnj,hx⟩ := Finset.mem_erase.mp hx
    have hni : x≠i := fun e => noI (e ▸ hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k =>
      (outside k x hni hnj).1 ((Finset.mem_filter.mp hx).2 k)⟩
  by_cases hJ : j∈commonIntersection A
  · by_cases hI : i∈commonIntersection B
    · have sub : (commonIntersection A).erase j ⊆ (commonIntersection B).erase i := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => noI (e ▸ (Finset.mem_erase.mp hx).2),subOutside hx⟩
      have h := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem hJ,Finset.card_erase_of_mem hI] at h
      have hpos := Finset.card_pos.mpr ⟨j,hJ⟩
      have hposB := Finset.card_pos.mpr ⟨i,hI⟩
      have ht : t ≤ (commonIntersection A).card := hG A hA
      exact ht.trans (by omega)
    · have missing : ∃ k : Fin 3, i∉B k := by
        by_contra h
        push Not at h
        exact hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      obtain ⟨b,hb⟩ := missing
      have hba : b≠a := by
        intro eq; subst b
        exact hb (new_contains_left G i j (B a) (hB a) ha)
      have old : B b∈G := by
        by_contra hn
        exact hb (new_contains_left G i j (B b) (hB b) hn)
      have hjb : j∈B b := by
        have h := (Finset.mem_filter.mp hJ).2 b
        simpa [A,old] using h
      let D : Fin 3 → Finset (Fin n) := fun k => if k=b then shiftedSet i j (B b) else A k
      have hD (k : Fin 3) : D k∈G := by
        by_cases eq : k=b
        · subst k; simpa [D] using retained_shift G i j (B b) (hB b) hb hjb
        · simpa [D,eq] using hA k
      have hNoI : i∉commonIntersection D := by
        intro h
        have hm := (Finset.mem_filter.mp h).2 a
        simp only [D,Ne.symm hba,ite_false,A,ha] at hm
        exact shift_excludes j i (B a) hm
      have hNoJ : j∉commonIntersection D := by
        intro h
        have hm := (Finset.mem_filter.mp h).2 b
        simp only [D,ite_true] at hm
        exact shift_excludes i j (B b) hm
      apply (hG D hD).trans
      apply Finset.card_le_card
      intro x hx
      have hxi : x≠i := fun e => hNoI (e ▸ hx)
      have hxj : x≠j := fun e => hNoJ (e ▸ hx)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro k
      have hm := (Finset.mem_filter.mp hx).2 k
      by_cases hkb : k=b
      · subst k; simp only [D,ite_true] at hm
        exact (shift_outside i j x hxi hxj (B b)).1 hm
      · simp only [D,hkb,ite_false] at hm
        exact (outside k x hxi hxj).1 hm
  · have sub : commonIntersection A ⊆ commonIntersection B := by
      intro x hx
      exact subOutside (Finset.mem_erase.mpr ⟨fun e => hJ (e ▸ hx),hx⟩)
    exact (hG A hA).trans (Finset.card_le_card sub)
