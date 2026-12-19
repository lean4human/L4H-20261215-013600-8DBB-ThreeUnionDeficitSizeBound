import CrossProduct
import Mathlib.Data.Finset.Sort

open Finset

variable {n : ℕ}

noncomputable def groundEmbedding (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  (S.orderEmbOfFin rfl).toEmbedding

noncomputable def pullSet (S : Finset (Fin n)) (A : Finset (Fin n)) : Finset (Fin S.card) :=
  Finset.univ.filter fun i => groundEmbedding S i ∈ A

theorem pullSet_mem (S A : Finset (Fin n)) (i : Fin S.card) :
    i∈pullSet S A ↔ groundEmbedding S i∈A := by simp [pullSet]

theorem pullSet_map (S A : Finset (Fin n)) (h : A⊆S) :
    (pullSet S A).map (groundEmbedding S)=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp hx
    exact eq ▸ (pullSet_mem S A i).1 hi
  · intro hx
    have hS := h hx
    have hmap : Finset.univ.map (groundEmbedding S)=S := Finset.map_orderEmbOfFin_univ S rfl
    rw [← hmap] at hS
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hS
    exact Finset.mem_map.mpr ⟨i,(pullSet_mem S A i).2 (eq.symm ▸ hx),eq⟩

noncomputable def pullFamily (S : Finset (Fin n)) (G : Family n) : Family S.card :=
  G.image (pullSet S)

theorem pullFamily_card (S : Finset (Fin n)) (G : Family n) (hG : familyWithin S G) :
    (pullFamily S G).card=G.card := by
  classical
  apply Finset.card_image_of_injOn
  intro A hA B hB eq
  have ha := pullSet_map S A (hG A hA)
  have hb := pullSet_map S B (hG B hB)
  rw [eq,hb] at ha
  exact ha.symm

private theorem pull_common (S : Finset (Fin n)) (A : Fin 3 → Finset (Fin n)) :
    commonIntersection (fun i => pullSet S (A i)) = pullSet S (commonIntersection A) := by
  ext j
  simp only [commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,pullSet_mem]

theorem pullFamily_triple (S : Finset (Fin n)) (G : Family n) (t : ℕ)
    (hS : familyWithin S G) (hG : tripleIntersecting G t) : tripleIntersecting (pullFamily S G) t := by
  intro X hX
  have source (i : Fin 3) := Finset.mem_image.mp (hX i)
  choose A hA eq using source
  have bound := hG A hA
  have tt : (fun i => pullSet S (A i))=X := funext eq
  have sub : commonIntersection A⊆S := by
    intro j hj
    exact hS (A 0) (hA 0) ((Finset.mem_filter.mp hj).2 0)
  have mapEq := pullSet_map S (commonIntersection A) sub
  have cardEq : (pullSet S (commonIntersection A)).card=(commonIntersection A).card := by
    calc
      (pullSet S (commonIntersection A)).card = ((pullSet S (commonIntersection A)).map (groundEmbedding S)).card := (Finset.card_map _).symm
      _ = (commonIntersection A).card := congrArg Finset.card mapEq
  rw [←tt,pull_common,cardEq]
  exact bound

theorem pullFamily_nontrivial (S : Finset (Fin n)) (G : Family n) (hG : relativeNontrivial S G) :
    nontrivialFamily (pullFamily S G) := by
  intro i
  have hi : groundEmbedding S i∈S := Finset.orderEmbOfFin_mem S rfl i
  obtain ⟨A,hA,hni⟩ := hG (groundEmbedding S i) hi
  exact ⟨pullSet S A,Finset.mem_image_of_mem _ hA,fun h => hni ((pullSet_mem S A i).1 h)⟩
