import PrefixOmit
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open Finset
open scoped BigOperators

variable {n : ℕ}

theorem tail_sum_by_card (G : Family n) (P : Finset (Fin n)) :
    G.card=∑ k ∈ Finset.range (P.card+1), ∑ K ∈ P.powersetCard k, (tailFamily G P K).card := by
  rw [tailFamily_sum,Finset.sum_powerset]

theorem sum_tail_size_bound (G : Family n) (P : Finset (Fin n)) (k v d : ℕ)
    (h : ∀ K∈P.powersetCard k, d*(tailFamily G P K).card≤v) :
    d*(∑ K∈P.powersetCard k, (tailFamily G P K).card)≤P.card.choose k*v := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ K∈P.powersetCard k, v := Finset.sum_le_sum h
    _ = _ := by simp [Finset.card_powersetCard]

theorem sum_tail_except_bound (G : Family n) (P Q : Finset (Fin n)) (k v d : ℕ)
    (hQ : Q∈P.powersetCard k)
    (h : ∀ K∈P.powersetCard k, K≠Q → d*(tailFamily G P K).card≤v) :
    d*(∑ K∈(P.powersetCard k).erase Q, (tailFamily G P K).card)≤(P.card.choose k-1)*v := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ K∈(P.powersetCard k).erase Q, v := Finset.sum_le_sum (fun K hK=>h K (Finset.mem_erase.mp hK).2 (Finset.mem_erase.mp hK).1)
    _ = _ := by simp [Finset.card_erase_of_mem hQ,Finset.card_powersetCard]

theorem sum_tail_except_split (G : Family n) (P Q : Finset (Fin n)) (k : ℕ) (hQ : Q∈P.powersetCard k) :
    (∑ K∈P.powersetCard k, (tailFamily G P K).card) =
    (∑ K∈(P.powersetCard k).erase Q, (tailFamily G P K).card)+(tailFamily G P Q).card :=
  (Finset.sum_erase_add _ _ hQ).symm

theorem sum_tail_full (G : Family n) (P : Finset (Fin n)) :
    (∑ K∈P.powersetCard P.card, (tailFamily G P K).card)=(tailFamily G P P).card := by
  rw [Finset.powersetCard_self,Finset.sum_singleton]

theorem erase_prefix_image (P : Finset (Fin n)) (hP : 0<P.card) :
    P.image (fun x => P.erase x) = P.powersetCard (P.card-1) := by
  classical
  ext K
  simp only [Finset.mem_image,Finset.mem_powersetCard]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Finset.erase_subset _ _,Finset.card_erase_of_mem hx⟩
  · rintro ⟨hK,hCard⟩
    have hD : (P\K).card=1 := by rw [Finset.card_sdiff_of_subset hK,hCard]; omega
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hD
    have hxP : x∈P := (Finset.mem_sdiff.mp (show x∈P\K by rw [hx]; simp)).1
    have hxn : x∉K := (Finset.mem_sdiff.mp (show x∈P\K by rw [hx]; simp)).2
    refine ⟨x,hxP,?_⟩
    ext y
    constructor
    · intro hY
      obtain ⟨hn,hy⟩ := Finset.mem_erase.mp hY
      by_contra hyK
      have hd : y∈P\K := Finset.mem_sdiff.mpr ⟨hy,hyK⟩
      rw [hx,Finset.mem_singleton] at hd
      exact hn hd
    · intro hy
      exact Finset.mem_erase.mpr ⟨fun eq=>hxn (eq ▸ hy),hK hy⟩

theorem erase_prefix_injOn (P : Finset (Fin n)) : Set.InjOn (fun x => P.erase x) (↑P : Set (Fin n)) := by
  intro a ha b hb eq
  by_contra hn
  have mem : a∈P.erase b := Finset.mem_erase.mpr ⟨hn,ha⟩
  change P.erase a=P.erase b at eq
  rw [←eq] at mem
  exact Finset.notMem_erase _ _ mem

noncomputable def omitSection (G : Family n) (k : ℕ) (hk : k≤n) (i : Fin k) : Family n :=
  tailFamily G (initialSegment n k) ((initialSegment n k).erase (Fin.castLE hk i))

theorem omitSection_sum (G : Family n) (k : ℕ) (hk : k≤n) (hPos : 0<k) :
    (∑ K∈(initialSegment n k).powersetCard (k-1), (tailFamily G (initialSegment n k) K).card)=
    ∑ i : Fin k, (omitSection G k hk i).card := by
  classical
  let P := initialSegment n k
  have hp : P.card=k := prefix_card k hk
  have img : P.image (fun x=>P.erase x)=P.powersetCard (k-1) := by
    rw [←hp]; exact erase_prefix_image P (by omega)
  have hMap : Finset.univ.map (Fin.castLEEmb hk)=P := by
    ext x
    rw [Finset.mem_map,prefix_mem]
    constructor
    · rintro ⟨i,_,rfl⟩; exact i.isLt
    · intro h; exact ⟨⟨x.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
  rw [←img,Finset.sum_image (erase_prefix_injOn P),←hMap,Finset.sum_map]
  simp only [hMap,omitSection, P, Fin.coe_castLEEmb]
