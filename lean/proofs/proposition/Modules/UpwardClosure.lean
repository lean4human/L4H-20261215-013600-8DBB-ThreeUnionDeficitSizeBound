import NontrivialIntersections

open Finset

variable {n : ℕ}

noncomputable def closureUp (G : Family n) : Family n := by
  classical
  exact Finset.univ.filter fun B => ∃ A ∈ G, A ⊆ B

theorem closureUp_mem (G : Family n) (B : Finset (Fin n)) :
    B ∈ closureUp G ↔ ∃ A∈G, A⊆B := by
  classical
  simp [closureUp]

theorem subset_closureUp (G : Family n) : G ⊆ closureUp G := by
  intro A hA
  exact (closureUp_mem G A).2 ⟨A,hA,subset_rfl⟩

theorem closureUp_upward (G : Family n) {A B : Finset (Fin n)}
    (ha : A∈closureUp G) (hab : A⊆B) : B∈closureUp G := by
  obtain ⟨C,hC,hca⟩ := (closureUp_mem G A).1 ha
  exact (closureUp_mem G B).2 ⟨C,hC,hca.trans hab⟩

theorem closureUp_nontrivial (G : Family n) (h : nontrivialFamily G) :
    nontrivialFamily (closureUp G) := by
  intro x
  obtain ⟨A,hA,hnx⟩ := h x
  exact ⟨A,subset_closureUp G hA,hnx⟩

theorem closureUp_codim_one (G : Family n) (h : nontrivialFamily G) (x : Fin n) :
    Finset.univ.erase x ∈ closureUp G := by
  obtain ⟨A,hA,hx⟩ := h x
  apply (closureUp_mem G _).2
  refine ⟨A,hA,?_⟩
  intro y hy
  exact Finset.mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),Finset.mem_univ _⟩

theorem closureUp_triple (G : Family n) (t : ℕ) (hG : tripleIntersecting G t) :
    tripleIntersecting (closureUp G) t := by
  classical
  intro B hB
  have witness : ∀ i, ∃ A∈G, A⊆B i := fun i => (closureUp_mem G (B i)).1 (hB i)
  choose A hA hasub using witness
  have h := hG A hA
  apply h.trans
  apply Finset.card_le_card
  intro x hx
  have hx' : ∀ i, x∈A i := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => hasub i (hx' i)⟩

theorem nontrivial_threewise_order (G : Family n) (hn : 1≤n)
    (hN : nontrivialFamily G) (hG : tripleIntersecting G 3) : 6≤n := by
  classical
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨A,hA,hx⟩ := hN x
  have member := nontrivial_threewise_member G hN hG hA
  have sub : A⊆Finset.univ.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),Finset.mem_univ _⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Fintype.card_fin] at h
  omega

theorem threewise_bound_order_six (G : Family 6)
    (hN : nontrivialFamily G) (hG : tripleIntersecting G 3) : 64*G.card≤7*2^6 := by
  classical
  have sub : G ⊆ (Finset.univ : Finset (Finset (Fin 6))).filter (fun A => 5≤A.card) := by
    intro A ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nontrivial_threewise_member G hN hG ha⟩
  have h := Finset.card_le_card sub
  have count : ((Finset.univ : Finset (Finset (Fin 6))).filter (fun A => 5≤A.card)).card=7 := by decide
  rw [count] at h
  norm_num
  omega
