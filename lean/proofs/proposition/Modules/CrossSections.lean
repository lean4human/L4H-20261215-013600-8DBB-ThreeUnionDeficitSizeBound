import ThreewiseSmallBounds

open Finset

variable {n : ℕ}

def relativeUpward (S : Finset (Fin n)) (G : Family n) : Prop :=
  ∀ A∈G, ∀ B : Finset (Fin n), A⊆B → B⊆S → B∈G

def crossTriple (A B C : Family n) (t : ℕ) : Prop :=
  ∀ a∈A, ∀ b∈B, ∀ c∈C, t≤((a∩b)∩c).card

theorem crossTriple_swap₁ (A B C : Family n) (t : ℕ) (h : crossTriple A B C t) : crossTriple B A C t := by
  intro b hb a ha c hc
  simpa [Finset.inter_comm b a] using h a ha b hb c hc

theorem crossTriple_cycle (A B C : Family n) (t : ℕ) (h : crossTriple A B C t) : crossTriple B C A t := by
  intro b hb c hc a ha
  simpa [Finset.inter_comm,Finset.inter_left_comm,Finset.inter_assoc] using h a ha b hb c hc

theorem crossTriple_pair (A B C : Family n) (t : ℕ) (ht : 1≤t) (h : crossTriple A B C t)
    (hC : C.Nonempty) : crossPair A B := by
  intro a ha b hb
  obtain ⟨c,hc⟩ := hC
  have hBound := h a ha b hb c hc
  have hSub : (a∩b)∩c⊆a∩b := Finset.inter_subset_left
  exact Finset.card_pos.mp (by have := hBound.trans (Finset.card_le_card hSub); omega)

noncomputable def bitSection (G : Family n) (x : Fin n) (b : Bool) : Family n :=
  tailFamily G {x} (if b then {x} else ∅)

def liftBit (x : Fin n) (b : Bool) (A : Finset (Fin n)) : Finset (Fin n) :=
  if b then insert x A else A

theorem bitSection_mem (G : Family n) (x : Fin n) (b : Bool) (A : Finset (Fin n)) :
    A∈bitSection G x b ↔ liftBit x b A∈G ∧ x∉A := by
  cases b
  · simpa [bitSection,liftBit] using (omit_singleton_mem G x (A:=A))
  · simpa [bitSection,liftBit] using (include_singleton_mem G x (A:=A))

theorem bitSection_within (S : Finset (Fin n)) (G : Family n) (h : familyWithin S G) (x : Fin n) (b : Bool) :
    familyWithin (S.erase x) (bitSection G x b) := tail_singleton_within S G h x _

theorem bitSection_sum (G : Family n) (x : Fin n) :
    G.card=(bitSection G x false).card+(bitSection G x true).card := by
  simpa [bitSection] using singleton_split_card G x

theorem bitSection_upperward (S : Finset (Fin n)) (G : Family n) (h : relativeUpward S G)
    (x : Fin n) (hx : x∈S) (b : Bool) : relativeUpward (S.erase x) (bitSection G x b) := by
  intro A hA B sub hSup
  have ha := (bitSection_mem G x b A).1 hA
  have hb : x∉B := fun he => Finset.notMem_erase x S (hSup he)
  apply (bitSection_mem G x b B).2
  refine ⟨h _ ha.1 _ ?_ ?_,hb⟩
  · cases b
    · exact sub
    · exact Finset.insert_subset_insert x sub
  · cases b
    · exact hSup.trans (Finset.erase_subset _ _)
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      · exact Finset.mem_of_mem_erase (hSup hy)

theorem bitSection_shifted (S : Finset (Fin n)) (G : Family n) (h : relativeShifted S G)
    (x : Fin n) (b : Bool) : relativeShifted (S.erase x) (bitSection G x b) := by
  intro i hi j hj hij A hA hni hjA
  have ha := (bitSection_mem G x b A).1 hA
  have hix := (Finset.mem_erase.mp hi).1
  have hjx := (Finset.mem_erase.mp hj).1
  have hni' : i∉liftBit x b A := by cases b <;> simp [liftBit,hni,hix]
  have hjA' : j∈liftBit x b A := by cases b <;> simp [liftBit,hjA]
  have hs := h i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij _ ha.1 hni' hjA'
  have eq : shiftedSet i j (liftBit x b A)=liftBit x b (shiftedSet i j A) := by
    cases b
    · rfl
    · ext y
      simp only [liftBit, Bool.true_eq, if_true,shiftedSet,Finset.mem_insert,Finset.mem_sdiff,
        Finset.mem_union,Finset.mem_singleton]
      have hrel : y=x → y≠j := by intro e; exact e ▸ hjx.symm
      tauto
  apply (bitSection_mem G x b _).2
  refine ⟨eq ▸ hs,?_⟩
  simp [shiftedSet,ha.2,hix.symm]

theorem bitSection_inc_nonempty (S : Finset (Fin n)) (G : Family n) (hSup : familyWithin S G)
    (hUp : relativeUpward S G) (hG : G.Nonempty) (x : Fin n) (hx : x∈S) :
    (bitSection G x true).Nonempty := by
  obtain ⟨A,ha⟩ := hG
  have hS := hUp A ha S (hSup A ha) (Finset.Subset.rfl)
  refine ⟨S.erase x,(bitSection_mem G x true _).2 ?_⟩
  exact ⟨by simpa [liftBit,Finset.insert_erase hx] using hS,Finset.notMem_erase _ _⟩

theorem bitSection_omit_nonempty (S : Finset (Fin n)) (G : Family n) (h : relativeNontrivial S G)
    (x : Fin n) (hx : x∈S) : (bitSection G x false).Nonempty := by
  obtain ⟨A,ha,hxA⟩ := h x hx
  exact ⟨A,(bitSection_mem G x false A).2 ⟨ha,hxA⟩⟩

theorem bitSection_omit_le_inc (S : Finset (Fin n)) (G : Family n) (hSup : familyWithin S G)
    (hUp : relativeUpward S G) (x : Fin n) (hx : x∈S) :
    bitSection G x false⊆bitSection G x true := by
  intro A ha
  have hA := (bitSection_mem G x false A).1 ha
  have hAG : A∈G := hA.1
  apply (bitSection_mem G x true A).2
  have h := hUp A hAG (insert x A) (Finset.subset_insert x A) (Finset.insert_subset_iff.mpr ⟨hx,hSup A hAG⟩)
  exact ⟨h,hA.2⟩

theorem bitSection_inc_nontriv (S : Finset (Fin n)) (G : Family n) (hSup : familyWithin S G)
    (hUp : relativeUpward S G) (hN : relativeNontrivial S G) (x : Fin n) (hx : x∈S) :
    relativeNontrivial (S.erase x) (bitSection G x true) := by
  have hCo : ∀ y∈S, S.erase y∈G := by
    intro y hy
    obtain ⟨A,hA,hny⟩ := hN y hy
    exact hUp A hA _ (fun z hz=>Finset.mem_erase.mpr ⟨fun e=>hny (e ▸ hz),hSup A hA hz⟩) (Finset.erase_subset _ _)
  exact singleton_include_nontrivial S G x hx hCo

theorem cross_mixed_sections (A B C : Family n) (t : ℕ) (h : crossTriple A B C t)
    (x : Fin n) (p q r : Bool) (hMissing : p=false ∨ q=false ∨ r=false) :
    crossTriple (bitSection A x p) (bitSection B x q) (bitSection C x r) t := by
  intro a ha b hb c hc
  obtain ⟨ha',hna⟩ := (bitSection_mem A x p a).1 ha
  obtain ⟨hb',hnb⟩ := (bitSection_mem B x q b).1 hb
  obtain ⟨hc',hnc⟩ := (bitSection_mem C x r c).1 hc
  have bound := h _ ha' _ hb' _ hc'
  have sub : (liftBit x p a∩liftBit x q b)∩liftBit x r c ⊆ (a∩b)∩c := by
    intro y hy
    simp only [Finset.mem_inter] at hy ⊢
    have hny : y≠x := by
      intro e; subst y
      rcases hMissing with hp|hq|hr
      · exact hna (by simpa [liftBit,hp] using hy.1.1)
      · exact hnb (by simpa [liftBit,hq] using hy.1.2)
      · exact hnc (by simpa [liftBit,hr] using hy.2)
    have hp : y∈liftBit x p a ↔ y∈a := by cases p <;> simp [liftBit,hny]
    have hq : y∈liftBit x q b ↔ y∈b := by cases q <;> simp [liftBit,hny]
    have hr : y∈liftBit x r c ↔ y∈c := by cases r <;> simp [liftBit,hny]
    exact ⟨⟨hp.mp hy.1.1,hq.mp hy.1.2⟩,hr.mp hy.2⟩
  exact bound.trans (Finset.card_le_card sub)

theorem cross_all_inc (A B C : Family n) (t : ℕ) (h : crossTriple A B C (t+1)) (x : Fin n) :
    crossTriple (bitSection A x true) (bitSection B x true) (bitSection C x true) t := by
  intro a ha b hb c hc
  obtain ⟨ha',hna⟩ := (bitSection_mem A x true a).1 ha
  obtain ⟨hb',hnb⟩ := (bitSection_mem B x true b).1 hb
  obtain ⟨hc',hnc⟩ := (bitSection_mem C x true c).1 hc
  have bound := h _ ha' _ hb' _ hc'
  have eq : (insert x a∩insert x b)∩insert x c = insert x ((a∩b)∩c) := by
    ext y; simp only [Finset.mem_inter,Finset.mem_insert]; tauto
  change t+1 ≤ ((insert x a∩insert x b)∩insert x c).card at bound
  rw [eq,Finset.card_insert_of_notMem (fun hx=>hna (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1)] at bound
  omega
