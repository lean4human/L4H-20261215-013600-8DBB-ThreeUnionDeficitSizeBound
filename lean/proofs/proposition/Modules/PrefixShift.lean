import PrefixWeight

open Finset

variable {n : ℕ}

private theorem common_mem (B : Fin 3 → Finset (Fin n)) (x : Fin n) :
    x ∈ commonIntersection B ↔ ∀ k, x ∈ B k := by simp [commonIntersection]

def orderedPrefix (P : Finset (Fin n)) : Prop :=
  ∀ y ∈ P, ∀ x : Fin n, x ∉ P → y < x

noncomputable def moveTuple (B : Fin 3 → Finset (Fin n)) (k : Fin 3) (y x : Fin n) :
    Fin 3 → Finset (Fin n) := Function.update B k (shiftedSet y x (B k))

private theorem moveTuple_outside (B : Fin 3 → Finset (Fin n)) (k : Fin 3) (y x z : Fin n)
    (hy : z ≠ y) (hx : z ≠ x) (i : Fin 3) :
    z ∈ moveTuple B k y x i ↔ z ∈ B i := by
  by_cases h : i=k
  · subst i; simp [moveTuple,shiftedSet,hy,hx]
  · simp [moveTuple,Function.update_of_ne h]

private theorem moveTuple_prefix_weight (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n))
    (k : Fin 3) {y x : Fin n} (hy : y ∈ P) (hx : x ∉ P) (hmiss : y ∉ B k) :
    prefixWeight P (moveTuple B k y x) = prefixWeight P B+1 := by
  classical
  have eq : moveTuple B k y x k ∩ P = insert y (B k ∩ P) := by
    ext z
    simp only [moveTuple,Function.update_self,shiftedSet,Finset.mem_inter,Finset.mem_sdiff,
      Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]
    have nyx : y≠x := fun h => hx (h ▸ hy)
    constructor
    · rintro ⟨⟨hz|hz,_⟩,hp⟩
      · exact Or.inr ⟨hz,hp⟩
      · exact Or.inl hz
    · rintro (rfl|⟨hz,hp⟩)
      · exact ⟨⟨Or.inr rfl,nyx⟩,hy⟩
      · exact ⟨⟨Or.inl hz,fun h=>hx (h ▸ hp)⟩,hp⟩
  have hk : (moveTuple B k y x k ∩ P).card=(B k ∩ P).card+1 := by
    rw [eq,Finset.card_insert_of_notMem (fun h => hmiss (Finset.mem_inter.mp h).1)]
  have hn (l : Fin 3) (hl : l≠k) :
      (moveTuple B k y x l ∩ P).card=(B l ∩ P).card := by simp [moveTuple,Function.update_of_ne hl]
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
  rcases casesK with rfl | rfl | rfl
  · unfold prefixWeight
    rw [hk,hn 1 (by decide),hn 2 (by decide)]
    omega
  · unfold prefixWeight
    rw [hk,hn 0 (by decide),hn 2 (by decide)]
    omega
  · unfold prefixWeight
    rw [hk,hn 0 (by decide),hn 1 (by decide)]
    omega

private theorem moveTuple_tail (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n))
    (k : Fin 3) {y x : Fin n} (hy : y ∈ P) :
    commonTail P (moveTuple B k y x)=(commonTail P B).erase x := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hnP⟩ := Finset.mem_sdiff.mp hz
    have hzy : z≠y := fun e => hnP (e ▸ hy)
    have hzx : z≠x := by
      intro e; subst z
      have h := (common_mem _ _).1 hz k
      simp [moveTuple,shiftedSet] at h
    apply Finset.mem_erase.mpr
    refine ⟨hzx,Finset.mem_sdiff.mpr ⟨(common_mem _ _).2 ?_,hnP⟩⟩
    intro i
    exact (moveTuple_outside B k y x z hzy hzx i).1 ((common_mem _ _).1 hz i)
  · intro hz
    obtain ⟨hzx,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hc,hnP⟩ := Finset.mem_sdiff.mp hz
    have hzy : z≠y := fun e => hnP (e ▸ hy)
    apply Finset.mem_sdiff.mpr
    refine ⟨(common_mem _ _).2 ?_,hnP⟩
    intro i
    exact (moveTuple_outside B k y x z hzy hzx i).2 ((common_mem _ _).1 hc i)

private theorem moveTuple_prefix_subset (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n))
    (k : Fin 3) {y x : Fin n} (hx : x ∉ P) :
    commonPrefix P (moveTuple B k y x) ⊆ insert y (commonPrefix P B) := by
  intro z hz
  obtain ⟨hc,hp⟩ := Finset.mem_inter.mp hz
  by_cases hzy : z=y
  · subst z; exact Finset.mem_insert_self _ _
  · have hzx : z≠x := fun e => hx (e ▸ hp)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_inter.mpr
    refine ⟨(common_mem _ _).2 ?_,hp⟩
    intro i
    exact (moveTuple_outside B k y x z hzy hzx i).1 ((common_mem _ _).1 hc i)

private theorem moveTuple_prefix_small (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n))
    (k : Fin 3) {y x : Fin n} (hx : x ∉ P) (t : ℕ)
    (hc : (commonPrefix P B).card<t)
    (choice : (commonPrefix P B).card+1<t ∨ ∃ l : Fin 3, l≠k ∧ y∉B l) :
    (commonPrefix P (moveTuple B k y x)).card<t := by
  classical
  have sub := moveTuple_prefix_subset P B k (y:=y) hx
  rcases choice with hsmall | ⟨l,hl,hm⟩
  · have a := Finset.card_le_card sub
    have b := Finset.card_insert_le (s:=commonPrefix P B) (a:=y)
    omega
  · have notY : y ∉ commonPrefix P (moveTuple B k y x) := by
      intro hy
      have m := (common_mem _ _).1 (Finset.mem_inter.mp hy).1 l
      exact hm (by simpa [moveTuple,Function.update_of_ne hl] using m)
    have sub' : commonPrefix P (moveTuple B k y x)⊆commonPrefix P B := by
      intro z hz
      rcases Finset.mem_insert.mp (sub hz) with heq|hmem
      · exact (notY (heq ▸ hz)).elim
      · exact hmem
    exact (Finset.card_le_card sub').trans_lt hc

theorem shifted_prefix_bound (G : Family n) (t : ℕ) (hShift : shiftedFamily G)
    (hG : tripleIntersecting G t) (P : Finset (Fin n)) (hP : t≤P.card)
    (hOrdered : orderedPrefix P) (B : Fin 3 → Finset (Fin n))
    (hB : ∀ i, B i ∈ G) (hc : (commonPrefix P B).card<t) :
    t+2*P.card ≤ prefixWeight P B+(commonTail P B).card := by
  classical
  by_contra bad
  have hbad : prefixWeight P B+(commonTail P B).card<t+2*P.card := lt_of_not_ge bad
  let Q : ℕ→Prop := fun m => ∃ C : Fin 3 → Finset (Fin n),
    (∀ i, C i∈G) ∧ (commonPrefix P C).card<t ∧
    prefixWeight P C+(commonTail P C).card<t+2*P.card ∧ (commonTail P C).card=m
  have ex : ∃ m, Q m := ⟨(commonTail P B).card,B,hB,hc,hbad,rfl⟩
  obtain ⟨C,hC,hcp,hbadC,hcard⟩ := Nat.find_spec ex
  have full := hG C hC
  have split := Finset.card_sdiff_add_card_inter (commonIntersection C) P
  change (commonTail P C).card+(commonPrefix P C).card=(commonIntersection C).card at split
  have pos : 0<(commonTail P C).card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  have outside : x∉P := (Finset.mem_sdiff.mp hx).2
  obtain ⟨y,hy,k,hm,choice⟩ := choose_prefix_move P C t hP hcp pos hbadC
  let D := moveTuple C k y x
  have xIn : x∈C k := (common_mem _ _).1 (Finset.mem_sdiff.mp hx).1 k
  have hD (l : Fin 3) : D l∈G := by
    by_cases eq : l=k
    · subst l
      simpa [D,moveTuple] using hShift y x (hOrdered y hy x outside) (C k) (hC k) hm xIn
    · simpa [D,moveTuple,Function.update_of_ne eq] using hC l
  have newWeight : prefixWeight P D=prefixWeight P C+1 := moveTuple_prefix_weight P C k hy outside hm
  have newTail : (commonTail P D).card=(commonTail P C).card-1 := by
    have eq := moveTuple_tail P C k (x:=x) hy
    change commonTail P D=(commonTail P C).erase x at eq
    rw [eq,Finset.card_erase_of_mem hx]
  have newSmall : (commonPrefix P D).card<t := moveTuple_prefix_small P C k outside t hcp choice
  have hD_bad : prefixWeight P D+(commonTail P D).card<t+2*P.card := by omega
  have witness : Q (commonTail P D).card := ⟨D,hD,newSmall,hD_bad,rfl⟩
  have min := Nat.find_min' ex witness
  change (commonTail P C).card=Nat.find ex at hcard
  omega
