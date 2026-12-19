import RelativeMaximum

open Finset

variable {n : ℕ}

private theorem common_mono {A B : Fin 3 → Finset (Fin n)} (h : ∀ i, A i ⊆ B i) :
    commonIntersection A ⊆ commonIntersection B := by
  intro x hx
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,fun i => h i ((Finset.mem_filter.mp hx).2 i)⟩

theorem intersectionMax_double (S : Finset (Fin n)) (t : ℕ) (x : Fin n) (hx : x∈S) :
    2 * intersectionMax (S.erase x) t ≤ intersectionMax S t := by
  classical
  obtain ⟨G,hWithin,hG,hCard⟩ := exists_intersectionMax (S.erase x) t
  let H := G ∪ G.image (insert x)
  have hn (A : Finset (Fin n)) (hA : A∈G) : x∉A := by
    intro h
    exact Finset.notMem_erase x S (hWithin A hA h)
  have disj : Disjoint G (G.image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro A ha hImage
    obtain ⟨B,_,eq⟩ := Finset.mem_image.mp hImage
    exact hn A ha (eq ▸ Finset.mem_insert_self x B)
  have cardImage : (G.image (insert x)).card=G.card := by
    apply Finset.card_image_of_injOn
    intro A hA B hB eq
    ext y
    have hAx := hn A hA
    have hBx := hn B hB
    by_cases e : y=x
    · subst y; simp [hAx,hBx]
    · have h := Finset.ext_iff.mp eq y
      simpa [Finset.mem_insert,e] using h
  have hSize : H.card=G.card+G.card := by
    rw [Finset.card_union_of_disjoint disj,cardImage]
  have hSource (A : Finset (Fin n)) (hA : A∈H) : ∃ B∈G, B⊆A := by
    rcases Finset.mem_union.mp hA with h | h
    · exact ⟨A,h,Finset.Subset.rfl⟩
    · obtain ⟨B,hB,eq⟩ := Finset.mem_image.mp h
      exact ⟨B,hB,eq ▸ Finset.subset_insert x B⟩
  have hTri : tripleIntersecting H t := by
    intro A hA
    choose B hB sub using fun i => hSource (A i) (hA i)
    exact (hG B hB).trans (Finset.card_le_card (common_mono sub))
  have hSup : familyWithin S H := by
    intro A hA y hy
    rcases Finset.mem_union.mp hA with h | h
    · exact Finset.mem_of_mem_erase (hWithin A h hy)
    · obtain ⟨B,hB,eq⟩ := Finset.mem_image.mp h
      rw [← eq] at hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      · exact Finset.mem_of_mem_erase (hWithin B hB hy)
  have hMax := card_le_intersectionMax S t H hTri hSup
  omega

private theorem intersectionMax_empty_positive (t : ℕ) (ht : 1≤t) :
    intersectionMax (∅ : Finset (Fin n)) t = 0 := by
  obtain ⟨G,hWithin,hG,hCard⟩ := exists_intersectionMax (∅ : Finset (Fin n)) t
  have empty : G=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    have hSub := hWithin A hA
    have eq : A=∅ := Finset.subset_empty.mp hSub
    have h := hG (fun _ => A) (fun _ => hA)
    have hC : commonIntersection (fun _ : Fin 3 => A)=A := by ext x; simp [commonIntersection]
    rw [hC,eq,Finset.card_empty] at h
    omega
  rw [empty,Finset.card_empty] at hCard
  exact hCard.symm

/-- A rational version of Frankl's geometric decay, sufficient for the bounds
in Theorem 4. It holds on every finite ground set. -/
theorem intersectionMax_decay (S : Finset (Fin n)) (t : ℕ) :
    8 * intersectionMax S (t+1) ≤ 5 * intersectionMax S t := by
  classical
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    by_cases he : S=∅
    · subst S
      rw [intersectionMax_empty_positive (t+1) (by omega)]
      omega
    · have hs : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      let x := S.min' hs
      have hx : x∈S := Finset.min'_mem S hs
      have hMin (y : Fin n) (hy : y∈S) (hne : y≠x) : x<y :=
        lt_of_le_of_ne (Finset.min'_le S y hy) hne.symm
      have sub : S.erase x ⊂ S := Finset.erase_ssubset hx
      have h1 := ih (S.erase x) sub t
      have h2 := ih (S.erase x) sub (t+1)
      have h3 := ih (S.erase x) sub (t+2)
      have hSplit := intersectionMax_split S (t+1) (by omega) x hx hMin
      have hDouble := intersectionMax_double S t x hx
      rw [Nat.add_sub_cancel] at hSplit
      have chain : 512 * intersectionMax (S.erase x) (t+3) ≤ 125 * intersectionMax (S.erase x) t := by
        have h3eq : t+2+1=t+3 := by omega
        have h2eq : t+1+1=t+2 := by omega
        rw [h3eq] at h3
        rw [h2eq] at h2
        omega
      have hEq : t+1+2=t+3 := by omega
      rw [hEq] at hSplit
      omega

theorem threewise_seven_from_four (S : Finset (Fin n)) (G : Family n)
    (hWithin : familyWithin S G) (hG : tripleIntersecting G 7)
    (hFour : 16 * intersectionMax S 4 ≤ 2^S.card) :
    64 * G.card ≤ 2^S.card := by
  have h7 := card_le_intersectionMax S 7 G hG hWithin
  have h1 := intersectionMax_decay S 4
  have h2 := intersectionMax_decay S 5
  have h3 := intersectionMax_decay S 6
  norm_num at h1 h2 h3
  omega
