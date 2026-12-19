import PrefixCount

open Finset
open scoped BigOperators

variable {n : ℕ}

private theorem tuple_common_three (A B C : Finset (Fin n)) :
    commonIntersection ![A,B,C] = (A∩B)∩C := by
  ext x
  simp only [commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  exact ⟨fun h=>⟨⟨h 0,h 1⟩,h 2⟩,by rintro ⟨⟨ha,hb⟩,hc⟩ i; fin_cases i <;> assumption⟩

theorem triple_to_cross (G : Family n) (t : ℕ) (h : tripleIntersecting G t) : crossTriple G G G t := by
  intro A ha B hb C hc
  have bd := h ![A,B,C] (by intro i; fin_cases i <;> assumption)
  rwa [tuple_common_three] at bd

theorem cross_to_triple (G : Family n) (t : ℕ) (h : crossTriple G G G t) : tripleIntersecting G t := by
  intro T hT
  have e : ![T 0,T 1,T 2]=T := by funext i; fin_cases i <;> rfl
  rw [←e,tuple_common_three]
  exact h _ (hT 0) _ (hT 1) _ (hT 2)

theorem nontriv_pair_general (G : Family n) (t : ℕ) (ht : 1≤t) (hN : nontrivialFamily G)
    (hG : tripleIntersecting G t) {A B : Finset (Fin n)} (hA : A∈G) (hB : B∈G) : t+1≤(A∩B).card := by
  have h := triple_to_cross G t hG
  have bd : t≤(A∩B).card := by simpa using h A hA A hA B hB
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(A∩B).card by omega)
  obtain ⟨C,hC,hn⟩ := hN x
  have sub : (A∩B)∩C⊆(A∩B).erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun e=>hn (e ▸ (Finset.mem_inter.mp hy).2),(Finset.mem_inter.mp hy).1⟩
  have hle := (h A hA B hB C hC).trans (Finset.card_le_card sub)
  rw [Finset.card_erase_of_mem hx] at hle
  omega

theorem tail_pair_general (G : Family n) (t : ℕ) (ht : 1≤t) (hN : nontrivialFamily G)
    (hG : tripleIntersecting G t) (P K L : Finset (Fin n)) (small : (K∩L).card≤t) :
    crossPair (tailFamily G P K) (tailFamily G P L) := by
  intro T hT U hU
  obtain ⟨A,hA,ah,atEq⟩ := (tailFamily_mem G P K T).1 hT
  obtain ⟨B,hB,bh,bt⟩ := (tailFamily_mem G P L U).1 hU
  have hp := nontriv_pair_general G t ht hN hG hA hB
  by_contra h
  have sub : A∩B⊆K∩L := by
    intro x hx
    obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
    by_cases hP : x∈P
    · rw [←ah,←bh]; exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxa,hP⟩,Finset.mem_inter.mpr ⟨hxb,hP⟩⟩
    · have xT : x∈T := atEq ▸ Finset.mem_sdiff.mpr ⟨hxa,hP⟩
      have xU : x∈U := bt ▸ Finset.mem_sdiff.mpr ⟨hxb,hP⟩
      exact (h ⟨x,Finset.mem_inter.mpr ⟨xT,xU⟩⟩).elim
  have bd := Finset.card_le_card sub
  omega

theorem tail_pair_general_sum (G : Family n) (t : ℕ) (ht : 1≤t) (hN : nontrivialFamily G)
    (hG : tripleIntersecting G t) (P K L : Finset (Fin n)) (small : (K∩L).card≤t) :
    (tailFamily G P K).card+(tailFamily G P L).card≤2^(Pᶜ : Finset (Fin n)).card :=
  crossPair_sum_bound Pᶜ _ _ (fun _ h=>tailFamily_subset_compl G P K h)
    (fun _ h=>tailFamily_subset_compl G P L h) (tail_pair_general G t ht hN hG P K L small)

theorem small_prefix_threshold (G : Family n) (t : ℕ) (hG : tripleIntersecting G t)
    (hSh : shiftedFamily G) (P K : Finset (Fin n)) (hP : t≤P.card) (hOrd : orderedPrefix P)
    (hK : K.card<t) : tripleIntersecting (tailFamily G P K) (t+2*P.card-3*K.card) := by
  intro T hT
  have hSmall : (commonIntersection (fun _ : Fin 3=>K)).card<t := by
    have e : commonIntersection (fun _ : Fin 3=>K)=K := by ext x; simp [commonIntersection]
    rwa [e]
  have bd := tailFamily_cross_bound G t hSh hG P hP hOrd (fun _=>K) T hT hSmall
  change t+2*P.card ≤ K.card+K.card+K.card+(commonIntersection T).card at bd
  omega

private theorem omit_indices_mem (k : ℕ) (hk : k ≤ n) (i : Fin k) : Fin.castLE hk i∈initialSegment n k :=
  (prefix_mem k _).2 i.isLt

theorem omitSection_nested (G : Family n) (hSh : shiftedFamily G) (k : ℕ) (hk : k ≤ n)
    (i j : Fin k) (hij : i ≤ j) : omitSection G k hk i⊆omitSection G k hk j := by
  rcases lt_or_eq_of_le hij with h|rfl
  · exact omit_prefix_nested G hSh _ (omit_indices_mem k hk i) (omit_indices_mem k hk j) (by exact h)
  · exact Finset.Subset.rfl

theorem omitSection_cross (G : Family n) (t : ℕ) (hG : tripleIntersecting G t) (hSh : shiftedFamily G)
    (k : ℕ) (hk : k ≤ n) (eq : k=t+2) (i j l : Fin k) (hij : i≠j) (hil : i≠l) (hjl : j≠l) :
    crossTriple (omitSection G k hk i) (omitSection G k hk j) (omitSection G k hk l) 1 := by
  classical
  intro A ha B hb C hc
  let P := initialSegment n k
  let a := Fin.castLE hk i
  let b := Fin.castLE hk j
  let c := Fin.castLE hk l
  have haP := omit_indices_mem k hk i
  have hbP := omit_indices_mem k hk j
  have hcP := omit_indices_mem k hk l
  have ab : a≠b := fun h=>hij (Fin.ext (congrArg (fun x : Fin n => x.val) h))
  have ac : a≠c := fun h=>hil (Fin.ext (congrArg (fun x : Fin n => x.val) h))
  have bc : b≠c := fun h=>hjl (Fin.ext (congrArg (fun x : Fin n => x.val) h))
  have sub : ({a,b,c}:Finset (Fin n))⊆P := by
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption
  have hCard : ({a,b,c}:Finset (Fin n)).card=3 := by simp [ab,ac,bc]
  have hP : P.card=k := prefix_card k hk
  have pref : commonIntersection ![P.erase a,P.erase b,P.erase c]=P\{a,b,c} := by
    rw [tuple_common_three]
    ext x
    simp only [Finset.mem_inter,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have small : (commonIntersection ![P.erase a,P.erase b,P.erase c]).card<t := by
    rw [pref,Finset.card_sdiff_of_subset sub,hCard,hP]
    have hPos := i.isLt; have hjPos := j.isLt; have hlPos := l.isLt
    have h3 : 3≤k := by
      have h := Finset.card_le_card sub
      rwa [hCard,hP] at h
    omega
  have bd := tailFamily_cross_bound G t hSh hG P (by omega) (prefix_ordered k)
    ![P.erase a,P.erase b,P.erase c] ![A,B,C] (by intro z; fin_cases z <;> assumption) small
  change t+2*P.card ≤ (P.erase a).card+(P.erase b).card+(P.erase c).card+(commonIntersection ![A,B,C]).card at bd
  rw [Finset.card_erase_of_mem haP,Finset.card_erase_of_mem hbP,Finset.card_erase_of_mem hcP,hP,tuple_common_three] at bd
  omega

theorem omitSection_three_inner (G : Family n) (t : ℕ) (hG : tripleIntersecting G t) (hSh : shiftedFamily G)
    (k : ℕ) (hk : k ≤ n) (eq : k=t+2) (i j l : Fin k) (hij : i<j) (hjl : j<l) :
    tripleIntersecting (omitSection G k hk i) 1 := by
  apply cross_to_triple
  intro A ha B hb C hc
  exact omitSection_cross G t hG hSh k hk eq i j l (ne_of_lt hij) (ne_of_lt (hij.trans hjl)) (ne_of_lt hjl)
    A ha B (omitSection_nested G hSh k hk i j hij.le hb) C (omitSection_nested G hSh k hk i l (hij.trans hjl).le hc)

theorem omitSection_nontriv (G : Family n) (hSh : shiftedFamily G) (k : ℕ) (hk : k ≤ n) (first : Fin k)
    (hfirst : ∀ i : Fin k, first ≤ i) (hn : relativeNontrivial (initialSegment n k)ᶜ (omitSection G k hk first))
    (i : Fin k) : relativeNontrivial (initialSegment n k)ᶜ (omitSection G k hk i) := by
  intro x hx
  obtain ⟨A,ha,hnx⟩ := hn x hx
  exact ⟨A,omitSection_nested G hSh k hk first i (hfirst i) ha,hnx⟩

theorem omitSection_cross_sum (G : Family n) (t : ℕ) (hG : tripleIntersecting G t) (hSh : shiftedFamily G)
    (hUp : upwardFamily G) (k : ℕ) (hk : k<n) (eq : k=t+2)
    (first : Fin k) (hfirst : ∀ i : Fin k, first ≤ i)
    (hn : relativeNontrivial (initialSegment n k)ᶜ (omitSection G k hk.le first))
    (i j l : Fin k) (hij : i≠j) (hil : i≠l) (hjl : j≠l) :
    (omitSection G k hk.le i).card+(omitSection G k hk.le j).card+(omitSection G k hk.le l).card≤2^(n-k) := by
  let P := initialSegment n k
  have hN (i : Fin k) := omitSection_nontriv G hSh k hk.le first hfirst hn i
  have nz (i : Fin k) : (omitSection G k hk.le i).Nonempty := by
    let z : Fin n := ⟨k,hk⟩
    have hz : z∈Pᶜ := by
      apply Finset.mem_compl.mpr
      intro h
      have b := (prefix_mem k z).1 h
      change k<k at b
      omega
    obtain ⟨A,hA,_⟩ := hN i z hz
    exact ⟨A,hA⟩
  have sup (i : Fin k) : familyWithin Pᶜ (omitSection G k hk.le i) := fun _ h=>tailFamily_subset_compl G P _ h
  have up (i : Fin k) : relativeUpward Pᶜ (omitSection G k hk.le i) := tail_upward_relative G hUp P _ (Finset.erase_subset _ _)
  have sh (i : Fin k) : relativeShifted Pᶜ (omitSection G k hk.le i) := tail_shifted_relative G hSh P _
  have bd := cross_three_nontrivial_sum Pᶜ _ _ _ (sup i) (sup j) (sup l) (up i) (up j) (up l) (sh i) (sh j) (sh l)
    (nz i) (nz j) (nz l) (hN i) (hN j) (hN l) (omitSection_cross G t hG hSh k hk.le eq i j l hij hil hjl)
  rwa [prefix_compl_card k hk.le] at bd
