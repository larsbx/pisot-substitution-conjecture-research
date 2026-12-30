import Bridge
namespace Family

theorem run_iff (k : Nat) (m : Mark) :
    m ∈ marks (List.replicate k 1 ++ [2]) ↔
    (∃ i : Int, 0 ≤ i ∧ i < k ∧ m = ⟨1,0,i,0⟩) ∨ m = ⟨2,0,k,0⟩ := by
  induction k generalizing m with
  | zero =>
    simp [marks, letter]
    intro a b
    omega
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,marks,List.mem_cons,List.mem_map]
    constructor
    · rintro (rfl | ⟨w,hw,rfl⟩)
      · exact Or.inl ⟨0,by omega,by omega,rfl⟩
      rcases (ih w).mp hw with ⟨i,h1,h2,rfl⟩ | rfl
      · exact Or.inl ⟨i+1,by omega,by omega,by simp [advance]⟩
      · exact Or.inr (by simp [advance])
    · rintro (⟨i,h1,h2,rfl⟩ | rfl)
      · by_cases he : i = 0
        · subst i; exact Or.inl rfl
        · exact Or.inr ⟨⟨1,0,i-1,0⟩,(ih _).mpr (.inl ⟨i-1,by omega,by omega,rfl⟩),
            by simp [advance]⟩
      · exact Or.inr ⟨⟨2,0,k,0⟩,(ih _).mpr (.inr rfl),by simp [advance]⟩

theorem word_iff (k a : Nat) (m : Mark) :
    m ∈ marks (word k a) ↔ ∃ u ∈ blocks a, ∃ i, inBlock k u i ∧ mkMark u i = m := by
  unfold word blocks
  by_cases h : a == 0
  · simp [h,marks,fixed,Lin.atK,letter,inBlock,mkMark]
    constructor
    · rintro rfl; exact ⟨0,by decide,rfl⟩
    · rintro ⟨i,hi,rfl⟩; have he : i = 0 := by omega
      subst i; rfl
  simp only [h, Bool.false_eq_true, ite_false]
  split
  · rw [List.cons_append,marks,List.mem_cons,List.mem_map]
    simp only [run_iff,List.mem_cons,List.not_mem_nil, or_false]
    constructor
    · rintro (rfl|⟨w,hw,rfl⟩)
      · exact ⟨_,.inl rfl,0,by simp [inBlock,fixed,Lin.atK],rfl⟩
      rcases hw with ⟨i,hi,hi',rfl⟩|rfl
      · exact ⟨_,.inr (.inl rfl),i,by simp [inBlock,Lin.atK]; omega,by simp [mkMark,advance]⟩
      · exact ⟨_,.inr (.inr rfl),k,by simp [inBlock,Lin.atK],by simp [mkMark,advance]⟩
    · rintro ⟨u,hu,i,hi,rfl⟩
      rcases hu with rfl|rfl|rfl <;> simp [inBlock,fixed,Lin.atK] at hi
      · have : i = 0 := by omega
        subst i; exact .inl rfl
      · exact .inr ⟨_,.inl ⟨i,hi.1,by omega,rfl⟩,by simp [mkMark,advance]⟩
      · have : i = k := by omega
        subst i; exact .inr ⟨_,.inr rfl,by simp [mkMark,advance]⟩
  · simp only [marks, List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨_,.inl rfl,0,by simp [inBlock,fixed,Lin.atK],rfl⟩
      · exact ⟨_,.inr (.inl rfl),0,by simp [inBlock,fixed,Lin.atK],rfl⟩
      · exact ⟨_,.inr (.inr rfl),0,by simp [inBlock,fixed,Lin.atK],rfl⟩
    · rintro ⟨u,hu,i,hi,rfl⟩
      rcases hu with rfl|rfl|rfl <;> simp [inBlock,fixed,Lin.atK] at hi <;>
        have he : i = 0 := by omega
      all_goals subst i
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem digit_iff (k : Nat) (p q : P) : BlockDigit k p q ↔ q ∈ literal k p := by
  simp only [literal, productMap, List.mem_flatMap, List.mem_map, word_iff]
  constructor
  · rintro ⟨u,hu,v,hv,i,j,hi,hj,he⟩
    exact ⟨_,⟨u,hu,i,hi,rfl⟩,_,⟨v,hv,j,hj,rfl⟩,he⟩
  · rintro ⟨_,⟨u,hu,i,hi,rfl⟩,_,⟨v,hv,j,hj,rfl⟩,he⟩
    exact ⟨u,hu,v,hv,i,j,hi,hj,he⟩

theorem literal_iff {k : Nat} {t : Tree} {r : Row}
    (ok : check (min k 4) t = true) (hr : r ∈ t.rows) (q : P) :
    Arc k r.p q ↔ interior (min k 4) q = .pos ∧ q ∈ literal k r.p := by
  by_cases hk : 4 ≤ k
  · rw [Nat.min_eq_right hk] at ok ⊢
    rw [arc_iff hk ok hr, digit_iff]
  · have hh : k ≠ 4 := by omega
    simp only [Arc, Nat.min_eq_left (show k ≤ 4 by omega), children,
      beq_eq_false_iff_ne.mpr hh, Bool.false_eq_true, ite_false, List.mem_map]
    constructor
    · rintro ⟨a,⟨w,hw,he⟩,ha⟩
      cases he
      refine ⟨?_,hw⟩
      rcases ha with ha|ha
      · unfold concreteKind at ha
        split at ha <;> first | assumption | contradiction
      · omega
    · rintro ⟨hi,hw⟩
      exact ⟨_,⟨q,hw,rfl⟩,.inl (by simp [concreteKind,hi])⟩
end Family
