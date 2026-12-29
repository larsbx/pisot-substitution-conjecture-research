import Literal
namespace Family
deriving instance ReflBEq, LawfulBEq for Sign

theorem mem_band (p : P) (u v : Block) (hu : u ∈ blocks p.a) (hv : v ∈ blocks p.b)
    {e : Kind × P} (he : e ∈ band p u v) : e ∈ children 4 p := by
  simp only [children, beq_self_eq_true, ite_true, List.mem_flatten, productMap,
    List.mem_flatMap, List.mem_map]
  exact ⟨_,⟨u,hu,v,hv,rfl⟩,he⟩

theorem no_bad {t : Tree} {r : Row} (ok : check 4 t = true) (hr : r ∈ t.rows)
    {e : Kind × P} (he : e ∈ children 4 r.p) : e.1 ≠ .bad := by
  have hv := checked (k:=4) ok hr
  simp only [valid, Bool.and_eq_true_iff, List.all_eq_true] at hv
  have hl := hv.1.1.1.1.2 e he
  cases e with
  | mk a q =>
    intro h
    change a = _ at h
    subst a
    contradiction

theorem exact_band {k : Nat} (hk : 4 ≤ k) {t : Tree} {r : Row}
    (ok : check 4 t = true) (hr : r ∈ t.rows)
    {u v : Block} (hu : u ∈ blocks r.p.a) (hv : v ∈ blocks r.p.b) (q : P) :
    (∃ a, (a,q) ∈ band r.p u v ∧ active k a) ↔
      interior 4 q = .pos ∧ ∃ i j, inBlock k u i ∧ inBlock k v j ∧
        move k r.p (mkMark u i) (mkMark v j) = q := by
  have good (e : Kind × P) (he : e ∈ band r.p u v) :=
    no_bad ok hr (mem_band _ _ _ hu hv he)
  unfold band at good ⊢
  dsimp only at good ⊢
  split at good
  next h =>
    rw [ite_eq_left h]
    simp only [List.mem_map] at good ⊢
    let t' := target r.p u v
    let l := endpoint r.p u.lo v.hi
    let h' := endpoint r.p u.hi v.lo
    have exactSlice (n : Int) (hn : n ∈ ([-2,-1,0,1,2] : List Int)) :=
      slice_exact l h' (t' n) hk (good (_,t' n) ⟨n,hn,rfl⟩)
    constructor
    · rintro ⟨a,⟨n,hm,he⟩,ha⟩
      cases he
      have hh := (exactSlice n hm).mp ha
      exact ⟨hh.2,(realizes hk _ hu hv n).mp hh.1⟩
    · rintro ⟨hi,i,j,h1,h2,rfl⟩
      let n := r.p.x+k*r.p.y+r.p.z+i-j
      have eq : move k r.p (mkMark u i) (mkMark v j) = target r.p u v n := by
        simp [move,offset,mkMark,target,n]
      rw [eq] at hi ⊢
      simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
      have hw := window r.p u v h.1 h.2 hi
      have hm : n ∈ ([-2,-1,0,1,2] : List Int) := by simp; omega
      have hh := (realizes hk _ hu hv n).mpr ⟨i,j,h1,h2,eq⟩
      exact ⟨_,⟨n,hm,rfl⟩,(exactSlice n hm).mpr ⟨hh,hi⟩⟩
  next h =>
    exact (good (.bad,r.p) (by simp) rfl).elim

def BlockDigit (k : Nat) (p q : P) : Prop :=
  ∃ u ∈ blocks p.a, ∃ v ∈ blocks p.b,
    ∃ i j, inBlock k u i ∧ inBlock k v j ∧ move k p (mkMark u i) (mkMark v j) = q

theorem arc_iff {k : Nat} (hk : 4 ≤ k) {t : Tree} {r : Row}
    (ok : check 4 t = true) (hr : r ∈ t.rows) (q : P) :
    Arc k r.p q ↔ interior 4 q = .pos ∧ BlockDigit k r.p q := by
  simp only [Arc, Nat.min_eq_right hk, children, beq_self_eq_true, ite_true,
    List.mem_flatten, productMap, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a,⟨_,⟨u,hu,v,hv,rfl⟩,he⟩,ha⟩
    have hh := (exact_band hk ok hr hu hv q).mp ⟨a,he,ha⟩
    exact ⟨hh.1,u,hu,v,hv,hh.2⟩
  · rintro ⟨hi,u,hu,v,hv,h⟩
    obtain ⟨a,he,ha⟩ := (exact_band hk ok hr hu hv q).mpr ⟨hi,h⟩
    exact ⟨a,⟨_,⟨u,hu,v,hv,rfl⟩,he⟩,ha⟩
end Family
