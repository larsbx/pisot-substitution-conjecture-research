import Signs
import Result
namespace Family
open Lean Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {x : R} {k : Nat}

theorem geoWindow (hd : Domain 4 x) (p : P) (u v : Block)
    (low : classify (coeff 4 (left (target p u v (-3)))) = .out)
    (high : classify (coeff 4 (right (target p u v 3))) = .out)
    {n : Int} (hi : Overlap x (target p u v n)) : -2 ≤ n ∧ n ≤ 2 := by
  have h1 : classify (coeff 4 (left (target p u v n))) ≠ .out := by
    intro h
    have := (sign_correct hd _).2 h
    have := hi.1
    grind
  have h2 : classify (coeff 4 (right (target p u v n))) ≠ .out := by
    intro h
    have := (sign_correct hd _).2 h
    have := hi.2
    grind
  simp only [ne_eq, out_sign, coeff, left, right, target, margin, beq_self_eq_true, ite_true] at low high h1 h2
  have cut (c b a t : Int)
      (h : c + 4*b + 16*(-3+a) ≤ 0 ∧ b + 8*(-3+a) ≤ 0 ∧ -3+a ≤ 0)
      (e : ¬(c + 4*b + 16*(t+a) ≤ 0 ∧ b + 8*(t+a) ≤ 0 ∧ t+a ≤ 0)) : -2 ≤ t := by
    omega
  have hl := cut _ _ _ _ low h1
  have hh := cut _ _ _ _ high h2
  omega

theorem geo_tail (hk : 4 ≤ k) (hd : Domain 4 x) {t : Tree} {r : Row}
    (ok : check 4 t = true) (hr : r ∈ t.rows) {q : P}
    (hq : q ∈ literal k r.p) (hi : Overlap x q) : interior 4 q = .pos := by
  obtain ⟨u,hu,v,hv,i,j,h1,h2,rfl⟩ := (digit_iff _ _ _).mpr hq
  let n := r.p.x+k*r.p.y+r.p.z+i-j
  have eq : move k r.p (mkMark u i) (mkMark v j) = target r.p u v n := by
    simp [move,offset,mkMark,target,n]
  rw [eq] at hi ⊢
  have good (e : Kind × P) (he : e ∈ band r.p u v) :=
    no_bad ok hr (mem_band _ _ _ hu hv he)
  unfold band at good
  dsimp only at good
  split at good
  next h =>
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
    have hw := geoWindow hd r.p u v h.1 h.2 hi
    have hm : n ∈ ([-2,-1,0,1,2] : List Int) := by simp; omega
    simp only [List.mem_map] at good
    have hn := good (_, target r.p u v n) ⟨n,hm,rfl⟩
    have ho := (realizes hk _ hu hv n).mpr ⟨i,j,h1,h2,eq⟩
    apply (overlap_iff hd _ _).mp hi
    intro hbad
    simp only [slice,target] at hn hbad
    simp [hbad] at hn
    have he4 : occurs (endpoint r.p u.lo v.hi) (endpoint r.p u.hi v.lo) n 4 = false := hn.1
    by_cases he : k = 4
    · subst k; simp [he4] at ho
    · have he := neverOccurs (k:=k) (by omega) hn.2
      simp [he] at ho
  next => exact (good (.bad,r.p) (by simp) rfl).elim

theorem geo_iff (hk : 1 ≤ k) (hd : Domain (min k 4) x)
    {r : Row} (hr : r ∈ (carrier k).rows) (q : P) :
    Arc k r.p q ↔ Overlap x q ∧ q ∈ literal k r.p := by
  have ok := (certified k hk).1
  rw [literal_iff ok hr]
  constructor
  · rintro ⟨hi,hq⟩
    exact ⟨(overlap_iff hd q (by simp [hi])).mpr hi,hq⟩
  · rintro ⟨hi,hq⟩
    refine ⟨?_,hq⟩
    by_cases ht : 4 ≤ k
    · rw [Nat.min_eq_right ht] at hd ok ⊢
      exact geo_tail ht hd ok hr hq hi
    apply (overlap_iff hd q _).mp hi
    intro hbad
    have hv := checked ok hr
    simp only [valid, Bool.and_eq_true_iff, List.all_eq_true] at hv
    have hh := hv.1.1.1.1.2 (.bad,q)
    have hn : k ≠ 4 := by omega
    rw [Nat.min_eq_left (by omega : k ≤ 4)] at hbad hh
    apply Bool.false_ne_true
    apply hh
    simp only [children,beq_eq_false_iff_ne.mpr hn,Bool.false_eq_true,ite_false,List.mem_map]
    exact ⟨q,hq,by simp [concreteKind,hbad]⟩

theorem geo_closed (hk : 1 ≤ k) (hd : Domain (min k 4) x)
    {r : Row} (hr : r ∈ (carrier k).rows) {q : P}
    (hi : Overlap x q) (hq : q ∈ literal k r.p) :
    ∃ v ∈ (carrier k).rows, q = v.p ∧ r.rank ≤ v.rank+1 :=
  closed (certified k hk).1 hr ((geo_iff hk hd hr q).mpr ⟨hi,hq⟩)

theorem geo_seed (hk : 1 ≤ k) (hd : Domain (min k 4) x)
    {p : P} (hp : p ∈ seedMarks) (hi : Overlap x p) :
    ∃ r ∈ (carrier k).rows, p = r.p := by
  have h := (certified k hk).1
  simp only [check, Bool.and_eq_true_iff, seedsOK, List.all_eq_true] at h
  have he := h.1.2.2 p hp
  apply seed_cover hk hp
  apply (overlap_iff hd p _).mp hi
  intro heq
  simp [heq] at he

end Family
#print axioms Family.geo_iff
#print axioms Family.geo_closed
#print axioms Family.geo_seed
