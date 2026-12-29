import Geometry
namespace Family
open Lean Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {x : R} {k : Nat}

inductive Generated (k : Nat) (x : R) : P → Prop where
  | seed {p} (hm : p ∈ seedMarks) (hi : Overlap x p) : Generated k x p
  | step {p q} (hp : Generated k x p) (hm : q ∈ literal k p)
      (hi : Overlap x q) : Generated k x q

theorem generated_iff (hk : 1 ≤ k) (hd : Domain (min k 4) x) (p : P) :
    Generated k x p ↔ ∃ r ∈ (carrier k).rows, p = r.p := by
  have ok := (certified k hk).1
  constructor
  · intro h
    induction h with
    | seed hm hi => exact geo_seed hk hd hm hi
    | step hp hm hi ih =>
      obtain ⟨r,hr,rfl⟩ := ih
      obtain ⟨v,hv,he,_⟩ := geo_closed hk hd hr hi hm
      exact ⟨v,hv,he⟩
  · rintro ⟨r,hr,rfl⟩
    generalize he : r.reach = n
    induction n using Nat.strongRecOn generalizing r with
    | ind n ih =>
      have h := checked ok hr
      simp only [valid, Bool.and_eq_true_iff] at h
      have h1 := h.1.1.1.1.1.2
      have h2 := h.1.1.1.1.1.1.2
      have hpos : interior (min k 4) r.p = .pos := by simpa using h2
      have hi := (overlap_iff hd _ (by simp [hpos])).mpr hpos
      unfold reachable at h1
      split at h1
      · exact .seed (by simpa using (Bool.and_eq_true_iff.mp h1).2) hi
      · split at h1
        · contradiction
        · rename_i q hq _ v hv
          obtain ⟨hm,eq⟩ := lookup_mem hv
          subst q
          simp only [Bool.and_eq_true_iff, beq_iff_eq, List.any_eq_true] at h1
          obtain ⟨hl,a,ha,hk1,hk2⟩ := h1
          have ha' : Arc k v.p r.p := by
            refine ⟨.old,?_,Or.inl rfl⟩
            rw [← hk1,← hk2]; exact ha
          exact .step (ih v.reach (by omega) v hm rfl) ((geo_iff hk hd hm r.p).mp ha').2 hi

theorem geo_descend (hk : 1 ≤ k) (hd : Domain (min k 4) x)
    {r : Row} (hr : r ∈ (carrier k).rows) (hn : r.p.diag ≠ true) :
    ∃ v ∈ (carrier k).rows, Overlap x v.p ∧ v.p ∈ literal k r.p ∧ r.rank = v.rank+1 := by
  have ok := (certified k hk).1
  obtain ⟨v,hv,ha,he⟩ := descend ok hr (fun h => hn ((terminal ok hr).mp h))
  have hh := (geo_iff hk hd hr _).mp ha
  exact ⟨v,hv,hh.1,hh.2,he⟩
end Family
#print axioms Family.generated_iff
#print axioms Family.geo_descend
