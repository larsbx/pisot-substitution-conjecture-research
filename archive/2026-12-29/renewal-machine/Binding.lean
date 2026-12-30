import ObservedBase
import Machine

namespace Renewal64
open Psc.SerializedRenewal Psc.IndexedCuts Psc.RenewalCutReflection
open Psc.OccurrenceTransport Psc.Binomial Matrix

def width (s : Sigma) :=
  ((List.finRange 3).map fun i => (s i).length).foldl max 0

theorem budget (a : AcceptedFull) :
    Budget a.caps.states a.caps.length a.caps.expansion (width a.marks.graph.sigma) := by
  obtain ⟨hs,hl,he,_,_,hm,_⟩ := a.resource_bounds
  exact ⟨hs,hl,he,hm⟩

theorem width_le (s : Sigma) (i : Fin 3) : (s i).length ≤ width s := by
  have aux (l : List Nat) (n k : Nat) (h : k ≤ n ∨ k ∈ l) : k ≤ l.foldl max n := by
    induction l generalizing n with
    | nil => simpa using h
    | cons a l ih =>
      apply ih
      simp only [List.mem_cons] at h
      rcases h with hk|rfl|hk
      · exact .inl (hk.trans (le_max_left _ _))
      · exact .inl (le_max_right _ _)
      · exact .inr hk
  exact aux _ _ _ (.inr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))

theorem residual_bound {u v : Word} {l : Nat} (hu : u.length ≤ l) (hv : v.length ≤ l)
    (i : Fin 3) : (residual u v i).natAbs ≤ l := by
  have x : u.count i ≤ u.length := List.count_le_length
  have y : v.count i ≤ v.length := List.count_le_length
  change ((u.count i : Int) - v.count i).natAbs ≤ l
  omega

def scale (s : Sigma) (p : Pair) (c : Cut) (i : Fin 3) : Int64 :=
  let v := sourceResidual p c.top c.bottom
  let A := incidenceZ s
  dot (v 0) (v 1) (v 2) (A i 0) (A i 1) (A i 2)

theorem takeBound (w : Word) (n : Nat) : (w.take n).length ≤ w.length := by
  simp

theorem cut_machine (a : AcceptedFull) (j : Fin a.marks.graph.n)
    (c : Cut) (hc : c ∈ (a.marks.metadata j).cuts) (i : Fin 3) :
    let s := a.marks.graph.sigma
    let p := (a.marks.graph.table j).value
    let v := sourceResidual p c.top c.bottom
    let A := incidenceZ s
    let d := digitResidual s c.top c.bottom i
    Fits (v 0*A i 0) ∧ Fits (v 1*A i 1) ∧ Fits (v 2*A i 2) ∧
    Fits (v 0*A i 0 + v 1*A i 1) ∧
    (scale s p c i).toInt = (A *ᵥ v) i ∧
    (scale s p c i + Int64.ofInt d).toInt = 0 := by
  intro s p v A d
  have valid : c.Valid s p := (row_sound _ _ _ (a.marks.checked j)).2.2 c hc
  obtain ⟨ht,hb⟩ := a.resource_bounds.2.2.2.2.1 j
  have hv (k : Fin 3) : (v k).natAbs ≤ a.caps.length :=
    residual_bound (takeBound _ _ |>.trans ht) (takeBound _ _ |>.trans hb) k
  have hm (k : Fin 3) : (A i k).natAbs ≤ width s := by
    change ((s k).count i : Int).natAbs ≤ width s
    exact (List.count_le_length (a := i)).trans (width_le s k)
  have hd : d.natAbs ≤ width s :=
    residual_bound (takeBound _ _ |>.trans (width_le s _))
      (takeBound _ _ |>.trans (width_le s _)) i
  obtain ⟨_,⟨h0,h1,h2,h01⟩,hsc,hz⟩ :=
    (budget a).cut (hv 0) (hv 1) (hv 2) (hm 0) (hm 1) (hm 2) hd
  have eq : v 0*A i 0 + v 1*A i 1 + v 2*A i 2 = (A *ᵥ v) i := by
    simp [mulVec,dotProduct,Fin.sum_univ_succ,add_assoc,mul_comm]
  refine ⟨h0,h1,h2,h01,hsc.trans eq,?_⟩
  have zero : (A *ᵥ v) i + d = 0 :=
    congrFun valid.2.2.2.2.2.2.2.2.2 i
  exact hz.trans (by rw [eq,zero])

end Renewal64
#print axioms Renewal64.budget
#print axioms Renewal64.width_le
#print axioms Renewal64.residual_bound
#print axioms Renewal64.cut_machine
