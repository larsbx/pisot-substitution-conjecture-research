import Binding

namespace Renewal64
open Psc.Binomial Psc.Reduction Psc.Descendants
open Psc.IndexedRenewal Psc.IndexedCuts Psc.SerializedRenewal

theorem checked_local (g : Accepted) (i : Fin g.n) :
    localOK g.sigma g.table g.roots i := by
  have h : IndexedValid g.sigma g.table g.roots g.idx := of_decide_eq_true g.checked
  exact h.2.2 i

/-- Every strictly decreasing certificate rank witnesses all the values below it.
The cardinal bound uses no premise about the size of the wire integers. -/
theorem rank_lt {n : Nat} (d : Fin n → Option Nat)
    (step : ∀ i k, d i = some (k+1) → ∃ j, d j = some k)
    (i : Fin n) (k : Nat) (h : d i = some k) : k < n := by
  have cover (j : Nat) (le : j ≤ k) : ∃ v, d v = some j := by
    induction k generalizing i with
    | zero =>
      have : j = 0 := by omega
      exact ⟨i, this.symm ▸ h⟩
    | succ k ih =>
      by_cases he : j = k+1
      · exact ⟨i, h.trans (congrArg some he.symm)⟩
      obtain ⟨v,hv⟩ := step i k h
      exact ih v hv (by omega)
  have lower : Finset.range (k+1) ⊆
      Finset.univ.image (fun v => (d v).getD 0) := by
    intro j hj
    obtain ⟨v,hv⟩ := cover j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by simp [hv]⟩
  have hc := (Finset.card_le_card lower).trans Finset.card_image_le
  simpa using hc

theorem discovery_lt (g : Accepted) (i : Fin g.n) : (g.table i).depth < g.n := by
  apply rank_lt (fun v => some (g.table v).depth) _ i _ rfl
  intro v k hk
  have hp := (checked_local g v).2.2.2.1
  unfold parentOK at hp
  have eq : (g.table v).depth = k + 1 := Option.some.inj hk
  split at hp
  · omega
  · rename_i p j _
    exact ⟨p,congrArg some (Nat.succ.inj (hp.2.2.1.trans eq))⟩

theorem hit_lt (g : Accepted) (i : Fin g.n) (k : Nat)
    (hk : (g.table i).hit = some k) : k < g.n := by
  apply rank_lt (fun v => (g.table v).hit) _ i k hk
  intro v m hv
  have hit := (checked_local g v).2.2.2.2.2.1
  unfold hitOK at hit
  rw [hv] at hit
  obtain ⟨w,_,hw⟩ := hit.2
  exact ⟨w,hw⟩

theorem lift_count (ps : List (List (Fin 3) × List (Fin 3))) (k : Nat) :
    (liftLayout k ps).length ≤ 2*ps.length := by
  induction ps generalizing k with
  | nil => simp [liftLayout]
  | cons p ps ih =>
    specialize ih (k+1)
    rw [liftLayout,List.length_cons,List.length_append,List.length_cons]
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem ordered_count (a : AcceptedFull) : a.marks.graph.n ≤ 2*a.caps.states := by
  have h := lift_count (normals (observed a.marks a.extra)) 0
  rw [← a.normalized_layout.1] at h
  have cap := a.resource_bounds.2.2.2.1
  simpa [observed] using h.trans (Nat.mul_le_mul_left 2 cap)

theorem nonempty_count (ps : List (List (Fin 3) × List (Fin 3)))
    (hne : ∀ p ∈ ps, p.1 ≠ []) : ps.length ≤ (ps.map Prod.fst).flatten.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hi := ih fun x hx => hne x (List.mem_cons_of_mem _ hx)
    have h : 0 < p.1.length := List.length_pos_iff.mpr (hne p (by simp))
    rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    omega

def units (g : Accepted) (i : Fin g.n) : Nat :=
  let p := (g.table i).value
  if p.1 = p.2 then 0 else (subst g.sigma p.1).length

/-- Every literal edge consumes at least one position. Repeated children are
charged for each occurrence, and diagonal states incur no row cost. -/
theorem edge_units (g : Accepted) (i : Fin g.n) :
    (g.table i).children.length ≤ units g i := by
  have mem : (g.table i).value ∈ bpaStatesNC g.sigma := by
    rw [← g.exact]
    apply (Psc.RenewalReflection.member_carrier _ _).mpr
    exact ⟨entry g.table i, (mem_entries _ _).mpr ⟨i,rfl⟩,rfl⟩
  have bal := equiv1_subst g.sigma (bpaStates_equiv1 g.sigma _
    (bpaStatesNC_subset_bpaStates g.sigma mem))
  have row := congrArg List.length (checked_local g i).1
  rw [List.length_map,fastRow_eq] at row
  rw [row,Psc.RenewalReflection.terminalRow,units]
  split
  · simp
  · have h := nonempty_count _ (fun p hp => (red_isBlock bal p hp).1)
    rw [red_top bal.length_eq] at h
    exact h

theorem cut_units (a : AcceptedFull) (i : Fin a.marks.graph.n) :
    (a.marks.metadata i).cuts.length ≤ units a.marks.graph i := by
  have eq := congrArg List.length (row_sound _ _ _ (a.marks.checked i)).2.1
  rw [List.length_map] at eq
  rw [eq,Psc.RenewalCutReflection.cutPositions,units]
  split
  · simp
  · exact (List.length_filter_le _ _).trans (by simp)

theorem sum_le {α : Type} (xs : List α) (u v : α → Nat) (h : ∀ i, u i ≤ v i) :
    (xs.map u).sum ≤ (xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h i) ih

theorem total_counts (a : AcceptedFull) :
    a.summary.edges ≤ a.summary.expansion ∧ a.summary.cuts ≤ a.summary.expansion ∧
    a.summary.expansion ≤ a.caps.expansion := by
  rw [a.summary_exact.1]
  exact ⟨sum_le _ _ _ (edge_units a.marks.graph),sum_le _ _ _ (cut_units a),
    a.resource_bounds.2.2.2.2.2.2⟩

theorem increment {x : Nat} (hx : x ≤ 199999998) :
    (add (Int64.ofInt x) 1).map Int64.toInt = some ((x:Int)+1) := by
  have ex := add_exact (Int64.ofInt x) 1
  rw [repr64 (by unfold Fits; omega),show (1:Int64).toInt = 1 by rfl] at ex
  exact ex.mpr (by unfold Fits; omega)

theorem counters (a : AcceptedFull) (i : Fin a.marks.graph.n) :
    let r := a.marks.graph.table i
    (add (Int64.ofInt r.depth) 1).map Int64.toInt = some ((r.depth:Int)+1) ∧
    (∀ k, r.hit = some k → (add (Int64.ofInt k) 1).map Int64.toInt = some ((k:Int)+1)) ∧
    (∀ j ≤ a.summary.edges, (add (Int64.ofInt j) 1).map Int64.toInt = some ((j:Int)+1)) ∧
    (∀ j ≤ a.summary.cuts, (add (Int64.ofInt j) 1).map Int64.toInt = some ((j:Int)+1)) := by
  have hn := (ordered_count a).trans (budget a).headroom.2.1
  have he := (total_counts a).2.2.trans (budget a).expansion.2
  have hc := total_counts a
  exact ⟨increment ((discovery_lt _ i).le.trans hn),
    fun k hk => increment ((hit_lt _ i k hk).le.trans hn),
    fun _ h => increment (by omega),fun _ h => increment (by omega)⟩

end Renewal64
#print axioms Renewal64.checked_local
#print axioms Renewal64.rank_lt
#print axioms Renewal64.discovery_lt
#print axioms Renewal64.hit_lt
#print axioms Renewal64.lift_count
#print axioms Renewal64.ordered_count
#print axioms Renewal64.nonempty_count
#print axioms Renewal64.edge_units
#print axioms Renewal64.cut_units
#print axioms Renewal64.sum_le
#print axioms Renewal64.total_counts
#print axioms Renewal64.increment
#print axioms Renewal64.counters
