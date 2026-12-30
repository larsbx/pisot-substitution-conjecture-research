import HeapScan
import QueueSafety

namespace Renewal64.Stream
open Memory Psc.Reduction Psc.Binomial Psc.RenewalProducerRefinement

theorem orient_eq (p : State) : orient p = normalize p := rfl

theorem norm_size {u v : Word} (h : u.length = v.length) :
    (normalize (u,v)).1.length = u.length := by
  unfold Psc.RenewalProducerRefinement.normalize
  split <;> simp [h]

theorem past {L : Nat} (u v x y : Word) (size : L < x.length) (eq : x.length = y.length) :
    cut L ((redAux x y u v).map normalize) = ([],true) := by
  induction u generalizing v x y with
  | nil =>
    have ne : ¬(x = [] ∧ y = []) := fun t => by simp [t.1] at size
    simp [redAux,ne,cut,norm_size eq,Nat.not_le_of_lt size]
  | cons a u ih =>
    cases v with
    | nil =>
      have ne : ¬(x = [] ∧ y = []) := fun t => by simp [t.1] at size
      simp [redAux,ne,cut,norm_size eq,Nat.not_le_of_lt size]
    | cons b v =>
      rw [redAux_cons_cons]
      have eq' : (x++[a]).length = (y++[b]).length := by simp [eq]
      have size' : L < (x++[a]).length := by simp; omega
      split
      · rw [List.map_cons,cut,norm_size eq',ite_eq_right (Nat.not_le_of_lt size')]
      · exact ih _ _ _ size' eq'

theorem cancel {x y u v : Word} (all : (x++u).Perm (y++v)) (block : x.Perm y) :
    u.Perm v := by
  apply List.perm_iff_count.mpr
  intro i
  have h := List.perm_iff_count.mp all i
  rwa [List.count_append,List.count_append,List.perm_iff_count.mp block i,Nat.add_right_inj] at h

def prepend (acc : List State) (p : List State × Bool) := (acc.reverse ++ p.1,p.2)

/-- The counter loop returns exactly the ordered short prefix. On excess
    this also shows why the unread suffix cannot change the verdict. -/
theorem scan_eq (L : Nat) (u v x y : Word) (c : Counter) (acc : List State) (r : Nat)
    (track : Tracks c x.reverse y.reverse) (same : x.length = y.length)
    (bound : x.length ≤ L) (all : (x.reverse++u).Perm (y.reverse++v))
    (clean : x.reverse.Perm y.reverse → x = [] ∧ y = []) :
    (scan L u v x y x.length c acc r).view =
      prepend acc (cut L ((redAux x.reverse y.reverse u v).map normalize)) := by
  have len := all.length_eq
  simp only [List.length_append,List.length_reverse,same,Nat.add_right_inj] at len
  induction u generalizing v x y c acc r with
  | nil =>
    cases v with
    | cons => simp at len
    | nil =>
      simp only [List.append_nil] at all
      obtain ⟨rfl,rfl⟩ := clean all
      simp [scan,Batch.view,redAux,prepend,cut]
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      have next := tracks_step track a b
      have eq : (x.reverse++[a]).length = (y.reverse++[b]).length := by simp [same]
      have full : ((x.reverse++[a])++u).Perm ((y.reverse++[b])++v) := by simpa
      rw [scan,redAux_cons_cons]
      by_cases stop : x.length = L
      · rw [ite_eq_left stop]
        have big : L < (x.reverse++[a]).length := by simp [stop]
        split
        · rw [List.map_cons,cut,norm_size eq,ite_eq_right (Nat.not_le_of_lt big)]
          simp [Batch.view,prepend]
        · rw [past _ _ _ _ big eq]
          simp [Batch.view,prepend]
      rw [ite_eq_right stop]
      have small : (x.reverse++[a]).length ≤ L := by simp; omega
      simp only [List.length_cons,Nat.succ.injEq] at len
      by_cases cutNow : (x.reverse++[a]).Perm (y.reverse++[b])
      · have cleared : Tracks (pair c a b) [].reverse [].reverse := by
          refine ⟨next.ok,fun i => ?_⟩
          rw [next.count,List.perm_iff_count.mp cutNow i]
          simp
        simp only [(closes next).mpr cutNow,ite_true,cutNow,List.map_cons]
        rw [cut,norm_size eq,ite_eq_left small]
        have recStep := ih v [] [] (pair c a b)
          (orient ((a::x).reverse,(b::y).reverse)::acc) (r+1)
          cleared rfl (Nat.zero_le _) (by simpa using cancel full cutNow)
          (by simp) len
        simpa [prepend,orient_eq] using recStep
      · have nz := mt (closes next).mp cutNow
        simp only [nz,cutNow,ite_false]
        have recStep := ih v (a::x) (b::y) (pair c a b) acc (r+1)
          (by simpa using next) (by simp [same]) (by simp; omega)
          (by simpa using full) (by simp [cutNow]) len
        simpa only [List.reverse_cons,List.length_cons] using recStep

theorem run_eq (L : Nat) (u v : Word) (bal : Equiv1 u v) :
    (run L u v).view = cut L ((red u v).map normalize) := by
  simpa [run,prepend,red] using
    scan_eq L u v [] [] zero [] 0 empty rfl (Nat.zero_le _)
      (by simpa using equiv1_iff_perm.mp bal) (by simp)

theorem streamed_eq (s : Sigma) (L : Nat) (p : State) (bal : Equiv1 p.1 p.2) :
    (children s L p).view = cut L (normRow s p) := by
  unfold children normRow Psc.RenewalReflection.terminalRow
  split
  · rfl
  · exact run_eq _ _ _ (equiv1_subst s bal)

end Renewal64.Stream
#print axioms Renewal64.Stream.orient_eq
#print axioms Renewal64.Stream.norm_size
#print axioms Renewal64.Stream.past
#print axioms Renewal64.Stream.cancel
#print axioms Renewal64.Stream.scan_eq
#print axioms Renewal64.Stream.run_eq
#print axioms Renewal64.Stream.streamed_eq
