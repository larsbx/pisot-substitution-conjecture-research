import Containers
namespace Renewal64.Containers
open Memory Psc.RenewalFIFO Psc.RenewalProducerRefinement Psc.SerializedRenewal

def discover (s : Sigma) (S L fuel : Nat) :=
  generate s S L fuel start ⟨roots.toArray,0⟩

theorem discover_eq (s : Sigma) (S L fuel : Nat) :
    result (discover s S L fuel) = run s S L fuel initial ∧
    ∀ z, discover s S L fuel = some z → Indexed z.1 := by
  have h := generate_eq s S L fuel start ⟨roots.toArray,0⟩ empty_index (by simp [start])
  have e : view start ⟨roots.toArray,0⟩ = initial := by simp [view,start,Buffer.tail,initial]
  rw [e] at h
  exact h

theorem refused_iff (s : Sigma) (S L fuel : Nat) :
    discover s S L fuel = none ↔ run s S L fuel initial = none := by
  rw [← (discover_eq s S L fuel).1]
  cases discover s S L fuel <;> simp [result]

/-- No receipt is required. A finite covering set suffices and duplicate
    child occurrences are charged in full. -/
theorem container_complete (s : Sigma) (D : Finset State) (S L : Nat)
    (cover : normalizedCarrier s ⊆ (↑D : Set State)) (size : D.card ≤ S)
    (short : ∀ p ∈ D, p.1.length ≤ L) :
    ∃ p q, discover s S L (3+D.card*(L*width s+1)) = some (p,q) ∧
      Indexed p ∧ q.tail = [] ∧ (↑p.data.toList.toFinset : Set State) = normalizedCarrier s := by
  have bound : ∀ p ∈ D, (normRow s p).length ≤ L*width s+1 := by
    intro p hp
    simpa using sum_rows s L [p] (by simpa using short p hp)
  obtain ⟨out,done,all⟩ := sufficient_caps s D S L _ cover size short bound
  obtain ⟨_,_,finished⟩ := run_sound _ _ _ _ _ _ (initial_inv _) (by
    simp [Psc.RenewalFIFO.Caps,initial]) done
  obtain ⟨runEq,index⟩ := discover_eq s S L (3+D.card*(L*width s+1))
  rw [done] at runEq
  cases h : discover s S L (3+D.card*(L*width s+1)) with
  | none => rw [h] at runEq; contradiction
  | some z =>
    obtain ⟨p,q⟩ := z
    rw [h] at runEq
    have eq : view p q = out := Option.some.inj runEq
    rw [← eq] at all finished
    exact ⟨p,q,rfl,index _ h,finished,all⟩

theorem fuel_fits {S L E M : Nat} (h : Budget S L E M) (n : Nat) (size : n ≤ S) :
    (Int64.ofInt (3+n*(L*M+1) : Nat)).toInt = ((3+n*(L*M+1) : Nat) : Int) := by
  have cap := h.headroom.1
  have le := Nat.mul_le_mul_right (L*M+1) size
  have lim : 3+n*(L*M+1) ≤ 9999999900000003 := Nat.le_trans (Nat.add_le_add (Nat.le_refl 3) le) cap
  generalize 3+n*(L*M+1) = k at lim ⊢
  exact repr64 (by unfold Fits; omega)

end Renewal64.Containers
#print axioms Renewal64.Containers.discover_eq
#print axioms Renewal64.Containers.refused_iff
#print axioms Renewal64.Containers.container_complete
#print axioms Renewal64.Containers.fuel_fits
