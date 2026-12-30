import QueueMarker

namespace Psc.QueueMarker
open Psc.RenewalReflection Psc.RenewalProducerRefinement Psc.RenewalFIFO Psc.Descendants

/-- The returned prefix is always genuine. Each resource refusal exhibits
a violation on actual reachable states. Fuel alone is inconclusive. -/
def Sound (s : Sigma) (S L : Nat) (a : Answer) : Prop :=
  a.order.Nodup ∧ a.order.toFinset = a.seen ∧ (↑a.seen : Set Pair) ⊆ normalizedCarrier s ∧
  match a.status with
  | .complete => (↑a.seen : Set Pair) = normalizedCarrier s
  | .states => ∃ d : Finset Pair, S < d.card ∧ (↑d : Set Pair) ⊆ normalizedCarrier s
  | .length => ∃ p ∈ bpaStatesNC s, L < p.1.length
  | .fuel => True

theorem full_sound (s : Sigma) (S L f : Nat) (w : Work) (h : Invariant s w) :
    Sound s S L (full s S L f w.seen w.revOrder w.queue) := by
  induction f generalizing w with
  | zero =>
    cases e : w.queue with
    | nil =>
      exact ⟨List.nodup_reverse.mpr h.unique,by simpa [full,answer] using h.same,
        fun p hp => h.known p hp,finished_exact s w h e⟩
    | cons p ps =>
      exact ⟨List.nodup_reverse.mpr h.unique,by simpa [full,answer] using h.same,
        fun q hq => h.known q hq,True.intro⟩
  | succ f ih =>
    cases e : w.queue with
    | nil =>
      exact ⟨List.nodup_reverse.mpr h.unique,by simpa [full,answer] using h.same,
        fun p hp => h.known p hp,finished_exact s w h e⟩
    | cons p ps =>
      have hn := h.pending p (by rw [e]; simp)
      rw [full]
      split
      · rename_i hp
        exact ih _ (skip_inv s w p ps h e hp)
      · rename_i hp
        split
        · split
          · exact ih _ (visit_inv s w p ps h e hp)
          · rename_i hL
            exact ⟨List.nodup_reverse.mpr h.unique,by simpa [answer] using h.same,fun q hq => h.known q hq,
              p,normalized_native s p hn,Nat.lt_of_not_ge hL⟩
        · rename_i hS
          refine ⟨List.nodup_reverse.mpr h.unique,by simpa [answer] using h.same,fun q hq => h.known q hq,
            insert p w.seen,?_,?_⟩
          · rw [Finset.card_insert_of_notMem hp]
            omega
          · intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hm
            · exact hn
            exact h.known q hm

theorem stream_sound (s : Sigma) (S L f : Nat) :
    Sound s S L (stream s S L f ∅ [] (pack L roots)) := by
  rw [stream_exact _ _ _ _ _ _ _ (by simp [Fits])]
  exact full_sound s S L f initial (initial_inv s)
end Psc.QueueMarker
