import DecodeCutMetadata
import DecodeRenewal

/-! Both independently verified projections are consumed from the same
literal JSONL stream and explicitly checked to have the same ordered
word pairs and substitution. The #721 modules are compiled from their
exact pinned candidate source; no duplicate native carrier definition. -/
namespace Psc.RenewalJoinedReflection
open Psc.RenewalCutReflection

structure AcceptedBoth where
  graph : Psc.RenewalReflection.AcceptedProjection
  cuts : AcceptedMetadata
  sameSigma : cuts.sigma = graph.sigma
  sameRows : cuts.rows.map Row.pair = graph.entries.map Psc.RenewalReflection.Entry.value

def decodeBoth (data source literal : String) : Except String AcceptedBoth := do
  let graph ← Psc.RenewalReflection.decodeChecked data source literal
  let cuts ← Psc.RenewalCutReflection.decodeChecked data source literal
  if hs : ∀ a : Fin 3, cuts.sigma a = graph.sigma a then
    if hr : cuts.rows.map Row.pair = graph.entries.map Psc.RenewalReflection.Entry.value then
      pure ⟨graph,cuts,funext hs,hr⟩
    else throw "ordered state projections disagree"
  else throw "literal substitution projections disagree"

/-- The metadata rows are precisely the actual native reachable carrier,
not just a supplied subset or forward-closed superset. -/
theorem AcceptedBoth.exactRows (a : AcceptedBoth) :
    {p | p ∈ a.cuts.rows.map Row.pair} = Psc.Descendants.bpaStatesNC a.graph.sigma := by
  rw [a.sameRows]
  exact a.graph.exact

theorem AcceptedBoth.reachable_metadata (a : AcceptedBoth) (p : Pair)
    (hp : p ∈ Psc.Descendants.bpaStatesNC a.graph.sigma) :
    ∃ r ∈ a.cuts.rows, r.pair = p ∧ Check a.graph.sigma p r.metadata := by
  rw [← a.exactRows] at hp
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hp
  refine ⟨r,hr,he,?_⟩
  rw [← a.sameSigma, ← he]
  exact a.cuts.row_exact r hr

/-- Every actual seed-reachable row has exact ordered metadata and all
literal proper zero returns; terminal identical-track states have no cuts. -/
theorem AcceptedBoth.reachable_complete_cuts (a : AcceptedBoth) (p : Pair)
    (hp : p ∈ Psc.Descendants.bpaStatesNC a.graph.sigma) :
    ∃ r ∈ a.cuts.rows, r.pair = p ∧ ∀ k : Nat,
      (∃ c ∈ r.metadata.cuts, c.position = k ∧ c.Valid a.graph.sigma p) ↔
      p.1 ≠ p.2 ∧ 0 < k ∧ k < (Psc.Binomial.subst a.graph.sigma p.1).length ∧
        Psc.Binomial.Equiv1 ((Psc.Binomial.subst a.graph.sigma p.1).take k)
          ((Psc.Binomial.subst a.graph.sigma p.2).take k) := by
  obtain ⟨r, hr, he, hcheck⟩ := a.reachable_metadata p hp
  exact ⟨r,hr,he,fun k => complete_cuts _ _ _ ((check_iff _ _ _).mpr hcheck) k⟩

end Psc.RenewalJoinedReflection

#print axioms Psc.RenewalJoinedReflection.AcceptedBoth.exactRows
#print axioms Psc.RenewalJoinedReflection.AcceptedBoth.reachable_metadata
#print axioms Psc.RenewalJoinedReflection.AcceptedBoth.reachable_complete_cuts
