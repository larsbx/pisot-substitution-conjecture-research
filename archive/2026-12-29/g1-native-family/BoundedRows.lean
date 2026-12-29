import QueueMarker

namespace Psc.QueueMarker
open Psc.RenewalReflection Psc.RenewalProducerRefinement Psc.RenewalFIFO
open Psc.Binomial Psc.Reduction

def identityImages : Sigma := fun a => [a]

theorem refusal_controls :
    (stream identityImages 0 1 1 ∅ [] (pack 1 roots)).status = .states ∧
    (stream identityImages 1 1 1 ∅ [] (pack 1 roots)).status = .length ∧
    (stream identityImages 3 2 2 ∅ [] (pack 2 roots)).status = .fuel ∧
    (stream identityImages 2 2 8 ∅ [] (pack 2 roots)).status = .states ∧
    (stream identityImages 3 2 6 ∅ [] (pack 2 roots)).status = .complete ∧
    (stream identityImages 3 2 6 ∅ [] (pack 2 roots)).order = roots ∧
    (bounded 1 [] [] [0,1,2,0] [0,2,1,0]).front = [([0],[0])] ∧
    (bounded 1 [] [] [0,1,2,0] [0,2,1,0]).blocked = true ∧
    (children identityImages 1 ([0],[0])).front = [] := by decide +kernel

end Psc.QueueMarker
