/- The surjectivity half of H4's inflation hypothesis follows on a primitive
   expansive length-substitution hull. Recognition (injectivity) is not
   silently imported, and remains a separate premise. -/
import PscVerif.PeriodicPartnerHullNonempty
import PscVerif.PeriodicPartnerHullPatches
import PscVerif.PeriodicPartnerDesubContinuity

set_option autoImplicit false

namespace Psc.H4PrimitiveOnto

open Function Set Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Use the actual legal nonempty hull, closed inflation image and placed
    recurrence to desubstitute every hull tiling. -/
theorem inflateH_surjective_of_placed_primitive
    (S : LengthSubst α) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) :
    Surjective (inflateH (S:=S)) := by
  obtain ⟨V⟩ := S.hull_nonempty hβ
  have hc : IsClosed (range (inflateH (S:=S))) := by
    simpa only [Set.image_univ] using
      (Psc.PeriodicPartnerDesubContinuity.isClosedMap_inflateH (S:=S) _ isClosed_univ)
  intro T
  apply (show closure (range (inflateH (S:=S))) ⊆ range (inflateH (S:=S))
    from hc.closure_subset_iff.mpr subset_rfl)
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨n, hn⟩ := (S.mem_nhds_iff_exists_agreement_subset T W).mp hW
  obtain ⟨t, ht⟩ := S.window_occurs hβ.le hprim (inflateH V) T n
  have hm : inflateH (translate (t / S.β) V) = translate t (inflateH V) := by
    rw [inflateH_translate, mul_div_cancel₀ t S.β_pos.ne']
  exact ⟨translate t (inflateH V), hn ht, ⟨translate (t / S.β) V, hm⟩⟩

/-- Only the injective recognition half remains to be supplied. -/
theorem inflateH_bijective_of_recognizable
    (S : LengthSubst α) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (hR : Injective (inflateH (S:=S))) :
    Bijective (inflateH (S:=S)) :=
  ⟨hR, inflateH_surjective_of_placed_primitive S hβ hprim⟩

end Psc.H4PrimitiveOnto
