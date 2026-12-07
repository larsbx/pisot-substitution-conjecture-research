/- Complete finite-degree interval certificate assembly from three
literal commuting path systems and their degree-one labels. -/
import C4WordLift
import C4WordOperators
import C4StackPathBinding

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4IntervalLabels
open Function Polynomial Module MonoidAlgebra
open Psc.C4CollaredSpectrum Psc.C4WordOperators Psc.C4TensorSpectrum
open Psc.C4TruncatedTop Psc.C4WordLift
open Psc.PeriodicPartnerStackWordRigidity Psc.PeriodicPartnerGradedLift
open Psc.C4StackPathBinding

/-- A ring homomorphism preserves literal path products even across
different universe levels. -/
theorem product_q {E : Type*} (n : ℕ) (g : E→C4TruncatedTop.PolyWord)
    (p : List E) :
    q n (pathProduct g p)=pathProduct (fun e=>q n (g e)) p := by
  induction p with
  | nil => exact map_one _
  | cons e p ih =>
    simp only [pathProduct,List.map_cons,List.prod_cons,map_mul] at ih ⊢
    rw [ih]

variable {C E : Type} [Fintype C] [DecidableEq C]
  [Fintype E] [DecidableEq E]
variable (M : Matrix (Fin 3) (Fin 3) ℚ)
variable (σ : Fin 3→List (Fin 3)) (f : C→List C) (g : E→List E)
variable (raw : C→List (Fin 3)) (stack : C→List E)

/-- All higher-degree polynomial identities are constructed from the
verified coherent labels. No polynomial labels, residuals or equality
of raw words are additional premises. The cutoff is chosen one degree
above the longer word, so even the empty-read boundary is covered. -/
theorem certificate_of_bases
    (hraw : ∀ c,(f c).flatMap raw=(raw c).flatMap σ)
    (hstack : ∀ c,(f c).flatMap stack=(stack c).flatMap g)
    (br : Fin 3→C4TruncatedTop.Trunc 1)
    (bc : C→C4TruncatedTop.Trunc 1)
    (bs : E→C4TruncatedTop.Trunc 1)
    (hr : Good M σ 1 br) (hc : Good M f 1 bc) (hs : Good M g 1 bs)
    (hr1 : ∀ a,q 1 (1+single (FreeMonoid.of a) 1)=br a)
    (hbr : ∀ c,pathProduct br (raw c)=bc c)
    (hbs : ∀ c,pathProduct bs (stack c)=bc c)
    (hcr : ∀ d≥2,IsCoprime (edgeOp ℚ σ).charpoly (tensorPower M d).charpoly)
    (hcc : ∀ d≥2,IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly)
    (hcs : ∀ d≥2,IsCoprime (edgeOp ℚ g).charpoly (tensorPower M d).charpoly)
    (u v : List (Fin 3)) (l r : List C)
    (hl : l.flatMap raw=u) (hr' : r.flatMap raw=v)
    (hshared : l.flatMap stack=r.flatMap stack) :
    Nonempty (IntervalCertificate u v) := by
  classical
  let n := max u.length v.length
  let lr := labels M σ br hr hcr n
  let ls := labels M g bs hs hcs n
  choose p hp using fun a=>Ideal.Quotient.mk_surjective (lr a)
  choose z hz using fun a=>Ideal.Quotient.mk_surjective (ls a)
  -- The witnesses above are representatives in the actual quotient,
  -- not unrelated formal series chosen independently on the paths.
  have hp' (a : Fin 3) : q (n+1) (p a)=lr a := hp a
  have hz' (a : E) : q (n+1) (z a)=ls a := hz a
  let k : Fin 3→C4TruncatedTop.PolyWord := fun a=>p a-1
  have hk (a : Fin 3) : Above 2 (k a-single (FreeMonoid.of a) 1) := by
    have he := label_representative_low M σ br hr hcr n a (p a)
      (1+single (FreeMonoid.of a) 1) (hp' a) (hr1 a)
    simpa [k,sub_sub] using he
  have hqk (a : Fin 3) : q (n+1) (1+k a)=lr a := by
    rw [show 1+k a=p a by dsimp [k];abel]
    exact hp' a
  have hbind (c : C) :
      Above (max u.length v.length+1)
        (pathProduct (fun a=>1+k a) (raw c)-pathProduct z (stack c)) := by
    have hR := labels_pullback M f σ raw hraw bc hc br hr hcc hcr hbr n c
    have hS := labels_pullback M f g stack hstack bc hc bs hs hcc hcs hbs n c
    have he : q (n+1) (pathProduct (fun a=>1+k a) (raw c)) =
        q (n+1) (pathProduct z (stack c)) := by
      rw [product_q,product_q,funext hqk,funext hz']
      exact hR.trans hS.symm
    exact ((q_eq_iff (n+1) _ _).mp he).mono (by dsimp [n];omega)
  exact ⟨⟨C,E,raw,stack,l,r,hl,hr',hshared,k,hk,z,hbind⟩⟩

end Psc.C4IntervalLabels
