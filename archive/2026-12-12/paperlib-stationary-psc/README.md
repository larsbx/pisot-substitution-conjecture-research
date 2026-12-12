# Pinned PaperLib stationary PSC import

**Status:** external theorem's source pins verified; candidate source-bound adapter awaiting hosted replay. Read the [source and status audit](../../../docs/psc-external-closure-2026-12-12.md).

This file imports the actual theorem in the external pinned Lean 4.36.0 workspace and uses actual PSC Binomial/Incidence modules recompiled at that toolchain. It does not add a dependency to PscVerif's 4.34.0-rc2 build, introduce axioms, or silently identify the two dynamical object definitions. The workflow fetches Mathlib dependency cache only and builds the PaperLib target closure from pinned source, then requires exactly 15 named standard-only receipts and the asymmetric incidence negative control.

The resulting candidate endpoint is stationary spectral PDS on PaperLib's symbolic and suspension objects, using PSC's actual incidence and literal words. The next obligations are native hull/action/invariant measure correspondence and source-bound downstream witnesses. No constructive, C4, or nonstationary promotion.
