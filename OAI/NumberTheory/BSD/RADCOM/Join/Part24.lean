/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Lean
public import OAI.NumberTheory.BSD.RADCOM.ShortRank
import OAI.NumberTheory.BSD.RADCOM.C02.ApproximationProof
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Casting
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Encode
import OAI.NumberTheory.BSD.RADCOM.C02.Book.EnterStage
import OAI.NumberTheory.BSD.RADCOM.C02.Book.LimitBook
import OAI.NumberTheory.BSD.RADCOM.C02.Book.TransportBook
import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Arithmetic
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Double
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Drift
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Economics
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Produce
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Secant
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Sound
import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Tour
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.CopyGroup
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Price
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Trees
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendPay
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.CellProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Residue
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Drop.Grow
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Garden
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Harvest
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Bound
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Optimal
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Cold
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.LandingProof
import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Focus
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Decode
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Ink
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Keep
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Launch
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Sources
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cellar
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.MomentProof
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Realize
import OAI.NumberTheory.BSD.RADCOM.C02.PP.Finish
import OAI.NumberTheory.BSD.RADCOM.C02.Panorama
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Apartment
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Foundry
import OAI.NumberTheory.BSD.RADCOM.C02.Print.PaintDistance
import OAI.NumberTheory.BSD.RADCOM.C02.ProveEnhanced
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Stage
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.DensityProof
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.MaterialProof
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Play
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.RecordsProof
import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.PanelProof
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.VictoryProof
import OAI.NumberTheory.BSD.RADCOM.C02.SepNeutral
import OAI.NumberTheory.BSD.RADCOM.C02.SepUP
import OAI.NumberTheory.BSD.RADCOM.C02.Slide.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Calibrate
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Slice.Stage
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Transfer
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Assembly
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact.Representation
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxLaws
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetProviders
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowProviders
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Make.Service
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Reduction
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Exists
import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Service
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Assembly
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagRules
import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Specialization
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.AxisImageProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.CoreProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HWallsProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetFinish
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.KitProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ShortenProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.CompanyProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.ConstructionProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.PairProof
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CastRx
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LimitCoords
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiveProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PricingProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.ShorteningProof
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Provider
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.DetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.FreezeProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.RayProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.TheoryProof
import OAI.NumberTheory.BSD.RADCOM.C04.Workshop
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Assembly
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Joint
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Close
import OAI.NumberTheory.BSD.RADCOM.C06.StageProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine.Via
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.UnfreezeProof
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Assemble
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Finish
import OAI.NumberTheory.BSD.RADCOM.C07.B.Joint.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.MaskTheory
import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Vertical
import OAI.NumberTheory.BSD.RADCOM.C07.B.Two.Reduction
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Assembly
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.FrameProof
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Assembly
import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Build
import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Main
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.D.RawProof
import OAI.NumberTheory.BSD.RADCOM.C07.D.StageProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal.Calibration
import OAI.NumberTheory.BSD.RADCOM.C07.E.CollisionLoss
import OAI.NumberTheory.BSD.RADCOM.C07.E.InputProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.KDProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.PushProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Separation
import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Phase
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Assembly
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Padding
import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.GearProof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawProof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableProof
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Combine
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SpineBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueBuild
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Numeric
import OAI.NumberTheory.BSD.RADCOM.C09.Stage
import OAI.NumberTheory.BSD.RADCOM.C09.Star.PanProof
import OAI.NumberTheory.BSD.RADCOM.C09.Star.SHService
import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Wiring
import OAI.NumberTheory.BSD.RADCOM.C11.Spine
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Amplification
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Audit
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Balance
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Calibration
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Knot
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Variational
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.RichProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Run
import OAI.NumberTheory.BSD.RADCOM.C12.Install
import OAI.NumberTheory.BSD.RADCOM.C12.StageProof
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Service
import OAI.NumberTheory.BSD.RADCOM.C13.Assembly
import OAI.NumberTheory.BSD.RADCOM.C13.AxisSetup
import OAI.NumberTheory.BSD.RADCOM.C13.Bank.Proof
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Tiles
import OAI.NumberTheory.BSD.RADCOM.C13.Match.Comparison
import OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Conclusion
import OAI.NumberTheory.BSD.RADCOM.C14.Back.LocalKit
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Impact
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.PrimitiveProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.ReceptionProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.SurvivalProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Wave
import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Dictionary
import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Paired
import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Affordable
import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Redeem
import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Rigidity
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Collision
import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Assembly
import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Provider
import OAI.NumberTheory.BSD.RADCOM.C15.AlignProof
import OAI.NumberTheory.BSD.RADCOM.C15.StageProof
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Kit
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Mirror
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskeringService
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeProvider
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Existence
import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeProvider
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Diagram
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathProvider
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Detect
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Horizontal
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Literal
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Finish
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.BaseChange
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Conclusion
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Inputs
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Generic
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Lift
import OAI.NumberTheory.EllipticRank.Main
import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Realize
import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Trim
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Compact
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Saturation
import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Return
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ConstSpect
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NProof
import OAI.NumberTheory.BSD.RADCOM.Hub.Spine
import OAI.NumberTheory.BSD.RADCOM.IsoSat.Conclusion
import OAI.NumberTheory.BSD.RADCOM.LitMult.Proof
import OAI.NumberTheory.BSD.RADCOM.MRP.Projection
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Estimate
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Laws
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.SelectionProof
import OAI.NumberTheory.BSD.RADCOM.Mix.Construction
import OAI.NumberTheory.BSD.RADCOM.Mix.DisplaceProof
import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySlope
import OAI.NumberTheory.BSD.RADCOM.Mix.MarkerProof
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketProof
import OAI.NumberTheory.BSD.RADCOM.Mix.ShearProof
import OAI.NumberTheory.BSD.RADCOM.Mix.TransferProof
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Laws
import OAI.NumberTheory.BSD.RADCOM.Pencil.Steps
import OAI.NumberTheory.BSD.RADCOM.Pencil.WordFamily
import OAI.NumberTheory.BSD.RADCOM.Pressure.Tensor
import OAI.NumberTheory.BSD.RADCOM.ST.CheapProof
import OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Provide
import OAI.NumberTheory.BSD.RADCOM.ST.Finish
import OAI.NumberTheory.BSD.RADCOM.ST.Upgrade
import OAI.NumberTheory.HeckeWeil.AR.ProductProof
import OAI.NumberTheory.HeckeWeil.AR.Recognition
import OAI.NumberTheory.HeckeWeil.AR.RescaleCost
import OAI.NumberTheory.HeckeWeil.AR.Revaluation
import OAI.NumberTheory.HeckeWeil.AR.ScoreProof
import OAI.NumberTheory.HeckeWeil.AR.Transverse
import OAI.NumberTheory.HeckeWeil.G.ResetProof
import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Collision

/-!
# Vanishing gives points on short models

Each block lists the lemmas that supply the requested interfaces. Recurring
intermediate results have names so later stages can share their proofs.
-/

namespace OAI.NumberTheory.BSD.RADCOM

open Lean Meta Elab Term in
/--
Match each requested proposition to the theorem providing it. Every argument is
another proposition in the same finite list. The kernel checks the resulting application.
-/
private meta partial def provide (ps : NameMap Name) (goal : Expr) : MetaM Expr := do
  let goal ← instantiateMVars goal
  let some key := goal.getAppFn.constName?
    | throwError "Expected a named goal, got {goal}"
  let some name := ps.find? key
    | throwError "Missing provider for {goal}"
  let f ← mkConstWithFreshMVarLevels name
  let (args, _, result) ← forallMetaTelescope (← inferType f)
  unless ← isDefEq result goal do
    throwError "{name} cannot provide {goal}"
  for a in args do
    unless ← a.mvarId!.isAssigned do
      a.mvarId!.assign (← provide (ps.erase key) (← inferType a))
  instantiateMVars (mkAppN f args)

local syntax (name := fromProviders) "from_providers " ident+ : term

open Lean Meta Elab Term in
@[local term_elab fromProviders]
private meta def assemble : TermElab := fun stx goal? => do
  let some goal := goal?
    | throwPostpone
  let ids := stx[1].getArgs
  let mut ps : NameMap Name := {}
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let key ←
      forallTelescope (← getConstInfo n).type fun _ t => do
        let some k := t.getAppFn.constName?
          | throwErrorAt id "Expected a named proposition"
        pure k
    if ps.contains key then throwErrorAt id "Two providers for {key}"
    ps := ps.insert key n
  provide ps goal

theorem Join.HW.AR.RecognitionAPI.{u} : HeckeWeil.AR.RecognitionAPI.{u} :=
  from_providers HeckeWeil.AR.recognitionAPI

theorem Join.Dusk.CellAPI : Dusk.CellAPI :=
  from_providers Dusk.Inner.cells Witt.rowAPI Witt.transferAPI

theorem Join.Dusk.BranchAPI : Dusk.BranchAPI :=
  from_providers Dusk.Down.branchService Witt.jetRowAPI Rostrum.prism Dusk.pay_api
    Join.Dusk.CellAPI Witt.rowAPI Dusk.digit_api

theorem Join.Rostrum.MarketTheorem : Rostrum.MarketTheorem :=
  from_providers Rostrum.marketTheorem Rostrum.backend Rostrum.Winery.provide Rostrum.wapi
    Rostrum.prism Join.Dusk.CellAPI Dusk.digit_api Join.Dusk.BranchAPI Witt.jetForceAPI
    Witt.jetRowAPI Rostrum.Bureau.panorama Fan.density_service Rostrum.supplied

theorem Join.CT.SlideAPI : CT.SlideAPI :=
  from_providers CT.slide_provider Fan.density_service Join.Dusk.CellAPI Dusk.digit_api
    Join.Dusk.BranchAPI

theorem Join.CT.TradeAPI : CT.TradeAPI :=
  from_providers CT.tradeProof CT.wardAPI CT.weatherAPI CT.doubleAPI CT.economics CT.secantAPI
    CT.produce Join.Dusk.BranchAPI Dusk.digit_api Join.Dusk.CellAPI Join.CT.SlideAPI

theorem Join.CT.ArithmeticAPI : CT.ArithmeticAPI :=
  @CT.arithmeticAPI TPM.supply @TPM.LandingProof.provide Stamp.coldTransfer
    Join.Rostrum.MarketTheorem
    (@CT.Deliver.delivery Join.CT.TradeAPI Charge.charge @Stamp.ticketRegularity)
    Join.CT.TradeAPI Join.Dusk.BranchAPI Join.CT.SlideAPI

theorem Join.Rays.Material : Rays.Material :=
  from_providers Rays.material_service Fan.density_service Join.Dusk.CellAPI Dusk.digit_api
    Join.Dusk.BranchAPI Witt.rowAPI Witt.digitAPI Rostrum.prism Witt.jetRowAPI Dusk.Inner.residues
    Dusk.pay_api Dusk.provideAskCopy Dusk.Down.askCostService

theorem Join.C02.Opening : C02.Opening :=
  from_providers CT.opening Sep.victoryAPI Sep.panelAPI
    Sep.Hall.segment_api Join.CT.ArithmeticAPI Print.printers Print.Table.factory
    Moment.Glue.api Moment.momentGoal HeckeWeil.AR.displAPI HeckeWeil.AR.revalAPI
    HeckeWeil.AR.productDisplAPI PP.Target.realizes Print.saneGoal Stamp.transfer
    Stamp.sliceAPI Stamp.readout HeckeWeil.AR.strikeAPI Print.paintLawsAPI Print.paintDistAPI
    CT.radio Rays.play
    Rays.deliverRecords Join.Rays.Material Witt.digitAPI Graph.Song.sampleGoal Print.apartment
    Enlarge.provideEnlargeAPI Enlarge.provideRaising
    Enlarge.providePlanting Enlarge.provideCombining Enlarge.provideAssignment
    Enlarge.provideTransfer

theorem Join.C04.PairSupply : @C04.Join.PairSupply Join.HW.AR.RecognitionAPI.{1} :=
  from_providers C04.Join.pairSupply Join.HW.AR.RecognitionAPI HeckeWeil.AR.strikeAPI
    HeckeWeil.AR.instAngleAPI logChebot Jet.geometryAPI HeckeWeil.AR.cutAPI C04.Join.company
    HeckeWeil.AR.scoreAPI HeckeWeil.AR.displAPI Tape.approximation Witt.digitAPI Rostrum.prism
    HeckeWeil.AR.rescaleAPI HeckeWeil.G.resetAPI HeckeWeil.AR.transverseAPI C02.Gaussian.Focus.api
    C02.festival Join.C02.Opening C02.Sync.sync C02.Sync.core First.Workshop.factory
    HeckeWeil.Ent.Both.provide BookData.creation HeckeWeil.AR.productDisplAPI

theorem Join.Carpet.RealizationTheory : Carpet.RealizationTheory :=
  from_providers Carpet.realizationService Builder.whiskering_available Sheet.freeReplacement
    Envelope.available

theorem Join.Coh.ComparisonTheory : Coh.ComparisonTheory :=
  from_providers Coh.Comparison.theory Coh.genericViaTheory Builder.whiskering_available

theorem Join.Coh.Limit.Theory.{u} : Coh.Limit.Theory.{u} :=
  from_providers Coh.Limit.theory Envelope.available Sheet.freeReplacement

theorem Join.SlotTheory : SlotTheory := provideSlotTheory

theorem Join.PhaseRF.KernelTheory : PhaseRF.KernelTheory :=
  from_providers PhaseRF.kernelTheory Join.SlotTheory

theorem Join.PhaseRF.PrSlotTheory : PhaseRF.PrSlotTheory :=
  from_providers PhaseRF.prSlotTheory Join.PhaseRF.KernelTheory

theorem Join.ST.UpgradeService : @ST.UpgradeService Coh.Place.Evaluation.eval :=
  from_providers ST.upgrade Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
    Join.PhaseRF.PrSlotTheory ST.cheapProof Join.SlotTheory

theorem Join.C08.PhasePriceTheory : @C08.PhasePriceTheory Coh.Place.Evaluation.eval :=
  from_providers C08.phasePriceTheory Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
    PhaseRF.inputThm Join.SlotTheory Join.ST.UpgradeService

theorem Join.RestrictionTheory : RestrictionTheory :=
  from_providers restrictionTheory rfTransport rTheory Join.SlotTheory
    Coh.kdTheory Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory Join.ST.UpgradeService
    Join.C08.PhasePriceTheory

theorem Join.JetLaw : JetLaw := from_providers JetProof.provideJetLaw

theorem Join.Coh.ReturnTheory.{u} : Coh.ReturnTheory.{u} :=
  from_providers Coh.provideReturnTheory Coh.provideConstSpect Sheet.upTheory
    Join.Coh.Limit.Theory

theorem Join.C04.Construction : C04.Construction :=
  from_providers C04.construction Join.HW.AR.RecognitionAPI Join.C04.PairSupply
    C04.Lift.receive_service C04.Lift.receiveComponent_service C03.Casting.theory
    HeckeWeil.AR.cutAPI C02.Cell.exactTheory Join.Carpet.RealizationTheory Graph.castGoal
    Graph.decode BookData.casting HeckeWeil.AR.strikeAPI Sep.casting_proof HeckeWeil.AR.scoreAPI
    HeckeWeil.AR.rescaleAPI Coh.provideTrim Coh.Alias.provideAliasTheory Join.Coh.ComparisonTheory
    Coh.Alias.provideBase Sheet.freeReplacement Coh.Alias.reflection Coh.Alias.spectators
    Coh.provide_weakTrim Coh.provide_hull Sheet.upTheory Join.Coh.Limit.Theory Sep.keepLimit
    Sep.transfer_proof Sep.upTransfer_proof BookData.compact BookData.keep C04.Lift.outer_service
    Join.RestrictionTheory Join.SlotTheory Join.JetLaw Coh.provideSaturation
    Coh.Ink.provideCompactness Positive.Theory.positiveLemma Join.Coh.ReturnTheory Sep.keep

theorem Join.LitMult.Arithmetic : LitMult.Arithmetic := from_providers LitMult.arithmetic

theorem Join.WallDetTheory : WallDetTheory :=
  from_providers wall_det_theory wall_freeze_theory wall_ray_theory

theorem Join.PacketRF.Pricing : PacketRF.Pricing :=
  from_providers PacketRF.pricing Join.SlotTheory PacketRF.shortening wall_theory
    Join.WallDetTheory

theorem Join.C05.Coupling : @C05.Coupling Sheet.upTheory :=
  from_providers C05.coupling Sheet.upTheory MRP.recordLaws MRP.recordEstimate MRP.projection
    MRP.recordSelection wall_freeze_theory wall_ray_theory Sep.transfer_proof

theorem Join.C06.Transfer.MachineTheory : @C06.Transfer.MachineTheory Sheet.upTheory :=
  from_providers C06.Transfer.machineTheory Sheet.upTheory Join.Coh.Limit.Theory
    Join.Coh.ReturnTheory rLimitTheory Join.RestrictionTheory rfUITheory Join.SlotTheory
    Coh.kdTheory Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory Join.ST.UpgradeService
    Join.C08.PhasePriceTheory Join.JetLaw Join.PacketRF.Pricing

theorem Join.Pen.Laws : Pen.Laws := from_providers Pen.laws Pen.steps

theorem Join.Coh.HorizontalAPI : Coh.HorizontalAPI :=
  from_providers HFrame.horizontalAPI HFrame.kit

theorem Join.Tower.BaseMultAPI : Tower.BaseMultAPI := from_providers LitMult.baseMultAPI

theorem Join.Coh.MarkerAPI : Coh.MarkerAPI :=
  from_providers HFrame.MarkerProof.markerAPI Join.Coh.HorizontalAPI HFrame.kit
    Join.LitMult.Arithmetic Join.Tower.BaseMultAPI

theorem Join.VMark.JointTheory : VMark.JointTheory :=
  from_providers VMark.jointTheory Join.Pen.Laws Join.Coh.MarkerAPI

theorem Join.LitMult.WallGeometry : LitMult.WallGeometry :=
  from_providers LitKernel.wallGeometry Join.LitMult.Arithmetic

theorem Join.Coh.HWallsAPI : Coh.HWallsAPI :=
  from_providers Coh.hwallsAPI Join.Coh.HorizontalAPI Join.LitMult.Arithmetic
    Join.LitMult.WallGeometry Join.WallDetTheory

theorem Join.Coh.HJetAPI : Coh.HJetAPI :=
  from_providers Coh.hJetAPI Join.LitMult.Arithmetic Join.LitMult.WallGeometry
    Join.Tower.BaseMultAPI Join.Coh.MarkerAPI HFrame.axisImageAPI HFrame.kit Join.Coh.HWallsAPI
    Join.JetLaw

theorem Join.Coh.JetShortenAPI : Coh.JetShortenAPI :=
  from_providers Coh.jetShortenAPI Join.LitMult.Arithmetic Join.JetLaw Join.Coh.MarkerAPI
    Join.Coh.HJetAPI Join.Coh.HWallsAPI

theorem Join.Cones.LoomTheory : Cones.LoomTheory :=
  from_providers Cones.loomTheory Join.PacketRF.Pricing Join.Coh.HorizontalAPI Join.Coh.HJetAPI
    Join.Coh.JetShortenAPI Join.Coh.HWallsAPI

theorem Join.VMark.PECTheory : VMark.PECTheory :=
  from_providers VMark.Paint.theory Join.VMark.JointTheory Join.Coh.MarkerAPI
    Join.Cones.LoomTheory Join.Coh.HJetAPI Join.Coh.HWallsAPI Join.Tower.BaseMultAPI
    Join.LitMult.Arithmetic Join.Pen.Laws

theorem Join.SplittingTheory : SplittingTheory :=
  from_providers Split.splittingTheory Sheet.upTheory Join.Coh.Limit.Theory Join.Coh.ReturnTheory
    Join.Coh.ComparisonTheory Join.Carpet.RealizationTheory

theorem Join.C06.Stage : C06.Stage :=
  from_providers C06.stage Sheet.upTheory Coh.nSatTheory Join.Coh.Limit.Theory
    Join.Coh.ReturnTheory Join.LitMult.Arithmetic C06.Transfer.by_rounds
    Builder.whiskering_available Join.WallDetTheory Join.JetLaw Join.PacketRF.Pricing wall_theory
    Join.C05.Coupling wall_freeze_theory wall_ray_theory Join.C06.Transfer.MachineTheory
    PacketRF.shortening PacketRF.vMarkSeed Join.Pen.Laws Paired.proveTheory Pen.steps
    Paired.Stage.proveTheory Join.VMark.JointTheory Join.VMark.PECTheory SecondDiff.twoPair
    Join.Cones.LoomTheory Join.Tower.BaseMultAPI Join.Coh.MarkerAPI Join.Coh.HJetAPI
    Join.Coh.HorizontalAPI Join.SlotTheory Paired.proveClearTheory Paired.proveAntiTheory
    Coh.Place.Evaluation.eval Join.Coh.HWallsAPI Join.SplittingTheory SF.jointTheory
    Pen.wordService

theorem Join.PhaseV.MaskTheory : PhaseV.MaskTheory :=
  from_providers PhaseV.maskTheory Join.Pen.Laws Join.Coh.HJetAPI
    Join.Coh.HorizontalAPI Join.VMark.JointTheory Join.VMark.PECTheory

theorem Join.Trials.BatchService : Trials.BatchService :=
  from_providers Trials.batchService Join.Cones.LoomTheory Trials.Kit.frameLaw
    Join.VMark.JointTheory Join.Coh.MarkerAPI Join.Pen.Laws Join.VMark.PECTheory
    Join.Coh.HJetAPI Eul.gramTheory SecondDiff.twoPair Pen.steps
    Join.LitMult.Arithmetic Join.Tower.BaseMultAPI Join.JetLaw Join.PacketRF.Pricing
    Cones.CostProof.provide Join.SlotTheory PacketRF.shortening
    wall_theory Join.WallDetTheory Join.PhaseV.MaskTheory

theorem Join.PhaseRF.PushThm : @PhaseRF.PushThm Coh.Place.Evaluation.eval :=
  from_providers PhaseRF.pushService Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
    tensorPressureTheory

theorem Join.C07.Stage : @C07.Stage Coh.Place.Evaluation.eval :=
  from_providers C07.stage Coh.Place.Evaluation.eval Trials.Rig.rawThm Join.Trials.BatchService
    C06.Transfer.unfreeze Sheet.upTheory Join.C06.Transfer.MachineTheory Join.JetLaw
    PacketRF.vMarkSeed Join.Pen.Laws Join.WallDetTheory PacketRF.shortening wall_theory
    Join.PhaseV.MaskTheory Eul.gramTheory Trials.separation
    Join.PhaseRF.KernelTheory Join.SlotTheory Join.PhaseRF.PrSlotTheory Braid.crossingTheory
    Join.Coh.MarkerAPI Join.Coh.HWallsAPI Join.Coh.HJetAPI Join.Tower.BaseMultAPI
    Join.LitMult.Arithmetic Coh.Place.Evaluation.evalFlat Join.VMark.JointTheory
    Join.VMark.PECTheory VMark.verticalTheory Pen.steps PhaseV.RebaseTheory.built Rot.unaryTheory
    Coh.nSatTheory Join.Coh.Limit.Theory Join.Coh.ReturnTheory Rot.rfRotation ST.Coset.provide
    ST.cheapProof Join.ST.UpgradeService ST.finish Join.PhaseRF.PushThm rfTransport

theorem Join.C10.Spine : @C10.Spine Sheet.upTheory :=
  from_providers C10.spine Sheet.upTheory tensorPressureTheory Join.Coh.Limit.Theory
    Coh.Limit.FlattenProof.flattenTheory Variation.matcher Variation.auditBound
    Variation.variational Variation.knotTheorem Variation.finiteBalance Variation.calc_service
    Variation.amplification MRP.recordLaws MRP.recordEstimate MRP.projection MRP.recordSelection
    C11.GridRich.gridRich_service

theorem Join.C11EC.CodeFacts : C11EC.CodeFacts := from_providers C11EC.provide_codeFacts

theorem Join.C11EC.PathFacts : C11EC.PathFacts := from_providers C11EC.provide_pathFacts

theorem Join.C11.Stage : C11.Stage :=
  from_providers C11.stage Join.Coh.Limit.Theory Coh.Limit.FlattenProof.flattenTheory
    Sheet.upTheory Diag.Padding.padTheory Join.C11EC.CodeFacts Join.C11EC.PathFacts
    C11EC.provide_incidenceFacts tensorPressureTheory

theorem Join.C12.Stage : C12.Stage :=
  from_providers C12.stage C12.calibration tensorPressureTheory Join.Pen.Laws Eul.gramTheory
    Renew.extensionTheory Diag.Padding.padTheory Renew.abilityTheory Renew.hatTheory
    Coh.Place.Evaluation.eval Join.ST.UpgradeService Join.PhaseRF.KernelTheory
    Join.PhaseRF.PrSlotTheory PhaseRF.inputThm Join.SlotTheory Join.C08.PhasePriceTheory
    Renew.StableProof.stableRankTheory Renew.rawTheory rfUITheory Coh.kdTheory
    Join.PhaseRF.PushThm

theorem Join.Sheet.BackAPI : Sheet.BackAPI :=
  from_providers Sheet.BackAPI.proved Builder.mirrorExists

theorem Join.Mix.PacketAPI : Mix.PacketAPI :=
  from_providers Mix.packetAPI Join.LitMult.Arithmetic Join.Sheet.BackAPI

theorem Join.Mix.MarkerAPI : Mix.MarkerAPI :=
  from_providers Mix.markerAPI Join.Coh.HJetAPI Join.Coh.HorizontalAPI Join.Mix.PacketAPI
    Join.LitMult.Arithmetic

theorem Join.PhaseV.ProfileTheory : PhaseV.ProfileTheory :=
  from_providers PhaseV.profileTheory Join.Pen.Laws Eul.gramTheory Join.VMark.JointTheory
    Join.VMark.PECTheory Join.PhaseV.MaskTheory Join.PhaseRF.KernelTheory

theorem Join.C13.Stage : C13.Stage :=
  from_providers C13.stage Mix.construction Join.Coh.MarkerAPI Join.Tower.BaseMultAPI
    Join.Pen.Laws Pen.wordService Join.Coh.HorizontalAPI Mix.EnergySlope.energyService Pen.steps
    Mix.transferAPI C13.Match.comparison Join.LitMult.Arithmetic Join.Coh.HWallsAPI C13.translate
    C13.Opening.openBank Join.SlotTheory rfTransport Join.JetLaw Join.PacketRF.Pricing
    PacketRF.shortening wall_theory Join.WallDetTheory VMark.verticalTheory Join.VMark.JointTheory
    Join.VMark.PECTheory Join.Cones.LoomTheory Join.Mix.MarkerAPI Join.Mix.PacketAPI Mix.displaceAPI
    Join.Sheet.BackAPI C13.Cube.Grading.grade Coh.Place.Evaluation.eval Eul.gramTheory
    C13.Cube.Grading.tilingTheory Join.C08.PhasePriceTheory Join.PhaseRF.KernelTheory
    Join.PhaseRF.PushThm Join.PhaseV.ProfileTheory Join.Coh.HJetAPI Join.PhaseRF.PrSlotTheory
    Cones.CostProof.provide C13.Amp.provide C13.Vertical.serviceProof Join.PhaseV.MaskTheory

theorem Join.Coh.BackLocal : Coh.BackLocal := from_providers Coh.BackLocal.proved Join.Sheet.BackAPI

theorem Join.C14.DrumAPI : C14.DrumAPI :=
  from_providers C14.drumAPI Join.Sheet.BackAPI Join.Coh.BackLocal Join.SlotTheory

theorem Join.C14.StageExit : C14.StageExit :=
  from_providers C14.Stage.assembly C14.Duo.api Join.Sheet.BackAPI Join.C14.DrumAPI C14.Duo.paired
    C14.Packets.providePacketAPI Join.Coh.BackLocal C14.Stage.Shelf.supply Join.Mix.PacketAPI
    Join.Mix.MarkerAPI Mix.displaceAPI C13.Match.comparison Pen.steps Join.JetLaw
    Coh.Folding.affordableAPI Join.Coh.JetShortenAPI Coh.Book.encAPI HeckeWeil.AR.strikeAPI

theorem Join.Mix.AlignAPI : Mix.AlignAPI :=
  from_providers alignAPI Join.Sheet.BackAPI Join.LitMult.Arithmetic

theorem Join.C15.Stage : C15.Stage :=
  from_providers C15.stage Pen.steps Join.Sheet.BackAPI C14.Detect.conclusion Coh.Book.encAPI
    HeckeWeil.AR.strikeAPI Join.C14.StageExit C14.Ridge.Wind.simultaneous Join.Coh.BackLocal
    Join.C14.DrumAPI C14.Drum.reception C14.finiteSurvival C14.Reel.entropy C14.Drum.tapeComparison
    C14.collision C14.shelf_collision C14.Crash.Arena.impact ShaFiniteness.Thermal.packing
    Join.Mix.PacketAPI Join.LitMult.Arithmetic LitKernel.Detect.kernel Join.Coh.HWallsAPI
    Join.WallDetTheory Join.Mix.MarkerAPI Join.Coh.JetShortenAPI Mix.shearAPI Join.Coh.MarkerAPI
    Join.Pen.Laws Coh.prove_flagLattice Join.Mix.AlignAPI Join.LitMult.WallGeometry C14.Duo.api
    C14.Packets.providePacketAPI C14.Drum.oneTest Join.Tower.BaseMultAPI

public theorem Join.ShortRank : ShortRank :=
  from_providers Spine.shortRank Sheet.upTheory Coh.Place.Evaluation.eval
    Tower.Construction.existence Join.C04.Construction Join.C06.Stage Join.C07.Stage C09.stage
    Join.C08.PhasePriceTheory PhaseRF.collisionThm Join.PhaseRF.KernelTheory
    Join.PhaseRF.PrSlotTheory Join.SlotTheory EllipticRank.arithmetic C09.Energy.numeric
    Coh.Pan.theory Join.Coh.Limit.Theory Join.Coh.ReturnTheory Coh.nSatTheory tensorPressureTheory
    C09.SoftHard.service C10.Room.service Join.C10.Spine Join.C11.Stage C12.installer
    Coh.Limit.FlattenProof.flattenTheory Join.C12.Stage Join.C13.Stage Join.C15.Stage
    Join.RestrictionTheory Join.PhaseRF.PushThm BookData.keep Coh.IsoSatProof.serviceProof
    Split.spine Split.theory Split.venue_provider Join.SplittingTheory

end OAI.NumberTheory.BSD.RADCOM
