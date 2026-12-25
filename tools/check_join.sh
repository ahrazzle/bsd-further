#!/usr/bin/env bash
# Compare the original and reduced RADCOM Join proof terms with Lean 4.34.1.
# Run from the reduced project root in the Lean environment after building imports.
# Pass the original lean source directory. --wiring checks only abstract signatures.
set -euo pipefail
src=${1:?pass the original lean source directory}
join=OAI/NumberTheory/BSD/RADCOM/Join
new=$join/Part24.lean
# Inline the common board and table argument in the new proof terms.
service=OAI/NumberTheory/BSD/RADCOM/C02/TPM/Service.lean
work=$(mktemp -d "${TMPDIR:-.}/join-check-XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$(realpath "$work"):${LEAN_PATH:-}"
args=(-j1 -DautoImplicit=false -Dbackward.isDefEq.respectTransparency=false
      -Dbackward.inferInstanceAs.wrap.reuseSubInstances=false)
# The endpoint now supplies both prime estimates from its own modular atlas.
awk '/^public theorem/ {skip=($3 ~ /[.]Join[.](EllipticRank[.]Upper|RankCircuits[.]PNT[.]Effective|Lower|MainStatement|RankCircuits[.]XL[.]Modularity|ST[.]RankinService|C09[.]Energy[.]AnalyticInput)$/)}
  !skip && !/^((public )?import|module)/' "$src"/"$join"/Part*.lean > "$work/upstream"
# The scalar estimate now receives the rational zero bound directly.
echo "Comparing expanded wiring through ShortRank, excluding the old Upper, Lower and MainStatement."
echo "Arithmetic supplies the rational zero bound and the upper bound from a given ramp law."
echo "The C07 rotation and the C09 ramp law serve both rank bounds on one short model."
echo "The old modularity, Rankin, PNT and analytic providers are excluded."
echo "Split.theory now takes the four original external inputs to the splitting construction."
echo "Capacity lemmas are applied directly. The old RegionTheory argument is omitted."
echo "Binary matching uses CodeFacts directly in C11.opStepTheorem."
echo "Abelization and extension up to isomorphism use the concrete theorems."
echo "Cone estimates use the stair and fee comparison lemmas directly."
echo "The C10 platen and C11 grid proofs now apply spectator stability and installation directly."
echo "Pencil families use rank and degree lemmas directly. The mixed extension uses Pen.Laws."
echo "Cohomology uses base change and product theorems directly."
echo "Chart transport, scores and energy use their concrete proofs."
echo "Emitter lemmas are applied directly. The comparison omits the IntegralAPI provider."
echo "Aliases and TPM.supply are expanded. The comparison excludes provider internals."
# Route the arithmetic estimates to C09 and compare the combined rank provider.
awk '
  BEGIN { r="OAI.NumberTheory.BSD.RADCOM."; j=r "Join." }
  BEGIN {
    c05="      (@_root_." j "C05."
    split("PairCollapse Iteration VolumeCoupling WorldTransport Preparation Couple.Collapse " \
      "Couple.Asymptote Couple.SplitTheory Couple.AtomAPI Couple.VolumeDensity " \
      "Couple.LedgerTheory Couple.Shear Couple.Conditioning Couple.Flatness " \
      "Couple.FiniteWitness GridExtraction PositiveScore GridLaw.CloudService " \
      "GridLaw.DeficitService GridProduction InitialSeed WorldGeneration " \
      "Post.Cultivation Post.Appending Post.Variation " \
      "Realize.Reel Realize.Exposure Realize.FocusSpec " \
      "Grid.SectionsTheory Grid.VolumeTheory ScoreDetection", steps, " ")
    for (i in steps) couplingInternal[c05 steps[i] ")"]=1
    arg="      (@_root_." j
    couplingInternal[arg "MRP.Initial.Plotting)"]=1
    couplingInternal[arg "MRP.Initial.TapeTerms)"]=1
    split("Clearance FrameBridge.Extraction " \
      "C05.Sat.Saturation MRP.RecordLaws MRP.RecordEstimate MRP.RecordSelection WallFreezeTheory",
      inputs, " ")
    inputs[2]=inputs[2] ".{(0 + 1)}"
    for (i in inputs) couplingInput[i]=arg inputs[i] ")"
  }
  # The nine intermediate Split tasks are ordinary theorems now. Retain
  # their external dependencies in first-use order, including VenueTask.
  /^public theorem / {
    capacity=($3 ~ /[.]Join[.]HMat[.]RegionTheory$/)
    regions+=capacity
    emission=($3 ~ /[.]Join[.]HW[.]Ent[.]IntegralAPI$/)
    emitters+=emission
    scores=($3 ~ /[.]Join[.]Label[.]Scored[.](Chart|Energy)?API$/)
    scored+=scores
    higher=($3 ~ /[.]Join[.]AG[.]Cohigher$/)
    highers+=higher
    couplingStep=("      (@_root_." $3 ")" in couplingInternal)
    couplingSteps+=couplingStep
    twoLaws=($0=="public theorem " j "C05.Law.TwoLaws.{jv0, jv1} :")
    lawSteps+=twoLaws
    pairSupply=($3==j "C04.PairSupply")
    padded=($3 ~ /[.]Join[.]Realize[.]PadLimitService[.]/)
    pads+=padded
    calbase=(index($3,j "C12.CalBase.")==1)
    calsteps+=calbase
    tariff=($3 ~ /[.]Join[.]HW[.]T[.](Gets|Width|Score|Strip|Vol)?API$/)
    tariffs+=tariff
    place=($3==j "RankCircuits.PlaceAPI")
    places+=place
    diagonal=($3==j "C12.DiagonalTheory")
    diagonals+=diagonal
    axes=($3==j "C12.Synthesis")
    syntheses+=axes
    seed=($3==j "Mix.SeedService")
    seeds+=seed
    target=($3 == j "HW.T.TargetAPI")
    tpmSeed=($3 == j "TPM.Seed")
    targets+=target
    threshold=($3 ~ /[.]Join[.]Energy[.]AdvancedEI[.][{]jv0[}]$/)
    thresholds+=threshold
    orchard=($3 ~ /[.]Join[.]Orchard[.](Dynamics|Retention|EnergyInput)[.]/)
    orchards+=orchard
    law=($3 ~ /[.]Join[.](C05[.]Law[.]Tools|Orchard[.]Swing)[.]/)
    laws+=law
    frame=($3 ~ /[.]Join[.]FrameBridge[.](Transport|Attainment|Gap|Zoom|Sharp)[.]/)
    frames+=frame
    mixed=($3 ~ /[.]Join[.]Renew[.]MixedTheory[.]/)
    family=($3 ~ /[.]Join[.]Pen[.]FamilyService$/)
    families+=family
    install=($3 ~ /[.]Join[.](C10[.]SpectatorService|C11[.]WordGrid[.]InstallService)$/)
    installs+=install
    fee=($3 ~ /[.]Join[.]Coh[.]FeeTheory$/)
    fees+=fee
    abel=($3 ~ /[.]Join[.]Sheet[.]Abel(UpTo)?Theory$/)
    categories+=abel
    binary=($3 ~ /[.]Join[.]C11[.]GrAssign[.]BinaryService$/)
    binaries+=binary
    opstep=($3 ~ /[.]Join[.]C11[.]OpStepTheorem$/)
    task=($3 ~ /[.]Join[.]Split[.](Upgrade|Fitting|Lift|Read|Install|Correct|Execute|Amplify|Reduce)Task[. ]?/)
    if (task) { internal[$3]=1; tasks++ }
    combine=($3 ~ /[.]Join[.]Split[.]Theory[.]/)
  }
  abel { next }
  /[.]Join[.]Sheet[.]AbelTheory[)]$/ { abelargs++; next }
  /[.]Join[.]Sheet[.]AbelUpToTheory[)]$/ { isoargs++; next }
  fee { next }
  /[.]Join[.]Coh[.]FeeTheory[)]$/ { feeargs++; next }
  install { next }
  /[.]Join[.]C10[.]SpectatorService[)]$/ { specargs++; next }
  /[.]Join[.]C11[.]WordGrid[.]InstallService[)]$/ { gridargs++; next }
  family { next }
  /[.]Join[.]Pen[.]FamilyService[)]$/ {
    if (mixed) { sub(/Pen[.]FamilyService/, "Pen.Laws"); print; mixedlaws++ }
    familyargs++; next
  }
  # The two laws are used at one concrete universe pair in grid production.
  twoLaws {
    if ($0==arg "C05.Law.Tools.{jv1})") toolargs++
    if ($0==arg "Orchard.Swing.{jv0, jv1})") { swingargs++; couplingUse[couplingInput[1]]++ }
    if ($0==arg "FrameBridge.Extraction.{jv1})") couplingUse[couplingInput[2]]++
    next
  }
  # Coupling applies the estimates and the initial construction directly.
  /[.]Join[.]HMat[.]RegionTheory[)]$/ && couplingStep { capargs++; next }
  couplingStep {
    if (/^      [(]@.*[)]$/) {
      if ($0 in couplingInternal) couplingLinks++
      else if ($0==arg "Sheet.UPTheory)") couplingSheet++
      else if ($0==c05 "Law.TwoLaws.{0, (0 + 1)})") lawUses++
      else couplingUse[$0]++
    }
    next
  }
  $0 in couplingInternal {
    if (!couplingArgs++) for (i=1; i<=7; i++) print couplingInput[i]
    next
  }
  END {
    if (couplingSteps!=33 || couplingLinks!=49 || couplingSheet!=7 || couplingArgs!=9) exit 1
    if (lawSteps!=1 || lawUses!=1 || length(couplingUse)!=7) exit 1
    for (i=1; i<=7; i++) if (couplingUse[couplingInput[i]]!=1) exit 1
  }
  # Pair supply uses the angle bound only through Find.navigate and Find.advance.
  pairSupply && /[.]Join[.]HW[.]AR[.]AngleAPI[.]/ { pairAngles++; next }
  END { if (pairAngles!=1) exit 1 }
  # The horizontal proof already takes the packing and flatness inputs to padded.
  padded { next }
  /[.]Join[.]Realize[.]PadLimitService[.]/ { padargs++; next }
  # Retain the outside arguments to the nine calibration steps in first-use order.
  # The gauge and rigidity arguments and evaluation share the cube law.
  calbase {
    if (/^      [(]@/ && !/[.]Join[.]C12[.]CalBase[.]/) {
      calinputs++
      if (!calused[$0]++) calarg[++calcount]=$0
    }
    next
  }
  /[.]Join[.]C12[.]CalBase[.]/ {
    if (!calargs++) for (i=1; i<=calcount; i++) print calarg[i]
    next
  }
  # The price and separation proofs use the concrete T lemmas.
  tariff { next }
  /[.]Join[.]HW[.]T[.](Gets|Width|Score|Strip|Vol)API[)]$/ { tariffargs++; next }
  # The two callers now use the place theorems directly.
  place { next }
  $0=="      (@_root_." j "RankCircuits.PlaceAPI)" { placeargs++; next }
  # C12.stage takes the Gram and pencil laws directly. C13.stage builds its seed directly.
  diagonal {
    if ($0=="      (@_root_." j "Eul.GramTheory)") grams++
    next
  }
  axes {
    if ($0=="      (@_root_." j "Pen.Laws)") pens++
    if ($0=="      (@_root_." j "C12.DiagonalTheory)") diagonalsUsed++
    next
  }
  seed { next }
  $0=="      (@_root_." j "Mix.SeedService)" { seedargs++; next }
  $0=="      (@_root_." j "C12.Synthesis)" {
    print "      (@_root_." j "Eul.GramTheory)"
    print "      (@_root_." j "Pen.Laws)"
    synthargs++; next
  }
  # Seed.done uses the flat price directly, so the target projection disappears.
  target {
    if ($0=="  @_root_.OAI.NumberTheory.HeckeWeil.T.API.toTargetAPI") projections++
    if ($0=="      (@_root_." j "HW.T.API)") sources++
    next
  }
  tpmSeed && $0=="      (@_root_." j "HW.T.TargetAPI)" { tpmSeedArgs++; next }
  # The swing and variation proofs apply the exact threshold bound directly.
  # Law.assemble now takes Clearance directly. Extraction uses the frame lemmas.
  orchard || law || frame { next }
  /[.]Join[.]FrameBridge[.](Transport|Attainment|Gap|Zoom|Sharp)[.]/ { frameargs++; next }
  threshold { next }
  /[.]Join[.]Energy[.]AdvancedEI[.][{]jv[01][}][)]$/ { thresholdargs++; next }
  higher { next }
  /[.]Join[.]AG[.]Cohigher[)]$/ { higherargs++; next }
  scores { next }
  /[.]Join[.]Label[.]Scored[.]API[)]$/ { scoreargs++; next }
  /[.]Join[.]Label[.]Scored[.]ChartAPI[)]$/ { chartargs++; next }
  /[.]Join[.]Label[.]Scored[.]EnergyAPI[)]$/ { energyargs++; next }
  emission { next }
  /[.]Join[.]HW[.]Ent[.]IntegralAPI[)]$/ { emargs++; next }
  binary { next }
  /[.]Join[.]C11[.]GrAssign[.]BinaryService[)]$/ { bsargs++; next }
  opstep && /[.]Join[.]C11EC[.]PathFacts[)]$/ {
    print "      (@_root_." j "C11EC.CodeFacts)"
    codes++
  }
  capacity { next }
  /[.]Join[.]HMat[.]RegionTheory[)]$/ { capargs++; next }
  task && /^      [(]@.*[)]$/ {
    dep=$1; sub(/^[(]@_root_[.]/,"",dep); sub(/[)]$/,"",dep)
    if (!(dep in internal) && !seenArg[dep]++) args[++argc]=$0
  }
  task { next }
  combine && /^      [(]@.*[)]$/ {
    if (!narg++) for (i=1; i<=argc; ++i) print args[i]
    next
  }
  /[.]Join[.]ST[.]RankinService[)]$/ { seen++; next }
  /[.]Join[.]C09[.]Energy[.]AnalyticInput[)]$/ {
    sub(/Join[.]C09[.]Energy[.]AnalyticInput/, "Join.RankCircuits.Arithmetic"); moved++
  }
  /^public theorem .*Join[.]LowerShort :$/ { sub(/Join[.]LowerShort/, "Join.ShortRank"); n++ }
  /[.]RADCOM[.]LowerShort :=$/ { sub(/RADCOM[.]LowerShort/, "RADCOM.ShortRank"); kind++ }
  /[.]Spine[.]lowerShort$/ { sub(/Spine[.]lowerShort/, "Spine.shortRank"); m++ }
  { print }
  END { if (pads!=1 || padargs!=1) exit 1 }
  END { if (calsteps!=9 || calinputs!=10 || calcount!=8 || calargs!=7) exit 1 }

  END { if (diagonals!=1 || grams!=1 || diagonalsUsed!=1 || syntheses!=1 || pens!=1 || synthargs!=1 || seeds!=1 || seedargs!=1) exit 1 }
  END { if (tariffs!=6 || tariffargs!=31) exit 1 }
  END { if (places!=1 || placeargs!=2) exit 1 }
  END { if (targets!=1 || projections!=1 || sources!=1 || tpmSeedArgs!=1) exit 1 }
  END { if (thresholds!=1 || thresholdargs!=1 || orchards!=3 || laws!=2 || frames!=5 || frameargs!=5 || toolargs!=1 || swingargs!=1) exit 1 }
  END { if (n!=1 || m!=1 || kind!=1 || seen!=1 || moved!=1 || tasks!=9 || argc!=4 || narg!=6 || regions!=1 || capargs!=25 || binaries!=1 || bsargs!=2 || codes!=1 || emitters!=1 || emargs!=5 || scored!=3 || scoreargs!=7 || chartargs!=5 || energyargs!=1 || highers!=1 || higherargs!=7 || families!=1 || familyargs!=7 || mixedlaws!=1 || installs!=2 || specargs!=1 || gridargs!=1 || fees!=1 || feeargs!=1 || categories!=2 || abelargs!=4 || isoargs!=1) exit 1 }
' "$work/upstream" > "$work/providers"
echo "Expanding local providers in the C10 room and spine and the C11 stage."
awk '
# Expand the intermediate C10 and C11 providers in their original order. A shared input
# appears just once, at its first use. Keep distinct universe instantiations.
BEGIN {
  RS=""; FS="\n"; ORS="\n\n"
  join="OAI.NumberTheory.BSD.RADCOM.Join."
  prefix=join "C10."
  n=split("Room.LeafService Sweep.Service Calib.Service KernelService Room.SignalStep " \
    "Room.RecoveryStep QueryService RotorService FirstVarService ReturnService " \
    "WingLiftService FreezeService RecoveryService EndpointService VarService SitesService " \
    "MakeLens MakeBatch CloseBatches SlotTheory GatewayService Assembly " \
    "PPTheory Inking HasCollages Geo.HasTowers HasPortfolios Harness.Theory Platen", removed, " ")
  for (i=1; i<=n; i++) internal["      (@_root_." prefix removed[i] ")"]=1
  n=split("PaletteProvider Ferry.Unload Ferry.Bridge Build.SequenceTask VerticalTask " \
    "Build.HorizontalTask Build.SealTask BToC", c11, " ")
  for (i=1; i<=n; i++) internal["      (@_root_." join "C11." c11[i] ")"]=1
}
function expand(arg,    i) {
  if (arg in internal) {
    if (!(arg in arity)) exit 1
    for (i=1; i<=arity[arg]; i++) expand(dep[arg,i])
  } else if (!seen[arg]++) {
    block=block "\n" arg
    count++
  }
}
index($1, "public theorem " join)==1 {
  name=$1; sub(/^public theorem /,"",name); sub(/ :$/,"",name)
  key="      (@_root_." name ")"
  if (key in internal) {
    arity[key]=NF-3
    for (i=4; i<=NF; i++) dep[key,i-3]=$i
    dropped++
    next
  }
  if (name==prefix "Room.Service" || name==prefix "Spine" || name==join "C11.Stage") {
    delete seen
    count=0
    block=$1 "\n" $2 "\n" $3
    start=4
    if (name==prefix "Spine") { block=block "\n" $4; start=5 }
    for (i=start; i<=NF; i++) expand($i)
    if (name==prefix "Room.Service") room=count
    else if (name==prefix "Spine") spine=count
    else stage=count
    print block
    next
  }
}
{ print }
END { if (dropped!=37 || room!=2 || spine!=18 || stage!=20) exit 1 }
' "$work/providers" > "$work/packets"
# Only prices need the jet law. Casting uses basic bounds, and machine theory already takes it.
echo "Expanding the packet transport argument in eleven consumers."
awk '
BEGIN {
  r = "OAI.NumberTheory.BSD.RADCOM."
  j = r "Join."
  arg = "      (@_root_." j "JetLaw)"
}
$1 == "public" && $2 == "theorem" {
  drop = ($3 == j "PacketRF.Transport")
  if (drop) ++definitions
}
drop {
  if ($0 == "  @_root_." r "PacketRF.transport") ++providers
  if ($0 == arg) ++proofs
  next
}
$0 == "      (@_root_." j "PacketRF.Transport)" {
  ++uses
  if (prev == "  @_root_." r "C06.Transfer.casting") ++casting
  else if (prev == arg) ++duplicates
  else print arg
  next
}
{ prev = $0; print }
END {
  if (definitions != 1 || providers != 1 || proofs != 1 || uses != 11 || casting != 1 || duplicates != 1) exit 1
}
' "$work/packets" > "$work/bank"
# Derive each new list of inputs from the old providers. Reject extra or missing inputs.
echo "Expanding local proofs for unary covers, C02, C06, the C09 volume laws, C07 (batch, raw proof and crossing), C11 (stage and moments), C13, C14 (stage, returns and ridges) and the C15 stage."
awk '
BEGIN {
  RS=""; FS="\n"; ORS="\n\n"
  j = "OAI.NumberTheory.BSD.RADCOM.Join."
  # The market, box, stamp and tape proofs use these C02 theorems directly. Five of them need no inputs.
  n=split("TPM.ArchMotion Stamp.Shear.Estimate Stamp.FanBound Graph.Service C02.WindowsService", c02, " ")
  for (i=1; i<=n; i++) expand[c02[i]]=closed[c02[i]]=1
  n=split("TPM.Buckets Dusk.LegacyAPI Dusk.BoxCopyAPI Dusk.BoxPriceAPI Dusk.RealizeAPI Witt.BoxAPI " \
    "Stamp.DigitMove Enlarge.Start C02.ProductiveService", c02, " ")
  for (i=1; i<=n; i++) expand[c02[i]]=1
  order["Rostrum.BrewService"] = ""
  order["Rostrum.Backend"] = "Rostrum.BrewService RankCircuits.Spectrum.WAPI Dusk.DigitAPI Dusk.BranchAPI " \
    "Witt.JetForceAPI Witt.JetRowAPI"
  order["Rostrum.Panorama"] = "RankCircuits.PrismAPI RankCircuits.Spectrum.WAPI Dusk.DigitAPI Dusk.BranchAPI " \
    "Fan.Density Rostrum.Supplied"
  order["CT.SlideAPI"] = "Fan.Density Dusk.DigitAPI Dusk.BranchAPI"
  order["Stamp.Transfer"] = "Stamp.SliceAPI"
  order["Rays.Material"] = "Fan.Density Dusk.DigitAPI Dusk.BranchAPI Witt.RowAPI Witt.JetRowAPI Witt.DigitAPI " \
    "Dusk.AskCopyAPI Dusk.AskCostAPI Dusk.PayAPI"
  order["C02.Opening"] = "Sep.VictoryAPI CT.ArithmeticAPI Print.Goal Print.SaneGoal Stamp.Transfer Stamp.Readout " \
    "Print.PaintLawsAPI Print.PaintDistAPI HW.AR.DisplAPI CT.Radio CT.LocalRays Graph.SampleGoal Enlarge.EnlargeAPI"
  order["Tape.Approximation"] = "HW.AR.RecognitionAPI HW.AR.DisplAPI Witt.DigitAPI C02.LiftAPI C02.FestivalTheorem"
  order["First.Factory"] = "HW.AR.RecognitionAPI HW.Ent.Enhanced Witt.DigitAPI HW.AR.CutAPI HW.AR.AngleAPI First.SeedThm"
  expand["C06.Transfer.Sight"] = 1
  expand["C06.Transfer.Casting"] = 1
  expand["C06.Transfer.Foundation"] = 1
  expand["C06.Transfer.Propagation"] = 1
  expand["C06.Transfer.Grading"] = 1
  expand["C06.Transfer.Studio"] = 1
  expand["C06.Transfer.UsePress"] = 1
  order["C06.Transfer.Supplier"] = "C06.PP.TensorTheory JetLaw PacketRF.Pricing WallTheory"
  expand["C09.Weaver.Service"] = 1
  expand["C09.Weaver.MaskService"] = 1
  expand["C09.Weaver.BaseService"] = 1
  expand["C09.Sky.LawService"] = 1
  expand["C09.Sky.MatrixService"] = 1
  expand["C09.Sky.CenterService"] = 1
  expand["C09.Sky.MiddleService"] = 1
  order["C09.Spine"] = "EvalTheory Sheet.UPTheory C08.PhasePriceTheory C08.PriceTheory PhaseRF.CollisionThm " \
    "RankCircuits.Arithmetic C09.Energy.Statement Coh.Pan.Theory Coh.NSatTheory C08.CoreTheory " \
    "C08.SectionTheory C08.AlgebraTheory C08.RectangleTheory C08.StarTheory C09.SoftHard.Service " \
    "TensorPressureTheory C10.Room.Service"
  expand["Mix.RestorationThm"] = 1
  expand["Mix.PropagationThm"] = 1
  expand["Mix.ComparisonThm"] = 1
  expand["Mix.SupportThm"] = 1
  expand["Mix.Independence"] = 1
  expand["Compare.BeamService"] = 1
  expand["Compare.HorizontalThm"] = 1
  expand["C15.Endpoint.Splitting"] = 1
  expand["C15.Endpoint.AxisPatch"] = 1
  expand["C15.Endpoint.Rectangle"] = 1
  expand["C15.Endpoint.Descent"] = 1
  order["C15.Stage"] = "Mix.ReturnsThm Pen.Steps Sheet.BackAPI Coh.FlagLattice Mix.PacketAPI Mix.AlignAPI " \
    "LitMult.Arithmetic LitMult.WallGeometry C14.Duo.API Cones.PairedThm Coh.BackLocal C14.DrumAPI " \
    "C14.PacketAPI C14.OneTest Tower.BaseMultAPI Curve.RR AG.Kernel.DivLES CubeLaw Unary JetDivision"
  expand["C06.Transfer.Seed"] = 1
  expand["C06.Transfer.CashCompact"] = 1
  expand["C06.Transfer.Promotion"] = 1
  expand["C06.Transfer.Optimize"] = 1
  expand["C06.Transfer.Exit"] = 1
  order["C06.Transfer.Service"] = "C06.Transfer.Supplier Sheet.UPTheory C05.Coupling C06.Diagonal.First " \
    "C06.Transfer.MachineTheory JetLaw PacketRF.Pricing C06.Diagonal.Second PacketRF.Shortening"
  # The cover and deck proofs use division and degree shifting directly.
  n=split("UnaryDivide UnaryFactor UnaryStableInput UnaryShifts", unary, " ")
  for (i=1; i<=n; i++) expand[unary[i]]=1
  order["UnaryCover"] = "CubeLaw Unary JetDivision"
  order["UnaryStable"] = "JetDivision CubeLaw Unary UnaryCover"
  order["UnaryCoh"] = "Curve.ThetaPositive UnaryCover UnaryStable Unary CubeLaw"
  order["UnaryDeck"] = order["UnaryCoh"]
  # A batch now builds its own certificates. Price and shortening have separate users.
  n=split("MotionLaw FusionLaw DisplayLaw RatesLaw NaturalLaw PriceLaw SignalLaw", batch, " ")
  for (i=1; i<=n; i++) expand["Trials.Kit." batch[i]]=1
  expand["PacketRF.RetrofitTheory"]=1
  order["Cones.CostTheory"] = "SlotTheory SpectralSwitch Coh.MarkerAPI Coh.HJetAPI " \
    "PacketRF.Shortening Cones.LoomTheory Cones.PairedThm JetLaw"
  order["Trials.BatchService"] = "Trials.Kit.FrameLaw Coh.MarkerAPI Pen.Laws VMark.PECTheory " \
    "Coh.HJetAPI Eul.GramTheory VMark.TwoPair Cones.LoomTheory Cones.CostTheory " \
    "PacketRF.Pricing SlotTheory PhaseV.MaskTheory"
  # Supply, construction, readout, calibration and the loop are used directly by the raw proof.
  n=split("SupplyThm BuiltThm ReadThm CalibrationThm LoopThm", rig, " ")
  for (i=1; i<=n; i++) expand["Trials.Rig." rig[i]]=1
  order["C07.RawThm"] = "Trials.BatchService C06.Transfer.Unfreeze PacketRF.VMarkSeed Trials.Decoder " \
    "WallDetTheory PhaseV.CalibrationTheory PhaseRF.MoveTheory PhaseRF.LocalTheory " \
    "PhaseRF.BridgeTheory Trials.SeparatorThm"
  # The crossing rotation uses its horizontal, bench, price, shuttle, motor and support theorems directly.
  n=split("Braid.HorizontalTheory Braid.BenchTheory Braid.PriceTheory Braid.VerticalTheory " \
    "Braid.MotorTheory PhaseRF.SupportTheory", crossing, " ")
  for (i=1; i<=n; i++) expand[crossing[i]]=1
  order["PhaseV.CrossingTheory"] = "EvalTheory Coh.MarkerAPI Coh.HWallsAPI Coh.HJetAPI Tower.BaseMultAPI " \
    "LitMult.Arithmetic Pen.Laws EvalFlatTheory VMark.JointTheory VMark.PECTheory PhaseV.MaskTheory " \
    "PhaseV.CalibrationTheory VMark.VerticalTheory PhaseRF.BridgeTheory PhaseRF.LocalTheory Eul.GramTheory"
  # Expand assignment, comparison, padding and the moment and frame arguments at their callers.
  n=split("C11.AssignTheorem C11.GrAssign.UnaryService C11.MomentTheorem C11.DToE " \
    "Deg.CompareSheet Deg.CompareLimit Deg.CompareCalls C11.PowerRealService Realize.SplitService", local11, " ")
  for (i=1; i<=n; i++) expand[local11[i]]=1
  n=split("ProbeTheorem ChamberTheorem PassageTheorem CorridorTheorem AssayService Evaluator", moment, " ")
  for (i=1; i<=n; i++) expand["C11.Moment." moment[i]]=1
  order["C11.JointEI"] = "C11.SectionBasic C11.SectionEI C11.SectionEval"
  order["C11.OpStepTheorem"] = "C11.PowerService C11.CoupledPlane.API Label.ColumnShift.API " \
    "C11.GaugeOp.SecService Chart.FreeTheory C11.Op.LiftService C11.XY.ReadingService " \
    "C11EC.CodeFacts C11EC.PathFacts C11EC.AmpleFacts CubeLaw C11.Op.MinimalService"
  order["C11.CToE"] = "C11.Spectrum.Theorem C11.Album.CylinderTheorem C11.Album.ThinTheorem " \
    "C11.CostBound Chart.FreeTheory Energy.GradedEI Deg.MatrixLimitService Label.ColumnShift.API " \
    "C11EC.IncidenceFacts C11EC.PathFacts"
  order["C11.Stage"] = "C11.Installer C11.GuardService C11.AtoB C11.PowerService C11.PowerGradeService " \
    "Energy.GradedEI Sheet.UPTheory Diag.PadTheory Deg.CompareGrade Deg.MatrixLimitService Diag.Pack.Theory " \
    "Diag.FlatTheory C11.GradeStepTheorem C11.OpStepTheorem C11.CToE Diag.BareTheory Coh.ChartTheory " \
    "Chart.FreeTheory TensorPressureTheory"
  # The returns and the ridge comparison use their echo, lens, landing, lifting and score theorems directly.
  n=split("Detect.EchoTheory Detect.Readout Detect.Interference Detect.Resonance OneTag RidgePack " \
    "Drum.LiftBound", ridge, " ")
  for (i=1; i<=n; i++) expand["C14." ridge[i]]=1
  # The stage exit uses its climb, cliff and beacon theorems directly.
  n=split("Terrain.Shale Terrain.Climb Beacon.JetBeacon Beacon.Lit Beacon.Arch Beacon.Flame " \
    "Beacon.Seeds Beacon.Stabilize", stage, " ")
  for (i=1; i<=n; i++) expand["C14." stage[i]]=1
  order["C14.StageExit"] = "C14.Duo.API C14.Duo.Advance Sheet.BackAPI C14.PacketAPI C14.DrumAPI " \
    "Coh.BackLocal C14.Stage.Shelf Coh.Book.EncAPI Coh.Affordable.API JetRowThm PeakAPI JetLaw"
  order["Mix.ReturnsThm"] = "Sheet.BackAPI Coh.Book.EncAPI C14.StageExit C14.Simultaneous C14.Collision " \
    "Coh.BackLocal Mix.PacketAPI LitMult.Arithmetic C14.Detect.Kernel Coh.HWallsAPI WallDetTheory " \
    "Mix.MarkerAPI Coh.JetShortenAPI Mix.ShearAPI"
  order["C14.Simultaneous"] = "Sheet.BackAPI Coh.BackLocal C14.DrumAPI C14.Reception C14.FiniteSurvival " \
    "C14.Reel.Entropy C14.Drum.TapeComparison"
  axis = "C13."
  localNames = "Center.Service Trial.Geometry Cube.Deal Calibration.Dawn.DawnTheory " \
    "Cube.Grading.SeedTheory Cube.Grading.SproutTheory Conservation.TensorService " \
    "Conservation.SingleService Conservation.JointService Trial.Boxing Trial.Receiving " \
    "Trial.Shipping Trial.Numeric AxisFinish"
  n = split(localNames, names, " ")
  for (i=1; i<=n; i++) expand[axis names[i]]=1
  order["C13.OpenBank"] = "SlotAffine SlotTheory Pen.Laws RFTransport JetLaw " \
    "PacketRF.Pricing VMark.VerticalTheory C13.Match.Service"
  order["C13.Cube.Grade"] = "EvalTheory C13.Calibration.TransferService C13.Cube.Grading.TilingTheory " \
    "PhaseRF.PushThm PhaseRF.KernelTheory Pen.Laws VMark.JointTheory PhaseV.ProfileTheory " \
    "C13.Calibration.Dawn.FormTheory C13.Calibration.Dawn.ComparisonTheory C13.Calibration.PixelService " \
    "PhaseRF.PrSlotTheory C13.Conservation.RuleService C13.Conservation.ExpansionService " \
    "C13.Conservation.EnergyService C13.Conservation.PairingService"
  order["C13.Translate"] = "C13.OpenBank Cones.LoomTheory Mix.MarkerAPI Mix.PacketAPI Mix.DisplaceAPI " \
    "C13.Cube.Grade VMark.PECTheory Pen.Laws C13.Match.Service Cones.CostTheory C13.Amp.Service " \
    "EvalTheory C13.Vertical.Service PhaseRF.PushThm RFTransport PhaseV.OperationTheory"
}
function bare(ref) { sub(/[.]\{.*/, "", ref); return ref }
function collect(ref,    i,name,arg) {
  name=bare(ref)
  # Grade now constructs the deck itself, so Translate no longer needs Deal.
  if (key=="C13.Translate" && name=="C13.Cube.Deal") { decks++; return }
  if (!(name in expand)) {
    if (name in args && args[name]!=ref) exit 1
    args[name]=ref
    return
  }
  if (!(name in found)) exit 1
  # The three polymorphic services reached from C11.Stage occur at level one.
  if (name=="C11.PowerRealService" || name=="Realize.SplitService" || name=="Deg.CompareCalls") {
    if (key!="C11.Stage" || ref!=name ".{(0 + 1)}") exit 1
  } else if (ref!=name) exit 1
  for (i=1; i<=arity[name]; i++) {
    arg=dep[name,i]
    if (key=="C11.Stage") gsub(/jv0/, "(0 + 1)", arg)
    collect(arg)
  }
}
function omit(ref,    name) {
  name=bare(ref)
  if (args[name]!=ref) exit 1
  delete args[name]
}
{
  split($1, words, " ")
  key=bare(substr(words[3],length(j)+1))
  if (!(key in expand) && !(key in order)) { print; next }
  body=$1
  for (i=2; i<=NF; i++) {
    body=body "\n" $i
    if ($i ~ /^  @_root_/) break
  }
  for (++i; i<=NF; i++) {
    arg=$i
    sub(/^      \(@_root_[.]OAI[.]NumberTheory[.]BSD[.]RADCOM[.]Join[.]/,"",arg)
    sub(/\)$/,"",arg)
    dep[key,++arity[key]]=arg
  }
  if (key in expand) {
    if (!arity[key] && !(key in closed) && key!="C06.Transfer.Sight" && key!="C06.Transfer.UsePress" && key!="Deg.CompareCalls" \
        && key!="Trials.Rig.BuiltThm" && key!="C11.Moment.ProbeTheorem" \
        && key!="C11.Moment.ChamberTheorem" && key!="C09.Sky.MiddleService") exit 1
    if (++found[key]!=1) exit 1
    removed++
    next
  }
  if (key=="C13.Cube.Grade") collect("C13.Cube.Deal")
  for (i=1; i<=arity[key]; i++) collect(dep[key,i])
  if (key=="C06.Transfer.Supplier" && "WallTheory" in args) delete args["WallDetTheory"]
  # Cost uses shortening directly. Batch uses the price, and no longer needs a motion law.
  if (key=="Cones.CostTheory") omit("PacketRF.Pricing")
  if (key=="Trials.BatchService") {
    omit("Coh.HorizontalAPI")
    omit("PacketRF.Shortening")
  }
  if (key=="C13.OpenBank") omit("PacketRF.Shortening")
  # The C02 theorems take only the inputs they use, fewer than the old interfaces took.
  if (key=="Rostrum.Backend" || key=="Rays.Material") omit("Dusk.CellAPI")
  if (key=="Rostrum.Panorama" || key=="CT.SlideAPI") {
    omit("Dusk.PayAPI")
    omit("Witt.RowAPI")
    omit("Witt.JetRowAPI")
  }
  if (key=="Rostrum.Panorama" || key=="CT.SlideAPI" || key=="Rays.Material") omit("Dusk.ResidueAPI")
  if (key=="Rays.Material" || key=="Tape.Approximation" || key=="First.Factory") omit("RankCircuits.PrismAPI")
  if (key=="Tape.Approximation") {
    omit("HW.AR.RescaleAPI.{(0 + 1)}")
    omit("HW.G.ResetAPI")
    omit("HW.AR.TransverseAPI.{(0 + 1)}")
  }
  # The joint estimate uses the section lemmas directly.
  if (key=="C11.JointEI") omit("Deg.CompareGrade.{(0 + 1)}")
  # Pen.Laws extends Pen.Steps.
  if ("Pen.Laws" in args) delete args["Pen.Steps"]
  count=split(order[key], seq, " ")
  for (i=1; i<=count; i++) {
    if (!(seq[i] in args)) exit 1
    body=body "\n      (@_root_." j args[seq[i]] ")"
    delete args[seq[i]]
  }
  for (arg in args) exit 1
  print body
  changed++
}
END { if (removed!=111 || decks!=1 || changed!=31) exit 1 }
' "$work/bank" > "$work/renew"

# Core and splitting build their intermediate witnesses locally. In renewal,
# expand Gear into its six inputs. BareTheory already provides Pack.Theory.
awk '
BEGIN {
  r="OAI.NumberTheory.BSD.RADCOM."
  j=r "Join."
  ref="      (@_root_." j
}
/^public theorem / {
  drop=($3 ~ /[.]Join[.]C08[.](CoreTasks[.]|Approx[.](Comm|Split)Task$)/)
  drop=drop || ($3 ~ /[.]Join[.]Renew[.](Seat|Mixed|Lift|BuildMatch)Theory[.]/)
  drop=drop || ($3==j "Diag.RightTheory.{jv0}")
  gear=($3==j "Renew.GearTheory")
  prep=($3==j "Renew.PrepTheory.{jv0}")
  ability=($3==j "Renew.AbilityTheory.{jv0}")
  extension=($3==j "Renew.ExtensionTheory.{jv0}")
  if (drop || gear || prep) removed++
}
drop { next }
gear {
  if ($0=="  @_root_." r "Renew.gearTheory") args=1
  else if (args && NF) input[++size]=$0
  next
}
prep {
  if (index($0,ref)==1) needed[++n]=$0
  next
}
$0=="  @_root_." r "C08.CoreTasks.coreTheory" {
  print "  @_root_." r "C08.coreTheory"
  core++
  next
}
/[.]Join[.]C08[.]CoreTasks[.]/ { tasks++; next }
/[.]Join[.]C08[.]Approx[.](Comm|Split)Task[)]$/ { splitargs++; next }
ability && index($0,ref)==1 {
  if (++old==1) for (i=1; i<=size; i++) print input[i]
  if ($0 ~ /[.]Join[.](Renew[.](Hat|Raw)Theory|C08[.]CoreTheory|Coh[.]RFUITheory)/) print
  next
}
extension && index($0,ref)==1 {
  if (++ext==1) {
    print needed[2]
    print needed[1]
    print needed[3]
  }
  if ($0==ref "Renew.AbilityTheory.{jv0})") print
  next
}
{ print }
END {
  if (removed!=17 || core!=1 || tasks!=8 || splitargs!=2) exit 1
  if (size!=6 || old!=9 || n!=3 || ext!=5) exit 1
}
' "$work/renew" > "$work/core"
# The C08 laws and the C10 interval transfer are ordinary theorems now. Beyond each other,
# their proofs use only tensor pressure and the C09 star estimate, both without inputs.
echo "Expanding the C08 core, section, diagonal and persistence laws and the C10 interval transfer."
awk '
BEGIN {
  RS=""; FS="\n"; ORS="\n\n"
  j="OAI.NumberTheory.BSD.RADCOM.Join."
  n=split("CoreTheory AlgebraTheory SectionTheory RectangleTheory OptimizerTheory StarTheory " \
    "PriceTheory SectionDiagTheory PadTheory Persistence", laws, " ")
  for (i=1; i<=n; i++) direct["C08." laws[i]]=1
  direct["C10.Transfer.IntervalTheorems"]=1
  outside["TensorPressureTheory"]=outside["C09.SoftHard.Service"]=1
}
function bare(ref) {
  sub(/^      [(]@_root_[.]OAI[.]NumberTheory[.]BSD[.]RADCOM[.]Join[.]/,"",ref)
  sub(/([.]\{.*)?[)]$/,"",ref)
  return ref
}
index($1, "public theorem " j)==1 {
  key=substr($1,length("public theorem " j)+1)
  sub(/([.]\{.*)? :$/,"",key)
  if (key in direct) {
    for (i=4; i<=NF; i++) if (!(bare($i) in direct || bare($i) in outside)) exit 1
    removed++
    next
  }
  body=$1
  for (i=2; i<=NF; i++) {
    if (bare($i) in direct) uses++
    else body=body "\n" $i
  }
  print body
  next
}
{ print }
END { if (removed!=11 || uses!=20) exit 1 }
' "$work/core" > "$work/c08"
# The C11 steps are ordinary theorems now, apart from the code, path and incidence facts.
# Keep the outside inputs of the matching stage in place, and those of the C11 stage in order.
echo "Expanding the matching stage in the C10 spine and the C11 section, calibration, coupling and spectrum laws."
awk '
BEGIN {
  RS=""; FS="\n"; ORS="\n\n"
  j="OAI.NumberTheory.BSD.RADCOM.Join."
  n=split("C11.Choose.Selection C11.StageA.GoodStep C11.Installer Deg.CompareGrade C11.GuardService " \
    "C11.Clamp C11.SurfaceTheorem C11.DeltaQuad C11.DeltaCalls C11.PrefixCell C11.SectionBasic " \
    "C11.SectionPencil C11.SectionEI C11.SectionEval C11.SectionProduct C11.SectionInterval C11.JointEI " \
    "C11.CAL.Pencil.Selection C11.CAL.Supply C11.CAL.Planes C11.CAL.Products C11.CAL.Market.Closing " \
    "C11.CAL.Launch C11EC.CoverFacts C11.Projection.Service C11.AtoB C11.PowerService C11.PowerGradeService " \
    "C11.GradeStepTheorem C11.CoupledPlane.API Label.ColumnShift.API Label.Sandwich.API C11.GaugeOp.SecService " \
    "C11.Op.MinimalService C11.Op.LiftService C11EC.AmpleFacts C11.XY.ReadingService C11.OpStepTheorem " \
    "C11.HiddenEI C11.Spectrum.StrongTheory C11.Spectrum.MassTheorem C11.Spectrum.TransparencyTheorem " \
    "C11.Spectrum.SingleTheorem C11.Spectrum.PureTheorem C11.Spectrum.Theorem C11.Spectrum.Split.Theorem " \
    "C11.CostBound C11.Album.CylinderTheorem C11.Album.ThinTheorem C11.CToE", names, " ")
  for (i=1; i<=n; i++) direct[names[i]]=1
  order="Coh.Limit.Theory Coh.Limit.FlattenTheory Sheet.UPTheory Diag.PadTheory Deg.MatrixLimitService " \
    "Energy.GradedEI Clearance Diag.Pack.Theory Diag.FlatTheory FrameBridge.Extraction C11EC.CodeFacts " \
    "C11EC.PathFacts C11EC.IncidenceFacts Curve.ThetaPositive CubeLaw Unary UnaryDeck Diag.BareTheory " \
    "Coh.ChartTheory Chart.FreeTheory TensorPressureTheory"
}
function level(ref) {
  sub(/^      [(]@_root_[.]OAI[.]NumberTheory[.]BSD[.]RADCOM[.]Join[.]/,"",ref)
  sub(/[)]$/,"",ref)
  return ref
}
function bare(ref) { ref=level(ref); sub(/[.]\{.*/,"",ref); return ref }
function expand(arg,    name,i,d) {
  name=bare(arg)
  if (!(name in direct)) {
    if (name in args && args[name]!=arg) exit 1
    if (!(name in args)) { args[name]=arg; found[++count]=name }
    return
  }
  if (!(name in arity)) exit 1
  for (i=1; i<=arity[name]; i++) {
    d=dep[name,i]
    gsub(/jv0/,"(0 + 1)",d)
    expand(d)
  }
}
index($1, "public theorem " j)==1 {
  key=substr($1,length("public theorem " j)+1)
  sub(/([.]\{.*)? :$/,"",key)
  if (key in direct) {
    arity[key]=NF-3
    for (i=4; i<=NF; i++) dep[key,i-3]=$i
    removed++
    next
  }
  body=$1
  if (key=="C11.Stage") {
    body=body "\n" $2 "\n" $3
    delete args; count=0
    for (i=4; i<=NF; i++) expand($i)
    n=split(order, seq, " ")
    for (i=1; i<=n; i++) {
      if (!(seq[i] in args)) exit 1
      body=body "\n" args[seq[i]]
      delete args[seq[i]]
    }
    for (i in args) exit 1
    stages++
  } else for (i=2; i<=NF; i++) {
    if (!(bare($i) in direct)) { body=body "\n" $i; continue }
    if (key!="C10.Spine" || bare($i)!="C11.StageA.GoodStep") exit 1
    delete args; count=0
    expand($i)
    for (n=1; n<=count; n++) body=body "\n" args[found[n]]
    spines++
  }
  print body
  next
}
{ print }
END { if (removed!=50 || stages!=1 || spines!=1) exit 1 }
' "$work/c08" > "$work/c11"
# The C04 steps are ordinary theorems now. Drop them from the original proof, and give
# their outside inputs to the statements that used them, in the order of the new theorems.
echo "Applying the C04 search, diagonal, recovery, first tape and limit theorems directly."
awk '
BEGIN {
  RS=""; FS="\n"; ORS="\n\n"
  j="OAI.NumberTheory.BSD.RADCOM.Join."
  n=split("C04.Diagonal.Accounts C04.Diagonal.ArcTheory C04.Diagonal.Criterion C04.Diagonal.Duo.PanelTheory " \
    "C04.Diagonal.DuoTheory C04.Diagonal.ForceTheory C04.Diagonal.Kite.ThinGain C04.Diagonal.Quota " \
    "C04.Diagonal.ThreePoint C04.Engine.EngineThm C04.FA.Assembly C04.FA.Harvest C04.FA.Pacer " \
    "C04.FA.Ripen C04.FA.Stitch C04.Lift.Transfer C04.Raster.FirstDiagramThm C04.Recovery.Theorem " \
    "Curve.PacketFields Find.Advance Find.Bins Find.Catalog Find.FoundAPI Find.Launch Find.Navigate " \
    "Find.Orders Find.Search.Required First.CanvasStage First.DigitStage First.DrawingStage " \
    "First.Koszul First.LowerStage First.ProjectionAPI First.SeedThm First.SlotStage Jet.CostsAPI " \
    "Jet.LaunchAPI Jet.LocalAPI SlotAffine SlotCompletion", names, " ")
  for (i=1; i<=n; i++) direct[names[i]]=1
  order["First.Factory"]="HW.AR.RecognitionAPI HW.Ent.Enhanced Witt.DigitAPI HW.AR.CutAPI " \
    "HW.AR.AngleAPI LogChebot"
  order["C04.PairSupply"]="HW.AR.RecognitionAPI HW.AR.StrikeAPI HW.AR.AngleAPI LogChebot " \
    "Jet.GeometryAPI JetRowThm RowContact C04.Company C04.Raster.SandwichThm RowLocal RowSplitThm"
  order["SlotTheory"]=""
  order["Coh.RTheory"]="SlotTheory"
  order["C04.Construction"]="HW.AR.RecognitionAPI C04.PairSupply C04.Lift.Receive C04.Lift.Outer " \
    "SlotTheory Sheet.UPTheory Coh.SatTheory Coh.ReturnTheory Coh.CoordTheory RestrictionTheory " \
    "JetLaw BookData.Keep Sep.Keep"
  order["Coh.RFUITheory"]="SlotTheory Coh.KDTheory"
  order["C13.OpenBank"]="SlotTheory Pen.Laws RFTransport JetLaw PacketRF.Pricing VMark.VerticalTheory " \
    "C13.Match.Service"
}
function bare(ref) {
  sub(/^      [(]@_root_[.]OAI[.]NumberTheory[.]BSD[.]RADCOM[.]Join[.]/,"",ref)
  sub(/[)]$/,"",ref)
  sub(/[.]\{.*/,"",ref)
  return ref
}
function expand(arg,    name,i) {
  name=bare(arg)
  if (!(name in direct)) {
    if (name in args && args[name]!=arg) exit 1
    args[name]=arg
    return
  }
  if (!(name in arity)) exit 1
  for (i=1; i<=arity[name]; i++) expand(dep[name,i])
}
index($1, "public theorem " j)==1 {
  key=substr($1,length("public theorem " j)+1)
  sub(/([.]\{.*)? :$/,"",key)
  for (head=2; $(head-1) !~ / :=$/; head++) {}
  if (key in direct) {
    arity[key]=NF-head
    for (i=head+1; i<=NF; i++) dep[key,i-head]=$i
    removed++
    next
  }
  uses=0
  for (i=head+1; i<=NF; i++) if (bare($i) in direct) uses=1
  if (uses) {
    if (!(key in order)) exit 1
    delete args
    body=$1
    for (i=2; i<=head; i++) body=body "\n" $i
    for (i=head+1; i<=NF; i++) expand($i)
    n=split(order[key], seq, " ")
    for (i=1; i<=n; i++) {
      if (!(seq[i] in args)) exit 1
      body=body "\n" args[seq[i]]
      delete args[seq[i]]
    }
    for (i in args) exit 1
    print body
    users++
    next
  }
}
{ print }
END { if (removed!=40 || users!=7) exit 1 }
' "$work/c11" > "$work/c04"
# The C03 and C06 steps are ordinary theorems now. Drop them from the original proof, and
# give their outside inputs to the statements that used them. Inputs keep the order of first
# use, except where the new theorem lists them differently.
echo "Applying the C03 carpet, casting, coordinate and envelope theorems and the C06 steps directly."
awk '
BEGIN {
  RS=""; FS="\n"; ORS="\n\n"
  j="OAI.NumberTheory.BSD.RADCOM.Join."
  n=split("C03.Casting.Assembly C03.Casting.PatternTheory C03.Casting.SpecTheory C06.Diagonal.First " \
    "C06.Diagonal.Second C06.PP.TensorTheory C06.Transfer.Supplier Carpet.SimulationTheory " \
    "Carpet.Theory Carpet.Win.Closedness Carpet.Win.Conditioning Carpet.Win.Existence " \
    "Carpet.Win.Peeling Coh.CalibrateLit Coh.CoordTheory Coh.Freshness Coh.Limit.DiagTheory " \
    "Coh.Strictifier Coh.Strong.BuildTheory Coh.Ultra.ArrowTheory Coh.Ultra.CutTheory " \
    "Coh.Ultra.FormTheory Coh.Ultra.FractionTheory Coh.Ultra.PlaceTheory Envelope.Transports " \
    "HW.G.Stage.GridTheory Ori.AlignTheory Ori.Orientation Ori.PDClosure Ori.SingleClosure " \
    "Ori.SynthesisTheory Paired.Last Paired.Play SF.Frame.JoinTheory SF.Frame.Theory " \
    "Split.BackTheory Split.BaseTheory Split.CompactTheory Split.GameTheory Split.GenTheory " \
    "Split.KeepTheory Split.RetentionTheory Split.SightTheory Split.ViewTheory", names, " ")
  for (i=1; i<=n; i++) direct[names[i]]=1
  order["C06.Transfer.Service"]="Builder.Whiskering.Available WallTheory WallFreezeTheory Sheet.UPTheory " \
    "C05.Coupling C06.Transfer.MachineTheory JetLaw PacketRF.Pricing PacketRF.Shortening"
  order["C06.Stage"]="Sheet.UPTheory Coh.NSatTheory C05.CouplingInputTheory C06.Transfer.Service " \
    "PacketRF.VMarkSeed Paired.Theory SplittingTheory SF.JointTheory Pen.Laws Pen.WordService"
}
function bare(ref) {
  sub(/^      [(]@_root_[.]OAI[.]NumberTheory[.]BSD[.]RADCOM[.]Join[.]/,"",ref)
  sub(/[)]$/,"",ref)
  sub(/[.]\{.*/,"",ref)
  return ref
}
function expand(arg,    name,i) {
  name=bare(arg)
  if (!(name in direct)) {
    if (!(arg in seen)) { seen[arg]=1; args[++size]=arg }
    return
  }
  if (!(name in arity)) exit 1
  for (i=1; i<=arity[name]; i++) expand(dep[name,i])
}
index($1, "public theorem " j)==1 {
  key=substr($1,length("public theorem " j)+1)
  sub(/([.]\{.*)? :$/,"",key)
  for (head=2; $(head-1) !~ / :=$/; head++) {}
  if (key in direct) {
    arity[key]=NF-head
    for (i=head+1; i<=NF; i++) dep[key,i-head]=$i
    removed++
    next
  }
  uses=0
  for (i=head+1; i<=NF; i++) if (bare($i) in direct) uses=1
  if (uses) {
    split("", seen); split("", args); size=0
    body=$1
    for (i=2; i<=head; i++) body=body "\n" $i
    for (i=head+1; i<=NF; i++) expand($i)
    if (key in order) {
      n=split(order[key], seq, " ")
      if (n!=size) exit 1
      for (i=1; i<=n; i++) {
        found=0
        for (k=1; k<=size; k++) if (bare(args[k])==seq[i]) { body=body "\n" args[k]; found++ }
        if (found!=1) exit 1
      }
    } else for (i=1; i<=size; i++) body=body "\n" args[i]
    print body
    users++
    next
  }
}
{ print }
END { if (removed!=44 || users!=25) exit 1 }
' "$work/c04" > "$work/c03"
# The curve, jet, band and Riemann-Roch steps, the C13 grade steps and the C07 laws are ordinary theorems now.
# Drop them from the original proof, and give their outside inputs to the statements that used
# them. Inputs keep the order of first use, except where the new theorem lists them differently.
echo "Applying the EC curve, jet, band and Riemann-Roch theorems, the C13 grade steps and the C07 laws directly."
awk '
BEGIN {
  RS=""; FS="\n"; ORS="\n\n"
  j="OAI.NumberTheory.BSD.RADCOM.Join."
  n=split("AG.Kernel.DivLES BandAPI BandBasis BandStack C04.Raster.SandwichThm " \
    "C13.Calibration.Dawn.ComparisonTheory C13.Calibration.Dawn.FormTheory " \
    "C13.Calibration.PixelService C13.Calibration.TransferService " \
    "C13.Conservation.EnergyService C13.Conservation.ExpansionService " \
    "C13.Conservation.PairingService C13.Conservation.RuleService CubeLaw " \
    "Curve.RR Curve.ThetaPositive Curve.WidthKernel Curve.WidthRank FrameAPI " \
    "JetDivision JetRowThm LitMult.Pencil LitMult.SingleWall PeakAPI RRAux.Coh " \
    "RRAux.DiagInput RRAux.EllInput RRAux.WidthInput RowContact RowLocal " \
    "RowSplitThm RowStackThm Unary UnaryCoh UnaryCover UnaryDeck UnaryRR " \
    "UnaryStable Cones.JetAxesThm Cones.PairedThm Cones.ThreadTheory PhaseRF.BridgeTheory " \
    "PhaseRF.LocalTheory PhaseRF.MoveTheory PhaseV.CalibrationTheory PhaseV.OperationTheory " \
    "PhaseV.SpectatorTheory SpectralSwitch Trials.Decoder", names, " ")
  for (i=1; i<=n; i++) direct[names[i]]=1
  order["C13.Cube.Grade"]="EvalTheory C13.Cube.Grading.TilingTheory PhaseRF.PushThm " \
    "PhaseRF.KernelTheory Pen.Laws VMark.JointTheory VMark.PECTheory PhaseV.ProfileTheory " \
    "Coh.MarkerAPI Coh.HJetAPI Eul.GramTheory PhaseRF.PrSlotTheory"
  order["PhaseV.RebaseTheory"]="Rot.UnaryTheory Rot.RTheory Pen.Laws Eul.GramTheory PhaseV.MaskTheory " \
    "VMark.PECTheory Coh.HJetAPI VMark.JointTheory Coh.MarkerAPI VMark.VerticalTheory JetLaw"
  order["C07.Stage"]="EvalTheory C07.RawThm PhaseV.CrossingTheory PhaseV.RebaseTheory ST.CosetService " \
    "ST.UpgradeService ST.FinishService PhaseRF.PushThm RFTransport JetLaw Coh.HJetAPI Coh.MarkerAPI " \
    "Pen.Laws VMark.JointTheory VMark.PECTheory PhaseV.MaskTheory"
  order["C13.Translate"]="C13.OpenBank Cones.LoomTheory Mix.MarkerAPI Mix.PacketAPI Mix.DisplaceAPI " \
    "C13.Cube.Grade VMark.PECTheory Pen.Laws C13.Match.Service Cones.CostTheory C13.Amp.Service " \
    "EvalTheory C13.Vertical.Service PhaseRF.PushThm RFTransport JetLaw Coh.HJetAPI Coh.MarkerAPI " \
    "VMark.JointTheory PhaseV.MaskTheory"
}
function bare(ref) {
  sub(/^      [(]@_root_[.]OAI[.]NumberTheory[.]BSD[.]RADCOM[.]Join[.]/,"",ref)
  sub(/[)]$/,"",ref)
  sub(/[.]\{.*/,"",ref)
  return ref
}
function expand(arg,    name,i) {
  name=bare(arg)
  # Pen.Laws extends Pen.Steps.
  if (key=="C13.Cube.Grade" && name=="Pen.Steps") return
  if (!(name in direct)) {
    if (!(arg in seen)) { seen[arg]=1; args[++size]=arg }
    return
  }
  if (!(name in arity)) exit 1
  for (i=1; i<=arity[name]; i++) expand(dep[name,i])
}
index($1, "public theorem " j)==1 {
  key=substr($1,length("public theorem " j)+1)
  sub(/([.]\{.*)? :$/,"",key)
  for (head=2; $(head-1) !~ / :=$/; head++) {}
  if (key in direct) {
    arity[key]=NF-head
    for (i=head+1; i<=NF; i++) dep[key,i-head]=$i
    removed++
    next
  }
  uses=0
  for (i=head+1; i<=NF; i++) if (bare($i) in direct) uses=1
  if (uses) {
    split("", seen); split("", args); size=0
    body=$1
    for (i=2; i<=head; i++) body=body "\n" $i
    for (i=head+1; i<=NF; i++) expand($i)
    if (key in order) {
      n=split(order[key], seq, " ")
      if (n!=size) exit 1
      for (i=1; i<=n; i++) {
        found=0
        for (k=1; k<=size; k++) if (bare(args[k])==seq[i]) { body=body "\n" args[k]; found++ }
        if (found!=1) exit 1
      }
    } else for (i=1; i<=size; i++) body=body "\n" args[i]
    print body
    users++
    next
  }
}
{ print }
END { if (removed!=49 || users!=41) exit 1 }
' "$work/c03" > "$work/ec"
# The clearance, saturation, frame and permutation steps of C05, the slide, outer and oven steps of
# C12, and the chart, pack, graded energy and coupling input laws are ordinary theorems now. Drop
# them from the original proof, and give their outside inputs to the statements that used them, in
# the order of first use.
echo "Applying the C05 clearance, saturation, frame and permutation theorems and the C12 slide, outer and oven theorems directly."
echo "Applying the chart, pack, graded energy and coupling input theorems directly."
awk '
BEGIN {
  RS=""; FS="\n"; ORS="\n\n"
  j="OAI.NumberTheory.BSD.RADCOM.Join."
  n=split("C05.Sat.Saturation Clearance Diag.BakeTheory Diag.OuterTheorem Diag.SlideTheory " \
    "FrameBridge.Extraction Frames.Claim HasPerm.MapService PermService C05.CouplingInputTheory " \
    "Chart.FreeTheory Coh.ChartTheory Deg.MatrixLimitService Diag.BareTheory Diag.FlatTheory " \
    "Diag.Pack.Theory Energy.GradedEI", names, " ")
  for (i=1; i<=n; i++) direct[names[i]]=1
}
function bare(ref) {
  sub(/^      [(]@_root_[.]OAI[.]NumberTheory[.]BSD[.]RADCOM[.]Join[.]/,"",ref)
  sub(/[)]$/,"",ref)
  sub(/[.]\{.*/,"",ref)
  return ref
}
function expand(arg,    name,level,input,i) {
  name=bare(arg)
  if (!(name in direct)) {
    if (!(arg in seen)) { seen[arg]=1; args[++size]=arg }
    return
  }
  if (!(name in arity)) exit 1
  # Pass on the universe level at which the statement is used.
  level="jv0"
  if (match(arg, /[.]\{.*\}/)) level=substr(arg,RSTART+2,RLENGTH-3)
  for (i=1; i<=arity[name]; i++) {
    input=dep[name,i]
    if (level!="jv0") gsub(/jv0/, level, input)
    expand(input)
  }
}
index($1, "public theorem " j)==1 {
  key=substr($1,length("public theorem " j)+1)
  sub(/([.]\{.*)? :$/,"",key)
  for (head=2; $(head-1) !~ / :=$/; head++) {}
  if (key in direct) {
    arity[key]=NF-head
    for (i=head+1; i<=NF; i++) dep[key,i-head]=$i
    removed++
    next
  }
  uses=0
  for (i=head+1; i<=NF; i++) if (bare($i) in direct) uses=1
  if (uses) {
    split("", seen); split("", args); size=0
    body=$1
    for (i=2; i<=head; i++) body=body "\n" $i
    for (i=head+1; i<=NF; i++) expand($i)
    for (i=1; i<=size; i++) body=body "\n" args[i]
    print body
    users++
    next
  }
}
{ print }
END { if (removed!=17 || users!=10) exit 1 }
' "$work/ec" > "$work/original"
case "${2:-}" in
  --wiring)
    echo "Abstract wiring only. Imports, provider visibility, upstream proofs and the endpoint are unchecked."
    awk -f tools/join_signatures.awk "$work/original" > "$work/Signatures.lean"
    lean "${args[@]}" -R "$work" -o "$work/Signatures.olean" "$work/Signatures.lean"
    printf 'module\npublic import Signatures\nimport Mathlib\n' > "$work/Compare.lean"
    ;;
  '')
    sed '/^\/-!/,$d' "$new" > "$work/Compare.lean"
    grep '^import ' "$service" >> "$work/Compare.lean"
    ;;
  *) echo 'unknown option' >&2; exit 2 ;;
esac
{
  echo 'import Lean'
  sed 's/^public theorem/theorem/;s/OAI.NumberTheory.BSD.RADCOM.Join\./OAI.NumberTheory.BSD.RADCOM.OldJoin./g' "$work/original"
  awk '
    NR==FNR {
      if (/^public theorem TPM[.]supply /) take=1
      else if (take && !NF) take=0
      else if (take) body=body "    " $0 "\n"
      next
    }
    /^\/-!/ { emit=1 }
    # The caller and the following arguments can share this line.
    emit && /(^|[ (])TPM[.]supply([ )]|$)/ {
      if (split($0, parts, /TPM[.]supply/) != 2) exit 1
      $0 = parts[1] "(\n" body "    )" parts[2]
      n++
    }
    emit { print }
    END { if (n!=1 || !body) exit 1 }
  ' "$service" "$new"
  cat tools/join_compare.lean.in
} >> "$work/Compare.lean"
lean "${args[@]}" -R "$work" "$work/Compare.lean"
