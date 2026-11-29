set -eu
lake update
lake exe cache get
L=$(lake env which lean)
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
for module in Statement UnitedLeft TagPositions SeamTag TagLocal PeriodAlias PositiveAlias TwinWindow MiddlePZP AlignChunk AlignMarked ChainLoc ChainAlignment NoThreeTag SeedBound SeedShortCore SeamCore1 PieceOne SmallLocal0 PrefixMismatch EndpointD DecodeRev DecodeCut SourceSquare ChainBounds NormalizedCuts CutsSplit FullZSource HalfEight40 FullEight40 EveryRight40 Span33 DoubleSeam33 ChainSafe RulerChain Seeded ForcedSeedJoin ForceLevel ForceSequence ForceTail ForceBase ForceNine CofinalCoverage CompleteRoot; do "$L" -j1 -DElab.async=false -o "$module.olean" "$module.lean"; done
