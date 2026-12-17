import U36a7Part028
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (U36a7.loadProof "parts/029")
