import U20a7Part107
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (U20a7.loadProof "parts/108")
