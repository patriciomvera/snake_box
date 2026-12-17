import U20a25Part019
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (U20a25.loadProof "parts/020")
