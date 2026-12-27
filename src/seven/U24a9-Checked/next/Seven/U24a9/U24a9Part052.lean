import U24a9Part051
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (U24a9.loadProof "parts/052")
