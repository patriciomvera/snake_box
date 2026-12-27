import U36a13Part052
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (U36a13.loadProof "parts/053")
