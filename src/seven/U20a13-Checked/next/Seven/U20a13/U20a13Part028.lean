import U20a13Part027
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (U20a13.loadProof "parts/028")
