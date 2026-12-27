import Z000356Base
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (Cert000356.loadProof "parts/001")
