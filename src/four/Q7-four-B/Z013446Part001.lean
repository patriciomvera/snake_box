import Z013446Base
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (Cert013446.loadProof "parts/001")
