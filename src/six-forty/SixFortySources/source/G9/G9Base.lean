import G9Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM CertG9.loadBase
