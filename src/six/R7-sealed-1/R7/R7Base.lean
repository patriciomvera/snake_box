import R7Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM CertR7.loadBase
