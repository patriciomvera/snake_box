import P409Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P409.loadBase
