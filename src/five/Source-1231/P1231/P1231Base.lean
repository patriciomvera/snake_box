import P1231Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P1231.loadBase
