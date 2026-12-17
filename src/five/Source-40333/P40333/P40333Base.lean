import P40333Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40333.loadBase
