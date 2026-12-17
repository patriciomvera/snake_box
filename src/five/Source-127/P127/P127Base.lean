import P127Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P127.loadBase
