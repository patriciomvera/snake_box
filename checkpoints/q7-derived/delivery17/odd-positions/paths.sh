here=$PWD
cd /workspace/finish
export LEAN_PATH=.:../coverage/release/build.4ND0Kj:../import001247/objects:../import001247:../O12347:../O3356:../batch/333356:../batch/012556:../batch/123555:../next/112346:../next/123355:../next/123556:../next/ledger
for c in ??????/verified;do LEAN_PATH="$LEAN_PATH:${c%/verified}";done
export LEAN_PATH=/workspace/four:$(python -c 'import os; print(":".join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(":")))')
export LEAN_PATH=/workspace/four/checked:$LEAN_PATH;cd "$here"
export LEAN_PATH=$LEAN_PATH:/workspace/Donors/four-defs
