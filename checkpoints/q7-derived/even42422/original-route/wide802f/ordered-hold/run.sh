#!/usr/bin/env bash
# Only public pinned C4 even 802f sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset HF_API_TOKEN HF_HUB_TOKEN GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
if [[ ${PLAN_ONLY:-0} == 1 ]];then export VERIFY_ONLY=1;else
  [[ ${ONE_BOUNDED_CHECK:-} == "$1" && $1 =~ ^(012347|333356)$ ]] || exit 64
  unset VERIFY_ONLY
fi
shard=$1
[[ $shard =~ ^(012347|333356)$ ]] || exit 64
run_id=$2
[[ $run_id =~ ^[0-9]+$ ]] || exit 64
work=$(mktemp -d /tmp/q7-even112.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir "$pkg" "$run"
python3 -I - "$work" "$shard" <<'PY'
from pathlib import Path
import sys,hashlib,subprocess,concurrent.futures,json,os,shutil
work=Path(sys.argv[1]);g=sys.argv[2];out=work/'pkg';root=work/'route'
url='https://raw.githubusercontent.com/patriciomvera/snake_box/c3f144c0126c4ff34c2690180e81fc43e211dadc/checkpoints/q7-derived/even42422/original-route/'
sha=lambda b:hashlib.sha256(b).hexdigest()
required={"333356":{"spine/raw.json":"30ab6110a5349a64e8b649fafa3b8e7bba75b70f5186dc92199ad073e464eec3","spine/audit.py":"aac765013b560d6cc0466ff2f3dae0ff1404ae1935d8aa615744f82aaa4c5151","spine/chain.json":"21211b9c6e69af19cfb13f325dd9883e1c480ba935e40e73ca732f4cb303f680","spine/lint.json":"f2a3bfbe7e5311e271693c37a528ff53fb24930618ab050723cd38aa0fc35c6b","spine/actual-52592259683/verify.py":"b9c6a7f3b94738be29e20888569eb863dc2ad39b88e3a61f10b64246cab8cb3f","spine/actual-52592259683/markers.txt":"5a4ec7e4e15129c019df25f338bb84af441872e4f41f46af30c51ee802d0221e","spine/actual-52592259683/reduction.json":"2a6afa2d7b4bbe2fdd283aa73e8d4b3239f9060b42bbe69a6cf39341a1a81c53","children4/42422444.lint.json":"1e0d898ae7d97de0309f4b503c7bce340587a14413e9e3337ec61d573c665ca7","children4/actual-52595907716/verify.py":"d91c3291ad49c16611987cd463ddce94ec80172e3218e329b8ce9abae68521cf","children4/actual-52595907716/42422444.txt":"00f67b10dc9b9d0063bf508b78785e0cf9c85630ca489dff14cdd832a34a51d9","children4/actual-52595907716/42422444.json":"f8f93ab47d15f37773e260a5469a0a738d1d0c3e0bd6650ef7638b73bec352ca","spine/kit/SHA256SUMS":"f54adb3f36c2a3c2384c847e713b884274b6135eda43aa144debc04325bb1e01","spine/kit/cases.json":"e8bea36b94b477327710aa1d3410cf1c2cbbf61cd7817b51dc2ccc676d5db27e","spine/kit/scope.json":"43a998ee5a4f6bcc5e44dbcae5b658c8c2479a972d45a2cf54f1cf379f8437ab","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.lean":"84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949","spine/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","spine/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.lean":"9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.lean":"1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.lean":"edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.lean":"9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.lean":"b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean":"504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean":"3c7646eb33607ca6a7295678ff8bcdc630d5e12b3d840d74e87fdec3decddbe8","children4/kit/SHA256SUMS":"c6c3d7f09bf9f4457bfe4d21ab4b2bdea537568c7370ebe87151e2c65d43f99a","children4/kit/cases.json":"20275fc981ae74869ba68e5a60aa56fb74532620b2b3f707d5276d330213b26a","children4/kit/scope.json":"4d75e58617373816c11df7f664ee729a5d9f65e15664a9abf0450d11191b5f82","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.lean":"44364e595f08827f47734bfddf000637769ea63c62bdcc9668f2c56841f6f14e","children4/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","children4/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.lean":"9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.lean":"1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.lean":"edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.lean":"9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.lean":"b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean":"504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean":"3c7646eb33607ca6a7295678ff8bcdc630d5e12b3d840d74e87fdec3decddbe8","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.lean":"84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949","spine/kit/pins.py":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67","spine/kit/check-leaves.sh":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8","spine/kit/validate.py":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1","spine/kit/fetch-inputs.py":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6","spine/kit/oma-main.txt":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a","spine/kit/oma-objects.txt":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909","wide802f/allocation.py":"83a0e3913c0a788af5cd2b73605df86c6276f075cb49edf7fb0d7208a836c842","wide802f/333356.plan":"a87a3bdfcad09b19dab817e7eb88f64a6c62c31304e67d9521effe1f573c70ef","wide802f/sideaudit/lineage.json":"80ff666091415314927d3fe3f48ae988d371db370b3dda914fdd8076f4a51ebf","wide802f/sideaudit/lint.json":"9e3d08452bf9a7425c958e37448dd44d728750f7dc31bc773f8ef2cdb20fdcc2","wide802f/sideaudit/static-merged.json":"03f03ef18ba5064588d75e85f70a6032918d24a278c1772d882a3bf5146c5a07","wide802f/preflight/even4_delivery4242244423233.json":"fce0784782dab0e0ca75d0ba8e33f37f686ba9b9e015f1446e284a8de6a1f3e7","wide802f/preflight/424224442.json":"e7e2ec0c295a8bb4a813caccab9d9fa531e8bd06e49f99fa4b36691e950aa6e5","wide802f/preflight/4242244423.json":"40056c07cfcd5675670156715775a4376cea71e578f5dddfd94dc54be6c6b7dd","wide802f/preflight/42422444232.json":"c125daa98bc62139b5232e939fc319b4e862244cdb5258a8c43e389cc38acf2c","wide802f/preflight/424224442323.json":"7977578433f85b8b5a34ce1587ab7a6203c9a3f2f4470913360a077e93203a09","wide802f/sidekit/cases.json":"bb7c8f925a837ab09fd76968484c418e145dfc148edbe24ed8c9b9dad578df40","wide802f/sidekit/SHA256SUMS":"35dff0c6ea71586730c66f87bf61c8d7acaf010fe79076c512efbeba807c4d54","wide802f/sidekit/oma-main.txt":"b2ca0fe06112d218b64646a6d7b3a7e9248bad6ee2c272f9f967be26a8bdfcc2","wide802f/sidekit/oma-objects.txt":"6be86e3136b0205c0954e7de0445faad129b70ecb5c8271cbdc47243835790d6","wide802f/sidekit/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.lean":"d249ff51c4b2473159e3045fd01890ca37a0c1ec8863b92625da2192f81f9082","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.lean":"84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.lean":"5310b38cc2b98dcfebb17ae4cd8d65debde8cc4147ed3144dad67b78bbc951d7","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.lean":"b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.lean":"9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean":"504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.lean":"76503fe46d90e36fe023b284a00e57c643dce044162f0265e871337c61cd7cbd","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.lean":"9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H3.R1.lean":"6578082fc4b115988ea9c69cf4a053039531734844cb6f2141b800676a88977c","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.lean":"44364e595f08827f47734bfddf000637769ea63c62bdcc9668f2c56841f6f14e","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.lean":"edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.lean":"23dd24c859466434d58b2fd08a4e78d7b898d0e8d34fa85b3d555a278ee3e42f","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.lean":"1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean":"3c7646eb33607ca6a7295678ff8bcdc630d5e12b3d840d74e87fdec3decddbe8","wide802f/sidekit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.lean":"8b103844a382f6772ca00c6641d5fcb34b4e6c69367e306e4c6fe6d6c5425488","wide802f/sidekit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","wide802f/sidekit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","wide802f/333356.runtime":"c2e931d6340aa4f96b90501004d06e3954a7d2516938ed685d09b6cfb90c925e","wide802f/actual-52602606599/verify.py":"a1838276c1c2aa64d9a08be31be869ee09296e3b9986ae7e2cd05685d7a2c192","wide802f/actual-52602606599/333356.json":"5b5faa234c6f753bde5505ba76fc98f3f826d39c088ca566e7668011db80714a","wide802f/actual-52602606599/333356.txt":"2d3c85c8804a9a00645a8ef81a45f414e90272f5c1e381063d2fb80ab4791b2d","wide802f/bounded333356/4242244423233.lean":"d39423846dedbfd9dca1b080ef7937f51981e4473eb733c54665b28ec378510a","wide802f/bounded333356/42422444232331.lean":"c54f2420a796410a75a87b59840e44a5254f9bb3af8e5474d4d6ee36db763fbe","wide802f/bounded333356/42422444232332.lean":"477d9b6709d66c402e6b12413ff4f5236e4662c6f667737dc933676eff6e0ce1","wide802f/bounded333356/42422444232333.lean":"7afec579b699b23d666baa6c659bbd1711963b8d0dd2ea9c75593d99fc468e0b","wide802f/bounded333356/scope.json":"b76048a8fad67799b963866357514db7f8cacaed2110bcf51d025982d0791d36","wide802f/bounded333356/review.py":"2d82b7d74588496573da509398e865f46bc5fdbaf06adbc063dc57174f49ae2d","wide802f/bounded333356/original.json":"76e4ff0da0fee479edfb61965d635350564b0ec0698f4aeec1bbbadeee65e70c","wide802f/bounded333356/audit/4242244423233.lint.json":"cf8946dcaa77fa14ac61ebaed6e87b77676263dc7359341adb7432ead20f12a8","wide802f/bounded333356/audit/4242244423233.merged.json":"03f03ef18ba5064588d75e85f70a6032918d24a278c1772d882a3bf5146c5a07","wide802f/bounded333356/audit/42422444232331.lint.json":"ab019490a3537bdfb6a77967c91a8a51228f769d3c5d085f763276a6e3014710","wide802f/bounded333356/audit/42422444232331.merged.json":"6336c79bef746e7973e36de908cbb3f1a2f5e2f8f03a968ebc313e88c5228efb","wide802f/bounded333356/audit/42422444232332.lint.json":"6d7123b63927cccfdc10c78091212c807f8af44742cbcd965de82270236a3c27","wide802f/bounded333356/audit/42422444232332.merged.json":"6336c79bef746e7973e36de908cbb3f1a2f5e2f8f03a968ebc313e88c5228efb","wide802f/bounded333356/audit/42422444232333.lint.json":"1e4545744797c544b3af9bf00d5d25e0f12ea7a7011fae693d6a002e0f643a1d","wide802f/bounded333356/audit/42422444232333.merged.json":"6336c79bef746e7973e36de908cbb3f1a2f5e2f8f03a968ebc313e88c5228efb"},"012347":{"spine/raw.json":"30ab6110a5349a64e8b649fafa3b8e7bba75b70f5186dc92199ad073e464eec3","spine/audit.py":"aac765013b560d6cc0466ff2f3dae0ff1404ae1935d8aa615744f82aaa4c5151","spine/chain.json":"21211b9c6e69af19cfb13f325dd9883e1c480ba935e40e73ca732f4cb303f680","spine/lint.json":"f2a3bfbe7e5311e271693c37a528ff53fb24930618ab050723cd38aa0fc35c6b","spine/actual-52592259683/verify.py":"b9c6a7f3b94738be29e20888569eb863dc2ad39b88e3a61f10b64246cab8cb3f","spine/actual-52592259683/markers.txt":"5a4ec7e4e15129c019df25f338bb84af441872e4f41f46af30c51ee802d0221e","spine/actual-52592259683/reduction.json":"2a6afa2d7b4bbe2fdd283aa73e8d4b3239f9060b42bbe69a6cf39341a1a81c53","children4/42422442.lint.json":"ac2a80d98e4cc7c3f1c6ffbc680ae54cd77745591c8426df593b836363c1f1aa","children4/actual-52595907716/verify.py":"d91c3291ad49c16611987cd463ddce94ec80172e3218e329b8ce9abae68521cf","children4/actual-52595907716/42422442.txt":"b2d38cf2345a94422e6a01088b99bcbef16ad135f5717a7bbd2b87a54aefbafa","children4/actual-52595907716/42422442.json":"7fe779f1b137bdba7f697a5d959d1696d2cb9b28de6b920ec2f35cb79d22db81","spine/kit/SHA256SUMS":"f54adb3f36c2a3c2384c847e713b884274b6135eda43aa144debc04325bb1e01","spine/kit/cases.json":"e8bea36b94b477327710aa1d3410cf1c2cbbf61cd7817b51dc2ccc676d5db27e","spine/kit/scope.json":"43a998ee5a4f6bcc5e44dbcae5b658c8c2479a972d45a2cf54f1cf379f8437ab","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.lean":"84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949","spine/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","spine/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.lean":"9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.lean":"1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.lean":"edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.lean":"9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.lean":"b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean":"504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","spine/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean":"3c7646eb33607ca6a7295678ff8bcdc630d5e12b3d840d74e87fdec3decddbe8","children4/kit/SHA256SUMS":"c6c3d7f09bf9f4457bfe4d21ab4b2bdea537568c7370ebe87151e2c65d43f99a","children4/kit/cases.json":"20275fc981ae74869ba68e5a60aa56fb74532620b2b3f707d5276d330213b26a","children4/kit/scope.json":"4d75e58617373816c11df7f664ee729a5d9f65e15664a9abf0450d11191b5f82","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.lean":"da62d3ef07d908fe2fcacd14cdc318582bcdd06e256bd2fe8815070dbda51045","children4/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","children4/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.lean":"9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.lean":"1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.lean":"edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.lean":"9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.lean":"b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean":"504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean":"3c7646eb33607ca6a7295678ff8bcdc630d5e12b3d840d74e87fdec3decddbe8","children4/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.lean":"84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949","collective/kit/SHA256SUMS":"8cb0ad54fe6f8164f44a601d1ef59b8f5feca5f29f07edf691aa83be5cc1e8b3","collective/kit/cases.json":"d4b77d8325991cec05f11037fe302279af2e80e85712bb12c58fb70cf55302fe","collective/kit/scope.json":"7ac4189e67d616fc2e7b14555e920b0818da8461e5338ada659c3669ad549a05","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.lean":"825c60f0a6d3792bb8f67b2a9269b283082abcf8fdb491a076320ba8576d9c2d","collective/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","collective/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.lean":"9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.lean":"1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.lean":"edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.lean":"9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.lean":"b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean":"504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean":"3c7646eb33607ca6a7295678ff8bcdc630d5e12b3d840d74e87fdec3decddbe8","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.lean":"84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949","collective/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.lean":"da62d3ef07d908fe2fcacd14cdc318582bcdd06e256bd2fe8815070dbda51045","spine/kit/pins.py":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67","spine/kit/check-leaves.sh":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8","spine/kit/validate.py":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1","spine/kit/fetch-inputs.py":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6","spine/kit/oma-main.txt":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a","spine/kit/oma-objects.txt":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909","collective/424224423.lint.json":"4c2847f1f6d1633379f48ffd873b1e0c38de6380ce19767d7d49b91f5c5113da","collective/grouped/spine.plan":"115ab948d7f3b6ea5a2bd532fd567f31e8a4bd8201f9538ca0c0e8a4203c57df","collective/grouped/actual-52599600030/verify.py":"9a9cfe4c96d52aa89f426cc6e45af7871575b516df01586228003d19f63199c4","collective/grouped/actual-52599600030/markers.txt":"1f12f5302298cb478e227f6909735d262ab3996e35e72ceacda2c23e18e1cc9c","collective/grouped/actual-52599600030/accepted.json":"4628a297823f40a7c4331b0919e094cbd20021302eb880ef5f6a8c6c26f311b1","collective/grouped/actual-52599600030/4242244232.lean":"57babbceb12b507c272e5ebd913d67e558aa83d9f5ff14e77fc6c39e50218f81","collective/grouped/actual-52599600030/4242244232.lint.json":"46a6c140c1d5e9ee869de0fb2c1b47a5587ac437c30a5b034b81c1c370e3a59d","wide802f/allocation.py":"83a0e3913c0a788af5cd2b73605df86c6276f075cb49edf7fb0d7208a836c842","wide802f/012347.plan":"7ecf25d7c618165f0138df41bd15a7b9cb67a253311bf0e3530ed130edf06e49","wide802f/audit/lineage.json":"4d6d396f2d4be02251b14ac06a0050835991b06cb8326e09922c11fd9a360a96","wide802f/audit/lint.json":"1aa9569d02bc8c089cb68ca7a9aa52a7b6a9e9858a6f5a044f96b4fcd0a9cf18","wide802f/audit/static-merged.json":"35d04ac1157e30a90f4f457abe512574db98f56842ad50fccd320ed675abbd2d","wide802f/preflight/even4_delivery4242244232223.json":"ff32eaa9f338a6cb94fb7d88c41d6f7f3307dafe9e2eb68f2d4cda259a0dbff8","wide802f/preflight/42422442322.json":"c7a11ab261f15ec9e616e5373969f7ff4c0209c54fa46405fdbe2e7ca6744d1e","wide802f/preflight/424224423222.json":"8cf1718dab00741394278d82a4dcbaeab2cbc9246f033a8d5bfc5327ce2ad4c4","wide802f/kit/cases.json":"f7ca1e3171090cce157565f2dc9a44fce69efd4fab3cfc9e32bc26a125f299d8","wide802f/kit/SHA256SUMS":"7a62d6c0ede3166f01026abf983b24f257d1d4b70b1762aec36713b10567d4ed","wide802f/kit/oma-main.txt":"b2ca0fe06112d218b64646a6d7b3a7e9248bad6ee2c272f9f967be26a8bdfcc2","wide802f/kit/oma-objects.txt":"6be86e3136b0205c0954e7de0445faad129b70ecb5c8271cbdc47243835790d6","wide802f/kit/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.lean":"1033103ddcd245094b725591e880f8c90807a5d0c515afae54093d30a9a28384","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.lean":"84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.lean":"57babbceb12b507c272e5ebd913d67e558aa83d9f5ff14e77fc6c39e50218f81","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.lean":"e54cfd8535f5f0437d1672d962a645dcd6d47037629756dcc669c1d943a83ad1","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.lean":"825c60f0a6d3792bb8f67b2a9269b283082abcf8fdb491a076320ba8576d9c2d","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.lean":"b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.lean":"9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean":"504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.lean":"1aa50f80e4ba4918bcee77cea505e3db10d47b6d9555ceac57cdd1dad6f251db","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.lean":"9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.lean":"edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.lean":"1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean":"3c7646eb33607ca6a7295678ff8bcdc630d5e12b3d840d74e87fdec3decddbe8","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.lean":"8b103844a382f6772ca00c6641d5fcb34b4e6c69367e306e4c6fe6d6c5425488","wide802f/kit/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.R1.lean":"da62d3ef07d908fe2fcacd14cdc318582bcdd06e256bd2fe8815070dbda51045","wide802f/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","wide802f/kit/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","wide802f/012347.runtime":"2c7de323aeb8cb805e0df606ac3bf082283af8e81e6a3178a5d313c19c20900d","wide802f/actual-52602606599/verify.py":"a1838276c1c2aa64d9a08be31be869ee09296e3b9986ae7e2cd05685d7a2c192","wide802f/actual-52602606599/012347.json":"1ab260c90ff18b8256861504a9fa52d4d73ccd65e14b17cf64db158a44317518","wide802f/actual-52602606599/012347.txt":"9cbda03e551063939a5018d5fc324985ed0ad7cf384956cb3bdcc30a62591e6d","wide802f/bounded012347/4242244232223.lean":"751c6dfbe00ac2c8152118d591bcb83f86450e6de7adec067e8a1daace6336bc","wide802f/bounded012347/42422442322231.lean":"3a6aac7e78688db5c7f4ecba6702f590f4685b2454de235bc53097b5f92da060","wide802f/bounded012347/42422442322232.lean":"ee3f44f9a6b5d87b9fb660a7cd28591aad42797d0187f24ea13097fc846276f6","wide802f/bounded012347/42422442322233.lean":"c30c4e2df63db10318b6a553df68f374696280fa6440d704f758218cb137d0d5","wide802f/bounded012347/scope.json":"e9d2b59259201809343e9ec3f6942845b5dbd30eeadf60d04539e77aaa7b5041","wide802f/bounded012347/review.py":"2d82b7d74588496573da509398e865f46bc5fdbaf06adbc063dc57174f49ae2d","wide802f/bounded012347/original.json":"b75eb7b6ef2e18db0b29a278afda94e0a6e7421e3d9e1cfe0be86e7d7f42b476","wide802f/bounded012347/audit/4242244232223.lint.json":"0499804fb83e7f6a175fb835778e8a179a265e7da22cdba714b3c1979c7707a0","wide802f/bounded012347/audit/4242244232223.merged.json":"35d04ac1157e30a90f4f457abe512574db98f56842ad50fccd320ed675abbd2d","wide802f/bounded012347/audit/42422442322231.lint.json":"e10fa9b3ad9bdc4b584324fa709ce8766b2748e15392d32b687f92565733e90a","wide802f/bounded012347/audit/42422442322231.merged.json":"bdc1352dae5b51c858b62fbe9c2b935f658a8cca5848c849b64eae315b7c6967","wide802f/bounded012347/audit/42422442322232.lint.json":"87ce39669662a25d2a11739423d5d40fb28b87b7bff8ac414e7185d2703fbeb3","wide802f/bounded012347/audit/42422442322232.merged.json":"bdc1352dae5b51c858b62fbe9c2b935f658a8cca5848c849b64eae315b7c6967","wide802f/bounded012347/audit/42422442322233.lint.json":"4cd69bc676ceb0689399a7cf58b70f7ffac253838ec4fb8a4522e2d2c3c26be4","wide802f/bounded012347/audit/42422442322233.merged.json":"bdc1352dae5b51c858b62fbe9c2b935f658a8cca5848c849b64eae315b7c6967"}}[g]
groups={}
for f,h in required.items():groups.setdefault(h,[]).append(f)
def fetch(h):
 names=groups[h];f=names[0]
 if False:
  b=(Path(os.environ['DRY_PACKAGE'])/f.replace('wide802f/','wide/')).read_bytes()
 else:
  b=subprocess.check_output(['curl','-q','--proto','=https','--max-time','90','--retry','6','--retry-all-errors','-fsSL',url+f])
 assert sha(b)==h,f
 for name in names:
  p=root/name;p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(b)
with concurrent.futures.ThreadPoolExecutor(6)as pool:list(pool.map(fetch,groups))
base=root/'wide802f'
plan=subprocess.check_output(['python3','-I','-B',str(base/'allocation.py'),g])
assert plan==(base/(g+'.plan')).read_bytes()
print('PRIOR_PLAN_VERIFIED',g)
kit=base/('kit' if g=='012347' else 'sidekit')
for f in ('oma-main.txt','oma-objects.txt'):shutil.copyfile(kit/f,out/f)
for f in ('validate.py','fetch-inputs.py','check-leaves.sh','pins.py'):
 shutil.copyfile(root/'spine'/'kit'/f,out/f)
p=out/'validate.py';s=p.read_text()
assert s.count("==4+len(spec['inputs'])")==1
p.write_text(s.replace("==4+len(spec['inputs'])","==3+len(spec['inputs'])"))
key='even4_delivery'+('4242244232223' if g=='012347' else '4242244423233')
split=base/('bounded'+g)
subprocess.run(['python3','-I','-B',str(split/'review.py'),g],check=True)
audit=json.loads((base/'actual-52602606599'/(g+'.json')).read_bytes())
scope=json.loads((split/'scope.json').read_bytes())
assert audit['failed']==key and audit['failure']['source']==scope['rejected']
blocked={scope['rejected']}|{v['source'] for v in audit['accepted'].values()}
a=scope['cases'][key]
assert a['ordered_sha256']==audit['failure']['inputs']
assert a['inputs']==json.loads((kit/'cases.json').read_bytes())[key]['inputs']
for f in a['inputs']:
 (out/f).parent.mkdir(exist_ok=True,parents=True)
 shutil.copyfile(kit/f,out/f)
allcases={}
order=['','3','1','2'] if g=='012347' else ['','3','2','1']
for suffix in order:
 k=key+suffix;v=scope['cases'][k]
 assert v['sha256'] not in blocked and k[len('even4_delivery'):] not in audit['accepted']
 assert v['inputs']==a['inputs']+([a['file']] if suffix else [])
 assert v['ordered_sha256']==[sha((out/f).read_bytes()) for f in v['inputs']]
 assert v['subgoals']==(0 if suffix else 3)
 src=split/(k[len('even4_delivery'):]+'.lean')
 assert sha(src.read_bytes())==v['sha256']
 (out/v['file']).parent.mkdir(exist_ok=True,parents=True)
 shutil.copyfile(src,out/v['file'])
 allcases[k]={name:v[name] for name in ('inputs','file','sha256','target','subgoals')}
assert set(allcases)==set(scope['cases'])
before=''
with (work/'schedule').open('w')as fp:
 for k,c in allcases.items():
  assert c['file']==('reductions/'+c['target']+'.R1.lean' if c['subgoals'] else 'proofs/'+c['target']+'.lean')
  assert sha((out/c['file']).read_bytes())==c['sha256']
  print('Q7_LINEAGE',k,c['sha256'],*[sha((out/x).read_bytes())for x in c['inputs']])
  print(k,before,file=fp);before=key
(out/'cases.json').write_text(json.dumps(allcases,sort_keys=True)+'\n')
(out/'SHA256SUMS').write_text(''.join(sha(x.read_bytes())+'  '+str(x.relative_to(out))+'\n'for x in sorted(out.rglob('*'))if x.is_file()and x.name!='SHA256SUMS'))
PY
echo "Q7_PLAN $shard $(cut -d' ' -f1 "$work/schedule"|paste -sd' ')"
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then echo "PLAN_ONLY_OK $shard";exit 0; fi
test "$(uname -m)" = x86_64
curl -q --proto '=https' -fsSL --retry 4 https://deb.debian.org/debian/pool/main/t/time/time_1.9-0.1_amd64.deb -o "$work/time.deb"
echo "d449fb1c5c0bf780de04bd9cb5c25e09992cc1ed714567a6e195aed8aa94a123  $work/time.deb" | sha256sum --quiet -c -
dpkg-deb -x "$work/time.deb" "$work/native"
timer="$work/native/usr/bin/time"
echo "8f691f006f1e922e59889531a641409df3652f95095bf492191dfac1c61c57ab  $timer" | sha256sum --quiet -c -
"$timer" -f 'GNU_TIME_SELFTEST elapsed=%e peak_kb=%M exit=%x' /bin/true
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || { echo "Missing required $c"; exit 69; }; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh; fi
fi
if ! command -v elan >/dev/null; then
  curl -q --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"

lean --version

# Fetch only the exact pinned public Git objects before unchanged probe.
fetch_exact() {
  local dst="$1" remote="$2" rev="$3"
  git init -q "$dst"
  git -C "$dst" remote add origin "$remote"
  for delay in 0 15 45 90;do
    sleep "$delay"
    if timeout 420 git -C "$dst" fetch --no-tags --depth=1 origin "$rev";then break;fi
  done
  git -C "$dst" checkout -q --detach "$rev"
  test "$(git -C "$dst" rev-parse HEAD)" = "$rev"
}
fetch_exact "$run/FC" https://github.com/google-deepmind/formal-conjectures.git 9097e2f90e66d2f6244209cb1c07f7120d17ec53
echo "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  $run/FC/lake-manifest.json" | sha256sum --quiet -c -
fetch_exact "$run/FC/.lake/packages/mathlib" https://github.com/leanprover-community/mathlib4 0df444a360eaa60ab8c11dca51a86af692955474
bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$save/$d"; done
  test -z "$(git -C "$fc" status --porcelain)"
}

out="$work/results"; mkdir "$out";oma="$out/oma";mode=check
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM

  git init -q "$oma"
  cd "$oma"
  git remote add origin https://github.com/lefttosolve2/open-math-agents.git
  for wait_time in 0 30 60 120; do
    sleep "$wait_time"
    if git fetch --no-tags --filter=blob:none --depth=1 origin "$OMA_LINT_BASE"; then break; fi
  done
  python3 -B "$pkg/fetch-inputs.py"
cut -d ' ' -f3 "$pkg/oma-objects.txt" | sed 's|^|/|' | git sparse-checkout set --no-cone --stdin
git checkout -q --detach "$OMA_LINT_BASE"
source_tree=$oma
cd "$out"

one() {
  set -euo pipefail
  dest="$out/$1"
  mkdir "$dest"
  cp -a "$source_tree" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$1" 2>&1 | tee "$dest/lint.log"
  if [[ $mode == lint ]]; then exit 0; fi
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  if [[ -e .oma/verdict.json ]];then echo 'Unexpected stale verdict';exit 6;fi
  rc=0
  "$timer" -f "Q7_TIME $1 elapsed=%e peak_kb=%M exit=%x" bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
  grep '^Q7_TIME ' "$dest/check.log" || true
  echo "Client exit $rc" | tee -a "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  echo "PUBLIC_VERDICT $1 $(gzip -n -c "$dest/verdict.json" | base64 -w0)"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PYTHON'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
print(v.get('verdict'),v.get('reason'),v.get('log','')[-500:])
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PYTHON
  cd "$dest"
  sha256sum check.log lint.log verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  grep -q 'OMA guard: ok' verdict.json
  grep -q 'Client exit 0' check.log
  grep -q '^Q7_TIME .*exit=0' check.log
  python3 -I - "$pkg/cases.json" "$1" <<'PY'
import json,sys
from pathlib import Path
c=json.load(open(sys.argv[1]))[sys.argv[2]]
assert json.load(open('tests/lineage.json'))['sha256']==c['sha256']
assert Path('tests/identifier').read_text().strip()==Path(c['file']).stem
assert 'sorryAx' not in json.load(open('verdict.json'))['log']
PY
  echo "Verified $id"
}

declare -A passed=()
result=0
while read -r -u 9 key children; do
  blocked=0
  for child in $children; do
    if [[ -z ${passed[$child]:-} ]];then blocked=1;continue;fi
    (cd "$out/$child" && sha256sum --quiet -c checked.sha256) || blocked=1
  done
  if [[ $blocked == 1 ]];then echo "Q7_BLOCKED $key";exit 1;fi
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_HF_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_HF_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    python3 -I - "$pkg/cases.json" "$dest" "$key" <<'PY'
import sys,json,hashlib
from pathlib import Path
pkg=Path(sys.argv[1]).parent;dst=Path(sys.argv[2]);c=json.load(open(sys.argv[1]))[sys.argv[3]]
assert [l.split()[2:] for l in (dst/'lint.log').read_text().splitlines() if l.startswith('Proposed ancestor ')]==[[Path(p).name,hashlib.sha256((pkg/p).read_bytes()).hexdigest()]for p in c['inputs']]
assert json.load(open(dst/'tests/ancestors.json'))['ok']
assert json.load(open(dst/'tests/lineage.json'))['rev']=='802f9f5af5322212e4719d7f482b750c29cf6ea6'
PY
    passed[$key]=1
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;exit 1
  fi
done 9<"$work/schedule"
exit "$result"

