# Sourced only by the Roll318 verifier when explicitly requested.
cd "$here/../after318"
sha256sum -c --quiet sources.sha256
mkdir "$work/donors"
if [[ $mode == import ]]; then
  (cd "$bank"; sha256sum --quiet -c "$here/../after318/dependency.sha256")
  tar -xJf "$bank/Q7-donors-after318.tar.xz" -C "$work/donors"
  (cd "$work/donors"; sha256sum --quiet -c SHA256SUMS)
  cmp modules "$work/donors/modules"
  while read -r m; do
    cmp "$m.lean" "$work/donors/$m.lean"
    test -s "$work/donors/objects/$m.olean"
  done < modules
  export LEAN_PATH="$work/donors/objects:$LEAN_PATH"
else
  export LEAN_PATH="$work/donors:$LEAN_PATH"
  while read -r m; do
    lean -j1 -M 4000 -o "$work/donors/$m.olean" "$m.lean"
  done < modules
fi
lean -j1 Join318.lean >"$work/join"
lean -j1 AuditDonors.lean >>"$work/join"
diff -u expected.txt "$work/join"
cat "$work/join"
