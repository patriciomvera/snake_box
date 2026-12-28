# Offline C4 even 001247 matrix

This directory does not trigger Actions. The workflow template SHA-256 is a5c9195539694a0e2509dce7115ec461dd711080c17f7181047a6919efe8d307.
The pinned runner at 09619e2490f1c3e5b86478f71c21777fdc20b728 has SHA-256 fd1c36c30de6ef49265f1554417a9277c7821b4cd8a0d5909483fa74820098c7.
The kit at 5ac365ead0363807c43388f33e3ecba97e803861 binds the ordered inputs, source bytes and pinned checker via kit/SHA256SUMS (SHA-256 c39c14e46b3a5565934cce72f25e4abb6f068b85210e8962805a674298481e37).

Only activate on the named checkpoint branch after fresh capacity and receipt checks.
Use the exact matrix.yml bytes as .github/workflows/q7-even-112256-warm.yml.
Three standard workers process first, second and third in postorder. Each reduction requires its local child verdicts and checksums. The last worker depends on success of all three and requires the 65 complete raw receipt sets from the same workflow attempt before it can start its five joins. The final target is even4_delivery424224421. No HF invocation.

Run VERIFY_ONLY=1 bash run.sh GROUP 0 for each group to check the public source selector without Lean. This mode never verifies a proof. An empty evidence directory in normal join mode was rejected at the prerequisite set comparison before checker setup. The offline template and shell steps passed syntax checks. No acceptance is claimed by this package.
