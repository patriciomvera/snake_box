"""Fetch the public files needed by this check at the exact pinned OMA commit."""
import hashlib, os, pathlib, subprocess as sp, sys
root=pathlib.Path(__file__).resolve().parent
rev=(root/'oma-main.txt').read_text().strip()
def git(*args,body=None):
    return sp.check_output(['git',*args],input=body).decode().strip()
if git('rev-parse',rev+'^{commit}') != rev:
    raise SystemExit('Missing pinned revision')
for line in (root/'oma-objects.txt').read_text().splitlines():
    expected,checksum,name=line.split()
    if git('ls-tree',rev,'--',name).split()[2] != expected:
        raise SystemExit('Wrong Git blob for '+name)
    url='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'+rev+'/'+name
    print('Verifying',name,flush=True)
    try:
        data=sp.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json',
                              '/repos/lefttosolve2/open-math-agents/git/blobs/'+expected])
    except sp.CalledProcessError:
        data=sp.check_output(['curl','--proto','=https','--max-time','80','--retry','5',
                              '--retry-max-time','240','--retry-all-errors','-fsS',url])
    if hashlib.sha256(data).hexdigest()!=checksum or git('hash-object','--stdin',body=data)!=expected:
        raise SystemExit('Unexpected public source '+name)
    # Make the verified unmodified blob available to the sparse checkout before Git materializes it.
    if git('hash-object','-w','--stdin',body=data)!=expected:
        raise SystemExit('Could not store '+name)
