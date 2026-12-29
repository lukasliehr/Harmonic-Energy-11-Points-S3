#!/usr/bin/env python3
"""Fetch the certificates for 11 points, check them and unpack them into this folder.

    python3 Certificates/unpack.py                 fetch the archives, check them, unpack them, check the files
    python3 Certificates/unpack.py --from FOLDER   the same with archives that lie in FOLDER
    python3 Certificates/unpack.py --check         only compare the unpacked files with MANIFEST.sha256
    python3 Certificates/unpack.py --clean         remove the unpacked files (the archives stay)

The archives are the files of the release `certificates` of this repository. The program looks for them in the folder
`archives` next to this file, or in FOLDER. Archives that are not there are downloaded with the GitHub command line
program `gh`. Without `gh`, download the files of the release in a browser and put them into the folder `archives`.

`ARCHIVES.sha256` lists the SHA-256 of every archive, `MANIFEST.sha256` that of every file that Lean reads. The program
unpacks an archive only if its SHA-256 is that of the list. It needs Python 3.6 or later with xz support.
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
RELEASE = "certificates"
FILE = re.compile(r"(first|middle|valley|split)/[0-9]{3}\.bin")


def read_list(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as lines:
        return {n: d for d, n in (line.rstrip("\n").split("  ", 1) for line in lines if line.strip())}


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def state(job):
    path, expected = job
    return path, "missing" if not os.path.exists(path) else "ok" if digest(path) == expected else "different"


def download(names, folder):
    if shutil.which("gh") is None:
        sys.exit("The program `gh` was not found. Download the files of the release `%s` in a browser and put them into\n%s" % (RELEASE, folder))
    os.makedirs(folder, exist_ok=True)
    command = ["gh", "release", "download", RELEASE, "--dir", folder]
    for name in names:
        command += ["--pattern", name]
    print("downloading %d archives into %s" % (len(names), folder), flush=True)
    if subprocess.run(command, cwd=HERE).returncode:
        sys.exit("`gh release download %s` failed" % RELEASE)


def unpack(job):
    path, manifest = job
    n = 0
    with tarfile.open(path, "r:xz") as archive:
        for member in archive:
            if not (member.isfile() and FILE.fullmatch(member.name)):
                raise ValueError("unexpected entry %r in %s" % (member.name, path))
            data = archive.extractfile(member).read()
            if hashlib.sha256(data).hexdigest() != manifest.get(member.name):
                raise ValueError("%s in %s differs from MANIFEST.sha256" % (member.name, path))
            target = os.path.join(HERE, *member.name.split("/"))
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with open(target + ".part", "wb") as f:
                f.write(data)
            os.replace(target + ".part", target)
            n += 1
    return path, n


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--from", dest="folder", default=os.path.join(HERE, "archives"))
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--clean", action="store_true")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    a = parser.parse_args()
    manifest, archives = read_list("MANIFEST.sha256"), read_list("ARCHIVES.sha256")
    files = [(os.path.join(HERE, *n.split("/")), d) for n, d in sorted(manifest.items())]
    if a.clean:
        gone = [p for (p, _), n in zip(files, sorted(manifest)) if FILE.fullmatch(n) and os.path.exists(p)]
        for p in gone:
            os.remove(p)
        print("removed %d files" % len(gone))
        return
    with ProcessPoolExecutor(max(1, a.jobs)) as pool:
        if not a.check and any(s != "ok" for _, s in pool.map(state, files)):
            folder = os.path.abspath(a.folder)
            paths = [(os.path.join(folder, n), d) for n, d in sorted(archives.items())]
            absent = [os.path.basename(p) for p, _ in paths if not os.path.exists(p)]
            if absent:
                download(absent, folder)
            bad = ["%s: %s" % (s, p) for p, s in pool.map(state, paths) if s != "ok"]
            if bad:
                sys.exit("\n".join(bad))
            print("all %d archives have the listed SHA-256" % len(paths), flush=True)
            n = sum(k for _, k in pool.map(unpack, [(p, manifest) for p, _ in paths]))
            print("unpacked %d files" % n, flush=True)
        bad = ["%s: %s" % (s, p) for p, s in pool.map(state, files) if s != "ok"]
    if bad:
        sys.exit("\n".join(bad[:20] + ["%d files are missing or different" % len(bad)]))
    print("all %d files have the listed SHA-256" % len(files))


if __name__ == "__main__":
    main()
