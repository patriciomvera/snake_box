# The 39 archived supports

**Historical stage.** See [the complete public-source certificate](../geometry26/README.md) for the replacement coverage and all four checker lanes.

The four exact targets C2.H2.H1, C3.H1.H1, C3.H2.H1 and C3.H3.H1 share one proposition. This is a local proof with archived dependencies. It earns no official credit.

The old 26-edge extension proof deletes the final vertex of the second path, covers the shortened pair using the 25-edge banks, then checks which vertices can be restored. Its 39 resulting masks suffice. No light-side proof or 26-edge split classifier is needed here.

In 37 masks a cut separates the occupied vertices into two sets of 14 with no edge across the cut. A connected path cannot have 15 vertices there. Each remaining mask contains an isolated vertex. Every vertex on either of the requested paths has a neighbor because both lengths are positive. These two tests are verified directly on the saved masks in Masks26.lean. Run "lean -j1 -s65536 Masks26.lean" with Lean 4.33.1.

Apply26.lean applies Q7Extend.restore with Q7Extend.allTests. Its mask list agrees by definitional equality. The isometry and exact support equivalence supply injectivity, adjacency and absence of isolated vertices. The local axiom reports for all four applications contain only propext, Classical.choice and Quot.sound.

For a full local replay use "bash replay.sh /path/to/bank" from this directory. The following SHA-256 pins refer to external archives, which are not distributed in this repository.

    31ab871ce3b867825401a3e0af580fdd40baf6e3ca9fd904ae0ee26cfd98bc96  Q7-C3-Extended26.tar.xz
    c4eaf9c2a756e0f9c62f04a33a1f5df62a2f1e9354c30e9ddf22c89099dc8bab  Q7-D700-full.zip
    34b494d1f20b34b2bb0d83497290f446bed62b1e55bb0b7c93279786045a243c  Q7-C3-d94494dab.zip
    5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1  Higher-base.zip

The missing public step is compact coverage of these supports. The archived proof imports Heavy25Closed. A source import inventory for that module found 2,158 local files totaling 7,629,402 bytes. That figure includes unused declarations and is not a lower bound. The unmodified bank cannot fit in the standard 524,288-byte single file. No combinatorial search was repeated.
