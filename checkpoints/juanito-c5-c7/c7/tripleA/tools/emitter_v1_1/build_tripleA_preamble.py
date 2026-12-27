#!/usr/bin/env python3
"""Build self-contained tripleA_preamble.lean (Wedge + Replay + ReplayFast + CertH7 + Q7.OrbitH7)."""
import re
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
TA = WORK / "tripleA_work"
W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")

c214_lines = (WORK / "compact_214_generated/vseven_delivery214131212.lean").read_text().splitlines()
wedge_body = "\n".join(c214_lines[2:360])

wedge_extra = """
def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

end Wedge
"""

replay_min = """
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay
"""

bsrc = (W / "build_vseven_21433121_store4.py").read_text()
m_rf = re.search(r'replay_fast_block = """(.*?)"""', bsrc, re.S)
assert m_rf
packed_group = """
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))
"""
replay_fast = m_rf.group(1).replace("end ReplayFast", packed_group + "\nend ReplayFast", 1)

peel_helper = """
private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm
"""

def strip_imports_and_opts(txt: str) -> str:
    out = []
    for l in txt.splitlines():
        s = l.strip()
        if s.startswith("import ") or s.startswith("#print axioms") or s.startswith("set_option "):
            continue
        out.append(l)
    return "\n".join(out)

geo_txt = strip_imports_and_opts((TA / "Geo.lean").read_text())
geo_txt = geo_txt.replace("open Q7.Orbit001247 Higher", "open Wedge")
geo_txt = geo_txt.replace("theorem charge ", "set_option maxHeartbeats 5000000 in\ntheorem charge ")
geo_txt = geo_txt.replace("theorem geometry ", "set_option maxHeartbeats 5000000 in\nset_option maxRecDepth 4096 in\ntheorem geometry ")

common_txt = strip_imports_and_opts((TA / "Common.lean").read_text())
cert_defs = """namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge
"""
common_txt = common_txt.replace("namespace CertH7\nopen Q7.OrbitH7 Q7.Orbit001247", cert_defs)
common_txt = common_txt.replace(
    "theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=\n  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩",
    "theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=\n  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩"
)
common_txt = common_txt.replace(
    "theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=\n  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩",
    "theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=\n  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩"
)
common_txt = common_txt.replace("open Q7.Orbit001247\nnamespace Q7.OrbitH7\nopen SnakeCut SnakeOneCrossing SnakePairPacking CertH7", "namespace Q7.OrbitH7\nopen Wedge CertH7")
common_txt = common_txt.replace(
    "  sh : Higher.Sheet p 7 t d\n  num : Higher.crossings p = 7",
    "  sh : Wedge.Sheet p 7 t d\n  ends : (p 0).1 ≠ (p 51).1"
)
common_txt = common_txt.replace(
    "  have a := Higher.lastSide p (by rw [h.num])\n  exact if_neg (Ne.symm a)",
    "  exact if_neg (Ne.symm h.ends)"
)
common_txt = common_txt.replace("theorem Physical.forest ", "set_option maxHeartbeats 2000000 in\nset_option maxRecDepth 4096 in\ntheorem Physical.forest ")

graph_txt = strip_imports_and_opts((TA / "Graph.lean").read_text())
graph_txt = graph_txt.replace("open SnakeCut SnakeOneCrossing SnakePairPacking CertH7 Q7.Orbit001247", "open Wedge CertH7")
graph_txt = graph_txt.replace("simp [productAdj,e,col,SnakeCross45Parallel.packedVertex,adj_pack]", "simp [e,col,adj_pack]")
graph_txt = graph_txt.replace("simp [productAdj,e,col,SnakeCross45Parallel.packedVertex,pack_injective.eq_iff]", "simp [e,col,pack_injective.eq_iff]")
graph_txt = graph_txt.replace("theorem cap7 ", "set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 12000 in\ntheorem cap7 ")
graph_txt += "\nend Q7.OrbitH7\n"

counts_txt = strip_imports_and_opts((TA / "Counts.lean").read_text())
counts_txt = counts_txt.replace("open Q7.Orbit001247 CertH7", "open Wedge CertH7")
counts_txt = counts_txt.replace(
    "exact List.mem_filter.mpr ⟨hx,decide_eq_true ((Higher.compatible h.sh).2.2.1 x hx)⟩",
    "obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩"
)
counts_txt += "\nend Q7.OrbitH7\n"

more_txt = strip_imports_and_opts((TA / "More.lean").read_text())
more_txt = more_txt.replace("open SnakeCut SnakeOneCrossing SnakePairPacking CertH7 Q7.Orbit001247", "open Wedge CertH7")
more_txt = more_txt.replace("Higher.tight", "Wedge.tight")
more_txt = more_txt.replace("Higher.cube", "Wedge.cube")
more_txt = more_txt.replace("Higher.near", "Wedge.nearSet")
more_txt = more_txt.replace("Higher.cap", "Wedge.cap")
more_txt = more_txt.replace("Higher.oddBudget", "Wedge.oddBudget")
more_txt = more_txt.replace("Higher.bit", "Wedge.bit")
more_txt = more_txt.replace("theorem lower ", "set_option maxHeartbeats 3000000 in\nset_option maxRecDepth 16000 in\ntheorem lower ")
more_txt = more_txt.replace("theorem Physical.horiz ", "set_option maxHeartbeats 3000000 in\nset_option maxRecDepth 16000 in\ntheorem Physical.horiz ")
more_txt += "\nend Q7.OrbitH7\n"

proofs_txt = strip_imports_and_opts((TA / "Proofs.lean").read_text())
proofs_txt = proofs_txt.replace("open CertH7 Q7.Orbit001247", "open Wedge CertH7")
proofs_txt = proofs_txt.replace("theorem up ", "set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 10000 in\ntheorem up ")
proofs_txt = proofs_txt.replace("theorem low ", "set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 10000 in\ntheorem low ")
proofs_txt += "\nend Q7.OrbitH7\n"

preamble = "\n".join([
    wedge_body,
    wedge_extra,
    replay_min,
    replay_fast,
    peel_helper,
    geo_txt,
    common_txt,
    graph_txt,
    counts_txt,
    more_txt,
    proofs_txt,
]) + "\n"

out_p = WORK / "tripleA_preamble.lean"
out_p.write_text(preamble)
print(f"Wrote {out_p} ({len(preamble)} bytes, {len(preamble.splitlines())} lines)")
