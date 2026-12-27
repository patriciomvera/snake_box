import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128652524994576) (lf 90119) (lf 90119)) (lf 417827) (lf 58829979639883) (lf 1135037413930401964)) (node (node (lf 918828892453707914) (lf 14631067738) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 133605092925651) (lf 68727329366077)) (node (node (lf 17044108140563) (lf 14630559834) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 12765570287955624935450) (lf 3408175)) (node (lf 102815008776339) (lf 139100905971869) (lf 127008828350631) (lf 3359079))) (node (node (node (lf 4764852231) (lf 126454038577176) (lf 4764852231) (lf 4764852231)) (lf 3691323431) (lf 981897982156300426) (lf 64329148424243)) (node (node (lf 113809185431691) (lf 113261912113206) (lf 113809185431691) (lf 113809185431691)) (lf 166029477330958) (lf 7852499029) (lf 8658067577)) (node (node (lf 87421443301523) (lf 136354877866086) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297269) (lf 12839492372788570325020) (lf 3473723)) (node (lf 103914654638235) (lf 581699) (lf 136905372803303) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 7046766631) (lf 1062970472097464460) (lf 68727597867123)) (node (node (lf 97317584773261) (lf 128655343566906) (lf 97317584773261) (lf 97317584773261)) (lf 131953275011240) (lf 1540278906820018198) (lf 3449251)) (node (lf 1261025489527685140) (lf 1414162721943142426) (lf 139103053652125) (lf 3342661)) (node (lf 88521357615255) (lf 56630687899719) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 10403029131) (lf 128653464518686) (lf 10403029131) (lf 10403029131)) (lf 7181131819) (lf 7583948877) (lf 139104664330421)) (node (node (lf 14161191059) (lf 119860592590926) (lf 14161191059) (lf 14161191059)) (lf 102816619585683) (lf 16711868569) (lf 3440927)) (node (lf 50029859659795) (lf 33539064504349) (lf 128658297348258) (lf 3424599)) (node (lf 2214830097) (lf 1035945575865450695) (lf 59930564993069) (lf 3473791)))) (node (node (node (node (lf 9518817198302440800262) (lf 138548129792016) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466531) (lf 99740291179273090748661770) (lf 62129722695729)) (node (node (lf 1140973575) (lf 15704342563) (lf 1140973575) (lf 1140973575)) (lf 12685025453) (lf 133604958691475) (lf 14020102025498287898684)) (node (node (lf 30238650343447) (lf 133055537627226) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 120410684874907) (lf 3522863)) (node (lf 120409073901723) (lf 1135011022027194524) (lf 127558852591782) (lf 3506535))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (lf 6912663591) (lf 630859) (lf 1666395641519685682)) (node (node (lf 113810124955787) (lf 126456051843126) (lf 113810124955787) (lf 113810124955787)) (lf 401449) (lf 16443416787) (lf 1056889)) (node (node (lf 100615582834823) (lf 136355146301546) (lf 100615582834823) (lf 100615582834823)) (lf 1116994424628740264) (lf 14832853149) (lf 3350935)) (node (lf 8117414157133615939724) (lf 598083) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 52232104534087) (lf 64329148440629)) (node (node (lf 792721505079378056) (lf 138550948364346) (lf 792721505079378056) (lf 792721505079378056)) (lf 63225878454323) (lf 14430134423) (lf 3383707)) (node (lf 12416393353) (lf 103916399648939) (lf 6376087583) (lf 3260747)) (node (lf 10805829775) (lf 98530627489893313900199942) (lf 129207851638955) (lf 3539321))) (node (node (node (lf 11476787339) (lf 138549069316126) (lf 11476787339) (lf 11476787339)) (lf 129204227498123) (lf 1513271052682756168) (lf 1135043461982617780)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 2040009) (lf 3178789)) (node (lf 50031738707987) (lf 68723570860061) (lf 860261) (lf 3359067)) (node (lf 10805829789) (lf 1646665) (lf 110016824881924623227781164) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (lf 1384611) (lf 113813212455051) (lf 16175169768)) (node (node (lf 2080497675) (lf 16241279011) (lf 2080497675) (lf 2080497675)) (lf 15906349229) (lf 133605361344659) (lf 139104597410012)) (node (node (lf 47832447000599) (lf 15704342629) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 120960977551514) (lf 3359031)) (node (lf 8043618172539944263826) (lf 12483739806) (lf 62129454243881) (lf 3342697))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 100616656707719) (lf 893005) (lf 134706483585203)) (node (node (lf 927828394321764490) (lf 136351656640566) (lf 927828394321764490) (lf 927828394321764490)) (lf 7583703057) (lf 16443482325) (lf 3195139)) (node (node (lf 118209782145171) (lf 138554572243056) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 121510733389981) (lf 3473729)) (node (lf 18144022454287) (lf 11953940565911115726914) (lf 1080992019110232232) (lf 3359091))) (node (node (node (lf 1138699) (lf 100066161770526) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 12322848423038629232654) (lf 139104933028083)) (node (node (lf 3422724115) (lf 827459) (lf 3422724115) (lf 3422724115)) (lf 63225610002451) (lf 1761493) (lf 3424537)) (node (lf 32437673631771) (lf 12550758555) (lf 1810593) (lf 3490127)) (node (lf 18144022470681) (lf 113812943986823) (lf 129758144315562) (lf 3391869))) (node (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 63227623530515) (lf 206716776947828)) (node (node (lf 15944596496403) (lf 119861129461846) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 1117010369560772760) (lf 3326245)) (node (lf 87421711769747) (lf 8389107757) (lf 57731273482279) (lf 3490139)) (node (lf 88521223381137) (lf 1646791) (lf 139104127639757) (lf 100065222246416)))) (node (node (node (node (lf 1105927) (lf 113259898847256) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 129207314800843) (lf 132506990739632)) (node (node (lf 43432789794823) (lf 16912449571) (lf 43432789794823) (lf 43432789794823)) (lf 3288653839) (lf 1089990970819895442) (lf 1139544861982818492)) (node (node (lf 30238650327047) (lf 16912449637) (lf 30238650327047) (lf 30238650327047)) (lf 12282388631) (lf 68725718605901) (lf 3506487)) (node (lf 1286173) (lf 175930450870320) (lf 66528037642313) (lf 3457387))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (lf 819747502366670982) (lf 13758980237) (lf 134156727763122)) (node (node (lf 3288473615) (lf 117660227125306) (lf 3288473615) (lf 3288473615)) (lf 7583703057) (lf 52232641470487) (lf 3293443)) (node (lf 6715326495144419672198) (lf 32439015923739) (lf 16980353229) (lf 3178821)) (node (lf 10551960966121102983190) (lf 14228750536) (lf 59930564976683) (lf 3506547))) (node (node (node (lf 5033287691) (lf 117658348077086) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 113813011087502) (lf 139104664576181)) (node (node (lf 3422773267) (lf 16241279043) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 2040023) (lf 3375389)) (node (lf 32437539397643) (lf 4094124085) (lf 106993846205060452603936802) (lf 3293523)) (node (lf 2214846489) (lf 127008023109831) (lf 68727060930667) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 13825761358) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 102157552558725185994768402) (lf 16712114361)) (node (node (lf 86321931657363) (lf 131955757547606) (lf 86321931657363) (lf 86321931657363)) (lf 7852236853) (lf 52232909840411) (lf 3244331)) (node (lf 120407060603027) (lf 139100906021045) (lf 1612345848116068390) (lf 3162467)) (node (lf 725166411895472272) (lf 1646729) (lf 139104396091565) (lf 117657408552976))))) (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (lf 811043) (lf 50033081278475) (lf 1135039063399170220)) (node (node (lf 1171471) (lf 1335397) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 118211795902611) (lf 14020102025498824900700)) (node (node (lf 30238247673875) (lf 126458467762266) (lf 30238247673875) (lf 30238247673875)) (lf 16443187381) (lf 12765570287405265141786) (lf 3440943)) (node (lf 120407194820755) (lf 139100905906333) (lf 127558852821190) (lf 3408231))) (node (node (node (lf 2617434119) (lf 128653061865496) (lf 2617434119) (lf 2617434119)) (lf 6912548903) (lf 1053955576194228362) (lf 63228563054643)) (node (node (lf 87420906365063) (lf 117659958689846) (lf 87420906365063) (lf 87420906365063)) (lf 166029074677774) (lf 7852433429) (lf 8658067569)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 14832853205) (lf 3506491)) (node (lf 6936696433977169445004) (lf 614467) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 128653330300956) (lf 84122371432583) (lf 84122371432583)) (lf 3288670217) (lf 1695823) (lf 66528306159701)) (node (node (lf 720655664502898824) (lf 131953878499386) (lf 720655664502898824) (lf 720655664502898824)) (lf 1466419) (lf 1540282755446259734) (lf 3482023)) (node (lf 1261025489527685128) (lf 12685107379) (lf 9298154428528259072156) (lf 3211591)) (node (lf 88521357615247) (lf 56630687948871) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 11476770955) (lf 131951999451166) (lf 11476770955) (lf 11476770955)) (lf 7181000715) (lf 7583948873) (lf 1135043461982863540)) (node (node (lf 10403111059) (lf 13825253454) (lf 10403111059) (lf 10403111059)) (lf 133603213631667) (lf 2040021) (lf 3473695)) (node (lf 32437673615371) (lf 68723570860085) (lf 133056343859362) (lf 3473751)) (node (lf 2214797329) (lf 963883583378350214) (lf 68727060930637) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 1859747) (lf 99740291233316286277107722) (lf 8657969261)) (node (node (lf 2080514063) (lf 15704809578) (lf 2080514063) (lf 2080514063)) (lf 11879686285) (lf 133605361377491) (lf 139104664527069)) (node (node (lf 47830836387863) (lf 136354072559706) (lf 47830836387863) (lf 47830836387863)) (lf 170427993702438) (lf 120960977617098) (lf 3162419)) (node (lf 120409073868947) (lf 1532087) (lf 127008761233574) (lf 3539303))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 6912532487) (lf 6241755211) (lf 1666395090623021106)) (node (node (lf 113810124955783) (lf 128655075131446) (lf 113810124955783) (lf 113810124955783)) (lf 7583703081) (lf 14295916693) (lf 1056881)) (node (node (lf 118209782161559) (lf 138554169589866) (lf 118209782161559) (lf 118209782161559)) (lf 1116994424628740248) (lf 139103053766869) (lf 3375425)) (node (lf 8117414155484147122316) (lf 630857) (lf 136905372803273) (lf 3457393))) (node (node (node (lf 900812294115631238) (lf 138548935098396) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749927) (lf 43435743043599) (lf 68727597867093)) (node (node (lf 792721505079361672) (lf 13825065027) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225475784723) (lf 14430036119) (lf 3244301)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 6376054863) (lf 3342667)) (node (lf 10671546511) (lf 98531217821732469624815622) (lf 129758144512202) (lf 3187075))) (node (node (node (lf 13624270987) (lf 12214255651) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 1728595) (lf 2039929)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 8929061901273753084066) (lf 1646745) (lf 3195173)) (node (lf 50031738707979) (lf 4094074909) (lf 893029) (lf 3391835)) (node (lf 88521357598865) (lf 598087) (lf 139104396091627) (lf 86871082516496)))) (node (node (node (node (lf 1335435) (lf 100065759117336) (lf 1335435) (lf 1335435)) (lf 1417379) (lf 129207314784459) (lf 132506990739632)) (node (node (lf 43432789794827) (lf 16241680498) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 1089990970954121427) (lf 139104597409980)) (node (node (lf 30238650327059) (lf 16107044965) (lf 30238650327059) (lf 30238650327059)) (lf 12416639155) (lf 120410617757850) (lf 3408183)) (node (lf 8043618172539944263818) (lf 4094042145) (lf 66527500755017) (lf 3359083))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 127005875314855) (lf 7315628109) (lf 133605898215603)) (node (node (lf 927828394321764486) (lf 138550679928886) (lf 927828394321764486) (lf 927828394321764486)) (lf 7583703085) (lf 16443416725) (lf 3227907)) (node (node (lf 118208171532423) (lf 136355683172466) (lf 118208171532423) (lf 118208171532423)) (lf 33539064487979) (lf 139103053766813) (lf 3506497)) (node (lf 18144022421519) (lf 1679561) (lf 1117020816129196200) (lf 3391859))) (node (node (node (lf 1006739467) (lf 102265185058846) (lf 1006739467) (lf 1006739467)) (lf 12416524425) (lf 113813078204559) (lf 136905641320661)) (node (node (lf 1812127763) (lf 15435874371) (lf 1812127763) (lf 1812127763)) (lf 63225878437907) (lf 16711868629) (lf 3490073)) (node (lf 50029859676187) (lf 102816351084699) (lf 1802400) (lf 3539279)) (node (lf 18144022470673) (lf 127008023060679) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 15944059559947) (lf 548899) (lf 15944059559947) (lf 15944059559947)) (lf 3288703019) (lf 63228026216531) (lf 206716776947816)) (node (node (lf 29139004497941) (lf 14362124374) (lf 29139004497941) (lf 29139004497941)) (lf 4094074931) (lf 1794139) (lf 3211559)) (node (lf 87421711769739) (lf 8389107741) (lf 57731273252903) (lf 3178845)) (node (lf 10805813401) (lf 15638012103) (lf 139104127639725) (lf 102264245534736)))) (node (node (node (node (lf 1006706695) (lf 117657945423896) (lf 1006706695) (lf 1006706695)) (lf 1482925) (lf 120410416439435) (lf 1990771)) (node (node (lf 5301723143) (lf 16912769148) (lf 5301723143) (lf 5301723143)) (lf 2886000655) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 47830836371463) (lf 128658296356966) (lf 47830836371463) (lf 47830836371463)) (lf 100617327796375) (lf 68725718605853) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 175930450870304) (lf 66528037642281) (lf 3539307))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035927981128999074) (lf 15906611405) (lf 1099011914909499570)) (node (node (lf 3288604689) (lf 119859250413626) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 47834326425623) (lf 3326211)) (node (lf 7895918115861830975622) (lf 1414163272303001642) (lf 14832738461) (lf 3195205)) (node (lf 10551960966121102983182) (lf 1630279) (lf 58830516477995) (lf 3539315))) (node (node (node (lf 2885902347) (lf 119857371365406) (lf 2885902347) (lf 2885902347)) (lf 3959791659) (lf 13893189774) (lf 134706483601589)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 100617462112403) (lf 1761433) (lf 3391773)) (node (lf 50029725442059) (lf 4094124077) (lf 106994141352965631956762658) (lf 3342675)) (node (lf 2214846481) (lf 118211393151111) (lf 62129722712109) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 102158438002440724053245970) (lf 16712016057)) (node (node (lf 954862087250813074) (lf 133055269191766) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622771) (lf 50033349713947) (lf 3309867)) (node (lf 102814874558603) (lf 103916399599773) (lf 1612345298024710182) (lf 3260771)) (node (lf 1335331) (lf 15638012041) (lf 132507057627309) (lf 119856431841296))))) (node (node (node (node (node (lf 548875) (lf 133050571571216) (lf 548875) (lf 548875)) (lf 1368227) (lf 58829979607051) (lf 1974385)) (node (node (lf 17043571204107) (lf 15435874339) (lf 17043571204107) (lf 17043571204107)) (lf 11611234445) (lf 133605361361107) (lf 14020102025498824900668)) (node (node (lf 47830433718291) (lf 128657491050586) (lf 47830433718291) (lf 47830433718291)) (lf 16443220149) (lf 121510733439179) (lf 3457327)) (node (lf 102815008776331) (lf 851282596235411612) (lf 127558852821158) (lf 3424615))) (node (node (node (lf 4764917767) (lf 131951596797976) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 1053962173263995018) (lf 1666395641519816786)) (node (node (lf 113809185431687) (lf 119858981978166) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 1745107) (lf 1056893)) (node (node (lf 118207768879251) (lf 131957099724906) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297241) (lf 14832853197) (lf 3522875)) (node (lf 8117288054694580748428) (lf 680003) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 131951865233436) (lf 92918464454791) (lf 92918464454791)) (lf 7046832169) (lf 5302214727) (lf 66528306159669)) (node (node (lf 792713258540826760) (lf 133053390143546) (lf 792713258540826760) (lf 792713258540826760)) (lf 32439284441139) (lf 12617996332616565440534) (lf 3514795)) (node (lf 10268876937) (lf 12685107371) (lf 6376087639) (lf 3342663)) (node (lf 10805829787) (lf 47834057990151) (lf 130307900334283) (lf 3424633))) (node (node (node (lf 13624254603) (lf 133051511095326) (lf 13624254603) (lf 13624254603)) (lf 90068884532266470469812234) (lf 7583948817) (lf 1117027414004367540)) (node (node (lf 12013723795) (lf 126457662455886) (lf 12013723795) (lf 12013723795)) (lf 133602945163411) (lf 1745049) (lf 3490079)) (node (lf 50029859659787) (lf 33539064438813) (lf 133056612294818) (lf 3490135)) (node (lf 88521357631641) (lf 1035941177416278150) (lf 68727060930605) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (lf 434217) (lf 120410416455883) (lf 13577380161132188991536)) (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 120410953375891) (lf 139104664527037)) (node (node (lf 30238247673863) (lf 138553095848026) (lf 30238247673863) (lf 30238247673863)) (lf 170427993702422) (lf 990912328639266970) (lf 3277107)) (node (lf 120409073868939) (lf 1532063) (lf 1908841) (lf 3178857))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 7315497035) (lf 134706483716307)) (node (node (lf 711647915559436422) (lf 131953610063926) (lf 711647915559436422) (lf 711647915559436422)) (lf 401425) (lf 1810645) (lf 3162371)) (node (node (lf 100615985488019) (lf 133057014022256) (lf 100615985488019) (lf 100615985488019)) (lf 1116994424628641944) (lf 121510733455517) (lf 3408193)) (node (lf 1302559) (lf 827469) (lf 136905372803241) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 10603487262) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416589993) (lf 52232104534031) (lf 68727597867061)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 118211661586583) (lf 3227925)) (node (lf 1269787) (lf 12550824107) (lf 6376054815) (lf 3440975)) (node (lf 720663361889681550) (lf 118211393167559) (lf 129758144512170) (lf 3219847))) (node (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (lf 837764100167843978) (lf 50033618231379) (lf 1693423836756607080)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 8929043885775664726162) (lf 2039961) (lf 3260709)) (node (lf 85232590831888008332066826) (lf 8389107765) (lf 958565) (lf 3440987)) (node (lf 10805829785) (lf 7047028807) (lf 132507057873101) (lf 9663963152)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 1482915) (lf 120410282221707) (lf 16175169712)) (node (node (lf 5301723147) (lf 16643981347) (lf 5301723147) (lf 5301723147)) (lf 3288686631) (lf 981902380739747986) (lf 139104597278908)) (node (node (lf 47830836371475) (lf 16241279077) (lf 47830836371475) (lf 47830836371475)) (lf 12416639143) (lf 1810525) (lf 3424567)) (node (lf 8043618171440365453450) (lf 8657543217) (lf 66527500754985) (lf 3391851))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 14832738507) (lf 134156727894226)) (node (node (lf 26939175854093) (lf 12482797626) (lf 26939175854093) (lf 26939175854093)) (lf 3288670225) (lf 1761367) (lf 3260675)) (node (node (lf 118209782210711) (lf 138554706460786) (lf 118209782210711) (lf 118209782210711)) (lf 33539064487963) (lf 16980353237) (lf 3522881)) (node (lf 17044242358287) (lf 1745097) (lf 1117024664621220008) (lf 3424627))) (node (node (node (lf 1812062219) (lf 10603749406) (lf 1812062219) (lf 1812062219)) (lf 15637881001) (lf 13893189830) (lf 136905641320629)) (node (node (lf 3422740499) (lf 15704342595) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 14430150809) (lf 3522841)) (node (lf 32437539397651) (lf 846779546229620890) (lf 1859683) (lf 3211601)) (node (lf 2214846493) (lf 118210990497927) (lf 129207784521898) (lf 3441021))) (node (node (node (lf 24740957921293) (lf 1335363) (lf 24740957921293) (lf 24740957921293)) (lf 4094009387) (lf 50033618214931) (lf 16712114409)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 7852171315) (lf 52233044189259) (lf 3309863)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 1612345848116297798) (lf 3318163)) (node (lf 10805813393) (lf 13490512009) (lf 130307900154029) (lf 9664225296)))) (node (node (node (node (lf 1543626759) (lf 119856968712216) (lf 1543626759) (lf 1543626759)) (lf 98967590600866) (lf 129206509461643) (lf 64329148555347)) (node (node (lf 5301854223) (lf 102266795671606) (lf 5301854223) (lf 5301854223)) (lf 166029477363750) (lf 6241820755) (lf 1056863)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 12282290327) (lf 68725718556701) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 1441222253529661472) (lf 108807456308923179341512744) (lf 3178861))) (node (node (node (lf 13745036271623) (lf 119857237147676) (lf 13745036271623) (lf 13745036271623)) (lf 1384489) (lf 14832738445) (lf 133605831098546)) (node (node (lf 97316511015049) (lf 12483076154) (lf 97316511015049) (lf 97316511015049)) (lf 132503030800529) (lf 1540282755446358086) (lf 3350935)) (node (lf 7896026202252887867526) (lf 1414163272303001626) (lf 16980353181) (lf 3227973)) (node (lf 10551960966121102950414) (lf 47834058006599) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 5033385995) (lf 10604027934) (lf 5033385995) (lf 5033385995)) (lf 7181017131) (lf 13893157006) (lf 139104933028053)) (node (node (lf 5570453523) (lf 16912449603) (lf 5570453523) (lf 5570453523)) (lf 133602945179827) (lf 16711868617) (lf 3359007)) (node (lf 50031738724379) (lf 4094124061) (lf 106994141370980030466244642) (lf 3359063)) (node (lf 18143888220177) (lf 127007486173319) (lf 68726792478797) (lf 3408255))) (node (node (node (lf 774704907479523466) (lf 14362632278) (lf 774704907479523466) (lf 774704907479523466)) (lf 7315234829) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 954862087519273109) (lf 136353804124246) (lf 954862087519273109) (lf 954862087519273109)) (lf 12685058227) (lf 12765570287955625001034) (lf 3391789)) (node (lf 120407060603019) (lf 139100906021037) (lf 128108608643271) (lf 3309923)) (node (lf 319523) (lf 1663051) (lf 139104127393965) (lf 9664503824))))) (node (node (node (node (node (lf 548883) (lf 136349106503696) (lf 548883) (lf 548883)) (lf 1400995) (lf 99739700883462732043010058) (lf 7584194665)) (node (node (lf 1140973579) (lf 15436374118) (lf 1140973579) (lf 1140973579)) (lf 15906218155) (lf 120410819158163) (lf 14020102025498824769596)) (node (node (lf 17044108140551) (lf 131956025983066) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 121510733439131) (lf 3506479)) (node (lf 120407194820747) (lf 1135011022429913260) (lf 1044962122311188646) (lf 3457383))) (node (node (node (lf 4765048839) (lf 133051108442136) (lf 4765048839) (lf 4765048839)) (lf 3691307015) (lf 1679437) (lf 1666395641519816754)) (node (node (lf 113810124972175) (lf 12214640694) (lf 113810124972175) (lf 113810124972175)) (lf 401453) (lf 14832804051) (lf 8658034801)) (node (node (lf 87421443301511) (lf 133056611369066) (lf 87421443301511) (lf 87421443301511)) (lf 833265998702641304) (lf 16980353243) (lf 3277117)) (node (lf 8117414157133615939732) (lf 811075) (lf 136904835915977) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 133051376877596) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 5302181903) (lf 68727329415221)) (node (node (lf 792721505079378060) (lf 136351925076026) (lf 792721505079378060) (lf 792721505079378060)) (lf 63225610018867) (lf 14430134471) (lf 3547567)) (node (lf 10805780617) (lf 12685107355) (lf 6376087631) (lf 3244363)) (node (lf 10805829783) (lf 56630687883271) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 10403045515) (lf 136350046027806) (lf 10403045515) (lf 10403045515)) (lf 129205167038635) (lf 7583932433) (lf 1135041812513849524)) (node (node (lf 14161207443) (lf 128656685744206) (lf 14161207443) (lf 14161207443)) (lf 133603213598867) (lf 16711852185) (lf 3522847)) (node (lf 50031738740763) (lf 68723570860077) (lf 827491) (lf 3539287)) (node (lf 88521357631633) (lf 1035945575462789254) (lf 110016382146554406048989228) (lf 83572547584016)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 129206509478091) (lf 132507057856689)) (node (node (lf 5301739535) (lf 16107462768) (lf 5301739535) (lf 5301739535)) (lf 12684992653) (lf 133605092909203) (lf 139104664395965)) (node (node (lf 47830433718279) (lf 15435874405) (lf 47830433718279) (lf 47830433718279)) (lf 170427993604118) (lf 120960977617050) (lf 3309875)) (node (lf 6862900449933387776138) (lf 1499295) (lf 66528037642343) (lf 3211625))) (node (node (node (lf 10134610055) (lf 10469269532) (lf 10134610055) (lf 10134610055)) (lf 88859811120682653817520134) (lf 761933) (lf 134706483716275)) (node (node (lf 927820697673220230) (lf 133053121708086) (lf 927820697673220230) (lf 927820697673220230)) (lf 925745) (lf 2007253) (lf 3187075)) (node (node (lf 118208171532435) (lf 136355548954736) (lf 118208171532435) (lf 118208171532435)) (lf 1116994424494424216) (lf 139103053766861) (lf 3440961)) (node (lf 18144022454295) (lf 827477) (lf 132506789159081) (lf 3539313))) (node (node (node (lf 900812294652559497) (lf 10940039198) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879653513) (lf 52232104501263) (lf 112434676557187076642734132)) (node (node (lf 1812111379) (lf 14630469699) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 118211594469526) (lf 3375385)) (node (lf 17044376608779) (lf 12550824091) (lf 6375989279) (lf 3457359)) (node (lf 1318945) (lf 127007486189767) (lf 1062978719843958954) (lf 3375485))) (node (node (node (lf 13624369291) (lf 12482723875) (lf 13624369291) (lf 13624369291)) (lf 1053936882281627786) (lf 63227757764691) (lf 1693423836756607080)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929061900174174208146) (lf 16711753881) (lf 3309861)) (node (lf 85232590957988797898440714) (lf 4094009373) (lf 1892455) (lf 3473755)) (node (lf 10805829777) (lf 860233) (lf 132507057873069) (lf 10939924496)))) (node (node (node (node (lf 89070240874630) (lf 10201096216) (lf 89070240874630) (lf 89070240874630)) (lf 1417385) (lf 129206375243915) (lf 16175136944)) (node (node (lf 2080497671) (lf 16644333688) (lf 2080497671) (lf 2080497671)) (lf 3288686607) (lf 1089988771796639890) (lf 139104060407996)) (node (node (lf 47832446984211) (lf 16643981413) (lf 47832446984211) (lf 47832446984211)) (lf 12282388647) (lf 68725718605909) (lf 3473719)) (node (lf 8043618172539877081226) (lf 175925887369248) (lf 57731273269289) (lf 3441003))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 15906480331) (lf 134156727894194)) (node (node (lf 2214731791) (lf 113262180548666) (lf 2214731791) (lf 2214731791)) (lf 7583703081) (lf 52232641470535) (lf 3285391)) (node (node (lf 118209782145159) (lf 138555109113976) (lf 118209782145159) (lf 118209782145159)) (lf 33539064422427) (lf 14832803997) (lf 3547567)) (node (lf 52228882915343) (lf 1745101) (lf 1925227) (lf 3473779))) (node (node (node (lf 2885804043) (lf 113260301500446) (lf 2885804043) (lf 2885804043)) (lf 15637749897) (lf 113813011087502) (lf 139104664576213)) (node (node (lf 5570224147) (lf 16107044931) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 1761481) (lf 3244315)) (node (lf 50029725442067) (lf 1548349) (lf 63229100089443) (lf 3277139)) (node (lf 18144022437905) (lf 127007083520135) (lf 1941613) (lf 3539325))) (node (node (node (lf 9887797121270329483274) (lf 13825064995) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315234859) (lf 63227757748243) (lf 136905641238713)) (node (node (lf 10182981059645284720658) (lf 128657222615126) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094074901) (lf 52232909905947) (lf 3162411)) (node (lf 102814874558611) (lf 103916399665309) (lf 1612345848116297766) (lf 3514795)) (node (lf 10805780625) (lf 1908937) (lf 139104396091597) (lf 113259361976336)))) (node (node (node (node (lf 2617368583) (lf 10201374744) (lf 2617368583) (lf 2617368583)) (lf 1368103) (lf 129207314768011) (lf 64329148555315)) (node (node (lf 87420906365067) (lf 12214362166) (lf 87420906365067) (lf 87420906365067)) (lf 166029477363726) (lf 7852433491) (lf 25636634718)) (node (node (lf 47832446984199) (lf 133056342933606) (lf 47832446984199) (lf 47832446984199)) (lf 828762948696850582) (lf 68725718491165) (lf 3391803)) (node (lf 88521223397517) (lf 175930450772000) (lf 108807751488355205353373736) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 10469810204) (lf 22541666230281) (lf 22541666230281)) (lf 3288670247) (lf 15906480269) (lf 2007157)) (node (node (lf 97317584773263) (lf 126456320278586) (lf 97317584773263) (lf 97317584773263)) (lf 97318323159184) (lf 1540282755446358038) (lf 3416479)) (node (lf 7896026205551422750854) (lf 1414163272302936090) (lf 139103053717661) (lf 3293509)) (node (lf 10551960965571011592206) (lf 56630151028807) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 5033517067) (lf 126454441230366) (lf 5033517067) (lf 5033517067)) (lf 3959775243) (lf 113813011087502) (lf 139104933028021)) (node (node (lf 12013707411) (lf 117661569302606) (lf 12013707411) (lf 12013707411)) (lf 133603213615283) (lf 14430052505) (lf 3408159)) (node (lf 32437673615379) (lf 8389107771) (lf 133606435250403) (lf 3408215)) (node (lf 2214830105) (lf 127008023044231) (lf 68726792478765) (lf 3441023))) (node (node (node (lf 918828891648401546) (lf 14630469667) (lf 918828891648401546) (lf 918828891648401546)) (lf 90673421238059478307651596) (lf 120410953392339) (lf 2072701)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 12765570287955625000986) (lf 3359023)) (node (lf 120409073885339) (lf 139100906021021) (lf 128108608643239) (lf 3342691)) (node (lf 352291) (lf 50033081294923) (lf 1080994218401956012) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24e61d083a70ae9 0x1e0249dc08b053d 0x1f6c36e47818fb6 0x1c0a49ec72b0dbb) (w 0x1a422d493f8f8e 0x250e3ed872a9283 0x1cd24a2c1670371 0x1b1439947358d8e)) (q (w 0x1f12399c6e5073e 0x252639789478f8e 0x1ea24a5c39f0cde 0xe7a3d4c7c50f8e) (w 0x157c2c1494d8572 0x137e26f83b8929f 0x19b24a8c7db0dfd 0x1f6434f49538b1e))) (q (q (w 0x1f6c3e049558d92 0x2566041845a92af 0x1f024adc7db0fb1 0x254c2ba895d8f02) (w 0x1f6c38e495f8b1e 0x1cfc3ba86ee8e3b 0x1e1a4b0c3b1041e 0x25962bd89638d86)) (q (w 0x1a7c4adc95b0f81 0x19ba4b4c95312cf 0x250c37f496b8f82 0x255e4ab87108dff) (w 0x11524b6c4190a15 0xeec22a496f899a 0x25ce1ec845492e3 0x1e9a4bac24b0b69)))) (q (q (q (w 0x1ac22e49778fb6 0x25ee20883b892f3 0x14444bec06708b5 0x103c22d497f8836) (w 0x260e36386e69303 0xa724c2c0a508b9 0x25443d349878452 0x262e018845c9313)) (q (w 0x1a7a4c6c2af073d 0x1b1c3f2498f8fc6 0x1b8a373c6e70d3e 0x21124c8c7050f5a) (w 0xeec22e499386ba 0x265e053845c932b 0x6ea4ccc0831329 0x98414f499b82ce))) (q (q (w 0x5a4cfc853133b 0x1c2a4d0c20905ce 0xb5c374870b8f96 0xd7c1cc49a3841e) (w 0xc0e1818668934b 0xabc14e86ff1349 0xaac2cd860c934f 0x19cc3d4860c8557)) (q (w 0x1a844d4c5d90b1e 0x26b617d82e89357 0x26be14182870d25 0x18424d8c71d0e55) (w 0x1efc36649b38bd6 0x194431c46cb8d96 0xe7449e81bc8d9b 0x26de43e8016936b))))) (q (q (q (q (w 0x1d423a7c7ad0e9d 0x26e638387518eee 0x1cb24ddc6c10e29 0xe744dec7d10fa6) (w 0x27062a2885a937f 0x1c8a4e1c7db0ed1 0x1f4c38f49c58d8a 0x1dc24e4c6df138f)) (q (w 0x220400b49c5938a 0x272e4e187ce9103 0x5a4e6c89b002d 0x1f7c34f487190e2) (w 0xee429c85528fbf 0xee24e7c4eb09ca 0x14424e8c5390a6a 0x137a4e9c52f081a))) (q (q (w 0x152c47844df89aa 0x149c2a949d58a8e 0x2766361870493af 0x1f3a4edc7310542) (w 0x440c849dd92a2 0x153447f41918326 0x153446f419390d2 0x152c42c49df90ae)) (q (w 0x1c424efc9df0a9e 0x252433849e18fb6 0x27964f0872a93c7 0xb0c19e49e7861e) (w 0xc3c362871893d3 0x1f1c3b049eb8dca 0x130c4f6c6e10ec3 0x1d763ed875c93df)))) (q (q (q (w 0x26ec37049f18f82 0x21b6436801693e7 0x1a7c38287ad0fc1 0x1c224fac2a10e0b) (w 0x27de15087098d8e 0x14bc1dc49f98ece 0x27f63e987d093f7 0x22ca362c6c50dc9)) (q (w 0x1adc38646e5939e 0x87235bc6ed05b2 0x1ce41d8487d90fa 0x226e44d821c93ff) (w 0x1af610786bd0de1 0x2272378c41b0a21 0x271c3894a01871a 0x281632886369407))) (q (q (w 0xe72503c55f0b99 0x1f4c3b54a0993b6 0x21a2505c75f0ed7 0x1aa44334a0d8d42) (w 0x248c2d08930941f 0x284e1ec845c9423 0x23f250ac3cd08b9 0x1d3c3714a178d52)) (q (w 0x23e42d088f49433 0x28762fb86149437 0x1d8a50fc5a50b11 0x24fc38a4a2192c6) (w 0x24fe18782a10e2b 0x2b2511c5a313a1 0x289622e845500d6 0x154c22a84350771)))))) (q (q (q (q (q (w 0x28a64f781bc944f 0x21623a6c7c70e99 0x152447849c19382 0x142a4e0c9c10a9a) (w 0x11cc4814a2b8836 0xd7c1ae884a945b 0xe744a187d8945f 0x250e1b987d98d3e)) (q (w 0x28c645f835d1081 0x28ce423835d1189 0x28d643385491215 0x23b251bc58f0af1) (w 0x23f251cc8670a9e 0x6f251dc8670a9a 0x21e400b47338e66 0x28f62ab886090f3))) (q (q (w 0x17ec3084a3f90ca 0x91c12586169483 0x1f8e3bb87e29487 0x185a522c6e70379) (w 0x1b0c3d54a4787ee 0x1bc2e885649493 0xa0c14885d09497 0x293e3ed8792949b)) (q (w 0xf7422e4a518f82 0x29562c6861694a7 0x295e1b48261067d 0xcae19682190655) (w 0xe7a196c2ad073d 0x296634e82ad13b6 0x1ed24c4c9890c19 0x25dc3c947b58f8e)))) (q (q (q (w 0x1f6c3d847938c1a 0x25de2eb86148fb7 0xca252dc3db08b9 0xafa194c2170436) (w 0x26f41cd4a5d849a 0x8a44814a5f8d0e 0x8a452c4a61914a 0x1ecc3e9871294c7)) (q (w 0x299e3e0867294cb 0x1f1434386c10fa9 0xde01b845c8f8b 0x19bc34189fd0f85) (w 0xe6c4d8833c94d3 0xa8c38a830a94d7 0x1c5638a82a294db 0x29b6167826114d9))) (q (q (w 0x1ba4537c7cb0d59 0x98c538c20f0012 0x16343374a7384ba 0x29de321867094eb) (w 0x1eca53cc64110cd 0x1f6c3e047b38fa6 0x189c532830c94f7 0x1b243e0867094cb)) (q (w 0x29f634e87b18f62 0x12e418689570ce1 0x12e634e8a7d0c52 0xa8a4abc2a50c29) (w 0x175c3084a7d84c2 0x12e1fc804a94ff 0x21a2540c72b0739 0x1bfc1ce4a7994f2))))) (q (q (q (q (w 0xab41af8a83853e 0x1ab40044a858d3a 0x106c22d46ad8d5e 0x1b24388830c8d5f) (w 0x1a12388c7c10586 0x19043144a878c7e 0x2a2e3e987009513 0x26c419f471f8e3e)) (q (w 0x8ee102823a9363 0x143a546c261118d 0x8a41514a8f8312 0x1b1e36387249523) (w 0x158a392c2290af5 0x1c743e745638416 0x2a5636187169527 0x2a5e036806f0ba9))) (q (q (w 0x116a54cc41908bd 0x1ac2ea4a9b8832 0x190425c406980d2 0x299e2c78a66953b) (w 0x173254fc58f0ce5 0x1b0c3984aa18bd6 0x2a8e31f86908d87 0x29ae34e835d14d5)) (q (w 0xe7c361c6c30f55 0x18fc1ab86948f57 0x2a9e2f58690954b 0x18aa554c2cf14d5) (w 0x14ac4fd4aab859e 0x1152556c50b13f7 0x12bc3324aaf879a 0xe6c4f2830c9563)))) (q (q (q (w 0x2ad60c5850e9567 0x1e62501ca030675 0x1eb639087998f5a 0x2ade34b83050d21) (w 0xcf23c3ca950f0d 0x1eb419f4a95859e 0x1e5255cc5c10f5b 0x2af63898abb8fa6)) (q (w 0x170a55fc3cf08b9 0x1b1c19d4ac18aae 0x2b162d186109587 0xc2a545ca8b0f29) (w 0xa9430b4ac78452 0x2b2e25886969593 0x23ba566c63f0ce1 0x10642894acf8c82))) (q (q (w 0x253634e894c95a3 0x200a569c65d0d29 0x2a7a56ac2af055a 0x17643444ad78d3a) (w 0xf3426883b895b3 0x12941dc4adb899e 0x15ea56ec4d715b6 0x1e543c285c30892)) (q (w 0x1c0438186bf0d82 0x1afe2ab82610546 0x1e12360c48b0a25 0x262415047958f8e) (w 0x2b7e29285109313 0x142a570c5250771 0xe42674ae38a4a 0x12b41dc4ae5806a))))))) (q (q (q (q (q (q (w 0x2ba61f883e495cf 0x184430a82510b65 0x134426b83b895d7 0x2bbe144838495db) (w 0x154a578c3db099d 0x12b42874af383d2 0x13a41dc4af58772 0x2be61f883b895ef)) (q (w 0xcba57dc5d712ad 0x10d42874afd842e 0x2c0625383b895ff 0x1f22570c52315c1) (w 0x72422d4b0393ee 0x2c1e2068456960b 0x1e1e2bc8787061d 0x1702584c2fb064d))) (q (q (w 0xbc22b4b0b8f32 0xa7c4ee8688961b 0x277634e82610bb2 0x115a587c9d9053d) (w 0x2c0c56b4b11814e 0x204400b4b038452 0x1b243e786889023 0x2453787388d93)) (q (w 0x10401e87398762 0x5040a180f501e2 0xb3453840f583ba 0x151c4854a6f858a) (w 0x84400b4b1391da 0x2c0e1588b028423 0x2c5645285471141 0x2c5e40c85471039)))) (q (q (q (w 0x13c258cc5550c6d 0x237a58dc3b3076e 0x2c764ea88e10a8a 0x1a5a58fc46701e9) (w 0x12bc3484b2186ae 0x2c96252850a9647 0x2c9e473854b11ed 0x2ca63fc854b0fed)) (q (w 0x2cae47c854b11d1 0x2cb645c85451175 0x2cbe478815d1075 0x2cc647a85451205) (w 0x2cce40d85451039 0x1a742ec851b0d11 0x23e42a28906966b 0x2ce61f883e2966f))) (q (q (w 0x2a40e6806f08bd 0x2cf625886349677 0x115259fc4850a1e 0x149c34a4b418832) (w 0x2d161f884ce9687 0x279618689e5073d 0x144a35bc6b7041d 0xd2c0c74aff95fe)) (q (w 0x42c0dc4b4781d2 0xb8c31e4b498a9a 0x1a7c4ad86709697 0x1f725a6c64112b7) (w 0x1a7c27e8b4f8ed6 0xfe01f814296a3 0x2d4e1ff84030e71 0x143c285806f0845))))) (q (q (q (q (w 0x1a941b9839a96ab 0x1aa44f1839a96af 0x2d6e21d860096b3 0x1b2627e86c90ed1) (w 0x1323b4c5d90b79 0x185a5aec02d07ea 0x11b439c4b5f8b42 0x13941dc4b6188ea)) (q (w 0xa9452a4b6389d6 0x2d9e1cf867316cb 0x140257bc4e315ed 0x2d6a5b4c40102a6) (w 0x2d6e30b8611051a 0x16125b5c1510371 0x13218ac677062a 0xa606580c70052))) (q (q (w 0x289233bc3d9099d 0x25f25b6c45d0062 0x1ca43a5497d80de 0x102600484090d76) (w 0x103c5b7c5f10b95 0x2dce171863696e3 0x11625bac2c30c71 0x27b40de44598106)) (q (w 0x27bc0dc4b77897e 0x2de62d2858493df 0x1f8c3b24b7b8466 0x2df626187e38d3e) (w 0x1a7a5bfc6e71289 0x1f4c3ee4b818fba 0x1a0c3e8c69f0fa2 0x1d063a083b08fbb)))) (q (q (q (w 0x2de25c1c7cf0d09 0x2de610e8603046a 0x116a4dec9bd0d11 0x1ddc3b24b858142) (w 0x2df608e8b7c8ecb 0x1a7a135c26b1341 0x1b1c3f247e18fc2 0x2e2634f8341170f)) (q (w 0x2d5a5c5ca930d11 0x1cdc38d4b8d8e6a 0x1a7c18687e50e37 0x2b25c8c111171f) (w 0xcc22a4b9383ee 0xf6c5864b9588b6 0xda419e4b0d95e2 0x2e660e78552972f))) (q (q (w 0xf9a5cdc71b0621 0x6e25cec455172a 0x1f8c25e4b9f823a 0x2e8e2c785749743) (w 0x2e962d482330b09 0x2e9e32a82dd0c6d 0xf8a39ec73d0761 0x160c5d4c5850072)) (q (w 0x2eb61ee858a9757 0x25d62c189750b15 0x262e1ee898b0b15 0x17425d7c6510d21) (w 0x59c1a04bb19282 0x2ed62078b9c9767 0x104c5714bb78772 0x2ee612585b095c7)))))) (q (q (q (q (q (w 0x2eee32a82dd0c71 0x19a239fc73f0761 0x2ef631a863d05fe 0x167a4b3c9670ce5) (w 0x9062ba857b0482 0x1dc25dfc2810c29 0x63428947718eee 0x2e1e5c3869e9783)) (q (w 0xc325dfcbbf0ba1 0x2e1c19e4bc3823a 0x172c0388420970f 0x10745d84bc58b9a) (w 0x2f1e4a4839a9763 0x1e125e4c4191739 0x14d4348474d8e9a 0x13fa5e5c6570f0b))) (q (q (w 0x154a5a7c69f169e 0x27443484bcd895a 0xd24141826c979f 0x2f4e2d0861097a3) (w 0xbba2b0c20b0ac1 0x81411c42ef8412 0x159610585648473 0x9b2176c20905d9)) (q (w 0x81c137426d840e 0xbae10482ea84df 0x26b2174c20905d1 0x8245e849ad8412) (w 0x2f56353895297a3 0xf2a2cec5690b39 0xe8c20543cb8742 0x101e1d184068817)))) (q (q (q (w 0x167a132c1ff04c9 0x15b4327459f8ad2 0xb6610082d88c9f 0xb5216bc20105ad) (w 0x15ac2f442d58402 0x179e2b585e68bd3 0x11e223ec3a508f9 0xe9423d4479874a)) (q (w 0x8be0fe822e88f7 0x156a1e4c3a10791 0x80c2ac455b8406 0x1576101855c8ab3) (w 0xaaa4a2c5491289 0x1a9c4af42ab8d4e 0x268e10089a292bf 0x269a204c3a30811))) (q (q (w 0x82c52549a78d56 0x29ce0ff8a729497 0x2d825a9c3a316a5 0xecc5134b61874a) (w 0x250e352894297af 0x225bcc00f16f1 0x1aec00446b98d72 0x1ac635880088d77)) (q (w 0x22359c6b30011 0x1ba410740098d6a 0x1ba6375820e8d6b 0x83a375c6ed041d) (w 0x1bf413f420f8dde 0xec639d83b084ff 0x1b6a34fc7e50d3d 0x1f4c13f46db8fa6))))) (q (q (q (q (w 0x1b463e386d084ff 0x1b52369c7770da5 0x1f2c3bc46d58e6e 0x1bbe3e586f68ddb) (w 0x1ba2358c7cd0d61 0x1f341d846e98f9a 0x1ace3df86b28763 0x1dea37bc7bf0e79)) (q (w 0x1e943a446fd8f4a 0x263d280088e6f 0x1d62375c7a50dd5 0x1dd435c473b8eea) (w 0x1cf63ba873e8d73 0x5a35dc7290d75 0x85400b4205840a 0x82e1058016842b))) (q (q (w 0x5a0fdc1fb002d 0x82400b4207840e 0x84e10980168413 0x5a394c875002d) (w 0x213c00b473f9106 0x1d6644380168e93 0x5a3bac893002d 0x20c400b4777911e)) (q (w 0x1dee44b80168ef3 0x5a3d2c88b002d 0x3c10e40178fde 0x4e009821c801f) (w 0x156a00ac0150439 0xe9c2ac421d874e 0x156e1d3855c8ab3 0x156210ec5670439)))) (q (q (q (w 0x159c2ad45598ace 0x157635289a48ab7 0x292a3dfc54d173d 0x15345be47c780da) (w 0x1f3651085748f97 0x140c26281b508a1 0x1f843b587610e9e 0xba23e9cb810fbe)) (q (w 0xf7c24a47e5846e 0x185a3f7c0ed0412 0x180414682170b66 0x2e5a427caeb1063) (w 0x25544b5487582ba 0x4c00782089107 0x222e29d8552910f 0x116a447c5150aa5))) (q (q (w 0xd741cd4893886a 0x12540768636912f 0x288621d8614934b 0x2baa525c5f7179d) (w 0x16544b04b7d8bee 0x25543954b978b26 0x2f6635c870e973f 0x12fa5edc4150a21)) (q (w 0xcf24f8c67113e2 0x2f7e1ae8bdd82a2 0x13c25f0c40d1739 0x1efa5f1c55303da) (w 0x129c59e4be582a6 0x18dc254863c967b 0x114450c81ba97cf 0x2fa650585029433)))))))) (q (q (q (q (q (q (q (w 0x11545f5c06b0849 0xa343004bed88ba 0x17fa5f7c6110c2e 0x1e145f8c6950522) (w 0x2fd60e2850e97e7 0x116a5fbc3710d79 0x272c2804bf987fa 0xda428d815d0d12)) (q (w 0xf141de87389397 0x2ff628d8b6897f7 0xe7a5ffc3730d11 0x39c24a4c01973e) (w 0x30162aa87689807 0x874603c6bb0efd 0x302e0fa85529813 0x1b9c0dc4c0d8a76))) (q (q (w 0xe7c4a48672981f 0x1844152858d1823 0x11ac31c4c138c2a 0x162260bc2c3182b) (w 0x30661dd858d043e 0x2d2260dc3bd16c1 0xb0c58c4c1d82a6 0x307e2d08b5a9633)) (q (w 0xafa610c4370d2d 0x185434b85a50512 0x2d62611c5f70c22 0x1a5c612c63f06ae) (w 0x30a624784ce984f 0x27c2615c3df099d 0x100436449f18222 0x2e7c1cd46c98bb2)))) (q (q (q (w 0x2c1f3845c985b 0x30c62128c2f80d6 0x188427f4c33973a 0xe6a43ac68710ea) (w 0x26fc3434c35927a 0x30de320851b06e6 0x180a61cc37f0d29 0x30f62ea8c3b850e)) (q (w 0x1f143384c3f8b96 0x167435d87908f8b 0x1ba43c7859c9883 0x1e3e60385588b3b) (w 0x12f42de87990ec5 0x11cc20083c30aae 0x2f545288768980f 0x2d22528c6410aae))) (q (q (w 0x178c4b04c4383ae 0xd7c5ac45e38bca 0x25865f886908bcb 0x5342884bf18cba) (w 0x106461f4c4587fa 0x146c0ae8874988f 0x54c28d84fe90eb 0x312e18286969893)) (q (w 0x1db2626c3050cc9 0xcc2674c4f8f6a 0x1a44626869698a3 0x314e21a85ca989b) (w 0x31562de82770bd1 0xee25a8c40116a1 0x7322a0c53f0a82 0x18aa62bc14d0106))))) (q (q (q (q (w 0xa2434b4c598aaa 0x1af43d14c5b8c2a 0x2c8e2568b2298bb 0x17643414c5f989a) (w 0x318e2d1858298c3 0xfcc3084c6587a6 0x31a62af8bbc98cf 0xf14261801d08a1)) (q (w 0x31b62af85ca98d7 0x1622637c4810c69 0x195c6374c718466 0x31ce32c863698df) (w 0x31d62f585f716a9 0x144263bc3bb0b05 0x37423c4c79883e 0x156263dc6270c4a))) (q (q (w 0x104c2e54c7d8efa 0x4dc6154c7f8bda 0x10cc21585bc9903 0x321635e87909907) (w 0x1622643c68b0c21 0xf4c2d18b45063a 0x31863208c609913 0x322e288806d0ba9)) (q (w 0xfcc2c24c8d883e 0xd1c34b4c8f8b16 0x324e18286689923 0x157c63684351789) (w 0x325e1a58696992b 0x18da64cc3f71365 0xe7a64dc65905be 0x3ac24b4c9d8e56)))) (q (q (q (w 0x104c5718c9f8a22 0x2fba650c3b70a4a 0x5344f44ca387ee 0x1572652c50f0c72) (w 0xd7c3ec4ca7856e 0x108400884949953 0x32b61e184bc9957 0xe62657c6ed0439)) (q (w 0x193432585e3056e 0x2fba658c6890d0e 0x3132659c3b30b46 0x108c2884cb58bee) (w 0x2d5424b801101d6 0x256c552839a996f 0x32e612c833a954b 0x32ee298852d0771))) (q (q (w 0x172c2ea843b1875 0x32f601c82389877 0x160a65fc5f70d21 0x184265ec585197a) (w 0x4542624cc18bda 0x17b42e54cc388ee 0x331e2d583b8998b 0x134e26e84d30771)) (q (w 0x17542fa806d04d9 0x169c2c144dd8b96 0x160c1f88baa9993 0x13bc27383b89997) (w 0x13be64f850a89cf 0x29362f98a4d0d2d 0xe6a64fc5f10771 0x5e42874ccd86be)))))) (q (q (q (q (q (w 0x33461af839c999f 0x334e32f83210cf9 0x1a5a5b7c41316dd 0x1a5266ac5f306fa) (w 0x189266bc65f06f2 0x2bfa66cc7df0f6a 0x16342bc4cdb88d6 0x337e1c1869699bb)) (q (w 0xafa670c58d1365 0x11cc6564ce38502 0x18f23f1c7e3195b 0x27ec5d74ce58922) (w 0x33a6148869499cf 0x142a675c34f05d1 0x2eba676c43b086e 0x33b42694cef8a5e))) (q (q (w 0x258c2ba4cf18916 0x134c6788cee99e7 0x33c62fc869299df 0x33d61dc85f7175d) (w 0x18d267bc48513f6 0x103c22a49a5934a 0x33ee1fe897099f3 0x13ba43ac36910e9)) (q (w 0x33f66238c3b076e 0x33fe4b684a509dd 0x160a680c5ed0771 0xfc45ce4d0387b2) (w 0x12944b64d0588aa 0x342620c8d049a0f 0x13ba685c34504d9 0x103c1dc4d0d881a)))) (q (q (q (w 0x3446143826c9a1f 0x344e1dd85570ae9 0x12a625884a912d9 0xee268ac2b70d79) (w 0xedc6864bf197e2 0x33f620c8cfc9a2f 0x189a68cccbb0a21 0x313268dc647058e)) (q (w 0x175268ec3b90be2 0x348620e8d1f9282 0x1152683c4ad1a0d 0x10644b94d23879e) (w 0x33162078cc49a4b 0x1d0a693c6410d0d 0xacc68a4d298762 0x165411285769a2b))) (q (q (w 0x34b6310830c9a57 0xee2697c11d0379 0xeec2ba4d318912 0x34d601882389a67) (w 0x2b9a69bc08308b9 0x16342c44d39886a 0x34f6074850e9a77 0x34fe4c787710a01)) (q (w 0x18d26a0c41d08b5 0x35162408d438ca6 0x351e248818b0a25 0x25cc6a4c4370c21) (w 0x131c22a4d4b8b42 0xee42d58bee9a9b 0x2ed61d98bb49a9f 0xee26a8c5611349))))) (q (q (q (q (w 0x17ac64c8d539646 0x25cc5f5845c9aab 0x4744a24beb87b2 0xecc1e68bec928b) (w 0x20c621b88309aaf 0x2baa6a4cd4917dd 0x17ac30a48319062 0x356e21a8b009ab3)) (q (w 0x1a5431d834b0a1d 0xb521a5c657090a 0x8dc5d6463b8e1a 0x35761fe8b94975b) (w 0x1622667c491199d 0x12626afc23707ba 0x91c2c44d61894a 0x160c1fb89749ac7))) (q (q (w 0x32d61db8cb49acb 0xe42664c3cf1991 0x290c2c24d67863e 0x35ae12382389ad3) (w 0x35b62d483230cf9 0x35be263843708a9 0x287a6b8c3b70bfd 0x117250fc3dd046e)) (q (w 0x11cc25f43d187a2 0x35d60b881cc9ae7 0x2d626bbc4730979 0x11cc5bb4d798c82) (w 0x25545334b778216 0x27164e2833e94cf 0x13ba686c5251a19 0x35ee57b84d90a4a)))) (q (q (q (w 0x2fb268ec9d11a39 0x32645f64d7d87e2 0x27426bfc3b307e2 0x360e2a98d8189d2) (w 0x29342e8806300f9 0x2bdc2a885f10882 0x361e32c86949b0b 0x18426c4c6c7067d)) (q (w 0x1a426c5c3b90876 0x17dc3088d8d8cea 0x36462528b549b1f 0x199a6c9c28d0d25) (w 0x15542bb4667895e 0x193432585e29b2b 0x1fe21c807e9b2f 0x25d26ccc15d09fd))) (q (q (w 0x11943f84d9b8abe 0xae44564d9d9142 0x36862af85d49b3f 0x1a226d1cb9f0ab9) (w 0x166c2f14da586d2 0xdb41cd4da78b32 0xa9c15486b49b53 0xd7c4d88cd09b57)) (q (w 0x5840b286b89b5b 0x14ec29b83b89b5f 0x36ce21885e89b63 0x2b4a6dac3590735) (w 0xaa41074ad38a7e 0x4c4364db7854e 0xc46b54db9802a 0x36e60078db89ad7))))))) (q (q (q (q (q (q (w 0x36ee25784a50c69 0x129424a4dbd8abe 0x370602c84089b7f 0x142a6e1c41919fd) (w 0x1a526e2c51101d6 0x42c5144dc78702 0x37266608af69453 0x300a6e5c35f1af1)) (q (w 0x2fa46564c03894a 0x282c25e4be988e6 0x30345b14dcd8a06 0x31c1278b5c9b9f) (w 0x163c6084dd18186 0x25742bc4c11855e 0xfec0144dd38ce6 0x1a5a014c0cb04ae))) (q (q (w 0x30f26eac289051a 0xee261ecc6d0abe 0x36f46658dd787ee 0x195431b4dd98abe) (w 0xa2430a4ddb85be 0x377e0ae8a569bbb 0x37860a985490375 0x274c6f1c3cf0771)) (q (w 0x524129804e9bcb 0x94e1b4882c8293 0xda452b8a9315b1 0x26161ed89849527) (w 0xa826f3c9fb0a1d 0x1e542bb4de9843e 0x37b665188309bd7 0x1f2532c2cf14c9)))) (q (q (q (w 0xb3c3134def8516 0xfdc5b685889be3 0x37d614a85be9be7 0x2aca4d8c9b10739) (w 0xe7a559c35d0d3a 0x3941044df793ce 0x18d417f82e89bf3 0x177c3424dfb8c7a)) (q (w 0xd744f3839a9bfb 0x2ba426749e78d3a 0x37fe245863c95d3 0x122c31a82ff0c79) (w 0x380e13a8a709c03 0x122c70082e90c79 0x279634e89e49c0b 0x8e257acaff15e9))) (q (q (w 0x381e2c1858b0496 0x279a38fc71f067d 0x7841ce49e783be 0x12945784e0986ba) (w 0x38360f1894c9c17 0x2bd2707c0ab14a5 0x34442e54e11968a 0x2a2c2e04d118baa)) (q (w 0x384e1fb85889517 0x15ea70ac3d90b15 0xf647034e178776 0x386e20c85d49c33) (w 0x377c28d83691715 0x88c5384b8b8d3a 0x155c3124e1d8456 0x38862eb85d09c3f))))) (q (q (q (q (w 0x1bbc35a4e2387fa 0xe8469483c89c4b 0x25764ae8ad69a53 0xa72314c7b30c51) (w 0xb3c1854e278e12 0x38ae37f829c9c53 0x38b61d3856714e1 0x21c2717c3d90b11)) (q (w 0x27841854e3186be 0xa5419d4e338e56 0x38de1b488449c6b 0xce01880330b15) (w 0x38e626783d315e9 0x2a1271dc4531a21 0x1ecc3154e3d84c2 0x39061568cd09c7f))) (q (q (w 0x4f600580110279 0x117254ec2cf1539 0x1612721cbef07e6 0x261c50d4e458b42) (w 0x391e30a8611054a 0xd8e16283630675 0x392634e81111bed 0x7b43fd8b33055a)) (q (w 0x15144e081cf03de 0x39360f18e489c97 0x49e09081271101 0x2ed2727c88b16c5) (w 0x13b42728b6318d2 0x3ac48282cf1212 0x2cb40ca8a57067a 0x20c0e6838d029a)))) (q (q (q (w 0x1cac4a8871d0542 0x20f40f08373073a 0x273c48681271c9e 0x270434e8e4d103a) (w 0x49e7258545163a 0x29c2a9889316c5 0x117429b8af89127 0x77c41e8553181a)) (q (w 0x29c4498b331c92 0x2c744e081270ff6 0x2d72093ce4b0a8a 0x185c064845d04ae) (w 0x1fec59b80a71126 0x49c15282ad055e 0x392c2a28b1d1382 0x295e69c8552824f))) (q (q (w 0x2d7622d845d079e 0x31b448281e11c79 0x2cb44858a9d1212 0x1fec041838d09da) (w 0x2d745138453014e 0x2c7409382291662 0x10ec4e8890d1382 0x12b41dc853b107a)) (q (w 0x2412724c5450aa6 0x2a144ee82590ba2 0x20c1c68b2d06d2 0x2c7405387fb0562) (w 0x2f4c725cb371382 0x392459984f103ba 0x243429d843b107a 0x289c4e883b908a6)))))) (q (q (q (q (q (w 0x2cc45ae80a70ff6 0x270458e81270452 0x154c25685150a8a 0x384e1e78e1296bb) (w 0x8a4598821f16ba 0x101a5aecb1d024e 0x1d5c04385dd0e6e 0x11f454185bf0b86)) (q (w 0x155448284c114e6 0x16242c2855f0776 0x1934325858d1212 0x240433886731af2) (w 0x293c3ae8545119e 0xe7c39789470e56 0x178a23ec2ad0d3a 0x50c59b84a30082))) (q (q (w 0xbd433e85a10282 0x233c43f89010c7e 0xec43aa84688947 0x14740a180410bc6) (w 0x21fc48089d50a3e 0x2cb2020c545119e 0xec64e082c5071a 0x1a7425180410d0d)) (q (w 0x183459b40418a8a 0x19f4234c58d0b42 0xec402086850c7e 0x27541b9847d1216) (w 0x27f408889e50a8a 0x292439786d10e5a 0xab434e839f0e62 0xec634e84688083)))) (q (q (q (w 0x2bdc2b2840f1b09 0x11a62c2867d0ca2 0x7bc0f48b1d0762 0x18e448443b19382) (w 0xeec260846b0c42 0x19cc31f858d0b12 0xb0c2a2869d0ce2 0x169c4e88d8c88fb)) (q (w 0x242c1d885d708d2 0x7a458e854508fa 0x1d7408889e503de 0x292439789470e56) (w 0x7b4599839f0e62 0xec60e789c10d3a 0x1040668e0f1101 0x2ccc15683b1121a))) (q (q (w 0x7bc0f6883d0ff6 0x2cc45ae81cf03d2 0x87c11482270442 0x151458e89c1024e) (w 0x49e1c788a48083 0x1062a289c10082 0xec648486411219 0x3402234c3cf13a1)) (q (w 0x1a2223ec615148e 0x185c28a8b371b4e 0x1634326864b0aa6 0x240434e86730ce2) (w 0x273c48688cf10fe 0x1cb439789fd128e 0x1fec1af82ad0732 0x273c4498a5d121a))))) (q (q (q (q (w 0x1a74485832b0652 0xe3c0208545163a 0xca64e0838d165a 0x34145e981df1c95) (w 0x10d421d883d08b6 0x13b457b8b330a76 0x24342a98515163a 0xca62a283291b06)) (q (w 0x2c12251c2cf1565 0x2bdc30d8565081e 0x2544150821f0b0a 0x73c34e839f0e56) (w 0x15140f787fb055a 0x19ec58e83291382 0xe2c45244c18082 0x98407a8b2d0222))) (q (q (w 0x24242af890504c6 0x21fc48085850982 0x2ccc0f4883d119e 0x19ec39786d103da) (w 0x87c14f8af7084e 0xe7c39589510542 0xab402081cf0d3a 0xca42a281ef0ff6)) (q (w 0x8a409344c19382 0x254415084c11662 0x1fec156839f0e56 0x27040e7869d03de) (w 0x49a260c5450652 0x21c07a81278222 0x233c43f89010982 0x7b459981e9107a)))) (q (q (q (w 0xab41cf872f0da2 0x73c34e81ef0ff6 0x2bdc21383291382 0xe3c19540878a8a) (w 0x10419481ed010e 0x176c13f40419382 0x21e1b7825d00ea 0x9fe32887851349)) (q (w 0x104457b86731215 0x2704054869d08b6 0x1a743394329963a 0x251c2c683288657) (w 0x10434e839f0e5e 0x7bc3fd82ad039e 0xf9a194c9c10a8a 0x104457b44c187e6))) (q (q (w 0x270402080a908b6 0xf4620451d963a 0x50c58f83ab01e2 0x49c01f80f50282) (w 0x233c43f89010ade 0x38b201fc0510a8a 0x29fc2e085bd04ba 0x50c07980f1007a)) (q (w 0x116c1fe81270282 0x163c2ca8905166e 0x21fc01f8b311a82 0x2c7402080a900a2) (w 0x293c19481e9107a 0x251c19586d10e56 0x73c34e839f0e5e 0x242c0f787fb055a))))))))) (q (q (q (q (q (q (q (q (w 0x7b459985450a3a 0xfc44bd403f9382 0x11742a9845b095a 0x1044e080a9007e) (w 0xfc41f3403f963a 0xe7c4a48ad6824f 0x1d453843298d3a 0x3c40cd407380e6)) (q (w 0x16ac308407582ae 0x141426989a482af 0xd341a185d50d2a 0xcae32886350c6e) (w 0xeae4d68dd70cf9 0x18dc31a80ed0656 0xd24174432b8ca2 0x1a4c21a82fd0ba6))) (q (q (w 0xcaa1f3c5f10d22 0x18d407683e71b76 0x180a195c6510c6e 0xc9c10b824d0c2e) (w 0x139c1dc83f70cfa 0xeac1a68ddb0b9a 0x18dc31a80ed0656 0x10dc2ea43279b76)) (q (w 0x131c1f143ab8b9a 0xf9e0058d211c0e 0xd34174821b04d9 0x17b42d883e701da) (w 0xd3417482190766 0x9b228ec0ed0756 0x19f428e85cb082e 0xd3417489ad0436)))) (q (q (q (w 0x18d407683270756 0x2743f543278c6e 0x22c3fb434d811e 0x291228ec34d10ae) (w 0x47425f451f813a 0x174e2098ade8b63 0x22dc42b81511071 0x218c0a888448bbb)) (q (w 0x17bc2e647379186 0x1e1635589308eab 0xedc4d248938d4a 0x30ec2e585110c06) (w 0x1a7a4eac07100da 0x2ace1af89e59586 0x2b0e009800f0ee9 0x54009800f10e1))) (q (q (w 0x2c7e232885695bf 0x5400780130e91 0x146c4df8ad8965b 0x1faa4dfc37303c2) (w 0x2f9c1814b3188ca 0xf7401d4b378c6e 0x310664783e296bb 0x16126a0c55f0b15)) (q (w 0x1e042bb4d858abe 0x392625384949baf 0x1a42565cacb0cc9 0x17cc2e64ce999d2) (w 0x198e56586629c97 0x184a2d9c3f70b65 0x43407a4acb8bd6 0x1af43bf821c9ca3))))) (q (q (q (q (w 0x39562478ae89ca7 0x395e2898aff0845 0xee20a4c3f90291 0x10dc57644838906) (w 0x2b3e56788ea9cb3 0x396e40486411009 0x22a272ec6510d25 0xffc5b04e5f8aae)) (q (w 0x10ec2ff43ff8806 0x305631f8c149cc3 0x150a731c2490191 0x154c732c3b3076a) (w 0x1a4c73086949ccf 0x38ce71983989cc3 0x2ee2734c2871659 0x1d225dcc67d07ee))) (q (q (w 0x1832735c0a1014a 0x39be1578e6d8b1e 0x277a6b4c5af1ad1 0x312c5534e71899e) (w 0x16843094aa78bd6 0x39ce037818e9897 0x39d632f83790d25 0x1a4a73bcd8f15ed)) (q (w 0x292c57b4e798bd6 0x2bda525c5ab0cea 0x292c3088e7b8bee 0x39f620085009497) (w 0x15d273fc17f0a1d 0x134c6df474d8e9a 0x171421b863701da 0x3a0e1fb85b49d03)))) (q (q (q (w 0xb5a12ac67b04aa 0x1bd4387822f041a 0xcfc00f80d90d72 0x1c7414e829f0676) (w 0x9841cc872b12a2 0xa7c02a833e841b 0x1cac33dc9510e3a 0x8361308399041a)) (q (w 0x16fa33dc2610cf5 0xfc44a746f584c2 0x446884e8587ee 0x2cb4743c23305d2) (w 0x18d431e865504d6 0x27543a44e898abe 0x1d22318c0ed0c62 0x1045d043e787ce))) (q (q (w 0x8cc1f380110922 0x18c431b8655165a 0x157c1d58e8908d6 0x21a435185f510b2) (w 0xee42078c6d0be2 0x18da020c8631b7a 0x16121f3c6350c62 0x17c41f386750082)) (q (w 0xee4662840f18da 0xf641dd855f1b7a 0x34c2020c3cf07ba 0x9a46368749081e) (w 0xf3c1ee8041050e 0xee424487488083 0x1042ea83ab083a 0x1061e783dd0abe)))))) (q (q (q (q (q (w 0x3a2459685a90b09 0xeac2078c6d0bea 0x18d432986550772 0xf3c1ee855f0082) (w 0x1f3c3ae84bc8083 0x6ac416851b0d06 0x1244075885b1382 0x1d221f3c46b10b2)) (q (w 0xc141f344899a42 0x3844d2863f0cd2 0x21a45de84890922 0x175c21d843f0be2) (w 0x103c4318c6d0d4e 0x219c2af83b7198a 0x20b41ab81aa87cf 0x169474385848913))) (q (q (w 0x30f4143826b165a 0x17d62af8c6d0baa 0xa4c14881ab1059 0x21a42eb86031396) (w 0xf9c6de83b88c63 0xf641ee83cf0082 0x1c413640418776 0x1a5c1db8bbc87cf)) (q (w 0xf8c71c8c950842 0x85c1418cbd07e6 0xb9407480e507ce 0x1042af800d01da) (w 0x2cb23aec0710b8e 0x169434b86150512 0x275610b826c9397 0x269432c89cb0b6a)))) (q (q (q (w 0x10841db87ef177a 0xf7c5d585c7192a 0x1c43ae874907ae 0x94a4e5c55f0082) (w 0x271c0a6833b0356 0xa141418b811712 0x21a435089d5165a 0x18d432d84b30cae)) (q (w 0x104c1dc8b3d090a 0xf7c1eb89df1396 0x157c429875d0e92 0x1c412c88670082) (w 0x2cfc1dc42538586 0x2ef23aec55f0826 0x10841db87ef0d2e 0xd4c1eb875d192a))) (q (q (w 0x157c12983491342 0x94e03885c70082 0xd261f1800d0929 0xd4e1ef848f0e91) (w 0x1d761dc84130691 0xf5c5e284910e91 0x2f9c1a9875d0766 0x171c03882530c7a)) (q (w 0x1d22129c0410abe 0x1fbe6558491083e 0xabc22889b90541 0x1a403280c5069a) (w 0x34f43a449b987fa 0x2cb412389b90842 0x17ac2f9868b10c6 0x18d431e8bbd05fe))))) (q (q (q (q (w 0x323c4ef821f0fde 0xed41e983d707ea 0x173402088570776 0xfd62af82530756) (w 0x3a40728e3907c5 0x1d542da468b801a 0xf7c5bc8bab042e 0x196c32b868b0e92)) (q (w 0x10420f84850c6a 0xfd41dc8be70b9a 0x1a2e2af82530756 0x1a0c342851b0911) (w 0x12cc35089550f9e 0x31bc31a88690c7e 0x19403783e30902 0x216c21085470016))) (q (q (w 0xfd41dc8b3d0d16 0x94c2e683ab0bae 0x219c02088570abe 0x18d432d85f484a7) (w 0xedc5f3848118de 0x131c5de43f58abe 0xfd41dc85f10913 0x31b4020800b07c6)) (q (w 0x2ef22fac55f04a6 0xf7c1a983f5193e 0xfd61298c6d0abe 0xee41a485f11779) (w 0x17d41fa8dbd0abe 0x17d61298c6d0082 0x18d432d865716f1 0x2cc2345c3b7090a)))) (q (q (q (w 0x218c2da8251018a 0x1a2c1dc8c7f087e 0x2eac1f18033005a 0x31b4143804110ae) (w 0x17d42af82530baa 0x1b0403683f487c7 0x94c2ea85f507c6 0x185c43142538abe)) (q (w 0xf8e06287eb08ca 0x94a1fac38b1a21 0x16a4734425387e2 0x1d745d583ab18da) (w 0x157c1a983f10772 0x94c32a86530082 0xe4135826c8beb 0x157c59685a90b0a))) (q (q (w 0xb943a4468b84a6 0x19d42c28cbd0072 0xee41d5868b042e 0x18f412986550ca6) (w 0x17d62fa83f10abe 0x1a2e31b82dd064d 0x18d46888dbd0eb9 0xb8c193475d8abe)) (q (w 0x3b43a483d70eba 0x17d431a863706a6 0xd4e12980410abe 0x2cb42f989af140d) (w 0xcac31b82dd174a 0x18d21ebc55f0ca2 0x17342ea841f1d02 0x157c129835304d2))))))) (q (q (q (q (q (q (w 0x17d43298af88beb 0x2e9459682690756 0x157c129835305ba 0x9ac1d58af88beb) (w 0x157c329865505d2 0x94c1a980110016 0x157c2fa83270bea 0x9241f1426b84a6)) (q (w 0xa1c0318b2d048e 0xf4c3f7406390ae 0x1042ea83ab0772 0x2f9c31e83530016) (w 0x18a124c55f04d6 0x1c463680690082 0x9a459685a90b0a 0x18dc32a83530492))) (q (q (w 0x1062af825304d6 0x18e2f685a30771 0x18c2da83b31879 0x2f9c32a82498cb2) (w 0x381c59682dd0c6e 0x2c038826918da 0x253c2af858b0496 0x376c13642538082)) (q (w 0x18dc16f826c84d3 0x9ac32d824884d7 0xa1c2e38b2d04d2 0x253c2af858b0496) (w 0x9b2124c2530082 0x36ac14e43538716 0xc2c06a82d90e16 0x1f24384871b061e)))) (q (q (q (w 0xcc442e884d0cde 0x253c2c6861b04da 0x18fc1788259043e 0x214443388690d42) (w 0x9a4135865906a6 0x1042c582530436 0x251c33742698abe 0xf8e3f2874884d7)) (q (w 0x19d433445f581da 0x94c2fa863717ce 0x9a4596867f04ce 0x253c2af858b0496) (w 0xb9470345f58082 0xf8e2c583e3001a 0x1dc427e85150d2d 0xff443186a7131e))) (q (q (w 0x11ac141824918da 0x194424789c110ce 0x216c31b85f510d2 0x94c1f1863d0922) (w 0x92c1348b2d04ce 0x1044a7855f0b16 0xa7413587028cb7 0xcc06287eb0562)) (q (w 0x196c35383fb0e92 0x219c30a88630b6a 0x18fc2fa88690ca2 0x99c1f186370c7a) (w 0x9a45968281050a 0x163412c82530492 0x157c2c5824b043e 0x3592124c041129e))))) (q (q (q (q (w 0x173402083d70bd6 0x2622129c55f0492 0x3143f5851d0562 0x16341f18069083a) (w 0x1042c5821f129e 0x9242e685d70baa 0x1c6c18540698abe 0x18341ebc7af04d3)) (q (w 0xcc06287eb0562 0x1a417188511c0e 0xfec33486370586 0x87c2c685b5076a) (w 0x1044a7858b0496 0x21a443186a30bae 0x180c149828d0436 0x9242e682530756))) (q (q (w 0x194c19340698abe 0x1044a785a70772 0x17d62af82490756 0x214c1f1806f0c61) (w 0xfc42d85f505c6 0x18d442c84850956 0x194c59e8be71a8a 0x86c03485a70772)) (q (w 0x253c43186030d46 0xff41d585cd0082 0x21a42af82490baa 0x36f4031406984a6) (w 0x1734020894f00d2 0x65a020c55f0492 0x25943f0406980de 0x57469f42498aae)))) (q (q (q (w 0xf8e200892a84a7 0x2192255cb1f10c5 0xecc72145f58082 0xecc212845a8c63) (w 0x1d762d686168cb7 0x1f961c5838f10a5 0x154a3f7c5f10d2d 0x27445049658a52)) (q (w 0x26be1e78b409313 0x2b824dcc6610771 0x2c5445189cb89ae 0x154a4eac4430a96) (w 0x12d401f4b1f83de 0x2cc62648c02807f 0x39aa03fc06500fd 0x1a946684b79814e))) (q (q (w 0x221e00a88869743 0x2b625d5c6a11a4d 0x15342d84ad98d46 0x300e2a28d728b63) (w 0x31225b4c54716d1 0x151c5fe4c498a92 0x266e2a4899a97fb 0x330a64fc5471959)) (q (w 0x74460e4cab8a9a 0x32b63508da8983b 0x38b2661c54d1a5d 0x1a9c7374cd18406) (w 0x2f5e1db8bd69a4f 0x2a4a3f1c5470fc5 0x77c2514a938d46 0x25a635389688947)))))) (q (q (q (q (q (w 0x31aa5a6c6a11699 0xecc5f04c6b8a96 0x30de3508c3697c3 0x178a52fc6a514bd) (w 0x151c5f445e38ad6 0x34be2a28dcc97d3 0x36a2698c5691b4d 0x14ac1a54d3d8d4a)) (q (w 0x34fe2b58d968697 0x38725bbc54916ed 0x15a45cb4d4583fa 0x28a62a68a28972f) (w 0x35ea4dfc6ab137d 0x153c3e94d7389c6 0x220e35088828fa7 0x2d9a609c6a91825))) (q (q (w 0x2c0594b678d52 0x15146bb40b18162 0x31863538c608167 0x39026bbc6a51b59) (w 0x1aac4c64d7b8d4a 0x2d462a38b50931b 0x2aca654c6a51951 0xae44df4ab38d4a)) (q (w 0x301e2a58c06937f 0x1f62608c6ab1821 0x19a431b4d9786ba 0xbc6284da797ce) (w 0x2c006818e98a3 0x36b61b98a5e9b53 0x2ea64a7855f1751 0x15e26e6c5570aed)))) (q (q (q (w 0x1dfc2ad4e1d8786 0x23bc1e189229c5b 0x39064fe8ad89c73 0x390e2c28c8f0b69) (w 0x24da255c4ab0fd5 0x172a734c9230b1e 0x3ea1f3c5cd07ce 0xeac30144b38966)) (q (w 0x163c4994e6b8b9a 0x163c4944e6f923e 0xe1434a4e819236 0x4c00a877a9d0f) (w 0x31042c54e89801e 0x23ec32088fe9883 0x3a3620085c29d17 0x1852747c4191729))) (q (q (w 0xfec0264e918bf2 0x3a5621f80809d27 0x33c274bc4730c49 0x2bb274cc5f90cc6) (w 0x541054e9b8a76 0x81274ec00f0026 0x19044964e9f802a 0x146c4854ea19262)) (q (w 0x1bac3934ea39092 0x1c9e2068af68dd7 0x1ca752c6411161 0x6740cd80f101e6) (w 0x3c6245863480e7 0x2f02079c17f0a21 0x198c3494bc1883e 0x198c6b886648cc7))))) (q (q (q (q (w 0x13b409d46659cc2 0x17ec30a4d7189b2 0xac43f54ea795ee 0x1a843e88baa9d53) (w 0x13fc60a86868fa3 0x25543b887cf1757 0x169430b4c15931e 0x3ab61e188569d57)) (q (w 0x2194757c04110c1 0x3ace167830c9d63 0x3ad619083231d39 0x3ade4c7875108a1) (w 0x1b603680710d81 0x174412c871f053d 0xda40ae89dd1046 0x1f9c1c682b1102a))) (q (q (w 0x2bac04180a7104a 0x1524406897308b6 0x34e421d853b1016 0x2c5c59984d715da) (w 0x27da75cc515103a 0x183440987af0452 0x163c2ec838f0562 0x20c05388250fce)) (q (w 0x19fc410845d16b6 0x208c2a6880d0d42 0x206c2a588191682 0xda41c688148f5f) (w 0x1764350868913ef 0x1a844fb83989d77 0x3aec3eb8735055e 0x272c40e49f78a2a)))) (q (q (q (w 0x3aee2a685491036 0x27de75d89f71019 0x14a429d8beb1665 0x27de41189f71016) (w 0x25cc75dc43515d9 0x27dc27488289d7b 0xf3c5a08cb3104a 0x149429383b91056)) (q (w 0x27de75e8b330a46 0xfc41fb87af1051 0x148c1dc89f715ee 0x1ebe293882b0a4a) (w 0x1eba4fbc50508a9 0x2cca3d7c52515da 0x1ebc75c87af09b2 0x3af626b89d09d73))) (q (q (w 0x1ebc5998eb91056 0x152c4e5881a8f5f 0x1ebe3d78b171032 0x1e924edc9db0731) (w 0x2cce00a8013001e 0x1bfe14f86ff0731 0x3ae600a800f040d 0x3afe47282291141)) (q (w 0x266c760c1511079 0x2a2c4ce4ec38376 0x168465e4a8b84c2 0x3b1e328867c9d8b) (w 0x3b0255cc2611571 0x23c4754ec182ce 0x474084881a9d93 0x1e1e11487869d97)))))))) (q (q (q (q (q (q (q (w 0x3b360ae81671059 0x3b3e2a3854910ad 0x2054429810b1171 0x204c08588a29da3) (w 0x4244104ed39d96 0x26444cd4ed58452 0x3c3ac4ed7853e 0x2b0a76cc013002a)) (q (w 0xff42e04ac3802a 0x3b5e0458ed69db7 0x2482713ce270d3d 0x384276ec8b10452) (w 0xfdc69c4edf8916 0x1b06245850f0d82 0x1f8250cc54f1431 0x4741874ee18d46))) (q (q (w 0xa7402b8e029dc7 0x1eac6934e038542 0x38ac1cc47ab855e 0x15dc31f8b189dcb) (w 0x26ec3ca866f0616 0x99c7254b19928e 0x3b9e12c829c9c97 0xe6a774c2af0739)) (q (w 0xb341884eeb83b2 0x3bbe21f86029ddb 0x3bc6156808b0e65 0xe62779c55d1255) (w 0x26f23c2c55d0f0a 0x368a4dec55d0d4a 0x1aa44974ef58d4a 0x176437a4ef78d56)))) (q (q (q (w 0x30c12782c09df3 0x76442f4efb818e 0xb8c31c4efd9042 0x3bfe25784f085c7) (w 0x86c57e4f01948e 0x27164e2850095fb 0x3c0e149828d018d 0x3c160b3808b0375)) (q (w 0x1152783c6a50d11 0x98476b4af995f2 0x3c2e04588589e13 0x2fda2f3c7a10bcd) (w 0x25241cc47a186da 0x992786c67317ef 0x9647354f0f80ae 0xa7478782a09e23))) (q (q (w 0x19043268e529e1f 0x1832789c6851ca7 0x2a6a78ac66f0d02 0xde443e4f178106) (w 0x3a2c6f84f1986fa 0x106c5c24df191f6 0x3c6e2488ab4970b 0x2fe278ec0a514a5)) (q (w 0x1e642df4f1f8106 0x3c8e20c8dc49e43 0x293c19f8c450b85 0x58c3564c458e3a) (w 0x3c9e2d0867c9e4b 0x3ca630a85c708b5 0x185a795c1511075 0x15bc796c8f91436))))) (q (q (q (q (w 0x36266c4869e9e5f 0x1172798c1f30aa5 0xed457c4f3398ce 0x73c4474af9973a) (w 0x3cd620785d0911f 0x104c2e84f378bda 0x10644e04f398bda 0x175c5e94f3b93be)) (q (w 0x1fe46e7883a9e7b 0x3d066bc88fa9e7f 0x206c0ed81d51e7d 0x2f9c24a4f3f83b2) (w 0x16e42804f438c7a 0x1dac5d54f458d12 0xedc6864bab93fa 0x3d1e2d186169a1b))) (q (q (w 0x21f27a4c1190d59 0x29d27a5c3810706 0x14f47984a758c7e 0x3d361e883b89e63) (w 0x361e7a58d8710f9 0x193a7a7c1f7139d 0xbfc34a464f893e 0x149c4e04f5185fa)) (q (w 0x3d562d586169ea7 0x1ad27abc6510d29 0x175c543436586ca 0x3442543ca07064e) (w 0x3d6620c8d1f9a3e 0x167a7adc3bb19b9 0x3d762bb857b07da 0x3d7e15282af1e59)))) (q (q (q (w 0x378a7b0c2af0ab9 0x157c6628e071b76 0x154c28a87c49ec7 0x23f47458f41039e) (w 0x34aa3e2c8ff0d4a 0x1ae435a877d0ab6 0x97c12d801d0d5a 0x27843c0829d061e)) (q (w 0xb3c16282cd12a2 0x157471989db0e56 0x3d96114835f0d4a 0x1fe40f78bcd08f9) (w 0xa9415782ad11f2 0x1f147078f6288fb 0x157c63f8dd88f8b 0x1dfc12f86ba9ec7))) (q (q (w 0x156419d822701a6 0xb3c7148eb3152a 0x21ec46688fb1be2 0x1f147b18b1c9be3) (w 0x1f6c6f888f51dea 0x157439589e10e3a 0x21ec1c8847d1eca 0x23f42db88cd11e6)) (q (w 0x22e445188ff06be 0x390c10c8da68f8b 0xa7419d821f0586 0x18342c68cbc9ecf) (w 0x281c73585d7042e 0x1f1447c8f6704b2 0x1f6c5248df10abe 0x23d44a889e10e3a)))))) (q (q (q (q (q (w 0x15747b2872b0e62 0x23cc46685b708fa 0xe4435288a310f6 0x23f445c88ff06be) (w 0x37c6715855c8f8b 0x291c715c43b0771 0x2f342a98f658c2a 0x1fe47b4c1ef1ecf)) (q (w 0x23e46f882a5055a 0x98447f8229134e 0x87437a49a791ee 0x1ae435a877d0bbe) (w 0xd8c16782cd0d5a 0x1c74527867b0676 0x37c439582270442 0x3dae130835f0aba))) (q (q (w 0x18545e68e2b0aa5 0x23e43fc8cb303de 0x3dac15282af055a 0x1f1447b89a711ea) (w 0x228c43d88f3119a 0x1f1645c88ff0722 0x165c227c44f0791 0x1d142ad85770af6)) (q (w 0x1ae435d86b50efa 0x1e04187801d0d5a 0xb3c16282cd13c2 0x276c395825f04b6) (w 0x3bd42ae8df11c66 0x2334114835f0d4a 0x16dc47f887b11e6 0x16846e449a788fa)))) (q (q (q (w 0x19542d4887c9c57 0x83c193858504e2 0xb3447d86b90abe 0x87c1138221059e) (w 0xcec1b1833f00aa 0x23cc46686ff1be2 0xd7c35288a310f6 0x3bd62ae872b0e3a)) (q (w 0x189a543c55f150d 0x1dfc10785590c8e 0x88406986bb0d72 0xb3c7148eb3044e) (w 0x96c54388fb152a 0x27f477a825904be 0x1cb44f0871d0fb6 0x23cc466855d0e56))) (q (q (w 0xd7c35288a310f6 0x11f44d388f50b6e 0x186223ec8ff1146 0x13b421d843d0052) (w 0x1fe40f7855315ee 0xa9415782ad11f2 0x37c41148f6a8053 0x11f447b82610052)) (q (w 0x23cc46683910f8a 0x22e447f88a310f6 0x1f16501830a88fb 0xc2a4d3c55f1a3d) (w 0x98447b4a038442 0x347e0af8f24950f 0x44c7a44df18d6a 0x89c1108a6e9deb))))) (q (q (q (q (w 0x2792792c25b04be 0x38b469549e584c2 0x3d261668a6f0d76 0x2bda7b5c52515ed) (w 0x3dbe2a98f6d8a76 0xa941578d5911f1 0x2b2e56588f89ee3 0xa941578c4b11f1)) (q (w 0x9842df829d0bae 0x3dce2aa855f11ee 0xee27bac72b0731 0x193c3154f778bee) (w 0x1ef42ac864f8c4e 0x3de635a86bd0dda 0x1612195c55f0655 0x29d62af863714ea))) (q (q (w 0xf5e11483d71a4d 0xa942c6858f1595 0x7401282a10af2 0x163430688f89597) (w 0x281c2c28aa10bae 0x19143134f7b8abe 0x3df63be820f0ab2 0x1ae27bfc01d14dd)) (q (w 0xba27c0c0970122 0x195c34a4f8381da 0x3d24565830e9f0b 0x96c4a889e10f02) (w 0xe64772872b04be 0x23cc46688f71ee2 0x2b2e11486a910f6 0x154c06483f913a1)))) (q (q (q (w 0x20c7c0885903de 0x3d9a7a4c87b119a 0x2544395839b039e 0x23e43fc8f491522) (w 0xa9415782ad1b6e 0xb3456582611dca 0x1aa443d88f3058a 0x3dc45434acb8452)) (q (w 0x2b2a3e2ce330f8a 0x8a435487c5059e 0xab460587f8950f 0x1cac5cc839e9597) (w 0x2b2c14e89511e93 0x14f411486a90666 0x3e1e543835d1076 0x175c2f583d711f1))) (q (q (w 0x2c7c3fc43d78d2e 0xa740db82ad10b2 0x23dc13083411522 0x27644e3869f07ae) (w 0xc2c38b87130e36 0xd7441d853d1f0e 0x1aa41148a8706ae 0x23e42cd8f7e8683)) (q (w 0x251c550866f061e 0x97c12d863f13c2 0x18dc395872f04b2 0x157c1cc89db1dca) (w 0x21ec47988cd1ee2 0xb3c47d82c30d52 0x274458f839087af 0x23e43fc86170b46))))))) (q (q (q (q (q (q (w 0x3b9415282af055a 0x1aa41eb88f704c2 0x11f447e834111ea 0x29d21ebc8b91146) (w 0x29d63548f7117ee 0x178427c844d080d 0x1d2c10e86f50b86 0x29bc35c86bb0efa)) (q (w 0x293c33d8955067e 0xe6437f872b0e3a 0xcfa226c2cd059e 0x1e6c41d86c702b2) (w 0x169437a89d11b0e 0x185c2eb85f90b46 0x29bc376821d0c2a 0xabc1538dab11f2))) (q (q (w 0x29d447b844d054a 0x87c11382211e4a 0xb3c16288fb07ae 0x21ec47988cd0586) (w 0x23f41a088f50d52 0xf5e45c88a308fa 0x1ae47be8f7b11f5 0x34c12c825f04b6)) (q (w 0x2924186833d0676 0x1cc44f0871d0fb6 0x23dc7b883990e56 0x23d443d88f3119a) (w 0x884113821f0682 0x154a2f0c6a90f8a 0x73c47c86171446 0xe641cd82a5055e)))) (q (q (q (w 0x98419d871d0e56 0x23d435483d70bc2 0x228c23e88fd0682 0x3a141dc43d79172) (w 0xd0447a85f10bc3 0x1a5432b869711fa 0xd5c1ae883b0a7a 0x228c16788fb07ae)) (q (w 0x19c237fc47d1172 0xa74381874b928e 0x1e5a3e2c6a91596 0x1bb410e86f50e96) (w 0x23dc3e282210d6a 0x1a542eb863f0dfe 0x23cc16783330d2e 0x23f41a086a910f6))) (q (q (w 0xd641ad83571146 0xf5c1ae883b0a7a 0x3d221a0c47d1172 0x3b4c42c46ff93c2) (w 0x154c0f481f30e97 0x14f435486ff061a 0xd0456588a311fa 0xf5c1ae883b0a7a)) (q (w 0x3d921a0c47d1172 0x14f441d43d7895a 0x1bfe1ab835d1eae 0x360a3e2c53d0aa5) (w 0xcac47b4a2383da 0x88447a844d14eb 0x23347728229044e 0x1136451887b11e6))))) (q (q (q (q (w 0x15ec2cb8745089d 0x23d453786bb0aee 0x276c1878f73021a 0x113412f825b1e4a) (w 0xb0c1668a050aaa 0x228c43d88f3119a 0x293c3c089e112a2 0x4361cc872b12aa)) (q (w 0x8a41308a7511e9 0x434719833b089b 0xe64395871d1146 0x113e0e78d82821b) (w 0x23d42b08ce10aed 0x391a2cbc5551ee6 0x165c7928af70bee 0x23cc46682c3140a))) (q (q (w 0xc2a2cbc8f910f6 0x293c2cb833b089a 0x25444f0871d0f02 0x1aac22783970e56) (w 0x1bfc511881b021a 0xa423e88a31172 0x11e2086c3410722 0x189c315864909ee)) (q (w 0x3de43be875b0ab2 0x97c12d86b90d76 0x2a5419d80d304c2 0x1c743ed89551d66) (w 0x8a4113822113c2 0xb3c1cc8e330e56 0x13de0f48f6e889b 0x23da2cbc35d1076)))) (q (q (q (w 0x8a413088f51c56 0x278438e8e290676 0x23e422783970e56 0x23cc466844d0d56) (w 0xa4335867f10f6 0x23ec2cb88a3059e 0x11f445c8391021a 0x264414f410d8682)) (q (w 0x11361c7810c8683 0x216223ec38f10b1 0xc8c43e444d889a 0xa342e846498642) (w 0x17ec66347458502 0xcea4edc6150c2e 0xaec43e4a2384c2 0x29c22d4a75857a))) (q (q (w 0x291c67b8494950f 0x18dc31a8dbb05ca 0xfdc2a04a918ca2 0x26ca5fbcec71eae) (w 0xb746394cc784a2 0x26ca6c3c55f19c3 0x29543394e338b4a 0x317662e85e89c8f)) (q (w 0x170c772c42d0bd1 0x5544d14f258dea 0x3c927a4c33b067e 0x1e8c7a487210f32) (w 0xe0435e85551076 0x21ec47982f119c2 0x98433f810d060e 0x2c02792c61b1172)))))) (q (q (q (q (q (w 0x18e434986950bee 0x21f416e86591e4a 0x3d1c302810d1d56 0x17dc32b83b89603) (w 0x20ec2a086970d2a 0x2c02792c35706ba 0x3d1c45c8f251d22 0x3c9615787d89603)) (q (w 0x19227a4c2a51ab1 0x19263288bf719e2 0xa74216822318b9 0x2aec4ec86f50b86) (w 0x23ec2ab8b810fc2 0xd741ac883b0c92 0x23cc3ec835706b6 0x181433f810d10f6))) (q (q (w 0x432324c8b904c2 0x1e8c2f44a919522 0x1bd42e186bd085a 0x279455d82c917ef) (w 0x2a4447d85571702 0x181433f887b11e6 0xaa415288b904c2 0x21f2324c649054e)) (q (w 0xa9462585f91d56 0x4342d08cd30fb2 0x3d9632f8e609523 0x155c5c08abb0b85) (w 0x3dee3c88f5c9ee7 0x1a946164f7f8d7a 0x3e2645c8f8786be 0x32a2680cd010c29)))) (q (q (q (w 0x3e3647c8f8b855e 0x23342eb89570419 0x1a94086830710f6 0x1bd2106c8b906be) (w 0xa9c3cc87cf1e26 0x35dc390871d0552 0x9841af86a5067e 0x3c4e7c488fe92af)) (q (w 0x27044d38be115f1 0x4341c78f3b13be 0x328c42749a79e26 0xe3c4ef89c117c2) (w 0x1b0c6934af9821a 0x23e415785d91742 0x23fc45c88f515f2 0x269c47b8f1311fa))) (q (q (w 0x2be62948c0a8d87 0x544542883b0ff2 0xe3c42c89c1036e 0x21ec479820d12ae) (w 0x22e4130861b021a 0x35dc0db847c841b 0x83447c82af1506 0x23dc13086c30ade)) (q (w 0xd7c352810d134e 0x3c4c47e88b911fe 0x1b0e1c789c0841b 0x23f4106835f1e81) (w 0x266a106c8b911fe 0x7d47b74957813a 0x2a1678287f9134f 0x3c1647f8ca91171))))) (q (q (q (q (w 0xa9430a85ed15ed 0x23fc7c6820d1e0a 0x2f8457b4f059172 0x2e9c143887c9e83) (w 0x157c6d08c6d174a 0x277c4e08f411ae6 0x834782838f1e76 0x22c4ce4da1821a)) (q (w 0x154c0fa87f91596 0xcfc0a8883b0a52 0x3c1613089510e3a 0xa427b8b2f1aed) (w 0x3d7c4ce40299382 0xcfc7a081b70ade 0xd7c39589510e3a 0x23fc47b82610052))) (q (q (w 0x1802597c9df10b2 0x1854753856f17c2 0xa9415788f91e5a 0xa44ef8b2f1742) (w 0xe3c47f88f704c2 0x22e41068da11e26 0x1aa41cf4029821a 0xa47b88b9f041b)) (q (w 0x2552300c8fd0d52 0x3e046db4b2f8d52 0xb4c4cd820d1b43 0x263c5c486c50592) (w 0x1aa443d88f3119a 0xee2753c16704c2 0x36ec43e8f138b5e 0x2c042fc856119c2)))) (q (q (q (w 0x23e430a8617143a 0xa9415782a9054e 0x43475388fb041a 0x23dc597872b1172) (w 0x11f401488fd0c02 0xb946724601821a 0x23f43548b9e9603 0x7d444b883a965f)) (q (w 0x83415687f90aa6 0x18044788527165e 0xa445c88fd0d52 0x237c4c08af68c03) (w 0x21644cd8083013a 0x1b7408688b9071e 0xcfc1ae883a965f 0xe3c42c8167150a))) (q (q (w 0x1c7436e810d04c2 0x23c459788f71172 0x17c457b4b2f8c02 0x3a9e2938baf19cb) (w 0x3a9e7538ca115ed 0x13ba782c6ff1e09 0x1a5c32e85d71db6 0x3d2a32ec5271686)) (q (w 0x155c41d88f5174a 0xd5c19f8c4502a2 0x3c1447d85650cba 0x216475388f704c2) (w 0x293c5978527071e 0x180401488b90e3a 0x1fbc57b465d821a 0xd5c1ae883b0a7a)))))))))) (q (q (q (q (w 0x14e46c64b2f873a 0x23e42f58af71b92 0x22e47b88b2f0d56 0x2a4447a4b2f8052) (w 0xe7415788f90c92 0x1b9c542464991ee 0xd742cb883b10b2 0xa447885650c92)) (q (w 0x19743958b2f1172 0x1bfc1cd46e78c02 0x1cac01488b90dce 0x344a373c6010cba) (w 0x184422e88f50b1a 0x20c04e88df17a6 0x1c8c4b186c51336 0x9840b3833f0e42))) (q (q (w 0x2f3c56285608e43 0x11f213fc65104fe 0x23c447b88b90e42 0x43473d827f11f6) (w 0xa459786ab11f2 0x1fe40fa8d8284ff 0x165c41d88591dae 0x1b9c13f835d072a)) (q (w 0xa445c88f104c2 0x19743958b2f11ee 0x3cbc2b0427f8c02 0xe7432482a5055e) (w 0xa432e872b165e 0x2b2c1cf43958c02 0x149c1ca835d1076 0x1cac45c802904fe)))) (q (q (q (w 0x39dc47c43958cba 0x9fc29383950d56 0x2bca13fc0290c02 0x1b0c08643958a7a) (w 0x94443e447d84fe 0xc1430a86111baa 0xc1629386970d22 0x25b42e5862d1899)) (q (w 0x277c3488f3b0952 0x26740db833e8953 0x216425488f704c2 0x1c741c7869706ae) (w 0xabc1ce872b12a2 0x1a5c1ab830511f2 0x43445c847d0a4e 0x6de13f869d0052))) (q (q (w 0xc1639a894716cd 0x1702254c79b0f2e 0x293c4ce85979e3e 0x984106872b12a2) (w 0x19cc1ab8bc6841b 0x185c780858d1686 0x277c5b1820d054a 0x1a7408688b9071e)) (w 0x11f42eb88fd04fe 0xa42f588f70bee 0x601836e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(20,1135024766324490272),(25,127008760782983),(27,113809588076679),(31,14630510679),(32,1094503917570736158),(37,92368641532038),(49,8892398125847945208020),(52,8043694749126906568850),(54,1094495120404078731),(57,25942769225118331704186684376394212782683042488326),(58,703177750965524787600633831443),(63,111611974123661),(67,126034686140897301249630225),(88,113260302041231),(89,1540294300586926150),(120,1099011914909573335),(121,990912328102273181),(122,46525008281619255220586300147805331466),(134,117660227911766),(147,126458200121478),(158,963870386017198219),(164,12416319625),(171,136905372827849),(200,981886983952629915),(201,1135024764445753439),(219,9150648027732224163872),(253,80273610948643),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(262,62566375763570485090451488),(263,14905419600110310195234),(264,92918531571846),(265,95117554827398),(266,99515601338502),(270,194621209362531),(279,10847144912192706764806),(284,100066833784966),(285,126456052383911),(288,7302553858654636807934968194465862),(292,38689869460746878073749542),(297,38689094629935189449990173),(298,16108036281),(306,10994736881380184383498),(308,238047958810662),(309,1896085819988279400),(310,102266125508746),(311,128654404575370),(319,963872581147607072),(341,1657391190910009385),(362,11289668611578937106450),(363,11289920813158069854226),(364,11289920815357093109778),(369,1099011913835569335),(372,837769598330101906),(373,1089973376620331187),(374,1089971177462849682),(375,1089973376486105234),(385,1135043461982617785),(386,1950290102023299104),(394,9187582057624823603383),(403,9187577560622870315190),(404,4464621029226828922912),(405,9335174031210683621558),(406,175930450640913),(416,157783140155406),(420,65894353330339971014918343),(421,9335147000265996673211),(422,86871082917903),(425,100616858067082),(433,11585118260682304167978),(434,960671695881713977011655163933),(458,16979845277),(469,129207784546474),(472,9298249004114326233178),(484,12027664488512367419398),(485,12027736550504451858438),(488,113812943519879),(491,16175046832),(497,9298212923638247186507),(499,1062978719843827884),(506,1058470170803495050),(511,2028466291749516073564784185065478),(515,12175256455500821782538),(516,262466865186225991416331452422),(517,12175328519691929477130),(550,117660227125278),(551,16980582433),(556,113813011087375),(564,1139537714150498503),(572,12470404365078758055954),(573,12470512451469814947858),(574,981902378993893408),(577,968389932053233811),(580,76171477315281166639202503),(593,34760122461037210118594582),(596,199577534668832),(597,1080977170870960158),(601,1103480874954039442),(604,36574286205933822939684914),(608,1049465171377447046),(617,16711868620),(622,8670987640872774353051),(623,14430077081),(627,16711778457),(631,8929215044004330766538),(635,16711409821),(654,113260302041103),(655,4722789864667475075094),(672,139103053611165),(684,194620672491619),(685,194621209395299),(686,175930249535536),(688,15705358563),(689,16242229475),(690,16242262243),(715,13356375013869389955087),(718,2271889873848535090615370251567138),(719,13282196226605859799080),(728,1540278906819895327),(729,136355080093864),(745,129207314784410),(750,7600896314770914394139),(752,1094503917571178700),(753,2535581007851665260734022372622370),(754,563016481659904032),(755,14905473674646081077292),(756,13429788193594314162220),(762,1058472916629209118),(768,9150670545730361016352),(788,1878064824006098994),(792,9298244509316563935374),(797,14757656497436332810258),(807,921139219441970303187357696050),(813,8634058125027780444298),(817,9335169527061367193780),(818,626472622208523650349258932396),(819,138554908754100),(827,1040449725517127830),(829,15237492523033526927371),(837,9187577560622870315189),(847,28992077918),(854,14351864145614343323654),(855,120410415939723),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442300355490579888528234397714),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,284758551601769319140658823182),(864,1094502817254269082),(865,119861130223711),(866,3514655),(867,3547451),(868,21270183513565901537836806884918157372),(869,2269453),(870,1139547611231568050),(872,3449113),(873,3514649),(874,3547417),(877,3416349),(878,3383583),(882,819743103380324406),(884,14499591230488700059682),(885,11695686131284848214050),(886,3187043),(887,3186987),(888,990912328437547147),(890,1630362445917470779),(891,14647165200672710262850),(894,3285347),(895,76473745663666365623935035),(898,20335034462),(900,3547439),(901,3186995),(904,207269954773014),(906,170976877002766),(909,3547447),(910,3383611),(911,1364623676401860634),(914,1612345298024710199),(915,136903896195275),(916,80273610948675),(921,38689094431744367366684686),(922,3547457),(923,8855274911783164182555),(924,2028448957264014187361744988487686),(925,3318099),(926,14942313105852063088706),(927,80273610948709),(928,15052993570294320398402),(930,129206173704365),(932,711649014735487006),(933,7896026205551489368087),(934,1508763056686776390),(935,3481935),(936,3514703),(938,1085496717980573866),(940,1035908187906162790),(942,136905372336297),(944,3449175),(946,3514711),(948,13356005721448725102666),(949,3416411),(952,3514715),(954,1089951383434608754),(955,1080944184179867760),(956,702641815480746012),(957,1116972981198831736),(960,3383655),(962,11807051246225632747568),(963,468430990793433110),(967,262474119589653374185372729350),(969,13392912720395093475376),(970,3449191),(972,3481963),(976,15089999657227509891106),(978,1053922586415644778),(980,3088753),(981,4722911480554212614176),(982,1634839654044090394),(983,121506236194840),(984,203967997878388),(985,3416435),(986,3449203),(991,10551929453568162258970),(994,16979853469),(995,1090000867430719627),(997,576508585757302815),(998,1544791853705740358),(1000,4612231017210527318076),(1001,316940156329556390618482655263),(1004,576512433376854048),(1005,3383667),(1006,4722929496601989464156),(1007,28186771550),(1008,28455207006),(1009,4722884453457749270607),(1010,12281397278),(1015,1139539913106628796),(1032,684627416971264024),(1048,76171477306278366437531848),(1063,76171477306278366437540040),(1078,819735405792378934),(1080,837749804301860922),(1082,63145348290971402350547985950191345693),(1084,927821796849270862),(1086,963869287847886934),(1088,981864992377716826),(1089,563016481660272734),(1091,98968060395688),(1093,13758627997),(1095,761889),(1097,16913399937),(1099,1441222253462421533),(1101,1135006073687965820),(1180,196819561537603),(1181,1360113478563782673),(1182,2629919),(1183,247724370334760974),(1184,113813010866315),(1185,563001633689305117),(1186,86441553801713007995387935),(1187,3449209),(1188,3088705),(1189,4722911482203211169824),(1190,1441214009541132305),(1191,1094503917638443206),(1192,3383599),(1193,13872528070710125273191),(1194,27717009502),(1195,10551947481162623221791),(1196,13893189647),(1197,70376865300574),(1198,1616858794263634015),(1199,4464634545523806453830),(1200,9335151511563212128460),(1201,3481959),(1202,14698152093),(1203,70376865202270),(1204,544999334170386526),(1205,1855553423341944936),(1206,1058466873409683663),(1207,968389932254576791),(1208,13893189703),(1209,127008023109834),(1210,9150666051479267770566),(1211,16174678125),(1212,113813078196363),(1213,954876934080757899),(1214,13892804747),(1215,120960977592459),(1216,129206509478030),(1217,3547423),(1218,118211392708743),(1219,1360143716006101034),(1220,927841582420582415),(1221,127008761307271),(1222,21475762208),(1223,28723642462),(1224,2482463),(1225,1080949679992578107),(1226,13892698183),(1227,113812742332561),(1228,13892116495),(1229,10551947470165694996494),(1230,1360145915297792014),(1231,91280762281327490861613070),(1232,1094477525801844870),(1233,282280554095039643588122443794),(1234,9003105606939157643476),(1235,16711393425),(1236,38690238458684245478793264),(1237,4612231016111888195632),(1238,837771247731761298),(1239,1058472920723611849),(1240,38687840102695747849551898),(1241,139104396075240),(1242,316941062027643773381307973646),(1243,963850593868234838),(1244,1139545409590984885),(1245,3449143),(1246,4612172457768705810480),(1247,4612194984015260000273),(1248,119861130018911),(1249,3383643),(1250,232760536037143348928926007322),(1251,3416379),(1252,2580767),(1253,14832853207),(1254,1134987379708313724),(1255,16979853465),(1256,16980353224),(1257,1139531116141191322),(1258,995395579582996534),(1259,16980336800),(1260,3481903),(1261,1121528812594921645),(1262,2535581007247608269365023877758990),(1263,117661569892447),(1264,3383607),(1265,176480207183988),(1266,4722848419710847377458),(1267,28714165179367012799029270),(1268,1414228693312036890),(1269,157783609884694),(1270,2810143),(1271,28412966809682179250143254),(1272,316949224343168704206558650393),(1273,2547999),(1274,576512432571465742),(1275,995415928333787334),(1276,188569465700366),(1277,139103053766856),(1278,3416445),(1279,14315123807345938333762),(1280,100066228912182),(1281,170427993702441),(1282,1139547611231699122),(1283,1094504467595583658),(1284,4722636725238116909070),(1285,2842967),(1286,1134993976173994014),(1287,136350046101534),(1288,9298280537558256320614),(1289,127008023109774),(1290,118211393167502),(1291,136353804197974),(1292,23879015370781403396653070),(1293,9187528005075795230806),(1294,139104395829424),(1295,8892371088853662244999),(1296,132505983885488),(1297,1414189110893436978),(1298,932353985121222790),(1299,954876933879414944),(1300,3210048738393644539918),(1301,990912328639307915),(1302,8486484121853924925523),(1303,138548934582331),(1304,1035930179346415677),(1305,1089973374874959933),(1306,1117012564959494239),(1307,13208413754460270542886),(1308,1117005967889727583),(1309,1117010365936238687),(1310,8633787858466026315806),(1311,8929278060856559296542),(1312,132506722082989),(1313,16174620839),(1314,4722789838828884639758),(1315,16174882992),(1316,3481969),(1317,16980582641),(1318,1139539913106604205),(1319,3383659),(1320,37783396492999086157127754),(1321,127007485706375),(1322,16174678121),(1323,13624737952),(1324,427862857468747790),(1325,118211392684167),(1326,101716705247376),(1327,563013731270230048),(1328,1035947773277192231),(1329,3800457151387485216782),(1330,4280162592937793216534),(1331,576527280341049438),(1332,38690238458685894813352028),(1333,3505147113872768081946),(1334,4243233054552609832974),(1335,16616688732438838669006218255830958086),(1336,2028404384168011861222355525255174),(1337,264949393987766173110248816646),(1338,8892294512816187121750),(1339,1693423836756598869),(1340,9298275992726473170974),(1341,3088755),(1342,1360145915297710094),(1343,16175136877),(1344,1855553419247747104),(1345,4722636725238385344526),(1347,113813010768017),(1348,13651153631026661179442),(1349,3984978645767281836046),(1350,1116994970223206443),(1351,990912328639144095),(1353,37783101309053561691414554),(1354,11585073225236054728730),(1355,129207784136843),(1356,1058466322848465038),(1357,129207314800782),(1358,37783396492989189209940023),(1359,1693423836756582503),(1360,1139543212648317098),(1361,139104060407925),(1362,96723400612533925896241184),(1363,1139543212648267957),(1364,34760122461037210319953946),(1365,13651108582383788974135),(1366,1139531116342493384),(1367,118211393175753),(1368,136355885498548),(1369,563001634427650090),(1370,990912328639144083),(1371,139104060407989),(1372,3984978645767349035034),(1373,3416427),(1374,2974007),(1375,127007486189710),(1376,13355960682153647882282),(1377,1089970077414260850),(1378,132506990731465),(1379,170431214968882),(1380,16175136817),(1382,206724628742265),(1383,9298248997517256466510),(1384,1058466323049865370),(1385,1139547609218121885),(1386,16107307057),(1387,1693419987928932447),(1388,14020088508102268911676),(1389,968389382498779286),(1390,118211393192086),(1391,837768498281513018),(1392,14832853192),(1393,129207314825421),(1394,118211594215559),(1395,14832730312),(1396,8486470663288824971398),(1397,1117025214578606280),(1398,1761484),(1399,851282596235452572),(1400,968389382498336903),(1401,14765252765),(1402,120410617741466),(1403,2040012),(1404,14698127505),(1405,16174129201),(1406,136351858401432),(1407,120410617782426),(1408,1094498968963309715),(1409,36574175471426183006134286),(1410,113813010784415),(1411,986402131606552718),(1412,833265998635532440),(1413,1914089222441615402),(1414,968389382498762887),(1415,233649442471950),(1416,932356186828955793),(1417,1117012568180719711),(1418,981897980679020598),(1419,981897978665754648),(1420,1042418960044743255793500348454),(1421,136353804820632),(1422,119861130412127),(1423,14765252753),(1424,139104060407869),(1425,16980476117),(1426,120960977641674),(1427,1053959974374162527),(1428,963883579619401744),(1429,1080981572138434655),(1430,810742502202261534),(1432,14631461015),(1433,1053941280395296874),(1434,940872212958198064136441004061),(1435,9298276039463032791218),(1436,117661570228358),(1437,7637843847213575487627),(1438,133605831188693),(1439,1094498968963555482),(1440,129207314800838),(1441,139104597270716),(1442,118211594494102),(1443,6973675491067398676618),(1444,10551929440923711389721),(1445,1094498968359362743),(1446,68727597850718),(1447,4722789871818260496410),(1448,4722848418613416312911),(1449,2028466290842674116885172300431366),(1450,8634067138824709456076),(1451,175930249314333),(1452,66528238600224),(1453,1135039612953886941),(1454,69823103782471361639809159),(1455,136905372786864),(1456,2028466291749516060052333485178886),(1457,1671321),(1458,16174096433),(1459,1693529397925978144),(1460,104576031414278396255133725),(1461,86441664356061815668711446),(1462,932353985725317264),(1463,1139539913509396685),(1464,1139539913509298381),(1465,1099011914909311159),(1466,134156727762995),(1467,34759975013172765759053838),(1468,932325396946477086),(1469,1085494518957400233),(1470,9335169526511208865992),(1471,38689094625413994817773590),(1472,27918336094),(1473,15200693646216236204092),(1474,120410415964299),(1475,4722789854223926706202),(1476,4722789853673566847002),(1477,37782916841614476011069469),(1478,238052656283677),(1479,576512433041326102),(1480,4722789869067065245721),(1481,5940563244597837381766),(1482,13893189767),(1483,2454431560583041301546289728946210),(1484,1802273),(1485,1950088878576943126),(1486,1035945575932575944),(1487,21542994014),(1488,1441220604195110944),(1489,13208413754460270772294),(1490,1121523315976364201),(1491,1121529913046130869),(1492,73450914556265487358607560),(1493,69290938346567771454956415572857290778),(1494,1040455772629557383),(1495,1139547611231781084),(1496,129758144356491),(1497,11584965138294637936671),(1498,1058472370632253645),(1499,8671005660219757420744),(1500,9187577558973266985127),(1501,1121529911972389045),(1502,9298276039463033012434),(1503,1085497268340605101),(1504,1058466323049701515),(1505,1396163716932059167),(1506,8707921672962785788108),(1508,8671005662968670707912),(1509,139104530301141),(1510,1745056),(1511,139104597409992),(1512,103915862712458),(1513,136905372827879),(1514,1693419988130340967),(1515,113813212414112),(1516,11326598117525976858630),(1517,990912328303329419),(1518,11584825526706189361181),(1519,1414162721943052317),(1520,1035948325181448397),(1521,9150575970139932000415),(1522,86441553801710807428620317),(1523,133605831123122),(1524,34760417753075173089165338),(1525,8634116677871190270156),(1526,1053962173465329862),(1527,1135039612953886924),(1528,76473745650166570851860680),(1529,76473561182725833756418252),(1530,990912328638931103),(1531,4036603679599397980529884507149926254457978914),(1532,13892698187),(1533,16617114724944771795730637837180223498),(1534,104576695564619044209549341),(1535,14020102025498287898653),(1536,70375052804128),(1537,1540294300586926102),(1538,13356465095208189386826),(1539,34760602292582301121044559),(1540,282281160218219458583758716934),(1541,14765236369),(1542,13758603409),(1543,4722789838828884672534),(1544,66528037625888),(1545,132506989830176),(1546,4929066279031579845472555744329754),(1547,134156726722611),(1548,127000640020519),(1549,16617195862012035674647215093927985158),(1550,10551947485558790660121),(1551,9298280541963685781725),(1552,1139531665762771132),(1553,9335137995815588044944),(1554,134702858969120),(1555,9335156012962875908128),(1556,1094492920239800467),(1557,1040449725516660871),(1558,70375052902432),(1559,8486466158039729242251),(1560,579425459663930110101102878920),(1561,70730646931632093518201032),(1562,157788509012000),(1563,37783396492986987569217565),(1564,1139544860908806301),(1565,9298240006267967611082),(1566,76171292834334579537576138),(1567,9298240006267967471818),(1568,8523413693231168536710),(1569,10551929440373620023313),(1571,76171182131347190535807180),(1572,12765709898993713274909),(1573,1121528814205984944),(1574,9335169527061367455956),(1575,3039579),(1576,118211594018951),(1577,1062978719844114637),(1578,7383693401798483610300883088785451),(1579,720663361620238351),(1580,1666456664415027250),(1581,1139543212715376813),(1582,2515296122368525333366585419956258),(1583,1139547061408858332),(1584,114852565094406983399596124),(1585,1085494518957547718),(1586,1085494518957662409),(1587,132506990485703),(1588,76171477315286115515269330),(1589,12619077196526933065735),(1590,1094504467595583690),(1591,1139544311555875029),(1592,1044962120432017577),(1593,1139544311555596466),(1594,76473450488742895968469198),(1595,127558852821063),(1596,1058466873409224843),(1597,916177787583101432530488442964),(1598,222108463186019),(1599,1085496717980950733),(1600,1040449725516931207),(1601,1630361895557636173),(1602,13318999609771288756258),(1603,1139545412074275037),(1604,8892371093253520957623),(1605,8670987649120252543115),(1606,1058470172011749515),(1607,127008761258150),(1608,1139540462862295195),(1609,1135043461982617789),(1610,73450951463264434129682638),(1611,9335115471767922434203),(1612,139104396075209),(1613,1139544311555645621),(1614,226507985649696),(1615,12618090917005437362255),(1616,1090000317138518221),(1617,1135039612953657545),(1618,777500098112323837167787278395),(1619,1441220607819079721),(1620,563001634427633696),(1621,12618090908207934595091),(1622,1441220608355901472),(1623,213862662848611),(1624,4237577170420660731499775367793933014593404962),(1625,1135039612953878729),(1626,9335169527061703000269),(1627,599233709292125307270466224332),(1628,1414224295265525810),(1629,121510733349021),(1630,1044962122311057576),(1631,1139544862318362829),(1632,132506923630797),(1633,10551929453568162258958),(1634,1085496717980852429),(1635,1139543212647915689),(1636,1121523315976560841),(1637,1044962122311319758),(1638,1441222257891827744),(1639,1094495670428213395),(1640,29922832695026112912244742),(1641,1139547610493149365),(1642,1139539913106481325),(1643,1139547609687875765),(1644,4722888963654916227154),(1645,120410281820243),(1646,1612416766616059942),(1647,1139540462862180509),(1648,1139544311555612853),(1649,97318256050320),(1650,139104932962539),(1651,9335174031210750632136),(1652,139104597278893),(1653,819754100241686674),(1654,130306826453197),(1655,1139547611231641815),(1656,1139544862318100653),(1657,1914087023150121030),(1658,76473745663681218024734920),(1659,76473745663681217957617864),(1660,129206509478086),(1661,13892149319),(1662,623994928667413969166757707983),(1663,73148683047312037466726602),(1664,1085496717041270960),(1665,1044962122311327951),(1666,126458200187082),(1667,129207314849999),(1668,1058472370967855311),(1669,103915392950410),(1670,1089991520709894349),(1671,1058462474557808840),(1672,1058470170803519626),(1674,15089945614031377539106),(1675,8929215044004330725581),(1676,986399382491603098),(1677,13651153627726985224245),(1678,9335169527061300281544),(1679,117570471193471488694116358),(1680,129207784562827),(1681,127007486197961),(1682,1058472920723677391),(1683,1657391190910009447),(1684,247614002861602096447494873094),(1685,13208413748962376736809),(1686,11437508310083813433366),(1687,3357699279667662995482),(1688,2535600816102142132265419658395682),(1689,1612398074985767010),(1690,100066833784975),(1691,13893156879),(1692,14832722120),(1693,127006881923177),(1694,175930249486368),(1695,2535600817311215543840439949131810),(1696,1094503917571063974),(1697,1121529913046376658),(1698,255045873673483131460744527882),(1699,1094495119531794579),(1700,1135039612953886923),(1701,9187564043225576104141),(1702,118211661652170),(1703,9298280541963685626060),(1704,73753441168080973772538068),(1705,139104060276936),(1706,139104396075212),(1707,1053962174002225353),(1708,139104396075184),(1709,121510196502728),(1710,13892640843),(1711,1044962121035997319),(1712,133055538421906),(1713,1044962120431968425),(1714,1117024664487215302),(1715,6863017555619065610390),(1716,1085494518957547689),(1717,100067437764751),(1718,1121530463137489065),(1719,1067471323348459725),(1720,1121483178768482438),(1721,136905439797450),(1722,5903674262249538740366),(1723,4611951757196500664346),(1724,563016481592803360),(1725,1441220604194979857),(1726,1053962173465329865),(1727,1139543211507310793),(1728,16980582621),(1729,16980582560),(1730,1094503917638443174),(1731,9335147005214604058805),(1732,4722789854223926640666),(1733,1085495068377907400),(1735,1139547611097432269),(1736,8634067138824910782668),(1737,1139544858761240749),(1738,1612413468148555814),(1739,4722789853673432547357),(1740,104575551798932480008347677),(1741,74962367014719950362837190),(1742,927841588461051958),(1743,1080963969751326737),(1744,247607957051781775102520213519),(1745,576529478088876080),(1746,114852675792881974466011165),(1747,9298276039463032750258),(1748,837756402579759239),(1749,1747451634491203618),(1750,563013731270000669),(1751,122407096840658888262115334),(1752,14832697501),(1753,1639378441600868396),(1754,1441222253462593568),(1755,1819509228529131554),(1756,819754099772031030),(1757,16309305557),(1758,133606435250389),(1759,119861130453138),(1760,262466865186225991416331493382),(1761,8929282598548832698575),(1762,120960977551507),(1763,1139544860908757149),(1764,136905372819688),(1765,563016481592795168),(1766,13208386729564038815782),(1767,10537345169),(1768,7342524800849396482188),(1769,4722911475606074474534),(1771,1860043827621675046),(1772,8966176092743230144716),(1773,1121529913046163637),(1774,132506990387373),(1775,11585118287072999202845),(1776,10551947455322220896270),(1777,1040448076048335047),(1778,76473081472792229632860314),(1779,1139531116342476954),(1780,166037463367694),(1781,1896072624640639014),(1782,76171477306278366437540043),(1783,797222905616375946),(1784,16616688732437931716369072554770653190),(1785,8523328117690885980304),(1786,13355929156955920539687),(1787,4722614207239980056598),(1788,98416425255046),(1789,8966135548799832473746),(1790,114852675792886373519163437),(1791,1094498968963571890),(1792,1094498968963571893),(1793,411077715929231053555777610326019267510278),(1794,73450582456316567458594962),(1795,1040455772025569414),(1796,11806492700365230940177),(1797,968391031765778567),(1798,1441214009541074961),(1799,127007485845639),(1800,986406529988247702),(1801,127007486189734),(1802,1040455773166624934),(1803,1612398074918617126),(1804,8523413693780991590534),(1805,1058470171944542378),(1806,13208337187767973437478),(1807,13651113095330943262802),(1808,129206173646957),(1809,129204025663563),(1810,11031603344631304355874),(1811,576512432571498534),(1812,1396179110363324454),(1813,136905372819687),(1814,224308023345251),(1815,1044962121573064870),(1816,6862846396840845221949),(1817,1139543212648358057),(1818,11584825526706189508647),(1819,8855139785649448001595),(1820,9298194954321929101383),(1821,71032730763035317487394954),(1822,37782879894063337894453262),(1823,1878064273109434418),(1824,15385147569556775731260),(1825,9150666051479267508390),(1826,1121528813870399654),(1827,1693485962854662265),(1828,995415378779332754),(1829,1139539913509134509),(1830,28715198197040638696038417),(1831,10738704537),(1832,381132867843024945114088009244409315016711),(1833,2535600817310809674953263623241762),(1834,73450730012249808406995078),(1835,8634062630277010899082),(1836,15906562251),(1837,9298248963432396005392),(1838,1139547611231781052),(1839,8486321992267675230262),(1840,9335151511563211866284),(1841,6494015114102747308174),(1842,1135028616763613340),(1843,1135026966354985116),(1844,9298276032309361516649),(1845,9298240006267967209642),(1846,111225898316026438285582384),(1847,9150675058121249792105),(1848,7748560361343505580127),(1849,7490215850328657715346),(1850,1139547610761617589),(1851,139104932995292),(1852,1139544862318485692),(1854,104576031423286146071388186),(1855,990912328639144093),(1856,9150639029324163661929),(1857,136355549880488),(1858,133606435250377),(1859,76473561092627450245251228),(1860,1116991675178483832),(1861,9298249001915302977622),(1862,13355924648408021327914),(1863,129207314800775),(1864,139104395591853),(1865,1049431082355728518),(1866,1067447680156934282),(1867,13651113095330339184727),(1868,76473708765689468830515373),(1869,14832820381),(1870,124806650757288),(1871,6641602578041531351174),(1872,9298249016208954138736),(1873,9150566931049000927325),(1874,9150404784419448447030),(1876,711647913545441310),(1877,132506654736553),(1878,7600770183740147687454),(1879,1094501713648107550),(1880,1040418382992457758),(1881,1396179110363324438),(1882,1121521114201645228),(1883,4722789864670293966862),(1884,810742502403670154),(1885,14832820427),(1886,16980353239),(1887,1035941176207327271),(1888,981870484633411611),(1889,708167594684214036332414230542),(1890,9187564043226314096808),(1891,1139547611231748280),(1892,1089984367171870735),(1893,963853886832238615),(1894,711654509138894875),(1895,113260301639771),(1896,7896044219949998620695),(1897,963870386016215063),(1898,8486186851288941322263),(1900,1035926881885814886),(1902,1117019163639873575),(1903,1094495120403939478),(1904,233104854622302),(1905,1396163716931960863),(1906,13429788193594314154028),(1907,166037731803174),(1908,1441222257086529568),(1909,1441222253529522201),(1910,11437247068317056942099),(1911,1135039063398908045),(1912,4722789838828884639761),(1913,11807051242930184871984),(1914,117570471175457090184601610),(1915,16644964481),(1916,13356005721448725102651),(1917,8855211862487154671756),(1918,1035914785915191329),(1919,1117027412125221016),(1921,1067448230181216398),(1922,68626527348593595699574997198360240159),(1923,1711436585126035516),(1924,32342123247851514003447825),(1925,963857187447382031),(1926,576527279736717360),(1927,91284894117785883143143462),(1928,9298240006267967209515),(1929,1085495617529675945),(1930,7627097173532180577970737516093488),(1931,129207314800655),(1932,9335016375533689962582),(1933,1094495670428459155),(1934,127007485730951),(1936,1914089222441812010),(1937,1058466873409659027),(1938,576522881019117600),(1939,1121530463808970936),(1940,8892389103251701981326),(1941,7895909072372517560347),(1944,16979828889),(1945,1085497266461548686),(1946,1062978718568915114),(1947,1085496716705767594),(1948,1085496717511073962),(1949,1058463573800632415),(1950,136905372786797),(1951,117653515804703),(1952,1121522765751042255),(1953,8966135553199758000274),(1954,517286689427102108695301729244003095109658),(1955,132506654941360),(1956,139104396075057),(1958,954876934147391623),(1959,16979796113),(1960,139102986346675),(1961,1139532216122196063),(1962,136905372541104),(1963,1139547611231649980),(1964,1058470171944542394),(1965,1612416773058781222),(1966,891425031574052344718489354278),(1968,175930249977915),(1969,73451135930705171090948302),(1970,76473745650166568704188588),(1971,16174678176),(1972,132502963609745),(1973,16711917787),(1974,16711917725),(1975,16711418013),(1977,38689869460746878073782314),(1978,226507985748016),(1979,1139543212782420168),(1980,4125806661722910743014263376384913609589063714),(1981,1010267275345448851108805279782),(1982,549957784193497929607120731413282958934050),(1983,487304290122605574901487157182466651111458),(1984,14942159955973921456143),(1985,950361788171845811),(1986,1139544311153205436),(1987,68725785452576),(1989,563012082136997920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c45a08d071bc5 0x1eac47a820d11ee 0x23f413f869d1172 0xa423e81b70bae) (w 0x6de30088f9055e 0x6dc106c38f13bd 0x2bda0dbc27f021a 0x149c5d786019a1a)) (q (w 0x3c14540464999ca 0x33245f8465d8dfe 0x23dc32e8d0d0aca 0x23e41578f410c92) (w 0xe3c42c89df1cee 0x1a740db847d0a4e 0x43445c802904fe 0x6de0fb85528053))) (q (q (w 0xa60148f3f0899 0x9fe130871f1339 0x113642386411095 0xb6223ec08f053d) (w 0x1b5c0b7464997b2 0x2644151416f8d66 0xe94262465d837a 0x36432446e78742)) (q (w 0xad41cf46498402 0xdd63758374856b 0x20e2375c08b1369 0xf0c39246ff86e6) (w 0x1c8615e875c8e3f 0x330a375c2ad0dd5 0x262442849918106 0x21fe43f816e9313)))) (q (q (q (w 0x12d476981111019 0x2a061338754936b 0x42c542c09d0379 0x2b2e0098eb89523) (w 0x3cd2597c6511349 0x343c2e54bc78be2 0x31164f68c0297b3 0x27d2204c42b0811)) (q (w 0xaf444349f58452 0xf0c1244d138576 0x23c5414d8d8452 0xdcc4984dd5855a) (w 0x54c4834e7b908a 0x1ab43ce4ea7908a 0x3b5e02d82649d73 0xe944678b5111a9))) (q (q (w 0x3c061618b869db7 0x3c16470815d1071 0x362436282971335 0x59c1af898f1952) (w 0x15b42b4866c9e3f 0x3cbe19b829e9e5b 0x3cd6478811d1149 0x2d727a5c1610e71)) (q (w 0x10c09480a5046e 0x1e603c81a896bb 0x24da17fc2ff110d 0x65a7afc84906e6) (w 0x6920cbc00b001a 0xe0c03c4f7180f6 0xe0e1568f0880f3 0x3e02546ca8d1251))))) (q (q (q (q (w 0xe8c50c4f0981b2 0xabc6004a198742 0xaf47554f898d52 0x1c5638a83109f1b) (w 0x3c9278fc6a51e3d 0xb3c5c34f258d56 0x38761148e1c9f1f 0x36aa7c8c3c30af5)) (q (w 0x543bb4f938dda 0x18aa7cac013001e 0x6927cbc2cf08e6 0x3a42147c387051e) (w 0x16346ca43878512 0x5ae0b586b89b2b 0x5aa748c5f717a5 0x17c45ec416982d2))) (q (q (w 0x9845d9416b8772 0x300c0d784fe9767 0x10142814f9988e6 0xa04565440582ca) (w 0x37327cec2511f37 0x547a14f9f8452 0x3aa44314fa1910e 0x3e8e4438f429d53)) (q (w 0x24dc4248ddf1215 0x24927d2c8c71252 0x21a27d3c8c304c2 0x214a7d4c8c91336) (w 0x22e27d5c8b7013a 0x3a747d14f2b9e56 0x42c4144fa3802a 0x20642ee8b489f5b)))) (q (q (q (w 0x238404787fa8bbb 0x3ebc15882a09f5f 0x2b127d8c9070ff6 0x10646884fb38bae) (w 0x3ede2f583e69f6b 0x133a7d4cfa91219 0x59c48645818b02 0xf645b64fb99192)) (q (w 0x25cc21b86149f77 0x28422e4fbd97d6 0x1fec0b387f29f7f 0x3f060de81b90116) (w 0x3f0e09881370415 0x3f164988b4d1259 0x24aa7e3c3d91ac9 0x14427e4c8c904c2))) (q (q (w 0x3eec70a4fcb886e 0x3f167e2892e9f77 0x4e009800f1d3d 0x2ee26c9cd931cc1) (w 0x54c45d4bb98ca2 0x3e043874e61906a 0x8cc12885849d3f 0x3f3e10385d49f9b)) (q (w 0x3f46403808f11d9 0x3a4a764cec91009 0xa4c74a4e9384ae 0x3bbe1498eee9d2b) (w 0x10124dac3071369 0x1a9c73644058a92 0x2fce29a8bf29cdb 0x394a74cc21b1d31)))))) (q (q (q (q (q (w 0x152c5484e538406 0x21fe467887e9523 0x3bc2375c1db0dd5 0x15ac62e4ef183b6) (w 0x1eae35587aa98bb 0x147a537c20114dd 0x152c6c6451f8a9e 0x3ade2a38eb69b1b)) (q (w 0x1ca2a2c5451f31 0x1aac658407383ba 0x32c62a38e7c83bb 0x394a5f9c65717e5) (w 0xd7c4de4e538ada 0x39f6354832c937b 0x276a600c6a91801 0x2b3c5ea49db8576))) (q (q (w 0x31427ccc8e911ca 0xa1c5654fd39ac2 0x1a5465a89b89fab 0x5744214fd793f6) (w 0x3ab6756885e9fb3 0x2b227edc10b16d5 0x2f342784fdd8b42 0x3f860ae884a9fbf)) (q (w 0x3f8e45d851b1069 0x3f964b38b4d1cd1 0x74643181d11089 0x6dc7f3c52516c5) (w 0x2c6c6be8fde9fd3 0x1b9e37388cc9637 0x240a6bec2911cd5 0x2f527f5c84102ba)))) (q (q (q (w 0x18ea7f6ce6d0f52 0x3f94737463b8012 0x19044154e6f92ce 0x218c7ed88449fcb) (w 0x2345144fdb904a 0x202441588ef1c72 0x3f127f7c8ff10d2 0x3f6c4614e6f9cde)) (q (w 0x7444124fc591f2 0x15dc0138d2883a3 0x3fc63218d289fb7 0x270c19e8c171b31) (w 0x2b8c5764c178e3a 0x142a7f9c48b1b33 0xda45ee4ff58916 0x3fde28d88e097bb))) (q (q (w 0x20d43f9808b1bc1 0xc1174ff99176 0x80437489a30de6 0x159c2b586f48007) (w 0x9e4179823f0006 0x26745d9833f0546 0x271c55d89d904c2 0xe0b386df0dc6)) (q (w 0x3b02117c99f10c1 0x215a36fc14d1bce 0x149c4b645dd8bba 0x3b34760885a8dc7) (w 0x1bce1038e6a8dd3 0x25b63ac8c110eed 0x178a4cfc2af0539 0x522f1c88911aa))))) (q (q (q (q (w 0x150403c81a70702 0x5607c80470092 0x52a03cc5330a1d 0xd6416b404b8096) (w 0x2e7e5cf832c9347 0x3fee10082030c55 0xee24a0c0711281 0xa0c74c4ffd96fa)) (q (w 0x369a74ccfb71542 0x81c10a82091542 0x10dc5754fff8416 0x40065f684550766) (w 0x2a964aa872b1549 0x24d47e48ac11255 0x1e0470b4ac19246 0x3a4075863c9c2f))) (q (q (w 0x4016206850ca007 0x2182803c5611779 0x64c6bb82611d1e 0x73c15686011eae) (w 0x14a42a981f50fd6 0x18040d085528c03 0x5344298da90a52 0x149c6748e868c03)) (q (w 0x15340144d778ca2 0xe2c106838f0c02 0xe3c0cb460189b2 0x23da300c6010716) (w 0x1442743c8610a9a 0x2a4c41d50098e4e 0x153479588b911f2 0xe3c7a089de9527)))) (q (q (q (w 0x3be42ec87929e57 0x274c5f847938d3a 0x3a1c3c988691ea6 0x218c3f282af1682) (w 0x169c2d085550a9a 0x16242c580290b1a 0x1804795823707ba 0x13641c5838f13be)) (q (w 0x153c47046018d86 0xe3c767cecf10b6 0x180626c86009df3 0x20e445b81e114d5) (w 0xca2535c0290a96 0x73c4eb4329839e 0x402e25284969e57 0x1e6c3cb81cf0609))) (q (q (w 0x40361948552860b 0x2f8442f8f4d0a46 0x218c1578a3b13be 0x277c3008a530a9a) (w 0x1702807c38f0052 0xee42eb8bcd060a 0xff42068a5315d6 0x277c8078b9507a2)) (q (w 0x3a1c13086011476 0xa42a687e5071e 0x15546ae85c2860b 0x1534806885f0066) (w 0x154c0e78b669abb 0x20b42948d5d10c6 0x2aec4a3872b1c12 0x8bc380870312a2))))))) (q (q (q (q (q (q (w 0x20c05287eb055a 0x1a747438261060a 0xe3c3008a3b13be 0x3a3c014854d0fca) (w 0x8be1c5838f13be 0x275c0d0838f1b51 0x19a472b8ced0d2e 0x134426b8aed15c2)) (q (w 0x38040788af11696 0x4dc300800b0916 0x10345ca4305845e 0x135c70583b90e03) (w 0x23a25a5c22f026e 0x12ac2a788e51fda 0x2d0c31f8a3915aa 0x14446d481f50342))) (q (q (w 0x31342eb84370aa6 0x149c5a58aed076e 0x1584182822f0c02 0x357660888628957) (w 0x23bc2ec82af1fd9 0x153c47388e9159e 0x153c4724e019aba 0x2e647004fed90be)) (q (w 0x38067f686011472 0x3802806c1d91031 0x12ac5a58aed0a4a 0x12ae2b08305045e) (w 0x21844348ea91351 0x23a24d4c69d10c6 0x12aa700c8630a9e 0x2bb2255c38f0716)))) (q (q (q (w 0x9844934ea9881a 0x19c47d58641201f 0x251c14e82a11582 0x1cac3978951149e) (w 0x10dc30c82a5073e 0x1fda560c69d07fa 0x201440087f30d7e 0x36a40fa851d14b2)) (q (w 0x73c7f68ac10a22 0x206235fc5250aa6 0x35e2560c80d0a9e 0x21a4416901186e6) (w 0x5fc0d5501390ca 0xc7c10c82eea02b 0x3401d8149009e 0x16cc35f4149826e))) (q (q (w 0x2c40a4821f0462 0x14442638da903ea 0xe2c575883119da 0x32d42a983b31472) (w 0x136c3008561060a 0x2d2c1178aed0a4a 0x38f440241498956 0x231449389351d92)) (q (w 0x5261c781488463 0xf7c24585650b15 0x8bc0a482371902 0x174c20984dc8293) (w 0x5247f9856315da 0x396a182c38b045e 0x3e6433882a1011e 0x1cbc4a3872b12a2))))) (q (q (q (q (w 0x12ae56a869d073e 0x86418f838b05dd 0x9b226ec5b504aa 0x16ce30a85d10e8a) (w 0x104c26e80630716 0x162423f84d715da 0xc1411b8c8107be 0x8bc09b81491fe6)) (q (w 0x526300800d0016 0x152442f422f8d86 0x152443443059206 0x304448344dd921a) (w 0x2f5c0e78d5d0a92 0xc143008a350772 0x3b3c1ed8e0b09ae 0x1afe11781370292))) (q (q (w 0x2d2e481854711c9 0x34705849915e1 0x382e0068fd29abb 0x2f3a35fc38f0d7d) (w 0x23a27ccc3b30be2 0x40027e9c9070a8e 0x151c3fd501787b6 0x180480b8ef8a033)) (q (w 0x1afe35f822f0292 0xec656785470761 0x3b3c1ed8cf915d9 0x1afc1178149071e) (w 0x162412a831e8d7f 0x4dc77c8e150c66 0x134424c83df046e 0x1afc640800d0292)))) (q (q (q (w 0x29747de5017845e 0x2bf4767855f1e3a 0x162c319831f071e 0x136c2688499202e) (w 0x1afc11b8c8107be 0x18040a4822f026e 0x28bc4ee4149801a 0x12665178a22845f)) (q (w 0x1444033812708ad 0x8bc0c946018836 0x145429385290106 0xabc20d860108b6) (w 0x15343f288630e92 0x524743838b0052 0x8341c785611602 0x18f2117c20d1a12))) (q (q (w 0x18ce24586018632 0x2b6c10485251455 0x18f458081490c66 0x153c43c46338916) (w 0xc6457446bf8e92 0x122c0a4863d0c66 0x21a42a788ee8c67 0x18cc6cc856090f3)) (q (w 0x2202117c22f0916 0x218a440c7490a92 0x11524eec9070a92 0x25e422a4d998996) (w 0x2cc45de5017879a 0x2ef2598c4d909a2 0x25e44b7501b89b2 0x4c44408ecf099a)))))) (q (q (q (q (q (w 0x8bc36181350292 0x10746cc46018c02 0x220476786010ac2 0x1b0c09a81490262) (w 0x257c51a4135845e 0x136431f85550776 0x123c31c863d099e 0x10446a6460185ca)) (q (w 0x220426b84810772 0x4d418289dd0c02 0x25be0a4822f0d86 0x30424bcc5491175) (w 0x27446a6c553039e 0x13642688669146a 0x25bc31e863505ba 0x1b0c18289dd09ae))) (q (q (w 0x353451a496f845e 0x131c56d84d90876 0x10744a084550ba2 0x1804440896f0ac2) (w 0x4d44ee83050292 0x3be41c7822f0d86 0x29444314135845e 0x23ea117c85f10ca)) (q (w 0x15343a4460194a2 0x153442f46c3936e 0x1534431494191ea 0x1f6c70f496f91f2) (w 0x2f544af87c1096e 0x15344328a3f14f2 0xca44eb44b79476 0x28ec2c787930326)))) (q (q (q (w 0x28fc57b82af1382 0xe2c014854d0fca 0x270409a89df1a1a 0xca6743896f1282) (w 0x106467e8f531b89 0x158c0a486c30652 0xca64ef89c1026a 0x125a25bc4b71d0d)) (q (w 0x1e4e28985110a46 0x2704008841b12fa 0xca64ef8329026a 0x4ac40881d912d9) (w 0xe12095c1490ef6 0xcbc34a89cf03e6 0x4ac18f8ab10716 0x8143a48329026a))) (q (q (w 0x8441098209042a 0xca426c81490a4e 0x2ba42068ada8257 0x4ac098848d1b8a) (w 0x4ae19481490a4e 0xcbe26b848315b5 0x28d462685d70f55 0xedc4ee8305026a)) (q (w 0x27441978553039e 0xca4767813109ae 0x524095888109b2 0x9ac3ea412b8652) (w 0x38c2135c58f0d3a 0x190413586850716 0x1ddc4e685d90d3a 0x1dea241c1490f4a))))) (q (q (q (q (w 0x1dd43ac848309b2 0x4ac19481350292 0x1d26206832e8907 0x1d24408c9cb1b89) (w 0x120c098848d15d2 0x2422241c3290292 0xc14528822f0a92 0x1524430474993ba)) (q (w 0xabc4d5496d920a 0x25b426e89dd060a 0x28d2095c4830256 0xca4241812b09b2) (w 0x1afc20c8fce8257 0x2ba43718c468907 0x120c098848d15c6 0xca409a85630292))) (q (q (w 0x15243fd44838256 0xcbc20783f48dc7 0x120c76788810262 0x4d42b181490256) (w 0x149c4bf412b8652 0x2bb46768c5e865f 0x28e21fac5270992 0x38047f685271a9a)) (q (w 0xca426c812b065e 0x120e4bf812a865f 0x25f61948aaf0771 0x25f2135c26b18c1) (w 0x148c292812b0836 0x105428544838906 0x26de2648aed12fb 0x239a557c54f11d5)))) (q (q (q (w 0x219256dc8610a9e 0x26dc1944aaf955e 0x29ec5ea49b78256 0x136451c86411c3e) (w 0x26dc574846b14f7 0x21e470083290292 0x2b6c09a8aaf065e 0x9aa241c4831fda)) (q (w 0x272c241426b8c82 0x158c64544838652 0x4ac2418135083e 0x120c20f832f1876) (w 0xcbe09581350ac6 0x28d44ee8d4d0609 0x135c4e8841f865e 0xac437144838652))) (q (q (w 0x25b44ee89ab1352 0x152443246e389ba 0x145413549a99212 0x28d4241841f09ba) (w 0x4d44d489dd060a 0xca426c832f12da 0x4ac1978ecf1a42 0x257a095c1350ac6)) (q (w 0x2ac45a1413599f6 0x149c62f821b0522 0xca46e185fe8653 0xcbe686852718be) (w 0x13ba20fc1870de1 0x23b2241c3b7086e 0x35e24afc8fd0a96 0x26ae491891f1462)))))))) (q (q (q (q (q (q (q (w 0x3412095c38f0255 0x27040a486c30836 0x28fc25486f4936f 0xe2c014854d0fca) (w 0x27042938553039e 0x2c0462f85d71d0e 0x2bdc6aa8a3b0ac2 0x4ac5f089410a4e)) (q (w 0x37b24dbc9b71382 0x2f8457b8d051e76 0x4ac4db8ab19382 0x2b8479d8ca2936f) (w 0x27045f085531a0a 0x134426b8ffc95d3 0x131c2854c4789b2 0x15444188c8b88aa))) (q (q (w 0x328e62384d909ae 0x328c20c85511915 0x272c2a94ca38256 0x328e4db8ca319fb) (w 0x36664db8c470255 0x25e61c589790fc9 0x73c80d8d791351 0x15848008553098e)) (q (w 0x28d457585ed0876 0x136426884d715da 0x10ec4274dc389ba 0x213e80083cd15d6) (w 0x13744bc835f1b85 0x26dc0958ca31b32 0x20c41fb8d4892f3 0x25e24dbcd050832)))) (q (q (q (w 0x61c5ed4979871e 0x328e1b98b5897b7 0x1442106c9790419 0x387a6ccc415031a) (w 0x1a74676846b0f62 0xd7c2a788b68f63 0x2abc43c8d792026 0x2abc32087b09af3)) (q (w 0x17b42b08adb0c66 0x2bb47fe8aeb10f2 0x136451c84d109ae 0x8347678fed0256) (w 0x151c477412b92f2 0xe3c095420d921a 0x214c6e588648257 0x1eb2319c0290a9a))) (q (q (w 0x20b42e1814d06ba 0x124466785550a1e 0x10474382611602 0x27046e283fd0256) (w 0x18cc19781928083 0x1f944bf86c30082 0x52451d80290a9a 0x73c4e089df0716)) (q (w 0x371436147ad8aa6 0x1eb457b840d12fe 0x1eb64ef89c10292 0xabc5498a8b0fc9) (w 0x20c4b785d90716 0x115422e8e8707fa 0x64c1dc83cf1682 0x149c29285230a52))))) (q (q (q (q (w 0x277c4e087ad0a2a 0x12a42e047ad8256 0x18cc0c98c5f0bae 0x3cec0208e8704c2) (w 0x15346e287e507fa 0x28ec4bf80290d86 0x277c4e0838b0292 0x1063d68553039e)) (q (w 0x116c05f897f0159 0x168457b84370c2e 0x5242a9804117a6 0x1eb409589df1382) (w 0xf3c79d84548083 0x149429183b91966 0x27043d680410a4e 0x1061c7812b13be))) (q (q (w 0x15941058fc31851 0x2fc1c78fba8953 0x12a44ba85531f7a 0x2bb469c840d19f2) (w 0x117403584d909ae 0x4ac0a4897307b2 0x123455a46338082 0x25d23d6cd990d7e)) (q (w 0x1ec624584c70aca 0x33b43f2cc270d21 0x293c6028bbc92f3 0x26340bc872b1af2) (w 0x142c1fe84150d7e 0x25e443c87ad0a1e 0x5245768553039e 0x18cc0208a3909a2)))) (q (q (q (w 0x22dc2a788529527 0x2b6c3d88a92980b 0x10426b8e010256 0x5f46bc4a938c66) (w 0x371424586bf1a3a 0xe2c20985d315c6 0x135c57681cf1526 0x28e4020855309a2)) (q (w 0x2d520bec1490c66 0x272c0be497d92fa 0x10426c838f0082 0x1cf412e820e82fb) (w 0x1fea549c8cb11ce 0x2a4a614c54708ca 0x7fc2a38a770c8a 0xa8414e8fb11d92))) (q (q (w 0x16642cd8f2d0ce2 0x2a4e7e9869d0ce6 0x3be26bcd0190fed 0x20f20bec63302fa) (w 0x30122a3c8390a8e 0x21e4320838b0bca 0x136451c8aaf196a 0x5f45768553039e)) (q (w 0x370e319838f0082 0x2ef46a4857d0951 0x2b8c4bc850b12fa 0x13445768dc30916) (w 0x13642a98a39039e 0x3b3c0be812b0082 0x272c0a48633071e 0x104319838f1d9e)))))) (q (q (q (q (q (w 0x1fdc2a787ea8083 0x22e42a688528257 0x21442a788a08293 0x73c2f2417d8082) (w 0x28e443c86410aa6 0x312254c9df09b2 0x4ac21f860f0056 0xcb460985830b16)) (q (w 0x30143d683df0066 0x19c43e487350952 0x1a7465a88790c82 0x154c0e78aed155e) (w 0x15944ef84d91472 0xda4084882c8057 0x1afc60281791d66 0xf7c57f897d0f5a))) (q (q (w 0x2bb426b89750f62 0x27f434287c90e36 0x136c56086710f86 0x2b6c2ec817d13be) (w 0x28e4320869d1c02 0x1ec4676412b90f2 0x1594015812b189a 0x2bb426b84d1155e)) (q (w 0x3592015c9df09b2 0x1f6c312855518fe 0x131c32086710f82 0x3474571887908d6) (w 0x1344557869d0056 0x136451c8aed09ae 0x20c4285402b93be 0x1f043ed8e1f08d6)))) (q (q (q (w 0x32d443c86410ce2 0x28e457684d70d3a 0x2abc56d89df09b2 0x238c694412b9fda) (w 0x29441f58445093a 0x109c25a826b14f6 0x15dc5d1802715da 0x277c56b87c10f02)) (q (w 0x2abc56d85570b1e 0xfac2b68ff0887f 0x11ac2de8e1f0892 0xfd46268e710bae) (w 0xeec013843f10f2 0x293c3ed8ba30aee 0x163c56b87c10f02 0x2b6c2ab812b1c02))) (q (q (w 0x109c26884b5155e 0x277c26c8a3915da 0xeaa013c02b1fda 0x2a241678c0506a2) (w 0x380456b87c10fb6 0x174c63f887908d6 0x158c0138d1d15c6 0x135c576802b1fda)) (q (w 0x28e40be8aaf09a2 0x2142013c9df09b2 0xae020854d153a 0x4ae0138ea91915) (w 0x104428854d1145 0x10fe2a6886487eb 0x1b0c2b2898b1561 0x11262b2898a888b))))) (q (q (q (q (w 0x11244a084b70c01 0x28ec361844512de 0x3a1c0c98d0d15ee 0xff40138a2b0256) (w 0xac43244458a16 0x10408681490a9a 0xac55a84448057 0x343457b8a3b0326)) (q (w 0x3592015c12b004e 0x1802222c3f11966 0x26dc117896f0a9a 0x13c41fe84451282) (w 0x2d8c01584a509de 0x9c6868af71476 0x4ac74385650326 0x9c79d8cfe8057))) (q (q (w 0xe041bc8da8845f 0x168c2d2800f1fae 0x294c1ee80310b0e 0x28fc31f8a64888b) (w 0x15344da8b4310ca 0x36a408681490342 0x3d32224c3f50082 0x7e45a180a5095e)) (q (w 0x25042248e7f068e 0xca42b28b63088a 0x8bc015832f0aa6 0x9c0958d0d15ee) (w 0xd5c54a43478a1e 0x18fc3898695138e 0x219416784b9061a 0x4340a4854d136a)))) (q (q (q (w 0x5341a386c3156a 0x2d8c1fa80410a1e 0x8bc015897f1476 0x9c0958d0d15ee) (w 0x117405f8a248293 0x341f88a47068f 0x524252849709e2 0x8bc015832f0aa6)) (q (w 0x4ac6868b6315ee 0x190421f4027804e 0x1faa015c1931d16 0x1852095c7f90a9a) (w 0x284c5f584371ad6 0x22920a4c9731c2a 0x8be02088510a92 0x40042ab83bb0e49))) (q (q (w 0x1f043c08149060a 0x2704020869d0ce2 0x28d4320822f1d9e 0x1594013896d1352) (w 0x3b3c09a8748887f 0xc142ab89dd0c82 0x270421f8fc71352 0x9c4b68a351d9e)) (q (w 0x103c57641358aca 0x11162f68aec887f 0x135c21f897315d6 0x12a621f89728893) (w 0x1e0425bc229146d 0x2f5422a87c10776 0x3b3c11789c1087e 0x11244ee84a9060a))))))) (q (q (q (q (q (q (w 0x28d43208ecf1382 0x9c26e81351352 0x12e657689c0826b 0x9c4e084d90269) (w 0x15940a48fc6826b 0x152621b8c5e8293 0x2e8c1dd8bed08aa 0x277456b87c10f02)) (q (w 0x5241828557188e 0x3b3c4d489c10082 0x9c51a896d026a 0x153601389c109b2) (w 0x136426884d71a39 0x9c4e081350a9a 0x4d60e78c12804f 0xc3435f80ff1855))) (q (q (w 0x18fc31c82c301d2 0x1e5c38d89470ce2 0x5f60be869d0f36 0x1da470081350aa5) (w 0x142c03783fd02fa 0x1584013848b0a1e 0xedc6768bbd0aaa 0x2b6c51c887916aa)) (q (w 0x142c75480270916 0x16f20bec0270916 0x19cc2aa87c1149e 0x35241dc858d1b76) (w 0x1a742858ced07fa 0x1c04361454d8bae 0x153424284910772 0x154c7438cb3026a)))) (q (q (q (w 0x153601389df12fe 0xc43618f1b0721 0x13c41f88e1308ba 0x9c4ef897f0082) (w 0x1c6c4da830c8a9f 0xb0c1a7879b021a 0x12bc2aa86390b7a 0x10345b1854f1b76)) (q (w 0x104287850b07fa 0x17961fa89df004e 0x153c361870116c5 0x17642f284850922) (w 0x9c4bf854d12de 0x64c51d8e8713be 0x73c3d5454d82fa 0x26dc4b785d912de))) (q (q (w 0x277c2a9854d1282 0x5f40c98a3b1d0e 0x37145ca86c282fb 0x16f22a6c9df12fe) (w 0x87c2aa830f157a 0xfdc1f88e130b06 0x1a5c0e78c248c03 0x2d5467685530d22)) (q (w 0x9c245817d1472 0x9c245850b1d52 0x12142eb85e48c67 0x154c013854f026a) (w 0x298c09545e59476 0x291c22e80bf0106 0x15846dd83b907e2 0x10345b185e51282))))) (q (q (q (q (w 0xfd44ef80270a9a 0x18cc2a981cf1d0e 0x18f48018cea8bcb 0x4aa35fc0410a1e) (w 0x124436180a51606 0x20c4a085610d7e 0x25bc1fa845d0a9e 0x258432c8b630836)) (q (w 0x10345f983b907e2 0x18cc4ef8a3b0a9a 0x4ae0be80270bca 0x15320bec9b50e95) (w 0x4ac26c89df0e4e 0x4ac7f980268257 0x153c79d854c8a9f 0x10dc09a412b8256))) (q (q (w 0x131c80d413592e6 0x4d42b08c472002 0x154c57684d109b2 0x123c07f8676826b) (w 0x87c0188205061e 0x251c339858d0b12 0x1a743cd87970e36 0x1f9426e403187b2)) (q (w 0x10442aa80310ed2 0x284c6b283fd086e 0x9c767897307b2 0x270426c8a3515da) (w 0x27742a981cf045e 0xeec25b40318256 0x1f043c08ecf08aa 0x270426c8a3515ae)))) (q (q (q (w 0x1b8a25bc12b045e 0x2ef42478881130a 0x158425b841109a2 0x27744b68031060a) (w 0x9c26c8a35026a 0x4ac76789c115da 0x2bb425b84370fca 0xc144ee8553039e)) (q (w 0x136451a81350062 0x25b401389c11d9e 0x8a46e940278256 0x115418283bb0b1e) (w 0x8bc34e843f12e6 0x9c22489dd146a 0x4ac4e08ecf09b2 0x25ba018c9cb004f))) (q (q (w 0x87c2ec8e1315d2 0x1c6c4fe830f0d06 0x3a1c33887c90f86 0x2d8c1f8817d1682) (w 0x1454020869d0aa2 0x277c293819307ea 0x9c29185250772 0x149c015812b8062)) (q (w 0x28ea015c031004e 0x9c292802b15ee 0x32cc4db402b8062 0x1802117c3f11682) (w 0x12de1f8845507fa 0x158456b87110c6d 0x25bc2ec84b71282 0x2d0431f8e87045e)))))) (q (q (q (q (q (w 0x2d8c1f8812b02fa 0x149c0c983f50082 0x148c29283b913be 0xc451d802b004e) (w 0xfcc4fb8bbc8057 0x149c6598bef0ac2 0xaa018c5230a4a 0xae013852515ee)) (q (w 0x4ae4b9843517d5 0x27040138193909e 0xc121fac02b1d9e 0xfd44ee8fc704d6) (w 0x28d428a896d0aca 0x135c4e884dd1352 0xac01389c11d9e 0x10ec4b98aea84d7))) (q (q (w 0x27041facaed086a 0x12de0158ecf004e 0x9c4e884351875 0x12dc254856315da) (w 0x270476784d704d6 0x131c803426b8056 0x2bb469c8bd712e6 0x9ac76784ad0aa2)) (q (w 0xac01389d11382 0x137634e8a68896f 0x3b3c4e08d57096d 0x356c61d44b78056) (w 0x9a2a6cb3d177a 0x25745d1454f8aa2 0x28d425c8bd70776 0x157c182802b1d9e)))) (q (q (q (w 0xfd44ee854d0aaa 0x270401389d10a9e 0xac76784b704d6 0x136401589c109ae) (w 0x3842013c02b1382 0x169415f82130306 0x10dc20a8d490c2a 0x381c26584c70a16)) (q (w 0x9c2a981ef0082 0xae5768cb50aca 0x22c2135c1c5004d 0x29b2182c0411826) (w 0x7bc0e782311fa2 0x8c64638929004e 0xe3421b83051826 0x162c10f826b0a22))) (q (q (w 0x154c0e7802b07be 0x2bb465a8565004e 0x1fc471e889c8057 0x73c02088b31156) (w 0x2482182c02703de 0x9ac28844b79356 0x32d42a9802b1062 0x23c182402b95da)) (q (w 0x7bc02088a10fe2 0x40444914305804e 0x384225cc91f1082 0x1d622a6c7b104d6) (w 0x1e943ba89cd14a2 0xff420a87770ef6 0x73c11484aa8a9f 0x8c2255c02703de))))) (q (q (q (q (w 0xc1425b84ab1dba 0x9c0f481cf0082 0x8c6013854d071a 0x2d62182cd9d1159) (w 0x7a40e78ea11cf6 0x7147e544ab804e 0x2bb4013823118be 0x14346b2854e8463)) (q (w 0x13240e084cb1bce 0x9c118812f0266 0x154c0158aed0aca 0x122c1358af48057) (w 0x328a015c5530056 0x304a0e0c20d0762 0x154c0e782318bee 0xec655488b684d7))) (q (q (w 0x2a4a03ec06100f9 0x15942138585043e 0x2d2c39589510572 0x251c339858d15ae) (w 0x9ac7e9894d0e5e 0x2bb40f485470382 0x1a740f78d79039e 0x9c2a9802b1626)) (q (w 0x26741c68fe284d7 0x1cac4a880271f5e 0x24142a3851b16ae 0x175c15286890a36) (w 0x27f41b98c130c2e 0x251c339858d0e5a 0x151c1068b570e5e 0x309c65f44b78d3a)))) (q (q (q (w 0x7a40e784b70bee 0x12de013855303de 0x1a743448c291fed 0x132c2ec85e28997) (w 0x132e1b9864b0c9a 0x13d44ff8caf0b79 0x472844f58942 0x56c60485bc8003)) (q (w 0x1d4000807309f2 0x21dc47088e709ea 0x175c1ab8c291196 0x132c1068bcf0d2a) (w 0x3cb42cd85990c7e 0x1b4456b86730ce2 0x293c36d89fd128e 0x2534395872d0e5e))) (q (q (w 0x9ac30d84b71fa6 0x2c5c6bc8aed084e 0xac58a8b130a8e 0x154c0e781e903de) (w 0x136c01380410d3a 0x1ce1c688c88057 0x304a03ac1e10fcd 0x174c576415b888a)) (q (w 0x3472135c027038a 0x154a222c4d11fe6 0x253a135c02b04d6 0x13440e08c69098e) (w 0x2d2c7cc81c19626 0x19c456b858d0c7e 0x383439789470ce6 0x151c6bc815b1fa6))))))))) (q (q (q (q (q (q (q (q (w 0x154c0e781e903de 0x2bb401580270d3a 0x9ac58984db162e 0x16340e08b4a8057) (w 0x1cbc4a3867315ae 0x2c5c34e81df16ae 0x7061068b1309b6 0x9ae02089d51141)) (q (w 0x12de34e8edb1195 0x132e6988ad91111 0x12dc2658c131fa5 0x2d64326864b0876) (w 0x145439689fd0d12 0x1cbc4a3867306e6 0x14ec2a381df16ae 0x1a744e8820d15da))) (q (q (w 0x136c3d789cb1626 0x56c7e9420d8056 0x2c4c0ef820d0382 0x151c4e884db0f5e) (w 0xac4e58aed0a76 0x56e163830a8057 0x7061db848516a9 0x2c745708be3004d)) (q (w 0x2dd4535420d8056 0x2ca4287814d0312 0x7a40f78485095e 0x2b840138553041a) (w 0x23ba25bc02b163a 0xedc6c844cb8a96 0xac58e8ae1041a 0x22841d88838841b)))) (q (q (q (w 0x624086854b11d6 0x73c0f4850f029a 0x9c0208553094a 0x83465083b9163a) (w 0xac58e8ae1096e 0x77c0f187e88057 0x82410a8da6841b 0x131c59d84570156)) (q (w 0x15845988bbd091e 0x2f3475d802712e6 0x2d5a1d8c02b0aa2 0x27441d844b7839e) (w 0x13d601581350763 0x13e601381c91425 0x14364568ac71239 0x246c42083731669))) (q (q (w 0xb0c2868c111206 0x251c338863f0c6e 0x1cb439789e113fa 0x158456a839f0e56) (w 0xac34e84f509f2 0x154c0f781e9039e 0x13d602083b1004e 0x251c33984f91cd1)) (q (w 0x4d4498894d0e5e 0xac34e84f51012 0x9c2a981ef039e 0xe347d241358762) (w 0x212425b872b0e3a 0x154c0f48135126e 0xba209ac3b1004e 0x18dc17e848f071a))))) (q (q (q (q (w 0x9c02086950c6a 0x13d62a984f90ac2 0x3b7414e838d1519 0x251c27a863f0ce2) (w 0xe7c395872f12a2 0x4d427c8c4715aa 0xec42a981cf03de 0xac01380410d3a)) (q (w 0x249c4df8908826b 0x11343208e5b1d42 0x17642c784dc8763 0xdcc73d88431082) (w 0x2c121d8c3b114be 0x1136013802b1062 0x12e42268c110955 0x1040e781e90292))) (q (q (w 0x113609a802b004e 0x9c58880a71ba1 0x12ac10683b08957 0x1ebc28a8543087a) (w 0x248c0ef8c108763 0x1ebc1d8884b1262 0x5240c98d391b62 0x11345e6855309b6)) (q (w 0xec609a802b0082 0x1a242eb814915d5 0x26fc396892f13fa 0x3a8c4038373096e) (w 0x1a740f481ef1092 0x242c09a802b004e 0xec449489370082 0x12ae1c688c6889b)))) (q (q (q (w 0x24bc42485d91716 0x11342a981931b62 0xec448589371252 0x115a0c9c02b004e) (w 0xcb4041872b1c2e 0x22b434e822914c6 0x24742ab85490082 0x73c49689251006)) (q (w 0xec6013855303de 0x191439e8087041d 0x247c2cc859b14ee 0x210446988850ffe) (w 0x19c456b8f2d0ce6 0xe7c396872f128e 0x246a043c69d15aa 0x29ca043c0871822))) (q (q (w 0x15dc08182c70b22 0x155c6fb829d0616 0x201c4908edd0002 0x24a449988291092) (w 0x22c444a88db122e 0x25444f087810da2 0xe7c395872f010e 0x109c62383b115aa)) (q (w 0x73c0f481ef0292 0x27442a984db15da 0xac01380410d3a 0x202a000c193026a) (w 0x78c412407580ea 0x8341cf40879006 0x96414f89510e56 0xfd421d8ad50ba2)))))) (q (q (q (q (q (w 0x7242a9888b0f5e 0x2bb422d8083014e 0xac26d869d087e 0x36b43f44135804e) (w 0x20a4ce5b1012 0x84c3794001826a 0x131c0e18456826b 0x154c013850b0a22)) (q (w 0x40158ea915c2 0xae1c6810c8003 0x9c0208001007e 0x4341c680268327) (w 0x64a0e1c03f0082 0x7b427884a517ea 0x2b8400080270aa6 0x383c10540018326))) (q (q (w 0x72422e41938ac2 0xfd626b80008763 0xfc01380410056 0x39ec7508686889b) (w 0x82c09a44579262 0x61e0c38c78826b 0x20e225bc4cb11fd 0x3afa265c83b0a96)) (q (w 0x162475f44dd9bb2 0x228440c8e4d043e 0xe34086854b055a 0x7bc59483f707e2) (w 0x4013804103da 0x390439644f587ea 0x77c5ad8b571656 0x427587af07ee)))) (q (q (q (w 0x132c28a8b27096e 0x13e61fa844d0a52 0x30c064828b0101 0x23ec2a588ea8103) (w 0x13e426e88ea8a8f 0x22dc1b98a9d13ce 0x14a42a581110996 0x154c08687af04d6)) (q (w 0x10425b838d09d6 0x113400083b3004e 0x275c27a83f512be 0x2b62135c44d09ea) (w 0x72454d44dd86e6 0x41f883b089eb 0x381a1d8c02704d6 0x9c02083cf1c1e))) (q (q (w 0x12e227cc26b0002 0x37a470944b995ae 0xe7c39589510106 0x2b5429487af041a) (w 0x60c248850f0062 0x13e422a841b0326 0xf3c22e80a71682 0x113434e826b0002)) (q (w 0x13ac0004031804e 0x149c11740318062 0x9ac22680010aa6 0x401a117c3b107ea) (w 0xfc46828b410a0a 0xfd41358001076a 0x154a018c44d0062 0x149c01844f98762))))) (q (q (q (q (w 0x115a018c44d09f2 0x27f44a385870972 0x2964396872f043e 0x83456a8149073e) (w 0x2d0404180a70aca 0x1a741fb83f108ba 0x9ac2268001004e 0x14a428a8031045e)) (q (w 0x128c2554149889a 0x22c449988490222 0x9c020814911fa 0x1134294803107ea) (w 0x5261d885530f5e 0xfd4135832f0899 0x522018c031045e 0x6000803109d6))) (q (q (w 0xc600084d91639 0x44433d86d101e9 0x22dc593872b0e5e 0x232c43b88a11032) (w 0x109c209839d11c6 0x2bdc1b9854b055a 0x132c59484b7021a 0x7142a884d90a22)) (q (w 0x4020869d071a 0x7bc0f681e9039e 0x2282018c031004e 0x3d602088a30a96) (w 0x52640c854b1035 0x10401f84d90055 0x4022015c001004e 0xc40158551038a)))) (q (q (q (w 0x3b1a018c001004e 0x2924180860d0b1a 0xae40c487311aee 0xd5c59585110736) (w 0x2bdc2eb85f7086e 0x2ebc7ab8b1d1652 0x73c34e855109b2 0x401381ef03d2)) (q (w 0xbf4502403f8062 0x37140c481931aee 0x13d420f87272012 0x154426c8f570386) (w 0x7a40008031007e 0x16846654031804e 0x44425188b6807f 0x3d4020810d0a96))) (q (q (w 0x132c0a48547071a 0x7b40f4800109b2 0x338a013c031004e 0x18542e6861104a2) (w 0x230c26e88c88083 0x1d7207ac8351182 0x3b142d08585048e 0x9c39384ee8293)) (q (w 0x42a884e309b2 0x154a013c02b0062 0x9c018c4e915c2 0x1dda000c02b0002) (w 0x702013c181030a 0xf7454c402b95c2 0x6162f58bc48303 0x1d20e1c3a70f1d))))))) (q (q (q (q (q (q (w 0x77c41a4075841a 0x1a84498420d902a 0x32c4486422f8d4e 0x2432135c92b11de) (w 0x1a941cd43019fc2 0x1c743b8872b04d6 0x1f9a135c33f0e46 0x30b2197c82508ca)) (q (w 0x7543f443b18002 0x59c27f43f583b6 0x27f47a2441f8002 0x3334395872d1386) (w 0x1a946d88f0504d6 0x23bc47084d706be 0x9ae000851511ce 0x36c440c81df1071))) (q (q (w 0x20f2226c4db09ae 0x20f222bc81d03be 0x210a251c85b03aa 0x76440544ab83aa) (w 0x5741b489c4896f 0x259c42444b98002 0x100425c44cb8002 0x32c419b8ad889eb)) (q (w 0x1e643b887cf0b82 0x1a8c770898f12aa 0x305219bc0010bb2 0x150a27cc0011e02) (w 0x32542af843b167a 0x13e60ae84f88a8f 0x297c395863f182d 0x43528369199a)))) (q (q (q (w 0x1a7c39a8ccc8a93 0x15360008f868a97 0x32a22a7c9e91755 0x1c1415145878002) (w 0x153a2f1c0010452 0x153e395872d0e3a 0x18542d685ef1659 0x10ec57545e58c2e)) (q (w 0xcde20083368c03 0x13e2319c0010d91 0x42a744f986d2 0x896112830e8a9f) (w 0x24944228fa709e9 0x113413546458662 0x15740ae854e84d7 0x1634152835f0996))) (q (q (w 0x1a9428a8b5b07ae 0x17647ec444d8a8e 0xabc3c289bd0a9e 0x1454226864506be) (w 0x151c13584d90d4a 0x20f40ef854c84d7 0x3a6c26d826b103a 0x135c26c8aea84d7)) (q (w 0x77c0ae8548889b 0x368a2a4c825108a 0x1a942a7c001055e 0x12da2a4c4db0a92) (w 0x11342a444b783aa 0x20f40ef854a889b 0x150c21d844d103a 0x1a9426d84ad0a2a))))) (q (q (q (q (w 0x9ae74d800104d6 0x2b32226c4010ed1 0x1cac3978c17128e 0x28bc35481df0736) (w 0xc04425890d0a2a 0x3a6c49b882b0002 0x9ae13584d909b6 0x152642b81db0fed)) (q (w 0x242a2a5c6a911d9 0x44aa46458d52 0x1a0e2f58aea8cf7 0x9aa34ec2af0731) (w 0x43ec426b9d7a 0x1a9435489368d7f 0x28841528c008d87 0x2da443346c98002))) (q (q (w 0x270c47688491252 0x14541cf872b1802 0x30047af46d18002 0x1b0c51082a50d7e) (w 0x83436446e38002 0x77c40646c9918e 0x1b8c2c684b70996 0x1b24361838d16b6)) (q (w 0x9ac25684db0a86 0x2ef42aa844c8997 0x18cc3e7846b149e 0x20d4461837301ea) (w 0x1b0c45b88c11192 0x39ec15786d081eb 0x1136361838d0762 0x473d8f891ebd)))) (q (q (q (w 0x9ac22680f48c67 0x20b2226c4cb0a2a 0xe34364c80d03be 0x12dc36446d1896e) (w 0x3d4368844c8d93 0x3d628a826b0996 0x3d2226c6ff11dd 0x2bb207ac4d109b6)) (q (w 0x2e3434f44cb8c02 0x1b8e41a86d18002 0x232437184db0419 0xe6a135c6c304d6) (w 0x1b0c34f87350c66 0x3d42a384cb0002 0x75442540f59cca 0x151e26d86c88997))) (q (q (w 0x3d613580f5071a 0x20f448686c30da1 0x136c40e426b81ea 0x3d441e826b03be) (w 0x9ae352890c81eb 0x18ce41c8c4910ad 0x10044218c4910c1 0x18ce00084fd0c66)) (q (w 0x1fc2371c09d0bc5 0x3d2379c7ff0452 0x32cc1dc40f589b2 0x1c1229bc5370a76) (w 0x3a6c07a46ff8002 0x1c161618ac681eb 0x2a12388c25906a9 0x22b443188250212)))))) (q (q (q (q (q (w 0x3b5442f47138002 0xa94773471d8452 0x10ec51085d10e47 0x8a44564731886a) (w 0x1b8c4314749923a 0x37aa371c91d115a 0x184438185550b1a 0x10d421d87310b96)) (q (w 0x1d2e00087de8e63 0x1e0600089eb1509 0x300207acebd01e9 0x7843f547858002) (w 0x8a458c478f905a 0x1eb60008b4e8f57 0x23b21fac3f50f1d 0x40dc478f959e))) (q (q (w 0x6f600081bc8373 0x6ea25ec0010979 0x40df41bb8002 0x14060008500837f) (w 0x13f227fc00109fd 0x426144fd8002 0x131600084c48987 0x140a25fc001097d)) (q (w 0x422845038002 0x1ebe0008a4488a3 0x250a399c0010e65 0x45a647b18002) (w 0x1f260008b6a8f87 0x2e423ecc001171d 0x44ad47db8002 0x1f9600088828fbf)))) (q (q (q (w 0x2e0234fc0010d3d 0x44c7481b8002 0x1f8600087e0909f 0x2e2243cc00113e1) (w 0x460748818002 0x21d600088749107 0x94a45cc0011565 0x412442538002)) (q (w 0x25060008cd88493 0x25a24a1c0011b2d 0x43ee494d8002 0x25560008ec28fbb) (w 0x2e1a3e8c0010fa1 0x4770495b8002 0x257e00089e492bb 0x3dca4b4c0011f15))) (q (q (w 0x4713496d8002 0x25e600089f492df 0x1baa4c5c0011b11 0x477846eb8002) (w 0x26a60008f1e931f 0x3c924d5c0011f11 0x47c749b78002 0x27060008e6e937f)) (q (w 0x19724e2c00114cd 0x47e2465d8002 0x27760008fc093ab 0x1b9a4b3c00112cd) (w 0x45cf46e78002 0x279600089ee93bf 0x2a124f3c00116fd 0x455249e98002))))) (q (q (q (q (w 0x2ff43b8884e8003 0x10dc61849eb8d4a 0x2e724f7c615173a 0x27924f8c43b17a6) (w 0x1a9449a49e58216 0x93458449f59496 0x168479386171d6a 0x27de2fd85ed0ac2)) (q (w 0x22cc49181110f0d 0x1a9447f882b1c72 0x1b243528fee8f0f 0x3ec1c780690356) (w 0x1d143c3838b05ca 0x3a7468982890516 0x13a467a84ed09b2 0x1d9426140698ac2))) (q (q (w 0x1a416e87868e8b 0x13a467a84ed09b2 0x16342d68ae3176e 0x18545e986110ac2) (w 0x18e431a8af713ee 0x1a627684e909b2 0x5f6769817d10a1 0x12f23c3c6a511fd)) (q (w 0x1f3671c89230f9a 0x2edc2c687870d4a 0x13a426c85611b92 0x2d2443449f78aaa) (w 0x154c0a681cf038a 0x16f4200826b0a22 0x1d9c3b189830f32 0x22cc4778111097e)))) (q (q (q (w 0x27fe352892b1056 0x116c2a980bf14b9 0x185c75a878713fe 0x157c2eb85fb086e) (w 0x27dc5e985a11e4e 0x13b426c855515ee 0x1a423584e919ea 0x25fc1ee820493ef)) (q (w 0x168401f85850b06 0x13647a0403f89b2 0x8ee18b823a93ff 0xafc16f81ef0721) (w 0xe340fc4a21910e 0xba407d81ab146b 0x288410d82890576 0x2c4027803a9443))) (q (q (w 0xb741c783191a26 0x16b4104823b1442 0x352428484150c2a 0x33d427684370872) (w 0x13644ff83e101da 0xee57b855309d2 0x304145819f00f9 0x26b2027c6150882)) (q (w 0x1a94434407d8626 0x1d9c4c181b90163 0xb74086817d097e 0x1f433e85ad110e) (w 0xd3c0e2804f0bf6 0x31fc01d8511029a 0x13b42a98af7039e 0xfc23584e919ea)))))))) (q (q (q (q (q (q (w 0x2694034863701da 0x22ca01dc4d913ee 0x1a94415403f8d4a 0x1a63528922809f) (w 0x22ca03ec51b0971 0x130c07f8111063e 0xeec2df87970ec2 0x162413085550c5e)) (q (w 0x232444d82470b0a 0x1a943c3892b1056 0x19e432a84ed09b2 0x175c2748cf50c2e) (w 0x67e01d86750c22 0xbcc01e80d114e5 0x50c0a0830d0b7e 0x1b5438d8799072e))) (q (q (w 0x130c3b387630e6a 0xeec01f81e30222 0x16241c588090aaa 0x8f412382bd0b0a) (w 0x2464495882b1136 0xa94352878711ba 0x18442eb819f0c2e 0x19d432a84ed09b2)) (q (w 0x29042748cf50076 0xf601d867515ee 0x44411489f90985 0x3fbc1c788b281a3) (w 0x202404781e301a2 0x226c4778e39057a 0x1a943c380691056 0x18442fd8d05054a)))) (q (q (q (w 0x136457b86171a92 0x336c25e419f89da 0x9fc3b0814d0602 0x232414f8a2f0e06) (w 0x28a211dc92b1f92 0x23bc71c8869013a 0x33d401e819e8633 0xec33a865509d2)) (q (w 0xee01d86751b92 0xf64d286551f41 0x67e1e1874d08a1 0x2efa1f0c6a511dd) (w 0x138c01d44158bde 0xe2c01f403b93ea 0xa9403480d10476 0x338c04785d10d4a))) (q (q (w 0x1a9403483c31012 0xfc11487308477 0x276c01e838f0ac2 0x212c0ef83190476) (w 0x34142d683e10d4a 0x2f4c03483d70c22 0x2bdc6d8804f0876 0x138c27484ed1a72)) (q (w 0x136401d89f50f0e 0x1a64f684c4807f 0xfe01d8f6b007d 0x8ee4208369117d) (w 0xee01d8d81007d 0x6f218ccf0b0ff1 0x373c42344b9811a 0x17ee49e81ba8a13))))) (q (q (q (q (w 0x6ea33cc1511c12 0xd040de46d582a2 0x2c008813a8683 0x127406d87388e63) (w 0x1d3624686768e73 0xa365e9828d16bd 0x6e23cbc735073d 0x33e0808141019e)) (q (w 0x1ae410783590731 0x884113825b04be 0x1cd438482a1053e 0x26b6362884e9137) (w 0x13ac4e849f7837e 0x28862758db093f3 0x28e640281e1108e 0x28ee34f87350ab9))) (q (q (w 0x21941c6854f1189 0x1a946e7884703aa 0x153e51c89f9126a 0x1844152858d1e19) (w 0x24cc5b1843b0c2a 0x24d4352837309da 0x24b46e7884713f2 0x206a2a7ca390a9e)) (q (w 0x19ec7ba4a3993fa 0x29062a78b98947f 0xa941578f691259 0x78c40281d910ca) (w 0x2312522ca41104e 0x19ec395855d071a 0x290441381d910ca 0x1f1449a4a518d4a)))) (q (q (q (w 0x77c42381cf14a2 0x29065228a41104e 0x2522c2611101 0x24cc52080018d52) (w 0x3ba2528c4ad09c6 0x26ec7714a5986e6 0xfc45a04a5f8dc2 0x24ee158893a94c7)) (q (w 0x140a0c4c1890a21 0x19043384a658ed6 0x29a623987ac94cf 0xedc66085a51ff9) (w 0x3c4c4d94a6b8766 0x29de239850294db 0x24a253dca4b10cd 0x31145a44a858aae))) (q (q (w 0x13b441581d90216 0x37242b28cca9527 0x13647f78a998b42 0x20c5144a9d89da) (w 0x2a9622a845b0776 0x1d8c22e89631a65 0x2ddc60185570106 0x3524135858d1422)) (q (w 0x2a9420787271256 0x7a4434810b153a 0x18147b78c0d039e 0x13643c3803f0c36) (w 0x1b0c57b84ed009e 0x54c5494a9d9126 0xfc552872704d6 0x77c44984d90f0e)))))) (q (q (q (q (q (w 0x13b40278a9d1096 0xc040394a938d86 0x1c9c54980b1153a 0xbd453940738d86) (w 0x18943158223020a 0x1ed42bb85c31806 0xf1c4b187990ec2 0x140c697876f0eda)) (q (w 0x2844239855700e6 0x24ac6a4826b0b1a 0xfc1fe840f0e4e 0x13c26c87870c0a) (w 0x23743618af709da 0x199a027c8931232 0x297415f867d0432 0x2e742d0828d16be))) (q (q (w 0x186c2a88b1f009e 0x1b0c27484d9007e 0x13e54980b11126 0x13c2a9843513e1) (w 0x1b0c57b84e909b2 0x172c495404f9126 0x158c2c687cd0aae 0x2f4c30884731246)) (q (w 0x186c570843b04d6 0x13643c384e9007e 0x13c44986c315ee 0xa2c06082be80e7) (w 0x184430a84410b5a 0x224c3618af70aa6 0x301c6b9826a8183 0x3042eb85ed1256)))) (q (q (q (w 0x1e1c01f861b1246 0x1cc02783e109b2 0x2a6444986c315ee 0x1364449803f0c36) (w 0x17a2039c04f0d86 0x9dc02b80c19d72 0x2aec63585bd0b86 0x1e243c187510eca)) (q (w 0x1f342ba819f08ee 0x24ac2ab86110b1a 0x22642138605007e 0x248c1fe83e111ba) (w 0x1cc21b8bd31c72 0x13643c3889315ee 0x1020cfc04f0d86 0x2fa40a980b1163e))) (q (q (w 0x158c0cf8ca104d6 0x10dc69c8bd31246 0x13c1f0807307fa 0xfc30d8a9d1096) (w 0x2bdc26c878709d2 0xfe35288930d86 0x116c06280651d29 0x274461183b88083)) (q (w 0x3bdc26884d71ffa 0x231a027c03f09b2 0x1aa449940738d52 0x67e355892c8163) (w 0x2ed2135c46917d9 0x9de0ab83b917a6 0x185c2fb85ab1865 0xa2e6ac861516be))))) (q (q (q (w 0x7e2180c4e91ded 0x154c1f8845d0392 0xf86275803f0a4e 0x4052234c6a91251) (w 0x3ec545807306fe 0xafc0568219001a 0x154604182a5007e 0x11a2333c6a91d11)) (q (w 0x13ac1f08af30aa2 0x117452384e90a4e 0xfc45a085d7076a 0x17e403f841b07fa) (w 0xc0401f83f70c22 0xfc418084551afe 0x7140fc43e1807e 0x1a542a98b630342))) (q (q (w 0x12946f3803f095e 0xfc1f089fb0772 0x3d4431b41c5881a 0x6245ed8193070a) (w 0x3e640d085fd03f2 0x154c67386511eae 0x14446e284ef0772 0x3bdc276852709c6)) (w 0x71401f83e1009e 0x327 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102985855008),(1,5821333838919515698717910599196686),(4,14794586003383372562438),(7,98967590600839),(9,98967590600871),(10,626446022704158281875865084041),(11,657604719695413264),(19,8855279415932480438384),(20,14362820694),(21,8966171582546465898696),(24,16711901344),(25,127008760782983),(27,113809588076679),(29,136905371951218),(30,616567590146571189319584022696),(31,2064513),(32,71636492556932600411832456),(37,455612715245090992391564951686),(39,14429585537),(49,8892398125847945208020),(52,1292580927314640918),(54,1094495120404078731),(57,136351925149754),(58,85772108693537),(60,1139531116342124698),(62,4612095886679368613917),(63,111611974123661),(64,61661120461090940959932552),(67,1080947483117223969),(88,136355683246194),(89,1540294300586926150),(96,20605305834435705607050464214988701702),(103,10552798635651793887251),(104,31133049903827740417794062),(120,1099011914909573335),(121,990912328102273181),(122,1094496220117393614),(134,117660227911766),(147,126458200121478),(149,8634116679520659103951),(154,9298240006262598221958),(158,963870386017198219),(164,1121528813870399670),(171,136905372827849),(173,1396179110094872614),(180,122407096840672632358789126),(181,9335110971468507898056),(183,1825580289944514897476308764278790),(190,963870386419859479),(192,8671010166567827783815),(194,76473450479738995181469900),(195,1058466873409265803),(196,990912328102273183),(200,981886983952629915),(201,1080984320984875137),(203,981886983952621703),(207,133057014145138),(219,14765203601),(220,1288047087694594070),(221,1288047087694594062),(222,1288047087694561294),(223,1288046537603203086),(224,8966171583096624423118),(225,32040297801453765893636102),(226,986402131471892609),(232,8855148809893817745441),(238,517282369375258677201055587897399556145186),(253,80273610948643),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(262,837755302798901281),(263,14905419600110310195234),(264,92918531571846),(265,95117554827398),(266,99515601338502),(270,194621209362531),(274,1396172513025007638),(279,138554572284025),(280,1139543210634190880),(284,100066833784966),(285,8486340029207381065789),(288,7302553858654636807934968194465862),(292,4722884455657577693222),(297,4722780864068108902429),(298,16108036281),(306,10994736881380184383498),(308,238047958810662),(309,76473192207304815959204044),(310,102266125508746),(311,128654404575370),(315,75264524664632913168072911),(319,3947873480190300733454),(325,76473745654661373983580336),(326,136905372786861),(327,5111711970866114490478215791067284),(341,1657391190910009385),(346,1441222252254461969),(362,11289668611578937106450),(363,11289920813158069854226),(364,11289920815357093109778),(369,1099011913835569335),(372,837769598330101906),(373,1089973376620331187),(374,1089971177462849682),(375,1089973376486105234),(383,134702188298408),(384,16107774081),(385,1135043461982617785),(386,1080977172481572918),(394,9187582057624823603383),(396,963857191340261391),(403,9187577560622870315190),(404,1139547061408719021),(405,9335174031210683621558),(406,175930450640913),(407,1080947483116953624),(411,37783101309053563839307835),(416,1771076599854733115406),(419,7637843856559558606982),(420,65894353330339971014918343),(421,9335147000265996673211),(422,86871082917903),(425,100616858067082),(433,11585118260682304167978),(434,960671695881713977011655163933),(442,2515266397298923014271456770277404),(449,3948013091777675517969),(451,139104395698349),(458,16979845277),(469,129207784546474),(472,8590426144),(484,12027664488512367419398),(485,12027736550504451858438),(488,113812943519879),(491,16175046832),(496,113812943536257),(497,9298212923638247186507),(499,1062978719843827884),(506,86871888756769),(511,2028466291749516073564784185065478),(514,12765628834200420605963),(515,12175256455500821782538),(516,262471398731836522570574807046),(517,12175328519691929477130),(522,132506923385005),(527,12765561280206010277919),(543,129207046365387),(546,9335169523211935867080),(548,1117025214511374543),(550,1135020366264647741),(551,16980582433),(552,1504245711217672206),(555,981870490875019297),(556,113813011087375),(564,136355146375274),(572,12470404365078758055954),(573,12470512451469814947858),(574,1360130521396756497),(577,8929291605748087439565),(580,76171477315281166639202503),(588,11585690271164783878194),(593,981871590655082529),(596,129208120172751),(597,1053928081825472543),(601,1103480874954039442),(603,85772107784223),(604,10551893412126692392977),(606,188022327492678),(607,188022327492630),(608,1049465171377447046),(609,188022327394326),(610,1540278906820018198),(613,1134992876326101023),(617,16711868620),(622,14020088508102268911645),(623,14430077081),(627,16711778457),(631,8929215044004330766538),(634,309517351981630540618521722909),(635,16711409821),(636,73446966471072129072193565),(638,1558296054712647754),(639,1558296054712647706),(640,1558296054712582170),(641,1558295504352788506),(644,1089955232194904092),(646,11438062316066542846002),(654,113260302041103),(655,576504185160458262),(667,9298244509318174711965),(672,139103053611165),(674,856757874586225719177164103711),(675,118208104464417),(676,927828394321231905),(677,136353267327054),(678,8389091360),(679,1089992616127119393),(684,194620672491619),(685,194621209395299),(686,175930249535536),(688,15705358563),(689,16242229475),(690,16242262243),(704,8523418197380820164758),(707,68723436552224),(715,13356375013869389955087),(718,2271889873848535090615370251567138),(719,13282196226605859799080),(728,1540278906819895327),(729,8892393622246237094026),(745,129207314784410),(750,5801279234161443803774831741747232),(752,1094503917571178700),(753,576517380843585550),(754,75264524660099074420359198),(755,14905473674646081077292),(756,13429788193594314162220),(762,1058472916629209118),(765,1445673074652561422),(768,9150670554528803823816),(788,1878064824006098994),(792,9298244509316563935374),(793,7018293141067373108565363972071506),(797,1338782651207984607975840436797446),(802,136354072633434),(804,282270278373146871828672757766),(807,921139219441970303187357696050),(813,8634058125027780444298),(814,1549697656571709014030),(817,9335169527061367193780),(818,626472622208523650349258932396),(819,1116991675178483841),(827,1040449725517127830),(828,316930483483928229463072055310),(829,3383424),(833,9335169526511544615112),(837,9187577560622870315189),(846,175930451304508),(847,3539072),(854,14351864145614343323654),(855,120410415939723),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442300355490579888528234397714),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,70372771102752),(864,1094502817254269082),(866,3514655),(867,3547451),(868,86871888822305),(869,2269453),(870,1139547611231568050),(872,70377133047837),(873,3514649),(874,10551803340134145040398),(877,3416349),(878,3383583),(879,76472306623941944652587035),(881,594280738806936855076787576874),(882,819743103380324406),(883,188030850195478),(884,981871590654828571),(885,576493739732811793),(886,3187043),(887,3186987),(888,990912328437547147),(889,1035927979517337616),(890,1630362445917470779),(891,14647165200672710262850),(894,3285347),(895,2482304),(896,120410416455815),(898,170436315635767),(900,3547439),(901,3186995),(904,846779546229489707),(905,708174244735740890134583304224),(906,2029367051181713702926),(909,3547447),(910,8486213926214093299735),(911,13208332681419566997559),(912,136905372278929),(913,166038135463974),(914,1612345298024710199),(915,136903896195275),(916,80273610948675),(920,963857191877664907),(921,4722582673246025596942),(922,3547457),(923,8855274911783164182555),(924,16617236416925606785221221818539524102),(925,3318099),(926,14942313105852063088706),(927,80273610948709),(928,15052993570294320398402),(930,235851083202582),(932,1080990366620844071),(933,3440768),(934,8523382168583599734931),(935,3481935),(936,3514703),(938,1085496717980573866),(940,1035908187906162790),(942,136905372336297),(944,3449175),(946,3514711),(948,13356005721448725102666),(949,3416411),(952,3514715),(954,1089951383434608754),(955,1080944184179867760),(956,702641815480746012),(957,1116972981198831736),(960,2914833282518483197974),(962,8120565792),(967,9298276038911934242894),(969,8929210537655118545042),(970,3449191),(971,238052857741344),(972,3481963),(976,15089999657227509891106),(978,1053922586415644778),(980,3088753),(981,127248408208586823216980023),(982,576511335945879578),(983,576478346570022926),(984,68722698223645),(985,3416435),(986,3449203),(991,10551929453568162258970),(993,8389599347),(994,16979853469),(995,1090000867430719627),(996,10551803340134145040406),(997,576508585757302815),(1000,563016481593065532),(1001,316940156329556390618482655263),(1004,70372435574806),(1005,576508584750628889),(1006,576529479565672540),(1007,8590925940),(1008,3473536),(1009,4722884453457749270607),(1010,68727597858920),(1015,1139539913106628796),(1032,120410953302163),(1037,3408000),(1048,76171477306278366437531848),(1063,3506304),(1078,819735405792378934),(1080,837749804301860922),(1082,7708172398800220013494626989596701),(1084,38690090862199362336251929),(1086,963869287847886934),(1087,539769060099315557196938428422),(1088,576493191252230170),(1089,576478346570055702),(1091,98968060395688),(1093,13758627997),(1095,761889),(1099,1441222253462421533),(1101,71947061667895796344796043814839140366),(1116,68723436568618),(1180,196819561537603),(1181,1360149212691685393),(1182,2629919),(1183,247724370334760974),(1184,576524531696156754),(1185,576493191117930525),(1186,86441553801713007995387935),(1187,3449209),(1188,3088705),(1189,4722911482203211169824),(1190,66528239034471),(1191,1094503917638443206),(1192,3383599),(1193,13872528070710125273191),(1194,86446239585456102966550542),(1195,10551947481162623221791),(1196,13893189647),(1197,576493741612089370),(1198,28455182449),(1199,576519580202524722),(1200,9335151511563212128460),(1201,3481959),(1202,14698152093),(1203,8590925928),(1204,68727060520992),(1205,1855553423341944936),(1206,4722884455657577725994),(1207,70371965747238),(1208,13893189703),(1209,127008023109834),(1210,9150666051479267770566),(1211,16174678125),(1212,576517380843634702),(1213,954876934080757899),(1214,8634067138824709456011),(1215,120960977592459),(1216,129206509478030),(1217,3547423),(1218,118211392708743),(1219,1360143716006101034),(1220,927841589400092687),(1221,576493741612023834),(1222,21475762208),(1223,70370824732689),(1224,10552181672741024563231),(1225,1080949679992578107),(1226,13892698183),(1227,113812742332561),(1228,13892116495),(1229,10551947470165694996494),(1230,1360145915297792014),(1231,166033839439910),(1232,1094477525801844870),(1233,92487031332919954129707026),(1234,9003105606939157643476),(1235,16711393425),(1236,562999985160060959),(1237,8121098272),(1238,2351232),(1239,1058472920723611849),(1240,38687840102695747849551898),(1241,139104396075240),(1242,711652309847171095),(1243,7583793184),(1244,1139545409590984885),(1245,3449143),(1246,563009333223710768),(1247,4722884429816101527578),(1248,76171477310785264599171193),(1249,3383643),(1250,70376865276007),(1251,3416379),(1252,2580767),(1253,14832853207),(1254,1134987379708313724),(1255,16979853465),(1256,16980353224),(1257,1139531116141191322),(1258,5801363422547628973613459480379424),(1259,16980336800),(1260,3481903),(1261,1121528812594897041),(1262,86446239720610821031845910),(1263,8590196753),(1264,3383607),(1265,176480207183988),(1266,3210048738393644548121),(1267,4722776342873476685846),(1268,1288072926284996630),(1269,4612167953620597465117),(1270,2810143),(1271,596757829582484924594896044208),(1273,2547999),(1274,1121529364296507506),(1275,576477796478664718),(1276,16980353177),(1277,139103053766856),(1278,3416445),(1279,136904634491087),(1280,100066228912182),(1281,170427993702441),(1282,1139547611231699122),(1283,1094504467595583658),(1284,4722636725238116909070),(1285,2842967),(1286,1134993976173994014),(1287,136350046101534),(1289,127008023109774),(1290,118211393167502),(1291,136353804197974),(1292,2914887322415409610766),(1293,9187528005075795230806),(1294,139104395829424),(1295,8892371088853662244999),(1296,14832345241),(1297,1414189110893436978),(1298,932353985121222790),(1299,954876933879414944),(1300,3210048738393644539918),(1301,990912328639307915),(1302,8486484121853924925523),(1303,138548934582331),(1304,1035930179346415677),(1305,1089973374874959933),(1306,842261651474546832),(1307,13208413754460270542886),(1308,3121280),(1309,70377133269040),(1310,8633787858466026315806),(1311,8590426160),(1312,16241279009),(1313,16174620839),(1314,576519580135342106),(1315,16174882992),(1316,3481969),(1317,16980582641),(1318,1139539913106604205),(1319,3383659),(1320,139104463003762),(1321,127007485706375),(1322,16174678121),(1323,13624737952),(1324,11806492736653476757533),(1325,118211392684167),(1326,101716705247376),(1327,1292580925502439455),(1328,1035947773277192231),(1329,129207314800841),(1330,1878051077896093722),(1331,1693423837025083507),(1332,4722884447410435317786),(1333,9335169526511544410281),(1334,9335137998014074421417),(1335,2028404386284037923462673126735878),(1336,2028404384168011861222355525255174),(1337,264949393987766173110248816646),(1338,8892294512816187121750),(1339,12765664862997775466522),(1340,9298275992726473170974),(1341,1139543207480066078),(1342,1360145915297710094),(1343,16175136877),(1344,1085496717980688557),(1345,4722636725238385344526),(1346,9150638968851158327395),(1347,113813010768017),(1348,13651153631026661179442),(1349,3984978645767281836046),(1350,1117021362931564587),(1351,990912328639144095),(1352,10551929466762301792281),(1354,11585073225236054728730),(1355,129207784136843),(1357,129207314800782),(1359,1693423836756582503),(1360,1139543212648317098),(1361,139104060407925),(1363,1139543212648267957),(1365,13651108582383788974135),(1366,1139531116342493384),(1370,990912328639144083),(1371,139104060407989),(1372,3984978645767349035034),(1373,3416427),(1375,127007486189710),(1377,1089970077414260850),(1378,132506990731465),(1380,16175136817),(1381,98967590625448),(1384,1058466323049865370),(1385,1139547609218121885),(1386,16107307057),(1388,14020088508102268911676),(1390,118211393192086),(1391,837768498281513018),(1392,14832853192),(1393,129207314825421),(1394,118211594215559),(1395,14832730312),(1397,1117025214578606280),(1398,1761484),(1399,851282596235452572),(1400,968389382498336903),(1401,14765252765),(1402,120410617741466),(1403,2040012),(1404,14698127505),(1405,16174129201),(1406,136351858401432),(1407,120410617782426),(1408,1094498968963309715),(1411,986402131606552718),(1413,1914089222441615402),(1414,968389382498762887),(1415,233649442471950),(1421,74962034874235885305725080),(1423,14765252753),(1424,139104060407869),(1425,16980476117),(1426,120960977641674),(1430,810742502202261534),(1431,76473745663672971553325268),(1433,1053941280395296874),(1435,9298276039463032791218),(1436,117661570228358),(1438,133605831188693),(1439,1094498968963555482),(1440,129207314800838),(1442,118211594494102),(1443,6973675491067398676618),(1444,10551929440923711389721),(1448,4722848418613416312911),(1449,2028466290842674116885172300431366),(1450,8634067138824709456076),(1451,175930249314333),(1453,1135039612953886941),(1454,8523328107792261324935),(1455,136905372786864),(1456,2028466291749516060052333485178886),(1457,1671321),(1458,16174096433),(1459,1693529397925978144),(1462,932353985725317264),(1463,1139539913509396685),(1464,1139539913509298381),(1465,1099011914909311159),(1467,34759975013172765759053838),(1468,932325396946477086),(1469,1085494518957400233),(1470,9335169526511208865992),(1473,15200693646216236204092),(1474,120410415964299),(1481,5940563244597837381766),(1482,13893189767),(1483,2454431560583041301546289728946210),(1484,1802273),(1485,1950088878576943126),(1486,1035945575932575944),(1488,1441220604195110944),(1489,13208413754460270772294),(1490,1121523315976364201),(1491,1121529913046130869),(1492,73450914556265487358607560),(1494,1040455772629557383),(1495,1139547611231781084),(1496,129758144356491),(1497,11585037213481465954335),(1498,1058472370632253645),(1499,8671005660219757420744),(1500,76473745663680668939780263),(1501,1121529911972389045),(1502,9298276039463033012434),(1504,1058466323049701515),(1505,1396163716932059167),(1506,8707921672962785788108),(1507,1139539912234213546),(1508,8671005662968670707912),(1509,139104530301141),(1510,1745056),(1511,139104597409992),(1512,103915862712458),(1513,136905372827879),(1514,1693419988130340967),(1515,113813212414112),(1516,8707921672962383143112),(1518,11585118260681968443421),(1519,1414162721943052317),(1520,1035948325181448397),(1522,86441553801710807428620317),(1523,133605831123122),(1525,8634116677871190270156),(1526,1053962173465329862),(1527,1135039612953886924),(1528,76473745650166570851860680),(1529,9335147007963584700620),(1531,4036603679599397980529884507149926254457978914),(1532,13892698187),(1533,16617114724944771795730637837180223498),(1534,104576695564619044209549341),(1535,14020102025498287898653),(1537,1540294300586926102),(1539,34760602292582301121044559),(1541,14765236369),(1542,13758603409),(1544,66528037625888),(1545,132506989830176),(1548,127000640020519),(1549,16617195862012035674647215093927985158),(1550,10551947485558790660121),(1551,9298280541963685781725),(1552,1139531665762771132),(1553,9335137995815588044944),(1559,8486466158039729242251),(1560,579425459663930110101102878920),(1562,157788509012000),(1563,37783396492986987569217565),(1564,1139544860908806301),(1565,9298240006267967611082),(1566,76171292834334579537576138),(1567,9298240006267967471818),(1568,8523413693231168536710),(1569,10551929440373620023313),(1570,1292596321081548822),(1571,139104396034263),(1572,12765709898993713274909),(1573,1121528814205984944),(1575,3039579),(1576,118211594018951),(1577,1062978719844114637),(1578,7383693401798483610300883088785451),(1579,720663361620238351),(1580,1666456664415027250),(1581,1139543212715376813),(1582,307042983687456028022492430370),(1583,1139547061408858332),(1584,114852565094406983399596124),(1585,1085494518957547718),(1586,1085494518957662409),(1587,132506990485703),(1588,76171477315286115515269330),(1589,12619077196526933065735),(1590,1094504467595583690),(1591,1139544311555875029),(1592,1044962120432017577),(1593,1139544311555596466),(1594,76473450488742895968469198),(1595,127558852821063),(1597,916177787583101432530488442964),(1598,222108463186019),(1599,1085496717980950733),(1600,1040449725516931207),(1601,1630361895557636173),(1602,13318999609771288756258),(1603,1139545412074275037),(1604,8892371093253520957623),(1606,1058470172011749515),(1607,127008761258150),(1608,1139540462862295195),(1609,1135043461982617789),(1610,73450951463264434129682638),(1611,9335115471767922434203),(1612,139104396075209),(1613,1139544311555645621),(1614,226507985649696),(1615,12618090917005437362255),(1616,1090000317138518221),(1618,777500098112323837167787278395),(1619,1441220607819079721),(1621,12618090908207934595091),(1622,1441220608355901472),(1624,12765628834750780792858),(1625,1135039612953878729),(1626,9335169527061703000269),(1627,599233709292125307270466224332),(1628,1414224295265525810),(1629,121510733349021),(1630,1044962122311057576),(1631,1139544862318362829),(1632,132506923630797),(1633,10551929453568162258958),(1634,1085496717980852429),(1635,1139543212647915689),(1636,1121523315976560841),(1637,1044962122311319758),(1638,1441222257891827744),(1639,1094495670428213395),(1640,29922832695026112912244742),(1641,1139547610493149365),(1642,1139539913106481325),(1643,1139547609687875765),(1646,1612416766616059942),(1647,1139540462862180509),(1648,1139544311555612853),(1650,139104932962539),(1652,139104597278893),(1654,130306826453197),(1655,1139547611231641815),(1656,1139544862318100653),(1657,1914087023150121030),(1658,76473745663681218024734920),(1659,76473745663681217957617864),(1660,129206509478086),(1661,13892149319),(1662,14698602656),(1664,1085496717041270960),(1665,1044962122311327951),(1666,126458200187082),(1667,129207314849999),(1668,1058472370967855311),(1669,103915392950410),(1671,1058462474557808840),(1672,1058470170803519626),(1673,1085466478256726161),(1674,15089945614031377539106),(1675,8929215044004330725581),(1676,986399382491603098),(1677,13651153627726985224245),(1678,9335169527061300281544),(1679,117570471193471488694116358),(1680,129207784562827),(1681,127007486197961),(1682,1058472920723677391),(1683,1657391190910009447),(1685,13208413748962376736809),(1686,11437508310083813433366),(1687,3357699279667662995482),(1689,1612398074985767010),(1690,100066833784975),(1691,13893156879),(1692,14832722120),(1693,127006881923177),(1694,175930249486368),(1695,2535600817311215543840439949131810),(1696,1094503917571063974),(1697,1121529913046376658),(1698,255045873673483131460744527882),(1699,1094495119531794579),(1700,1135039612953886923),(1701,9187564043225576104141),(1702,120954400153703),(1703,9298280541963685626060),(1704,73753441168080973772538068),(1705,139104060276936),(1706,139104396075212),(1708,139104396075184),(1710,8929206034605582499975),(1711,1044962121035997319),(1712,133055538421906),(1713,1044962120431968425),(1714,1117024664487215302),(1715,6863017555619065610390),(1716,1085494518957547689),(1717,100067437764751),(1718,1121530463137489065),(1719,1067471323348459725),(1720,1121483178768482438),(1722,5903674262249538740366),(1725,1441220604194979857),(1726,76171182140359338062487722),(1727,1139543211507310793),(1728,16980582621),(1729,16980582560),(1730,1094503917638443174),(1731,9335147005214604058805),(1733,1085495068377907400),(1734,38689869460746877604061239),(1735,1139547611097432269),(1737,9335151511563211866289),(1738,1612416774937829414),(1740,990912328303599755),(1741,74962367014719950362837190),(1743,1080963969751326737),(1744,247607957051781775102520213519),(1746,114852675792881974466011165),(1747,9298276039463032750258),(1749,1747451634491203618),(1751,122407096840658888262115334),(1752,14832697501),(1753,1639378441600868396),(1754,1441222253462593568),(1755,1819509228529131554),(1756,819754099772031030),(1757,16309305557),(1758,133606435250389),(1759,119861130453138),(1760,262466865186225991416331493382),(1762,120960977551507),(1763,1139544860908757149),(1764,136905372819688),(1765,563016481592795168),(1766,13208386729564038815782),(1767,10537345169),(1768,7342524800849396482188),(1770,4722722300228375150609),(1771,1860043827621675046),(1772,8966176092743230144716),(1773,1121529913046163637),(1774,132506990387373),(1775,11585118287072999202845),(1776,10551947455322220896270),(1777,1040448076048335047),(1778,76473081472792229632860314),(1779,1139531116342476954),(1783,797222905616375946),(1784,16616688732437931716369072554770653190),(1785,8523328117690885980304),(1786,13355929156955920539687),(1787,4722614207239980056598),(1788,98416425255046),(1789,8966135548799832473746),(1790,114852675792886373519163437),(1791,1094498968963571890),(1793,411077715929231053555777610326019267510278),(1794,73450582456316567458594962),(1795,1040455772025569414),(1796,11806492700365230940177),(1797,1089990971020664967),(1800,986406529988247702),(1801,127007486189734),(1802,1040455773166624934),(1804,8523413693780991590534),(1805,1058470171944542378),(1806,13208337187767973437495),(1808,129206173646957),(1809,129204025663563),(1810,11031603344631304355874),(1812,1396179110363324454),(1813,136905372819687),(1814,224308023345251),(1815,1044962121573064870),(1817,1139543212648358057),(1818,11584825526706189508647),(1819,8855139785649448001595),(1821,71032730763035317487394954),(1823,1878064273109434418),(1825,9150666051479267508390),(1826,1121528813870399654),(1827,1693485962854662265),(1828,995415378779332754),(1829,1139539913509134509),(1831,10738704537),(1833,37783396502000237560561704),(1834,73450730012249808406995078),(1835,8634062630277010899082),(1836,15906562251),(1838,1139547611231781052),(1839,8486321992267675230262),(1840,8043618171433854951451),(1841,6494015114102747308174),(1843,1135026966354985116),(1844,9298276032309361516649),(1845,9298240006267967209642),(1846,13577348635934797389872),(1849,7490215850328657715346),(1850,1139547610761617589),(1851,139104932995292),(1852,1139544862318485692),(1853,1135039057962598461),(1854,175929980878865),(1855,990912328639144093),(1856,9150639029324163661929),(1857,136355549880488),(1858,133606435250377),(1860,1116991675178483832),(1861,9298249001915302977622),(1862,13355924648408021327914),(1863,129207314800775),(1864,1139547611097522381),(1865,128103306305670),(1867,13651113095330339184727),(1868,76473708765689471985008826),(1869,14832820381),(1870,124806650757288),(1871,11326598117526849339407),(1874,9150404784419448447030),(1875,8855419025868774957083),(1876,120410953343179),(1877,132506654736553),(1878,8486430102296889712670),(1879,1094501713648107550),(1880,1040418382992457758),(1882,1121521114201645228),(1883,4722776353871411855374),(1886,16980353239),(1887,1035941176207327271),(1888,981870484633411611),(1890,9187564043226314096808),(1891,1139547611231748280),(1893,963853886832238615),(1894,711654509138894875),(1896,7896044219949998620695),(1897,963870386016215063),(1899,10994736881380184383515),(1900,1035926881885814886),(1902,1117019163639873575),(1903,1094495120403939478),(1905,1396163716931960863),(1906,13429788193594314154028),(1908,1441222257086529568),(1909,1441222253529522201),(1910,11437247068317056942099),(1911,138554573168781),(1913,11807051242930184871984),(1914,117570471175457090184601610),(1915,16644964481),(1917,8855211862487154671756),(1918,1035914785915191329),(1919,1117027412125221016),(1921,1067448230181216398),(1923,1711436585126035516),(1924,122406174435901208373977103),(1927,91284894117785883143143462),(1928,9298240006267967209515),(1930,7627097173532180577970737516093488),(1931,129207314800655),(1932,9335016375533689962582),(1933,1094495670428459155),(1934,127007485730951),(1936,1914089222441812010),(1937,1058466873409659027),(1939,1121530463808970936),(1940,8892389103251701981326),(1941,16980336673),(1942,206716776947813),(1943,11142108172536653242382),(1944,16979828889),(1945,1085497266461548686),(1946,8043744286519219970071),(1947,1085496716705767594),(1948,1085496717511073962),(1950,136905372786797),(1951,117653515804703),(1952,1121522765751042255),(1953,8966135553199758000274),(1955,132506654941360),(1956,139104396075057),(1957,136128068440738034159215693611858126782470),(1959,16979796113),(1960,139102986346675),(1962,136905372541104),(1963,1139547611231649980),(1964,1058470171944542394),(1965,1612416773058781222),(1966,891425031574052344718489354278),(1968,175930249977915),(1969,73451135930705171090948302),(1970,76473745650166568704188588),(1971,16174678176),(1972,132502963609745),(1974,16711917725),(1975,16711418013),(1976,66498483964537087903039633),(1979,1139543212782420168),(1980,4125806661722910743014263376384913609589063714),(1981,1010267275345448851108805279782),(1982,549957784193497929607120731413282958934050),(1983,487304290122605574901487157182466651111458),(1984,14942159955973921456143),(1985,950361788171845811),(1986,1139544311153205436),(1990,132506654679185),(1992,13208332681419566997542),(1993,1598832846787977250),(1994,1080962878159519856),(1995,111829881506892948957519927),(1996,139104597401805),(1997,98967926169768),(1998,128105185681579),(1999,13208386729564038815799),(2001,8966099522201434030248),(2003,1080992565912535083),(2004,708177872841491411418101317646),(2005,927843788423381007),(2006,9150269673679834308631),(2009,132506654941293),(2010,8670987648569691291786),(2011,9335137998015013798060),(2012,9298140900131283918875),(2014,72846414748459278966317232),(2015,113812742217867),(2017,1022435325195247754),(2019,9150666051479267893455),(2020,1135035761441079339),(2022,1040455771018895529),(2023,8670987639219748421766),(2024,1117005966950203407),(2026,130304208887976),(2027,626472622208528145703354466485),(2029,487301631484064890391735115939970007236679),(2030,136905372786737),(2031,1117010368755138712),(2034,9297843626821280489496),(2035,14832853145),(2036,14698094737),(2037,8486484144393913065499),(2041,133606435152087),(2042,1094495670428688586),(2044,708167595791297950662873317407),(2045,203417369329699),(2046,9335169526511208923336),(2047,74962367019223544285446278),(2048,74962293200719308108980422),(2049,133605830647955),(2050,8117553796213210980506),(2053,133055269986450),(2054,927825091356794911),(2055,1089999760335003691),(2059,118211393167499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37142528cf7092d 0xf8402789fb155a 0x64e0c981c5007e 0x84c10882150ccd) (w 0x2e544bf8dc50343 0xfc0e281930a4e 0x71635488288327 0x1a541bf80291452)) (q (w 0xee45b184af03f2 0x13c0548c23141e 0x27442a981cf0106 0x219a2a8c3e1007e) (w 0x13944148a290392 0x17f635481cf0106 0x11040f98def0c29 0x27441dc84f10bee))) (q (q (w 0x1aa42fe88fc8883 0x13c5ce85510882 0x154c22d84550776 0x11061f0803f13a2) (w 0xee42578a5d1e4d 0xa2c5e9828d0bee 0xf842208193173a 0x218a220c03f009e)) (q (w 0xeec0418a290392 0x20940e7845508b6 0x13b46c186ab11f2 0x13c01f84411dee) (w 0x154655186248883 0x98c08280250181 0x2cc27e843304ba 0x1dc42de85c31806)))) (q (q (q (w 0x1edc3dc87990eca 0x2df461840c188e6 0xee42718ef6820b 0xf8401f840f1aaa) (w 0x3bdc08285fd8882 0x64c1f0804f007e 0x34e46c741058882 0x2bdc01f83e10cfb)) (q (w 0x1542361c441020a 0x235c446867f0182 0x67c2ab8473124a 0x241c48e8825124a) (w 0x10dc5d786c311f2 0xfc69c85fd15ee 0xff40c983e1009e 0x41427686ab0882))) (q (q (w 0x7a435488488183 0x4160ae8167141e 0x1a542a8c37f1469 0x41469746c3807e) (w 0x1b0c014807308e6 0x1cc0828ab88edf 0x2f2c2eb84690f07 0x1dbc058869506ae)) (q (w 0x2f34035845d0776 0x64c32283b7084a 0x11041fe84e50bfa 0x12b401f84e3009e) (w 0x18e434a8343095e 0x2f341dd876f0162 0x1094322806b08ba 0x129427184e50bfa))))) (q (q (q (q (w 0xfc1db84af095a 0x11041fe8193009e 0x3bdc611803e80d7 0x13c2788b631a72) (w 0x1ac060844107c2 0x1dbe35588c280d7 0x34ba3c3c6ab1089 0x241a3dbc47302ba)) (q (w 0x1aac43147b98d56 0x1e1c0b38af30f9b 0x1dbc23987b71a5e 0x160c1dd85510052) (w 0x1a5c2b2819f0cea 0x10dc3dc8baf0d22 0x154c2fe8af71d22 0x30403584ed1a72))) (q (q (w 0xf840c9844107fa 0x2092027c03f009e 0x274c3dc406b8d56 0x30601f814d02a6) (w 0x67a0c9c6ab11f1 0x20c3dc8baf16ee 0x115422e840d086e 0x3040c989e50776)) (q (w 0x3a443c387cd00d6 0x73c01f84d915ee 0x154c0fb81f503de 0x2fc50943e1809e) (w 0xedc2fb861509e2 0x2b146a944418766 0x17f605f845c8aa3 0x1ede1dc8f4707e2)))) (q (q (q (w 0x175c28583fd1571 0xeec4f281c49127 0x1cc36f889317da 0x1a541ab83790052) (w 0x1edc1da84af094a 0x11a42a885f90cce 0x3e342208aed1aaa 0xfc1f08ef7141e)) (q (w 0x7dc0fa81ef039e 0x1ca0e2c04f0aa6 0xd5c2348b231126 0x379c0a684af0d2a) (w 0x311c6828c2f084a 0xed41db8d55038a 0xf8677b803f094a 0x29402282bd0081))) (q (q (w 0x2ad41bc81a10cce 0x1a542fc842507c2 0x12945918c2f1aaa 0x7d41da83b7095e) (w 0xfc6238d05009e 0x1060e285531dee 0x13c41f885fd148d 0xfc77b8c470082)) (q (w 0x714027855303ee 0x2ebc239819e8083 0x34145f084370f72 0x1b843b084bf007e) (w 0x1e1c06081cf1692 0x13a427183b903ea 0x1f340fb806b0216 0x13640c9804f03de)))))) (q (q (q (q (q (w 0x154c0e280411cee 0x35fc4e84041807e 0xfc0208527008b 0x13c18083b8809f) (w 0xfc02085350a72 0x13e57b84688083 0x3060208af70a95 0x2482058c9f50161)) (q (w 0xcf20d0c6a915ee 0xd0c3638073020a 0x36ec2aa85bd0f36 0x2d543228401179a) (w 0x175c02780c10082 0x12b434a83571796 0x355425786390586 0x1294271803f076e))) (q (q (w 0x20a408888b0838b 0xaf436143e18d52 0x199c0d085a50c2e 0x175c2fc8379180e) (w 0x4140398c5f0d2a 0x12bc3af876b0a06 0x3042008bcd09ca 0x7140588473009e)) (q (w 0x2d5432284d1142e 0x12b41db84a51aaa 0x416271803f0082 0x175c1ab838b0f05) (w 0x2f342578c5f0d2a 0x300c1f0804f0802 0x285c060810509ca 0x19140e280b109a2)))) (q (q (q (w 0x12b42528d5516aa 0xedc271803f0082 0x2bb41fb8cca8183 0x149c65b41058772) (w 0x317c28a84fc838b 0x11cc3af85d70ed6 0x19142008c9f180e 0x2bb40d08a17038a)) (q (w 0x11a4020854b007e 0x110629c8cb4838b 0x412234c6a91161 0x11046aa81c50aca) (w 0x2c40608041007e 0x363a0e2caf70163 0x2c401f81c50a72 0xfc2b78ffc8163))) (q (q (w 0x2c430d803b0182 0x1aa449041c587ee 0x16941c386668bfb 0x186c01d81c50bfa) (w 0xfc0588697156e 0xf0c06841c58c22 0x162410f893e81a3 0x1042a580d10342)) (q (w 0x3041dc83f107ee 0x2bb450b83e108d2 0x2c430d803b16c6 0x27458f8a0e81a3) (w 0x686020854b1fa2 0x3441c3c2a5148d 0x2d8c41480c10772 0x2c430d803b0342))))) (q (q (q (q (w 0x3041c383b881a3 0xd041c58a8c870f 0x20a45768a170216 0x2c430d803b16c6) (w 0xd041c78a0e8683 0x73c0d080d1070e 0xfc0e285f70aa6 0x1aa4058861b0076)) (q (w 0x1a5c1448aca81a3 0x35645038aa70b4a 0x32647fe85eb1366 0xec01f80c101a2) (w 0x1ca068c0b10c36 0x2741308a0f071a 0x1e6c38482a1053a 0x1554152821f0b7a))) (q (q (w 0x41452385890bae 0xfc41fb80c10aa2 0x13c29386450802 0x3444e88c990a72) (w 0x186c01d854b007e 0x2692027c0410162 0xfdc0278561190e 0x27442938ebd1932)) (q (w 0xfc06080b101a2 0x1ce355891c809f 0x1aac058c38f1159 0x1ac08581110f9a) (w 0x3bdc26c819309da 0x76438940c1809e 0x1ac1c6838b0f9a 0x12fc3b3898309da)))) (q (q (q (w 0x13c77b84d90326 0x304130876f0d56 0x3bdc26c819308e6 0x76454840d1809e) (w 0x2b5423e8802820b 0x182c08287cd163e 0x260c3cc80d10b82 0x12fc3b387630e12)) (q (w 0x13640c984730182 0xee429c84ed00d6 0x13c1808ef709c6 0xe5a060c401007e) (w 0x73c7ab80d186ae 0xee401f85391b06 0x2b5477b830109c6 0x2a443e68b1f009e))) (q (q (w 0x73c3cd87351306 0x175c2aa8d830b7a 0x3040cf8baf165e 0x13b403584d90326) (w 0x3bdc27183b90a72 0x13cc01f804f0602 0xd5c13f40c18802 0x14447ab876f029a)) (q (w 0x2b5426c84ef0312 0xee401f8539163e 0x13c77b84e30602 0x1e7463586ac8313) (w 0x1c1c6d987610ea2 0x9c40aa81590e06 0xe1413f8a8b133a 0x64c01f867f0ede))))))) (q (q (q (q (q (q (w 0x235c4468ef709b2 0xe341ab804f0f0e 0x10dc5798ab70d2e 0x2b54047818907fa) (w 0x2c7c40180c10f72 0xc041dc803f0a72 0x1aac0278ef709c6 0x12fc4f681b88313)) (q (w 0x33b4288846b029a 0x160c03941a1886e 0x1ecc312855700e7 0x12fc006875f1672) (w 0x67c020846b092e 0x18fc2db8baf0aca 0x7640d086910cea 0x1f34276806b0216))) (q (q (w 0x1ee426c81930312 0x138c1dc85390182 0x13c77b803f0602 0xeec1e18072838b) (w 0x71457f814d13ca 0x2ebc34885650cea 0x1f3408581d90342 0x1ac26c81930312)) (q (w 0x138c1dc853909da 0x1ee42db83011dee 0x1ce01f804f0182 0x10602086ab11d1) (w 0x3060ec809d16ed 0x6263b38735072d 0x62460181110161 0x1f3458f8ad5010e)))) (q (q (q (w 0x32841ab87b90182 0x17c45d78697033e 0x13640c986ab124a 0xee429c84ed00d6) (w 0xfc1808ef709c6 0xfe027804100e6 0x337a020cc4f09fd 0x19ec64e404f8bf2)) (q (w 0x1ce04581ba80d7 0x1312060c4351729 0x7646fb418988e6 0xf042ba41938212) (w 0x68608584be833f 0x2d220e2c51b09f1 0x1d94262427f83b2 0xc060ea88388513))) (q (q (w 0x1d440df84bb08a1 0xe1e314881a8683 0x145c28184051e95 0xf141de876b0a32) (w 0x10043e9881b16a2 0x15b42b38940872f 0x7fc10185c28783 0xf041d0839687c3)) (q (w 0x2aec1f084730fa6 0x13121cbc4011036 0xf0628181bf0896 0xfc0ea8c351bc1) (w 0xe3442c43e186ae 0x1f82202cf3f0052 0x14ec7b844699616 0x125e01f884e88fb))))) (q (q (q (q (w 0x152e0dc84f98d8a 0x1caa2a8c61711f1 0xfc19645fd8cf6 0x18a63cc87e08c17) (w 0x1764351867b1705 0x64e15781928c8b 0x273a333ca9b0ac1 0x101403546c383da)) (q (w 0xabc370c03f0dbf 0x1c4e157806a8e0f 0x116c22e840d1bc5 0x10140be87328ebf) (w 0x1aac389476390b2 0x1dbe06a86b68ecf 0x3d923c1c2f30d6d 0x18fc5ea47878436))) (q (q (w 0x1ede7a389d08f37 0x393a2cec2450b39 0x19ec4b547b983e6 0xdf4719887c8f9b) (w 0x1f4e2f5869306f2 0x224e152858d1295 0x24fe30a861111fa 0xfc3e9863f17a6)) (q (w 0x17ac0868563080a 0x1f4e38388f90aca 0x224e30a88930c21 0x101443e865f127d) (w 0x17ac349863f007e 0x21f41bc870711f2 0xa943c2465f821a 0xfc2c687cc927f)))) (q (q (q (w 0xa944f1839e9297 0x23f4745894b0c2e 0x1f4c38388f9080a 0x10141cf47d3807e) (w 0x1b8656486e09297 0x23e42b187d30b42 0x94432f47d38e0e 0x2a846ac89b304ce)) (q (w 0x1f4c38388f9021a 0x25ae74587cc8cbf 0xa9c66882d10615 0x15dc04a809b0552) (w 0x8a42f182f1053a 0x23f42d68a1b10fa 0x23e4451858d12d6 0x1c6c38488fb0e0e))) (q (q (w 0x237c3f089630d3e 0x274e15286de92ff 0x99c4bf89e38c2e 0x1c1c47c810d04b2) (w 0x187c185497f8cbe 0x36dc39e842f0fba 0xefc36f869f0e36 0xbc42bc85770936)) (q (w 0x16ac43e82290772 0x25ac47e85ad1436 0x233443d88f30b1a 0x23ec38388f91146) (w 0xefe47f87e112c6 0x126e30b82a50f2d 0x1a7c32f8405077e 0x1c1c47c875511be)))))) (q (q (q (q (q (w 0x25fc2e685d70756 0xa9403543bf8fa6 0x2d4430e85bc8b57 0x1a5447885150802) (w 0x1f341bc86611fae 0x168c47e887d0772 0x3e7c47a8a1b1d56 0x16342eb85f70bf2)) (q (w 0x4344e986170c2a 0x23ec38388f91146 0x1f843cc896311ee 0x23f230ec8df077e) (w 0x16344b58f9f1436 0x258c47d87071146 0x1a7c30e849b0fc2 0x23e420283bf11ee))) (q (q (w 0x278c47c43bf8e0e 0x3c64349449b8e0e 0x1014449863f1d16 0x19843db86948c3b) (w 0x197e2fc887d06f2 0x25aa330c38d02f9 0x43430e860f0cbe 0x168447e85a50b1a)) (q (w 0x183e38388f90936 0xee430e85f712d5 0x168c2d088fd0c1e 0x1c1c47c810d0b4a) (w 0x1d2a307c49b0b1a 0x23ec47b8f9f0f2a 0x35643918aa08c3b 0x228c69b89788cbf)))) (q (q (q (w 0x178c76b81ba8dbf 0x36bc08981b88e47 0x216439180971f02 0x36dc6d586ef132e) (w 0x1fe42f7887d05e2 0xa9415682a70c2a 0x25ac47e85ad0dbe 0x1014466887b11e6)) (q (w 0x260c2db810d0662 0x15e41dd8b4111e2 0x197c1df87e112c6 0x163430e869f0e12) (w 0x23d445182290936 0x1c1c47c87d30c1e 0x100423443bf807e 0x1014346889288d3))) (q (q (w 0x1014449449b8c7e 0x397431f88fd0bdf 0x23e41be85f919e2 0x43401f83bf0e0e) (w 0xee42d789e28c1f 0x21f447e85ef0bee 0x18fc32c86510cae 0xfc1df870711f2)) (q (w 0x3ac24a45ef8c1e 0x1252075c4a70a0e 0xd5413780110a4e 0x183c31c84a701d6) (w 0x1a4c2f583bf0d2a 0x1c1c47c810d0bde 0x1c1c37088f881d7 0x17bc34a89d10b5e))))) (q (q (q (q (w 0xb7c43e870711f2 0x183c1df810d01d6 0x184c5238f7681d7 0x3b1c31c824d094a) (w 0x2d8a126c6510b5a 0x1d8c4788527197e 0xa9453a831907c2 0x216438388f90c2e)) (q (w 0xde41bf883b071a 0x9be075803f021a 0x16342d287ab11e9 0x93447e849b04de) (w 0xd0c43e839b0e5e 0x183c075835706f2 0x23e44518405007e 0x3ae08683bf0e0e))) (q (q (w 0xb642ad86fd0e19 0xc2c187857701aa 0x1014368424d8452 0x9be07588ff007e) (w 0x373c3fc85fd1cf9 0xfc202826f1076 0x1ebc78487d884df 0x32b41cf8db71106)) (q (w 0x7c32686488633 0xc34187866f00aa 0x27844a381b9037a 0xc64395872f0dba) (w 0xe3442c826f02fa 0x1014466887b11e6 0xefc30d83311146 0x43407588ff007e)))) (q (q (q (w 0xe7a137c8fd0b1a 0x1e2c38587351b56 0xc2c06a824d05b2 0x375a126c229061e) (w 0x99c3aa872b0aaa 0xbc41b6887d0736 0x156a16cc03f080a 0x1cac2bb839f1f26)) (q (w 0x93438b89e112c6 0x101443d88f305b2 0x16dc114803f0662 0x3ce20980f2849b) (w 0x9bc2d6824d1435 0x186c07588ff0b1a 0x228c38388f9077e 0xb0c18540eb821a))) (q (q (w 0xefc4518637049b 0xab44ed87f885b3 0xfc2d6887d1296 0xb64329870711f2) (w 0x376c34f872b0e36 0x8a407585610cf6 0x43401f83bf1146 0x9bc50d88f90b42)) (q (w 0xfc4e940eb8e0e 0x3ac3838550821b 0x9a434f40eb821a 0x9a65068866821b) (w 0x16c2137c4010a05 0xb66239876d0ec2 0x115218cca390d11 0x3af462f43bf886a)))))))) (q (q (q (q (q (q (q (w 0x1a9c54f88a887c3 0x1f045b344959162 0xfc35f449b8e56 0x784283c35d094f) (w 0xf0c3a2884e8aa3 0x9e417b8a708b5f 0x33c0a082430036 0x6e0de8143073e)) (q (w 0x1f72067c35f0631 0x2d8425e41418c82 0x11741f88d388287 0x155c48e424388b6) (w 0xc6626b844485ef 0x11162858e730a1d 0xe6a285c1d5112d 0x4dc3bb401b8036))) (q (q (w 0xfc40d45ef8262 0x184e31485c28c1f 0x2cc2618f3510b5 0x20cc1b986be8c3b) (w 0x219a314c03f0dca 0xfc3e5865f8f0a 0x1b4601f806a8cdf 0x18a6276866f0c51)) (q (w 0x84e10982110581 0x2902160c4eb14ad 0x213c31487650c3a 0x30da30ec4db007e) (w 0x15f42e7462983aa 0x173e15d8cc104da 0x52c10f80df063d 0x187438481230542)))) (q (q (q (w 0xa42e782130d3e 0x136c636803f054a 0x18743e942138776 0xeec1098bd90716) (w 0xa945da8c6d19f2 0x13ac6e78fe90582 0x2d8c21d84db179a 0x2840528083036e)) (q (w 0x249a05ec0a7017a 0x218449488430c52 0x502109c9051256 0x13f443388690b72) (w 0x153c20284730a8a 0x1d9414f86d10946 0x206c42787090ed6 0x145401f82130d3e))) (q (q (w 0x20b41b98a3e8283 0x2d822dcc03f0427 0x1f2c2d8822707da 0x20d41c5883312ce) (w 0x7f4427876503aa 0x21243a589471e5a 0xa7c4ce826303aa 0xfc34f87090542)) (q (w 0x18760ea88488b9f 0x21a2255c5cf0955 0x12ac20245b98b72 0x16e436884ab8946) (w 0x273c05e84ed09b6 0x109c6e78fe9054a 0x2f6053808316c6 0x16e642181d50da1))))) (q (q (q (q (w 0x16647d382e31159 0x8c131846b0286 0x12f4261861103fa 0x15b42c682a1053e) (w 0x1f7c4b387090eca 0x18743e5869f109e 0xeec36884a3080a 0x13b426d803f08aa)) (q (w 0x13b426d81410b72 0x1dac3b285448283 0x213c251854f080a 0x2ed463686d11036) (w 0x145426d803f0282 0x21a20a0c43b084e 0x2f418181410426 0xa944e78083014e))) (q (q (w 0xfc6e78fe90582 0x6dc5b184ed179a 0x230a05ec2c108b6 0x33a0a0c90702ce) (w 0x2e6c34f40cf8a2a 0x84e16788808287 0x2352160c9c917b9 0xb8e1d183a70b7a)) (q (w 0x31c74981eb0721 0x25ba2a7c617018a 0x173e15285b9807e 0x153e45782290a9e) (w 0x18a64d48a511269 0xee42a7838f10ca 0x2e1420880651212 0xf341ed845b1482)))) (q (q (q (w 0x11741ec891f118a 0x175c2d586148823 0xee22a7c2610b82 0x3ed466289090c52) (w 0x183c55d854f124e 0x29041c78865007e 0x158c1e6845b07fa 0x153e22e83d9118a)) (q (w 0x15e42c685ab0c2d 0x8a401f874b0f2a 0xeec520854f115e 0x153e22e83d9123e) (w 0x153c690900f0821 0x231422e83d90ac6 0xee456989328823 0x1a5c31f843717aa))) (q (q (w 0x28cc49a85410d2a 0x26dc4b4894706ae 0x24b4462803f0e96 0x290422d83cd0822) (w 0x104622e83d9123e 0x24b213bc5ed04ed 0x391a2a7ca411356 0x1e143a582a5128e)) (q (w 0x153e2a7803f1482 0x7a442385fd112d 0xe344628a411b06 0x153e2a78933007e) (w 0x20142eb80cf163d 0x161c15282ad0c2a 0x2314520854f126a 0x3562067c03f071a)))))) (q (q (q (q (q (w 0xa065508fb70502 0x153e01f8a4100d5 0x33c4968579855e 0x1a5c14185cc819f) (w 0x18a61ac820e8bfb 0x21940b38a9b1211 0x3a7c4cd466f819e 0x260c08a835905ae)) (q (w 0x1a7c4f3898b1102 0x1b7e0b3803f04c2 0x1b7c49389811aa9 0x224446c841111f6) (w 0x26a449a8391060e 0x21944628579125a 0x266a208ca41019e 0x104404186df935a))) (q (q (w 0x231406788651482 0x14544de4411807e 0x371415285d7126a 0x1dd430b86111366) (w 0x10642b180a50afa 0x23147da8a9b1682 0x36d46d546e1970a 0xa8c0dd80231a3e)) (q (w 0x1cac130899d0f5e 0x1a7c4c187090cf6 0x32ec55b4023807e 0x161c5618847126a) (w 0xa9415e82bb1286 0x17042eb861518ce 0x20c22d845d07fa 0x98440d8abb0046)))) (q (q (q (w 0x104448486e1124e 0x2904448891511b2 0xfc46280cf10ca 0x8a15ec579125a) (w 0x245446c89270116 0x33c4328a411122 0x104615e8805118a 0x24d42eb835f0d11)) (q (w 0x1454299845518ce 0x106442385111a32 0x6ec484814d02a2 0x33c4328a411336) (w 0x27f439586dd007e 0x33c432808b0e5a 0x33c04588648dc3 0x1bf64d681ba8dcb))) (q (q (w 0x2194520866f0dca 0x2014208803f019e 0x3a62337c8c5057a 0x15040ab8ac50ac6) (w 0x211c1ab85eb0d2e 0x35ec33c839d126a 0x33c4328a41055a 0x19bc041803f118a)) (q (w 0xaf440284110dc2 0x55e2bc892d118a 0x340465d84a50a1d 0x5340a88847148e) (w 0x255c0dd82a51212 0x27434f89830f2e 0xfc06788651482 0x8a15ec8eb125a))))) (q (q (q (q (w 0x23ac15e8927013a 0x245446c857902ae 0x33c4328a411122 0x17ec1ce4023918a) (w 0xaf66638d5882af 0x10460a583f915cd 0x15e627284eb1a39 0x1b222fdc09d08a1)) (q (w 0x622337c1cf1ede 0xdcc37541898786 0xfc49188410ffe 0x1b863a284968cf3) (w 0x217a372c2af1261 0xc0dd4707813a 0x1954793400382ce 0x44426143218642))) (q (q (w 0x1c8e07482068e1b 0x1f2239ec7610e95 0x1142a942c18582 0x403442b404593ae) (w 0x1d8e2978d168eab 0x32d23b6ca470771 0x16042b047758a5e 0x18e22c0cdff0916)) (q (w 0x28923d5c657090a 0x17e462d47d39f7e 0x1fe627686c88fbb 0x18d241dcfe70aa5) (w 0xedc5f9487b8ca2 0x1a963528ccc90fb 0x11f2451c6ab1dd1 0x10ec241447d83ea)))) (q (q (q (w 0x2316515897c8907 0x296227ac51b09e9 0x1a8453348f18d56 0x2f60fb80bc91eb) (w 0x275247bc6a90569 0xecc30048fd83a2 0x16762b4859c8c03 0x15e20c9c6ab0325)) (q (w 0x2c3e9457989da 0x1ce61d287388fa7 0x270247fc6a71e29 0x1aa4449422f845e) (w 0xe7601f839c8d53 0xc62449c6a71389 0x19ac117431989b2 0x22c1568156845f))) (q (q (w 0x5bc02a8cc282af 0x11741dd84c49213 0x24ce0f68552923f 0xdf61be83791d39) (w 0x250e34a843b1cb9 0x1a3c3468c910a1d 0x252e153859c8d1b 0xce70c80331425)) (q (w 0x14421b3c3671bf9 0xf8629383e11cb2 0x200a4b5c0ff0379 0x1b1447e497d811e) (w 0x25fe51c868691fb 0x17b430a8f9d0c21 0x424452499b8756 0xa3c0d349ad903a))))))) (q (q (q (q (q (q (w 0x23840b388b6851f 0x59c13749bd90ae 0x255473081ba84df 0x123c173863c92ab) (w 0xf8e1f1890c9383 0x254e42f895310cd 0x4324e2c99b0309 0x43641088130452)) (q (w 0x2eba4e4c4af0cd1 0x23a24e9cf570522 0x3ba4eac863013a 0xdcc4644125824a) (w 0x371a4f1ca2f106a 0x126c49849e58cb2 0x1244173863893db 0x27c61e184bc85cf))) (q (q (w 0x17524fac07b0351 0x2baa506c5cb1faa 0x47442f4a0f89ae 0x12b46c54a119152) (w 0x22a40888820895b 0x12fa4f8c9f1097e 0x19543454a1788d6 0x1afa345ca0d0cab)) (q (w 0xdfc3644a1b95aa 0x21640be85ae9453 0x28be6068aec9457 0x183a01dc03b04d1) (w 0x145443184dd13fa 0x36c441689d110d2 0x13762d084ac84d3 0xe62519c3730fa1)))) (q (q (q (w 0x27f4395868915f6 0x9a401f860f0cf6 0x2744434882d06e6 0x9a675785151b62) (w 0x28d628a8a3310cd 0x20b44e8837310d1 0x1cac34e4a3f9b62 0x218c351867b147e)) (q (w 0x2192351c9d110d2 0x137443385150fa2 0x274443486a304d2 0x1376239887884d3) (w 0x2744434837304d1 0x21a2134cdb1105a 0x36c441689d1146a 0x341442b487990ca))) (q (q (w 0x136469c88590fc6 0x9a442f8ae110b6 0x21e601f887910ca 0x28d62aa8cf30fc1) (w 0x2edc2e5858d1d5a 0x10ec21a8d511982 0xec42f8ae1076e 0x216443c861b13a2)) (q (w 0x28fe57b826909b2 0x28fc31f837312fd 0x36c441688690a2a 0x21e430d89d10076) (w 0x21a428a8bfe92ff 0x186c01d8db1105a 0x25fc57585d710f2 0xec51c89d104d2))))) (q (q (q (q (w 0x1a8c43c89d10c36 0xf0c2ab8ba28077 0x54c766883484d3 0x2b12351cec11176) (w 0xd7441c48798bf2 0xd06362834092ff 0x29b251cc2611315 0x1fea51fc5eb1796)) (q (w 0x76c3cb4a5183b6 0x295e01f8ad51006 0x2114424894d1081 0x218c5ea885e94b3) (w 0x251c52c81d510ce 0x7544224a598e96 0x1d3c3f04a5d90c6 0x125c1a08a6494cf))) (q (q (w 0xd0604e84010c1e 0x15d2532ccc115d9 0x3d3c40345759fb6 0x77c0f08a6d9052) (w 0x5741ae898a94e3 0x2a2e0068e5494eb 0x2a4e12f80950bc5 0x12f254cc1171dd9)) (q (w 0x1dac3b0850319f6 0x16f254ec81b0e96 0x17f2218c4290862 0xedc13b45f38be6) (w 0x17f67aa83b884ef 0x3e1254fc55f2005 0x25cc07a4aa38a7e 0x17dc34b852f086a)))) (q (q (q (w 0x2aa65f580f4954b 0x122c5728c890471 0x3a7432c86951552 0x319443c85891486) (w 0xee46aa83d30b46 0x155c45f4879954a 0x397c4554a439182 0x2aa61308986954b)) (q (w 0x3552557c3eb1745 0x298c1dc4ab18eea 0xfc34f4ab39a0e 0x2af66d88af29573) (w 0x1142560c7910b3d 0x1e5438f4ac38ea2 0x11442f1874b0b76 0x992533c3c314ce))) (q (q (w 0x122c6284ac78df6 0x2b3e27c81ba959b 0x612569c03f0e79 0x3b120c2c5eb18a6) (w 0x2b5e7228c4b048e 0x2b6e40181db10c5 0x7640ed87b90fcd 0x107a573c3f515cb)) (q (w 0x178216cc47305b2 0x1634699441f9b7a 0x2ba60b385028bc3 0xab43cb4afb88e6) (w 0x14a4805850e9607 0x248c1b98840960b 0x245474b88f29613 0x23ce2b685671202)))))) (q (q (q (q (q (w 0x254a480ca5110b5 0x22c4314a5194f2 0xbc01b4b0b9006 0x2c4656a806a806f) (w 0x2c4e41481d910cd 0x34424a1c6511285 0x22e44984b15881e 0x50413f8824962f)) (q (w 0x37c45a44b1990c6 0x218c15482a71b6a 0x209446b8913111a 0x1a7c39a89b70d7e) (w 0x2c9e2d08d5e963b 0x2bda594c765097d 0xd5c50d47018e02 0xc7c16e80fb0356))) (q (q (w 0x1c041c58197007e 0x7e40e780c109c6 0x2c9c12a838f17ae 0x10e478e84ed001a) (w 0xf7411b8af7172a 0x3ee529802f1abe 0x3ec2b28cf915ed 0x277207dc3dd175a)) (q (w 0x220c36286a3134e 0x2d220cbc03f092e 0x95641588691f72 0x27bc380c4e3176d) (w 0x2e8458e82a51eaa 0x125c362801906be 0x277601f869f0e6a 0x2e54274867d15ed)))) (q (q (q (w 0x2bdc69c8c208cfb 0x2c741ab8b9509d2 0x1b144ee82550cfa 0x3ec01f8019092e) (w 0x214a00cc4ed0052 0x13b400c8ed1032e 0x13641c784ed0cde 0x65e01f83988033)) (q (w 0xe2c00c80fb1e81 0x26a4481401989b2 0x4dc57840fb90be 0x19f627586c8826f) (w 0xb8454486a30081 0x11ac54e40418586 0x644065814501de 0x2b8421e84a30d46))) (q (q (w 0xe2c172867d16c6 0x151c20281cf007e 0x1b241fa80bd0246 0x3bc1c5819085c3) (w 0x32c23981450082 0x10f4249861d0946 0x2d8c27284ed15c2 0x151c20281cf0cfa)) (q (w 0x3d3c26580bd0246 0x290428a83f50d92 0xfd436481b705c2 0x48e0ea87788083) (w 0x29402180bd0191 0x31c032845a8087 0x10c09180a1017a 0xfd436481cf0082))))) (q (q (q (q (w 0x6dc21e8b628083 0x118c1118d3e828b 0x21141e18a371a4e 0x31b4575884114b2) (w 0x258c5248837105e 0x31ac60d41918fc2 0x32c420081650bf6 0x29040c888430c66)) (q (w 0x1d443b287710a8a 0x20bc41f803f092e 0x13b430e84eb1072 0x1cf460141918d92) (w 0x88e5208fe9107a 0x8e42558d851081 0x11c04188931d06 0x31c30e8427055e))) (q (q (w 0x5142768b630196 0x73c02184b51fd2 0x10425b83f5017a 0x88c41c882d0c0a) (w 0x1aac0208833023a 0x20e441683f5096e 0xfec12b85b4808f 0x1d0432587de8447)) (q (w 0x19ec39583990f42 0x19ec3d3860d0b32 0xe64304868484af 0xe663e1884885c3) (w 0x13fa1fdcd7d0b99 0x3af42a9443d9416 0x5cc04f81cc8927 0x381c2668dfa813f)))) (q (q (q (w 0x4c74e8e4482e7 0x386469a8a5a8957 0x284c07544b79c2a 0x4ac7428d3889cb) (w 0x13fe07a83d908aa 0x103c319c41504d9 0x4bc33b467d9e6e 0x2ac054820b091e)) (q (w 0x79c04f46ab9426 0x145c2368b50813f 0x1ebc3cc85968e7b 0x4244f445978fc2) (w 0x22bc1c580228ef3 0x22be154806a8047 0x78c4eec03f13bd 0x27be402882713bf))) (q (q (w 0x19ea505c7131259 0x294e3958a37807e 0x7d44238a5996ae 0xa946ac89351482) (w 0xa947b389ef0a9e 0x290401f8a0b0a9e 0x36ac1b583b08a9f 0x28bc423814f0d5a)) (q (w 0x6ec080810711f6 0x27428f81050f2e 0x219458188051306 0x224446c8915019e) (w 0x209c520803f0d3e 0x1ebc14b8596908f 0x224408480229123 0x24b415286150bae))))))))) (q (q (q (q (q (q (q (q (w 0x211c475871300d6 0x153c49380cf10ca 0x8e01f88271482 0x3d3c49a83730a11) (w 0x8c19683b1100a 0x290401f867b0e56 0x6dc05e83d68047 0x220c06b850280d7)) (q (w 0x33e427877102c2 0xcb623a81150781 0x1f621e0c2511ac5 0xfc44183b1066a) (w 0xf5e1d98b7c866b 0x6fa25cc1d70971 0x11c431541bf82ce 0x1e7c35686f70596))) (q (q (w 0x18242f48c5d0f3a 0x164010827b048a 0x3734151896f07da 0x1f844b1869f0e12) (w 0x184c216881b0f66 0x24240dc42cb8aae 0x34747f2894c88e3 0x153e414861b0a13)) (q (w 0x17a633f8a351779 0x29342e88bb11a15 0x20ac4e885f10d2e 0x163c2a780230bd2) (w 0x25cc1dd84c71042 0x2bb426b840f19f2 0x136441486a709a2 0x35bc5e7454f9032)))) (q (q (q (w 0x2bb44a6863f0c6a 0x311c41284d70ac2 0x208426c88291032 0x136444988288bd3) (w 0x182457588248c13 0x2bb426b84d9086e 0x122422a46099042 0x17a42b084d11032)) (q (w 0x15d2244c60909b2 0x1f843218963155e 0x207c353858f129a 0x20a45768427096a) (w 0x20aa2bac02309b2 0x17a64148b7d0f86 0x155c2f485751049 0x135c41084890046))) (q (q (w 0x12264118aed09b2 0x35ac05f838f1449 0x3f1c70a8fbd0aa6 0x136430d85651c16) (w 0x1034509843507b2 0x2bb440c848912e6 0xa940e787968aeb 0x1a7c21a8fbd0aa6)) (q (w 0x20642448973081a 0x25ac33b443595da 0x2f3c513862d039e 0x1aac3b4880d1056) (w 0x10d44128d650aaa 0x1a7c3f089830f32 0xf6441184d709b2 0x284c041843707fa))))) (q (q (q (q (w 0x2064268848912e6 0xfc2ba802315da 0x11242a78824886b 0x10d626c8819086a) (w 0x3d426c8d4d1051 0x20847f984350886 0x20a428480228913 0x208426884d70912)) (q (w 0x17b4507448989b2 0x2bb426c8489104a 0x154c0e7893e8913 0x17b430a84d91052) (w 0x19043e6450995da 0x20ac27f86a10046 0x163428489d115c2 0x20a457684d71982))) (q (q (w 0x8a284c48909b2 0x20ac4058c951466 0x27446d88ae10876 0x1f0c011454f8a2a) (w 0x31a22bac4d91052 0x19fc2ba8d9b098e 0x122426884d709b2 0x105c68545098a12)) (q (w 0x157c2e58a070be6 0x20ac68e85f10d2e 0x12242a784d10a12 0x136441484350886) (w 0x220bc4d715da 0x18fc4e886951452 0x12263e187df1056 0x431f8a290d29)))) (q (q (q (w 0xfc4e885098fbe 0x135c26c8829071a 0x395c1a786388a9f 0x2c0a2bacd990916) (w 0x202c51787e715ca 0x1a7c1c6880d13d6 0x105c411854f1056 0x15d22a7c03f086a)) (q (w 0x18fc2a7881d15c2 0xfc24480230fbe 0x20a457684d7071a 0x10d420b844309b2) (w 0x153e2458ca48913 0x1a142c68a7f1049 0x8a2bac66d0c8a 0x15d431f86410a9e))) (q (q (w 0x2b8440a84d91052 0x1f0434f86c709ae 0x208c244867b0f9e 0x122440a835f082e) (w 0xf842458de68a9f 0xcba1f0c4d709b2 0x1a5c40585f7145e 0x2bb451c835706ba)) (q (w 0x122440a84351046 0x53426b8ae1082e 0xfc2a7882b07c2 0x2e640008828865f) (w 0xf8626b89d109b2 0x37544058a2f0fcd 0x208c21a826109ea 0x136441486a1082e)))))) (q (q (q (q (q (w 0x122440a84f586be 0xf84415832f103a 0x1f422a7c553039e 0x13fc405802306d2) (w 0x135c2a785151b62 0x122440a84d91052 0xcbe1f0882b065e 0x2092244c6410c89)) (q (w 0x1364414854f9126 0x1a1a2bac32f1042 0xb245cb835f093a 0x1ed433683670c4e) (w 0x1d2c4a087c10f9e 0x20ac35086410cf6 0x203c011855707ae 0x20a44108427102e))) (q (q (w 0x1a142eb8a0e86cf 0x1f3c2ba86a106be 0xcbc40a86a10cf6 0x13d22e5c4d91052) (w 0x207407a8553039e 0x20ac2e5863f01e2 0x20541b385610886 0x208c21a832f0aea)) (q (w 0xf5c26c8aed082e 0x15d426c832f15da 0x20ac35087de81e3 0xd9e26c83e11052) (w 0x2dcc31b82c30219 0xd9c31f86410046 0x3c41f0882b0d42 0x20a420b832f0ac2)))) (q (q (q (w 0xab43f340f189b2 0xcbe01f83b0821b 0x17ac64c8b2309e1 0xec63b5860e86cf) (w 0x350401143e19962 0x262c1c9896e882f 0x27e09e809e886b 0x374227ac9430045)) (q (w 0x38a22bac45d00f6 0x8a2e5c2cf1c6a 0x23445045e99bfe 0x444456408d8fe2) (w 0x149c1354609904a 0x1a7e08480f084d7 0x20c422d46a182fa 0x143a318c6310d4f))) (q (q (w 0x115445046ab8a4e 0x18f631e80228def 0x18f2015c02b0045 0x188e23585550c46) (w 0x8a389cc950045 0x2740df46cd8d9a 0x1e7e34f8eca837f 0x9aa3e6ca8b0045)) (q (w 0x297435f426b8a72 0x201601f88c31326 0xfd4413c03b036d 0x211e364883189d6) (w 0x1f7c2cd868104ad 0x1d2c4a3839311fe 0x166e01f867b0f4e 0x65c68a864d0fbd))))) (q (q (q (q (w 0x166c0ee85170e82 0x19ec39587cf08c6 0x20bc41b883f008e 0x128c01f81d514ba) (w 0x2d8c26584271fd2 0x1014423861d1e9e 0x1fe436483f509b6 0x185405e819088c7)) (q (w 0x34e45b184270876 0x101427581b70a2a 0x20ec26d884b0946 0x73c42381d51e9e) (w 0x6461fa84630d92 0x2d407b86cb00ed 0x34f4236827b00a6 0x1afc0ce819b0d12))) (q (q (w 0x1cac1b9851b1892 0x1dac33d87cf0db2 0x1b1460e8de11036 0x54c4418115109e) (w 0x27437e4053807e 0x26a445b4077807e 0x1ffa05ac8ef11c2 0x157442940f783b6)) (q (w 0xfc34e419b90d2 0x1fac0ec87e684f7 0x78c0ed880c8b37 0x7f438a459b8b36) (w 0x249230ec1ff0402 0x19044a0467b9d02 0x140a344c03f08e6 0xcb234ec1650806)))) (q (q (q (w 0xa6c0a1432d82c2 0x50e01f8213059e 0x8a35fc97d11d1 0x157c32a46cb940e) (w 0x122e24580228cab 0x8a177c61b05dd 0xb7c01142dd85ba 0x196632c802285bf)) (q (w 0x8a31bc6370045 0x18e401146358c6a 0x157e2af80228c73 0x159236cc9a10045) (w 0x18bc01145658c36 0x18b631680228c5f 0xbb21cfc03f073d 0x194401142ed8c36))) (q (q (w 0x195e32b80228ca3 0x19ca338c03f0ce1 0xfc3364673807e 0x120624080228cdb) (w 0x8a242c4850045 0x123c01144918922 0x183601f860c891f 0x1a1a342c03f0d09)) (q (w 0x186c1754687807e 0x194e329802285d7 0xe6a172c2e50045 0xfc3d7439b807e) (w 0x1c5601f87328dfb 0x158a399c61b0f8d 0x2cfc01145638c36 0x1f1e5de80228f5f))))))) (q (q (q (q (q (q (w 0x8a3ecc03f0fb1 0xfc3ed481b975e 0x211e5dd80228fb7 0x1f2a427cbcb0045) (w 0x21f401147cb807e 0x21f6634802290cb 0x8a441cc6f0045 0xfc3ef4891929e)) (q (w 0x1d2e01f874a8fbf 0x22023f0c03f0fc1 0x2cf40114881807e 0x23865f3802291b3) (w 0x8a43ac03f10e9 0x186c65b48eb98da 0x2426677802291f7 0x8a277c61b09dd))) (q (q (w 0x351c0114915934a 0x24b630d8ca0924f 0x317a3f1c03f0fc5 0x366c01149358c36) (w 0x250e6dd8022927f 0x8a4a7c03f1b69 0x333c011434b8696 0x25be01f8a8292d7)) (q (w 0x8a4bece050045 0x30f40114327864e 0x26966ed80229343 0x8a4f7c03f1c11) (w 0xfc1294a079bb2 0x92601f824884a7 0x8a4a0c03f1281 0x28140114a0b966e)))) (q (q (q (w 0x283e6d38022940b 0x8a512cba90045 0x39740114a2796e6 0x28d663980229453) (w 0x1992331c61b0cc5 0x3b1c01146658c36 0x29fe6fd80229483 0x256a036c06d0045)) (q (w 0xfc775495b807e 0x1b0636080229507 0x8a544cedf0045 0xfc75b4a8b9936) (w 0x257e01f895e953b 0x8a557cd870045 0x2e9c0114ae599c2 0x2c767a1802295e3))) (q (q (w 0x8a195c32b0045 0xfc4b64b239e36 0x2c9e01f8f2c92db 0x147a4bcc03f12f1) (w 0xfc4c5451f807e 0xad601f82b49317 0x263a375c03f0dd5 0xfc6c6498f807e)) (q (w 0x282601f8a089657 0x8ba4dfc03f137d 0x3fcc011422f8c36 0x2cd65dc80229663) (w 0x36924b3c03f12cd 0x2c040114b37807e 0x2ce630d8e989603 0x120a4f3c03f13cd))))) (q (q (q (q (w 0x186c3ba44838c36 0x2cee30d8e0a8eeb 0x357259ecfff0045 0x186c1944b3f8c36) (w 0x2d0e80180228653 0x178a07ac0f50045 0x70401145e3807e 0x2d2e7fa80228383)) (q (w 0x7123d6c03f0f59 0x1b8a0e2c023007e 0x186c3c746e3807e 0x110630d84408f1f) (w 0x29a23cbc03f0f2d 0x3e8c0114a69807e 0x226e01f889a969b 0x8a597cb2f0045))) (q (q (w 0x21ec011403d807a 0x2d3e67a802290f7 0x1bfa285c03f0a15 0xfc10946ff807e) (w 0x225e01f88968427 0x8a00dc03f0035 0xfc2d74b519b0a 0xe5e01f83968b5f)) (q (w 0x11a2309c03f0c25 0x186c68b4469807e 0x27de01f89f696b3 0x1d8a190c3210045) (w 0x186c6b047638c36 0x16062c0802296c3 0xe1a2bcc61b0af1 0x1eac0114387807e)))) (q (q (q (w 0x55e01f81568f57 0x1e4a5b3cd430045 0x274c01147938c36 0x28fe51f802293a7) (w 0x286a4f2c9e50045 0xfc53a4a1b807e 0x28ae01f8a2a94eb 0x254a522c03f1489)) (q (w 0xfc36f4953807e 0x137601f84dc8dbf 0x8a4e0c9c10045 0x1a2c01142e785ce) (w 0x2a4e01f8a928d17 0x8a27fc4ff0045 0xfc2d5487990f2 0x2a8e55180228b57))) (q (q (w 0x8a457c03f115d 0xfc51c4b699d0a 0x2a7e54f80229473 0x2c4220fc41f0045) (w 0xfc5334b11807e 0x23ce30d88f294cf 0x2c120b9c1730045 0xfc5284b058c36)) (q (w 0xb8601f82e094a3 0x95a581c03f1605 0xfc51d4257807e 0x1cf601f873c9477) (w 0x165a30dc61b1561 0x2b340114597807e 0x33e01f80ce9563 0xb2a4d8c03f1361)))))) (q (q (q (q (q (w 0xfc28442cb807e 0x2b367b180228a13 0x8a01fc03f0869 0x264c46140238caa) (w 0xf8628d83e0886b 0x19b232aca550cd9 0x17dc4dc49938c82 0x3c824dcc6970d2a)) (q (w 0x22ea5b5c7e10aae 0x2bc2234c8b708d2 0x22fa5b9c3210ac2 0xe1a5bac8c10492) (w 0x1b1c1648a2305f2 0x3e7c44e4a239572 0x1f625bbc8c1117e 0x2dfe4568b7d859e))) (q (q (w 0x1f7a5c0c2cf1489 0x2e1631c8b838c7e 0x22ca5c3c38d10a1 0x13644588ebd1466) (w 0x22c2519c8330a2a 0x44594b898f86 0x136c07881df1712 0x13644588a331066)) (q (w 0x2c9659284ee9467 0xedc209852f09dd 0x2e2e7a787f089df 0x2e360ef81e11026) (w 0x22b421b84650ded 0x27443f88441126a 0x13b42758b631e9e 0x125c3b280b30776)))) (q (q (q (w 0x198451988a501d6 0x229424b87651806 0x2272232ca3301d6 0x28dc3958465112e) (w 0x22c2232c833171a 0x198623285270002 0x1fc45e98d9f0739 0x1a5c0f789f106ae)) (q (w 0x1c9c241817d1142 0x73c3308af709da 0x11942938b250aa6 0x125c3b28a370e56) (w 0x3ac25d8a3301d6 0x77c33046f79466 0x120c5b188131066 0x11945198527126a))) (q (q (w 0x1fc405c839c8cc3 0x73c0f7845106ae 0x275c0be88a10d2e 0x2bdc27687270906) (w 0x1cac3a886f70cc2 0x2c941fe8a37092e 0x2e651984650a4e 0x19d43708c771151)) (q (w 0x228434885650b5e 0x2bdc393848309de 0x149c59280b90cc2 0x2e651980eb08ca) (w 0x22b4283894f1a29 0x1d045478bd3113a 0x16bc1de88511152 0x2d640a688a10a96))))) (q (q (q (q (w 0x21ac453850f0906 0x1b8451b872b113e 0x109c25f846f08d6 0x1494276881303be) (w 0x1d9460188a515ee 0x20cc51980eb092e 0x1fc415687b088cb 0x20cc2928b1f03be)) (q (w 0x229443a8a0089df 0x13b4409817d09de 0x1f3c419846515ee 0x1b1c24b8771146e) (w 0x28cc05c88b31572 0x2e605c88b31712 0x11962eb86191159 0x12e40a690051141))) (q (q (w 0x11ac4d387f11886 0x1d9460184bf114a 0x14ec40984970d8a 0x2bdc27680eb1da6) (w 0x2e43e188b109b2 0x117404644b990a2 0x1b8437e83bb0106 0x3ac05c89a710a2)) (q (w 0x3b4c3f881d709b2 0x2e442884d9134e 0x3cac2a5408d9026 0x11ac452850f029a) (w 0x125c3b281a11806 0x14f442880eb1da6 0x2e425c88b31026 0x186629e800089df)))) (q (q (q (w 0x1fc40eb808d1162 0x12e445984ef145e 0x3cc440988510172 0x23605c84b91166) (w 0x300a0ebc1e912c9 0x2bcc04644b995a6 0x2e2445944ef8172 0x7a4277853d1ede)) (q (w 0x20ca046c0b9011a 0x2e6409853d03be 0x2e605c81e11715 0x2e6405c853d1065) (w 0x227404681c48173 0x3fa445288b3071a 0x75442881df1026 0x20cc0f087f10172))) (q (q (w 0x11f623e8b6289df 0x2d8a330c0e90c71 0x288427746f780f6 0xb0c31c49359732) (w 0x22cc2ae8a009443 0x204c0ec88510172 0x11947834935926a 0x24d4152839303ba)) (q (w 0x22cc44f886b114e 0x1cac3e788b10172 0xfa41fb84e9146e 0x13bc5cc85151b62) (w 0x2d240b2801a8173 0x227c43588a70216 0x315c28041dd8172 0x3fc0878b5308a2)))))))) (q (q (q (q (q (q (q (w 0x16bc428846d08ea 0x229c0ee89f10786 0x1b3c395881310d6 0x1d943a886c5146e) (w 0x43e45484970ee2 0x20c428817d0df9 0x43c450845d132e 0xfde07580b9083e)) (q (w 0x2e4428817d13cd 0xcdc65988ac88cb 0x109454388a1021e 0x22ac0758465013e) (w 0x229429e88b307ee 0x3f7c1f483f10a52 0x303404685530a2a 0x7d46e78a2f1ede))) (q (q (w 0x204c0ee8b86813f 0x28dc367872b01d6 0x14a445284970d8a 0x7d46e78a2f0aa6) (w 0x277204fc09f113a 0x27e04f87f10172 0x2b3a087c4131695 0x27f434241dd829a)) (q (w 0x29c442443378e5a 0x18fc29e87df07ef 0x37742fc86970d26 0x184a232c44f0bf2) (w 0x319c631446d8e22 0x1c46045897889df 0xcba49ac9630fc1 0x20e641c88b706ba)))) (q (q (q (w 0x11942fc85ab0c29 0x27c61548f7e88cb 0x129a500c4e101d5 0x36544d94a33854a) (w 0x2b3e4ee880694e3 0x2bce0ea815300ed 0x2ae20a1c14313ed 0xe3c05c4b258e36)) (q (w 0x2e1e1c985ca96b3 0x13f44078b531031 0x47c08885690c86 0x259c3ef8771022e) (w 0x13f623984970972 0x30c09e80610399 0x29c27e40618102 0x3f7c1f4830700c2))) (q (q (w 0x2bdc1fb83f90cd6 0x101403a86c9039e 0x115c57686c916b2 0x1454293853913a2) (w 0x300a030c9f90a7a 0xc42040c473087a 0x394544413d844e 0xfa64be85e91686)) (q (w 0x14946768c9715fd 0x122c26c8aed0f8e 0xfa421ec9430bd2 0xf7c598856088af) (w 0x115c24584cf09fb 0x4cc2a588508a4b 0x53429280ff0172 0x19b2292c48b0a1e))))) (q (q (q (q (w 0x293c4a385bd0c0e 0x22c444b872b0e5e 0x15f430888ad09b2 0x103420983e51156) (w 0x18fc25783b919da 0x133c419863907e2 0x38c4b580e9113a 0x1bc292886d1646)) (q (w 0x2e45a5850f07fa 0xf9622b85550916 0xf9222bc63f1441 0x3470343e59396) (w 0x11bc25089408a4b 0x67e1f7819e88df 0x1d2a1f7c2fd05d5 0x1cd40cb46078f6a))) (q (q (w 0x17645b546439572 0x25f63a787e090db 0x1c424fcc5291cfd 0x1ee441642b18562) (w 0x1fac15685510e23 0x39c0178b790276 0x1d2c3b0891e805f 0xbc07f846b10b2)) (q (w 0x12fa017c38b10a6 0x1324017413b95a6 0x405c4bd8454805f 0x247e3b388c28aa3) (w 0xbc07f8d370df9 0x166c57c8dbe92f7 0x5a510c0e70d92 0x288409481231b9e)))) (q (q (q (w 0xbc073897b03b6 0x125a00bc7d30992 0xe2c014402f8512 0x4a61dd802e8247) (w 0xe72091c12308d6 0x3fc091428995aa 0x4fa00bc017099a 0x5e00b80e7006e)) (q (w 0xde4988fc91275 0x218a00bc4c9002d 0xe3c00b41238ece 0x13262828e48827f) (w 0xeec26684c501d5 0x125c3b2846b01fe 0x5c09f81cb08ba 0x4fe592830e802f))) (q (q (w 0xd92266cd4908b5 0x5544af86ad06c2 0x89c5c082cf02b2 0x44418741558442) (w 0xd862978af682b3 0x474285893d0f91 0x131c093436583aa 0x1f261c5889e8a5f)) (q (w 0x1b9e466811d0dcd 0xe9c1d182610c25 0xe3442a497b916a 0x293e6a584d29443) (w 0x183c55d8f3d05c5 0x16344b34b438b6e 0x175c5a188db0c22 0x16dc3078abb05c6)))))) (q (q (q (q (q (w 0x32ec0bc81a69687 0x2de67a4839e96a7 0x2aae1d283a71555 0x2e262af8cc5083d) (w 0x2ba24bec97d0bf5 0x2aaa574c3a50746 0xf3c57046078c0e 0xe844be4aab88aa)) (q (w 0x474017497d8746 0x23325c6c3a50742 0x2d0c46a8b8d0952 0x2e3e4be88ca971b) (w 0x2e465108b8d971a 0x6ac467807d106d 0x37c07488d90f5e 0x283c46e83b905d2))) (q (q (w 0x119414182851336 0x2b5c1f382590436 0xc1c1d186cb09de 0x23545c888b50abe) (w 0x17b420f407d9686 0x181c5a188d500fa 0x1f41c688b480fb 0x15ea03ecb8d10aa)) (q (w 0xe9c1d08229126a 0x1f603e828391a6 0x1c92142c6530771 0x118a277c3a70742) (w 0xd5c1bf89b7071a 0x2882231c8d71452 0xabc150830f0366 0x205a329c07d11ae)))) (q (q (q (w 0x76c0ec87f51e9e 0x26ac1c68855102f 0x175c46e846311b6 0x1f843cc85bd0ed2) (w 0x1f446b83a70746 0x73c7b787f888c7 0x20de1ab86428ff3 0x1da42eb88dd0d26)) (q (w 0x1f8431f87990b7a 0xe9c1d184631282 0x1f446b82af074a 0x18fc030869488c7) (w 0xe941d389411356 0x16f646d807d11ae 0xe941d386411281 0x237441b85bc8d27))) (q (q (w 0x235c15788db0d26 0x136437345bd80fa 0xe3442a874b0ec2 0x194c4c645bd8b7a) (w 0x1e2c39a87090e36 0xe9c1d082291746 0x19b2373c07d11ae 0x163417c860d0f52)) (q (w 0x87c1108b510d6a 0x1f446b887311a2 0x32f41238e6285f3 0x2dc2c687f516a2) (w 0x1c5c0418a490c1a 0xabc18386530542 0x73c2af807d11ae 0x1b9c46986cb0bae))))) (q (q (q (q (w 0xc2c15587828ca7 0x1c0c4a889bb0f4e 0x175c37782f90ca6 0x96413a86cb04ca) (w 0x1c002887311a2 0x1f446b82af0662 0x1646a86e711a6 0xb0c31b863f0ce1)) (q (w 0x26ec4a3855f0616 0x237431f8bce800f 0x183447f866d0bae 0x87c5a88c8f0b1a) (w 0x25444a387a7000e 0x157c03e88d70e06 0x194e4a3867285f3 0x94405b80c90fe9))) (q (q (w 0x20c5a88e430446 0xbe414e829f043e 0x1f446b82af000a 0x236c37388d30abe) (w 0x194a002c1cf11aa 0x1c10f8b510b1a 0xabc00281970e5e 0x1b9c469807d11ae)) (q (w 0x19ac4d588d511b6 0x2b2a002c07d11ae 0x18342eb86cb04ce 0x157c4d2858d0b52) (w 0x85c78885b8800f 0x1c5a88cbd043e 0x1e9c00288db0656 0x235c1578307146e)))) (q (q (q (w 0x1646a855f00fa 0xa0a003c235082d 0x1623185bd000a 0x65e3fa81ef13ad) (w 0x11440478b1f0fe9 0x1f844be874f10aa 0x110c1d183a101ea 0x215404781968447)) (q (w 0x25742fd845111ba 0x13bc3c489630ea2 0x88c1f4855f11a6 0x235c18383a30742) (w 0x144bd88d500fa 0x1f600288b50c0e 0x23e00286071169 0xe843a587610979))) (q (q (w 0x88e4668197874a 0x157c7ac407d80fa 0xbe62af803284a3 0x1f446583070506) (w 0x144bd88d5011e 0x1425e88cc800b 0x161d283a115a6 0x286203ec3b115d1)) (q (w 0x232c0bc809d0a8e 0xe3c206872910aa 0x2bfc5a588c5029a 0x122c57689cb15c6) (w 0x122c6408005113e 0x1f22047c005113e 0x23c1114283800a 0xe8e1c78854811f))))))) (q (q (w 0xe3c42a8bc9171d 0x23e0478005113e 0x23c4be8a631195 0x227c1c78855096a) (w 0x2cc4466408f800a 0xe2c4bd408f811e 0x23c46a8005113e 0xec65c48acc811f)) (w 0x2abc5508f9b1ab1 0x231c55f16f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102985855008),(1,2312459644815663473045341129138190),(2,548919),(3,8671010155020405497970),(4,14794586003383372562438),(7,98967590600839),(9,98967590600871),(10,626446022704158281875865084041),(11,14161666199),(12,136903090692231),(13,435608955238972840954431149745904334061578),(17,1121525515335147634),(19,8855279415932480438384),(20,14362820694),(21,8634062631926278717554),(23,47834259308566),(24,16711901344),(25,1040455773166624950),(27,747791954910496507633370128401),(29,121509457936414),(30,616562451916671906465533198450),(31,265735470309449754),(32,7637776292119451017247),(33,932333094064758919),(34,139104395845792),(35,47758325767883441664434204),(37,455612715245090992391564951686),(39,1139543211641249949),(41,37782289562233528018788381),(48,139103052914721),(49,8892398125847945208020),(52,1292580927314640918),(53,132505043935377),(54,986406527370879090),(57,1288047087694594065),(58,85772108693537),(59,43432857034778),(60,1139531116342124698),(62,50032275841055),(63,111611974123661),(64,4243165518152532705302),(67,1080947483117223969),(70,12214755382),(71,14697775171),(79,12215099446),(88,131952066560054),(89,1540294300586926150),(90,76170370343981558425452575),(92,12214255649),(94,113811332997265),(96,121509928083591),(103,409868250168680467),(104,175934544412704),(117,14362787926),(120,14429650968),(121,8670960626971792859293),(122,995415378846400626),(123,1035907085977788447),(125,69521278119894782356971552),(130,1288077327485624345),(134,83572547788824),(135,8670960626972464095346),(145,131951998795806),(146,64987511238522682488291475),(147,126458200121478),(148,109407246106646),(149,8634116679520659103951),(154,9298240006262598221958),(155,968389382498607239),(157,5839142934),(158,1396146124410241031),(159,3691298838),(160,8855419042361449373723),(161,4243016879569862082582),(162,10268844173),(164,1121528813870399670),(170,2332742053813929896458838541090845),(171,270233571908861969),(172,1396163716931960857),(173,1396179110094872614),(180,122407096840672632358789126),(181,9335110971468507898056),(183,1825580289944514897476308764278790),(185,4685796232327918672635962653196402),(190,963870386419859479),(192,8671010166567827783815),(194,76473450479738995382894798),(195,1058466873409265803),(196,103367400792108542871592982),(200,10604478497),(201,508936997013020697),(203,712771),(205,11807051216545395376158),(207,1612345298024849481),(208,1540278906819698713),(219,14765203601),(220,1288047087694594070),(221,1288047087694594062),(222,1288047087694561294),(223,10551947481162623213590),(224,8634067138824910782578),(225,32040297801453765893636102),(226,563012631691485213),(232,8855148809893817745441),(235,14698143901),(238,85214298890254),(253,80273610948643),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(262,837755302798901281),(263,14905419600110310195234),(264,92918531571846),(265,517946396431958042),(266,99515601338502),(270,194621209362531),(273,1753155),(274,1396172513025007638),(279,1135039062928728179),(280,1139543210634190880),(284,100066833784966),(285,8486340029207381065789),(288,7302553858654636807934968194465862),(289,14832754830),(292,517972787932479526),(294,170436315242534),(296,8671010166567828144242),(297,414381198463688733),(298,5801393134317497642352485331558432),(299,20771641885508445931559944649900884002),(306,10994736881380184383498),(308,886401642377635721902182555727),(309,1139539364089143503),(310,102266125508746),(311,104576031409769848825667615),(315,9187564045424532250829),(317,21475762236),(319,1288077324264357913),(320,1139543212648317114),(321,1531971),(322,1121531011081502834),(324,1441283831818059808),(325,76473745654661373983580336),(326,136905372786861),(327,623988277582909994478114914452),(341,1657391190910009385),(344,508963386432938001),(346,175924612169745),(350,139104396075177),(352,37781108803955435071840278),(357,168799163856272483143475468785030770507810),(362,11289668611578937106450),(363,11289920813158069854226),(364,34760011924705550136696863),(366,100617462112370),(367,102816485367922),(368,114859759342610678390005820),(369,199027308986435),(370,100617327632498),(371,1098998718152204402),(372,837769598330101906),(373,837769598330101875),(374,819754100241612915),(375,837768498751094899),(379,8855473046524315656291),(380,8671010164368804855922),(383,134702188298408),(384,927827290380050463),(385,1135043461982617785),(386,1080977172481572918),(394,9187582057624823603383),(396,139103993290967),(400,9187564043223428407410),(403,9187577556224219463794),(404,1139547059864838259),(405,9335174026812368273522),(406,856757880895007686586643243027),(407,491552),(410,265742616732360726),(411,1445724207648178236),(416,3948013107173992423450),(419,7637843856559558606982),(420,65894353330339971014918343),(421,9335070435223637811314),(422,86871082917903),(425,100616858067082),(432,139104932831451),(433,11585118260682304167978),(434,391845606865494045),(435,9335169526511544483992),(442,2515266397298923014271456770277404),(446,1139535512979595432),(449,3948013091777675517969),(451,63779392602162),(458,16979845277),(459,37783175096029308653264927),(460,1116978477884399644),(461,21475328032),(462,175925887369248),(463,21475229728),(465,12281471006),(469,129207784546474),(472,8892389116448727548018),(479,121509928083654),(480,127006882013353),(484,12027664488512367419398),(485,12027736550504451858438),(488,113812943519879),(491,1139547061341700301),(496,4612167953620597448730),(497,9298212975317508284491),(498,986406528108871734),(499,1062978719843827884),(500,8338914727845095194738),(503,851282596369686643),(506,86871888756769),(507,1139547055636545569),(509,9298240006267967348906),(511,2028466291749516073564784185065478),(514,14362001441),(515,12175256455500821782538),(516,262471398731836522570574807046),(517,12175328519691929477130),(520,66800678634040638034854036),(522,132506923385005),(523,1058472919313989746),(527,129208120082546),(536,199018786078797),(538,1080966175620202557),(542,1017933926738911346),(543,129207046365387),(544,1139547061341495411),(546,66499000698567076326113426),(548,1117025214511374543),(550,1135020366264647741),(551,16980582433),(552,1504245711217672206),(555,115456573587507),(556,113813011087375),(561,9335137998015349317746),(562,16980517037),(564,65894058065284569856688170),(566,56826413405896541832233034),(567,517967839459205205),(568,26125345419253054536899987026500122338348176130054),(572,12470404365078758055954),(573,12470512451469814947858),(574,707149814161375377),(576,118211795902578),(577,1067473522573025395),(578,120410819158130),(580,4612231017211802509372),(581,120410953375858),(583,118211661160562),(584,120410684416114),(585,16980304032),(586,13873068562593222631478),(587,428),(588,11585690271164783878194),(589,226515569549344),(593,981871590655082529),(595,4026925088),(596,129208120172751),(597,9187564043223227007144),(598,132506722214088),(601,1103480874954039442),(603,8523413693780991590568),(604,63228026216470),(606,188022327492678),(607,188022327492630),(608,1049465171377447046),(609,188022327394326),(610,1540278906820018198),(612,995413179554685074),(613,1134992876326101023),(614,9298244509318241706126),(617,16711868620),(622,36574286205931623916429337),(623,14430077081),(626,1040445325591035990),(627,16711778457),(634,1139547608681250930),(635,16711409821),(636,287),(638,8375808215993386328178),(639,1040453024588947570),(640,1558296054712582170),(641,1558295504352788506),(643,32438814507037),(644,9335043396029996269689),(645,175925820121117),(646,11438062316066542846002),(654,113260302041103),(655,43432857034774),(658,1040455772025569427),(663,126457998794886),(667,9298244509318174711965),(672,139103053611165),(674,856757874586225719177164103711),(676,927828394321231905),(677,17594266632214),(678,8389091360),(679,1080947481573646360),(680,968390482010357899),(684,194620672491619),(685,194621209395299),(686,175930249535536),(687,129208120270962),(688,15705358563),(689,15436898419),(690,15705333875),(698,62569475050789542951002254),(700,139103992750195),(704,70730241089731879131857010),(707,68723436552224),(715,62565896143685233074757654),(717,86871620321313),(718,277330306866150144393750085666),(719,13282196226605859799080),(725,1450016),(727,56630687948822),(728,1540278906819895327),(729,8892393622246237094026),(732,3221569574),(741,94912114339021036592750641),(743,11878613030),(745,129207314784410),(750,5801279234161443803774831741747232),(752,1612416773058781282),(753,56628540162062),(754,75264524660099074420359198),(755,14905473674646081077292),(756,1017933926738837618),(759,8855405529915917942896),(761,1139539913509404845),(762,1058472916629209118),(765,1504245711217672223),(766,1121528812595151024),(768,1117025214175879373),(772,8855256894083166822423),(773,21475098641),(774,1657386792527921200),(775,416),(777,58830449360938),(780,139098757996576),(781,9335169526511544524915),(782,30238918754318),(785,97863179329587),(788,122105197404644304371384354),(790,134705409843314),(791,134705409581170),(792,76171477306278366437564558),(793,8892389100503594000522),(794,134155586912370),(795,134155586650226),(796,134154512908402),(797,1338782651207984607975840436797446),(798,124258908258418),(801,491568),(802,563013732679901244),(804,282270278373146871828672757766),(807,921139219441970303187357696050),(808,139104933027954),(810,1693485962854604916),(811,139104664330354),(812,139104664068210),(813,8634058125027780444298),(814,1549697656571709014030),(815,1116979572227964958),(816,1098993768202395762),(817,9335169523759611019379),(818,626472622134709627167352127603),(819,1035952723563503758),(822,206716307144808),(823,136899802103841),(824,25233924212),(825,25233924200),(827,1040449725517127830),(828,76170812840636257952587798),(829,9150666053128802877545),(830,8892389103253648261258),(833,9335169526511544615112),(834,1711436585663037500),(835,1711436585662906428),(836,4612231017210795745367),(837,9187537018878160076914),(838,9335156003616356540603),(841,68727597850691),(846,12765556771658379026443),(847,968357486459609111),(848,6715326495137976279063),(849,8043618172539943247899),(850,175930249535520),(851,623996742093032377856529334414),(852,1085497260689489952),(853,139102919475354),(854,14351864145614343323654),(855,120410415939723),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442300355490579888528234397714),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,1080977169931173903),(864,1049459124130234482),(865,16979845273),(866,3514655),(867,3547451),(868,86871888822305),(870,1139547609016713330),(872,393248),(873,3514649),(874,10551803340134145040398),(876,842271545871089778),(877,3416349),(878,3383583),(879,409860003831472142),(880,5839044630),(881,72544035498893657992978474),(882,138554572242993),(884,981871590654828571),(885,32987429388305),(886,3187043),(887,3186987),(888,990912328437547147),(889,1035927979517337616),(890,1630362445917470779),(891,86321931624589),(894,17594266599438),(895,303),(896,9187537021077988958408),(898,170436315635767),(899,1035914782559559695),(900,3547439),(901,3186995),(902,1540278906014588953),(904,86871686496284),(905,71335294367430789385797746),(906,216190376380383246),(909,3547447),(910,8486213926214093299735),(911,13208332681419566997559),(912,136905372278929),(913,806238351946498182),(914,1612345298024710199),(915,136903896195275),(920,963857191877664907),(921,1062974317032202355),(922,3547457),(923,8855274911783164182555),(924,2028471242300489109506482273075206),(925,3318099),(926,4612167953621134778447),(927,80273610948709),(928,15052993570294320398402),(930,235851083202582),(932,1080990366620844071),(933,420),(934,8523382168583599734931),(936,3514703),(938,927828394858102817),(940,1035908187906162790),(942,136905372336297),(943,1040451924674601102),(944,3449175),(945,9335038907277064642675),(946,3514711),(947,925728),(948,13356005721448725102666),(949,3416411),(950,132505379897520),(951,2312442300355490579888528234397719),(952,3514715),(954,9335169526510470668403),(955,1080944184179867760),(956,10551893424771143295001),(957,1116972981198831736),(960,2914833282518483197974),(961,2312442301262406305528384630046738),(962,8120565792),(963,9335174029561348718773),(967,9298276019114752237646),(969,8080637785666051260531),(970,3449191),(971,29058531360),(972,3481963),(973,1693488158186807399),(975,83566574952471),(976,15089999657227509891106),(978,1053922586415644778),(981,1139531116543623282),(982,50583642456090),(983,1017933926604423282),(984,68722698223645),(985,3416435),(986,3449203),(987,1139543212379840688),(988,1286297),(991,10551929453568162258970),(993,8389599347),(994,16979853469),(995,9298276030116244635762),(997,47833453879327),(998,8486470661086043594866),(1000,563016481593065532),(1001,113812742324363),(1004,3691397142),(1005,47832447205401),(1006,139104395952301),(1007,991348),(1008,424),(1009,517970588104056911),(1010,68727597858920),(1015,1139539913106628796),(1020,16711401505),(1026,8855274911783164182576),(1032,120410953302163),(1035,139092717477919),(1037,1139547610761887858),(1043,900806797161537566),(1048,711654513299431454),(1052,927843788289327136),(1053,14698152089),(1059,1121511768218574962),(1063,139104060350578),(1074,1139542662825287794),(1078,4612203994514123972650),(1080,837749804301860922),(1082,940939013525403965817992208413),(1084,76473450461718548955234418),(1085,1139547610090717298),(1086,76171477279255118197964914),(1087,539769060099315557196938428422),(1088,32438948806682),(1089,1139534964968824946),(1091,98968060395688),(1093,13758627997),(1095,761889),(1096,1058473471284658290),(1097,8121098343),(1099,175925820129309),(1101,8782530966338483356790588807725070),(1105,175929444237344),(1111,335904),(1116,68723436568618),(1122,1053963273782313099),(1136,124259109585010),(1141,1062978720179503218),(1144,1441220607818858525),(1145,1666451723256750181),(1146,206716575621235),(1147,1441218403963764753),(1149,579422437386274564424498511987),(1150,1062225097152077373564198781040),(1152,981871589849776161),(1156,1139547609620996210),(1162,9003029041347177382002),(1167,131953878056992),(1171,986399381619105906),(1174,1058466323318284403),(1177,14765252761),(1178,359),(1180,196819561537603),(1181,1360149212691685393),(1182,2629919),(1183,74962256311735308865028210),(1184,63779392733266),(1185,15168348274),(1186,86441553801713007995387935),(1187,3449209),(1188,3088705),(1189,33853797224871843798065186),(1190,66528239034471),(1191,175925820301344),(1192,3383599),(1193,113648177664750485859344414),(1194,86446239720617418101612558),(1195,10551947481162623221791),(1196,13893189647),(1197,32989308665882),(1199,58827899101234),(1200,9335151511563212128460),(1201,3481959),(1202,14698152093),(1203,991336),(1204,68727060520992),(1205,990912325082046578),(1206,517972787932512298),(1207,270242368740130830),(1208,13893189703),(1209,127008023109834),(1210,9150666051479267770566),(1211,16174678125),(1212,56628540211214),(1215,927827290380279867),(1216,129206509478030),(1217,3547423),(1218,118211392708743),(1219,1360143716006101034),(1220,927841589400092687),(1221,32989308600346),(1222,21475762208),(1223,2080555025),(1224,10552181672741024563231),(1225,1693422187489157224),(1226,13892698183),(1227,113812742332561),(1228,13892116495),(1229,1085496717980836020),(1230,1360145915297792014),(1231,166033839439910),(1232,76171182131349938308202610),(1233,92487031332919954129707026),(1235,16711393425),(1236,562999985160060959),(1237,8121098272),(1238,8043600154838469697559),(1239,1058472920723611849),(1240,2213875027614258954266),(1241,139104396075240),(1242,711652309847171095),(1243,7583793184),(1244,9335137989766931775669),(1245,3449143),(1246,8043708259925788049435),(1247,517946946456313882),(1248,1017931725836279922),(1249,3383643),(1250,76473450479738995181469876),(1251,3416379),(1252,138555110105268),(1253,14832853207),(1254,1134987379708313724),(1255,16979853465),(1256,16980353224),(1257,1139547609687761010),(1258,1080977170870697999),(1259,16980336800),(1260,3481903),(1261,1121528812594897041),(1262,262161),(1263,204817),(1264,3383607),(1265,138550948626493),(1266,1139531664151781490),(1267,409860003831472150),(1268,1288072926284996630),(1269,4612167953620597465117),(1270,15201252092020609908768),(1271,1441184319573041169),(1272,487304290122605574901487157185215698616354),(1273,2547999),(1274,66498484090639526938230929),(1275,17044175241230),(1276,120410617634973),(1277,139103053766856),(1278,3416445),(1279,136904634491087),(1280,136901412724822),(1281,170427993702441),(1282,1139547610090455154),(1283,8671010163818982113394),(1284,270242368471695374),(1285,9298276030114432434290),(1286,1058470170803470504),(1287,9298276030114096889970),(1288,8486322015906839584791),(1289,127008023109774),(1290,118211393167502),(1291,188030649032726),(1293,131951059501088),(1294,139104395829424),(1295,8892371088853662244999),(1297,517972786523103285),(1298,71032952232058840738758770),(1299,1099002566443196530),(1300,1139547610761625714),(1301,64684246675877802044678174),(1302,8486484121853924925523),(1303,14429692049),(1304,1035930179346415677),(1305,11878760480),(1306,1139534962686836850),(1307,413),(1308,58827899101210),(1309,8389091376),(1310,8633787858466026315806),(1311,9335137998013537263730),(1312,1139547610493157490),(1313,8634112156672665083962),(1314,58827831918618),(1315,16174882992),(1317,16980582641),(1318,1139539913106604205),(1319,1121528813870309583),(1320,931007081019862663705517760542),(1321,321),(1322,16174678121),(1323,1950190589711351839),(1324,8388870173),(1325,118211392684167),(1326,1080950782457413665),(1327,1292580925502439455),(1328,1035947773277192231),(1330,132506923630807),(1331,3948067150369521065998),(1332,517964540790104090),(1333,9335169526511544410281),(1334,1139547053219840016),(1335,2028404386284037923462673126735878),(1336,108208195993507326216429606),(1337,264949393987766173110248816646),(1338,50031738830877),(1339,12765664862997775466522),(1340,9298275992726473170974),(1341,1139543207480066078),(1342,1360145915297710094),(1343,8338874179505261527154),(1344,1085496717980688557),(1345,175925887229977),(1346,9150638968851158327395),(1347,113813010768017),(1348,986406526230118514),(1349,1139534963089514610),(1350,1117021362931564587),(1351,990912328639144095),(1352,10551929466762301792281),(1353,463914196288331787),(1354,11585073225236054728730),(1355,129207784136843),(1356,11437373171306787553299),(1357,129207314800782),(1358,409871001766641678),(1359,1058472916428152946),(1360,1139543212648317098),(1361,1139527816330846322),(1362,8634112154473641828406),(1363,1139543212648267957),(1364,11142315362309506523184),(1365,1040453024655990986),(1366,1139531116342493384),(1368,986406525491798130),(1369,129207314800844),(1370,990912328639144083),(1371,139104060407989),(1372,432),(1373,3416427),(1374,13423075485),(1375,127007486189710),(1376,15053083657681976754216),(1377,1932087675817869326),(1378,132506990731465),(1379,14905446625006609326090),(1380,16175136817),(1381,98967590625448),(1383,136349106503712),(1384,1058466323049865370),(1386,16107307057),(1388,14020088508102268911676),(1389,1080950781652107297),(1390,118211393192086),(1391,837768498281513018),(1392,14832853192),(1394,1139534962821079154),(1395,86871082541087),(1397,1117025214578606280),(1398,1761484),(1399,851282596235452572),(1400,1121520564311597170),(1401,50033080918045),(1402,120410617741466),(1403,2040012),(1404,14698127505),(1405,104576326557677776622018591),(1406,136351858401432),(1407,120410617782426),(1408,1017933924591100018),(1409,29058400273),(1410,8080637760927039635571),(1411,986402131606552718),(1412,1135033560404377661),(1413,1080950781652107279),(1414,968389382498762887),(1415,233649442471950),(1416,16107307040),(1417,1116979579208007713),(1418,8670987641972487307402),(1419,9298239938636793921578),(1420,708174246064032567532456902743),(1421,74962034874235885305725080),(1422,8338910223695174844530),(1423,14765252753),(1424,139104060407869),(1425,990912327095312498),(1426,311),(1427,25233924197),(1428,235851083300886),(1429,4243233078744013463607),(1430,810742502202261534),(1431,76473745587107379573063794),(1432,129207314866290),(1433,1053941280395296874),(1434,76473745650164369412382834),(1435,14020088505352482938909),(1436,76473708761182573218447475),(1437,981902925864427635),(1438,74962293205176722878677106),(1439,8043748803866770071667),(1440,129207314800838),(1442,118211594494102),(1443,6973675491067398676618),(1444,10551929440923711389721),(1445,990912328974811250),(1446,8043744285425212391538),(1447,76473745654662473360932978),(1448,1058473471284396146),(1449,66196068168295132548989075),(1450,8634067138824709456076),(1451,175930249314333),(1452,10670751777),(1453,1135039612953886941),(1454,8523328107792261324935),(1455,136905372786864),(1456,119860928594035),(1457,1671321),(1458,16174096433),(1459,1121520566325100658),(1460,129208120057970),(1461,517973337956999210),(1462,932353985725317264),(1463,1139539913509396685),(1464,1139539913509298381),(1465,9187564044872695849074),(1466,70730646787462470421659686),(1467,886435798775119776134854410298),(1468,1441290985154633760),(1469,1085494518957400233),(1470,63225878470678),(1471,8855256873742201479190),(1472,517972784979566618),(1473,2007161),(1474,115460667285618),(1475,94912114339020486568452129),(1476,1085496718316396658),(1477,1139510771550961680),(1481,5940563244597837381766),(1483,2454431560583041301546289728946210),(1484,1802273),(1488,1441220604195110944),(1489,13208413754460270772294),(1490,1121523315976364201),(1494,1040455772629557383),(1496,129758144356491),(1497,11585037213481465954335),(1498,1058472370632253645),(1499,8671005660219757420744),(1504,1058466323049701515),(1505,1396163716932059167),(1506,8707921672962785788108),(1507,1139539912234213546),(1510,1745056),(1512,103915862712458),(1513,136905372827879),(1519,1414162721943052317),(1520,1035948325181448397),(1522,86441553801710807428620317),(1526,1053962173465329862),(1527,1135039612953886924),(1528,76473745650166570851860680),(1531,4036603679599397980529884507149926254457978914),(1532,13892698187),(1533,16617114724944771795730637837180223498),(1534,104576695564619044209549341),(1537,1540294300586926102),(1541,14765236369),(1542,13758603409),(1544,66528037625888),(1545,132506989830176),(1548,127000640020519),(1551,9298280541963685781725),(1553,9335137995815588044944),(1564,1139544860908806301),(1565,9298240006267967611082),(1567,9298240006267967471818),(1568,8523413693231168536710),(1570,1292596321081548822),(1572,12765709898993713274909),(1576,118211594018951),(1578,7383693401798483610300883088785451),(1580,1666456664415027250),(1584,114852565094406983399596124),(1586,1085494518957662409),(1592,1044962120432017577),(1594,76473450488742895968469198),(1597,916177787583101432530488442964),(1598,222108463186019),(1599,1085496717980950733),(1600,1040449725516931207),(1601,1630361895557636173),(1602,13318999609771288756258),(1606,1058470172011749515),(1607,127008761258150),(1609,1135043461982617789),(1612,139104396075209),(1619,1441220607819079721),(1621,12618090908207934595091),(1622,1441220608355901472),(1624,12765628834750780792858),(1625,1135039612953878729),(1628,1414224295265525810),(1629,121510733349021),(1630,1044962122311057576),(1631,1139544862318362829),(1633,10551929453568162258958),(1634,1085496717980852429),(1636,1121523315976560841),(1637,1044962122311319758),(1640,29922832695026112912244742),(1641,1139547610493149365),(1642,1139539913106481325),(1643,1139547609687875765),(1646,1612416766616059942),(1650,139104932962539),(1652,139104597278893),(1654,130306826453197),(1660,129206509478086),(1662,14698602656),(1665,1044962122311327951),(1666,126458200187082),(1668,1058472370967855311),(1671,1058462474557808840),(1672,1058470170803519626),(1673,1085466478256726161),(1674,15089945614031377539106),(1676,986399382491603098),(1677,13651153627726985224245),(1680,129207784562827),(1681,127007486197961),(1682,1058472920723677391),(1683,1657391190910009447),(1685,13208413748962376736809),(1686,11437508310083813433366),(1691,13893156879),(1693,127006881923177),(1698,255045873673483131460744527882),(1700,1135039612953886923),(1703,9298280541963685626060),(1706,139104396075212),(1708,139104396075184),(1714,1117024664487215302),(1715,6863017555619065610390),(1716,1085494518957547689),(1718,1121530463137489065),(1720,1121483178768482438),(1722,5903674262249538740366),(1725,1441220604194979857),(1727,1139543211507310793),(1728,16980582621),(1729,16980582560),(1737,9335151511563211866289),(1744,247607957051781775102520213519),(1749,1747451634491203618),(1751,122407096840658888262115334),(1755,1819509228529131554),(1756,819754099772031030),(1759,119861130453138),(1760,262466865186225991416331493382),(1762,120960977551507),(1764,136905372819688),(1765,563016481592795168),(1766,13208386729564038815782),(1767,10537345169),(1775,11585118287072999202845),(1778,76473081472792229632860314),(1779,1139531116342476954),(1785,8523328117690885980304),(1786,13355929156955920539687),(1788,98416425255046),(1793,411077715929231053555777610326019267510278),(1795,1040455772025569414),(1800,986406529988247702),(1801,127007486189734),(1802,1040455773166624934),(1804,8523413693780991590534),(1805,1058470171944542378),(1806,13208337187767973437495),(1808,129206173646957),(1809,129204025663563),(1810,11031603344631304355874),(1812,1396179110363324454),(1813,136905372819687),(1814,224308023345251),(1815,1044962121573064870),(1819,8855139785649448001595),(1821,71032730763035317487394954),(1823,1878064273109434418),(1825,9150666051479267508390),(1826,1121528813870399654),(1829,1139539913509134509),(1831,10738704537),(1833,37783396502000237560561704),(1843,1135026966354985116),(1844,9298276032309361516649),(1845,9298240006267967209642),(1846,13577348635934797389872),(1850,1139547610761617589),(1852,1139544862318485692),(1853,1135039057962598461),(1854,175929980878865),(1860,1116991675178483832),(1862,13355924648408021327914),(1863,129207314800775),(1864,1139547611097522381),(1865,128103306305670),(1869,14832820381),(1870,124806650757288),(1874,9150404784419448447030),(1875,8855419025868774957083),(1876,120410953343179),(1877,132506654736553),(1878,8486430102296889712670),(1880,1040418382992457758),(1882,1121521114201645228),(1886,16980353239),(1887,1035941176207327271),(1896,7896044219949998620695),(1897,963870386016215063),(1900,1035926881885814886),(1902,1117019163639873575),(1905,1396163716931960863),(1906,13429788193594314154028),(1911,138554573168781),(1913,11807051242930184871984),(1914,117570471175457090184601610),(1917,8855211862487154671756),(1918,1035914785915191329),(1919,1117027412125221016),(1921,1067448230181216398),(1923,1711436585126035516),(1927,91284894117785883143143462),(1931,129207314800655),(1934,127007485730951),(1937,1058466873409659027),(1940,8892389103251701981326),(1943,11142108172536653242382),(1945,1085497266461548686),(1946,8043744286519219970071),(1947,1085496716705767594),(1948,1085496717511073962),(1952,1121522765751042255),(1955,132506654941360),(1959,16979796113),(1960,139102986346675),(1964,1058470171944542394),(1965,1612416773058781222),(1966,891425031574052344718489354278),(1968,175930249977915),(1971,16174678176),(1972,132502963609745),(1974,16711917725),(1975,16711418013),(1980,4125806661722910743014263376384913609589063714),(1981,1010267275345448851108805279782),(1982,549957784193497929607120731413282958934050),(1983,487304290122605574901487157182466651111458),(1984,14942159955973921456143),(1985,950361788171845811),(1990,132506654679185),(1992,13208332681419566997542),(1994,1080962878159519856),(1995,111829881506892948957519927),(1996,139104597401805),(1999,13208386729564038815799),(2003,1080992565912535083),(2004,708177872841491411418101317646),(2005,927843788423381007),(2006,9150269673679834308631),(2009,132506654941293),(2010,8670987648569691291786),(2012,9298140900131283918875),(2014,72846414748459278966317232),(2017,1022435325195247754),(2019,9150666051479267893455),(2020,1135035761441079339),(2022,1040455771018895529),(2023,8670987639219748421766),(2026,130304208887976),(2030,136905372786737),(2031,1117010368755138712),(2036,14698094737),(2037,8486484144393913065499),(2044,708167595791297950662873317407),(2045,203417369329699),(2046,9335169526511208923336),(2048,74962293200719308108980422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a10dc21b06a5 0x21521a9c651197e 0x1444f838f00fa 0x23c4678283116a) (w 0xe9c71f860e80fb 0x252a047c07d074a 0x1b443b3896705ea 0x136446d808f1282)) (q (w 0x21cc1d38197119a 0x15bc03e83a9074a 0x227c40b83a2811f 0x136446d4005800a) (w 0x1446e8693032f 0x16111808f00fa 0x18442eb8a6505c5 0x235c5d1819680fb))) (q (q (w 0x1e5449c858d00fa 0xe84307874b1576 0x88c00288d3074e 0x1f62af8942800b) (w 0x18c30a82590b9d 0x2da41dc893f0756 0x157c448821f00fa 0x19d4193408f882e)) (q (w 0x23e448855f011e 0x6a40d581f30965 0x6a61d5841e832f 0xecc4d041ab8abe) (w 0x2b9447080630b6a 0x23ac50682dd15e2 0x92c2af81ab00e2 0x88e04784171122)))) (q (q (q (w 0x18da125c55f1ac9 0xa0e2af83170cea 0xc5c231821b141d 0x105c2af82830496) (w 0x6a4111808f1122 0x1074512408f8abe 0x390c2da8039040a 0x6a62af8603042e)) (q (w 0xd2210dc5f1083d 0x2f141d98223898e 0x157c047821b109e 0xa0e1e78d0e8497) (w 0x92c34b8bd10c79 0x23ac03882830e26 0x23c2af821b109e 0x19d451240718356))) (q (q (w 0x88c31a887d09b2 0x86e038808f0abe 0x157c1418bc50766 0x157c4a188eb011e) (w 0x86e03e821a8447 0x2c741c5801104d9 0x245412382ff197a 0xfcc1e989a10c2e)) (q (w 0x23c2af83b3191e 0x88c14385c700e2 0x1972123c07d0356 0x7240e785f502fa) (w 0x86433484ed0aa6 0x87c58a838b0472 0xf7421d807104b2 0xf6448a83b91a42))))) (q (q (q (q (w 0x86c22d80830abe 0x88c2e3808f048e 0x19a211cc07d0356 0x390a125c2190b52) (w 0x24542c2824b007a 0x86c66283d90472 0xa1c03e82470772 0x23c0d580710446)) (q (w 0x5940dd403d8abe 0x3d41a940718126 0x12bc29f869880fb 0x6e449e839a811f) (w 0x206413f88de8357 0xae40ed86d08437 0x6ec49e839e8447 0x1de449e8a828473))) (q (q (w 0x1234708424783b2 0x14446e2818e8497 0x9b63838ebe831f 0x3aa141c71b1dc5) (w 0xae61dd83d90f96 0x386416ec1310e99 0x157c50742e3801a 0xc9e0ef889685ff)) (q (w 0xf21a4c1e30c15 0xe861ef84cf0916 0xe8e49886a51185 0x1b454487230bd1) (w 0xe8420f83ab007a 0x1d9c474406d8abe 0x26c04a86ac874b 0x16c77a43a7800a)))) (q (q (q (w 0x218a1d4c00500ee 0x230c1d483d3871a 0x36ac1d382a30666 0xc2c3c280d505e6) (w 0x22b43a4892f061e 0xe943b38913111a 0x1f844ec874b1376 0xe3446143a9865e)) (q (w 0x12be1c684348877 0x79c1c687c50745 0x28dc3958b11095e 0x16c0dd44b3865e) (w 0x48c77a8f810546 0xbcc6d58db70966 0x1b14286830f01aa 0xcbc3c289bb13b2))) (q (q (w 0x1d243a587e1092e 0x24bc456888d1226 0x159424744b3800a 0x284052877719f2) (w 0x209450983d909be 0x42407586771f8e 0x22b437e8cc301fe 0x1ad2277c4970d8a)) (q (w 0xc3c1858ef505e6 0xaa427782990122 0x1e144dd82a715aa 0x2234489874b065e) (w 0x14259892f115a 0x13be67c84de8967 0x22b20f3c1e71ae9 0x7641e9450d8716)))))) (q (q (q (q (q (w 0xa64141453f904a 0x47437e8ab90da2 0x151e2c9866c8507 0x22120c2c185154d) (w 0x164e0fe82031f22 0x2fea0c2c1851389 0x27cc0dc45bd800a 0xf7c20b430d861a)) (q (w 0x259a01ac3a1006a 0x136449783a19a76 0x4241e945c787be 0x209455c871b061e) (w 0x171c10f88ad09b6 0x2d5c49845c78716 0x6ec36e872b108a 0x6343bb45cf90c6))) (q (q (w 0x1ae42f3418d8316 0x74216805904fa 0x14040ce8f0701ae 0x1b6c4fe81b91892) (w 0x1cac39686dd1386 0x2d5c0cec0050a36 0x22344988e7b0b9e 0x241c42288630b6e)) (q (w 0x179e7a7880284fb 0x1b52301c435065d 0x262c3628607852e 0x230c4318497100a) (w 0x194e52e8435108a 0x5e40c1818b029a 0x60e52e860282f3 0x38c2f486670f99)))) (q (q (q (w 0x4742a540e381d2 0x19767f488028317 0x211443181d103a6 0x17be2f78e108ccf) (w 0x1aaa334c7350735 0x2092349c49102f2 0x21140ef81e10cba 0x5e4248850f0a52)) (q (w 0x1a4c498835f065e 0x139c412465d9186 0xd5c3468c93048e 0x23a4258886306aa) (w 0x2b44173838d0b92 0xe2c456850f15fe 0x197400686d90c7a 0x440bc84910a26))) (q (q (w 0xb9e2aa846c848f 0xb9c34784e91925 0x249431c84b10772 0x197436c863d048e) (w 0x2bfc289850f07fa 0x12440bc8011001a 0x1f44192892e848f 0xd7c28a85310822)) (q (w 0x1e40f88931051e 0x271c52b8bdf108a 0x5e4431860f1572 0x446fc80df0586) (w 0x91c46180ed001a 0x2112147c38f05b6 0xb6e0e781f10582 0x2d4c42286670581))))) (q (q (q (q (w 0xb0c16d814b0092 0x340088df901be 0x540a542c190c6 0xb040e786671262) (w 0x5e4431811d13d2 0x340088df901be 0x52c0248af4802b 0x37c0bc801503d6)) (q (w 0x3b400680111bf2 0x27bc422401591d2 0x330c43181e515aa 0x200c35f804b039e) (w 0x125c39586c5002a 0xbac10c82fb146e 0x37c14788ad07de 0x230c00680111bf2))) (q (q (w 0x384200ac8f9048e 0x34008804b9bf2 0x25b20a5c17901da 0x2b44492891d1f4e) (w 0xb064fc8666851f 0x275416dc11d0df9 0x264422e42e790c6 0xbae43189f90cce)) (q (w 0x2b8455a42fb8d8a 0xc941e782ea864b 0xbae47c88ad0d8a 0x1d94175846b0b61) (w 0xe3447c88ad10c6 0xda43638cb885d7 0x120c49887bb0ba2 0xee44fd862b108a)))) (q (q (q (w 0x3ed44d785551a32 0x11ac12388c30022 0xc960bc8505090e 0x14cc2e086811261) (w 0x554668884500ba 0x18ac13c8221044e 0x1e643d9899d14fa 0x183c1c38a2313b2)) (q (w 0x3e9c5c0895f0fc2 0x116c0418325124a 0x2234066846b0a0a 0x91c46182cf1226) (w 0x15942924155800a 0x144c229824715a2 0xe2c46143ef82f2 0xfbc2c5821f14fa))) (q (q (w 0x2494289808308a6 0x2b443f089d90aca 0x1a1a1f7c24702f2 0x24c44f184990c3e) (w 0x230c28a852b0a5a 0x184c3e789c70ebe 0xfbc7d38a370c1e 0x249428983fd0a1e)) (q (w 0x5e4568838b048e 0x91c0bc828e8823 0x144c1fe838b0822 0x38dc498428f82f2) (w 0xfbc55f8de71976 0xfbe46181790a1e 0x175c340869b1261 0x144431f83fd0b82))))))) (q (q (q (q (q (q (w 0xfbc2358155070e 0xb8c3f083570f32 0x24942b28fa712be 0x91c46182cf02f2) (w 0x2b444b9832482ab 0x5e40aa8f230832 0x55612388c3059e 0xe344318a571571)) (q (w 0x1bf44cc802e85c7 0x14fa192c46b023a 0x218c192866708fa 0x23e40708179071a) (w 0xb8c1c588ad091a 0x3ed47d385b885c7 0x2b540aa85630e92 0xb8c008838f115a))) (q (q (w 0xe1e5858325848e 0xfbe49286ff1339 0xfbc54d83250159 0x230c008800d15aa) (w 0x16e2192c38705c6 0x1f844ec8a7d1b42 0x2be40c14387800a 0x10461718325071e)) (q (w 0xb3c0aa82f70c55 0x183c3d98411115a 0xb8c461846b124a 0x1cdc2e74155848e) (w 0x37941e78d190cce 0x2d0404180a70ac6 0x55420c8a9b1f6a 0x4424382e3064a)))) (q (q (q (w 0xa3c0aac24702f2 0x55403c8b16851f 0xb3c4af843502f2 0x91c7d3828f115a) (w 0x5e40aa8ad1124a 0xe3417d40799186 0x24743a482490776 0x22b449288f905d6)) (q (w 0x2b4424b80790716 0xa3e123817902aa 0xd5c1c68a8310c5 0x137c4128a370e56) (w 0x5540bc807915fe 0x12c1aa42e3851e 0x155c309825905c6 0xff41478e19123a))) (q (q (w 0x159403c838b0a26 0x340aa8ad1124a 0x12e12381790022 0x22b402582c105cd) (w 0x1e647c838d0716 0x73c3338529034d 0x1e407082e7071a 0xe341c588ad11f2)) (q (w 0x147a03cc04b02f2 0x123470882c101fe 0x5e41c6886300f2 0x384203cc04b11d2) (w 0x474286415582f2 0x147c07f815511f2 0xe3402588e910c6 0x5541c682c082ab))))) (q (q (q (q (w 0x199c173850c82ab 0xb0647c837f051f 0xb8e45686671985 0x8640bc847d0711) (w 0x295c07082c1042e 0x1e408288251572 0x55424688f910c6 0x12c47484970d8a)) (q (w 0xe2c1bb82e281c3 0x55424688f900f2 0x275443184970d8a 0xdec14742c18096) (w 0x12c07082c11f2a 0x55424688f900f2 0x76428f4079871a 0x54070c8250216))) (q (q (w 0x12c474814b11f2 0x249200ac86300f2 0x384474414b8aae 0x12e431804b11f2) (w 0x14a452b86f70349 0x60c55c80f903e6 0x218c03c81790096 0x5e400885ee8097)) (q (w 0x1f62070c04b091a 0xb3c43188250212 0x3e40c14155915a 0x5e40708155024a) (w 0x5412380791186 0x226a00ac04b091a 0x73c0e68083170e 0x14cc0d3404b800a)))) (q (q (q (w 0xd5c07c81e51262 0x1cac19786030d4a 0x5403c88c3146e 0x2234066804b02f2) (w 0x271c4618ab91226 0x1e43a589bb0c1e 0x5e400a8121048e 0x52058c0150162)) (q (w 0x92c47c4015871e 0x545bf80ff0c12 0x1e446181790162 0x7144984015848e) (w 0x241c42281ed139e 0x2c61c688c3002a 0x24742af8e3b1c0d 0x29c56a83ef12f2))) (q (q (w 0x230c4568011001a 0x29c0e640e18106 0x393c42240f983d6 0x230c51b872b13de) (w 0x3e456a8803071a 0xa2207cc1ed0242 0x73c0f581e5095e 0x2c40ae8a94824b)) (q (w 0x544838845086a 0x271c6e788c3115a 0xe340e680af0c1e 0x3e451b872b024a) (w 0xe3c0908011001a 0x3e628a89328163 0x1f3c1fe8e21166d 0x28dc12982591f4e)))))) (q (q (q (q (q (w 0x540a689071316 0x273c49888c306d2 0x2114006802703da 0x9e07c80b102e2) (w 0x2c7a058c12f00d9 0x316207cc0a70486 0x48633b8e1908d6 0x484092c7491c51)) (q (w 0x2ae438d82cf001a 0xe3c456860f0f66 0x200c0f388448243 0x1cac0708349064e) (w 0x2094090838f146e 0xc3a090c331004e 0x21120aac3070e92 0x1cac0138825064e))) (q (q (w 0x79c401415d946e 0x20945bf834901c2 0x1cac01386090662 0x48447c838f146e) (w 0xa1449740e182ba 0x200c338865b0aea 0xd24422863f0abe 0x2dfc19386390c7a)) (q (w 0x1c6c0e381550396 0x28dc55c872b0f82 0x4b407380e5115a 0x209400880e101fe) (w 0x24ba070c015004e 0x79c7b780e7170a 0x277c161880303d2 0x23e43048b7f0fb2)))) (q (q (q (w 0x9c412838f115a 0x79c0e78b1081cb 0x5c4072812f039a 0xef4162859c81cb) (w 0x130c2d787db0ce6 0x3dbc47c892f0c12 0x22b4412888d145e 0x125c3b28a370f82)) (q (w 0x72455c889b054e 0x5740728083015e 0x44006838f115a 0x9c489888d019a) (w 0x9e00280e111d2 0x10ea070c22902b1 0x28bc47c4027804e 0x218c0ec82831622))) (q (q (w 0x136c47c40e5804e 0x394727882481cf 0x2f437b80c681cb 0x4b612185528243) (w 0x23e41af810b0355 0x154c29e8e9b1262 0xe2c0a088c303b2 0x9c43180e5115a)) (q (w 0x3967278825002a 0x200c56a808b0471 0x5401388630282 0xe2c07281f5039e) (w 0x7d44c78802825f 0x7cc09788ad0f3e 0x396013886301ca 0x218c48389a91185))))) (q (q (q (q (w 0x20946e78ada825f 0x3a6c2a9415583b2 0x394753854a82bb 0x5c600a802710c6) (w 0x146c26d808111f1 0x74c4018f4f1262 0x2114483817103a2 0x9c43180e51d4e)) (q (w 0x39c3cf4081802a 0x9c4318081023a 0x24c452e812e8103 0x22b41c58015004e) (w 0x55a097c0e50102 0x3a9c52e8171886a 0x3d3c401801501ca 0x9c431810b104a))) (q (q (w 0x204456838b025e 0x5e462281b882f3 0x544318ea7120e 0x5e601380e514ba) (w 0x3af449785090305 0x4bc01380e509b2 0x23e426d817911f2 0xe2c0b8412f82f2)) (q (w 0x9c43180e51d4e 0xad435b4171802a 0x1b74179836f0e56 0x2f941b2830d0356) (w 0x244c44688ad023a 0x200c0e9817103a6 0x33426d88f9036e 0x3947538845120e)))) (q (q (q (w 0x4bc00a802710c6 0x14e4029893082e3 0x21144838b63084e 0x3940b880e70322) (w 0x14e00a802710c6 0x39e456879f0a95 0x5c62008c551d19 0x218c753838b0ca5)) (q (w 0x39c01380e5002a 0x218c753805303a2 0x9e01380e5002a 0x2902029c297094d) (w 0xc7c59a8a050afe 0x1453940e59d6a 0x5e600286b281cf 0x1ae2004c0050011))) (q (q (w 0x1435d41a5800a 0x6ae0028740834f 0x1ac20dcc0050d59 0x146d741c7800a) (w 0x72e0028d448393 0x380a0e8c005172d 0x147c041d3800a 0x79e0028ef483cb)) (q (w 0x5ba0f5c00514dd 0x14324416f800a 0x5a6002816883e7 0x6a11cc0051135) (w 0x1412b401b800a 0x92e002863a848f 0x11c2129c0050595 0x1d2409f4005800a)))))))) (q (q (q (q (q (q (q (w 0x1b740dd4257915a 0x6360c68a88850b 0xa2624589cb0a1d 0x754144814d0a95) (w 0x3fc24589f9108a 0x218c4e58a8e851f 0x10f2147c48b051e 0xa3c0c684cf09fa)) (q (w 0x1c14456418d8916 0x26ec31f8a270c6e 0x24742b0874b0fbe 0x218c753827c851f) (w 0x192c1b881d084fb 0x259c3ef832f0c9a 0x24741c685091262 0x2bb4213888d00da))) (q (q (w 0x136c29f84d9125e 0xa3e147892e83a3 0x6c1c581091159 0x2ae436986c50e6a) (w 0x1444468913092e 0xa3c2e3877707a6 0x14fc41284d9004e 0x14ec13e428f89b6)) (q (w 0xa3c0e8838d0a72 0x63426d8aed0a7e 0x9f6270882483a3 0xe2c0e880ff04ad) (w 0x1f7c33a892e851f 0x18e410f863f1c5e 0x1f644dd82c3061e 0x74400b80ff0e96)))) (q (q (q (w 0xa3e147838b115a 0xb063ef84570fb1 0x11ac17a81f30a05 0x10043ec82c10fbe) (w 0xf43bb892500a2 0x24bc4838331004e 0x95c2e384970ee2 0x1d2c4dd830f044e)) (q (w 0x3fc14788e9031a 0xe2c26c88ad03a2 0x6360d686a280a3 0x1a82020c1ad0081) (w 0x19c35741d1835a 0x7ce27c86d480cf 0x1fca147c9dd0fd1 0xa3c0f982c193ba))) (q (q (w 0x20b4156850683e7 0x6440f987eb10a6 0xb2e797839c83e7 0x1b1439a87090376) (w 0x23f2171c4971572 0xf3c3e942e7936e 0x21840ab880085d7 0xbee0a8898a85ef)) (q (w 0x1a608e80690f7d 0x2302186c9dd0fe1 0x2592192c92b0d4a 0xbac5704349839e) (w 0x106c297845485d7 0x2a400586f105d6 0x19c20d85130d5e 0x2a6168831080cf))))) (q (q (q (q (w 0x82c0338f231f9d 0x143a175cdc500ce 0x24d46e643658916 0x17b45d8867c86d3) (w 0x125c3108b2886df 0xdde08887df0fb2 0x20ea1bdcd2d0ce1 0x1b7c43441ed83da)) (q (w 0x22c36f4389921a 0xe2c48688c903b6 0x23221dec8691166 0x7641c5890d0dbe) (w 0xf4e434806b1056 0x7d41f7c9e3065d 0xe2c1e98083025a 0x21a4035882b03b2))) (q (q (w 0x10463dc882a87a7 0x2741c481d90996 0x23bc1c588691192 0xc1c1de880907a6) (w 0x2d942ae4389871e 0x28dc395886712ce 0x214c0828814877b 0xb9c24b43d3916e)) (q (w 0x7de0fb804285cf 0x296c0c882e71436 0x2ac05281f285cf 0x17144a140a58106) (w 0xf4401e8bb715d6 0xe3c1738a9b08b6 0x29600c80a514b6 0x7ce19d805b0679)))) (q (q (q (w 0x556431815514b9 0xbaa173c1b90d69 0x109e747841b8832 0x1dda21dc55f14fd) (w 0x3a74506443d9e3a 0x94e1298b6a88a7 0x115e1e18ac3092d 0x2032236c4fb005d)) (q (w 0x15044dc447189c2 0x3d42a943818702 0x96c12f81ea88fb 0x2ae4363833d1316) (w 0x120e0f2820e867b 0x1d0a246c55f1979 0xe6442541c7838e 0x126607f830e8733))) (q (q (w 0x43a257c7c10ca9 0x2ac407a410f9976 0x123c33040af815e 0x82c1048a0e8963) (w 0x132e5b084ce8987 0x132c27dc1cf19f9 0x13f6006813307be 0x340ca81cf02b9)) (q (w 0x133c245800b071a 0x57609984fd07be 0x28c05580af0aa5 0x73c27e815d039a) (w 0x2cea051c1330016 0x33f40ca40ab89f6 0x2be006800b145e 0x5d455e83d50995)))))) (q (q (q (q (q (w 0x136c03a8133001a 0x73c09980ab039a 0x2ac0e6838d015e 0x3d2055c133039e) (w 0x2ac57685530182 0x15843e340af839e 0x122c59884d909a2 0x28c0558493015e)) (q (w 0x28bc2cd40a3839e 0x28c055c4db0d92 0x1b247f483f48147 0x31c127804c815f) (w 0x2d141dc404d8186 0x136c44580748183 0x1fca061caed039e 0x73c23e413383c6))) (q (q (w 0x21243e8884a82bb 0x145474d89e303be 0x13640e784931732 0x57626d80f102ba) (w 0x135c57684390099 0x29c54380a3039e 0x30c27d84db02ba 0x30e37489be8147)) (q (w 0x57641a81d510a5 0x2002040c0810eed 0x2aa0caceb103b6 0xbb41aa40a38146) (w 0x93e170866c83c7 0x28e051838d0155 0x102a055c2150985 0xe6a170c1790e8e)))) (q (q (q (w 0x5842a542ed86ae 0x7c010824887ab 0x16c02e861287bf 0xc44161862287eb) (w 0x242a205c2290e3e 0x157c0c244399806 0x69c716819e88fb 0xdec25f419f87fe)) (q (w 0xdee4a389bb0ec2 0x2d9a1ffc3f50375 0x11cc45d44c3890a 0x132e3138625059e) (w 0xdee3b0837b0871 0x232221cc0150eed 0x133e48688b3128a 0x13ee24b87650165))) (q (q (w 0x13f60ff81fd0545 0x330a282c09f1065 0x1534434450794be 0x156c0d3877e8a13) (w 0x144e59389168a1b 0xbc407380251539 0x230456f84690802 0x356475585d70bf2)) (q (w 0x11a645e84430c2a 0x11a20dbc1b70fe5 0x1e5c1548161054a 0x2ae404e80770a3e) (w 0x23243e188c688d3 0x1e7a234c4690a37 0x59c03b45259e9e 0x14542a2446988d2))))) (q (q (q (q (w 0x125c2a9876b0eca 0x73c05184050c1e 0x2adc577446988d2 0x308c2fb8a2f143a) (w 0x14ae268887915da 0x1fcc3dc8a2f1da1 0x27428f89dd12aa 0x255c0d684970d8a)) (q (w 0x14da296c4970d8a 0x73c0c885530a7a 0x6b4234803d0a5a 0x14b60fa8f6688d3) (w 0x14de3fd8531854a 0x128c0ec87b91039 0x14dc4aa453b835a 0x2ae404e89dd0f2e))) (q (q (w 0x11a429d84970d8a 0x29dc7fd840888d3 0xa42398a69022a 0x20c04880971426) (w 0x279c36f87710f66 0x10260b384970c1e 0x1b42220c4411aa9 0xb2429bc1e51b6e)) (q (w 0x1b7c3638bb305a6 0x21dc45b88e71572 0x29da164c46911c6 0x28dc24d42d397f2) (w 0x2db22a0c8c70a7f 0x38541ec8fbd017e 0x20c16945459426 0x183c36f876b05a7)))) (q (q (q (w 0x15040b385450052 0x11042b282c9008a 0x11a405a42c9835a 0x1fcc0358814816b) (w 0x125c3b289dd0342 0xa423984090ab7 0x2d423485b70952 0x4ac2a944098592)) (q (w 0xb4c36f412b8a8a 0x183c3b5855b02ce 0x1594095802908e6 0xb240d680b50812) (w 0x23dc1ad8628816b 0x24aa095c1a50736 0x13bc41542c99352 0x13c4f28e9c85a7))) (q (q (w 0x2d407a852a8813 0x15160f2870e89df 0x4542adc2f305ae 0x279c36f8a451472) (w 0x21dc18384ef0052 0x239c0d689bd116e 0x11f623480b508fa 0x47455188790051)) (q (w 0x20e4197833506ae 0x22dc05a847d1142 0x8c4576433588d2 0x11f62d28c708463) (w 0x2fb2277c4ff0a55 0xaec5a643bf877e 0x17dc6118615156e 0x212223ec47d17da))))))) (q (q (q (q (q (q (w 0x14c53a44ff8002 0x9ac36f84ff06ba 0x2d419a854108c6 0x26c413082f680a7) (w 0xa941dc8aa306ae 0x2d347c68eab1846 0xf3c0298381009e 0x13bc0b3826b08fa)) (q (w 0xcd423181ad0a82 0x6b41c84053816a 0x23ba029c05305ef 0x14c23488b71352) (w 0x33c2ad8a38866b 0x26a40b38899148a 0xc041845b07fa 0x1504164856f060e))) (q (q (w 0x2d402983351712 0x2fb421b8c128007 0xc17b405388aa 0x87c0418a7c8007) (w 0x242a05ac58b08ba 0x19b2001c0030a7e 0xa942c68ba11292 0xb2632086150c22)) (q (w 0x1f542c689470cd9 0x175c2e286850b06 0x2d9433643358c82 0x1cd44a38ba108c7) (w 0x175c34287d70faa 0xb26320835f0592 0x6b43aa87b90601 0xc040e780448603)))) (q (q (q (w 0x205223ec00308d2 0xcd422a44ef8f72 0x3f7c1af83cf158a 0x1ee4589882b1636) (w 0x73c0ec847d09de 0xc0402081ad0146 0x2c6a19ac00308d2 0x28c0e78b890f72)) (q (w 0xc18083350082 0x145416c433588d2 0x7640358553102a 0x14ec0518405039e) (w 0x11a418081ad15ce 0xb6600183350172 0xcd601e806b1635 0x2b9c234830105b2))) (q (q (w 0xc0d681cf0146 0xb660f386b48007 0x247a234c1f50f89 0x11a4585447d8006) (w 0x24c40d686df0306 0x11a442444ff9352 0x1d9c27f452b900e 0x1fea27fc00308fa)) (q (w 0x1ee4234881d13be 0xd7c1ae890d107a 0x241c55c87351146 0x11f6001847d09fe) (w 0xc27fc1ad02a9 0x4745be454188fa 0x6941e280b28ab7 0xcb434e85590efa))))) (q (q (q (q (w 0x1d943b883970d12 0x2ae424b88c91306 0x231c3f988151e9e 0x2ce239886f116e) (w 0x1564344846f0a41 0x6e40d387730efe 0x1a740df811b072f 0x1524403832d04de)) (q (w 0x1d9455c89830ade 0x6b430787b31ff6 0x125c3b885030856 0x28c2028a6908e6) (w 0x16f427d41bf82ce 0x1a747a789370a2e 0x260c4768b13065a 0x125c3b887651572))) (q (q (w 0x6b430787b31ff6 0x9be051840508e6 0xa7c4ce805f072d 0x12e40d9811b022a) (w 0x10ac0df826f055e 0x1ecc28188f31ff6 0x183c53487090ee2 0x11cc0ea8ab9092e)) (q (w 0x7642a080b302ce 0x11f4051840503b6 0x373c40e40b38ade 0x9be25181bf9202) (w 0x11f40ec81ad0166 0x2d7405087768167 0x2b6c01388250242 0x1244ba4027839e)))) (q (q (q (w 0x155437b83bb0196 0x2f4464868909f6 0x231c3f988151e9e 0x1040518405039e) (w 0xff44b884fa817b 0x11cc24b87710a06 0x2f40b380a3080a 0x11f40ed81d90166)) (q (w 0x28404040bd8006 0x297441281210086 0x2052021c1cf15b6 0x50a040c7f31b9e) (w 0x10c023808102ce 0x6b405e80b9023a 0x7540ed84050006 0x110c23e80a303b2))) (q (q (w 0x11f40ec826f0166 0x15ac3064043835a 0x10c01e40478ad2 0x20604081908143) (w 0x11f40ec81db035a 0x6546e788228167 0x2f60ec81ad0322 0x15241af8f4f11dd)) (q (w 0x2f41a08a390eaa 0x10140598167007a 0x11f402181ad0146 0x7640d68191037e) (w 0x76c04040b388fa 0x1ee42cd408183b2 0x32e0d680bd8322 0x10920a1c7c51de5)))))) (q (q (q (q (q (w 0x116c1e7804d00ca 0x20c22e81210aea 0x1cd43848143133a 0x32c78e82af1572) (w 0xc050802709de 0x7640d68191039e 0x1ada013c0b308fa 0x20c1b889f702c2)) (q (w 0x48411082f31192 0x1f64771827b0f8a 0x22f443787f3102a 0x1c6c39a811d1176) (w 0x120c4ce404d9572 0xb14110835b1232 0x15747798201059a 0x1f143ec8ee304f6))) (q (q (w 0x1c2438d82af009a 0x6440e78ab90e6a 0x4740ec81db035a 0x13fc05184050172) (w 0x11f405980270142 0x1b52001c0030086 0x2ae44c181ad0a3a 0x161c14b898a804f)) (q (w 0x69437d404386be 0x19603b88ec809b 0x1b02050c14d00ed 0xc6c6fc8b51152e) (w 0x157c03680350bd2 0x10642f585b28167 0x32ec21340cb80ce 0x3ce439986328287)))) (q (q (q (w 0x2bb4288806318fe 0x18e4e58a6509a2 0xa120b0c41315d9 0xd7c451872b013a) (w 0xc642888937029a 0x584031892f1396 0x18e00188ed118e 0x149c4f187d11191)) (q (w 0x14420cac5150a52 0x28645b81950142 0x23ba0edc9cb0005 0x53418c8dcb00ee) (w 0x18c05081db0a22 0x18e00181610006 0x2b3c28f8fe91f59 0x185a050c02911da))) (q (q (w 0x149c2d189e31466 0x3b420b0cae10a52 0x6b428f89dd036e 0x28445b8195036f) (w 0x1db20cac00300c6 0x534152850f094a 0x76e04e807705c6 0x76c30d82c911dd)) (q (w 0x24b4050819502c2 0x2c12050c00300c6 0x5441578845002a 0x27403b82e3029a) (w 0x65400180a100c6 0x25fc23488ee80c7 0x27744db89690fee 0x2840ca806311d2))))) (q (q (q (q (w 0x18c05983b080c7 0x2dbc20f40a18006 0x132443e41618abe 0x6562af85231876) (w 0x390c0d4821707cd 0x104c11b8417191e 0x2c040598d11026a 0x5840ca8c8d0abe)) (q (w 0xc0598b010142 0x10ea031c0630abe 0x157c3d78485153e 0x6b403183908143) (w 0x1064555842680c7 0x2ba031c00300c6 0x6b400180b38692 0x11fc620406380c6))) (q (q (w 0xe041dc8013001e 0xed463288fa801f 0x1dd40278b55001e 0x2c8451c400f8aca) (w 0x379c2e0814d0bae 0xee46e2848707fa 0x2a3405a83cf13f6 0x1c2449488c70ec6)) (q (w 0x2eb43bd82dd1572 0x24da027c0670aca 0x1cac55d804f0d4a 0x231c0018a370c1e) (w 0x169425b404f80c6 0x2f0c01440b59a06 0x1d2c16789bb016a 0x1594463804f1162)))) (q (q (q (w 0xb74102404f80c6 0x2d65d680671c2a 0x122c05a8fc30ced 0x2eb43bd41a980ce) (w 0x142a0edc0671602 0x1f1a11bca370e56 0x7044b588c50416 0x82410585e884df)) (q (w 0x122c299896b118a 0x6f608c81bc850b 0x2232162c5550c6d 0x147a164c1fd133e) (w 0x161c6db81a5020e 0x3c4148937129e 0x57c42485290f72 0x23b403b815102c6))) (q (q (w 0x1cac48b8895118e 0x14fc2b28b7b146e 0x24ba007c00300c6 0x149c00041078ece) (w 0xc0078107059b 0x2744b488ee85bb 0x1b9218cc1ad13aa 0xc640dd82cb0d4a)) (q (w 0x1c24007891f05ba 0x125c55c872b0d8a 0x2bf418f400f946e 0x2d1c1c281310b02) (w 0x2adc34b84db088a 0x32044628ced050a 0x149c245836516aa 0x1604181831e8263))))))))) (q (q (q (q (q (q (q (q (w 0x11147e182e50962 0xd94462826f0f8e 0x122c64089cb0382 0x4147a788288383) (w 0x22da082c8ed159e 0x408241b7836e 0xa429384970d8a 0x3c03181ad0262)) (q (w 0x3d3c10d41058006 0x3fa4013828e8263 0x2b840db84f10f72 0x6b40e08cb30056) (w 0xae1af8668804f 0x247c18c82e30dca 0x18c0828ab9004e 0x91a007c003001e))) (q (q (w 0xabc013c4610556 0x230446188c90bb2 0x1e9c45e88b7118e 0x2cc0074105946e) (w 0x13a007c1ad0006 0xc293800f0002 0x1a5c19485fe836f 0x10e429389b706ae)) (q (w 0x19c05a8763036e 0x18c2b28bad0006 0x264c4f641b7801e 0x1f043028bef0b1a) (w 0x13c45c9845a8383 0x86e03383b7081a 0x86c51b81c1009d 0x32cc05a8ae10aa6)))) (q (q (q (w 0x18c2b28bad036e 0x13e0d68003001e 0xb044b480371011 0x278c57c8ab90e12) (w 0x2eb421c81b7136e 0x3c2b2800300ce 0x10201bc04f00c6 0xdc020c1cf12ca)) (q (w 0x1d7a01bc00f0006 0xb943d5876d017e 0x2d8c0fc8f1d0416 0x149c033818f081a) (w 0x287c105404f93ae 0x19c027896b0812 0x40ed404f8a4e 0xdc0d68527009e))) (q (q (w 0x1f9a027c003001e 0x143c0a6827f00e6 0x1ee457c84f1090a 0xa424b86c507de) (w 0x13c6598ae10352 0x3c001803700c6 0x13c41e78df2809f 0x3ba05ac7b915f2)) (q (w 0x20c102862d03ba 0x3c746b2831d062e 0x3f41e78e13157e 0x2d8c1dc865903f2) (w 0x2d40c7840d12c2 0x18c29389d710ca 0x3c0d681a900ce 0xde0278003006e))))) (q (q (q (q (w 0x2ae4461802b1261 0x28dc395898d0057 0xde01b804f016b 0xda027cf1d0ef5) (w 0xe44001800f0082 0x3aa45a54003835a 0x25940c8400f9396 0x272201bc1cf035a)) (q (w 0x11ac2da86390432 0x384c15c85b10b12 0x26ec1618ee3043e 0x125c3a587d90eca) (w 0xd7417d4041823a 0xc2b18b3881df 0x4542158dc081fb 0x6a600e8a6915f6))) (q (q (w 0x6de4d48969120d 0x184a0e0c1cb070d 0x193c19985bf1dca 0xd6c35e87a30f7a) (w 0x76e3a587b506b2 0x76c122823f06d1 0x76e2ab832f0da2 0x1104494860f1576)) (q (w 0x248444a89170c0a 0x86e49b88c70006 0x231c11188970a55 0x86c4978a370e56) (w 0x1ee4410421b926e 0x14b440442239082 0x1b4415289dd047f 0x2b72137c32f13c6)))) (q (q (q (w 0x9ba13fc45b081e 0xa545b540fd81fa 0x18542c685d706d2 0x1b44142c2a50c2e) (w 0xb0215cc8bf1182 0x3f415c42cb9e9e 0x9845fb42b98006 0x20bc41f82dd8aae)) (q (w 0xb7217dc8431082 0x20043ff87ed0ffa 0xaa417d853d1816 0xd641ad86d1055a) (w 0x2aec07e860506ba 0x3f615c80030c1e 0xcba15cc60701dd 0x10d207ec26f01fa))) (q (q (w 0x1b1415c426f931a 0x3d3c14742b9892e 0x9bc2348ad485bb 0xcbc3688a370e56) (w 0x8bc10d426f81fa 0x3f607e826f0006 0x242c2948c0b159d 0x161c15c88491352)) (q (w 0x118c368421b918e 0x3f451b86410f82 0x106a10dc0fd0436 0xcdc1cd426f8a52) (w 0x24bc4b488c68573 0x22fc4a688c285f7 0x86c17d854d0c82 0x28fa07ec0fd0006)))))) (q (q (q (q (q (w 0x4463421b94d6 0x1e6c34a40018a7a 0x40c642fb86ae 0x27743fd40019f72) (w 0x40b3853d1816 0x231a000cfb9031a 0x23b2166c8c9059a 0x2de42b0430388ba)) (q (w 0xb74405431787d2 0x1ee44ee87e685bb 0x68429382dd1816 0x1aac235848b0052) (w 0x1d940a8814d01fa 0x68401442dd892e 0x20ac287836508d6 0xb7442587b90a52))) (q (q (w 0xb3424b876502a2 0x607e8001029a 0x54622b81b50b5d 0x11ec25a806b1da1) (w 0x140c004849d0eae 0x116c1fe80cf0a02 0x1cc7d580910fe6 0x20c3b8886f035a)) (q (w 0x125c36281bb003a 0x274417d42dd8a96 0x232445f832f09ae 0xb744618a370f82) (w 0x3b4216ec8c71176 0x23240d682dd0596 0xc00080fd0a96 0xb7650a83b88597)))) (q (q (q (w 0xbee2f58c9915d5 0x220c80083cd1ff9 0x19417d83198ac2 0x27740858a6c80cb) (w 0x41c03280290a96 0x407e8003126e 0xd6c06a81c080cb 0x28e4522809106b2)) (q (w 0x238c43b81bb04c2 0x1dc36288e511ce 0x70617d84970a96 0xc6418dc36f1aa9) (w 0x20847a787fe863b 0x11741f98aea8653 0xcb604185eb1366 0x1ee413080ef051d))) (q (q (w 0x185a077c8010fce 0x442608b1d1a26 0xf5c22d84250016 0x158457280ef2002) (w 0x6ec0398083065a 0x125c2a586c50216 0xbdc0e0831d0052 0x4aa005c00301fa)) (q (w 0x26344ea4011810a 0x3be51b872b035a 0x2c085c4f90376 0x200a095c0010596) (w 0x116a0e0c8ad0a4a 0x2c2a147c083087e 0x135c1dc8183181a 0xa3c2b088830ece))))) (q (q (q (q (w 0x2c6400885e6851f 0x1d9c0d6888d1226 0x45400e8a370e56 0x1b140dd828f0052) (w 0xc2a581ad092e 0xb2c032800b01fa 0x12ca005c12b0002 0x69c3ad412b8ece)) (q (w 0x1d9c498428f88f6 0xc76005838905ef 0x32403d80490771 0x202426a81f1018e) (w 0xa442580111056 0x8dc0898109054a 0xc744598785099e 0x20c00e872b0d8a))) (q (q (w 0x1b7c51b84970a96 0x2c48c8899121a 0x2e165800100ca 0x12632b83d11ff9) (w 0x122c071813710e1 0xb34005406580ce 0x27ec63a8aea80f7 0x1474098848b168a)) (q (w 0x1dc36280ff0376 0x31e0d684970a96 0x122c09b82090bd1 0x268a098cb0100ce) (w 0x7945228a390e1e 0x18d402482088597 0x11ac25e40498c7a 0x20c22e83bb0092)))) (q (q (q (w 0x125c36287650376 0x158458081310052 0x31e06380670196 0x33b41618b2112b5) (w 0x2cc42b084230bd2 0x2d14556806f13f6 0x152c07f8a890916 0x4dc10581308197)) (q (w 0x38c556806f0196 0x3fc2458a89168a 0x1b140dd80830a96 0x31c085406f892e) (w 0x223416589248197 0x4540658f170ece 0x1b140dd806f0052 0xc1c06384970a96))) (q (q (w 0xe4505831e80df 0x2c0452289cd0586 0x2a6c22e85611256 0x20c04e88ef00ce) (w 0x152c36280ff0376 0xc03d806f092e 0xe6005800101fa 0xa418b88931185)) (q (w 0x231c45f889d023a 0x1582037c0fd0006 0xfa45a580c10826 0x20a429984d50916) (w 0x47408488490052 0x1ee07f88b1046e 0x229c43580111715 0xa40be87bf022a))))))) (q (q (q (q (q (q (w 0x171404780c08023 0x2ab41ab84450826 0x38c1cd856113f6 0x122c1f48a89168a) (w 0x6b4037807b0022 0x28dc39580fd0016 0x6ec00e808301fe 0xe42a584970d8a)) (q (w 0x137a008c0010006 0xfa45a28561021e 0x212c014882b0916 0x22cc11b811d0212) (w 0x152c07f80111192 0x407e80030072 0x153446340018016 0x302c160400b8002))) (q (q (w 0x110c07a818d0023 0x1d9c0a040398a9a 0xe44de844900df 0x403b8039835a) (w 0x20c13f407b81fa 0x152c36280ff0376 0x153401c88b7092e 0xe607e800100f6)) (q (w 0x1ba03dc371094d 0x2e0058a370936 0x247c3dc806b1ff1 0x6b47688077116e) (w 0x10c2a584970d8a 0x125c362800b0376 0x42005c0010072 0xa3a008c18d1d36)))) (q (q (q (w 0x32c406785030a2e 0x743b880930802 0x152c24b86c50376 0x10e2ec8d268073) (w 0x135c353806f9186 0x6ec0418039116e 0x125c3d386c50022 0x22fc45d88c1146e)) (q (w 0x19fc001886f118e 0x12d407e800b0002 0xb5c2a281ba8023 0x42a680108073) (w 0x126c02181408023 0x10e51b88c70f4e 0x20541f087b91069 0x18c4037408f9692))) (q (q (w 0x6ec041808f116e 0x22fc45d88c10086 0x28dc3d38029118e 0x153433f84970d8a) (w 0x2c00080030022 0xd9429483ee8017 0x46c5ab816e8023 0x5442d7805d01a6)) (q (w 0x10e51b872b09e6 0x14a443889e30149 0x106456885110922 0x7dc3f9406f80ce) (w 0x11ac0d089dd102a 0x2c043d788710f8e 0x22dc033806f0ac2 0x53400880290086))))) (q (q (q (q (w 0x3f400580010cfe 0x125c3b288bf10de 0x1947d540118006 0x14da021c0831512) (w 0x19651b872b195a 0x3fc0218029022a 0x1b14008854b0376 0x2c07e8001092e)) (q (w 0x231c43788bd035a 0x36dc1ce40118006 0x10a402e82e08087 0x1a12037c11b08a2) (w 0x42047c56d0ad6 0x2a008c0010a9a 0x2e0a680fd0512 0xdc406c82250f05))) (q (q (w 0x1d2c19787d91376 0x40058029023a 0x22fc43788bd01fa 0x2e008889d0006) (w 0x136c40a40938a96 0x4444e80930212 0x24c0c580288127 0x1534008889d0016)) (q (w 0x373c77e40018002 0x6340ec84ee8017 0x440b3853a8023 0x223c53440118002) (w 0x4429d80a3080a 0x388c78340118002 0x6cc2d740938a02 0x1004051840508ae)))) (q (q (q (w 0x306326824e814b 0xc005c00b01ed 0x31e00081ad0322 0x6440ec816709dd) (w 0x67a065c001035a 0x2942d784030236 0x11d43a587950b26 0xc02052c0a3080a)) (q (w 0x144c1fe80a51a0a 0x302c28a87ad0a02 0x1f040d6819115ce 0x28c24b8771146e) (w 0x20547a788c8814b 0x73c3e240e38fe6 0x31c06580a481ef 0x6fc00180010022))) (q (q (w 0x40d6819103b2 0xc01b80008007 0x6b400580ae8003 0x6bc50b850e8007) (w 0x14a40518405029a 0x463178d668017 0x6f201bc2b7073d 0x57c0e540998132)) (q (w 0x17ac40d40a582c6 0x31e1468012815f 0x4a065c8b91245 0x87c1d04013846a) (w 0x168c6b4848c81fb 0x2434320890a8217 0x37e431e410f8c4e 0x33e42694115802e)))))) (q (q (q (q (q (w 0xddc40a411b87b2 0x4de0d88f2e8263 0xee2085c55f0215 0x5062af80a118fe) (w 0x18ac313849f08f1 0x57e1fe896c82a3 0x58e28f8ebf0621 0xb720b3c2030a19)) (q (w 0xbcc01c416f9302 0x28e42a586c501aa 0xf2201cc497148a 0x47408c8113038e) (w 0x63643682528317 0x25c16882c701cd 0x1d2c4dd86fd0622 0x6341e380e6833f))) (q (q (w 0x2dd42c882d1058e 0x22f41148b770622 0x230444e88bf10de 0x6363a587951376) (w 0x2b1a0d0c229061d 0x25e402d8273034a 0x44c08c81b50bc6 0x68638d81a0835f)) (q (w 0x22fc45d8189116d 0x8a40ac88148313 0x230c44988c68367 0x3e5a0dfc8bf037b) (w 0x31f20e1c11f0386 0x11520b4cf9702d2 0x1c942c683bb1a92 0x7de5218b77117e)))) (q (q (q (w 0x3fac19f82590125 0x24e48188bf0476 0x43e1678f97021d 0x59c08f840b005d) (w 0xf0c38f8a931532 0x2ae438d85b70452 0x27ea017c74b0f2a 0x21ea112c2eb1a46)) (q (w 0x231a11aca051f06 0x15cc4b342378ce6 0x342211dc70d02b2 0x4440c4424f9662) (w 0x163c70e4189902a 0x230c45f88c7116e 0x22ec3f188b684ff 0xa3e4968af68513))) (q (q (w 0x63e0338727031d 0xea15bc2a51ecd 0x3dbc2a980311cce 0xb0613b8af68077) (w 0xa4098c131118d 0xb3605184048597 0x2de05d80b70541 0xb6064802d0981)) (q (w 0x157a05dc1c51081 0x5620e2c5551f2e 0x205411b870d1832 0x3f61dd80fc846f) (w 0x18fc25f846b0c71 0x1f6c33881110586 0x1d9451b87c101d6 0x2de2088c823092e))))) (q (q (q (q (w 0x59c38f42d794a6 0x1d2c38d87951532 0x20c2f141679572 0x7360a68339039a) (w 0x1adc1b882a70c85 0x1934185830f01aa 0x1f0c3ef871b0b2a 0x22fc1148ab912ce)) (q (w 0xcf216ec86f117a 0x3fc08f82e1839a 0x1c6c114830b061e 0xc5e32182a91572) (w 0xaa4170431d86be 0x190c18580ff023e 0xb8655c871b061e 0x217c16b889310c5))) (q (q (w 0xcb600088530a12 0x217c44982fb10c5 0xce6449885e866f 0x73c19ec2b70c85) (w 0xce4431833f86be 0x214c196833710d2 0x26ac301432d8002 0x28dc3958b79072a)) (q (w 0x3da43f94337865a 0x1a947b488088683 0x27743c282a50682 0x28dc39589ab0746) (w 0x150a19bc337065a 0x154c5e686011566 0x7840ef83288693 0x384361854e86cb)))) (q (q (q (w 0xcdc1668ab90e36 0x2e0c34a4377865a 0x9ec42083570a7a 0x1cac1bb891d06ca) (w 0x154a1b2c337146e 0x73c1b28c9913a2 0x15c44b34365866e 0x1ed41448e29021e)) (q (w 0x43e55c874b0e36 0xa263dc89e30679 0x2ae438d823b1031 0x157211dc4970eca) (w 0xccc14e4377856e 0x1c2456a81bd0c86 0x2ae438d82290616 0x59c13d88e8837b))) (q (q (w 0x73401f825f0666 0x47c0de80f904fe 0x8a4185830f01fe 0x28dc39581cf065a) (w 0x1d2c3ca8ab90e36 0xb341b285b7045e 0x3d8449141bd866e 0x1cac0de88bf123a)) (q (w 0x43a0dec365146e 0x20543dc81ed0692 0xd940e7832d1c52 0x1c6c0708229037a) (w 0x43e19b82cd1572 0x1044152855d0365 0x73c1a48f670f72 0xb3407081bd06ca)))))))) (q (q (q (q (q (q (w 0xb7446441b3866e 0x59c471831683db 0x73401f825f0666 0x47c08781b303da) (w 0x1c6c185830f01fe 0x8a451b8ab90e56 0xb340e7832d0b6e 0xcf201fc365066e)) (q (w 0x22fc087c92306be 0xd9419b81cf007e 0xe54424403f837a 0x59e51b872b112e) (w 0x59c0d9c39507ed 0xfc0008867118e 0x6f47b08936837b 0x24bc4638a370e56))) (q (q (w 0x29c414041bd807e 0xb8416641ed9242 0x24dc1af86a5039e 0x1d2c395879503da) (w 0x231c1838edd146e 0x248448b800110ce 0xe4201fc1bd007e 0x159c31341bd860e)) (q (w 0x35402641ed8ada 0x740ff827504ca 0x38a4185830f00ae 0x15e1148979130e) (w 0x38a41ac82211ef1 0x22fc44282cf06b6 0x8be157827b00ae 0x97e157805704f5)))) (q (q (q (w 0xc1c48f87670249 0x8ba092cab90e36 0x492117c2cf03da 0x2bda13fc03f089e) (w 0x9fc14ec6511f32 0x30ec175427f807e 0x21a2196c4191d1e 0x24c2199c86312d2)) (q (w 0x1c2451b872b045e 0x1d2c3da8ab90e36 0x3fc08b804a845f 0xcde363871b059a) (w 0x5760e78f6f02b9 0xcf6166855b10d1 0x30c1a4cf6d1731 0xd960ae833d06be))) (q (q (w 0x30a147c0a3051d 0xa3c19e835f1ede 0x73c01f827f02ba 0xcf613f80b482bb) (w 0xcf2147c28f06c9 0x97c461415d82ba 0x1c2451b872b117e 0x20821b2cab90e36)) (q (w 0xcdc3ec438189da 0x22e44df81ff029a 0xb3c0f6822f06be 0x1ed419e815d06ca) (w 0x19ac2db8ab90e96 0x23ba0aec27f007e 0xc5a017c923005e 0x832117c2cd039e))))) (q (q (q (q (w 0x399c380420d89da 0x9fc3fc84f71e82 0xfc19e80a3039e 0x73c7b7820c86cb) (w 0xe1e01f833d041b 0x8bc42081df0701 0xd2419e41d783ae 0x2ec4814349807e)) (q (w 0x23c0eb8349045e 0x1fe41c3802f06be 0x9fc51b87cf06ca 0xfc19e82cd02ba) (w 0x5761148e288177 0x2ae438d81d79246 0x2ec1b78af684ff 0x1a940eb433d807e))) (q (q (w 0x2ae438d8a370e56 0x22fc38f88b683af 0x32ac52c80048693 0x2ae44c1811d0132) (w 0x13cc43784970eca 0x214c0f483ee800b 0x164648031000a 0xf0c00287e31175)) (q (w 0x22fc45b84d901d6 0x158c05d8281060e 0x75a002c03f067a 0x142b180bb0502) (w 0x2666c080ae800b 0x3ac70e858d1b91 0x22dc3a5879509b2 0xfc05d833d117e)))) (q (q (q (w 0x153401740af860e 0x26405784d901d6 0x2ec01f8307000a 0x13b40c44005867a) (w 0xc420c4c4970eca 0x30c7f583370452 0x1ed44798ab90e36 0x53416780a30e96)) (q (w 0x22e40ff8f6f137e 0x624167827f06be 0xb3419e8563030a 0x2ec00281cf0062) (w 0x23c11740c3807e 0x1dc4057802f0126 0x2ae424b87cf0d8e 0x278c0c88515146e))) (q (q (w 0x30c04c8f6f0aa6 0x140e782cd0062 0x1601f80bb067a 0x84a017caab05d5) (w 0x83c14d81a500aa 0xd647148a030472 0x1c6c08f811706b6 0x2ae43ec82cd0c86)) (q (w 0x21743b382af059e 0xfe4318853109a 0x180c39583950745 0x18c01f89ab146e) (w 0x8e2049c107000a 0x256c10983930536 0x7b40fe804b029a 0x1ed407f81171c52)))))) (q (q (q (q (w 0x1d2c3ec871b0d8e 0x12e16782cd1572 0x28c16585790a35 0x1572057c0930133) (w 0x1cd438d86c70b96 0x12c05740bb86be 0x24c0028063007e 0x12a44968ab2807f)) (q (w 0x277415283408127 0x18c46388530f0a 0x278a057c03f000a 0x1a9473e82a5047e) (w 0x30e3c28b790736 0x30c3528441126d 0xfc0578a370e56 0x30e08f813c815f))) (q (q (w 0x6641fb8a031ef9 0x5e40d286d702da 0x7cc0ff825b0186 0x39e41ab895b0676) (w 0x71431384770c7e 0x1b1c3da81ed0c56 0x16dc55c874b0e36 0x155416782cd0ade)) (q (w 0x26405741078502 0x1403181068133 0xfe04c80af007e 0x2ae402580bb10d1) (w 0x14031803f020f 0x5ca01fc099015e 0x157c01a806d0162 0x2be0b0803c8133)))) (q (q (w 0xbfa058c03f000a 0x124465e821905d2 0x2840a0887d0b46 0x104c503413d8abe) (w 0x6540c38d110283 0x28409e887d0922 0x2c404c803d04a2 0x142af80630bea)) (w 0x1fc03f060e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,1035948317663830047),(2,129208052826167),(3,8671010155020405497970),(4,1805962143481282566),(5,12618559321049605070875),(7,120410953343090),(8,606659232653117013927694352498),(9,1040430481513177223),(10,131956093378672),(11,14161666199),(12,136903090692231),(13,53174921293819925693719580242392301578),(17,1121525515335147634),(19,7464236255727811555028244787232802),(20,14362820694),(21,1135039059975864352),(22,576949579437717825921834164366),(23,8671010166567828275334),(24,16711901344),(25,1040455773166624950),(26,1058472920454586482),(27,175929444081696),(28,282282669899700407778874220570),(29,1135044006033735710),(30,129208120197234),(31,136355213951031),(32,41875712499087597571572102429506199583),(33,122113314147677672334180384),(34,139104395845792),(35,202317723639856),(36,344406966280489292627176340900462405435506),(37,716135566630379553),(38,1346594981489491974),(39,74961924144194459591065720),(40,1080982120619196528),(41,72846414689906435354992672),(43,767614102499545250082788401200),(48,139103052914721),(50,309521583516890365980823404559),(51,14698537099),(52,26297162157928485549760538),(53,132505043935377),(54,1058472920454709362),(55,3724368742833768260376478351312103170503753742),(56,10551947481160811274251),(57,1288047087694594065),(58,85772108693537),(59,43432857034778),(60,1080984319642722416),(61,68722698330144),(62,76473745654661374050680946),(63,111611974123661),(64,837756396002091039),(67,1080947483117223969),(70,12214755382),(71,208915598712892),(73,1058472920723611763),(79,12215099446),(81,1761313),(82,255045873415228714428810911771),(84,11437499269896189689875),(85,9298275986130812846194),(87,139103993389170),(89,14698135585),(90,138554572750880),(91,166028806201361),(92,12214255649),(93,1950127365846163511),(94,10604380193),(96,940948080690412007721328410677),(97,1396163716932059143),(99,9187564043223226974375),(101,9298194897142962077738),(103,409868250168680467),(104,175934544412704),(112,1396172515172605977),(113,837737704304345104),(114,5132066196407361559579368845656178),(115,32342455257716895141478406),(117,14362787926),(119,1080977162414317583),(120,14429650968),(121,8670960626971792859293),(122,995415378846400626),(123,16979828769),(124,13892837521),(125,69521278119894782356971552),(126,127001713762343),(130,623996742056138876513560248354),(131,9297676959546045898782),(133,8892389116447519326322),(134,83572547788824),(135,9298244507114385752123),(136,579420622632206807815378780215),(138,8338860649461973041266),(141,1121525515335426255),(144,7637672708778065272974),(145,131951998795806),(146,8855473085557179342880),(147,126458200121478),(148,109407246106646),(149,9150666038282174070815),(150,13892845710),(151,131951261278320),(152,74960263689512799902842935),(153,837748699420696601),(154,9298240006262598221958),(155,91276150149420263764385819),(157,5839142934),(159,3691298838),(160,71032915284527497791234162),(161,1058466322848481437),(162,10268844173),(164,1121528813870399670),(165,8855491060922825105507),(168,916177787546131378791088799762),(170,131951999451169),(171,270233571908861969),(172,1396163716931960857),(173,1396179110094872614),(174,1396179113316147255),(175,914293953456300074),(177,6288116491816483679071803713773590),(179,9335169481423848955936),(180,503637012845616319352831089184252593659910),(181,9335110971468507898056),(183,1058464124160827534),(184,7383693401798483610300884095459404),(188,1787947744971800582),(190,963870386419859479),(192,8671010166567827783815),(193,1080966175754780784),(194,9335137998015014060238),(197,193140409412957761349448032266),(198,4746653355894327899029282692218902),(199,75263749824805228659327132),(200,10604478497),(201,508936997013020697),(203,606657117106701645274896547980),(205,11807051216545395376158),(206,3579439764158967585178246059538173872339894287),(207,19109822904840388575423500195379535894),(208,238051180077078),(210,1823976541990764550),(211,1841990940500246534),(212,3858185466848698294028083097479201133080797199),(213,1837523629186318408),(215,262474420308425724203454652439),(217,1139547055837872161),(219,8855419008822787964959),(220,1751918947952836614),(221,1288047087694594062),(222,12483543095),(223,1117024664419778618),(224,76473413347497382798090256),(225,4125794409231288888138392282597397246993645578),(227,1472695771055865862),(228,14942272545964605792262),(229,31133529438102815655477258),(230,396188872907138494791183392795),(232,819738698756382743),(233,50180385232885341968700090921890496518),(237,492749472769627473792103545274663564492832),(238,85214298890254),(241,465521978768795551508016021619),(242,1823976542863245327),(243,14351814606019314769930),(245,247605841542286926641138581510),(246,203417369485362),(251,487326225001291244468859455561918526734391),(253,80273610948643),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(262,136901680381985),(263,14905419600110310195234),(264,92918531571846),(265,517946396431958042),(266,99515601338502),(269,9335169526511544115314),(270,194621209362531),(273,126450682527768),(274,76473229100791863128440966),(279,48058601809353645907959841),(280,1139543211305279520),(282,76473745587089785239273586),(283,62480653153573281178749314392631230519),(285,62265288065343995800830007),(288,7302553858654636807934968194465862),(289,14832754830),(291,2535600816102105216254874847871010),(292,517972787932479526),(293,143617366974359995321851920390),(294,170436315242534),(295,1058472370967797874),(297,2515303549404408924402198767779874),(298,5801393134317497642352485331558432),(299,1080990366620844054),(303,792375328036014906303717367863),(306,10994736881380184383498),(308,886401642377635721902182555727),(309,1139539364089143503),(310,69520835506141546326319119),(311,1058466322848129158),(315,9187564045424532250829),(317,21475762236),(318,1121528263039909912),(321,47832447057951),(322,1085430739296378929),(324,1135039609732071577),(325,76473745654661373983580336),(326,136905372786861),(327,623997044102910140258600804385),(334,139104932946034),(341,1657391190910009385),(344,508963386432938001),(346,175924612169745),(347,16174546993),(348,563013732343971872),(350,139104396075177),(352,1121528814138736847),(354,134152364900451),(356,166042362265635),(358,704545),(361,76170997573824014122450968),(362,11289668611578937106450),(363,139104396075040),(364,2028377149487147582856308617043978),(365,391843406298734606),(366,8486340012164682039351),(367,102816485367922),(368,3245579232650289614496578176213030),(369,265738768441663502),(370,100617327632498),(371,247603725516224686323537100806),(374,21476384800),(375,837768498751094899),(379,138554572242976),(380,8671010164368804855922),(381,1139547061341741286),(384,113254932422687),(385,1117001568769474638),(386,1080977172481572918),(390,100065222246432),(394,9187582057624823603383),(395,396188871173131056457101828151),(396,5132063720829772909830683879923826),(397,1139543212648161466),(398,396188871984801313647841730615),(400,9187564043223428407410),(402,11807051242935553966112),(403,175925820104729),(404,1139537156407230480),(405,9335174026812368273522),(406,9298240006267967594703),(407,491552),(409,9298239963925561212958),(410,5030634338628059645476522349961330),(411,71947690556305844643341567367108108311),(412,1035914783834906654),(415,132499540238369),(419,7637843856559558606982),(420,886434588963856399786253434935),(421,9335070435223637811314),(422,86871082917903),(425,9335174030110165229682),(432,139104932831451),(433,11585118260682304167978),(435,9335169526511544483992),(436,517972787999858726),(442,2515266397298923014271456770277404),(443,1441284382648148027),(445,127248593081348227099713558),(446,1139535512979595432),(449,3948013091777675517969),(452,1135039611879743612),(458,16979845277),(460,1135043456009134108),(461,21475328032),(462,175925887369248),(463,21475229728),(466,131955220398112),(467,1751943688038268943),(468,9150666050928169631776),(469,129207784546474),(478,9150670514939941576734),(479,1053963823470993606),(480,127006882013353),(485,12027736550504451858438),(489,86445796998760756637524026),(490,409845160357314579),(491,1139547061341700301),(495,517972787932028935),(497,9298212975317508284491),(498,986406528108871734),(499,1062978719843827884),(503,138550948626464),(506,58830448975883),(507,1139547055636545569),(509,9298240006267967348906),(511,86442144147048117584379915),(515,12175256455500821782538),(517,886458763679773548575596142614),(522,132506923385005),(527,129208120082546),(536,199018786078797),(540,1080984316354281584),(542,72544072504965201241653360),(550,1135020366264647741),(552,1504245711217672206),(553,1058456975187476648),(555,463918595677175822),(556,113813011087375),(561,1693485959163576369),(562,16980517037),(564,16979828881),(566,3357699275819103510550),(568,1121514515318685720),(576,118211795902578),(580,4612231017211802509372),(581,120410953375858),(583,118211661160562),(584,120410684416114),(585,16980304032),(586,13873068562593222631478),(587,428),(588,170434436194342),(589,226515569549344),(595,4026925088),(596,129208120172751),(597,9187564043223227007144),(598,132506722214088),(599,1855615549439942772),(601,74962256185607575356833823),(604,63228026216470),(607,188022327492630),(609,1121520566727778418),(610,1540278906820018198),(613,916141522391061676920597569591),(614,9298244509318241706126),(617,16711868620),(622,36574286205931623916429337),(623,14430077081),(626,1040445325591035990),(627,16711778457),(634,1139547608681250930),(635,16711409821),(638,20267163662),(642,12214255644),(643,3209981187697836023822),(644,1134993971475644446),(653,1135043458022400058),(654,113260302041103),(655,43432857034774),(663,126457998794886),(664,132501688426545),(669,119852807495711),(675,1693419988130259017),(677,17594266632214),(678,8389091360),(680,968390482010357899),(684,194620672491619),(686,175930249535536),(687,129208120270962),(688,15705358563),(689,15436898419),(690,15705333875),(707,68723436552224),(715,62565896143685233074757654),(717,86871620321313),(719,13282196226605859799080),(725,1450016),(732,3221569574),(734,2028456387322359838346022978994186),(745,129207314784410),(750,5801279234161443803774831741747232),(752,1612416773058781282),(753,56628540162062),(754,75264524660099074420359198),(756,1017933926738837618),(761,1139539913509404845),(762,1058472916629209118),(765,1504245711217672223),(766,1121528812595151024),(772,8855256894083166822423),(773,21475098641),(775,416),(777,58830449360938),(780,139098757996576),(782,30238918754318),(792,76171477306278366437564558),(795,134155586650226),(796,134154512908402),(801,491568),(802,563013732679901244),(808,139104933027954),(815,1116979572227964958),(817,9335169523759611019379),(818,626472622134709627167352127603),(822,206716307144808),(823,136899802103841),(824,25233924212),(827,1040449725517127830),(828,76170812840636257952587798),(829,9150666053128802877545),(833,9335169526511544615112),(834,1711436585663037500),(837,9187537018878160076914),(847,968357486459609111),(850,175930249535520),(852,1085497260689489952),(858,14315123789751604543522),(862,15089887040847405711394),(865,16979845273),(866,3514655),(867,3547451),(868,86871888822305),(870,1139547609016713330),(872,393248),(874,10551803340134145040398),(876,842271545871089778),(878,3383583),(880,5839044630),(881,72544035498893657992978474),(882,138554572242993),(885,32987429388305),(886,3187043),(887,3186987),(889,1035927979517337616),(890,1630362445917470779),(894,17594266599438),(900,3547439),(901,3186995),(902,1540278906014588953),(904,86871686496284),(906,216190376380383246),(909,3547447),(910,8486213926214093299735),(912,136905372278929),(914,1612345298024710199),(920,963857191877664907),(922,3547457),(924,2028471242300489109506482273075206),(925,3318099),(926,4612167953621134778447),(927,80273610948709),(930,235851083202582),(932,1080990366620844071),(933,420),(936,3514703),(938,927828394858102817),(940,1035908187906162790),(942,136905372336297),(945,9335038907277064642675),(946,3514711),(947,925728),(948,13356005721448725102666),(949,3416411),(950,132505379897520),(951,2312442300355490579888528234397719),(952,3514715),(955,1080944184179867760),(956,10551893424771143295001),(960,2914833282518483197974),(961,2312442301262406305528384630046738),(962,8120565792),(963,9335174029561348718773),(967,9298276019114752237646),(969,8080637785666051260531),(970,3449191),(971,29058531360),(972,3481963),(976,15089999657227509891106),(978,1053922586415644778),(983,1017933926604423282),(984,68722698223645),(985,3416435),(986,3449203),(987,1139543212379840688),(988,1286297),(991,10551929453568162258970),(993,8389599347),(994,16979853469),(1000,563016481593065532),(1001,113812742324363),(1004,3691397142),(1005,47832447205401),(1006,139104395952301),(1007,991348),(1008,424),(1010,68727597858920),(1015,1139539913106628796),(1020,16711401505),(1032,120410953302163),(1043,900806797161537566),(1048,711654513299431454),(1059,1121511768218574962),(1074,1139542662825287794),(1078,4612203994514123972650),(1080,837749804301860922),(1082,940939013525403965817992208413),(1085,1139547610090717298),(1087,539769060099315557196938428422),(1088,32438948806682),(1091,98968060395688),(1099,175925820129309),(1105,175929444237344),(1111,335904),(1116,68723436568618),(1136,124259109585010),(1144,1441220607818858525),(1146,206716575621235),(1156,1139547609620996210),(1162,9003029041347177382002),(1167,131953878056992),(1171,986399381619105906),(1181,1360149212691685393),(1184,63779392733266),(1185,15168348274),(1187,3449209),(1192,3383599),(1193,113648177664750485859344414),(1196,13893189647),(1199,58827899101234),(1201,3481959),(1203,991336),(1204,68727060520992),(1205,990912325082046578),(1207,270242368740130830),(1209,127008023109834),(1211,16174678125),(1212,56628540211214),(1216,129206509478030),(1217,3547423),(1218,118211392708743),(1219,1360143716006101034),(1220,927841589400092687),(1222,21475762208),(1223,2080555025),(1225,1693422187489157224),(1226,13892698183),(1227,113812742332561),(1229,1085496717980836020),(1230,1360145915297792014),(1231,166033839439910),(1235,16711393425),(1236,562999985160060959),(1237,8121098272),(1238,8043600154838469697559),(1240,2213875027614258954266),(1242,711652309847171095),(1243,7583793184),(1244,9335137989766931775669),(1245,3449143),(1248,1017931725836279922),(1255,16979853465),(1256,16980353224),(1257,1139547609687761010),(1258,1080977170870697999),(1259,16980336800),(1260,3481903),(1261,1121528812594897041),(1262,262161),(1263,204817),(1264,3383607),(1265,138550948626493),(1266,1139531664151781490),(1268,1288072926284996630),(1269,4612167953620597465117),(1272,487304290122605574901487157185215698616354),(1274,66498484090639526938230929),(1275,17044175241230),(1277,139103053766856),(1278,3416445),(1279,136904634491087),(1280,136901412724822),(1282,1139547610090455154),(1284,270242368471695374),(1288,8486322015906839584791),(1289,127008023109774),(1291,188030649032726),(1294,139104395829424),(1298,71032952232058840738758770),(1300,1139547610761625714),(1301,64684246675877802044678174),(1302,8486484121853924925523),(1303,14429692049),(1304,1035930179346415677),(1306,1139534962686836850),(1307,413),(1308,58827899101210),(1309,8389091376),(1310,8633787858466026315806),(1312,1139547610493157490),(1313,8634112156672665083962),(1315,16174882992),(1317,16980582641),(1318,1139539913106604205),(1319,1121528813870309583),(1320,931007081019862663705517760542),(1321,321),(1322,16174678121),(1323,1950190589711351839),(1328,1035947773277192231),(1331,3948067150369521065998),(1339,12765664862997775466522),(1340,9298275992726473170974),(1341,1139543207480066078),(1344,1085496717980688557),(1346,9150638968851158327395),(1349,1139534963089514610),(1352,10551929466762301792281),(1353,463914196288331787),(1355,129207784136843),(1357,129207314800782),(1360,1139543212648317098),(1362,8634112154473641828406),(1364,11142315362309506523184),(1368,986406525491798130),(1371,139104060407989),(1372,432),(1373,3416427),(1374,13423075485),(1376,15053083657681976754216),(1380,16175136817),(1381,98967590625448),(1386,16107307057),(1388,14020088508102268911676),(1391,837768498281513018),(1392,14832853192),(1398,1761484),(1401,50033080918045),(1403,2040012),(1407,120410617782426),(1408,1017933924591100018),(1409,29058400273),(1411,986402131606552718),(1412,1135033560404377661),(1413,1080950781652107279),(1414,968389382498762887),(1415,233649442471950),(1417,1116979579208007713),(1423,14765252753),(1425,990912327095312498),(1426,311),(1429,4243233078744013463607),(1430,810742502202261534),(1431,76473745587107379573063794),(1432,129207314866290),(1433,1053941280395296874),(1438,74962293205176722878677106),(1439,8043748803866770071667),(1447,76473745654662473360932978),(1451,175930249314333),(1452,10670751777),(1453,1135039612953886941),(1455,136905372786864),(1457,1671321),(1458,16174096433),(1461,517973337956999210),(1464,1139539913509298381),(1465,9187564044872695849074),(1467,886435798775119776134854410298),(1468,1441290985154633760),(1469,1085494518957400233),(1470,63225878470678),(1472,517972784979566618),(1474,115460667285618),(1475,94912114339020486568452129),(1490,1121523315976364201),(1498,1058472370632253645),(1504,1058466323049701515),(1507,1139539912234213546),(1513,136905372827879),(1520,1035948325181448397),(1528,76473745650166570851860680),(1534,104576695564619044209549341),(1541,14765236369),(1544,66528037625888),(1551,9298280541963685781725),(1553,9335137995815588044944),(1564,1139544860908806301),(1567,9298240006267967471818),(1576,118211594018951),(1584,114852565094406983399596124),(1586,1085494518957662409),(1597,916177787583101432530488442964),(1599,1085496717980950733),(1601,1630361895557636173),(1602,13318999609771288756258),(1607,127008761258150),(1619,1441220607819079721),(1621,12618090908207934595091),(1622,1441220608355901472),(1625,1135039612953878729),(1629,121510733349021),(1630,1044962122311057576),(1631,1139544862318362829),(1633,10551929453568162258958),(1634,1085496717980852429),(1636,1121523315976560841),(1637,1044962122311319758),(1640,29922832695026112912244742),(1641,1139547610493149365),(1642,1139539913106481325),(1643,1139547609687875765),(1646,1612416766616059942),(1650,139104932962539),(1652,139104597278893),(1660,129206509478086),(1666,126458200187082),(1674,15089945614031377539106),(1677,13651153627726985224245),(1680,129207784562827),(1682,1058472920723677391),(1683,1657391190910009447),(1685,13208413748962376736809),(1691,13893156879),(1700,1135039612953886923),(1703,9298280541963685626060),(1706,139104396075212),(1708,139104396075184),(1718,1121530463137489065),(1720,1121483178768482438),(1725,1441220604194979857),(1727,1139543211507310793),(1728,16980582621),(1729,16980582560),(1737,9335151511563211866289),(1749,1747451634491203618),(1755,1819509228529131554),(1756,819754099772031030),(1759,119861130453138),(1767,10537345169),(1775,11585118287072999202845),(1786,13355929156955920539687),(1795,1040455772025569414),(1804,8523413693780991590534),(1805,1058470171944542378),(1810,11031603344631304355874),(1812,1396179110363324454),(1813,136905372819687),(1825,9150666051479267508390),(1826,1121528813870399654),(1829,1139539913509134509),(1833,37783396502000237560561704),(1844,9298276032309361516649),(1845,9298240006267967209642),(1846,13577348635934797389872),(1850,1139547610761617589),(1852,1139544862318485692),(1854,175929980878865),(1860,1116991675178483832),(1863,129207314800775),(1864,1139547611097522381),(1865,128103306305670),(1870,124806650757288),(1874,9150404784419448447030),(1875,8855419025868774957083),(1876,120410953343179),(1878,8486430102296889712670),(1880,1040418382992457758),(1882,1121521114201645228),(1887,1035941176207327271),(1897,963870386016215063),(1900,1035926881885814886),(1902,1117019163639873575),(1905,1396163716931960863),(1911,138554573168781),(1913,11807051242930184871984),(1917,8855211862487154671756),(1918,1035914785915191329),(1919,1117027412125221016),(1921,1067448230181216398),(1927,91284894117785883143143462),(1934,127007485730951),(1940,8892389103251701981326),(1945,1085497266461548686),(1946,8043744286519219970071),(1947,1085496716705767594),(1948,1085496717511073962),(1955,132506654941360),(1959,16979796113),(1960,139102986346675),(1964,1058470171944542394),(1965,1612416773058781222),(1966,891425031574052344718489354278),(1971,16174678176),(1975,16711418013),(1981,1010267275345448851108805279782),(1982,549957784193497929607120731413282958934050),(1983,487304290122605574901487157182466651111458),(1990,132506654679185),(1994,1080962878159519856),(1995,111829881506892948957519927),(1996,139104597401805),(1999,13208386729564038815799),(2003,1080992565912535083),(2004,708177872841491411418101317646),(2009,132506654941293),(2012,9298140900131283918875),(2014,72846414748459278966317232),(2020,1135035761441079339),(2022,1040455771018895529),(2026,130304208887976),(2030,136905372786737),(2031,1117010368755138712),(2036,14698094737),(2037,8486484144393913065499),(2045,203417369329699),(2048,74962293200719308108980422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a031c5a91995 0x274204cc74b0f6a 0x17c41f340a18b4e 0x28465e40b195ee) (w 0x28605882170be6 0xe1209ecce5156d 0x174c3f781bd02ea 0xfc293813d15ee)) (q (w 0x29342098af682c3 0x58601f852702c2 0x5b674e8d810279 0x6f20b9caf7007d) (w 0x8643f7838509ee 0x2840b681730a72 0x5b61838005007e 0x18fc26c809901d5))) (q (q (w 0x5b40b9853919d2 0xc1c050855502c2 0xfba04cc03f000a 0xfc04c80a189ee) (w 0xa3c01f4161837a 0x8320b6c09902c2 0x2640b681ad020e 0x1a2a04cc161007e)) (q (w 0x136419680630282 0xfc2af832b007a 0x18e04c8307000a 0x18c011899b083d) (w 0x1401f80990abe 0x8e0a5891c800b 0xfe41183271085 0x4c2031c1ef0925)))) (q (q (q (w 0xb340e7820d139e 0x41e3b389248133 0x2502098c7671239 0x12ec073862b05ea) (w 0x164408f8117133e 0x230c0c682290e4a 0x22fc5218b771182 0x2ae43848307117a)) (q (w 0x143a587b50f2a 0x249412f891a8283 0x1c6c3848a370e56 0x28420a5c0051572) (w 0x2df4164814d066e 0x52c1308b8102ba 0xb340a082cf03da 0x1c6c3848307024a))) (q (q (w 0x4963a587b51572 0xb3c130815d0195 0x1d8c4fd8bf08197 0x45c2dd81c28283) (w 0x84c5be8a7700be 0x3fec7cb84970ee2 0x1d2c3da82cd08e6 0x206040885280bf)) (q (w 0x24920a5c1ff0591 0xe54422415d931a 0x41c4af876706ba 0x247c16781bd000a) (w 0x24944b4892a820f 0x22e44c6893082c3 0xb3c083816104c2 0x1451b872b123e))))) (q (q (q (q (w 0xb9a04cc099020f 0xd641ad81170442 0x15602a8b7d133e 0x1ed4482816900bd) (w 0x267202fc2cd0e96 0x9845c0895f00aa 0x1c2415789d700be 0x1d2c3da81ed039e)) (q (w 0x2ae438d82cf0186 0x218a02ac2cd000a 0x5341c98137066e 0x24945c0895f16fa) (w 0x26416781ed00aa 0x1c24092856f0296 0x143a587b51572 0x10bc1234055820e))) (q (q (w 0x8344638c610556 0x230c46482af0bb2 0x1f3c3d388bd1182 0x52c02a8107146e) (w 0x17e0028ab90e12 0x1451b872b1de5 0x21a204cc05f00aa 0x2df40a68137066e)) (q (w 0x2645c0895f1476 0x1c240a58055020e 0x17c16781ed1572 0x17c5c3874b0f6a) (w 0x2ae438d86c7020e 0x8d417e878680ab 0x1540028307140a 0x17e0028561037e)))) (q (q (q (w 0x1e9c693820d118d 0x17c4648a370bb2 0x247c00288c1117e 0x1b0c11b405f9186) (w 0x28dc3e0805f0102 0x125c3b28ab90e36 0x247c106891f059a 0x119c07c87f280bf)) (q (w 0x231c08282ab048e 0x28dc2ec87a7041a 0xabc040805f1192 0x22f446088c3123e) (w 0xc3a02fc00510de 0x3f43864099844e 0x1b34235813a8187 0x2b54234884481f3))) (q (q (w 0xcbc1ae839f0ece 0x2d402f8a370e56 0x73c3e28190816b 0x20040f0884281fb) (w 0x1d61ca8074820b 0x320c0d5859912cd 0x191468a84a11ca6 0x30456c856f0566)) (q (w 0xce40cd8ca706be 0x2184426885d10d2 0x17c000886710c6 0x1cac30789fd1576) (w 0x3060028a370f82 0x20c31f8d930191 0xfe44ce87df06ae 0x13c41fb803f04f6)))))) (q (q (q (q (q (w 0x28c0e78f4f08d2 0x2ae43848a370e56 0x1d2064c865055e 0x17c06480bd0d86) (w 0x360c00280b500aa 0x211203ac0b5039e 0x3d3c234882503be 0x5543618086817b)) (q (w 0x1d605a8075017a 0x6e43ec80d31101 0x874309805903d6 0x88435e86b50efe) (w 0x2aa44ce899f003e 0xd641ad89191f92 0xabc13d855d1de6 0x28dc395805f00aa))) (q (q (w 0x1d455c87090296 0x47c04c401f800a 0x1bb410e83f503d6 0x28e415382a91b56) (w 0x28ec1b188b9062e 0x24c44928fa706be 0x154060801f1226 0x1b1c38d81cf00be)) (q (w 0x1d455c87090296 0x15600280b5059a 0x377c4128fe9120d 0x2b547b7884503be) (w 0x7c49889251476 0x1d455c86c700aa 0x1402f80b5039e 0x185c0168996803f)))) (q (q (q (w 0x2aa4518402d814e 0xb0c16240558726 0xd5c2eb895f0dea 0x3aa02fc6950d22) (w 0x38c3f980e100c6 0x6f433f8307117e 0x26c04a81ea80eb 0x178c18580eb0476)) (q (w 0x18c0f78f4f005a 0x20fc3f482610452 0x225c30c88431462 0xcbc4ee81bd00ea) (w 0x2ae438d8a370e56 0x1e1415482a7054a 0xb600f8307000a 0x1fcc031c7b7163d))) (q (q (w 0x186403187e8810f 0xa940168087112e 0x28dc3c289dd0e56 0x6f2016c01f037a) (w 0xb601688c702ce 0x22fc03a8229016d 0x2ae438d8709005a 0x4147a7803e80c7)) (q (w 0x8a424c81cc80eb 0x1544af8a391fd6 0x6f4031839500ea 0x1cac01681cf13ae) (w 0x2ae438d8709146e 0x4cc40a4055800a 0x18e29e87b9163e 0x20d40ef81e101c5))))) (q (q (q (q (w 0x442031c67f00c6 0xc1c29e87b900be 0x2742043c60f1576 0x1d402f86f51f66) (w 0x18fc6658555010e 0x1144b387df0b1a 0x1cac55d80550096 0x73c0028a370c1e)) (q (w 0x6f401680630146 0x6f401681b3003e 0x1561638374805b 0x15202fcc850b3d) (w 0x1b4418582790552 0x15655c871b065e 0x1d612e82a7130d 0x1b4402a836b13e1))) (q (q (w 0x7c3028a43065e 0x22f4437866b0cfe 0x1d43a587950452 0x22fc0168ab90e12) (w 0x1b42043c0051182 0x242403e40999fba 0x1ffc2348a3080fb 0x38a43058229065e)) (q (w 0x2ae438d8a370e56 0x3d4411a4087810e 0x15840438d81140a 0x21e0168005060e) (w 0x7c0438e9115ed 0x12c0314087805a 0x12e043802d0ff2 0x12947a88361165d)))) (q (q (q (w 0x12c43d8a05046a 0xb400283070ac2 0x32fa031c0870146 0x194457b83b3095a) (w 0xb403185a10096 0x2141ff402d803e 0x1f62025cab91306 0x8b40d281e705a2)) (q (w 0x83c35a87911eba 0xe6c1b683710f42 0x1d2c3ca8a370e56 0x1b441b689f080c7) (w 0x1e5451b872b0736 0x12c03140858e96 0x3dbc0fa87f3056a 0x7c302839b13c6))) (q (q (w 0x22f44378a370e56 0xb446480051182 0x290c45f80010cd6 0x146a025c853000a) (w 0xb402580a1005a 0x12c06583248097 0x2ae438d8a370e56 0xd22025c005005a)) (q (w 0x7c1838a4303ee 0x14016874b0f2a 0x24aa025c04b059a 0x1c6c02580cb0176) (w 0x12e002802d1572 0xc3c1b682a90edd 0x1cac1cd86d10616 0x18e55c871b146e))))))) (q (q (q (q (q (q (w 0x116c1dd8cdd1a91 0x1d4031408788ba 0x230445f88c90452 0x1c24025886f117a) (w 0x12e002802d1572 0x28601680010a11 0x2a4c04d81eb0615 0x1e5438d808711de)) (q (w 0x8a448c801f0e96 0x24ac55482a900ea 0x20c55c87090096 0xb47e489230bc6) (w 0x2f846a740a7800a 0x12c35280a6816b 0xb82025ca370e56 0x248c55482290726))) (q (q (w 0x29e16681cf1232 0xb4000833f10d1 0x3dbc0258081003e 0x20602581cf0322) (w 0xb446482dd118d 0x244418e892a816f 0xd7c04782e08177 0x73c11480bb014e)) (q (w 0x28dc3e7810f059a 0x2dc0e78ab90e12 0x12c002802d003e 0x13b401f40b78102) (w 0x3faa01fc1cf1ede 0x29c51c808f045e 0xc44f1820d007e 0x28dc3e7872b1ede)))) (q (q (q (w 0x140168ab90e12 0x12c0e780b70102 0x40508852807f 0x20655e89e28097) (w 0xfc0258cb30736 0xb400f8a370e56 0x30c0ac404b800a 0x125c3b28ab90e36)) (q (w 0xfc1448236811f 0x2ae438d8a370f82 0xb400f84970eca 0x28602582cd039e) (w 0x21a415b80810c85 0xb40028cb3039e 0x7c01f80010096 0x28dc39580a106ee))) (q (q (w 0x12e00f804b039e 0x12a040c5ab0c2d 0x28600f803f0132 0x2840e78c1f0aa5) (w 0xfc01680050096 0xf640294005803e 0x225c419400f801e 0xb636a880a803f)) (q (w 0x2e401fc7671159 0x4091404b800a 0x66a029c04b071e 0x218c157819101ee) (w 0x14c51b872b0002 0x219a025c04b071e 0x12c51b80010936 0x227404f801e8143))))) (q (q (q (q (w 0xe3c0028a370e56 0x21a2053c0a1003f 0x214c02280b7877a 0x29c0e7804b0002) (w 0x2f60028b588177 0xa2053c0a70176 0x152c0d4898109a6 0x22647dc890d0106)) (q (w 0x6dc3b586c51f52 0x29c221860f092e 0x2ee2b18f590b6e 0x134c01484e704a9) (w 0x1b147d480831302 0x29c1998497036e 0x30e20c82248183 0x2bda064c35d136d))) (q (q (w 0x32e2b180a716e2 0x129c3f989a713c5 0x230c1578ab91606 0x32c05d80e3814e) (w 0x2ee06580e30666 0x2ee05d829d014d 0x9bc21c89e3136d 0x29c1c8801900ce)) (q (w 0x2ec07140cb8176 0x2ee05d80cb0182 0x3e541198d71063d 0x107452680b11d6a) (w 0x1d9c097877705de 0xe4400c89d1027a 0x2c605380bb09d2 0xe4400c8419005d)))) (q (q (q (w 0x6dc17b402f814e 0xbc05880e30666 0x2ec017803d0176 0x292017c0a70ff2) (w 0xe42dc835906b6 0x1cfc15789b704c2 0x1e94438875903f6 0x140338b010872)) (q (w 0x2962b080a70032 0xe67dc803902c1 0x2c617284910d99 0x2ee10582090c6d) (w 0x194400c80670162 0x274c2be83be8163 0x211c18988871482 0x35b4058887b0d9a))) (q (q (w 0x269c0c140c18ca2 0x19c48383831006 0x230c09789250eee 0xbc05383910032) (w 0x136448a40cb8ece 0x3de32888650ac2 0x36fc07689d301c9 0x3041358b2f002e)) (q (w 0x219405880f709b2 0x32c0528390802f 0x25a401c40a5805e 0x2ae4384814b01c6) (w 0xbc0658017000a 0xac05280a70722 0xe4401780cb002e 0x25ac0c74039814e)))))) (q (q (q (q (q (w 0xc5418f40a5814e 0x2ec1048205022a 0x19c57080a50416 0x29c27483910032) (w 0x278c4d38808814b 0x3f2449589b10706 0x2ee0538fb9121a 0xe405281b7123d)) (q (w 0xbc00b80bb0196 0xe405280a70722 0xac157891f0196 0xe4405380cb002e) (w 0x29c3fc8123005e 0x158c66284d2802f 0x24640ed89228057 0xbe053866b1132))) (q (q (w 0x31a01cc2771aa9 0xe42b28e45174a 0x29652785a119a6 0x5a05dc2a50f2d) (w 0xefc5a740c18636 0x158443d89430a5e 0x640588d7f0182 0x2c600b80a70722)) (q (w 0xa946a4895912dd 0x3061af85a116be 0x116c063c0bf057d 0x2946a485651f9a) (w 0x16841468e2b16be 0xd1a018c03113fe 0x11426c828b024e 0x5c01582c08197)))) (q (q (q (w 0x1364160402b814e 0x20d2071c0a7002e 0x1fcc4d382850f62 0x230445f88c913ba) (w 0x6400b80310196 0x39601580a70722 0x2412017c02f1255 0x3ec4d48587050a)) (q (w 0x18143078abb005e 0x6400b80310196 0x39401580a70722 0x116c06385528057) (w 0x35245ad85651f9a 0xa347158b5f014a 0x29c1c8802b0b42 0x138c4ed402b802e))) (q (q (w 0x27742d687f315be 0x38c1c88b730102 0x153400b802b014e 0xe4405889ff0712) (w 0xbe0158017014e 0x35b405687310021 0x2fc5bd83230466 0x10dc22d84ab0aa6)) (q (w 0xc8427684ad15ee 0xa342748bd316be 0xac01785a1149e 0x5c05383910032) (w 0x1fac4d3882c8023 0x21a46bd876b10ea 0x1cac3e7860f0d8e 0x28dc55c885b0196))))) (q (q (q (q (w 0x142200cc0190062 0x4442980190162 0x660538391002e 0x218443482610181) (w 0x214c00c8e2b1496 0x1fe400b80a70022 0x3244194011814e 0x5e44e88ad013e)) (q (w 0x660088005071e 0xab47b381ef0fe1 0x20cc1ae84a7054a 0x29c27b8005113a) (w 0x441c780190022 0x46002801116b2 0x9a43c787e511dd 0x663f089630b1e))) (q (q (w 0x5a015c4eb104d 0x269c52b4017800a 0xe3c55c88630306 0x5e00b80530ece) (w 0xb6548809d0059 0x2f400b87f90095 0x37c0d14017802e 0x27743f5402f81d2)) (q (w 0x43dc88308063 0x14f405b404b8142 0x12c2cd86c91816 0x40508853002e) (w 0x2025c4ed0003 0x269c086405389b2 0x2740168a9105c6 0x1fda016c4970d8a)))) (q (q (q (w 0xb42ee89dd134e 0x4424b86c507a6 0x12c02980290002 0x214c52585088023) (w 0x1fe400080170022 0x2d6400f80018002 0xcc4000c001000a 0x24844368936800b)) (q (w 0x24ac33d89928023 0x5e51b87c11252 0x1e4a008c011125d 0x403c891d02be) (w 0xa64368868803f 0x2016c2df0001 0x99c000404b86f2 0x1e636c800080a7))) (q (q (w 0x2040c17f0001 0x5dc00040a182f6 0x29e1aa8000814b 0x992056c37f0001) (w 0x1416a40b1800a 0x2f61c58000816f 0x2060c38d0001 0xd4400040c9869e)) (q (w 0x37e1a180008197 0x2071c3450001 0x335400040e5924e 0x3b666b800081d3) (w 0x207bc34b0001 0x2f0400040fb9cea 0x41e0028f0e820b 0x2086ca8b0001)))))))) (q (q (q (q (q (q (q (w 0x141ba410f9646 0x456002887e8223 0x208fc37d0001 0x2a0400041259c96) (w 0x4be4e08000824f 0x92a099cc390001 0x3cc0004137800a 0x146028800081e7)) (q (w 0x6ba000c1e30001 0x143c1413d800a 0x156002805482ab 0x18aa002c00500c5) (w 0x44c06a80d7154a 0x22cc752862480c7 0x2a1449040d5954a 0x22a443688b282b3))) (q (q (w 0x1dc453b8f3482bf 0x58607584970a96 0x79c0c5878d0481 0x284052821482cf) (w 0x13342f0845c8143 0xa443040a58aae 0xdcc1ce402990be 0x5a604f88331166)) (q (w 0x22820a9c1530a09 0x22ac41988b317fa 0x22b20b6c8a5013e 0x218a0afc8ab02be) (w 0x294c0b440298052 0x21a45ab882c82e7 0x5de234859a82eb 0x152a0bdc44d065d)))) (q (q (q (w 0x125c36281bb003a 0x22944f58832803b 0x214445588b31142 0x2484158880682ff) (w 0x39a47cf418390ce 0x61e45989231256 0x26ec185871d0fb1 0x12cc1d441898e96)) (q (w 0x63e091818d8ece 0x20c77e81451df5 0x964157829f130e 0x73c3f089d900a6) (w 0x3b8a029c18f0172 0x14c0a2c8630e92 0x26ec0c782cd0172 0xa1c33240538e96))) (q (q (w 0x14e02980e30cc6 0x1bcc49d80fd0245 0x1f842dc89d90e92 0x14e12c805315aa) (w 0x267c14f898704d9 0x1b8c4744195855e 0xea44ec80b9032a 0x6562b1832d0fc2)) (q (w 0x261c5308a110971 0x1f844ec82af133e 0x5140ccc0b9059a 0x26ec0c782cd0172) (w 0x65612c81950e96 0xa41d489ab0965 0x2c220cdc0170022 0x12243ff8efd1b9e))))) (q (q (q (q (w 0x7c0c3893b10da 0x276400b80110052 0x66c05187e112c6 0x440cc82568023) (w 0xa40cd82cd023a 0x14c12c819502be 0x1bf409e81ba8023 0x73c0308552803f)) (q (w 0xbc0534029831e 0x17341fd8eef0002 0x14e16180a6805f 0xbc1cc406186ae) (w 0xbe0e7856303aa 0x20c58981210305 0x4860e789791cda 0xaac4818519048d))) (q (q (w 0x484490800318c2 0xabc023860f13fa 0xe51b87a70bb2 0x66595801911d9) (w 0x64490802711c9 0x5c0c385d90006 0x29440ea802f0732 0x514157814b008e)) (q (w 0x26ec0c782cd0172 0x1e9c3e089d912c6 0xa451b87e10e96 0x389408340038022) (w 0x134c77180ea8023 0x7c4ea8b71002f 0x125c3a586c51376 0x218c44680030ac6)))) (q (q (q (w 0x1d9c3a4891d115a 0xdac07340198b6e 0xcbc15480630232 0x94c02a86d104ae) (w 0x249430782490f66 0x22b448e87490032 0x1d9c446891310c6 0xabc0b440198cfe)) (q (w 0x9640668000804f 0x116442b402983a6 0x129c1b88106805f 0x5e40f286f91b6e) (w 0x241c61f83fd019e 0x25c048832d1302 0x16dc00f808313aa 0x244c431888d1262))) (q (q (w 0x212023c7e113b2 0x156011892500ea 0x27644dd815b008e 0x125c3f0874b0d8a) (w 0x22b448e89310e92 0x643b3888d1226 0x1fe4001866b0ac6 0xaf456540038006)) (q (w 0x158c00cc1271542 0x42419440758006 0x39f43c282990dfa 0x28dc3958edd0452) (w 0xc2c16881e4810b 0x22244888db70243 0x94c22f8876827b 0x184c1dd856907fa)))))) (q (q (q (q (q (w 0x4f42ab824906d2 0x178c4c38083013a 0x26ec0ad87e113b2 0x15a4073413d8e96) (w 0x18c08c82a906d2 0x1b1437e8979003e 0x26ec0ad87b5092e 0x1b420a2c1ff0e96)) (q (w 0x5160a2815f852e 0x794151413d827a 0xb446db811901ce 0xc2c3c2823d061e) (w 0x243c490891b1db2 0x2140ad813d110a 0x1f844ec867f08ca 0x198a042c74b1376))) (q (q (w 0x1cac5b585d705da 0xa543cb4169946e 0x60c5b285768307 0x1f844b18aa51572) (w 0x22ac0b487971152 0x21655c80851152 0xc2c1ab825900a5 0x2184197822902d2)) (q (w 0x26ec042885f10a2 0x14e00180750e96 0x1d640087211665 0xa9403a897716d5) (w 0x5142f189870116 0x1d63f089d90452 0x1ffa042ca011041 0x3b6458181458e42)))) (q (q (q (w 0x23455c846500ea 0x14c335801914f6 0x36aa00cc0030ac6 0x56c187809103ce) (w 0x226448c8785003e 0x26ec24b86c5126e 0x7a029c2290e96 0x276424b86c509fa)) (q (w 0xbb4053401f8fc2 0x19203acacb110e 0x19b408982010ad2 0x7c3e0830f0616) (w 0x1d2c4dd82290b6e 0x79c1874169946e 0x21dc0ad87851b56 0x2743a589bb11c6))) (q (q (w 0x19040b441878122 0x5a62db801900a6 0x7946688db700f5 0xff41dd80cf0af6) (w 0x2a6c485845b08ba 0x3a24476815b047a 0x2440b48917112a 0x7c0418097013a)) (q (w 0x16dc00c822900a6 0x258c0018563024e 0x1ee3a589bb0fc2 0x5a649087c31245) (w 0x19c203dc01900f6 0xa94257418f8f82 0x29e44338785146e 0x1ee001801900f6))))) (q (q (q (q (w 0x65645885710cd9 0x666151805b0161 0x1c2c05b8627032a 0x34c1538dab0dde) (w 0x16dc37e81bb0f2e 0x1b1455c88a710d6 0x276451b87c1092e 0x2de3a587b50fc2)) (q (w 0x229422d83fd019d 0x262403280cf9536 0x1cac65680b70106 0x22cc4588ea5146e) (w 0x21ac45388a910a2 0x67a03dc01900f6 0x94c131825d05b2 0x24ac2ab82491a56))) (q (q (w 0x1f844b188991232 0x1d2c4dd822902b6 0x34ac2b4820e832b 0x9742ab8f9f034a) (w 0x7c031811904c6 0x276437e84fd0bc6 0x56c3da87e112c6 0x66e3a589bb0452)) (q (w 0x21e3f08963010d 0x91413181a71ef5 0x25e42f180630232 0x15dc3a587b50dfa) (w 0x67e3f089630452 0x18c03285690cd9 0x1d2c3da8a370f82 0xc2c100819b0c82)))) (q (q (q (w 0x1d2c4dd8195061e 0x27418141958452 0x1c940cf83bb0106 0x65444a81591252) (w 0x5663f089630c0a 0x248c0cac641031d 0x68e51b81591242 0xf7c2ef805905cd)) (q (w 0x1662f18b6b0c26 0x39c0108ac912f1 0x56c2c682d100b2 0x3e7c69587250c4e) (w 0x21844348a3d0452 0x217442f8a7910ce 0x1f844b181a3109a 0x863a587b51376))) (q (q (w 0x1f4434284330e71 0x16606e813705e6 0x16411580250491 0x1b1437e81bb07ea) (w 0x1ed431387cf092e 0x28dc3e085470e96 0x20c318898880b3 0x22c475288ab00b2)) (q (w 0x214406a88b3154a 0x8443588a71152 0xc03d874b0f6a 0x134c075407b8032) (w 0x8a418880dd823a 0x5a09bc74b1376 0x5e114874b1376 0x1bf466181090109))))))) (q (q (q (q (q (q (w 0x512042c4970d8a 0x3b6404281458116 0x1ec4cd8127002e 0x17920d1c5630006) (w 0x6a642f8979054a 0xe742dc83570051 0x28dc395815b055a 0x1d2c4dd87e113b2)) (q (w 0x217442687210fd6 0x2243f54029847a 0x8a40d487210052 0x49c0d1885f165a) (w 0xa6001807b0ac6 0x13f400f8557033d 0x21a044c7e113b2 0xc3a0cfc0830452))) (q (q (w 0x3e7c12483ed02ce 0x239c47188770aae 0x22404e8091033e 0x258c33586050452) (w 0x59e3a589bb0fc2 0x51c749419f810a 0x3c0c00080c5001a 0x18541488fd50526)) (q (w 0x1ffc76c82bb099a 0x274045814511ca 0x60b3819f0106 0x178c122825d00bd) (w 0x21c42f400d92f2 0x111c42b405f8106 0xfb468d800d00be 0x28f41148f9f0e4a)))) (q (q (q (w 0x217442f886110d2 0x258c3da8001109a 0x181401487e10e96 0xc03d866b0032) (w 0x277439087f08003 0xe6a014c1271b72 0x72c323862705e6 0x28dc39588a704e2)) (q (w 0x1d7202fc74b0f6a 0x2b02043cdb90176 0x941f68245034e 0x2ee12483690542) (w 0xfd405d805f010d 0x181437e81bb00c6 0x2ae4459886b0cd6 0x1f844ec84970d8a))) (q (q (w 0x2a94454874b0f6a 0x2944c4405f9156 0x22ac02f80878106 0x21443f089630052) (w 0x6403d80011152 0x198a000c0030ac6 0x6655085eb01c6 0x474014c229027d)) (q (w 0x1ee16680b900bf 0x76411140a58002 0x405280c583aa 0x1ee03d80c4814b) (w 0x219c00c87c310d1 0x292c01d40198ac6 0x94a00cc1cf0032 0xc3c08b80e70f86))))) (q (q (q (q (w 0x2174426815b1a56 0x1d2c4dd87e112c6 0xee1148249078e 0xec0ad8d370019) (w 0x9241f688570776 0x218451e8f9f1656 0x1d2c4b189bb0032 0x217442f82290fc2)) (q (w 0xb3405c80a5109a 0x600186050002 0xe0a5891703a5 0x5c00cc98d1239) (w 0x40c680fb0be2 0x11a00bca370e56 0x247424b86c50452 0xbc42b180170ece))) (q (q (w 0x263443140178002 0x23451b872b002e 0xee1f6818a802f 0x1e1c1d4898d0965) (w 0x11e51b872b0096 0x24bc0cd84b3030d 0x24c2052c2290ece 0x1d9c446891300aa)) (q (w 0x8a402380a50cd6 0x1cac00c87e113b2 0x35c3154047946e 0xf7c07382d10622) (w 0x1644157899f12f2 0x218451e82291f3e 0x11c42e885f10c6 0x1f844b189d905e2)))) (q (q (q (w 0xfc3a587b51376 0x16e200bc001002e 0x2c3c3f040478452 0xc240e4815080ab) (w 0x1bf466181bb0226 0x1b1439d82270532 0x2963a587b5092e 0x2440f281e70151)) (q (w 0x27644dd80a50546 0x1bb42ac87e10e96 0xbc43688db71b56 0x243c44285b70002) (w 0xa5c37e40a590be 0x139c41081090da2 0x158c05282590756 0x13405840a590be))) (q (q (w 0x1e14490404d80b6 0x35e052816880b7 0x17ac73c863f0d51 0x29449080d70096) (w 0x29a052c0170002 0xeac09b82c301a2 0x1cac2b1804704b2 0x3d6c69b40d1946e)) (q (w 0x334439240d78c2e 0x34dc09b83bb05a2 0x41788563198a 0xa9c1548091012e) (w 0x1f844b185b7003e 0x4de00b80a501a2 0x7940f382d102c5 0x21dc4718db71b56)))))) (q (q (q (q (q (w 0x417880d1026e 0x24404e874b1376 0x3462db80a5003e 0x23b2054c1130151) (w 0x15ec1dd8d37030e 0xaa415380a919a2 0x27404880d10da2 0x4178801f012e)) (q (w 0x1f844b182290b6e 0x346052874b1376 0x139c19780610311 0x3aa030c5630756) (w 0xc4408b810308e2 0x3ca442b83a705a2 0x18412c85e30106 0xbc436882a51b56))) (q (q (w 0x26ec11480170002 0x217442680a50e96 0x118c32f406181a2 0x344030886714f2) (w 0x18651b87c1002e 0x356412c82a5008d 0x158c05280611542 0x1bec0834061802e)) (q (w 0x17f41da8142814b 0x134c22b80ea81a3 0x20cc63f80d11142 0x7240a7805d114a) (w 0x21ac2b1822b0396 0x34c0cc88a9114e 0x1b142db86fd0376 0x3463f089d9092e)))) (q (q (q (w 0x3444c4829901ad 0x36dc6d582a70dde 0x41788173054a 0x2144453886b002e) (w 0x18445487e112c6 0x262406781e481a3 0x5cc05b8db70106 0xbc445980d11d4a)) (q (w 0x2144453886b0002 0x262205bc0611152 0xa7c34180831e66 0x356412c80fb054a) (w 0x276405b8aa10bd6 0x42b180610fc2 0x88416c4061802e 0xa8437e825d04c6))) (q (q (w 0x2de3f089d900aa 0x214067c2990241 0xbc401086d11b6e 0x1d2c4dd80170002) (w 0x18442f890f110a 0x16c12180ec810b 0x2dc041809d11ca 0x16e487888505e2)) (q (w 0x79c0a781110735 0xa9c06786fd0376 0x16c6db8dab0552 0x217c48d80850cfe) (w 0x41788885121e 0x28dc39584970d8a 0x16e030874b1376 0xa9c6688a550aed))))) (q (q (q (q (w 0x22404b80910552 0x258c30282f10152 0x8a43a589bb0fc2 0xa9c7bf4085854a) (w 0x213442e8a3d0552 0x8433586d1010a 0x5c302800105e2 0x8a403087e112c6)) (q (w 0x934053402180b6 0x1d2c4dd804704b2 0x39a025c04b0452 0xc3c12982d1004a) (w 0x217443082490616 0x12c154813d109a 0x16c11480210cfe 0x1d2c4dd800105e2))) (q (q (w 0x18c0e5402180c2 0xa8437e826304ba 0x1ed43f089d900aa 0x258c043404b8e96) (w 0x72a02ac8ab0fc2 0xbc433580bb054e 0x16e453886b0c0a 0x22c406a8ea500b1)) (q (w 0x12c03183f500b6 0x22cc02a86fd0376 0x276424b86c505e2 0x21ac3a587b50fc2) (w 0x2a9442888a9114e 0x60c12440559156 0x11741fe83bb0b86 0x12c041898908b6)))) (q (q (q (w 0x1f843cc8ab905e2 0x2a9442888a9114e 0x942bd404b9156 0x18c1fa81a50396) (w 0x125c36286fd0376 0x1d2c3da87e112c6 0xa5c129857a80b3 0xa9c6db80590532)) (q (w 0x22ac02a867f0096 0x229c4548851154a 0x1f844b1802110d6 0x4178801700c2) (w 0x2a6c53b853a8003 0x1dc42ea830107fa 0x96404181b1013a 0x3140238979092e))) (q (q (w 0x190a00bc2cd0ac6 0x1d2c4ec89bb00ae 0x2e400b885f0fc2 0xc0200bc0010b6e) (w 0x25e4041809d025a 0x215a010c1cf018a 0x2cac1248083132a 0x217c430822912f2)) (q (w 0x2e400b82cd0042 0x1ec00040178002 0xc3c015817c8043 0xab43a587eb1376) (w 0x28c010885f0452 0x600b80010172 0x28b4034401783ba 0x7940ce80428043))))))))) (q (q (q (q (q (q (q (q (w 0x28406688411612 0x8407589850eb2 0x2a6c22e89030776 0x5c041808b0ffe) (w 0x2a5c30285b705e2 0x248c48788850ac6 0x40a6807711ca 0x5143e18920802f)) (q (w 0x248c00b8ed903ba 0x5e0008563024e 0x1fb43fe8065100d 0x1ac41440218116) (w 0x1c94101856700ca 0x14c010845d0776 0x7c0418cc501ba 0x4243f089630b6e))) (q (q (w 0x23b2010c54b0226 0x206443b806509c2 0x3ac01088ef11c6 0x152c08e81090226) (w 0x53403b8017003e 0x5e2b185b70002 0x216c53b8aed01d5 0x5342ea8e1b07fa)) (q (w 0x7e2b18cc50002 0x178c15280831e51 0x217c00f8259008e 0x10840408174803f) (w 0x178c12c83ab0baa 0x1cac2b18001152e 0x125c3b8801f146e 0x1312010c01710be)))) (q (q (q (w 0xac4da40438816 0x215c42f8ead0086 0x32c1d584d28087 0xb440d240478ac6) (w 0x11c32f8db70616 0x25404d804301d6 0x7c42b8021069a 0x1dc44b189bb02b6)) (q (w 0x125c3f0874b0eca 0x213442e885f0452 0x58200bc001002e 0x2a6c22d83fd15da) (w 0x1b1466281bb0106 0x214403b84971142 0x40a68563002e 0x7e4c084d2802f))) (q (q (w 0x7941b882af0149 0x14c0a5832f0966 0x1f844ec85b7003e 0x6ec041854b0226) (w 0x125c36287bf01d6 0x74a00fc229029a 0x56c45182af006e 0x7c4ea88e310ee)) (q (w 0x6ec08981310452 0x53403b854b003a 0x1cac24b86c50002 0x26ec3f089d9146e) (w 0x4200fc0170e96 0x228c157803706e2 0x21a4431822902b6 0x7c426885d10be))))) (q (q (q (q (w 0x276451b872b0b6e 0x5c3a589bb0fc2 0x4401388ac8023 0x4600b8a370e56) (w 0x5e2b180cb1541 0x7e2b18b7109a5 0x26ac15780370005 0x7c259832f02b6)) (q (w 0x1cac00e80190452 0x26ec3f089d9146e 0x47407581130e96 0x53400880170a96) (w 0x9d405840038002 0x79437d899f1146 0xc75f89d510ee 0x276408981bb0122))) (q (q (w 0x1f842a586c50e56 0x1dc00b8497146e 0x442db8001029a 0x26345bc88628007) (w 0x440018a370e56 0xec2bb4003811a 0x258c44680230e4a 0x2082008c2290fc2)) (q (w 0x239400c87ff00d6 0x1cc03b8a370e56 0x152c08484970d8a 0x59c0ac4017829a) (w 0x660008003002e 0x5c00c87670021 0x1dc2a581bb0122 0x125c3628001029a)))) (q (q (q (w 0xb4407340118006 0x343208d2b0c4e 0x1d2c3da8d1b0bc6 0x3e7c114824907da) (w 0xc3a006c7e112c6 0x21344dd800d004a 0x8a4124874b10ba 0x112c0af85c2801b)) (q (w 0x34041845d10ae 0x21a451e87990c0a 0x218412483bb0fc2 0xba006c85f0452) (w 0x1da44bc83fd0896 0xeec0068863055e 0x28f443482290492 0x1e64008885f10c2))) (q (q (w 0x922006c0030fc2 0x19fc09e401184a6 0x1cc08483290452 0x2ae44c1814d0a96) (w 0x8a40af8010802f 0xb4401281a48033 0xa846db830b061e 0x1c6c384815b0032)) (q (w 0x92400882631572 0x213442e88610452 0x3433f801710be 0x604680030002) (w 0x3ac509898d11d1 0x1cac04e80830f7e 0xe55c8983146e 0x117c20383bb08d9)))))) (q (q (q (q (q (w 0x184c2df83fd085a 0x1f62006c60f1576 0x1d1c0068cd1058e 0x25c048808302f2) (w 0x88414d81b5013a 0x3406d84be801b 0x4fc14d85970bb6 0x1c240a584970eca)) (q (w 0x3a9a006c1b51572 0x33240a0801188d2 0x3ac0068b0b0966 0xc04185651426) (w 0x1cac077815d0002 0x1efc272400d946e 0x1e1200bcab91306 0x27447681870532))) (q (q (w 0x7614c830e8033 0x6400b81b5073e 0x1cac38d800d0292 0x15940008a371572) (w 0x26340e0400d8106 0x1bf451b872b13ba 0x33441788074803f 0x175c2df85c100ba)) (q (w 0xa542c285a50c2a 0xa940a68465043e 0x31ea010c2a9054e 0x238c3ce875702e2) (w 0x33442b683ad075e 0x98c07381e70012 0xaa401082a302b6 0x181433f86d1054e)))) (q (q (q (w 0x28dc3958565003e 0x2aec3a587b50e36 0x13f408c81130c1e 0x2ae44c181bb0e12) (w 0x2002004c6fd023a 0x8641189dd1e9e 0x3ac01080330011 0x159437e8109023a)) (q (w 0x48c004c001001a 0x2cb429a89b8801b 0x3d1c50e83b91f1a 0x39f41ab82a50fd6) (w 0x52453d832f0cbe 0x1594000800d08ca 0x2340048a370e56 0x48c006c2d70013))) (q (q (w 0x8e0c080c28043 0x7e006801f0041 0x2752012c2db01d5 0x3400f80278ece) (w 0x2c2c0088016801b 0x9404180230ece 0x4004811b0072 0x82008c00d0042)) (q (w 0x36008800d0256 0x2ae4368871b0039 0x2416b800c8023 0xabc13e4009811a) (w 0x3637e81090da2 0x1df46db85591a35 0x34075401f8392 0x654497400d85b6))))) (q (q (q (q (w 0x28dc36886e5055e 0x48c004800d0043 0xa8c139804c8047 0xc24315402f8542) (w 0x155412c846b0546 0x1c2463f8f3915fe 0xde3a587b51572 0x137c41587c31051)) (q (w 0xb1c7be4037806e 0x2bcc0e4839b0222 0xee48c890d126e 0x65448b801f1215) (w 0x7c01d88ee803f 0x53415382a9006e 0x1ed40dd86d109fa 0x46436287350e12))) (q (q (w 0x2ae451b874b0212 0x16dc2b786fd092e 0x240008099004a 0x264011401f8046) (w 0x1f0c43340238002 0x7c4348023006f 0x38ac013401f8012 0x64011c001003e)) (q (w 0x8c01b401f803e 0x7e004801f10d2 0x2401080270019 0x4247f4882a801b) (w 0xfac0e383ca8043 0xf8c48685fb00e2 0x39f401088088047 0x24dc0118ab90e6a)))) (q (q (q (w 0x13f466187510ade 0x4640898ab90e12 0x8624b86c50dfa 0x21240f88cbb13e9) (w 0x1cd41978b5706ae 0x72448584df1572 0x201c197836d1b6e 0x42427e89171052)) (q (w 0x1b140dd814d0232 0x1bf436882ad092e 0x28dc0ca8ab90e12 0x3ac63281490042) (w 0x159424b86c51986 0x23bc3e188ec8043 0x642b281490042 0x24000800d0292))) (q (q (w 0x48c006c01f0aca 0x860a480368033 0x7c2b280010032 0x36006800910d2) (w 0x11ac3158309005d 0x3ac01986770aaa 0x47408c81bb0296 0x1c243da80ff0226)) (q (w 0x2ae43a586fd0d8a 0x9200cc5b7092e 0x6600c85650066 0x20c0008a130019) (w 0x3a9c4d384b2803f 0xc54d87671616 0x400680190106 0x19c00a843c8047))))))) (q (q (q (q (q (q (w 0x381c2398128802b 0x2c2c00a8f1d120e 0xc07581b50ece 0x6401185650066) (w 0x20a2001c001001a 0x33e44a084df0c82 0xb4c2358e190aaa 0xf645278677167e)) (q (w 0x42408e80eb1a4a 0x3400186fd01fe 0x452001c0010012 0x1314239890d16ae) (w 0x7c1dd80eb1956 0x1cd40da8d371536 0x125c55c80170eca 0x20c0008009001a))) (q (q (w 0xe00180970122 0x1bf200ac04f100d 0xa0c07540118022 0xc2b28033002f) (w 0x48c001c001001a 0x4049800c8033 0x342548000803f 0x175c1b982b8801b)) (q (w 0x1ee441688670d52 0x29e443384dd101a 0x216c00688591c56 0x244348019003e) (w 0x62006c0030002 0x21a400685650042 0x600480010006 0x1cd404f88f11065)))) (q (q (q (w 0xe45988ad1572 0xa8a000c0010119 0xf0c03740098162 0x1bbc004400d81a6) (w 0x1e5c1538dab0396 0x2004c70909fa 0x660598001817a 0x2e408e837b0e95)) (q (w 0x43fc8019059a 0x23d44334019817a 0x1f0407e87f910d2 0x60008019146e) (w 0x204200ccebf061d 0x304000401f8832 0x4e2010c29d0003 0xd42af806d025e))) (q (q (w 0x9600080ae8047 0x254c3bc8ebf0325 0x2bb424a8f990c7e 0x251c39586dd004a) (w 0x3c4051898d0e5e 0x47c34b40278042 0x1442f5821b030a 0x459880f5004e)) (q (w 0x27400c40278042 0x1cac38a89e11312 0x141a017c98d055e 0xbc4ea88ad0e92) (w 0x217c60888668067 0x642019c03310c6 0xd9c019403782ee 0x9c075817d006e))))) (q (q (q (q (w 0x8605e8021004a 0x42fa851f0749 0x14a4079841e804f 0xce000803d0322) (w 0x1694470802d110d 0x31fc0858a250772 0xf40198027024e 0x42af802302fa)) (q (w 0x27c5ab88328047 0x14c4584402d9166 0x1e043a482290de6 0x1b74395839b005a) (w 0x27a4017898f0e2a 0x2bcc452402f813a 0xce04f83e51066 0x401781d11da6))) (q (q (w 0x23940e88028805f 0x8c010802f1142 0xbe15380048053 0x21a4114803b8da2) (w 0x2174428804390be 0x840008029109a 0x1d1438c40218046 0x3bf411483c3061e)) (q (w 0xb3405c875502fa 0x2f401180210146 0x147c14188a08043 0x147a011c0eb02fa) (w 0x2bcc419402983a2 0x40148032808f 0x1f411888ec8067 0x4019876700a2)))) (q (q (q (w 0xf9404f817e8067 0x1fdc517817a8097 0x12c0e88029131e 0x8c01980210002) (w 0x16f410e84308047 0x7240b284510efa 0x2074113873d0802 0x2aec06c800b1dc6)) (q (w 0x1f643a887650e36 0x2ae43078a6713ee 0x207c4158823092e 0x27401b861d03b2) (w 0x64405c875502fa 0x401180a3059a 0x8c4433400b8042 0x8e3b388631496))) (q (q (w 0xa6525808f10cd 0x218c0148a2b10bd 0x215c01180eb0ece 0x3f7a011c851101a) (w 0x28bc7b7885f1966 0x14416822903ea 0x1fac43182a706e6 0x277c3b386d1065e)) (q (w 0x2134000802310d2 0x8e428880d10ba 0xb0c3b28a171709 0x3dbc58987db092e) (w 0x28c166819102fa 0x20344288023039e 0x2f401080010016 0x182412b400b8182)))))) (q (q (q (q (q (w 0x2f1c57640218ece 0x5bc041829f04b2 0x2634395895109a2 0x40058051055e) (w 0x323c0098e068047 0x2384092816b079e 0x405e855f146a 0x221c1ee80068027)) (q (w 0x434690812500f2 0x1e000855f0026 0x2f4011802101d5 0x3cda009c00b000e) (w 0x17ac2698a2901c6 0x1e00382fb0002 0x4c003803906cd 0x37c27a40078016))) (q (q (w 0x43b380508027 0x308c05f8fbc8043 0x9ac2498ea9084a 0xf644b987d308ba) (w 0x8e010800b000e 0x21ec48484c7077d 0x1e2014c00106a6 0x122c2f4804918a2)) (q (w 0x4bc014831900ce 0x401080230ac2 0x3e2010c0070016 0x5f40758af70026) (w 0x4e00080bd0042 0x3ac01f82830245 0xa605e80210047 0x291c22e83c1018d)))) (q (q (q (w 0x37c31c4033879e 0x13c477f84a50d2a 0x11413587dd0066 0x8400380010026) (w 0x4ca019c0290016 0x2b404089e5032e 0x117405f81f900fe 0x1f743b6810f07e2)) (q (w 0x3dc2938d0509e2 0xf5c02285610042 0xcc0058001000e 0x1b8201cc0290026) (w 0x4c01c90010776 0x3ac0be80290066 0x2c05e80070042 0x157c1964007806e))) (q (q (w 0x2f426c80228027 0x122c58640218132 0x39474781348047 0xa603380010832) (w 0x1c01440338016 0x2ac458340298016 0x17a403c84d307b6 0xa01bc0670002)) (q (w 0xdc07581230506 0x2c05e80290ac2 0x114a001c021000e 0x39474782150422) (w 0x40338419082a 0x130c01b80b48053 0x400180290ac2 0xe01080070016))))) (q (q (q (q (w 0x10a014c0bd002d 0x4014884d10ba 0x22940a9854a8053 0x13640be802910a2) (w 0x1c05e80210006 0x154400780148007 0x3fc33b8481091e 0x27740288d370dfa)) (q (w 0x2f417c83d90ece 0x24400d400f8002 0x204c39586cf1306 0x2ae437e886b114e) (w 0x3ac0be8283146e 0x2c05e8003001e 0x1a047298df4801f 0xa9c0c78abb000a))) (q (q (w 0xcbc4578a370c1e 0x3ac443388690cbe 0x3c426885d10a2 0x2f400180070ade) (w 0x8c59e40058002 0x19c20c801f0066 0x192007c00b0002 0x22c445986fd07aa)) (q (w 0x4443588a7114a 0x2f40018007001e 0x2f40e883e4801f 0x6ec0b280088023) (w 0x2ae4197898306da 0x22c4459810100ca 0x21ac45388131152 0x3c00889ad0d3e)))) (q (q (q (w 0xc00280070b6e 0x18c2004c001017a 0x1d9c25986fd0106 0x203c0aa400f817a) (w 0x4240898189103e 0xaa4007802d0002 0x1b44197872b054e 0x140038009146e)) (q (w 0x2600580bd0006 0x152c09d80db00c9 0x229c45888b30dfa 0x3ac0be828310d6) (w 0x2f400180070012 0x213401787848013 0x8a4428800110ba 0x214442f886710d2))) (q (q (w 0x2f400180050012 0x25ac0554003800e 0x1600080670a52 0x3c7400283350081) (w 0xb3405181cf000e 0x19bc2cd80b90322 0xc000800b017a 0x1402f8efc800b)) (q (w 0x2f400180b9059a 0x3bf459280e0800b 0x2c4c002880d011e 0xc16680b90cde) (w 0x2392001c0c1017a 0x1655c851f0342 0x17a401a810500f1 0x1e000855f0916)))))))) (q (q (q (q (q (w 0x263d780c911c1 0x2463f810b0771 0x1e02004c0010abe 0x218c4748749023a) (w 0x3ac08e80048017 0x3e58187f0800b 0x62008c11d004d 0x1c54395809d13c2)) (q (w 0xa00ac2af131a 0xafc30a401989da 0x3d3c00085eb0436 0x54005401b8006) (w 0x4127400b823a 0x2c1824015804a 0x3a4012801b002a 0x3d3c598852701d6))) (q (q (w 0x2e00c80030002 0x96472182171cd5 0xdcc504896f043e 0x22b44c48833055e) (w 0x4c00888b3013e 0x157c00380eb0012 0x1e00580190002 0x141a004c4db0005)) (q (w 0x3fa428e86790452 0x46001811d0f72 0x1bac0ab87530019 0xdcc7f487f11606) (w 0x22a44c488a11066 0x4443588b3013e 0x386a006c4f30006 0x39474782070416)))) (q (q (q (w 0x3ac006841900ce 0x400580070012 0x2400240078b6e 0x160008007007a) (w 0x229404f80471141 0x2d8a002c007000a 0x401e8003176a 0x160048007000a)) (q (w 0xc2003c3730e21 0x2e00280031e9e 0x8a4005803b10d1 0x217442885f510be) (w 0x2f40008005109a 0x6443dc8002800b 0x5a002c0050017 0x6000876700a2))) (q (q (w 0x1bf4476801d0f09 0x363a589bb0a3e 0x3d3c1868009002d 0xa0c00740118006) (w 0xc2007cab901d6 0x460018f4f0022 0x240078fe90005 0x474035800c8027)) (q (w 0x2407580030002 0x1ac25940018032 0x40b9816d055e 0x14001860f0ed6) (w 0x3c00c80130022 0x1c25340018012 0x21a401587eb055a 0x2c00180110002))))) (w 0xc1017a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h28 h32 h40 h55 h59 h61 h95 h97 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3913,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R u1 Z838 1) 18),Z1866,(R Z2804 u114 114)⟩,⟨⟨(R Z298 u66 66),Z3998,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2093,Z3195⟩,⟨⟨Z513,Z4125,Z513,Z513⟩,(R u82 Z1325 82),(R Z2300 u61 61),Z3538⟩,⟨Z656,Z1545,Z2636,Z3784⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3934,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z922 23),(R Z1900 u97 97),Z2922⟩,⟨⟨Z330,Z4038,Z330,Z330⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u34 Z2134 34),(R u63 Z3265 63)⟩,⟨⟨Z539,Z4156,Z539,Z539⟩,Z1424,(R Z2355 u48 48),Z3594⟩,⟨Z700,(R u34 (R u1 Z1663 1) 34),Z2678,Z3816⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R u18 Z974 18),(R Z1955 u104 104),Z2966⟩,⟨⟨Z393,Z4060,Z393,Z393⟩,(R (R Z1230 u87 87) u96 96),(R (R Z2194 u44 44) u59 59),Z3333⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1473 u31 31) u61 61),Z2375,Z3641⟩,⟨Z751,Z1754,(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u23 Z1038 23),(R u40 Z2014 40),Z3010⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1273,(R u108 Z2259 108),Z3463⟩,⟨Z631,Z1506,(R (R Z2537 u97 97) u114 114),Z3719⟩,⟨(R u32 Z791 32),(R Z1793 u97 97),Z2763,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3917,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z864 65) 82),Z1875,Z2872⟩,⟨⟨(R u23 Z306 23),Z4007,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1113 82),Z2100,(R Z3201 u61 61)⟩,⟨⟨Z518,Z4130,Z518,Z518⟩,Z1355,Z2320,Z3543⟩,⟨Z660,(R Z1552 u96 96),(R (R Z2645 u119 119) u123 123),Z3791⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z935 23),(R u40 (R u34 Z1906 34) 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z341,Z4044,Z341,Z341⟩,(R u32 (R u23 Z1187 23) 32),(R u98 Z2151 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z546,Z4160,Z546,Z546⟩,(R Z1442 u96 96),(R u112 Z2359 112),Z3613⟩,⟨Z721,(R u34 Z1714 34),Z2682,Z3828⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R u82 Z999 82),Z1969,Z2975⟩,⟨⟨(R Z404 u104 104),Z4064,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1242,(R u108 Z2200 108),Z3341⟩,⟨(R u108 Z611 108),Z1478,(R u63 Z2398 63),Z3666⟩,⟨(R u95 Z758 95),Z1768,Z2745,Z3864⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3980,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1059,(R (R u40 Z2032 40) u48 48),(R Z3017 u114 114)⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1282,(R u112 (R u108 Z2266 108) 112),Z3488⟩,⟨Z637,Z1510,(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨(R u112 Z807 112),Z1799,Z2779,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3921,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z901 82),Z1882,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u23 Z314 23),Z4011,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1120 82),Z2109,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z667,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2654,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,Z951,(R u40 (R u34 Z1917 34) 40),Z2948⟩,⟨⟨(R Z350 u87 87),Z4048,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u23 Z1192 23),(R u98 Z2160 98),Z3319⟩,⟨⟨Z554,Z4164,Z554,Z554⟩,Z1447,Z2364,Z3617⟩,⟨Z726,(R u34 (R Z1729 u2 2) 34),(R Z2696 u114 114),Z3833⟩⟩,⟨⟨⟨Z194,Z3964,Z194,Z194⟩,(R u82 Z1009 82),(R Z1984 u55 55),Z2992⟩,⟨⟨(R u1 Z414 1),Z4087,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1251,(R u112 (R u108 Z2250 108) 112),Z3434⟩,⟨Z621,(R u95 Z1487 95),(R u112 (R u108 Z2474 108) 112),Z3686⟩,⟨Z778,Z1779,(R (R Z2750 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3986,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,Z2074,(R (R (R Z3094 u28 28) u44 44) u59 59)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,Z1288,(R u108 Z2273 108),Z3496⟩,⟨Z645,(R u32 Z1515 32),Z2598,Z3739⟩,⟨Z814,(R u108 (R u98 Z1827 98) 108),Z2787,Z3901⟩⟩⟩,⟨⟨⟨⟨Z88,Z3928,Z88,Z88⟩,(R u82 Z907 82),Z1892,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z318,Z4015,Z318,Z318⟩,(R u23 Z1135 23),(R Z2115 u97 97),(R Z3228 u125 125)⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,(R u95 Z1379 95),Z2337,Z3578⟩,⟨Z671,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2664,Z3806⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z964 u87 87),(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u40 Z363 40),Z4054,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u32 Z1202 32),Z2183,Z3325⟩,⟨Z559,Z1464,(R u112 Z2369 112),Z3632⟩,⟨(R Z747 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2710,Z3840⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3970,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,(R (R Z2007 u104 104) u119 119),Z2998⟩,⟨⟨(R u1 Z423 1),Z4097,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,(R u112 (R u108 Z2255 108) 112),Z3451⟩,⟨Z626,(R u32 Z1501 32),Z2511,Z3704⟩,⟨(R u32 Z783 32),Z1789,Z2755,Z3880⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,(R u18 Z1087 18),Z2086,(R u108 Z3113 108)⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,(R u18 Z1306 18),Z2291,Z3521⟩,⟨Z651,Z1533,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R Z824 u96 96),(R u108 (R u98 Z1840 98) 108),Z2794,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z840 1) 18),Z1867,(R Z2805 u114 114)⟩,⟨⟨Z300,Z4003,Z300,Z300⟩,(R u82 Z1107 82),Z2094,(R Z3198 u61 61)⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,(R u82 Z1329 82),(R Z2302 u61 61),Z3539⟩,⟨Z657,Z1546,(R (R Z2641 u119 119) u123 123),Z3786⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z924 23),(R Z1901 u97 97),Z2932⟩,⟨⟨Z331,Z4039,Z331,Z331⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2137 34),(R u63 Z3266 63)⟩,⟨⟨Z541,Z4157,Z541,Z541⟩,Z1429,(R u112 Z2356 112),Z3595⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2679,Z3817⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,(R u18 Z982 18),Z1958,Z2968⟩,⟨⟨(R Z401 u104 104),Z4061,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1235,(R (R Z2195 u44 44) u59 59),Z3335⟩,⟨(R (R Z590 u28 28) u44 44),(R u95 Z1474 95),Z2380,Z3644⟩,⟨Z752,Z1763,(R (R Z2726 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3977,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1039 23),(R u40 Z2017 40),(R Z3013 u114 114)⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1274,(R u112 (R u108 Z2261 108) 112),Z3464⟩,⟨Z632,Z1507,(R (R Z2538 u97 97) u114 114),Z3721⟩,⟨(R u32 Z794 32),(R Z1794 u97 97),Z2767,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z866 65) 82),Z1877,(R u40 Z2873 40)⟩,⟨⟨(R u23 Z308 23),Z4008,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1114 82),Z2102,Z3220⟩,⟨⟨Z519,Z4131,Z519,Z519⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨Z663,(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3939,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z936 23),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z344,Z4045,Z344,Z344⟩,(R u23 Z1189 23),(R u98 Z2152 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z548,Z4161,Z548,Z548⟩,(R Z1443 u96 96),Z2361,Z3614⟩,⟨Z722,(R u34 Z1719 34),Z2690,Z3829⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3960,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1000 82),Z1971,Z2977⟩,⟨⟨(R Z405 u104 104),Z4079,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1245,(R u108 Z2205 108),Z3375⟩,⟨Z612,Z1479,(R u63 Z2399 63),Z3670⟩,⟨(R u95 Z767 95),Z1770,(R (R Z2747 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3983,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,Z2064,Z3071⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1283,(R u112 (R u108 Z2267 108) 112),Z3489⟩,⟨Z638,(R u32 Z1512 32),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨Z808,(R u40 (R u34 Z1800 34) 40),Z2781,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3923,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z902 82),Z1886,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,(R u82 Z1121 82),(R Z2111 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z524,Z4145,Z524,Z524⟩,(R u95 Z1368 95),(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨Z668,(R u32 Z1620 32),Z2655,Z3801⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,Z952,(R u34 Z1922 34),Z2958⟩,⟨⟨(R Z351 u87 87),Z4049,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u32 Z1197 32),(R u98 Z2163 98),Z3321⟩,⟨⟨Z556,Z4165,Z556,Z556⟩,Z1452,Z2365,Z3618⟩,⟨Z729,(R u98 Z1735 98),(R Z2697 u114 114),Z3835⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3965,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1010 82),Z1997,Z2994⟩,⟨⟨(R u1 Z417 1),Z4091,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1254,(R u108 Z2252 108),Z3437⟩,⟨Z622,Z1490,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3688⟩,⟨Z779,Z1780,(R Z2751 u125 125),Z3875⟩⟩,⟨⟨⟨Z249,Z3989,Z249,Z249⟩,(R u18 Z1077 18),Z2076,(R (R (R Z3096 u28 28) u44 44) u59 59)⟩,⟨⟨Z471,Z4116,Z471,Z471⟩,(R u18 Z1293 18),Z2276,Z3500⟩,⟨Z646,(R u32 Z1516 32),Z2604,Z3742⟩,⟨(R u112 Z816 112),(R u98 Z1828 98),Z2788,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3929,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z910 82),Z1893,Z2912⟩,⟨⟨(R u23 Z319 23),Z4016,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u23 Z1141 23),Z2117,(R Z3229 u128 128)⟩,⟨⟨Z530,Z4153,Z530,Z530⟩,Z1381,Z2339,Z3579⟩,⟨Z694,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2665,Z3809⟩⟩,⟨⟨⟨Z139,Z3950,Z139,Z139⟩,(R Z965 u87 87),(R u98 Z1948 98),(R Z2963 u125 125)⟩,⟨⟨(R u40 Z373 40),Z4055,(R u40 Z373 40),(R u40 Z373 40)⟩,Z1224,Z2185,Z3327⟩,⟨Z560,(R (R Z1469 u31 31) u61 61),(R u112 Z2370 112),Z3633⟩,⟨(R Z748 u31 31),Z1746,Z2719,Z3841⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3971,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1025 23),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3001⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1264,(R u112 (R u108 Z2256 108) 112),Z3452⟩,⟨Z627,(R u32 Z1502 32),Z2512,Z3706⟩,⟨(R u32 Z785 32),Z1790,Z2757,Z3881⟩⟩,⟨⟨⟨Z288,Z3995,Z288,Z288⟩,(R u18 Z1089 18),Z2088,(R u108 Z3117 108)⟩,⟨⟨(R Z509 u66 66),Z4121,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1316 82),Z2294,Z3524⟩,⟨Z652,Z1534,(R (R Z2620 u55 55) u59 59),Z3771⟩,⟨Z830,(R u98 Z1841 98),Z2795,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3915,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 (R u65 Z859 65) 82),Z1872,Z2859⟩,⟨⟨Z302,Z4005,Z302,Z302⟩,(R u82 Z1108 82),Z2096,(R Z3199 u61 61)⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,(R u82 Z1332 82),Z2307,Z3540⟩,⟨Z658,(R Z1547 u96 96),(R (R Z2642 u119 119) u123 123),Z3787⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3936,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,(R Z1903 u97 97),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,Z1182,(R u108 (R u98 Z2145 98) 108),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z542,Z4158,Z542,Z542⟩,Z1430,(R u112 Z2357 112),Z3596⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),Z2680,Z3823⟩⟩,⟨⟨⟨Z173,Z3957,Z173,Z173⟩,(R u18 Z983 18),(R u40 Z1959 40),Z2969⟩,⟨⟨(R Z402 u104 104),Z4062,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1236,(R Z2196 u59 59),Z3337⟩,⟨(R u108 Z606 108),(R u95 Z1475 95),(R u63 Z2394 63),Z3651⟩,⟨(R u95 Z753 95),Z1764,Z2732,Z3860⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3978,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1048,(R u40 Z2021 40),(R Z3015 u114 114)⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1277,(R u112 (R u108 Z2262 108) 112),Z3465⟩,⟨Z633,Z1508,(R (R Z2539 u97 97) u114 114),Z3722⟩,⟨Z804,(R Z1795 u97 97),Z2768,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z891 18),Z1880,(R Z2881 u55 55)⟩,⟨⟨Z309,Z4009,Z309,Z309⟩,(R u82 Z1115 82),Z2103,Z3221⟩,⟨⟨Z520,Z4132,Z520,Z520⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2324 u111 111),Z3559⟩,⟨Z664,(R u127 (R u95 Z1595 95) 127),Z2647,Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,Z937,(R u34 Z1911 34),Z2946⟩,⟨⟨(R Z347 u87 87),Z4046,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u32 (R u23 Z1190 23) 32),(R u108 (R u98 Z2154 98) 108),Z3317⟩,⟨⟨Z550,Z4162,Z550,Z550⟩,(R Z1445 u96 96),Z2362,Z3615⟩,⟨Z724,(R u34 Z1724 34),Z2691,Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3961,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1007 82),Z1973,Z2978⟩,⟨⟨Z406,Z4081,Z406,Z406⟩,Z1247,Z2211,Z3415⟩,⟨Z618,(R u95 Z1484 95),(R u63 Z2401 63),Z3683⟩,⟨(R Z772 u111 111),Z1777,(R (R Z2748 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3984,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1070 u87 87),Z2065,(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1285,(R u112 (R u108 Z2268 108) 112),Z3493⟩,⟨Z640,(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨(R u112 Z810 112),(R u34 Z1802 34),Z2782,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z903 82),Z1887,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u23 Z316 23),Z4013,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u23 Z1130 23),(R Z2112 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z525,Z4147,Z525,Z525⟩,(R u95 Z1372 95),Z2329,Z3575⟩,⟨Z669,(R u32 Z1621 32),Z2656,Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,Z953,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z356,Z4051,Z356,Z356⟩,(R u32 Z1199 32),Z2170,Z3323⟩,⟨⟨Z557,Z4166,Z557,Z557⟩,Z1453,(R u112 Z2367 112),Z3619⟩,⟨Z735,(R u98 Z1736 98),(R Z2699 u114 114),Z3837⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3967,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1011 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2995⟩,⟨⟨(R u1 Z420 1),Z4093,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1256,(R u108 Z2253 108),Z3439⟩,⟨Z624,(R Z1498 u125 125),Z2488,Z3690⟩,⟨(R u32 Z780 32),Z1781,(R (R Z2752 u119 119) u125 125),Z3876⟩⟩,⟨⟨⟨Z261,Z3991,Z261,Z261⟩,(R u18 Z1081 18),Z2077,(R u108 Z3111 108)⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,(R u18 Z1297 18),Z2278,Z3505⟩,⟨Z648,Z1525,(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u112 Z818 112),(R u98 Z1829 98),Z2789,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3930,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1894,Z2920⟩,⟨⟨(R u23 Z320 23),Z4034,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2122 34),(R u63 Z3235 63)⟩,⟨⟨Z531,Z4154,Z531,Z531⟩,(R u95 Z1384 95),Z2348,Z3589⟩,⟨Z695,(R u32 (R Z1630 u31 31) 32),Z2670,Z3810⟩⟩,⟨⟨⟨Z146,Z3951,Z146,Z146⟩,Z970,(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z385,Z4057,Z385,Z385⟩,Z1227,(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨Z562,(R (R Z1470 u31 31) u61 61),(R u112 Z2371 112),Z3635⟩,⟨(R Z749 u31 31),Z1751,(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3973,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1027 23),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3003⟩,⟨⟨(R u1 Z426 1),Z4101,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1265,(R u108 Z2257 108),Z3460⟩,⟨Z628,(R u32 Z1503 32),Z2513,Z3716⟩,⟨Z788,Z1791,Z2761,Z3882⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3996,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1095 18),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4122,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1319 82),(R Z2297 u61 61),Z3528⟩,⟨Z653,Z1535,Z2623,Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2799,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3916,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 (R u65 Z862 65) 82),Z1874,(R u40 Z2871 40)⟩,⟨⟨(R u23 Z303 23),Z4006,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u82 Z1109 82),Z2097,(R Z3200 u61 61)⟩,⟨⟨Z517,Z4129,Z517,Z517⟩,Z1341,Z2309,Z3542⟩,⟨Z659,(R Z1548 u96 96),(R Z2643 u119 119),Z3789⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u23 Z934 23),Z1905,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z335,Z4042,Z335,Z335⟩,(R u32 (R u23 Z1184 23) 32),(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨⟨Z543,Z4159,Z543,Z543⟩,(R Z1441 u96 96),(R u112 Z2358 112),Z3602⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),Z2681,Z3826⟩⟩,⟨⟨⟨Z184,Z3958,Z184,Z184⟩,(R u82 Z997 82),(R u40 Z1965 40),Z2972⟩,⟨⟨(R Z403 u104 104),Z4063,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1239,(R u108 Z2198 108),Z3339⟩,⟨(R u108 Z609 108),(R u95 Z1476 95),(R u63 Z2396 63),Z3665⟩,⟨(R u95 Z756 95),Z1766,Z2736,Z3861⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3979,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1058,(R u40 Z2027 40),(R Z3016 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1280,(R u108 Z2265 108),Z3467⟩,⟨Z634,Z1509,(R u34 (R u18 Z2551 18) 34),Z3724⟩,⟨Z805,(R Z1796 u97 97),Z2776,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),Z1881,Z2898⟩,⟨⟨(R u23 Z310 23),Z4010,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1119 82),Z2106,Z3222⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨Z665,(R u127 (R u95 Z1598 95) 127),Z2652,Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3941,(R u65 Z125 65),(R u65 Z125 65)⟩,Z941,(R u40 (R u34 Z1916 34) 40),Z2947⟩,⟨⟨(R Z349 u87 87),Z4047,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u32 (R u23 Z1191 23) 32),(R u108 (R u98 Z2157 98) 108),Z3318⟩,⟨⟨Z551,Z4163,Z551,Z551⟩,(R Z1446 u96 96),Z2363,Z3616⟩,⟨Z725,(R u34 Z1726 34),Z2692,Z3832⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3962,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1008 82),Z1976,Z2991⟩,⟨⟨(R u1 Z411 1),Z4083,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3432⟩,⟨Z620,(R u95 Z1485 95),(R u63 Z2402 63),Z3684⟩,⟨Z777,Z1778,(R Z2749 u119 119),Z3873⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3985,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u87 87),Z2067,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,Z1286,(R u108 Z2269 108),Z3495⟩,⟨Z643,(R u32 Z1514 32),Z2594,Z3738⟩,⟨(R u112 Z812 112),(R u40 (R u34 Z1811 34) 40),Z2783,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3926,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z906 82),Z1888,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u23 Z317 23),Z4014,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1132 23),(R Z2114 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z528,Z4149,Z528,Z528⟩,(R u95 Z1378 95),Z2335,Z3577⟩,⟨Z670,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2657,Z3805⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,Z963,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u40 Z362 40),Z4053,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u32 Z1200 32),Z2181,Z3324⟩,⟨⟨Z558,Z4167,Z558,Z558⟩,Z1455,(R u112 Z2368 112),Z3620⟩,⟨Z739,(R u98 Z1739 98),Z2700,Z3839⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3969,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1012 82),(R (R Z2006 u104 104) u111 111),Z2997⟩,⟨⟨(R u1 Z421 1),Z4095,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,(R u112 (R u108 Z2254 108) 112),Z3445⟩,⟨Z625,Z1500,Z2499,Z3703⟩,⟨Z782,Z1782,Z2753,Z3879⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3993,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1083 18),Z2080,Z3112⟩,⟨⟨(R Z483 u2 2),Z4119,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1305 18),Z2289,Z3517⟩,⟨Z650,Z1532,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u112 Z821 112),(R u108 (R u98 Z1839 98) 108),Z2793,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3932,(R u1 Z100 1),(R u1 Z100 1)⟩,Z917,Z1898,Z2921⟩,⟨⟨Z328,Z4036,Z328,Z328⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2125 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z532,Z4155,Z532,Z532⟩,(R Z1391 u123 123),Z2349,Z3591⟩,⟨Z699,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2673,Z3813⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,(R u18 Z971 18),(R u98 Z1950 98),Z2965⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨Z564,(R (R Z1471 u31 31) u61 61),Z2374,Z3639⟩,⟨(R Z750 u31 31),Z1752,(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3975,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u23 Z1037 23),(R (R Z2010 u111 111) u119 119),Z3004⟩,⟨⟨(R u65 Z440 65),Z4103,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1268,(R u108 Z2258 108),Z3462⟩,⟨Z630,(R u32 Z1504 32),Z2525,Z3718⟩,⟨(R u32 Z789 32),Z1792,Z2762,Z3883⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3997,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1100,Z2091,Z3177⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,(R u82 Z1323 82),(R Z2299 u61 61),Z3536⟩,⟨Z654,Z1536,Z2624,Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,(R Z2802 u114 114),Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
