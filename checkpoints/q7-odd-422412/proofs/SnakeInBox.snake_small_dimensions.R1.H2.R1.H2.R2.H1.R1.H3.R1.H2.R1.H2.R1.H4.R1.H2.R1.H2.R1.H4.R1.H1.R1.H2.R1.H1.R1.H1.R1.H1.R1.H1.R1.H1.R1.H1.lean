import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2573315 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879653521) (lf 1153054011597586640) (lf 141838208024582)) (node (lf 1187857) (lf 103366442483872) (lf 3482023) (lf 1187857)) (node (lf 50029859659795) (lf 14027432081) (lf 3449251) (lf 50029859659795)) (node (lf 1482925) (lf 120410617757850) (lf 1482925) (lf 1482925))) (node (node (lf 7305658333200028598407) (lf 12685058227) (lf 16712130791) (lf 7305658333200028598407)) (node (lf 10403094675) (lf 15503909063) (lf 3162411) (lf 10403094675)) (node (lf 120409073901723) (lf 14698569875) (lf 119856431841296) (lf 120409073901723)) (node (lf 11879653513) (lf 1892455) (lf 11879653513) (lf 11879653513))) (node (node (lf 11476770955) (lf 1515701) (lf 1007723) (lf 11476770955)) (node (lf 5838659603) (lf 1663051) (lf 3522871) (lf 5838659603)) (node (lf 6936696433977169445004) (lf 12617996332616565440534) (lf 126456320278586) (lf 6936696433977169445004)) (node (lf 128654404575370) (lf 1117024664621465800) (lf 128654404575370) (lf 128654404575370))) (node (node (lf 112711552966797) (lf 103366643761306) (lf 2097398) (lf 112711552966797)) (node (lf 12416376969) (lf 15906480331) (lf 3260771) (lf 12416376969)) (node (lf 87971601760398) (lf 14564384981) (lf 131956831289446) (lf 87971601760398)) (node (lf 15906349229) (lf 129207784521898) (lf 15906349229) (lf 15906349229)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 1153054011328954544) (lf 9799024774)) (node (lf 97316511015049) (lf 140749837828256) (lf 3211535) (lf 97316511015049)) (node (lf 87421711769747) (lf 1080978823225868432) (lf 3375485) (lf 87421711769747)) (node (lf 319495) (lf 121510733455517) (lf 319495) (lf 319495))) (node (node (lf 11342585993) (lf 12416622741) (lf 16577781975) (lf 11342585993)) (node (lf 14161207443) (lf 1035945575462789254) (lf 3408175) (lf 14161207443)) (node (lf 8043618172539944263826) (lf 14832804051) (lf 131951059927056) (lf 8043618172539944263826)) (node (lf 8560118009301034123400) (lf 1612345298024710182) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 13624270987) (lf 2039993) (lf 8255266875) (lf 13624270987)) (node (lf 10671546515) (lf 129207314784459) (lf 3350935) (lf 10671546515)) (node (lf 8117414155484147122316) (lf 135804250415255) (lf 119861129461846) (lf 8117414155484147122316)) (node (lf 4094009387) (lf 1117024664621220008) (lf 4094009387) (lf 4094009387))) (node (node (lf 1171471) (lf 4094124077) (lf 8658034801) (lf 1171471)) (node (lf 14564139157) (lf 14027432077) (lf 3424615) (lf 14564139157)) (node (lf 10805829789) (lf 16711885001) (lf 10805829789) (lf 10805829789)) (node (lf 166029477363750) (lf 132507057873069) (lf 166029477363750) (lf 166029477363750)))) (node (node (node (lf 10134560903) (lf 102816485367955) (lf 135256306630834) (lf 10134560903)) (node (lf 6493974569610265067656) (lf 1745101) (lf 3440927) (lf 6493974569610265067656)) (node (lf 120407060603027) (lf 120410953392339) (lf 3383707) (lf 120407060603027)) (node (lf 15436406918) (lf 6376087639) (lf 15436406918) (lf 15436406918))) (node (node (lf 900812294115631238) (lf 9002857885867424759956) (lf 13872528070709319761976) (lf 900812294115631238)) (node (lf 1220629) (lf 13490512009) (lf 3522863) (lf 1220629)) (node (lf 85837127663781805736280084) (lf 16443449557) (lf 1277980) (lf 85837127663781805736280084)) (node (lf 3959775243) (lf 1108013067185733798) (lf 3959775243) (lf 3959775243))) (node (node (lf 7453250302387237781643) (lf 11585104750433446281242) (lf 14020102023849557459036) (lf 7453250302387237781643)) (node (lf 14429642887) (lf 14698504331) (lf 3342661) (lf 14429642887)) (node (lf 18144022454287) (lf 1108004270019068102) (lf 128657491050586) (lf 18144022454287)) (node (lf 90673421238059478307651596) (lf 13355992207901063921706) (lf 90673421238059478307651596) (lf 90673421238059478307651596))) (node (node (lf 9961376916589078724614) (lf 12685107357) (lf 3162371) (lf 9961376916589078724614)) (node (lf 972878685320429716) (lf 14027382927) (lf 3457387) (lf 972878685320429716)) (node (lf 10805829777) (lf 104576584825607806998102042) (lf 10805829777) (lf 10805829777)) (node (lf 1450033) (lf 130307833036972) (lf 1450033) (lf 1450033)))) (node (node (node (lf 13355835527) (lf 3825639475) (lf 8121131061) (lf 13355835527)) (node (lf 7674638256168252833928) (lf 14430052551) (lf 3178789) (lf 7674638256168252833928)) (node (lf 102815008776339) (lf 120410819158163) (lf 3506559) (lf 102815008776339)) (node (lf 11879653543) (lf 23757373539) (lf 11879653543) (lf 11879653543))) (node (node (lf 5033287691) (lf 170427658059798) (lf 9445854497302812360920) (lf 5033287691)) (node (lf 14295474325) (lf 15638143177) (lf 3359031) (lf 14295474325)) (node (lf 103914386137229) (lf 1761367) (lf 128653464518686) (lf 103914386137229)) (node (lf 102815948431499) (lf 66527500755017) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 95118293049483) (lf 103916399583387) (lf 1056863) (lf 95118293049483)) (node (lf 10805764245) (lf 7315497035) (lf 3490139) (lf 10805764245)) (node (lf 10551960966121102950414) (lf 1108003719927611542) (lf 1917034) (lf 10551960966121102950414)) (node (lf 12685025453) (lf 129207851638955) (lf 12685025453) (lf 12685025453))) (node (node (lf 10671497359) (lf 851282596235411612) (lf 3293443) (lf 10671497359)) (node (lf 32437673631771) (lf 13960265870) (lf 3482023) (lf 32437673631771)) (node (lf 1319057) (lf 120960977617098) (lf 1319057) (lf 1319057)) (node (lf 7583703081) (lf 13577380161132188794928) (lf 7583703081) (lf 7583703081))))) (node (node (node (node (lf 1138823) (lf 16174686377) (lf 1153054011597586608) (lf 1138823)) (node (lf 44531361898509) (lf 140750106329264) (lf 3514795) (lf 44531361898509)) (node (lf 32437673615371) (lf 16174948553) (lf 3473785) (lf 32437673615371)) (node (lf 12081004712) (lf 1810525) (lf 12081004712) (lf 12081004712))) (node (node (lf 9731907719) (lf 12148170901) (lf 16712130775) (lf 9731907719)) (node (lf 12013707411) (lf 14430036103) (lf 3309867) (lf 12013707411)) (node (lf 120409073868947) (lf 981902380739747986) (lf 1179664) (lf 120409073868947)) (node (lf 15637815465) (lf 1612345848116297798) (lf 15637815465) (lf 15637815465))) (node (node (lf 13624254603) (lf 16711622837) (lf 1007707) (lf 13624254603)) (node (lf 2080563207) (lf 14698520779) (lf 3359035) (lf 2080563207)) (node (lf 8117288054694580748428) (lf 119311441748167) (lf 128655343566906) (lf 8117288054694580748428)) (node (lf 128655344099466) (lf 1117024664621465768) (lf 128655344099466) (lf 128655344099466))) (node (node (lf 918820095555379338) (lf 102816283967642) (lf 2105473) (lf 918820095555379338)) (node (lf 14563942549) (lf 13758980237) (lf 3309923) (lf 14563942549)) (node (lf 87421510402190) (lf 14564384969) (lf 131957099724906) (lf 87421510402190)) (node (lf 15906218125) (lf 1941613) (lf 15906218125) (lf 15906218125)))) (node (node (node (lf 1105927) (lf 3959857203) (lf 16443531475) (lf 1105927)) (node (lf 97316510998665) (lf 178126521466952) (lf 3293461) (lf 97316510998665)) (node (lf 87421711769739) (lf 1728595) (lf 3391869) (lf 87421711769739)) (node (lf 843815) (lf 121510733389981) (lf 843815) (lf 843815))) (node (node (lf 13490069641) (lf 16443187381) (lf 2039929) (lf 13490069641)) (node (lf 12013756563) (lf 14027399367) (lf 3440943) (lf 12013756563)) (node (lf 8043618172539944263818) (lf 16443416787) (lf 86871887822876) (lf 8043618172539944263818)) (node (lf 1400875) (lf 135805190037703) (lf 1400875) (lf 1400875))) (node (node (lf 11476885643) (lf 1531963) (lf 8255135803) (lf 11476885643)) (node (lf 14429642899) (lf 120410282221707) (lf 3547567) (lf 14429642899)) (node (lf 8117414157133615890572) (lf 118211661586583) (lf 1753174) (lf 8117414157133615890572)) (node (lf 7315234859) (lf 1925227) (lf 7315234859) (lf 7315234859))) (node (node (lf 2080514063) (lf 4094124061) (lf 17249018097) (lf 2080514063)) (node (lf 14564139145) (lf 15906611405) (lf 3457383) (lf 14564139145)) (node (lf 10805829789) (lf 104576584825608357357961290) (lf 10805829789) (lf 10805829789)) (node (lf 166029477363726) (lf 130307900154029) (lf 166029477363726) (lf 166029477363726)))) (node (node (node (lf 13355786375) (lf 12550840499) (lf 135256306499762) (lf 13355786375)) (node (lf 7674566190327676371080) (lf 14228750536) (lf 3473695) (lf 7674566190327676371080)) (node (lf 102814874558603) (lf 14430150867) (lf 3408255) (lf 102814874558603)) (node (lf 1384489) (lf 6376087583) (lf 1384489) (lf 1384489))) (node (node (lf 1138699) (lf 170428060811302) (lf 141303956283609) (lf 1138699)) (node (lf 1243039680132456466) (lf 14564335817) (lf 3277107) (lf 1243039680132456466)) (node (lf 88521223397517) (lf 14564368533) (lf 102265185058846) (lf 88521223397517)) (node (lf 7181131819) (lf 1108012517094375590) (lf 7181131819) (lf 7181131819))) (node (node (lf 86321394720907) (lf 11585104750433446215706) (lf 14020102023849557459004) (lf 86321394720907)) (node (lf 118208171532435) (lf 15772246155) (lf 3424599) (lf 118208171532435)) (node (lf 17044242358287) (lf 972895731106496662) (lf 131956025983066) (lf 17044242358287)) (node (lf 11879686315) (lf 13355992207901063725098) (lf 11879686315) (lf 11879686315))) (node (node (lf 9731956875) (lf 103916399665309) (lf 3187075) (lf 9731956875)) (node (lf 972878685320429704) (lf 13960298694) (lf 3285391) (lf 972878685320429704)) (node (lf 10805813393) (lf 121510733439179) (lf 10805813393) (lf 10805813393)) (node (lf 3288702993) (lf 131957301805228) (lf 3288702993) (lf 3288702993)))) (node (node (node (lf 11208417415) (lf 7852171315) (lf 16443416757) (lf 11208417415)) (node (lf 3422724115) (lf 15503794375) (lf 3260709) (lf 3422724115)) (node (lf 120407194820755) (lf 14698602707) (lf 3539327) (lf 120407194820755)) (node (lf 12416524455) (lf 23757406307) (lf 12416524455) (lf 12416524455))) (node (node (lf 2885902347) (lf 1515577) (lf 9445854497302812229816) (lf 2885902347)) (node (lf 954862087519248530) (lf 14564270217) (lf 3424567) (lf 954862087519248530)) (node (lf 121506572181645) (lf 48934106488855) (lf 131951999451166) (lf 121506572181645)) (node (lf 129205167038635) (lf 66527500754985) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 112710479093899) (lf 102816351084699) (lf 1007711) (lf 112710479093899)) (node (lf 10134659209) (lf 7315529805) (lf 3318163) (lf 10134659209)) (node (lf 10551960965571011592206) (lf 1777753) (lf 1966192) (lf 10551960965571011592206)) (node (lf 11879686285) (lf 129758144512202) (lf 11879686285) (lf 11879686285))) (node (node (lf 10671480971) (lf 17248526521) (lf 3326211) (lf 10671480971)) (node (lf 50029859676187) (lf 13557612686) (lf 3539313) (lf 50029859676187)) (node (lf 160532187676712) (lf 990912328639266970) (lf 160532187676712) (lf 160532187676712)) (node (lf 7583703057) (lf 13577380161131920359472) (lf 7583703057) (lf 7583703057))))) (node (node (node (node (lf 1204359) (lf 16174686353) (lf 1085497268139327664) (lf 1204359)) (node (lf 44532435656719) (lf 140750106329248) (lf 3547567) (lf 44532435656719)) (node (lf 50029859659787) (lf 14027399313) (lf 3187075) (lf 50029859659787)) (node (lf 1368103) (lf 6241869901) (lf 1368103) (lf 1368103))) (node (node (lf 11342520455) (lf 16443154611) (lf 2023655) (lf 11342520455)) (node (lf 10403111059) (lf 15503777927) (lf 3457325) (lf 10403111059)) (node (lf 120409073868939) (lf 1744981) (lf 126453501706256) (lf 120409073868939)) (node (lf 15637881001) (lf 1612345848116297766) (lf 15637881001) (lf 15637881001))) (node (node (lf 10403045515) (lf 1515689) (lf 1007675) (lf 10403045515)) (node (lf 5838725143) (lf 15772262603) (lf 3473723) (lf 5838725143)) (node (lf 8117414157133615939732) (lf 119311441748119) (lf 131953878499386) (lf 8117414157133615939732)) (node (lf 1417261) (lf 1080992019110232232) (lf 1417261) (lf 1417261))) (node (node (lf 918828891648401546) (lf 1548349) (lf 1056889) (lf 918828891648401546)) (node (lf 12416360585) (lf 14832771277) (lf 3342691) (lf 12416360585)) (node (lf 1318945) (lf 16711885015) (lf 1318945) (lf 1318945)) (node (lf 8707709976289488486540) (lf 7584194667) (lf 8707709976289488486540) (lf 8707709976289488486540)))) (node (node (node (lf 2617368583) (lf 3959840787) (lf 15235440819) (lf 2617368583)) (node (lf 114910844559501) (lf 1679561) (lf 3391773) (lf 114910844559501)) (node (lf 102815008792731) (lf 50033618231379) (lf 3416479) (lf 102815008792731)) (node (lf 11275657350) (lf 121510666338508) (lf 11275657350) (lf 11275657350))) (node (node (lf 110512261177481) (lf 12685058197) (lf 13872528070710125199448) (lf 110512261177481)) (node (lf 14161240211) (lf 14564270279) (lf 3457327) (lf 14161240211)) (node (lf 8043618171440365453450) (lf 14295916693) (lf 102265050841116) (lf 8043618171440365453450)) (node (lf 3959791659) (lf 1108013067185963206) (lf 3959791659) (lf 3959791659))) (node (node (lf 13624369291) (lf 32439015923739) (lf 8255348845) (lf 13624369291)) (node (lf 10671546503) (lf 129206375243915) (lf 3178821) (lf 10671546503)) (node (lf 1302559) (lf 135804116164759) (lf 1785946) (lf 1302559)) (node (lf 4094042157) (lf 59930565173291) (lf 4094042157) (lf 4094042157))) (node (node (lf 2080497675) (lf 12685107381) (lf 2105593) (lf 2080497675)) (node (lf 828750302433935496) (lf 14832738445) (lf 3539303) (lf 828750302433935496)) (node (lf 10805829777) (lf 104576584825608357357961242) (lf 10805829777) (lf 10805829777)) (node (lf 166029477330958) (lf 131957302051020) (lf 166029477330958) (lf 166029477330958)))) (node (node (node (lf 10134610055) (lf 12550824083) (lf 135255098540210) (lf 10134610055)) (node (lf 7674638256168252850316) (lf 1630279) (lf 3490079) (lf 7674638256168252850316)) (node (lf 120407060603019) (lf 118211795902611) (lf 3441023) (lf 120407060603019)) (node (lf 3825541159) (lf 6376054815) (lf 3825541159) (lf 3825541159))) (node (node (lf 1812062219) (lf 170428060811286) (lf 136905641238713) (lf 1812062219)) (node (lf 10537312403) (lf 15638077641) (lf 3309875) (lf 10537312403)) (node (lf 103914386186389) (lf 16443482325) (lf 1294366) (lf 103914386186389)) (node (lf 7181000715) (lf 1908841) (lf 7181000715) (lf 7181000715))) (node (node (lf 95117487743115) (lf 11585104749883086422042) (lf 14020102023849557327932) (lf 95117487743115)) (node (lf 118208171532423) (lf 129207314768011) (lf 3490135) (lf 118208171532423)) (node (lf 10551960966121102983190) (lf 1108004270019068054) (lf 136354072559706) (lf 10551960966121102983190)) (node (lf 12684992683) (lf 13355992207350703931434) (lf 12684992683) (lf 12684992683))) (node (node (lf 87420906365063) (lf 12685058205) (lf 3195139) (lf 87420906365063)) (node (lf 972878685320413320) (lf 114362766901390) (lf 3375473) (lf 972878685320413320)) (node (lf 1319069) (lf 121510733439131) (lf 1319069) (lf 1319069)) (node (lf 7583703085) (lf 13577380161132188991568) (lf 7583703085) (lf 7583703085)))) (node (node (node (lf 13355901063) (lf 93091568025198314593337364) (lf 136355885252788) (lf 13355901063)) (node (lf 3422740499) (lf 127008023060679) (lf 3309861) (lf 3422740499)) (node (lf 102815008776331) (lf 120410953375891) (lf 86871082516496) (lf 102815008776331)) (node (lf 15637749927) (lf 15772475619) (lf 15637749927) (lf 15637749927))) (node (node (lf 9597722763) (lf 8120639541) (lf 9187586568371679461560) (lf 9597722763)) (node (lf 1237015) (lf 15638012041) (lf 3473719) (lf 1237015)) (node (lf 121508719730837) (lf 12617996333166656897046) (lf 119859250413626) (lf 121508719730837)) (node (lf 129205167022219) (lf 66528037642281) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 95118293082253) (lf 103366643826858) (lf 210015311839326) (lf 95118293082253)) (node (lf 12416376981) (lf 14027432139) (lf 3514795) (lf 12416376981)) (node (lf 87971601793174) (lf 66526426882133) (lf 2031736) (lf 87971601793174)) (node (lf 15906250925) (lf 129758144512170) (lf 15906250925) (lf 15906250925))) (node (node (lf 10671480967) (lf 17248526513) (lf 3350935) (lf 10671480967)) (node (lf 50031738724379) (lf 1712209) (lf 3375481) (lf 50031738724379)) (node (lf 1417385) (lf 120960977617050) (lf 1417385) (lf 1417385)) (node (lf 11879686289) (lf 132507057856721) (lf 11879686289) (lf 11879686289))))) (node (node (node (node (lf 1204363) (lf 1080961228892078224) (lf 1153054011597390000) (lf 1204363)) (node (lf 44533509529617) (lf 140750106263712) (lf 3383707) (lf 44533509529617)) (node (lf 50031738740763) (lf 16174948497) (lf 3219847) (lf 50031738740763)) (node (lf 335911) (lf 6241869853) (lf 335911) (lf 335911))) (node (node (lf 13490004103) (lf 12685090997) (lf 2023639) (lf 13490004103)) (node (lf 12013723795) (lf 127008023044231) (lf 3359023) (lf 12013723795)) (node (lf 6862900449933387776138) (lf 14564368595) (lf 128652524994576) (lf 6862900449933387776138)) (node (lf 15637749897) (lf 1612345848116068390) (lf 15637749897) (lf 15637749897))) (node (node (lf 11476787339) (lf 16711622825) (lf 8255266907) (lf 11476787339)) (node (lf 5838659591) (lf 13758980235) (lf 3522875) (lf 5838659591)) (node (lf 8117414157133615939724) (lf 119311441649815) (lf 136351925076026) (lf 8117414157133615939724)) (node (lf 3288703019) (lf 1117020816129196200) (lf 3288703019) (lf 3288703019))) (node (node (lf 918828892453707914) (lf 4094124085) (lf 1056881) (lf 918828892453707914)) (node (lf 14563844233) (lf 15906513101) (lf 3359079) (lf 14563844233)) (node (lf 18144022470673) (lf 16711885013) (lf 18144022470673) (lf 18144022470673)) (node (lf 3288686631) (lf 132507057873101) (lf 3288686631) (lf 3288686631)))) (node (node (node (lf 9597689991) (lf 1378133375302656018) (lf 135256306630866) (lf 9597689991)) (node (lf 114910844690577) (lf 1745097) (lf 3408159) (lf 114910844690577)) (node (lf 102814874558611) (lf 50033618214931) (lf 3359103) (lf 102814874558611)) (node (lf 15436415143) (lf 121510263619740) (lf 15436415143) (lf 15436415143))) (node (node (lf 13490266249) (lf 16443220149) (lf 13872528070710125199416) (lf 13490266249)) (node (lf 14161436819) (lf 15638012103) (lf 3506479) (lf 14161436819)) (node (lf 8043618172539877081226) (lf 14832836821) (lf 119857237147676) (lf 8043618172539877081226)) (node (lf 7181017131) (lf 1108013067185963174) (lf 7181017131) (lf 7181017131))) (node (node (lf 13624500363) (lf 11585104750433446281258) (lf 7852630077) (lf 13624500363)) (node (lf 14429708439) (lf 15772377291) (lf 3293509) (lf 14429708439)) (node (lf 18144022454295) (lf 135804116066455) (lf 126458467762266) (lf 18144022454295)) (node (lf 7315365933) (lf 13355992207901063921738) (lf 7315365933) (lf 7315365933))) (node (node (lf 2080497671) (lf 12685107373) (lf 2105585) (lf 2080497671)) (node (lf 972865490509791368) (lf 15906480269) (lf 3391851) (lf 972865490509791368)) (node (lf 1319071) (lf 104576584825608357357895706) (lf 1319071) (lf 1319071)) (node (lf 166029074677774) (lf 131957302050988) (lf 166029074677774) (lf 166029074677774)))) (node (node (node (lf 11208351879) (lf 102266662445202) (lf 2007157) (lf 11208351879)) (node (lf 7674638256168252850312) (lf 56630687883271) (lf 3522847) (lf 7674638256168252850312)) (node (lf 120409073885339) (lf 14698586323) (lf 3473791) (lf 120409073885339)) (node (lf 7046897705) (lf 1859683) (lf 7046897705) (lf 7046897705))) (node (node (lf 2885804043) (lf 170428060712982) (lf 141303956185305) (lf 2885804043)) (node (lf 12147990677) (lf 14027399305) (lf 3424565) (lf 12147990677)) (node (lf 103914386186381) (lf 14832803989) (lf 126454441230366) (lf 103914386186381)) (node (lf 10994736881380184383498) (lf 66528037642343) (lf 10994736881380184383498) (lf 10994736881380184383498))) (node (node (lf 112709673787531) (lf 103916399648923) (lf 14020102023849020457020) (lf 112709673787531)) (node (lf 963857191810515078) (lf 1053962173263995018) (lf 3391835) (lf 963857191810515078)) (node (lf 10551960966121102983182) (lf 1108004270018969750) (lf 1884262) (lf 10551960966121102983182)) (node (lf 15906218155) (lf 130307900334283) (lf 15906218155) (lf 15906218155))) (node (node (lf 9731956871) (lf 12684992669) (lf 3285391) (lf 9731956871)) (node (lf 1269787) (lf 13960298638) (lf 3457393) (lf 1269787)) (node (lf 10805813393) (lf 120410684874907) (lf 10805813393) (lf 10805813393)) (node (lf 3288670225) (lf 13577380161132188991536) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 13356032135) (lf 12416622771) (lf 2040055) (lf 13356032135)) (node (lf 3422773267) (lf 118210990497927) (lf 3326245) (lf 3422773267)) (node (lf 120407194820747) (lf 14430134419) (lf 102264245534736) (lf 120407194820747)) (node (lf 12416589993) (lf 15705358563) (lf 12416589993) (lf 12416589993))) (node (node (lf 10403029131) (lf 8120639529) (lf 9445854497302006923448) (lf 10403029131)) (node (lf 2080563219) (lf 8560262142083443769480) (lf 3506487) (lf 2080563219)) (node (lf 121508719730829) (lf 12617996333166656798742) (lf 1523770) (lf 121508719730829)) (node (lf 102266125508746) (lf 136905372803241) (lf 102266125508746) (lf 102266125508746))) (node (node (lf 112710479126669) (lf 103366643826842) (lf 2105591) (lf 112710479126669)) (node (lf 14563860629) (lf 14832738507) (lf 3162467) (lf 14563860629)) (node (lf 87971601793166) (lf 66526426882121) (lf 128658296356966) (lf 87971601793166)) (node (lf 12684992653) (lf 129758144315562) (lf 12684992653) (lf 12684992653))) (node (node (lf 711647915559436422) (lf 12416589985) (lf 3449251) (lf 711647915559436422)) (node (lf 32437673615379) (lf 16174948557) (lf 3424633) (lf 32437673615379)) (node (lf 1482921) (lf 120960977551514) (lf 1482921) (lf 1482921)) (node (lf 16174686381) (lf 141303419314385) (lf 16174686381) (lf 16174686381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4a2b2c1fb0a45 0xaac17b45678566 0x1ac0f5456985f6 0x13a428084aa8ad7) (w 0x155c1db855c8adb 0x15c6023807e8adf 0x13fa2b9c30105ed 0x41c29f44ff8a02)) (q (w 0x15de1ce83ac8aeb 0x129a2bcc3630525 0x41c2a044a78a22 0x143c22e457b8a9e) (w 0x14442614487890e 0x15f624084ea8987 0xf222bfc2cf06f1 0x5417c4581833a))) (q (q (w 0x161616e85668b07 0x144427a458785f2 0xa4a287c50f0b13 0xa4a2c5c301060a) (w 0x121424b458d858e 0x16460c581e88b1f 0x13d22c9c1ab04c1 0x146422e4595894e)) (q (w 0x1174242851a8b2f 0x13e42494497892e 0x2940af4599895a 0xc1417c459b82c2) (w 0x167e06681608b3b 0x14f22d0c0d106ad 0x15322d1c4470892 0x55a1c8c54b0722)))) (q (q (q (w 0x161c17d45a5820e 0x15341c985348b0f 0x16a60d981ea8b4f 0x10722d5c2150011) (w 0x99c229422b8456 0xfda2d6c4650832 0xd5a1dec1f9077a 0x139a2d7c2ab0566)) (q (w 0x87c10b44e78b12 0x16c61b2843e8b13 0x12ea2d9c0cf02c1 0x45400444bb88fe) (w 0x110c29e45b58222 0x43c08980088b6f 0xa2c23e84d08b73 0xa8417944d1893e))) (q (q (w 0x145628a845c8b77 0x12b22bcc3610af1 0x1ec00445bd8902 0x4ac00381288b7f) (w 0x4ae08f80088253 0x94225cc5110971 0x120c25f45118412 0x170e24a82370b83)) (q (w 0x134e248850109a5 0x13ee1fd848509f5 0x170624a85c10471 0x145a2e2c0a501ad) (w 0x12b622e84ad09f2 0x121425845c783da 0x172e286850a8b93 0x57a241c4830929))))) (q (q (q (q (w 0x173608e849580f6 0x126c10784770965 0x5ec23e849e88ef 0x126e064815c88fb) (w 0xe5429a41198232 0xa0c0e9825c893f 0x12c12e45cf84de 0xe741ee45d184be)) (q (w 0x175628684d68ba7 0xe9a2ebc29905f1 0x157223fc47f09d2 0x11a42ae446588ca) (w 0x176e0ff82868bb3 0x8b419b813d0175 0xbcc024807e827b 0x112c2a845dd85f2))) (q (q (w 0xde22d1c5a30a86 0xedc1d345df85a2 0x178e24f854a8bc3 0x15322f2c2230175) (w 0x5622f3c53101f6 0xd522f4c1ed0b32 0xf1a18ac361062a 0x17ae2038403056a)) (q (w 0x56228cc4dd0a31 0x17642ad4497892e 0x13de24084f68bb3 0x17b629883870a99) (w 0x17be0ea81e107bd 0x4aa2f8c2e707e5 0x4ae0af80cd0192 0xa9417c45f382c2)))) (q (q (q (w 0x9ac0d982528beb 0x17cc0b7849e8bef 0x17e619c8391093e 0x5722fdc0c9093d) (w 0x46c2fd85fd82de 0x16fc24f83390722 0xce624f85f900fa 0x127e02080470121)) (q (w 0xce619c84270a95 0x102420182e707e1 0xd4a2fcc1a50807 0xa8c01043118622) (w 0x153e0c5854e8bf7 0x11c22ffc4fd0861 0x424c86018a0a 0x6cc0f7460382f6))) (q (q (w 0xcce19980ba8c0b 0x2303c2bb0061 0xaa2238c47308e2 0x7417c44738556) (w 0x182e08d80088c13 0x11ce17d847305ed 0xe3a254c50d0951 0x9942c9460d8652)) (q (w 0x183e18182928b27 0xea2242c485098d 0x130c28444c78316 0x184e03e81608c23) (w 0xbea240c4810979 0x1241f04615859e 0xb3c2d34617808e 0x6640d085fa8c33)))))) (q (q (q (q (q (w 0x48c18e83808c37 0xe04054815c863b 0x15e406583528c3b 0x187e091837c86a7) (w 0x1314278c4f909e1 0x120624084ea898b 0x13161e984c504a5 0x93a275c50d09dd)) (q (w 0x16540f54621890a 0x12a625484ee8b2b 0x8ca277c07d0b7d 0x1f42cf46238316) (w 0x18961f284568b3f 0xfe2313c31b0701 0x1404274462987ca 0x15b62b683a689d3))) (q (q (w 0xa4a315c2a105f5 0xa64179462d865e 0x101c0d183c68c5f 0xa8c1ac44018802) (w 0x18ce03e82fa8c63 0x8da31ac3290525 0xf1231bc3a70902 0x69621c843b034a)) (q (w 0x12c21e2c4f107a5 0x89c143443989f6 0x180426642278512 0x180a21dc28b0002) (w 0x1072258c20b041a 0x13440bd44cd845e 0xb6016829289a3 0xd5227dc04d05f5)))) (q (q (q (w 0x1682300c31b084e 0xcd420745a18af2 0x18ee18b837d0c73 0x5ea31ec2cf05e5) (w 0xdf210dc21b08ee 0x49a23bc38105be 0x123a093c0ab04ae 0x175428942578a1a)) (q (w 0xad415583b08c7f 0x11041f283ce8c83 0x190e0838154879f 0x135a322c1750509) (w 0xc3421d425784ae 0x3e40aa430f861e 0x191e150835889af 0x1926026804505ed))) (q (q (w 0x192e03c816d02c1 0x1352326c2010511 0xcfe19f845d0a32 0x191228cc51308b9) (w 0x1434289464f84e2 0x1146228845d0a16 0x114a285c02301d9 0x11bc23044538a12)) (q (w 0xfd427383a28a27 0x135626e84d48747 0x146a19fc0c5067d 0x117412a84e7890a) (w 0x944308845684ab 0x132c260465184d6 0xd4400e83548983 0xbdc00c82f28997))))) (q (q (q (q (w 0xa8c00a82fa8ca7 0x9ac12846558c62 0x196626082388caf 0x196e17986530551) (w 0x117232ec0c502a9 0x16041d9450f8a1e 0x133c1454581875a 0x1054112841c8517)) (q (w 0x137426c44cf881e 0x1376092838089b3 0x8d2273c4e708b9 0x139c128465f818a) (w 0x117431f836c89cf 0x1986138825e8c7f 0x1792331c2a106a1 0x13bc2d340a38146))) (q (q (w 0x179619a84cc89df 0x16b2323c4290c8d 0x32c18a45ad888a 0x190e1c98642862b) (w 0x17da1dec4690779 0x11e400045f7888a 0x11ee23d800088f3 0x5ea000c4750001)) (q (w 0x12740bd44758932 0x74625281d082f7 0x117210ec4b70439 0x145c22e44998a36) (w 0x1236286848c88bb 0x74210ec5010439 0x141426f41d189f2 0x128628284a0893b)))) (q (q (q (w 0x1382000c5070001 0x136c24544a589e6 0x11e626d84788917 0x11ea145c4db0515) (w 0xe5432e447b8992 0xcfe1ca833e896f 0xa2e1af835d0515 0x10221aec29505e5)) (q (w 0xfc40ee817d078e 0x136e07e86568993 0xee61dc83bb09a1 0x98c12f81d50381) (w 0x137e00380ad09a3 0x12d2270c50f07f1 0xb0c32d44b588f2 0x13e607d84b689e7))) (q (q (w 0x1052280c3290c71 0xa1a282c4110656 0x11c0e0450784ee 0x97c131826f0a1b) (w 0xc2c209451782be 0x184630882528a37 0x552270c3e509c1 0xfca31cc5970906)) (q (w 0x19761f0865783ae 0x5c004466587b6 0x1d603a81608ccf 0x19a60ff826f050d) (w 0x19921fac50f07e9 0xc2c1aa450f859e 0x19ae10282868ccb 0x19b6212839d099d))))))) (q (q (q (q (q (q (w 0x60a337c39d07b5 0xa40d4467184ea 0x10a415383568ce7 0x6f408982608ceb) (w 0x104c07b85108cef 0x1094230451186fa 0x2be05784de8cf3 0x98226fc4250aed)) (q (w 0x19920ddc26f0376 0xe241494577817a 0x81414446658716 0xf8417586568cf7) (w 0x7c0c6465787b6 0x161200fc3af075a 0xf9c1ed4585864e 0xda41b382928cfb))) (q (q (w 0xda6235846086cf 0x159a33fc2490511 0x10fa2b3c32f05ca 0xdf221fc46d0492) (w 0xb841bc46818222 0xb94149468385d6 0x1a1e02e80908d0b 0x11d2344c26f0505)) (q (w 0xa841d6468b893a 0x1a3e03c815e8d1b 0x6fa348c3270afd 0x160c1ab469383ae) (w 0xcac2bf45838546 0x19941bf4695866a 0x1a6602382f68d2f 0x1a4234dc2d307c2)))) (q (q (q (w 0xb1433e4691865e 0x1a7606281588cfb 0x18b234fc2c105ed 0xb4c17b46a185be) (w 0xc8409183808d47 0x15ce16285728d4b 0x18ba307c2ff0c1d 0xc7c1aa462f8606)) (q (w 0xbec026815e8d4f 0x132617084c88d53 0x1002355c221042d 0x85413144c98992) (w 0x18d616f86348d5b 0x1a02357c0890061 0x2a433146b18642 0x1ace150842906ae))) (q (q (w 0x1ad605680a50c8d 0x1ade1d682b90b01 0x94a35cc2e70525 0xe5c1d246bb890a) (w 0x1afe17180648d7b 0x22360c39d0b01 0x1b1600d86c38152 0xb5a363c39d07c1)) (q (w 0x115a364c2fb0602 0xc9c2c346cb84d6 0x117c31882a306ae 0x1b3e0b7815e8d9b) (w 0x11ea312c4410c49 0x103a368c0ff0206 0xe74369c331064e 0xc9e19383228dab))))) (q (q (q (q (w 0xde236ac4250da9 0x97236bc37f015a 0x91414446d98426 0x1b7612082848db7) (w 0x97a283c1fd0a0d 0x9d414246df842a 0x2840a546e188be 0xe7432e46e3828e)) (q (w 0x5c4144465d8cde 0x5140ef80648dcb 0x3f42fb40658286 0x1b9e14d829283bf) (w 0xf7c22a81ab0c21 0x1ba616185788c23 0x189428484c30bed 0xdec05280088987))) (q (q (w 0x130e13584c28bef 0x1bae151807705f1 0x178c19c86550bed 0x1141bd45f78b4e) (w 0xb4417982fb0ace 0x17de2b385f68ddb 0xd5a377c2e70d35 0x198a362c3510d8a)) (q (w 0x1bc62f1833906c2 0x54379c0cb0011 0x198c37686f10b0e 0x191c2d382a10672) (w 0x17dc17946f18bc6 0xce41a886ed06b2 0x169c37485a70bc6 0x17de2f1833906a2)))) (q (q (q (w 0x1ba605380150011 0x9ac1cf84170c21 0x2ac29f84150826 0x192429880090246) (w 0x3dc1c182e50cca 0xb0c23b868306f2 0x1bc419c845b08b2 0x178c2fb82990546)) (q (w 0xf8c32846118b4e 0x12c09283df0a7e 0x14c405282090012 0xe241aa841301ee) (w 0x1a4434a86270706 0x116c22c86190afe 0xa4c2d382a30672 0x178c2fb82990c22))) (q (q (w 0x29c2ef800888b3 0x1b4c282850106aa 0x18441498459073e 0xa8c37885a70672) (w 0x11662f185f70532 0x165221cc43903d9 0x1162280c6290366 0x11662f185a70636)) (q (w 0x1a122cac0a70011 0x169e1c0837f0652 0x10542078225042d 0xbe42c283568bc7) (w 0x17de18d84148b0b 0xc6c20782250829 0x7260e48602844b 0xc6c11282170829)))))) (q (q (q (q (q (w 0x180e03d86a8844b 0x184606a80d30011 0x5840ae86b509dd 0xa8422c86030c22) (w 0x6740c646118722 0x10220cec3ad0766 0xce4230461988de 0x7b414a856c8ca3)) (q (w 0x1e4056856506b2 0x34c2cd815d00d2 0x15bc0c583910672 0x1944237855b08da) (w 0x15b622c86110aae 0x11642b684ef0b65 0x47c30543918722 0xf8434983da89df))) (q (q (w 0x24277861c8adb 0xb3c22c807b00fa 0x74277460b8722 0x182c0af816105f6) (w 0x182e22c8391059e 0x11640b0812b0721 0x7ac25483d28257 0x6cc2ad856507ca)) (q (w 0x1184160853f08de 0x156422d83810a2e 0x29c03c80690c16 0x24277815d0152) (w 0xe44095807d00f6 0xeca03ec33908b2 0xa541d4412b8542 0xbdc15585a68673)))) (q (q (q (w 0xa840ce42ab85f6 0xc4c1b083548723 0x1f40b7845888b7 0x11660fd851e80fb) (w 0x7a2254c2e50611 0x161432345178b92 0x1a222c2c2a10c56 0xa841d8460b83fe)) (q (w 0xae415783568c23 0x19460f083f28c3b 0x1a0e00b80190765 0x155a14ec29d06ad) (w 0x2a420946858316 0x82c133824e8d13 0x1a4e06680088d23 0xabc15440c98192))) (q (q (w 0x1aa615682a88d2b 0x1bb61ee82e107c1 0x982378c05f0131 0x194637683dd0ca2) (w 0x1bd615982b50879 0x8aa310c6210931 0xeca37bc4110a0a 0xe741d743b3873a)) (q (w 0x1bee19483228df3 0xf1a37ec02701dd 0x13941cc43c78c3a 0x484130461d88fa) (w 0x57c02382608dff 0x1ba412f411d823a 0xba403346e982be 0x1ba2380c091012e))))) (q (q (q (q (w 0x9b4142411d823a 0x146e20b851a8dd3 0x91e23682470511 0xfda1e7c4eb079d) (w 0xac0774703876e 0xfd2383c1790e0b 0xf221fac46707ca 0x6cc1e847098572)) (q (w 0xae415684de87a3 0x19bc1ce86ee8e17 0x1c36169865d05a6 0x14ca387c2cf05ed) (w 0x9bc1304711888a 0xe8e17e83a28e27 0x3ca338c2770ce1 0x17da38ac02501a2))) (q (q (w 0xac401845f7884e 0x1c6605b80f48e2f 0x1a3235fc0430d7d 0x11bc334468d8852) (w 0x19fe236867e8cd3 0x1a42314c4670c51 0x119c3124691888a 0x136e22184da8c4b)) (q (w 0x1a721c9c3930b49 0x109c1124395872a 0xf4622483d0844b 0x13ca261c4670985) (w 0x109436044f3851a 0x198e21486628b4b 0xe42095c4290255 0x11041fa43918852)))) (q (q (q (w 0x1406233850087eb 0x1a76282841d0821 0x100a360c2cf0555 0x13c2394403876a) (w 0xf7437683f28e37 0xc169847287e7 0x1c7e20683808e3b 0x972031c06303c9)) (q (w 0xedc21747218356 0x109c18d84ca8e47 0x1c9e16a84dc8e4b 0xd541ac82ad0c59) (w 0xfcc0ee83dc855b 0x1cae0fd851c8e53 0x11561b6851b08a9 0x165c24384d90a12))) (q (q (w 0x109c230451b8886 0x1cbe20f84608e5b 0x14ba057c0af0825 0x6cc262473181f2) (w 0x41c39844c58892 0x18e0e180628e63 0x14aa0e1c18b0c6d 0x14b2295c0fd020e)) (q (w 0x145c24c463781f6 0x102618384088a2f 0xc6c23b82ad06f9 0x1cd606282368e67) (w 0x7b40f480370391 0x72611d8280806f 0xd520b8c171050d 0x103413147378b2a)))))))) (q (q (q (q (q (q (q (w 0x4940de83e10e73 0x11042ac44dd89ba 0x111429f84dd0e77 0x1cf6221854c89bb) (w 0xb542ac44dd89ba 0x137422184410a9a 0x137618d854a85ab 0x111429f827b04bd)) (q (w 0x104c198822a8e7f 0x8ae22f831b0e4a 0x62c39a84810749 0x152c237855b076e) (w 0x1cfc09085350456 0x11b42ae86f7072e 0x1534222853f08be 0x1852115c23b0886))) (q (q (w 0x70c0ad829500d2 0x156c25f83b70906 0x14d4062846f046a 0x14fc03e80f70242) (w 0x1564221854d088a 0x70e104823b0882 0x6ec240c2450305 0x11042ac84450a7e)) (q (w 0x14fc11582130386 0x156a0ddc55d088a 0x13f421883b708de 0x1c941ad86230972) (w 0x118c2ae81bb0a96 0x82411d84430a9a 0x5720ddc46d0456 0x1b020e1c15f002a)))) (q (q (q (w 0x5bc0e1422b80d2 0x1534222853f0242 0xa2c26e41c38886 0x18ec271842d099e) (w 0xe5c1cd82db089a 0x13d41d283fb07ee 0x12ac25384ff09d2 0x118c22f822b03da)) (q (w 0x11042ac84430a9a 0x1574237855b076e 0x152a218c18b08da 0x10b4145825b0bee) (w 0xf8c22684e307ba 0xfdc1cb839b05b6 0x13a427a83a507f6 0x118c25584a709fe))) (q (q (w 0x110c2a684450a7e 0x156c1db84410ab2 0x96e236855d08de 0xa541cb83e30745) (w 0x18541f083df05ee 0x7b40d58069059e 0x118c218825b03d2 0x11042ac84430a9a)) (q (w 0x1574237855b076e 0xf7a0f4c18b08da 0x96e03382ef0592 0x5c0d482b50781) (w 0x60c12d80910132 0xa04136825904de 0x96608b81790046 0xe940d583970ca1))))) (q (q (q (q (w 0x96e2de857d03de 0x8dc11980bf0435 0x2f4156421b885e 0xdf423b80c50a96) (w 0x194401d840d02b6 0x7bc0d581b704c6 0xe6c1d284ed0b92 0x11f423a84e50942)) (q (w 0x124c25e821b047a 0x964115825b0a06 0x7c40fa856503f2 0x117c03e818b03d2) (w 0x111429f83a108c6 0x1564221854d05aa 0x156c1db81bb0882 0x14d4236855d08de))) (q (q (w 0xf6420a41bb8386 0x48c35283210d5a 0x15640dd80090b56 0xb5422184410a9a) (w 0x6ee22f84450a7e 0x1a220e1c20d0471 0x156a0f4c45f0b2a 0x17c1c6421b88ce)) (q (w 0x157a12cc1450282 0x96e0f685a90316 0xa1a145c3e507a1 0x77404a42c983fa) (w 0x1f424341e383c6 0x47608e815c85ab 0x187216dc4e30731 0x84412f42ef8832)))) (q (q (q (w 0x8f423e4211821e 0x42424d43a3847e 0xf76190861e8213 0x1a7a216c0770be9) (w 0x1104270443180d2 0x118e1678652889b 0x11de03982d105ed 0x126223ec10308e1)) (q (w 0xb141ef44938d76 0x1414191449b87ce 0x175422a44a1882a 0x90432244558b96) (w 0x30c23844a784ea 0x12e60ed81408957 0x12a62b484a905ed 0x102225ec4690e45))) (q (q (w 0x54c11c4409840a 0x3fc23e44bf83de 0x61c23ec47501ff 0x1a4425f82690312) (w 0x13042e48255049e 0x93e2228499090a 0x12c2255c0bf0955 0x6b40d88189030e)) (q (w 0x13760d98620897f 0x1386037806d08f1 0xf8430b804b0555 0x74c0ee83de89db) (w 0x1104221855083bb 0x12d625a820e8a07 0x157e0ac859903dd 0x12d222ac44308a9)))))) (q (q (q (q (q (w 0xfac1ef409f813e 0xaf615e803087d7 0x70225ac18b0b8d 0x18e22cac25d0ba2) (w 0x139a2ccc1070896 0x3142a445c78412 0x406080843a8a93 0x4ba21dc05d028d)) (q (w 0x50a2fac003000a 0x24a30fc3890172 0xa4076462180a6 0xcbc19b80ee8c77) (w 0x1a26109825e865f 0x8e2348c2e703c9 0x60a34fc25d0412 0x112429946ad83a6))) (q (q (w 0x1cac29d45338a72 0x14ee22285428a73 0x150e2a281b30ac5 0x158e0bf8181040d) (w 0x151233dc1790cf5 0x11142db445988b2 0x59e0b385308b6f 0x151a164c26f0591)) (q (w 0xa022a3c555020e 0x1aee0bb855583fa 0x1a1a29dc4410a75 0x11bc33546f783fa) (w 0xe0420686568cd7 0x1b4c267472386fe 0x9dc13f84b88e4b 0x12e613b86ba84ff)))) (q (q (q (w 0x1b32283c1770a0d 0x41c28f46bb80ee 0x5640aa806b0a42 0x182e237860a8a43) (w 0x5de13881770501 0xd5a366c5f107bd 0x6f41f0472b8542 0x121e24385fe87c3)) (q (w 0xa842c343b7876e 0x5d433882808bff 0x135c321852e8e7f 0x10c617e843089af) (w 0x1c4a228c3e508a1 0x1932297c1b90226 0x5d4140464d82f2 0x9bc2aa474184e2))) (q (q (w 0x42e08584948aab 0xfbc1f682e703c5 0x11bc13b85da83c7 0x846139821087db) (w 0x1612139c46f0811 0x108c2d843ef8852 0x1256237867a8813 0x7a22c2c4270e65)) (q (w 0x11a438141e9800a 0x176e22286ca8b63 0x1372057c215015d 0x109420744dd8892) (w 0x119c226467b873a 0x1b2e0e981c0889b 0x149a381c3e50ab1 0x150e0d9854303f6))))) (q (q (q (q (w 0x1cce138811704c1 0xa2c1de85ad0c39 0x59c29a43bd87ca 0x15942ad41678a46) (w 0xde618d83788c3b 0x1a8a3a1c5c90b51 0x1b5a351c2d30d9a 0x1cc38e46cd859e)) (q (w 0x1d1e08a86968e8b 0x3b2086c10d0239 0x15b208ec0b502e6 0x5cc0a04749859e) (w 0x3c430380ec8e97 0x1d3601580928c0f 0xbca34cc04f0d31 0x2b420a474f8c1e))) (q (q (w 0xc1c23b47518156 0x1d4e02482f888ef 0x1d56168864906fd 0x1d2359c6b30011) (w 0x34c353407581aa 0x35617383da81a7 0xf6e00c801506ad 0x146a069c42701a5)) (q (w 0xe322e3c07d0b8e 0x7ba1c6c28d051e 0x12b603e818b095a 0x171e13580fd0b8d) (w 0x1682381c7030ab5 0x29c20a429f853e 0x168621383550bc6 0x170e03e85c302a9)))) (q (q (q (w 0x1d5e05a80cb01dd 0x1c6610b85890e31 0x182a123c201048d 0x62c29247598476) (w 0x13462d584d08eb7 0x436138816b0219 0x15823aec2450e81 0x1f431f45618316)) (q (w 0x55603e81548c7f 0x55a0acc07d02b1 0x1f40ad415780fa 0xdbe03e836e82b7) (w 0xdaa1b6c07d06d9 0x1f41a0436b80fa 0xcf603e833c8683 0x125a1b8c07d06e1))) (q (q (w 0x1f42f4449780fa 0x126603e84988bd3 0x146228ac07d0a29 0x1f42cb451980fa) (w 0x117603e845c8b2f 0x18e212ac07d04a9 0x1f41fa463980fa 0x139e03e84e687eb)) (q (w 0x137228dc07d0a35 0x1f422644dd80fa 0x115603e8454889b 0x145a127c07d049d) (w 0x1f425a451780fa 0x124e03e8492896b 0x11421dbc07d076d 0x1f42af445180fa))))))) (q (q (q (q (q (q (w 0x135e03e84d68abf 0x121a290c07d0a41 0x1f42cc448780fa 0xfa40ee840680fb) (w 0x134e269834087d3 0x18da2ccc42308c1 0x50a31bc1550c86 0x1cc17c475f80a6)) (q (w 0x1d8e02a81e48ec3 0x56c3b2c4830b2d 0x3bc2b380988ecf 0x236046814a8ed3) (w 0x262310c0730c41 0x51a3b5c14301ce 0x984020814901c6 0x6cc12a40e38226))) (q (q (w 0x124425d87348293 0x15ae0fd856a84ab 0x1c6a12bc25706e1 0x7060e0850d0006) (w 0x72e0e781cb04a5 0x15020e7c06b02ad 0x14f2129c25b096a 0x117212dc4d70c6e)) (q (w 0xe1c2e344d789ee 0xe1e1c384548a83 0x18e21a0c4d50681 0xc1c2034455818a) (w 0x18de16783808b8f 0x9821e2c3c508b9 0x914327471b84e2 0x1dbe278845c8edb)))) (q (q (q (w 0xf9423382d508a5 0x5c0c843e58882 0xbe416186e688a7 0x1202373c58b05ee) (w 0x129425944818482 0xe9404e820f0736 0x83e0c58233046e 0x83a252c44105a9)) (q (w 0x12ec274842f0832 0x1c84256420f89fe 0x83c11984410412 0x83e0c5824b0976) (w 0x12ce10487590465 0x198227fc39d003d 0xc843334721822e 0x10942d383810c82))) (q (q (w 0x104c19a858a8ccf 0x2408d80ab00fe 0xbec212866706ea 0xffc33c437585e6) (w 0x5c32083b10612 0xb9417d837500ee 0x14ca00bc42505e6 0x16f4241845d072a)) (q (w 0x150c22c4375895e 0x3ca1ffc1ed03de 0x98c1ff837502ca 0x6340cd843d0bb2) (w 0xadc15a8641030a 0x102c2a580d70606 0x189c2d383810e3e 0x1140ce85670d8e))))) (q (q (q (q (w 0x1c023807b00e6 0x1a417980170006 0x196a00bc42505f6 0x117c1cf840107ae) (w 0x1ab20c6c427083e 0x66e1438285033e 0x170a0cfc04f05f5 0x1dbc1ea42638316)) (q (w 0x154c08385448607 0x84c0ba819a86eb 0x117c33082710e36 0x16c21ebc11707ab) (w 0x13240f8855b0e06 0x13d414682dd050e 0x18e416a82d702ca 0x14d407b804d018a))) (q (q (w 0xf5c086827107aa 0x11942ae844108be 0x155c213854b083e 0x1462086c559084a) (w 0x4342f6836f0baa 0x107c16080f708ca 0xf562ac854d088e 0x13c422b859307a5)) (q (w 0x17b416a845d0a12 0x10042328703021a 0xb5c14682dd05c2 0x109420f82c108be) (w 0xf542ac854d088e 0x179c3678534821b 0x15342cb84d906de 0x12438d85ed08ca)))) (q (q (q (w 0xb041ea810d009e 0x15642a68447083e 0x1c0c22083c4821b 0x74c0eb85eb08ca) (w 0x107c22f817d0356 0x1262170c559084a 0x1194220818b0cb2 0xb8437f8535018a)) (q (w 0x152c20f82c10412 0x15642128557084e 0x59413142e1821a 0x173c0cd80c50476) (w 0x97407b81210a6a 0x60408682e104be 0x152c212855708be 0x1c0c1e9410d884e))) (q (q (w 0x17ac2ec845d09e2 0x5f40d581d303ae 0x1124212841f08be 0x3e422a41218ab2) (w 0x7fc29885350bb2 0xa0c0b2817502de 0x74e22f823b050a 0x7c40d9818b0a2d)) (q (w 0x156421285570892 0x4cc0b6806284bf 0x5840b1803f05c6 0xf8c29a80bd03ca) (w 0xf4c39a823700d2 0x97c0d9818b095a 0x126422e84c109e2 0x11240e982c10242)))))) (q (q (q (q (q (w 0x156421285570a7e 0x18e20f84270a96 0x12c2090c41f08c9 0x124c14b81f9006a) (w 0x12b426e85e10a2e 0x17ac2ad81b30316 0x13a413281d903c2 0x14fc224851500c6)) (q (w 0x157422f81c502fa 0x155c213854b083e 0x18e0908559084a 0x18e031826f0219) (w 0x1a41d4829505f5 0x117425a818b0afa 0x18c21281210aae 0x7fc2ad410d83e2))) (q (q (w 0x155c2c883cd0b62 0x16f420f84250aba 0x4340f8845d09ee 0x156422081210ab2) (w 0xbf41ae85e0821b 0x62c22e83f50afa 0x155c2ae812100c6 0x109420f856f0ab2)) (q (w 0x182c11d820e8267 0x1a40f781b30a7e 0x62c1d3829505f6 0x5b6259825c82c7) (w 0x274063803908e1 0x8cc25683d308ea 0x74c0d985ad046e 0x58c1dd816d0a7e)))) (q (q (q (w 0x13ac2de857d0982 0x117424c85150a12 0x75c0c584a50a32 0x156c2f583e303c2) (w 0x15742ab854b0266 0x107c21284270242 0x117c2ac81c502fa 0x1564220810d00c6)) (q (w 0x276233859680c7 0x19a063c4250df1 0x19e04b8099007a 0x1d5400c86d70011) (w 0x6631e870f059e 0x1c12086c2cf09d9 0x10a4395412182e6 0xa1410f819a8267))) (q (q (w 0x3c415d862c82c7 0x43c0a0416d81da 0x236047808c8337 0x1662047c06b0bd1) (w 0x134c1ca41c588da 0x18341c041d3818a 0x1d941c941d786fe 0x1d3c1d5818c83b3)) (q (w 0xa4433e82c505fe 0xb7417c418d851a 0x17a429a41e585f6 0x14d20f7c55b0aca) (w 0xccc079420f80d6 0x97e3b085dc843f 0x98e10082450501 0x98a0f4c00703d1))))) (q (q (q (q (w 0x5a4084426382f2 0x5a6146829e8213 0x114212fc00304bd 0x110c2a0428388ce) (w 0xa7e23483b6852f 0x60a15dc46d0e5d 0x162c37542dd8482 0xc2ff86c485c3)) (q (w 0xe4409586830542 0x15a435c82f68257 0x3f607e853085c7 0x52a199c4450a7d) (w 0x4a60978129007e 0x109c18f82150829 0xe4e022812e86bb 0x8e411b8219013d))) (q (q (w 0x866083854c813f 0x10720ecc44b03b1 0x32c08e43318662 0xe9e2bc8756823b) (w 0x1d1a094c1290289 0x5cc04a43a985a2 0xeae0628536812b 0xda21b3c367087d)) (q (w 0x3c0b04369883e 0x155a0b0c165019a 0x1d4c31741bb8376 0x66a1dbc2990c1e) (w 0x107c0d2419b816a 0x3cc11480ee834b 0x3ec295852c8453 0x19a07dc7310a7a)))) (q (q (q (w 0x124a016c201005a 0x12435940678366 0x10a42c185bb05f2 0x30606081c28093) (w 0x6560cb81950749 0xc4c28286d30e6d 0x70e2378678832f 0xeca1ddc1b30b21)) (q (w 0x128c0db43b3884a 0x121c19d8236836f 0xe941cd84e50746 0x1264260845d0afa) (w 0xe8e13686888677 0x124a1e2c26d0db1 0xaf21e6c4e7097e 0x10dc35b41a7834e))) (q (q (w 0xa4a15ec45f075a 0x1a021d6c6d50e16 0xfea18cc3190cca 0xb7c32943d589ae) (w 0xf5e162856c85bf 0x182216fc2e505bd 0x1a641ef43fb802a 0x29431b440185a6)) (q (w 0xbac20244378152 0x1a6402842e585ca 0x1cc32482c700ae 0x117c0f486a680a3) (w 0xa5403481d280af 0x10f639284ca83d3 0xb6a220c30707f5 0x6cc2d4859109c2))))))))) (q (q (q (q (q (q (q (q (w 0x1384256839885b7 0x7e423a817b093a 0x6cc14582db03ea 0xb6e2f284128517) (w 0x33c2fe44458d56 0x19e4219867a888f 0x11260f282928867 0x126c16283e9037d)) (q (w 0xa8422441bf85fe 0x60a1f4c6630626 0x9f4339444984ee 0x43608687488897) (w 0x2ca228c1730ed5 0xc6c288409b8136 0xede14783b68167 0x115619a83290825))) (q (q (w 0x93a22cc2a10091 0x834145424f8366 0x93c2e484f10416 0xeba127c49908ba) (w 0x12ec34f428b8842 0x5642af84910356 0x1ac0f743af8316 0x7be3428523018a)) (q (w 0x86e23283690435 0x104428284cd0dbd 0x19ea210c2150ea2 0x1ba2232c66d0836) (w 0x10ba121c24308da 0x86c1fc442f8436 0x115e10d845687f3 0x125a1fbc21b07ed)))) (q (q (q (w 0x86c19f44678436 0xb5610d82d4867f 0x1452234c21b0931 0x86c28c44718436) (w 0x124610d8596890f 0x18e222ec21b08b9 0x86c28d44978436 0x126e10d85168933)) (q (w 0x124a24ec21b0969 0x86c2ed44938436 0x1f610d807c8947 0x18fa252c21b0959) (w 0x86c14b44ad8436 0x10e610d8438852f 0xc0a129c21b04a5 0x86c3b343038436))) (q (q (w 0xe1e10d8386895f 0x7620a4c21b0291 0x86c03341d98436 0xf3610d83cc80cf) (w 0xcea1eac21b07a9 0x86c127433b8436 0x93e0be85f88437 0x12ce371812f028d)) (q (w 0xd5a25ac5c102b5 0xcdc0b644bf884e 0x2ac20944c98522 0x13361dd85568997) (w 0x1532269c06b0939 0x34400440fd81fa 0x1d44053858489af 0x29e21382250bee))))) (q (q (q (q (w 0x121a012c02501d9 0x134a112c6250b96 0x9c414344d383f6 0x2a400a85be89bb) (w 0xedc2c6874e89cf 0x1cc2c582f4876f 0x190c083825685eb 0x190418b829284af)) (q (w 0x13b600a83fb03ca 0x95e2a682570a7d 0x1d7a1a0c3410921 0xad41b344f782e6) (w 0x79420f83170526 0x35c00a801d07f6 0x1ac23343678152 0x14d429180bd0e76))) (q (q (w 0x35c00a801d0c2a 0x7c422645118152 0x1a7422f82890ab6 0x1b2c3a045158e32) (w 0x14542ac45178e36 0x37406f860f0a2e 0x59c03280b70172 0x44001851102ca)) (q (w 0xddc1fd82fd03ca 0x18541cf82fb06e6 0x2a406b8015003a 0xc5c2c541e586ce) (w 0x2a406b83fb03ca 0x196032816683cb 0x6c0f2842509d9 0x79605480d7003a)))) (q (q (q (w 0xa3c06b830907f5 0x2a40f283230522 0x95c0b2806486cf 0xcb4148830b025e) (w 0x1bec17d82c10646 0x4be035852280cb 0x19a4240425788ce 0x19412b816501ea)) (q (w 0x540088003017a 0xc8c1b38327065a 0x2a406b801d03ca 0x4629a81e50e7a) (w 0xd7c1c281050201 0x136419e836b06e2 0x156c221809d09aa 0x152c05e854d0aba))) (q (q (w 0x19423681a480cb 0xb0416b83b30a6a 0x2c001830b05f6 0xa3c00a801d0036) (w 0xc8c19583250522 0x79400883270882 0x22005c0a901ae 0x2a42c582e10ec2)) (q (w 0x4600583130696 0x6e0f683f90ac1 0x10e2032c39d0339 0x156c2b786850aca) (w 0x1fc2ee83b705fa 0x34403280110626 0x1a4005834d0696 0xa4c12486f480cb)))))) (q (q (q (q (q (w 0x185c1ef840b05ce 0x1fc2ee857105a6 0xd2c1a680650626 0x4600580d10022) (w 0x4417d82d30011 0x2c1a580a901a2 0x1960ba81428023 0x2762f680fb06d9)) (q (w 0x135a07ac31b0015 0x13dc12d41018152 0x1d6c04f41058a42 0x92c019806b00de) (w 0x11a424b84670982 0xac0bc80928067 0xbd416380430526 0x1a32049c58b00e6))) (q (q (w 0xfa402782b50e72 0xe42024c04905f6 0x12400180470e72 0x12402284fa8093) (w 0xd1405e80930066 0x14d400880f50a06 0xce005834b0626 0x18d2024c50d033d)) (q (w 0xbd402981730e9a 0x1482049c58b00e6 0x24c0b9c4910906 0xc4c281849701f6) (w 0x36406d86208127 0x3dc07d81050a42 0x2f424884970906 0x162c0b940d98a06)))) (q (q (q (w 0x2f4019809301b2 0x14d400880f50a06 0xce005834b0626 0x24e28f821b0a4d) (w 0x7ec2ac85010a7d 0x162c2ad809300d6 0x4407a850305fa 0xd2c18983b70a6a)) (q (w 0x134c04940d98016 0xa4a07dc5570ab6 0xbd416380430e9a 0x116407d804380e6) (w 0x3d4281834501b2 0xc4c1db85350022 0xcc0b2800b0696 0x1c6c0dc804881b3))) (q (q (w 0x10a024c1670226 0x12406c40438b16 0xd2c01981650086 0x40400583130022) (w 0xb0c191400b8016 0xb4c06440118522 0x1ec36740338016 0x33c00882d7009a)) (q (w 0x4601980a90016 0x33400882d10011 0x2a008c00b0152 0x13bc00584e70d9e) (w 0xce00580cd0016 0xd02024c01d0011 0x152c14a830b017a 0x32601985030696))))) (q (q (q (q (w 0x5fc00f83fd0cb9 0x141434d83e1042e 0xa441ce866f0012 0xa3c15480c9084a) (w 0x2a41a5801d0646 0xbea00fc0330022 0x2c008801f00f6 0xcc31986c28067)) (q (w 0x2e00f80110016 0x161a008c4430959 0xd4200fc34706c2 0x2c14c8033884e) (w 0xce00580328153 0x5d403284450281 0x133c19a81468193 0x9841cf8041081e))) (q (q (w 0x33613881130cee 0x2dc20e87190825 0x51c0a0833701b6 0x10401e86a281b3) (w 0x384343404180b2 0x7741f5873f0612 0x192402586a302fa 0x60a02cc175008a)) (q (w 0x9ec13e80db0352 0x36406482750bde 0x16841cf804100b2 0x11840e283c1019a) (w 0xc331819102ea 0x2c019834f0152 0x35c019834f0a26 0x1c6c2d040338006)))) (q (q (q (w 0xb4c1cf804f009a 0x35c00586630066 0x9c422240338006 0x16c0ba814100ca) (w 0x104022801e8083 0x37c1b285790692 0xc06b800b0066 0x10622f82888067)) (q (w 0x1662b081e70ad5 0x1a12054c3bf0811 0x6cc24d80c98386 0x14fc29d855903e2) (w 0x3660ef854c819b 0x156406c816f0be5 0x99407b806681b3 0x181403480d881b7))) (q (q (w 0x12142e485590192 0x93c0c140c988d2 0x5ac1f682270512 0x33423780c90a62) (w 0x1aa2064c53f0a76 0x2c09940cd8686 0x4440a240d98cc6 0x19f41d640df8cca)) (q (w 0x11c207ac0d9073a 0xe7408640fb89d2 0x4161b280d88203 0xe7406c86d30255) (w 0x159c2dd410d884e 0x354231411181b2 0x2206ac50f059e 0xcfc2a5412b863e))))))) (q (q (q (q (q (q (w 0x1a72099c2950542 0xeb414e416b873a 0x4aa0b9c4270526 0x4ae21383550cea) (w 0x19d434186d50bfd 0x19b20cec39d084e 0x109c003831f032e 0xc4c1aa4197873a)) (q (w 0x5ce21383ad02e6 0x2402786ef0cdd 0x5cc376819d032e 0x185c1f7404f873a) (w 0xc7c2194173873a 0x13c0b980090256 0x10341ac404f833a 0x109c33a82a7057a))) (q (q (w 0x3ee07d83a48257 0x1b1c1ce804d0ca1 0x7a431e404d837a 0x5bc2cf41738d82) (w 0x67e213845a833b 0xca0d2c4290c21 0x11ac0544033800e 0x6f622f84208153)) (q (w 0x10f2016c17d0059 0x1cc1ff417d884e 0x24c28e41c580d2 0x7bc29a40938a52) (w 0x796269855683bf 0xe520f3c2d10555 0x7a6291853500d6 0x18e1cf80630d39)))) (q (q (q (w 0x148c29a833303c9 0x7fc30c41e58ab6 0x1c6c079848103ca 0x35c0b2804703ae) (w 0xbc427986a90d2a 0xc15480070562 0x79c039807b05a2 0x156c2b2801a83cb)) (q (w 0x11a416a85c909ea 0x18c1ef83e30666 0xafc17e871b0e32 0x9dc1e181470cca) (w 0x3cc1248481048a 0x35c02380690452 0x187c3a780070006 0xf403d807302ce))) (q (q (w 0x794168816503ce 0x18e15b825e8037 0x18c00d82b304bd 0x1ec03981670752) (w 0x51a00dc1e503ce 0x3cc2408277002e 0xa6c17980630566 0x35c00d81670752)) (q (w 0x1cc16880070006 0x5940f3807b007a 0x1d6a00bc2d10c4e 0x1cc0e2853900b2) (w 0xb44313401b80f6 0x16618581d2807b 0x1a439d80c508cd 0xf42a5801703ce))))) (q (q (q (q (w 0x18e0f3807b0a6a 0x14d40ef860f02e5 0xc2c19480630d8e 0xf42a5838106fe) (w 0x1cc023807b002e 0x12d200bc2d103ce 0x14d4291868500d6 0x2f40c085f108ee)) (q (w 0x11541568209042e 0xb8c17383790636 0xf7c387871d084e 0x12c07b82d1000e) (w 0x5c08f8125008a 0xc0538472807b 0x5c092804505a2 0x104a01ec03d073e))) (q (q (w 0x177c19a84c90b12 0x1c0b386e7062e 0x18ac2e28125022a 0x594001811f008a) (w 0xf4212801705a2 0x5c08f8534808f 0x3dc062849680c7 0xb4401e862b0a96)) (q (w 0x18c0238017008a 0x49402586c70a76 0x5c01ec2d1007a 0x5c3668008802f) (w 0x12e18d837c808f 0x6fa031c35d014d 0x1ee17f83e70802 0x47e13481cb08ad)))) (q (q (q (w 0x49623782030db5 0x135a0b9c39d0bc5 0x12ec23841bf8196 0x6b40d884b0838b) (w 0x11a424282510926 0x15c20b84bc83a7 0xa7c16a835b09fa 0x156c23085570376)) (q (w 0x15742138513032e 0x65e342823680af 0x65a0f2c21b0a7d 0x11a420884c1073a) (w 0x1a1432c8468832f 0x6960d2855683cf 0x1742063c0c70375 0x9d402981410446))) (q (q (w 0x7be019800880a7 0x12ac257422381a2 0x114418085788453 0x4d4079813d0272) (w 0x91408e822301da 0x59410082630052 0x17c2d782928273 0x39406e8091012e)) (q (w 0x37614081290172 0x240a580e907b5 0x4e4338424f80ba 0x90409c818284a3) (w 0x95e0b282510502 0x5a43438665049d 0x2620b4c0090046 0x50433280e50b5e)))))) (q (q (q (q (q (w 0x5a40198115028e 0x944140825700ba 0xd8c383411582ca 0x45406580b501be) (w 0xd5206fc16504a2 0x1d2c3b480ad01d6 0x2d40c1805d0966 0x25208ac0070196)) (q (w 0x162c02f82590726 0xd5409083290526 0x159c378405f8252 0x4a402f857901d6) (w 0x4ec2c5809880bf 0xe4c21d8182812b 0x2e4072809501ba 0xa04120811500be))) (q (q (w 0xa0412081150446 0x19c406f813902ca 0x34435d405f8272 0x137406ec009012b) (w 0x60c02e819b0a5e 0x17c3a082710482 0x60a02fc13902ca 0x34428540df83fa)) (q (w 0x24089805281cb 0x37c12080b701ca 0x14e02f813902ca 0x4e402982110305) (w 0x1d42029c05f03fa 0x5042ff8573073e 0x3c4044808b0af2 0x2dc18a80cb023a)))) (q (q (q (w 0xe7c06685e28117 0xd842ff80430ae6 0x3c407680890af2 0x39404580090066) (w 0x14c0c18241016e 0x17c0fe813902ca 0xce21381390ce2 0x59422f80df050d)) (q (w 0x1a4404c405384c6 0x1542bc80eb093e 0x7f4039809080bf 0xc2c008405580aa) (w 0xd542a685e70bda 0x59402a80e10c02 0xa1c14080dd00be 0x792008c16503fa))) (q (q (w 0x104c39d8559042a 0xc5420e831f00ae 0x19ac2ad8011000a 0xa04124823b00a6) (w 0xcc131818303fa 0x2742a6401182ca 0x4429a40538636 0xc5418f84ce8023)) (q (w 0x155a02ac69d0d56 0x15402bc56f0d7a 0x11c42ac84e90ba6 0x19fc199821b079a) (w 0x9940fe81d503c2 0x14c429f80f9084e 0x59401980110a6a 0x156008803304f2))))) (q (q (q (q (w 0x114c0c880030e01 0xde202fc3c10352 0x13141c185ed0582 0x14c42ac87030986) (w 0x1542ad408b8ab6 0x177c093841280ab 0x17b420b804b0636 0x99411283e50706)) (q (w 0x48c05d404b884e 0x6fc0cf80ed0b0a 0x126204ec31b0e4e 0x6fc0cf80ed0146) (w 0xad401640a3884e 0x17c0d4828d051e 0x28c001804d0322 0x2742a685ed0bce))) (q (q (w 0x91c12280290402 0x12c2ac402d82ca 0x156c0c1802d0e76 0x994019805504de) (w 0x60a016c5350022 0x12e0b28669024a 0x11bc00881e10b8d 0x12c13c802d040a)) (q (w 0x460198011005a 0xb600882410929 0xe1c209831b0a99 0x14c429f80f9090e) (w 0x88421382650a6a 0x12e0198011045e 0xa12026c30b00a5 0x59400882410096)))) (q (q (q (w 0xfcc23280568097 0x136427481ab009a 0x124423883cd0926 0x14fc2ad81810116) (w 0x3e4236802d0022 0x14c429a853f04d6 0xb619980330096 0x13c0dd86850935)) (q (w 0x17442ca81ab037e 0xa140f88213078a 0x904016826d0502 0x460b280110302) (w 0x62423a80ff0451 0x7b40d881ad030e 0xb623485c903d6 0x5fc103846f094d))) (q (q (w 0x90413a82810302 0xce008816702ca 0x7e1f7801f01b1 0x12e0bf86f30c0d) (w 0x34424080250305 0x59c06581ee804b 0x914338404d8022 0x4c1ab405382ce)) (q (w 0x13742bc845f01de 0x942fa81db00c2 0x684140405581a2 0xd4a02bc24501da) (w 0x60c03083a70e2e 0x13400480ad00ae 0x5140a5803f00aa 0xcc008816702ca)))))))) (q (q (q (q (q (q (q (w 0x1afc17482f6807f 0x50c05684ca80ab 0xd942bc833100aa 0x9140d080f10082) (w 0x134003867100fe 0x59c01f8277004a 0x1e0b280330022 0x74c03580c3095d)) (q (w 0x15629a853f0a46 0x15e402d814301ee 0x19c4240819301e2 0x16dc13280070012) (w 0x9dc012804d04e2 0xcc0088167007e 0x14c076400782ca 0x9dc012804d000e))) (q (q (w 0x440b38165007e 0x16d40b340078066 0x19435f8696807f 0x181c076802f007e) (w 0x9dc012804d00a6 0xcc008816702ca 0xc44149402f800e 0x15e407780270026)) (q (w 0xfc068802500c2 0x1c01781450296 0xcc008816702ca 0xd8c06886fc800f) (w 0xa1c13f8480804b 0x14c158835708be 0x13401f816d01de 0x19941c58363004a)))) (q (q (q (w 0x1c008816702ca 0xf7c00d8252804b 0x444034857100fe 0xb9423485c90952) (w 0x5b435085b705d6 0x9140d080f10e82 0x5940d3838d0062 0x94003801102ce)) (q (w 0x192403f401b809a 0x1a842b380258952 0x15e4176814106c6 0x14c0b3800701de) (w 0x44026801b01da 0xbac2b3840502ca 0x6c00380ef0af2 0x101a013c165009a))) (q (q (w 0x914013870908de 0xbac2b380ed0492 0x59400d80ef0af2 0x60a013c007009a) (w 0x9c012802f83fe 0x159c35082ed0282 0x91402983630af2 0x13400d80ed01de)) (q (w 0xcc008816702ca 0x15e425f401b800e 0x6c06882a305be 0x11bc1434007800e) (w 0x96101802e8037 0x53c21781970805 0x14d416a805509fa 0x914140804104ca))))) (q (q (q (q (w 0x137410b81830326 0x2d42378165004a 0x59c00380b9083a 0x9e019842b0022) (w 0x59401382770035 0x440b38033004a 0x9e10c80548037 0xb424281f70166)) (q (w 0x1ac29f842708d2 0x74a017c5350a46 0xf440c4844f01fe 0xbbc0b585590c0a) (w 0x11a42e4842b0742 0x106423a845d09e2 0x8dc0d884aa807f 0xfc2ab8685094a))) (q (q (w 0x13040fb81f308ea 0x14fc0358469005a 0x106421385350a46 0x9426e82170036) (w 0x1c05a846f02ca 0x6e019801102ce 0xa04132813d005d 0xccc00d823b047a)) (q (w 0x1c05a80b9083a 0x94237816509ba 0x10ac00881670066 0x2a422482808037) (w 0x9400d855d0492 0x440b3803302ca 0xd5c00981a68037 0x92421f822301e6)))) (q (q (q (w 0x2d40b2842306ca 0x960088167000e 0x1a5a017c0d10099 0x9c29f403f8596) (w 0x99409a803f0a6a 0x6843ae82810666 0xac414980310326 0xbc07980b906ae)) (q (w 0x1c05a800902ca 0x19c2013c01102ce 0x117c02082850342 0x3cc0088167004e) (w 0x1912013c165005e 0xd5c13b803188be 0x9c38a80130306 0x59c019816501e6))) (q (q (w 0x872009c02f0022 0x8f4105841904ce 0x14d429f802d08e2 0x94c16281dc804f) (w 0x17240f681850762 0x9dc322402d88d2 0x440b380330306 0x1a424e8556807f)) (q (w 0x1ca40c785030042 0x97408b840d0256 0x9dc017801b04c2 0x59c0c186ad03e2) (w 0x161a010c0110066 0x84199802d00d2 0x2e401f82a306b2 0xf240738579005e)))))) (q (q (q (q (q (w 0x9400d801306c6 0xc40b2828103e2 0xcc003818304ee 0x772010c01102ce) (w 0x1ac013402d859a 0xb40498535004f 0x7c40b3852f0666 0x9dc14080210012)) (q (w 0x2c401981650306 0x6c0b38007016a 0x4c2bc80250aba 0x9c29140218022) (w 0x9e30e83330a6a 0x940b3864f0aba 0x4400380b10036 0x6c0588026805b))) (q (q (w 0x1c00880250aba 0xb1c25480e2804b 0x59c034861b0012 0xc624e81a4804f) (w 0x9c01880c70e75 0x9c40f881a30332 0x1c05a80250e82 0x15e4017801b02ce)) (q (w 0xb401080110026 0x155c1da84fe8027 0x7ec29a84d307aa 0x6ea010c55b0a46) (w 0x109c0178021009e 0x1cb4008801b048a 0x159422640218026 0x156c00880210ab2)))) (q (q (q (w 0x110c24e401b8036 0x155c00480170a9a 0x21404380d90546 0x2d421383570a46) (w 0x4c074801102ce 0x1e00d802f000e 0x14ec29f874308d1 0xc7c26540118ab2)) (q (w 0x33c3094013884e 0xd9419884128037 0x2418f80ab01a6 0x5942d980450036) (w 0x6e0038427088e 0x3b41b181610d5d 0x89c142822d01e2 0x1c06781650b66))) (q (q (w 0xa02010c24102fe 0x3b4025822f0112 0x11400480a10026 0x8b414040138482) (w 0x1d4007856301da 0x904010846f0026 0x111c0b285b30036 0xbda003c007019e)) (q (w 0x11fc238400f8b16 0x91432640138676 0x10b415286c88037 0x15dc25640218006) (w 0x3443184025892e 0xb62ba854c804f 0x1392017c2550729 0x1542018c39b08f6))))) (q (q (q (q (w 0x12ac23a40338436 0xc0402883d6807f 0x1a42ce85808083 0x162022c4af0266) (w 0xbdc1bd829500d2 0xb0c17f838b0e9e 0x16142a5404b8522 0x13e1268238809b)) (q (w 0x13605e80c50099 0x67c2c585d70525 0xc3a029c57300a3 0x1c0c1e8405586be) (w 0x6cc18140578a7e 0x139429d85590732 0xaac36886c10582 0x12dc034806f01ee))) (q (q (w 0x40429d4059872a 0x164241849100b7 0x16629f854b0742 0xc6c3238017037d) (w 0x1f42a6405980b2 0x14fc2a580c500b2 0x3d438585a480bf 0x18615080d90a06)) (q (w 0xfbc03481d90a99 0xb424b4065817a 0x16402f806100ca 0x41402f40598a7e) (w 0xd9421f405980b2 0x1b9c03b800880bf 0x5c358837d062e 0xa0413182dc80c3)))) (q (q (q (w 0xac04c813f00ba 0x4dc24082808057 0x17601180910d0e 0x1960a8861d0021) (w 0x194257806b0125 0x7c4182802a80cb 0x54403080110cca 0x40402c816501ee)) (q (w 0x17413e808c8023 0xdf4004842d0172 0xa3c18b83890632 0x4425780690dce) (w 0x19e400b80c502ca 0x4602c80070a96 0x124c08081b30ab1 0xae29880f904d6))) (q (q (w 0x3140a6810100c9 0xac00880070a96 0xdd2008c05b00b2 0x15a015c1070066) (w 0x83427084e30732 0x121c27583a10292 0x156401580c5095e 0xae003854b0b46)) (q (w 0xdc42ae838500a9 0xb04022854d06de 0x136421280410cba 0x1b4037839d0922) (w 0x4bc2db80c5095e 0x16dc015802d095e 0x152c062867908da 0x70c0088059000e))))))) (q (q (q (q (q (q (w 0x86c2ad40118a7e 0x7d4258402b8ab2 0x14ec015403383f2 0x7c40e482368057) (w 0x1642020c3bb0316 0x119a022c24d0066 0x3dc02680558456 0x151c1da805e80b3)) (q (w 0x11f41cd823d074a 0x6b40fc84e50466 0x12743688427049a 0x54c0618549094a) (w 0x15ec23884e90976 0x16e08380110a9e 0x119c11c806f0089 0x15ec1ba854f00b6))) (q (q (w 0x11c425d81070206 0x16400884690b92 0x14c2a540458796 0x55c25b80bd00d2) (w 0x134c2918045092e 0x124424185570ab6 0x11619980110056 0x5440c5804f0949)) (q (w 0x13e003854b018a 0x1b401883390c29 0x13c257806900de 0x13a40f38685041a) (w 0xf2c2ab84710976 0x152c06280110056 0xda029c045000e 0x6542584037839a)))) (q (q (q (w 0x8dc24d8031035a 0x1bc0368033041a 0x12ec27481e70d0a 0x156c0168471095e) (w 0xac1e580530aae 0x1c2a580c50022 0xfc2015c333008a 0x7c402585c70972)) (q (w 0x1cd41dd85230476 0x12ec2e4806b0d0a 0x11c423484670a96 0x11bc1cf8559014e) (w 0x14c400885570056 0x3dc016804d01f2 0x3dc016804d00aa 0xf1c21a8280805b))) (q (q (w 0x98c0bc82730822 0x99429181f1084e 0x73c1dd854b0412 0x2f4062814900ce) (w 0x11a424b84830b92 0xac1cf85590922 0xce01680110aae 0x152c291806900a1)) (q (w 0x31403d81cf02ae 0x124424b8483017a 0xac237802d0066 0xabc01182a8805b) (w 0xc1c13982f9012e 0x1c0b28525040a 0x5ec01b81d28067 0xc4105819509c2))))) (q (q (q (q (w 0x62c0608239046e 0x1a4037806d0066 0x12bc25d84e90b92 0x152c062847108d2) (w 0x9942494031800e 0x17240d9804f0082 0x156423884690976 0x1c2a580c502ca)) (q (w 0x71402740338aae 0xde008802d0aae 0xdc257806b0061 0x152c06280330796) (w 0xac008802d000e 0x1bc04f40118666 0x14fa015c0350316 0x11e40db40118022))) (q (q (w 0x129424e803b038e 0xb605f80c302a6 0x13040aa802b02b1 0x4244402b8b1e) (w 0x1a3c29a400180e2 0x14d2018c01101ee 0x12430a40338022 0xcc3258079086e)) (q (w 0x8040c14035802e 0x8dc11d86e50dc2 0x4b428385570316 0x19e4230872d0e8a) (w 0x2f401a84690982 0xcc347864b014a 0x2943018692806b 0xa542638556806f)))) (q (q (q (w 0x13a42f18397006e 0x192c052800b08e2 0xd422f80330d1e 0x29401a845f02e6) (w 0xcc325868f0016 0xe640e5868a806b 0x61c01c830307a6 0x16a424d800d0002)) (q (w 0x9940b8804103e2 0x524033820b041a 0x192c05e853f0366 0x13042e480110066) (w 0x121c2758469090a 0xd42ac80310102 0x178c1cb80568003 0x192c03c800b0b36))) (q (q (w 0x422f846f0a6a 0x13ac00880350ab2 0x10dc0ae4001890e 0x167c004400b8236) (w 0x1332005c0170016 0x3629f80c90c3a 0xcc00585590cf2 0xc600084690b92)) (q (w 0x167c08581090011 0xc3410583b8806b 0x128c26d82d90026 0x3f41b784ad023e) (w 0x1a1401a85ed0a62 0x14fc2a685570aba 0x19e420f84270a96 0x124426c83cb08c2)))))) (q (q (q (q (q (w 0xb542848469090a 0x1562009c0330062 0x3623485c9001a 0x7c40af80db050d) (w 0x1724302849b00d2 0x742018c1b308d2 0xef42d482690106 0x156c30e81b30c52)) (q (w 0x324291855d0e06 0x11a42e4845d0a7e 0x13ac16a850909ea 0x341d08559090e) (w 0xde00080330026 0xfdc0c283b50515 0x15c30e8031072e 0x14fc06487030ab6))) (q (q (w 0x4c2ac800d006e 0x13ac16a84f50066 0xf4a006c001090e 0x6cc2d483f90862) (w 0x2c38185590c3a 0x4429a853f0ab6 0xb5427a84690b92 0x11bc000848709d6)) (q (w 0xd42984001801a 0x14d429f854d052e 0x44006845f0002 0x16dc005873a8003) (w 0x600080110e22 0x183a005c16f0a69 0x3600c857f062e 0x6008800b0001)))) (q (q (q (w 0x152a005c2090829 0x62c07d4011800e 0x35432b80468027 0x92c0004019859e) (w 0xce39980008063 0x201ac2130001 0x16ac000403784da 0xee09180008073)) (q (w 0x2020c1170001 0x9c400040458226 0x1260878000808f 0x2025c2610001) (w 0x6e4000404d842a 0x14608c8000809f 0x2029c5d10001 0x1a9400040558cee))) (q (q (w 0x16636f800080af 0x202dc7130001 0xf74000405d815e 0x1863a0800080bf) (w 0x2032c1770001 0xb2400040678aaa 0x1be2dc800080db 0x2038c4d10001)) (q (w 0x1db400040758e36 0x1ee330800080f3 0x203ec35d0001 0xf14000407f8746) (w 0x20e39080008103 0x2042c2430001 0x16540004087837a 0x22e1d780008113))))) (q (w 0x2046c5cd0001 0x14bc0004091863a 0xb6018802c8003 0x22015c0310055) (w 0xc618d806302fa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11611119755),(3,1761313),(5,135255098540083),(6,132506923532507),(7,116561789722766),(8,704545),(9,67077189460066),(11,1794187),(12,131957167767771),(13,17181253777),(15,15503909006),(16,8634116677866492117127),(18,4990007617579546432791279153963034),(19,135254360342663),(21,1950115265647992854),(22,4501482992172561293335),(23,3209985691297463394318),(24,1117016967100424330),(25,14698234013),(26,1482931),(27,1548469),(28,12013617286),(29,14698111123),(30,14698111115),(31,1918659564041710788618),(32,14698127515),(33,954871983392301195),(34,10537361547),(35,1548445),(36,10537361555),(37,12617859226),(38,1466515),(39,11611234443),(40,10738720915),(41,12617924747),(42,129205234016395),(43,14698496147),(44,12617728147),(45,11611226266),(46,135256306696339),(47,14765744275),(48,12349472925),(50,101166882201745),(51,101166680899729),(54,140749099499665),(55,10537361542),(56,128653196345478),(58,11409793178),(60,17181253789),(61,11946664090),(62,15168364691),(63,1482906),(64,1482922),(65,14698299549),(66,16711590048),(67,141303889019027),(68,128655478374572),(69,6936439660070677168142),(70,10738720907),(71,1771058585456223633425),(72,120410953302163),(74,141301673762951),(77,1243039680132702229),(108,15503917271),(134,15772475607),(171,1288047087694594062),(173,1288046537603203086),(177,1153024870713745568),(179,86871888756769),(189,222104838832168),(198,135805861191885),(206,1302663),(223,14429642890),(224,1053968771004596395),(225,1974503),(235,986400482137440410),(239,8855473070165962973216),(241,8855504637145870639246),(243,126452024885270),(244,1288116364510945312),(263,10603339791),(271,455616342022563347078038306952),(274,549501284127572028),(291,136900540366993),(305,12617851025),(321,549502933797789788),(349,249),(365,9150693067578400022706),(407,995412626375884936),(436,2040049),(458,1288077324331507726),(469,1035914782559625239),(487,1878063174201917514),(502,132502762291357),(506,62129588469840),(534,127007552839815),(549,77682044050771621692358801),(553,15436406927),(558,3473530),(561,129207314808967),(563,549456748805799950),(564,3539066),(576,1515692),(577,3514655),(579,3407994),(581,3318037),(582,3416349),(584,3506298),(592,9076816017642015309970),(595,17181352093),(598,549489738181656602),(602,1844845561200970481678),(608,3547447),(617,549501283858636817),(623,129208187412678),(636,10551947485558857785373),(641,15705260155),(649,2015473),(693,1360149212691685393),(695,136354877808745),(697,129206374768782),(700,14564384972),(703,129207382008018),(704,74962477695182193261347014),(709,14228791441),(722,9150666053678626570438),(734,3481903),(740,3547439),(755,119857236664347),(758,14631010397),(765,7932847631706153353351),(778,129207314727054),(782,16107307057),(785,170431214977074),(797,6789163015433138372753),(803,127008023134358),(804,13959913611),(810,1108003719927644295),(815,1396163716999168031),(833,1108012517093924999),(834,1884199),(844,13960044683),(846,1117027962686177458),(858,127008022683795),(861,1157543311801720967),(869,128654740119690),(878,140750106304672),(891,6383294111765278867592),(896,435806883542358030672054009992),(902,131957167808651),(913,8855495621703097540762),(925,1917051),(926,1785979),(944,114362498031755),(945,71333560125763489681776779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573315,get4 s2573315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x17a031c05b0305 0x18ea02fc32105b6 0x55a049c24502f2 0x12442418467005a) (w 0x11742de81ea805b 0x6d40c3803e812f 0x25c0f68467035e 0x17ea01fc45d0b7a)) (q (w 0x1aec011801b031e 0x27603681828133 0x20c019804702c5 0x8603b8020813f) (w 0x11a2048c2cf0121 0xe7400c402b8056 0x28618d86548033 0x137c2d282b505f1))) (q (q (w 0x128401c82a50d06 0xe7400c870d010e 0x118415d81c3021a 0x2840044019884a) (w 0x109c00b82cf0122 0x246027805a810f 0x28601a80370111 0xae2ab80c50055)) (q (w 0x2840c140a38e7a 0x2860bc801b00da 0xf4052c07f0305 0x24c023821e814f) (w 0x29c24082630052 0x2401e807f0122 0x162014c17901ae 0xf0201ec04d00be)))) (q (q (q (w 0x540d480f30572 0x194380401588a6 0x12040c18201002a 0xe0bc80030046) (w 0xeaa00ac03d0051 0xdc36e403d8c46 0x82401e8234806f 0x604033869d0476)) (q (w 0x5d404f403d82f2 0x91c042809c809b 0x60a02cc17908da 0x5e400d806d006e) (w 0x28201bc46f0037 0x6fc323405f88da 0x21c02f8031073e 0xa2018c0170636))) (q (q (w 0x121a00ac0150076 0xe5c2ad873b079e 0xbec18282c10b02 0x54152842d00ee) (w 0xaec21280190ab2 0xcbc2bf40158062 0x162c30a8317003a 0x24231802300ee)) (q (w 0x5c0bc82cf00ae 0x1c401d8008803b 0x70404080028053 0xa400d845f007a) (w 0x741cf854b002e 0xaec00a84690982 0xe00e873b0062 0x10c00486b500e1))))) (q (q (q (q (w 0x5e406c82a106c2 0x13e42a640158032 0x120c2a585310a6a 0x8400a801d8922) (w 0x5600180190a06 0x1d4038804f0305 0x11c131806f00fe 0xc00c8021002a)) (q (w 0x1a42b98578802b 0x15342f3802d004a 0xf2c29a85570e7a 0xc2f68427002a) (w 0xf04240844a804b 0xa6402d804b00c6 0x1a643b086490102 0xb604a819100b2))) (q (q (w 0xb417e856f07e9 0x15641cf807d0012 0x5400d8095004a 0x1ea012c55b00b2) (w 0xb601c80090092 0x109c2308055012a 0x40524031808e 0x1dc04c4001808a)) (q (w 0x1f4000800901a2 0x11c1318031073e 0x14d2012c015004a 0x942a580318146) (w 0x1d8a00ac003002a 0xd40c181fd009e 0x24039805303c6 0x99420b826300ba)))) (q (q (q (w 0x156428182250506 0x9622f81790032 0x79c18583970015 0x179c06284ad0026) (w 0x155c39e854d0ade 0x2e2f680110a6a 0x2c00c80210049 0x6c2ad85ed08be)) (q (w 0x2e0018059002a 0xf64118841b001d 0x20405b84a10112 0x117c0c18481006a) (w 0x8c03b801b0dee 0x98c000802d000a 0x54003800b008e 0xa2000c1790006))) (q (q (w 0x109c18d8087004e 0x120c0f44003802e 0x400c873b0922 0x152c0ef80030a96) (w 0xa0a001c0010006 0x18742ae803f0832 0x156c00f80690a6a 0x156415d85ed0002)) (q (w 0x7400180190a06 0x1600180190a06 0x7ec342820f03d9 0x1cf423485230b92) (w 0xc00080078ab6 0x197c29a4005800a 0x11a403084c10476 0x1c8a005c73b0d96)))))) (q (q (q (q (w 0x3dc03a400f859e 0x120c0d581570027 0x1874248806b012e 0x6428185350a46) (w 0x1600180050002 0x156a001c0030e79 0x14d4291855709a6 0xe00080050006)) (q (w 0xcc00b800b0021 0xc0b380830412 0x20c020800f0002 0x16000800302ce) (w 0x15ac0ad81ab0025 0x148c2ad80c500d6 0x11a424185c90a6a 0x4400c85030922))) (q (q (w 0x14001800102ce 0x60008005000e 0xe1c1800d0e75 0x4c425a848b0135) (w 0x3dc192817b091a 0x8fc0f9848f04ca 0x22c0eb838f047a 0x34017808f072a)) (q (w 0x31403582cf031a 0x1a142ae85310006 0x14d429185570e76 0x109c2a583690386) (w 0x13401b81670a26 0x14d2001c00108de 0xdc0b380030056 0x152c0e1846f009a)))) (q (q (w 0xe0008513084e 0xfb425380790305 0xc2002c46f02ea 0x144c213854b0386) (w 0x140b380030002 0x22000c001006e 0x5bc0ce8051011a 0x2)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h23 h48 h55 h57 h59 h76 h91 h95 h96 h97 h103 h111 h112 h119 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u121 := (R (R (R Z4138 u48 48) u57 57) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u31 := (R u63 (R u27 (R u23 Z1571 23) 27) 63)
  have good : Claims4 f s2573315 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1225 96),(R Z2906 u119 119),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z353,(R u96 (R Z1653 u95 95) 96),Z3335,Z353⟩,⟨Z631,(R u103 Z2041 103),Z3861,Z631⟩,⟨(R u82 Z910 82),(R (R Z2328 u111 111) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩⟩,⟨⟨Z139,(R u82 Z1319 82),(R u127 Z3049 127),Z139⟩,⟨(R u65 Z437 65),(R u103 Z1789 103),Z3517,(R u65 Z437 65)⟩,⟨Z660,(R u121 Z2109 121),Z3908,Z660⟩,⟨(R u82 Z1008 82),Z2594,(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 (R u76 Z1432 76) 96),(R u63 (R u62 Z3126 62) 63),(R u65 Z226 65)⟩,⟨(R u27 Z528 27),Z1852,Z3579,(R u27 Z528 27)⟩,⟨Z718,(R Z2196 u59 59),Z4059,Z718⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z2694 u114 114),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨Z293,(R (R Z1497 u95 95) u125 125),(R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127),Z293⟩,⟨(R u76 Z599 76),(R u98 Z1937 98),Z3771,(R u76 Z599 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R u76 Z2253 76),Z4154,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,(R Z2910 u119 119),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z385,(R u96 (R Z1657 u95 95) 96),Z3384,Z385⟩,⟨Z645,(R Z2063 u112 112),Z3873,Z645⟩,⟨(R u27 (R u23 Z934 23) 27),Z2362,(R u27 (R u23 Z934 23) 27),(R u27 (R u23 Z934 23) 27)⟩⟩,⟨⟨(R u76 Z184 76),(R u82 Z1328 82),(R u127 Z3061 127),(R u76 Z184 76)⟩,⟨(R u65 Z447 65),(R Z1796 u97 97),Z3538,(R u65 Z447 65)⟩,⟨Z667,(R u98 Z2148 98),Z3914,Z667⟩,⟨Z1021,(R (R Z2620 u55 55) u59 59),Z1021,Z1021⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u76 Z1439 76) 96),(R u63 Z3139 63),(R u65 Z233 65)⟩,⟨(R u76 Z539 76),Z1886,Z3613,(R u76 Z539 76)⟩,⟨Z722,Z2206,Z4114,Z722⟩,⟨(R u18 Z1081 18),(R Z2699 u114 114),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z300,(R u62 Z1509 62),(R u63 Z3269 63),Z300⟩,⟨(R u76 Z607 76),(R u98 Z1944 98),Z3787,(R u76 Z607 76)⟩,⟨(R u76 Z804 76),(R u76 Z2269 76),(R u76 Z804 76),(R u76 Z804 76)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2783,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1267,(R (R u121 Z2960 121) u125 125),(R u65 Z116 65)⟩,⟨Z400,(R u98 Z1739 98),Z3463,Z400⟩,⟨Z651,Z2091,Z3881,Z651⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R u63 Z2394 63),(R (R (R Z969 u81 81) u87 87) u91 91),(R (R (R Z969 u81 81) u87 87) u91 91)⟩⟩,⟨⟨(R Z190 u66 66),Z1337,(R Z3096 u59 59),(R Z190 u66 66)⟩,⟨Z459,(R u98 Z1829 98),Z3543,Z459⟩,⟨Z694,(R u98 Z2157 98),(R (R Z3952 u48 48) u112 112),Z694⟩,⟨(R u23 Z1037 23),(R Z2645 u119 119),(R u23 Z1037 23),(R u23 Z1037 23)⟩⟩,⟨⟨Z244,(R Z1470 u31 31),(R u62 Z3198 62),Z244⟩,⟨(R u76 Z547 76),(R u103 Z1893 103),Z3641,(R u76 Z547 76)⟩,⟨Z726,(R Z2217 u111 111),Z4128,Z726⟩,⟨Z1100,(R Z2722 u55 55),Z1100,Z1100⟩⟩,⟨⟨(R Z322 u39 39),(R u96 Z1529 96),Z3317,(R Z322 u39 39)⟩,⟨(R u76 Z614 76),(R u103 Z1991 103),Z3806,(R u76 Z614 76)⟩,⟨(R u96 Z811 96),Z2302,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1182,(R (R Z2804 u114 114) u126 126),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1290 18),(R u62 Z2978 62),(R u65 Z127 65)⟩,⟨Z405,(R u103 Z1777 103),Z3488,Z405⟩,⟨Z656,Z2097,Z3885,Z656⟩,⟨(R u82 Z997 82),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u57 57),(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R u27 Z1367 27) u31 31) u59 59),Z3118,(R u1 Z207 1)⟩,⟨(R u76 Z498 76),(R u98 Z1839 98),Z3572,(R u76 Z498 76)⟩,⟨Z714,Z2170,Z3976,Z714⟩,⟨Z1057,Z2655,Z1057,Z1057⟩⟩,⟨⟨Z281,Z1481,(R u63 Z3235 63),Z281⟩,⟨(R u76 Z592 76),(R u34 Z1911 34),Z3739,(R u76 Z592 76)⟩,⟨(R Z749 u31 31),(R Z2222 u111 111),(R (R Z4136 u48 48) u112 112),(R Z749 u31 31)⟩,⟨(R u82 Z1113 82),Z2745,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u103 Z335 103),(R Z1551 u126 126),Z3325,(R u103 Z335 103)⟩,⟨Z621,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3830,Z621⟩,⟨(R u96 (R u76 Z820 76) 96),(R (R Z2323 u111 111) u125 125),(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨(R u23 Z1189 23),(R Z2883 u55 55),(R u23 Z1189 23),(R u23 Z1189 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1226 96),(R Z2907 u119 119),(R u65 Z24 65)⟩,⟨Z357,(R u96 (R Z1654 u95 95) 96),Z3337,Z357⟩,⟨Z632,(R u103 Z2043 103),Z3862,Z632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2329,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u76 Z172 76),(R u82 Z1322 82),(R u127 Z3050 127),(R u76 Z172 76)⟩,⟨(R u65 Z440 65),(R u103 Z1790 103),Z3524,(R u65 Z440 65)⟩,⟨Z663,(R Z2112 u97 97),(R (R Z3909 u48 48) u112 112),Z663⟩,⟨(R u82 Z1009 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1433 96),(R u63 (R u62 Z3127 62) 63),(R u65 Z227 65)⟩,⟨(R u27 Z529 27),(R u103 Z1880 103),Z3589,(R u27 Z529 27)⟩,⟨Z719,Z2198,Z4060,Z719⟩,⟨(R (R Z1075 u81 81) u87 87),(R Z2695 u114 114),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1499 u95 95) u125 125),Z3264,(R Z295 u66 66)⟩,⟨(R u76 Z604 76),(R u98 Z1938 98),Z3773,(R u76 Z604 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R u76 Z2258 76),Z4158,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2753,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z88,(R u27 Z1236 27),(R u121 Z2946 121),Z88⟩,⟨Z391,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3418,Z391⟩,⟨Z646,Z2064,Z3874,Z646⟩,⟨(R u27 (R u23 Z935 23) 27),Z2364,(R u27 (R u23 Z935 23) 27),(R u27 (R u23 Z935 23) 27)⟩⟩,⟨⟨(R u76 Z185 76),(R u82 Z1329 82),Z3071,(R u76 Z185 76)⟩,⟨(R u65 Z449 65),(R u98 Z1826 98),Z3539,(R u65 Z449 65)⟩,⟨Z668,(R u98 Z2151 98),Z3940,Z668⟩,⟨Z1023,Z2634,Z1023,Z1023⟩⟩,⟨⟨(R u65 Z237 65),Z1447,(R u63 Z3140 63),(R u65 Z237 65)⟩,⟨(R u76 Z542 76),Z1887,Z3620,(R u76 Z542 76)⟩,⟨Z723,Z2211,(R (R Z4115 u48 48) u112 112),Z723⟩,⟨(R u18 Z1083 18),Z2700,(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u23 Z308 23),(R u62 Z1510 62),(R u127 Z3295 127),(R u23 Z308 23)⟩,⟨(R u76 Z611 76),(R u98 Z1948 98),Z3789,(R u76 Z611 76)⟩,⟨(R u96 Z806 96),Z2297,(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2789,(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u121 Z1268 121),(R (R u121 Z2961 121) u125 125),(R u65 Z118 65)⟩,⟨Z401,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3464,Z401⟩,⟨Z652,(R u121 Z2093 121),Z3882,Z652⟩,⟨Z970,(R u63 Z2398 63),Z970,Z970⟩⟩,⟨⟨Z194,(R (R (R u27 Z1363 27) u31 31) u59 59),Z3109,Z194⟩,⟨(R (R Z483 u2 2) u12 12),(R u98 Z1836 98),Z3559,(R (R Z483 u2 2) u12 12)⟩,⟨Z699,(R u98 Z2158 98),Z3965,Z699⟩,⟨(R u23 Z1038 23),(R Z2646 u119 119),(R u23 Z1038 23),(R u23 Z1038 23)⟩⟩,⟨⟨Z275,(R Z1471 u31 31),(R u62 Z3199 62),Z275⟩,⟨Z551,(R u103 Z1894 103),Z3719,Z551⟩,⟨Z735,(R Z2218 u111 111),Z4129,Z735⟩,⟨(R u82 Z1103 82),(R Z2724 u55 55),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u103 Z330 103),Z1532,Z3318,(R u103 Z330 103)⟩,⟨(R u76 Z616 76),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3823,(R u76 Z616 76)⟩,⟨(R u76 Z814 76),Z2307,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨(R u23 Z1185 23),(R (R Z2805 u114 114) u126 126),(R u23 Z1185 23),(R u23 Z1185 23)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1297 18),(R u121 Z3001 121),(R u65 Z128 65)⟩,⟨(R u1 Z414 1),(R u103 Z1778 103),Z3493,(R u1 Z414 1)⟩,⟨Z657,(R u121 Z2102 121),Z3886,Z657⟩,⟨(R u82 Z998 82),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u57 57),(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,Z3120,(R u1 Z211 1)⟩,⟨(R Z510 u66 66),(R u98 Z1840 98),Z3575,(R Z510 u66 66)⟩,⟨Z715,Z2179,Z3977,Z715⟩,⟨Z1058,Z2656,Z1058,Z1058⟩⟩,⟨⟨Z282,Z1490,(R u63 Z3239 63),Z282⟩,⟨(R u76 Z593 76),(R u34 Z1917 34),Z3756,(R u76 Z593 76)⟩,⟨(R Z750 u31 31),Z2223,(R (R Z4137 u48 48) u112 112),(R Z750 u31 31)⟩,⟨(R u82 Z1114 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u103 Z341 103),(R u96 Z1645 96),Z3327,(R u103 Z341 103)⟩,⟨Z622,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3832,Z622⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2324 u111 111),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u23 Z1192 23),(R Z2884 u55 55),(R u23 Z1192 23),(R u23 Z1192 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1228 96),(R Z2908 u119 119),(R u65 Z25 65)⟩,⟨Z362,(R u96 (R Z1655 u95 95) 96),Z3339,Z362⟩,⟨Z633,(R u103 Z2044 103),Z3866,Z633⟩,⟨Z917,(R u62 Z2337 62),Z917,Z917⟩⟩,⟨⟨(R u76 Z175 76),(R u82 Z1323 82),(R u127 (R u121 Z3055 121) 127),(R u76 Z175 76)⟩,⟨(R u65 Z443 65),(R u103 Z1791 103),Z3531,(R u65 Z443 65)⟩,⟨Z664,Z2117,Z3912,Z664⟩,⟨(R u82 Z1011 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u76 Z1437 76) 96),(R u63 (R u62 Z3128 62) 63),(R u65 Z231 65)⟩,⟨(R u27 Z531 27),(R u103 Z1881 103),Z3594,(R u27 Z531 27)⟩,⟨Z720,Z2200,Z4061,Z720⟩,⟨Z1076,(R Z2696 u114 114),Z1076,Z1076⟩⟩,⟨⟨(R Z296 u66 66),Z1500,(R u63 (R u62 Z3265 62) 63),(R Z296 u66 66)⟩,⟨(R u76 Z605 76),(R u98 Z1942 98),Z3774,(R u76 Z605 76)⟩,⟨Z777,(R u76 Z2259 76),Z777,Z777⟩,⟨Z1126,(R u62 Z2755 62),Z1126,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u27 Z1247 27),(R u121 Z2958 121),(R u1 Z100 1)⟩,⟨Z395,(R u98 Z1735 98),Z3452,Z395⟩,⟨Z647,Z2065,Z3875,Z647⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R (R Z2376 u112 112) u126 126),(R (R (R Z964 u81 81) u87 87) u91 91),(R (R (R Z964 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z186,(R u82 Z1331 82),(R Z3092 u59 59),Z186⟩,⟨(R u65 Z450 65),(R u98 Z1827 98),Z3540,(R u65 Z450 65)⟩,⟨Z669,(R u98 Z2152 98),Z3945,Z669⟩,⟨(R u23 Z1025 23),(R Z2641 u119 119),(R u23 Z1025 23),(R u23 Z1025 23)⟩⟩,⟨⟨(R u65 Z238 65),Z1464,(R u62 Z3182 62),(R u65 Z238 65)⟩,⟨(R u76 Z543 76),Z1888,Z3632,(R u76 Z543 76)⟩,⟨Z724,Z2212,(R (R Z4124 u48 48) u112 112),Z724⟩,⟨(R u18 Z1087 18),Z2707,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u23 Z314 23),(R u96 Z1527 96),(R u127 (R u96 Z3297 96) 127),(R u23 Z314 23)⟩,⟨(R u76 Z612 76),(R u98 Z1949 98),Z3792,(R u76 Z612 76)⟩,⟨(R u76 Z808 76),Z2299,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2800 u114 114) u126 126),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u121 Z1280 121),(R (R u121 Z2964 121) u125 125),(R u65 Z125 65)⟩,⟨Z403,Z1746,Z3465,Z403⟩,⟨Z653,Z2094,Z3883,Z653⟩,⟨(R u18 Z972 18),(R u63 Z2401 63),(R u18 Z972 18),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R u27 Z1364 27) u31 31) u59 59),Z3112,(R u1 Z205 1)⟩,⟨(R u76 Z486 76),(R u98 Z1837 98),Z3560,(R u76 Z486 76)⟩,⟨Z703,(R u98 Z2160 98),(R (R Z3972 u48 48) u112 112),Z703⟩,⟨(R u23 Z1039 23),Z2647,(R u23 Z1039 23),(R u23 Z1039 23)⟩⟩,⟨⟨Z276,(R Z1473 u31 31),(R u62 Z3200 62),Z276⟩,⟨Z556,Z1898,Z3722,Z556⟩,⟨(R Z747 u31 31),(R Z2219 u111 111),Z4131,(R Z747 u31 31)⟩,⟨(R u82 Z1107 82),(R Z2726 u55 55),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z331,(R u96 Z1538 96),Z3319,Z331⟩,⟨(R u76 Z617 76),(R (R u103 Z2006 103) u111 111),Z3826,(R u76 Z617 76)⟩,⟨(R u96 (R u76 Z815 76) 96),Z2309,(R u96 (R u76 Z815 76) 96),(R u96 (R u76 Z815 76) 96)⟩,⟨(R u23 Z1186 23),(R Z2880 u55 55),(R u23 Z1186 23),(R u23 Z1186 23)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1311,(R (R Z3017 u114 114) u126 126),(R u65 Z129 65)⟩,⟨(R u1 Z420 1),Z1780,Z3495,(R u1 Z420 1)⟩,⟨Z658,Z2103,Z3897,Z658⟩,⟨(R u82 Z1000 82),(R u121 Z2525 121),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u27 Z1398 27),Z3121,(R u65 Z221 65)⟩,⟨Z512,(R u98 Z1841 98),Z3577,Z512⟩,⟨Z716,(R Z2193 u59 59),Z4055,Z716⟩,⟨Z1069,Z2665,Z1069,Z1069⟩⟩,⟨⟨Z287,(R (R Z1495 u95 95) u125 125),(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63),Z287⟩,⟨(R u76 Z594 76),(R u98 Z1932 98),Z3763,(R u76 Z594 76)⟩,⟨(R (R Z773 u95 95) u111 111),Z2226,(R (R Z4139 u48 48) u112 112),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u103 Z344 103),(R u96 Z1647 96),Z3328,(R u103 Z344 103)⟩,⟨Z628,Z2011,Z3858,Z628⟩,⟨(R u82 Z906 82),(R (R Z2325 u111 111) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 Z1222 96),Z2897,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1231 u87 87),(R Z2909 u119 119),(R u65 Z28 65)⟩,⟨Z373,(R u96 (R Z1656 u95 95) 96),Z3341,Z373⟩,⟨Z634,(R u103 Z2047 103),Z3868,Z634⟩,⟨(R u27 (R u23 Z922 23) 27),(R u62 Z2339 62),(R u27 (R u23 Z922 23) 27),(R u27 (R u23 Z922 23) 27)⟩⟩,⟨⟨(R u76 Z176 76),(R u82 Z1325 82),(R u127 (R u121 Z3056 121) 127),(R u76 Z176 76)⟩,⟨(R u65 Z446 65),Z1792,Z3536,(R u65 Z446 65)⟩,⟨Z665,(R u98 Z2145 98),Z3913,Z665⟩,⟨(R u82 Z1012 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1438 96),(R u63 Z3138 63),(R u65 Z232 65)⟩,⟨(R u27 Z532 27),(R u103 Z1882 103),Z3596,(R u27 Z532 27)⟩,⟨Z721,Z2205,Z4063,Z721⟩,⟨(R u18 Z1077 18),(R Z2697 u114 114),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u62 Z1507 62),(R u63 (R u62 Z3266 62) 63),(R Z298 u66 66)⟩,⟨(R u76 Z606 76),(R u98 Z1943 98),Z3784,(R u76 Z606 76)⟩,⟨Z779,(R u76 Z2265 76),Z779,Z779⟩,⟨(R u23 Z1130 23),Z2782,(R u23 Z1130 23),(R u23 Z1130 23)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1260 u17 17) u57 57),(R (R u121 Z2959 121) u125 125),(R u65 Z115 65)⟩,⟨Z399,(R u98 Z1736 98),Z3462,Z399⟩,⟨Z650,Z2077,Z3880,Z650⟩,⟨(R (R (R Z965 u81 81) u87 87) u91 91),(R (R Z2381 u112 112) u126 126),(R (R (R Z965 u81 81) u87 87) u91 91),(R (R (R Z965 u81 81) u87 87) u91 91)⟩⟩,⟨⟨(R u76 Z187 76),(R u82 Z1332 82),(R Z3093 u59 59),(R u76 Z187 76)⟩,⟨(R u65 Z452 65),(R u98 Z1828 98),Z3542,(R u65 Z452 65)⟩,⟨Z670,(R u98 Z2154 98),Z3951,Z670⟩,⟨(R u23 Z1027 23),(R Z2642 u119 119),(R u23 Z1027 23),(R u23 Z1027 23)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1469 u31 31),(R u62 Z3195 62),(R u65 Z239 65)⟩,⟨(R u76 Z545 76),(R u103 Z1892 103),Z3639,(R u76 Z545 76)⟩,⟨Z725,Z2216,Z4127,Z725⟩,⟨(R u18 Z1094 18),(R Z2721 u55 55),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u23 Z317 23),(R u96 Z1528 96),(R u127 (R u96 Z3299 96) 127),(R u23 Z317 23)⟩,⟨(R u76 Z613 76),(R u98 Z1950 98),Z3803,(R u76 Z613 76)⟩,⟨(R u96 (R u76 Z809 76) 96),Z2300,(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2801 u114 114) u126 126),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1282 u81 81) u91 91),Z2965,(R u65 Z126 65)⟩,⟨Z404,Z1766,Z3467,Z404⟩,⟨Z654,(R u121 Z2096 121),Z3884,Z654⟩,⟨(R u18 Z985 18),Z2488,(R u18 Z985 18),(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u27 Z1366 27) u31 31) u59 59),Z3114,(R u1 Z206 1)⟩,⟨(R u76 Z497 76),(R u98 Z1838 98),Z3566,(R u76 Z497 76)⟩,⟨Z705,(R u98 Z2161 98),Z3975,Z705⟩,⟨(R Z1048 u17 17),Z2652,(R Z1048 u17 17),(R Z1048 u17 17)⟩⟩,⟨⟨Z277,Z1479,(R u62 Z3201 62),Z277⟩,⟨(R Z564 u91 91),(R Z1903 u97 97),Z3735,(R Z564 u91 91)⟩,⟨(R Z748 u31 31),(R Z2221 u111 111),(R (R Z4135 u48 48) u112 112),(R Z748 u31 31)⟩,⟨(R u82 Z1109 82),Z2732,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u103 Z333 103),(R u96 Z1540 96),Z3324,(R u103 Z333 103)⟩,⟨Z618,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3829,Z618⟩,⟨(R u96 Z817 96),Z2320,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u23 Z1188 23),(R Z2881 u55 55),(R u23 Z1188 23),(R u23 Z1188 23)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1316 82),(R u127 (R u121 Z3045 121) 127),(R u65 Z130 65)⟩,⟨(R u1 Z423 1),Z1781,Z3496,(R u1 Z423 1)⟩,⟨Z659,(R u121 Z2106 121),Z3902,Z659⟩,⟨(R u82 Z1007 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u27 Z1403 27),Z3122,(R u65 Z225 65)⟩,⟨(R u27 Z524 27),Z1850,Z3578,(R u27 Z524 27)⟩,⟨Z717,(R Z2195 u59 59),(R (R Z4056 u48 48) u112 112),Z717⟩,⟨(R (R Z1070 u81 81) u87 87),Z2691,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨Z288,(R (R Z1496 u95 95) u125 125),(R u127 Z3249 127),Z288⟩,⟨(R u76 Z595 76),(R u98 Z1936 98),Z3765,(R u76 Z595 76)⟩,⟨(R (R Z774 u95 95) u111 111),Z2231,Z4153,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z347 u87 87),(R u96 Z1649 96),Z3333,(R Z347 u87 87)⟩,⟨Z630,(R u103 Z2040 103),Z3860,Z630⟩,⟨(R u82 Z907 82),(R (R Z2326 u111 111) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u96 Z1223 96),Z2902,(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
