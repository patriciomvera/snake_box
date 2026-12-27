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
private def s2573315 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9664692240) (lf 155655) (lf 155655)) (lf 434221) (lf 14698504331) (lf 13577380161132188991568)) (node (node (lf 112710479126669) (lf 16107044918) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 1089990970819895442) (lf 8389615707)) (node (node (lf 954862087519248530) (lf 16107143280) (lf 954862087519248530) (lf 954862087519248530)) (lf 9002857885867424759956) (lf 121510733439179) (lf 3522847)) (node (lf 120409073868939) (lf 17248428193) (lf 135805190037703) (lf 3318163))) (node (node (node (lf 4764917767) (lf 10469998620) (lf 4764917767) (lf 4764917767)) (lf 3691307015) (lf 15906513101) (lf 134706483585203)) (node (node (lf 10671480971) (lf 14630469699) (lf 10671480971) (lf 10671480971)) (lf 1360121175145234446) (lf 16443482325) (lf 114852675792886373586534460)) (node (lf 10805764245) (lf 16711622825) (lf 6241820701) (lf 3178801)) (node (lf 121506572181645) (lf 1745101) (lf 132506789404873) (lf 3539303))) (node (node (node (lf 13490004103) (lf 442403) (lf 13490004103) (lf 13490004103)) (lf 12416524455) (lf 7583965261) (lf 136905641320661)) (node (node (lf 114910844559501) (lf 14362312790) (lf 114910844559501) (lf 114910844559501)) (lf 1080961228892078224) (lf 118211661586583) (lf 17249018097)) (node (lf 972878685320429704) (lf 103916399583387) (lf 6241853473) (lf 3391803)) (node (lf 88521357615247) (lf 14430036103) (lf 59930564976683) (lf 3375481))) (node (node (node (lf 10403045515) (lf 16107044899) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 50033618231379) (lf 66528305946681)) (node (node (lf 5570453523) (lf 1982693) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 12691900403601495457864) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 827491) (lf 3162443)) (node (lf 1319071) (lf 14564335817) (lf 68727060930605) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 10469425180) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 1679437) (lf 111225898279994892218925104)) (node (node (lf 1171471) (lf 12482797626) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 7852433491) (lf 8255135803)) (node (lf 47832446984211) (lf 11437260579666835947558) (lf 120960977617098) (lf 3260709)) (node (lf 8043618172539944263818) (lf 140750106263712) (lf 1108012517094375590) (lf 3473761))) (node (node (node (lf 11208302727) (lf 102265185058846) (lf 11208302727) (lf 11208302727)) (lf 92370185240710) (lf 15906480269) (lf 133605898215603)) (node (node (lf 26940249612303) (lf 16107044931) (lf 26940249612303) (lf 26940249612303)) (lf 3288670225) (lf 48934106587159) (lf 1007679)) (node (lf 12416376969) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3277107)) (node (lf 8117288054694580748428) (lf 1630279) (lf 136905372803273) (lf 3457387))) (node (node (node (lf 900812294115631238) (lf 1335363) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653513) (lf 5436416017) (lf 1103514964915290292)) (node (node (lf 7674566190327676371080) (lf 128657491050586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11289650596080848748562) (lf 972895731106496662) (lf 3187075)) (node (lf 17044376608779) (lf 103366643826842) (lf 12987084340327049003040) (lf 3350935)) (node (lf 87971601793166) (lf 1646665) (lf 13355992207350703931434) (lf 3187075))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 837764100167843978) (lf 120410953392339) (lf 13872528070710125068344)) (node (node (lf 14161191059) (lf 1876092) (lf 14161191059) (lf 14161191059)) (lf 7852171285) (lf 14564384969) (lf 3457297)) (node (lf 120407194837147) (lf 4228341815) (lf 1876195) (lf 3342675)) (node (lf 10805813393) (lf 14564270217) (lf 132507057873069) (lf 9664118800)))) (node (node (node (node (lf 89070240874630) (lf 119857237147676) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 7315529805) (lf 132507057660081)) (node (node (lf 2080497675) (lf 15369453626) (lf 2080497675) (lf 2080497675)) (lf 15906218125) (lf 7852433429) (lf 68727329366109)) (node (lf 10671546515) (lf 1515577) (lf 120410617757850) (lf 3326247)) (node (lf 51129237069837) (lf 680003) (lf 66527500755017) (lf 3162467))) (node (node (node (lf 13355835527) (lf 10604027934) (lf 13355835527) (lf 13355835527)) (lf 3288670247) (lf 14027382927) (lf 9076897096180008894642)) (node (node (lf 82209907429036952849072140) (lf 119861129461846) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11216124826914660876304) (lf 12617996333166656798742) (lf 2097398)) (node (lf 12416360585) (lf 67623924949035) (lf 121510263619740) (lf 3359031)) (node (lf 8117414157133615890572) (lf 12027736542807803314182) (lf 9150666052579048063144) (lf 3375473))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 8560118009301034123400) (lf 14027432081) (lf 16712130775)) (node (node (lf 7674638256168252833928) (lf 14630748250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602810945683) (lf 1777753) (lf 3285391)) (node (lf 32437539397643) (lf 1548349) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 18144022470673) (lf 7047094345) (lf 129758144512202) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 12482723894) (lf 42333143965709) (lf 42333143965709)) (lf 3288703019) (lf 120410819158163) (lf 136904835801273)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 1117012018962530504) (lf 3391773)) (node (lf 120407060603019) (lf 4228309023) (lf 1892455) (lf 3473751)) (node (lf 417827) (lf 12175328511995280900106) (lf 1080994218402152620) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 14832738507) (lf 1085497268139327664)) (node (node (lf 9731956875) (lf 16241868858) (lf 9731956875) (lf 9731956875)) (lf 2886000655) (lf 14295916693) (lf 114852675792889672658419804)) (node (lf 14429642887) (lf 1515701) (lf 8389369947) (lf 3440943)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 131951999451166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046832169) (lf 13960298638) (lf 68727597867093)) (node (node (lf 97316511015049) (lf 128657222615126) (lf 97316511015049) (lf 97316511015049)) (lf 11879653521) (lf 135804250415303) (lf 1056893)) (node (lf 828750302433935496) (lf 94905178124558541550665754) (lf 6376087639) (lf 3522871)) (node (lf 86441664369572614550798358) (lf 127008023060679) (lf 1925227) (lf 3506545))) (node (node (node (lf 9597722763) (lf 15435874339) (lf 9597722763) (lf 9597722763)) (lf 58827831877675) (lf 132505178579089) (lf 1117028513516142806)) (node (node (lf 3422740499) (lf 15705350250) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 8120901719) (lf 3449251)) (node (lf 50029859659787) (lf 11658900734476825231388) (lf 1053968771944571042) (lf 3162439)) (node (lf 10805829789) (lf 14027399367) (lf 1941613) (lf 3441023))) (node (node (node (lf 95118293049483) (lf 827446) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 133605092909203) (lf 9187586568371679461560)) (node (node (lf 10537312403) (lf 136355146301546) (lf 10537312403) (lf 10537312403)) (lf 16443187381) (lf 104576584825608357357961290) (lf 3408159)) (node (lf 102815008776331) (lf 12685025441) (lf 1612345848116297766) (lf 3359067)) (node (lf 1466531) (lf 129207314784459) (lf 62129722695761) (lf 128652524994576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 15772246155) (lf 13577380161132188991536)) (node (node (lf 112711552966797) (lf 1982518) (lf 112711552966797) (lf 112711552966797)) (lf 11611234445) (lf 1744981) (lf 8389615675)) (node (node (lf 1237015) (lf 16644980856) (lf 1237015) (lf 1237015)) (lf 31339772796951) (lf 121510733439131) (lf 3178789)) (node (lf 6862900449933387776138) (lf 103366442483872) (lf 1108013067185963206) (lf 3375457))) (node (node (node (lf 4765048839) (lf 10603487262) (lf 4765048839) (lf 4765048839)) (lf 6912663591) (lf 14027432077) (lf 135805995344083)) (node (node (lf 10671480967) (lf 1876035) (lf 10671480967) (lf 10671480967)) (lf 1450033) (lf 14832803989) (lf 1056891)) (node (lf 10134659209) (lf 2039993) (lf 8389369933) (lf 3211569)) (node (lf 121508719730837) (lf 1876173) (lf 132506789404841) (lf 3178857))) (node (node (node (lf 11342585993) (lf 1335350) (lf 11342585993) (lf 11342585993)) (lf 11342766217) (lf 5436448785) (lf 136905641320629)) (node (node (lf 114910844559497) (lf 14630559834) (lf 114910844559497) (lf 114910844559497)) (lf 1466419) (lf 135804116164759) (lf 2105593)) (node (lf 972878685320413320) (lf 102816351084699) (lf 6241787937) (lf 3506491)) (node (lf 87421577519247) (lf 15503777927) (lf 13355992207901063921738) (lf 3424633))) (node (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 50033618214931) (lf 66527500640313)) (node (node (lf 10134659219) (lf 16643981413) (lf 10134659219) (lf 10134659219)) (lf 3825639445) (lf 136903762043093) (lf 3178761)) (node (lf 87421711769747) (lf 12685058205) (lf 860261) (lf 3342667)) (node (lf 10805829777) (lf 15638077641) (lf 110016382146554406048989228) (lf 86871082516496)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 5436448843) (lf 132507057856721)) (node (node (lf 1140973579) (lf 117660227125306) (lf 1140973579) (lf 1140973579)) (lf 15906250925) (lf 6241853525) (lf 68727732084845)) (node (lf 30238650327047) (lf 11437260579666835947542) (lf 990912328639266970) (lf 3309861)) (node (lf 8043618171440365453450) (lf 140749837828256) (lf 1908841) (lf 3490145))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (lf 126455112851618) (lf 8707854109071898132620) (lf 1108019665061036242)) (node (node (lf 44532435656719) (lf 1982531) (lf 44532435656719) (lf 44532435656719)) (lf 7583703081) (lf 48934106488855) (lf 778303)) (node (lf 14563860617) (lf 33539064487963) (lf 121510733455517) (lf 3309875)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 1138699) (lf 14362001443) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 62127843385361) (lf 1117027413064843444)) (node (node (lf 7674638247921714299016) (lf 131956025983066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11289668610479358230546) (lf 1108004270019068054) (lf 3195139)) (node (lf 32437673631771) (lf 103366643761306) (lf 12987084340327048937504) (lf 3547567)) (node (lf 87971601760398) (lf 5436416071) (lf 130307900334251) (lf 3219847))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 1053936882281627786) (lf 133605092925651) (lf 13872528070709319761976)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 93091568025198314593337364) (lf 16711885015) (lf 3490065)) (node (lf 102814874558611) (lf 516155) (lf 1908965) (lf 3359063)) (node (lf 1319057) (lf 15638012041) (lf 130307900154029) (lf 102264245534736)))) (node (node (node (node (lf 1105927) (lf 10469810204) (lf 1105927) (lf 1105927)) (lf 1876141) (lf 5436448781) (lf 141303419314385)) (node (node (lf 2080497671) (lf 126456320278586) (lf 2080497671) (lf 2080497671)) (lf 8707709976289488486540) (lf 14564368595) (lf 68727329366077)) (node (lf 14429642899) (lf 66524279136309) (lf 1810525) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 811075) (lf 66527500754985) (lf 3260771))) (node (node (node (lf 11208417415) (lf 15369224222) (lf 11208417415) (lf 11208417415)) (lf 3825541159) (lf 13624729743) (lf 1099011914909499570)) (node (node (lf 82209907429036952849072136) (lf 14362124374) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686289) (lf 12617996332616565440534) (lf 2105473)) (node (lf 14563844233) (lf 67623924949019) (lf 778331) (lf 3424567)) (node (lf 1302559) (lf 14430052551) (lf 8855486620552901755048) (lf 3441009))) (node (node (node (lf 2885804043) (lf 1876003) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 16174948553) (lf 16577880295)) (node (node (lf 1204243) (lf 15435874405) (lf 1204243) (lf 1204243)) (lf 133603213598867) (lf 5973401685) (lf 3293443)) (node (lf 50031738724379) (lf 68723570860085) (lf 13060754226330580041762) (lf 3260741)) (node (lf 2214846493) (lf 7047159881) (lf 129758144512170) (lf 3359103))) (node (node (node (lf 86321394720907) (lf 548918) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 133604958691475) (lf 9445854497302812360920)) (node (node (lf 14161240211) (lf 15436054630) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 1794139) (lf 3490077)) (node (lf 120409073885339) (lf 516127) (lf 57731273482279) (lf 3490135)) (node (lf 811043) (lf 14698520779) (lf 1067481769849749676) (lf 9664503824)))) (node (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (lf 3691323431) (lf 15906480331) (lf 1153054011597390000)) (node (node (lf 87420906365063) (lf 136351925076026) (lf 87420906365063) (lf 87420906365063)) (lf 1360121175547920422) (lf 14832836821) (lf 114852675792889672658419772)) (node (lf 118208171532435) (lf 16711622837) (lf 6241869853) (lf 3457327)) (node (lf 103914386186381) (lf 1679561) (lf 108807456308923179341512744) (lf 3424615))) (node (node (node (lf 1188989886728839174) (lf 16241639454) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 7046897705) (lf 13960265870) (lf 68727597867061)) (node (node (lf 114908697059465) (lf 131955757547606) (lf 114908697059465) (lf 114908697059465)) (lf 16174686377) (lf 119311441649815) (lf 8658034801)) (node (lf 972865490509791368) (lf 94905178124558541550600218) (lf 6376087583) (lf 3309881)) (node (lf 86441664369572614550798350) (lf 118210990497927) (lf 59930565173323) (lf 3539313))) (node (node (node (lf 10403029131) (lf 15436374118) (lf 10403029131) (lf 10403029131)) (lf 3959775243) (lf 132505178546321) (lf 2039929)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 66526426882121) (lf 3482023)) (node (lf 50031738740763) (lf 12685107381) (lf 1089997568963535010) (lf 3211591)) (node (lf 88521357631633) (lf 14564270279) (lf 68727060930667) (lf 3473791))) (node (node (node (lf 112710479093899) (lf 1876022) (lf 112710479093899) (lf 112710479093899)) (lf 7315365933) (lf 133605361344659) (lf 9445854497302006923448)) (node (node (lf 99516339626131) (lf 15704490090) (lf 99516339626131) (lf 99516339626131)) (lf 12685058197) (lf 104576584825608357357961242) (lf 3440927)) (node (lf 120407194820747) (lf 17248526513) (lf 1612345848116068390) (lf 3391835)) (node (lf 1859747) (lf 120410282221707) (lf 62129722695729) (lf 131951059927056))))) (node (node (node (node (node (lf 1138823) (lf 10469269532) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 129207314768011) (lf 13577380161132188794928)) (node (node (lf 918828891648401546) (lf 16643981366) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 5973385299) (lf 8255266907)) (node (node (lf 30238650327059) (lf 1982588) (lf 30238650327059) (lf 30238650327059)) (lf 31339772698647) (lf 121510733373595) (lf 3195173)) (node (lf 8043492070650799079562) (lf 140750106329264) (lf 1108013067185963174) (lf 3408225))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (lf 6912532487) (lf 15906611405) (lf 135805995344051)) (node (node (lf 711647915559436422) (lf 15435874371) (lf 711647915559436422) (lf 711647915559436422)) (lf 3288702993) (lf 16443416725) (lf 1056863)) (node (lf 12416376981) (lf 16711622825) (lf 6241755165) (lf 3309873)) (node (lf 121508719730829) (lf 1876181) (lf 136904835915977) (lf 3211625))) (node (node (node (lf 13490069641) (lf 12482723875) (lf 13490069641) (lf 13490069641)) (lf 15637749927) (lf 62127843418129) (lf 134706483601589)) (node (node (lf 114910844690577) (lf 15369715802) (lf 114910844690577) (lf 114910844690577)) (lf 32439284441139) (lf 135804116066455) (lf 2105585)) (node (lf 1269787) (lf 846779546229620890) (lf 5973352481) (lf 3522875)) (node (lf 720663361889681550) (lf 127008023044231) (lf 13355992207901063921706) (lf 3449251))) (node (node (node (lf 13624270987) (lf 1982499) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 12470386349580669698066) (lf 13872528070710125199448)) (node (node (lf 10403094675) (lf 16644874360) (lf 10403094675) (lf 10403094675)) (lf 7852204085) (lf 14564384981) (lf 3326217)) (node (lf 87421711769739) (lf 12684992669) (lf 893029) (lf 3162451)) (node (lf 10805813393) (lf 14027399305) (lf 110016824868412175078228012) (lf 9663963152)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 7315497035) (lf 132507057856689)) (node (node (lf 1140973575) (lf 119859250413626) (lf 1140973575) (lf 1140973575)) (lf 12684992653) (lf 7852466261) (lf 68727732084829)) (node (lf 47830836371463) (lf 11437260579666835849238) (lf 120960977617050) (lf 3326245)) (node (lf 8043618172539877081226) (lf 581699) (lf 66528037642343) (lf 3514795))) (node (node (node (lf 10134610055) (lf 117658348077086) (lf 10134610055) (lf 10134610055)) (lf 126455045701766) (lf 14027415751) (lf 1108019665061036210)) (node (node (lf 44533509398543) (lf 16643981379) (lf 44533509398543) (lf 44533509398543)) (lf 7583703057) (lf 12617996333166656897094) (lf 1720445434587758654)) (node (lf 14564139159) (lf 33539064422427) (lf 121510733389981) (lf 3326259)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (lf 15637881001) (lf 7583965201) (lf 16712130803)) (node (node (lf 7674638256168252850316) (lf 16242131034) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816485367955) (lf 1108004270018969750) (lf 3227907)) (node (lf 50029859676187) (lf 846779546229620890) (lf 12987084340326780502048) (lf 3178821)) (node (lf 87421510402190) (lf 7047028807) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 7453250302387237781643) (lf 1015843) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1053944578863022218) (lf 118211795902611) (lf 141303956283609)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 16711885013) (lf 3522833)) (node (lf 120407060603027) (lf 4228341791) (lf 1941733) (lf 3408215)) (node (lf 319523) (lf 8560262142083443769480) (lf 132507057627309) (lf 9664225296)))) (node (node (node (node (lf 1543577607) (lf 15369207836) (lf 1543577607) (lf 1543577607)) (lf 1876149) (lf 7315628109) (lf 1153054011597586640)) (node (node (lf 9961376916589078724614) (lf 128655343566906) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 3288686631) (lf 14832804051) (lf 68727329235005)) (node (lf 10671546503) (lf 66524279136297) (lf 6241869909) (lf 3326251)) (node (lf 85837127663781805736280076) (lf 696393) (lf 57731273269289) (lf 3309923))) (node (node (node (lf 13355901063) (lf 126454441230366) (lf 13355901063) (lf 13355901063)) (lf 2751782921) (lf 13960298694) (lf 1108019114164240562)) (node (node (lf 79724190736521) (lf 15369683030) (lf 79724190736521) (lf 79724190736521)) (lf 16174686381) (lf 119311441748167) (lf 8658067577)) (node (lf 14564139157) (lf 67623924883483) (lf 778327) (lf 3473719)) (node (lf 18144022454287) (lf 15503794375) (lf 9150634525732254580904) (lf 3457393))) (node (node (node (lf 5033287691) (lf 1335397) (lf 5033287691) (lf 5033287691)) (lf 3959791659) (lf 14027399313) (lf 16577880279)) (node (node (lf 1543675923) (lf 15436914790) (lf 1543675923) (lf 1543675923)) (lf 837768498751226002) (lf 66526426882133) (lf 3326211)) (node (lf 32437673615379) (lf 68723570860077) (lf 13060772240729089523746) (lf 3293509)) (node (lf 2214846481) (lf 5973286921) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 95117487743115) (lf 14362001462) (lf 95117487743115) (lf 95117487743115)) (lf 7315234859) (lf 133605361377491) (lf 9445854497302812360888)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 51133398278219) (lf 3522845)) (node (lf 102815008776339) (lf 12685090993) (lf 57731273252903) (lf 3539287)) (node (lf 1368227) (lf 15772262603) (lf 1080994217999302828) (lf 15369109520)))) (node (node (node (node (lf 4764852231) (lf 16241623068) (lf 4764852231) (lf 4764852231)) (lf 6912548903) (lf 13758980237) (lf 1153054011328954544)) (node (node (lf 9731956871) (lf 12483264570) (lf 9731956871) (lf 9731956871)) (lf 1360121175547920398) (lf 16443449557) (lf 114852675792889672658288700)) (node (lf 118208171532423) (lf 16711622837) (lf 68725718605853) (lf 3506479)) (node (lf 103914654638221) (lf 1745097) (lf 108807751488355205353373736) (lf 3457383))) (node (node (node (lf 9731907719) (lf 136350046027806) (lf 9731907719) (lf 9731907719)) (lf 7046766601) (lf 13557612686) (lf 13724918087123332661300)) (node (node (lf 114910844559503) (lf 16242098262) (lf 114910844559503) (lf 114910844559503)) (lf 132503030800529) (lf 135804250415255) (lf 1056889)) (node (lf 972878685320429716) (lf 94905178124557991190806554) (lf 6376054815) (lf 3326265)) (node (lf 86441664369572614550765582) (lf 127007083520135) (lf 59930565173291) (lf 3309941))) (node (node (node (lf 11476770955) (lf 15704342563) (lf 11476770955) (lf 11476770955)) (lf 7181131819) (lf 1080978823225868432) (lf 66528306077785)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 4094074931) (lf 8120901717) (lf 3514795)) (node (lf 50031738707987) (lf 12685107373) (lf 1089999767986790562) (lf 3293511)) (node (lf 10805829789) (lf 15638012103) (lf 68726792478765) (lf 3506559))) (node (node (node (lf 112711552835723) (lf 15435874358) (lf 112711552835723) (lf 112711552835723)) (lf 7315234829) (lf 981902380739747986) (lf 9445854496202495295672)) (node (node (lf 12147990677) (lf 16242311280) (lf 12147990677) (lf 12147990677)) (lf 16443220149) (lf 104576584825608357357895706) (lf 3473695)) (node (lf 120409073901723) (lf 17248526497) (lf 1612345298024710182) (lf 3490139)) (node (lf 434217) (lf 129206375243915) (lf 62129722499121) (lf 16241524752))))) (node (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 1053962173263995018) (lf 13577380161131920359472)) (node (node (lf 918828892453707914) (lf 1015862) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 6241820755) (lf 8255266875)) (node (node (lf 47830836371475) (lf 16644014200) (lf 47830836371475) (lf 47830836371475)) (lf 30239992635415) (lf 120410684874907) (lf 3227941)) (node (lf 8043618172539944263826) (lf 140750106329248) (lf 1108013067185733798) (lf 3440993))) (node (node (node (lf 10134560903) (lf 10603642910) (lf 10134560903) (lf 10134560903)) (lf 88859811120682653817520134) (lf 14832738445) (lf 135805995212979)) (node (node (lf 1187857) (lf 15704342595) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 1761367) (lf 1007711)) (node (lf 14563860629) (lf 1531963) (lf 8389369885) (lf 3162419)) (node (lf 6936696433977169445004) (lf 125358554317000) (lf 136904835915945) (lf 3391851))) (node (node (node (lf 13490266249) (lf 12483584058) (lf 13490266249) (lf 13490266249)) (lf 12416589993) (lf 7583965257) (lf 136905641074869)) (node (node (lf 6493974569610265067656) (lf 126458467762266) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284424723) (lf 1108004270019068102) (lf 3162371)) (node (lf 17044376608787) (lf 103366643826858) (lf 12987084340327049003088) (lf 3178813)) (node (lf 87971601793174) (lf 1035945575462789254) (lf 13355992207901063725098) (lf 3539321))) (node (node (node (lf 11476885643) (lf 1982627) (lf 11476885643) (lf 11476885643)) (lf 129205167022219) (lf 12470404363979179180050) (lf 13872528070710125199416)) (node (node (lf 12013707411) (lf 1015909) (lf 12013707411) (lf 12013707411)) (lf 7852236853) (lf 136903762043081) (lf 3211535)) (node (lf 102815008792731) (lf 851282596235411612) (lf 958565) (lf 3277139)) (node (lf 1319069) (lf 15638143177) (lf 132507057873101) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 6241787981) (lf 141303419347121)) (node (node (lf 2080514063) (lf 12483076154) (lf 2080514063) (lf 2080514063)) (lf 15906349229) (lf 7852499029) (lf 68727732019293)) (node (lf 47832447049751) (lf 11437260579116744491030) (lf 120960977551514) (lf 3211559)) (node (lf 1286173) (lf 614467) (lf 62129454243913) (lf 3539297))) (node (node (node (lf 11208351879) (lf 119857371365406) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 14027415695) (lf 1108019665060905138)) (node (node (lf 44533509529617) (lf 1015875) (lf 44533509529617) (lf 44533509529617)) (lf 62125695672337) (lf 12617996333166656897046) (lf 2105591)) (node (lf 14563942549) (lf 32439015923739) (lf 121510666338508) (lf 3424565)) (node (lf 8117414155484147122316) (lf 12027664485213765386246) (lf 9150666052579048063176) (lf 3285391))) (node (node (node (lf 1812045835) (lf 14630469667) (lf 1812045835) (lf 1812045835)) (lf 15637749897) (lf 16174948557) (lf 16712130791)) (node (node (lf 7674638256168252850312) (lf 136354072559706) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213615283) (lf 1108003719927611542) (lf 3260675)) (node (lf 32437539397651) (lf 102816283967642) (lf 1859683) (lf 3195205)) (node (lf 1318945) (lf 5973352521) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 1335420) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 133605361361107) (lf 141303956185305)) (node (node (lf 14161207443) (lf 16242229350) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 16711885001) (lf 3244315)) (node (lf 102814874558603) (lf 516151) (lf 2007269) (lf 3424599)) (node (lf 352291) (lf 1663051) (lf 1080994218402152652) (lf 117657408552976)))) (node (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 1026919682631073954) (lf 14027432139) (lf 1153054011597586608)) (node (node (lf 87420906365067) (lf 131953878499386) (lf 87420906365067) (lf 87420906365067)) (lf 3288686607) (lf 16443416787) (lf 68726792364093)) (node (lf 14429708439) (lf 1405189058262892584) (lf 6241869901) (lf 3359023)) (node (lf 86322065875085) (lf 696397) (lf 66528037642313) (lf 3342691))) (node (node (node (lf 13356032135) (lf 128653464518686) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 114362766901390) (lf 2007157)) (node (node (lf 97316511015053) (lf 126458199326806) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833297) (lf 119311441748119) (lf 8658067569)) (node (lf 14564139145) (lf 94905178124558541550665770) (lf 778271) (lf 3506487)) (node (lf 17044242358287) (lf 13490512007) (lf 9150666052578913616040) (lf 3482023))) (node (node (node (lf 5033385995) (lf 1876131) (lf 5033385995) (lf 5033385995)) (lf 7181017131) (lf 16174948497) (lf 16577781975)) (node (node (lf 1812127763) (lf 15704342629) (lf 1812127763) (lf 1812127763)) (lf 1089970077883973778) (lf 5973401673) (lf 3350935)) (node (lf 32437673615371) (lf 68723570860061) (lf 133606435250403) (lf 3342661)) (node (lf 2214830097) (lf 7047028745) (lf 129207784521898) (lf 3408255))) (node (node (node (lf 112709673787531) (lf 14630469686) (lf 112709673787531) (lf 112709673787531)) (lf 4094042157) (lf 120410953375891) (lf 9445854497302812229816)) (node (node (lf 1220629) (lf 16242262122) (lf 1220629) (lf 1220629)) (lf 12416622741) (lf 51133398212635) (lf 3359007)) (node (lf 120407194820755) (lf 17248526521) (lf 1612345848116297798) (lf 3211609)) (node (lf 1400995) (lf 13758980235) (lf 1974385) (lf 126453501706256)))) (node (node (node (node (lf 2617434119) (lf 136349911810076) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 14832771277) (lf 134706483716307)) (node (node (lf 10671497359) (lf 14362001475) (lf 10671497359) (lf 10671497359)) (lf 1360121175547887630) (lf 14564368533) (lf 114852675792889672121417788)) (node (lf 963857191810515078) (lf 1515689) (lf 8389369941) (lf 3522863)) (node (lf 103914386137229) (lf 1876169) (lf 136905372803303) (lf 3506535))) (node (node (node (lf 11342520455) (lf 10604216350) (lf 11342520455) (lf 11342520455)) (lf 11879653543) (lf 1712209) (lf 13724936101521842143284)) (node (node (lf 97316510998665) (lf 136353804124246) (lf 97316510998665) (lf 97316510998665)) (lf 16174686353) (lf 135804116164807) (lf 1056881)) (node (lf 972878684649324680) (lf 103916399648939) (lf 6241853521) (lf 3359035)) (node (lf 86441664369572064459407374) (lf 15503909063) (lf 67627280850987) (lf 3252619))) (node (node (node (lf 13624254603) (lf 15704809578) (lf 13624254603) (lf 13624254603)) (lf 90068884532266470469812234) (lf 1728595) (lf 66528306077753)) (node (node (lf 5570256915) (lf 1982565) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 8120901705) (lf 3547567)) (node (lf 50031738707979) (lf 12685107357) (lf 1876069) (lf 3342663)) (node (lf 10805829777) (lf 13490512009) (lf 68727060930637) (lf 3539327))) (node (node (node (lf 95118293082253) (lf 15704342582) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 1089988771796639890) (lf 8389615723)) (node (node (lf 14295474325) (lf 136355548954736) (lf 14295474325) (lf 14295474325)) (lf 16443154581) (lf 104576584825607806998102042) (lf 3490079)) (node (lf 120409073868947) (lf 12416589985) (lf 128108608643271) (lf 3244381)) (node (lf 827433) (lf 15772377291) (lf 62129454063665) (lf 136349106503696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a484c475098d 0xf6421c490b87c2 0x23c14e490d887a 0x24463ea8798921f) (w 0x1c6237bc7d50ded 0x24563cd89138f8a 0x10e248bc0630149 0x1f143e1491988a2)) (q (w 0x1f0c3e287b29237 0x1f0e2ab85828f67 0x1c5a48ec4e9074d 0x163433247178faa) (w 0x231c0ad8892923f 0x248e37b87829243 0x1b8637087d30d59 0x1e0a492c7d50f81))) (q (q (w 0x1f543e949278faa 0x1ab4495c7831253 0x1f02497c54d125b 0x163448f85771222) (w 0x1cfe3ea873e9263 0x24ce476844d0fed 0x24d641c844d0fc5 0x1f0249bc6db0f39)) (q (w 0x249439849299252 0x24e61848667124b 0x16da49dc3ff0a11 0xb421d493d848a) (w 0x250620b890a927f 0x1f543d849438876 0xe9a3e9c7d3128b 0x2526228894788aa)))) (q (q (q (w 0x1c024a5c3f7074d 0x1efc3d5494d8dbe 0x17961cc85e50ea2 0xa6a375c78d0dd5) (w 0x94c1a5494f8446 0x254e38b87b092a3 0x2556465851b1035 0x1f7a4abc7dd0d59)) (q (w 0x1c0638086ad0dbe 0x256638d87b70df9 0x256e0e580eb0391 0x257616981750691) (w 0x72a4afc4550875 0x4642664961822a 0x1a14343888c92c7 0x14cc29a88b092cb))) (q (q (w 0x25a60bb850c92cf 0x10f24b5c15b0375 0x14dc41749439286 0x97414e496d8a66) (w 0x1fda4b8c82912df 0x424b9c7ef077e 0x1c9a4bac1f905a6 0xb2438187278f92)) (q (w 0xbe432549778406 0x18ec1a9869a92f3 0x1664301497b8d6a 0xf84266497d8556) (w 0x25143cc497f87b2 0xf6422783a6928b 0x260e4ac81ba9303 0x20624c2c2ed05a9))))) (q (q (q (q (w 0x19ea4c3c81107fe 0xd7c44e498989d6 0x263618c82169317 0x263e3e787d10f09) (w 0x72a4c8c6570d61 0x21340084993822e 0x265e1888142932b 0xe2a4ccc78d0f15)) (q (w 0x1b64399499b8576 0x267e491854a933b 0x424d0c539105d 0x1de24d1c16d02e2) (w 0x26963c187798faa 0x269e44686811139 0x1be43a0c7d10e81 0x211c4d1888c9353))) (q (q (w 0x214642880109347 0x268c0b9816b02de 0x26ae3bc87cc9347 0x424d6c86f0021) (w 0x58c0b28847908e 0xe6436b8756935f 0xefc21a49b18e1a 0x1f663ec86ac9367)) (q (w 0x24724c6c31f1319 0x1954263491d89ca 0x28442849b588ea 0x26e636d871a936f) (w 0x14d442680a10021 0x26f608881171377 0x26fe0f081c9038e 0x61e0c4800b030d)))) (q (q (q (w 0xe9c0c4c8570021 0x27060bd801090af 0x1cc24e1c5331189 0xb0c19c47318faa) (w 0x271e36e8736938b 0x1bec3b7c7c50edd 0x1daa4e5c4b11393 0x1f563e0876b8faa)) (q (w 0x1eea4e6c99d0df5 0xc3a4e7c6070dbe 0x47a4e3c6ff138e 0x210c00849d181d6) (w 0x1c6c3db87da93a7 0x275614f871b8d5a 0xa7c4ebc6df0e3d 0x21d426c888493b3))) (q (q (w 0x27763b5878293b7 0x1bfa4efc7d10f9d 0x13ac33b46ff8dba 0x1b743c5854a93c3) (w 0x278e05081c88dbb 0x21bc4c649e582f2 0x26324f3c35d11d2 0x21c443d884306ba)) (q (w 0x27a60bc8010931b 0x1ca24f5c36f10e1 0x1b4638482cb0da2 0x1c2645a884d042d) (w 0x85a4f6c74d0731 0x1c32437c8e910de 0x71a36bc2030dae 0x27be0ba870d8222)))))) (q (q (q (q (q (w 0x18b24f4c84d13d1 0x10f24f8c5690ade 0xd1a4f9c5110982 0x1e0a4fac34900ce) (w 0x174a4fbc29f0e2e 0x5dc0e349f98aae 0x1dee3e8877a93f7 0xecc21d476d8eda)) (q (w 0x22ec2cf88b693fb 0x244e489873293ff 0x402500c2b50711 0x68e17d84a30346) (w 0x10ec21a80650149 0x225434488c89407 0xdac414496592ca 0x20b2503c373140b))) (q (q (w 0x14ec45849a19342 0x14224d0c9a10a7a 0x16342bd4a098802 0x14d429b882c9417) (w 0x283e29b883a941b 0x2092508c5371065 0x15bc3154a138a6e 0x25640de4a158ad2)) (q (w 0x187250bc373053e 0x11b426549819302 0xf8c2da446d89ca 0x1f7250cc61b0c2e) (w 0x1c040de47dd8f1a 0x1afc35e88fe8e03 0xe7c1d284f09437 0xf841f3861c943b)))) (q (q (q (w 0x1ed636d87b4943f 0x2886140828f0ba9 0x288e2b684210be9 0x28961ce83a108b9) (w 0x72408a81111381 0xf0c21d49c18396 0xd5c12e833a944f 0x28ae0f081c69453)) (q (w 0x28b602e8063018d 0x45c517c1d9038d 0x28ce23484c89463 0x4251ac3c10071) (w 0x88c4634a378146 0x195441d4a3990ee 0x4251dc537141a 0x28c050886790ce))) (q (q (w 0x132251ec6551476 0xfcc21985310936 0x5dc23b85110a1a 0x195429988cd0236) (w 0x71a51fca3b147a 0x46c51f81dd02c6 0x19aa51eca3b147a 0x1cfc3e04a3f8f82)) (q (w 0x26540bb89be9483 0x2840518a3d12ce 0x270251eca3b0a6a 0x10fc21d49c183c2) (w 0x1ff432a87ee9487 0x291e2b685f2948b 0x292632b865511dd 0x292445b86531179))))) (q (q (q (q (w 0x72c08b884c9493 0x28ec29a81e11382 0x1954466484d947a 0x2136299884d12ce) (w 0x22f2489c9130541 0x1b1a4e0c6510c9a 0xc3818a3b8f92 0x27c3f54a3d8406)) (q (w 0x19544414a4b9052 0x293e12e82a0949b 0x12224fc49f0201 0x195c45f4a5187d2) (w 0x194445b4a5391e2 0x21d2529ca530c9e 0x1b1c0014a4d949a 0xf641e346c78d92))) (q (q (w 0x295601a843a8d93 0x10e252bc6370d35 0x14c2364c43d0d92 0x7d41154a59892a) (w 0x296e0be850c8457 0xe9a52ec06b0a21 0x10d42fa8a5f88a6 0x143c25f8469084a)) (q (w 0x1b7c3a244bf8a22 0x149c1ab869c8dbf 0x17423a2c6a70d4a 0x88c2be4a6187fe) (w 0x7ec2b4855a94c7 0xce439f87cc94cb 0x29a605181ca94cf 0x175a36dc6db0e69)))) (q (q (q (w 0x10f2535c06700d2 0xa1425f4a6d87fe 0x29941ff85d70ba2 0x175a25fc6570caa) (w 0x181a537c06300ca 0x1a94538c44d055a 0x29d62c6866a94e7 0x28d253bc3ff12d9)) (q (w 0x209a53cc23f0492 0x18c0e44a7b8a6e 0x19342ad4a7d80ce 0x11dc2884a7f8c9e) (w 0x284c0084a8182fe 0x247408984c89427 0x2a160bf850c9507 0x1ea2543c537106d))) (q (q (w 0x1b6c3ce47a98f6e 0x1e763e887a68db7 0xcda3d3c2b9018d 0x254c14e4a898dbe) (w 0x29ce1568a7312a7 0xb0c36c87330611 0x210c0508a368db3 0x28c29989b68e67)) (q (w 0x26de29988c69087 0x1d963a687c90ec9 0x25823b0c7c90ec1 0xf7412849618146) (w 0x1a9453a4a3787be 0x2a2e2ed869e94eb 0x1442546c0ef12d1 0x176c3024a8f88ea))))))) (q (q (q (q (q (q (w 0x1e6e3e2879a9523 0xe9a549c3bf0879 0x25fc2658a958936 0xecc21a4a97883e) (w 0x186c12585b49533 0xfa41d34a9b8c2a 0xf042674a9d893a 0x2a86051843c953f)) (q (w 0x1922551c495074d 0x2a96339867b05f2 0xd3a4ecc9d90f8d 0x9342d94aa78586) (w 0x19ea554c6730cee 0x276453a4aab8496 0x1c7a4ecc6ab0446 0xbd41c4471f939e))) (q (q (w 0x28ec3a649cf8716 0xe1a51dc3990006 0xb1c51e4a7585de 0xbf43254aad858a) (w 0x8161028010955f 0x722558c2ad13b1 0x26c41014ab3812e 0x2ad631d86391363)) (q (w 0x15322acc5690ab1 0x1a421e4ab7889a 0x1ee63c687b89573 0x2aee23a86550995) (w 0x18aa4b1c91d12c5 0x11bc2868abd8942 0x2b061ff8434957f 0x2b0e26783db0995)))) (q (q (q (w 0x80a562c08f0fd1 0x26c2368c2df0da2 0x248c2a4427d84fa 0x1432564c1b9158f) (w 0x19a2565c5110832 0x1522494c6ad1252 0x1dec3eb492d925a 0x146435684f9159b)) (q (w 0x156a567c5330d72 0x161a2adc6550cae 0x6f2568c3e307b2 0x17ca569c30b139a) (w 0x5f41a445f3884a 0x19fc2ed85c295ab 0x2b5e2cf861c8b87 0x2b660ad836d0371))) (q (q (w 0x28ea56dc1e7070d 0x19d256ec46308c2 0xa2c2f94adf8c9e 0xe9a2f9c61d0c2a) (w 0x2b8650f86170bda 0x6e2571c9230a99 0x133a572c36d0296 0x146427e4ae7877e)) (q (w 0x18421c4ae98d02 0x26942a44aeb80d2 0x1d243b149a589f6 0x1d8e00183f10daa) (w 0x27c576c1df0395 0x1e2e3dc878a95df 0x163e2c784470c01 0xc2a3dcc1690391))))) (q (q (q (q (w 0x2b8c0dc49cd939a 0x272e4e581b895c7 0xe2a578c371021e 0x1f743b94af38572) (w 0x2bd625887dd8d5a 0x24b257bc7d70d59 0x14644964af98a4e 0x2bf61af8ada95f7)) (q (w 0x1f3e3e787d10fad 0x2bfe34c87d78d5a 0x4e23abc7570731 0x1f3434d4b01807a) (w 0x160c01b85849607 0x2bee3408afa960b 0x19ca583c129018d 0x1ac2584c6c10c16))) (q (q (w 0x1e343b94b0b8d8a 0x1ab43e7869e8ee7 0x43c1b88af48f9f 0x2c36133897495eb) (w 0xcf4587c6df0fbd 0x1ecc3004b118d5a 0x1ce63a587388f67 0x2c4e356830b0fbe)) (q (w 0x2c5626380350995 0x2c5e21c80310869 0x2a7c1e0802d0879 0x2c6e1ab83389633) (w 0x2c76300878b0a8d 0x2c7e21a8b17078d 0x1ab2590c10f0371 0x1f243a647d38fa6)))) (q (q (q (w 0x1ef23a6c3990f22 0xe6431f87550f02 0x2c962c685769647 0x2c9e3c3876f095d) (w 0x169c2c282410cf5 0x1d463a883989653 0x24f62c1893d0b11 0x167c595c6c10ce5)) (q (w 0x2cbe0ad833c965b 0x13f2598c1e10395 0x27742a34b3382b6 0x1d541cc4b358962) (w 0x2cde1fc85088eab 0x2ce6340853b0d59 0x18ac31a82f30c95 0x2cf613c85e49677))) (q (q (w 0x19da3b2c7650731 0x1e343be4b3f89da 0x2d060c085108efb 0xc2a587cb0f0d59) (w 0x2c3c19c4b43821e 0x1e664938798961f 0x146459c892b0a95 0x1ab456684fa924f)) (q (w 0x2b361af83489257 0x9a259cc0ed038d 0x131a5a2c33f0502 0x167c30a4b47877e) (w 0x15660fd85589693 0x8b2114c1f50451 0x15bc324422d83ea 0x15760fd855c8c93)))))) (q (q (q (q (q (w 0x9a216bc1f905ad 0x7dc135426983ee 0xb560fc82d484d7 0x192a4bcc56f12f1) (w 0x7dc136464b8ade 0x16c62b585b084db 0x16ca2d7c56b0b5d 0x15ac2db45b38ad6)) (q (w 0x17d62b685f48b6f 0x17c22f7c56d0bdd 0x15ac2da45f18ada 0x26160fc89848b6b) (w 0x2a72421c84312d9 0x7ec53f4a9d8ade 0x2abe2508aae94ff 0x2cb22adc1fb0ab5))) (q (q (w 0x195c5734b2d8c9e 0x2d160fc8b4495cf 0x166a48fc6bb123d 0x159c31f459b8ac6) (w 0x25ee341897a8c7f 0x97a1f8c38f07e1 0x158c2ce425f83de 0x18f62b3863c8b3b)) (q (w 0xb22165c1f10595 0x15942f142c983e2 0x119e1c884668bc7 0x89a232c39108c9) (w 0xe341d8422783da 0xebe1c683ae8763 0x15422a9c1f30aa5 0x7cc2aa455183e6)))) (q (q (q (w 0x26ee4dd8a0c8aab 0x29ea236c11308d9 0x14ec56c47338e66 0x2b662998ae894f7) (w 0x24c24bec6bb12f9 0x1afc55b49318d76 0x2ba63278b28956f 0x25da590c3711641)) (q (w 0x1a0c514497783e2 0x2b3e3408ace9453 0x25c23b1c38f0ec5 0xdc45694971940e) (w 0x2bee2998afa95a7 0x2cd256ec39115b9 0x14dc5714b298a6a 0x2c7635f8b1c95c7))) (q (q (w 0x249a4d2c5331349 0x1b4c00149278a6e 0x1b5636a80028da7 0xa365c6cb0005) (w 0x1b3c00146cd8d9a 0x1b3e38182028007 0x80a381c7050405 0x1c2c10147058e0e)) (q (w 0xbae39782ea8407 0xe62383c74f0731 0x1f7c35643998ea6 0x1ab63ed86ac8e17) (w 0xbaa378c7d10de1 0x1edc37442eb8f8a 0x1bce3c686f28dd3 0x1bd2376c74b0dd9))))) (q (q (q (q (w 0x1f243c846f58e96 0x1d2e3e487588e5f 0x1b2a389c7c90e25 0x1f2c38146cb8f96) (w 0x1c1e3e587068e07 0x1c12366c7bf0d99 0x1efc3a847058f7e 0x1d463d787928e9f)) (q (w 0xe62001c7af0005 0x1e043ae43998f5e 0x1b4e3c086d28ea7 0x1b923aac7810ea9) (w 0x1d2438846e58e92 0x1c563a487148e23 0x1cf2396c7490e59 0x1d2436a473d8e92))) (q (q (w 0x7d60fa80108dab 0x42104c2090021 0x7dc00841fb83f6 0x7e60fc801083ef) (w 0x42103c2070021 0x215400847499092 0x1d7641280108eb3 0x423c0c85b0021)) (q (w 0x201c008478d90c6 0x1e4e43580108f23 0x423d7c85f0021 0x2410b40118fce) (w 0x3600682168013 0x154a007c00f042d 0xe4c2a842178726 0x154e1c985548aa3)))) (q (q (q (w 0x154210bc561042d 0x15842a945518ac2 0x15562b4855c8aa7 0x2c822aec56f155d) (w 0xdac51447b78a7a 0x1f1635c8afa8f7f 0x249a3e4c53d15e9 0x1a4430047cb8d72)) (q (w 0x82c2da861c8fa3 0x1f6e54d8a470516 0x7e23efc1531635 0x26c23f3c00d0012) (w 0x164c4d84807879e 0xa0413545918b22 0x3cc412c34f0692 0x1f4c30248498016))) (q (q (w 0x216e369872a90ab 0x1eda42fc3f3163d 0x125455e4863829a 0x18b424b863490d7) (w 0x28a60328406924f 0x291a557c43b086a 0x2af630a861d0516 0x6f408681070da9)) (q (w 0x1a7c4d584fc820f 0x26ae1ab851d02a6 0xe2257ac6411659 0x1ed43024afb86ca) (w 0x2c862a785c29637 0x9aa59ac0f508f9 0x117c3174b4b80c6 0x2d3e10c8586969b)))))))) (q (q (q (q (q (q (q (w 0x17ca5a8c0070315 0x176c42a45f38b3e 0x2d4e03080a490ab 0x2d564ab86ff0371) (w 0x2d5e15183510711 0xe1a5acc7cd0d39 0xf1c21d4b5b8622 0xe225aec065000a)) (q (w 0x2d7e1af81ad0182 0x175c5b0c2850be9 0x29945b2c5d116c7 0x2d9e2638b47085a) (w 0x1eb25b4c02f03e9 0x9ec3d6c5e30eaa 0x166e3d2859a96d7 0x143a3d2c5d914c1))) (q (q (w 0x26c0e54b6d87fe 0x17842ef89b096df 0xe2c15186069363 0xb025b8c3110cbe) (w 0x2dce1c58387050e 0x1ec43e08b710cd5 0xe225b8c7c10cca 0x18025bac2b506ba)) (q (w 0xffc5b24b778fa6 0x2de622f84ca96cb 0x2dee0a6851d09f5 0x11925bec031099d) (w 0x8642c247658eca 0x45c2654b7f8b16 0x2e0e12781409703 0x133426380ef0901)))) (q (q (q (w 0x178e3d585e2970b 0x18523d5c2bf0711 0x2cea5c3c3dd07b2 0x17425c4c6530aae) (w 0xb9431f4b8b8aae 0x14a231fc6650cd6 0x32294c74f0efe 0x105459e474f86c6)) (q (w 0x1dfe2c686010c0e 0x152259ec3a90999 0x143a5c6c69d131e 0x9425c7c181080a) (w 0xf742c24b918086 0x2c9c2a44b938b12 0x2e5617e864a964f 0x13325cbc1e9010d))) (q (q (w 0xb5a5ccc657078a 0x2e761a58b9b85de 0x267c0dc4b9f869e 0x99c0b7834a933f) (w 0x18bc0a289c49743 0x194c3584ba38a1a 0x2e9e330869c974b 0x1f0a424c0f51091)) (q (w 0x98c1a547c38ca6 0x177c3004ba986ba 0x195c1dc8b849757 0x168455e4b85873a) (w 0x40c5bc4bad8736 0x2ec6293854a975f 0x2ece296852b074d 0x2d825dac2bf0715))))) (q (q (q (q (w 0x2d862e885d7084a 0x255a5dbc11d1731 0x263c34f46dd8dba 0x263e29383570a96) (w 0x16142c180370451 0x17ce36085f29773 0x25025ddc64f0d61 0xfe41d349418926)) (q (w 0x2efe2f385d0977b 0xe9a5e0c5a9074d 0x9a2271c4e709c6 0x175c2f584e780ce) (w 0x13b41d34bc38ba2 0x1b0435844ef89de 0x2f1e191838a978b 0x242e24d841f1215))) (q (q (w 0x1b041ce85a91549 0x1b0c191867a954b 0x2f2e0b6850c9793 0xd1c1a580f105ad) (w 0x2f3e2c5857a979b 0x14225e8c47b0c69 0x85a5e9c4250836 0x107c1d34bd58e9a)) (q (w 0x2f663a6855297af 0x18b25edc07f018d 0xe1259ac62b166a 0x1cbc3674bdd86ba) (w 0x7225f0c55317bf 0xe9a5f1c09f03b6 0xefc2c14be58bce 0x2fa604f81c897cf)))) (q (q (q (w 0x2fae21a83db163d 0xe9a5f6c4931275 0xa141344bef87ea 0x191e323867697e3) (w 0x24fe1e0893f0999 0xfc25f9c497074d 0x24ea1f8c9ed0ec2 0xfc23b0c4a1092e)) (q (w 0x18dc33e4bf580ae 0x2fe65d9850e97ef 0x12bc25680210761 0x2ff6031843897f7) (w 0x2fb25ffc4030bae 0xfd45df4bed8936 0x30062168508977f 0x15e2601c7070eb5))) (q (q (w 0x6f22c9c593043e 0xfbc21c4c05821e 0x302623983a6980f 0x18f63aa87bd0c79) (w 0x1432605c4191529 0x1df427e4c0d81e2 0xc441844c0f92ae 0xb9c246863c9823)) (q (w 0x304e201843885cf 0x1a6260ac6410c55 0x1442173c69f05ce 0x246260bc47b02fe) (w 0x113c52f491987ea 0x114c2d48abc94bf 0x2a6260cc6c1074e 0x11e42654a9988a6)))))) (q (q (q (q (q (w 0xe6c1fa8b1e9837 0x307e123861c983b 0xefc4d98a290875 0xe6c1d084f09453) (w 0x10f403481c89843 0x30961d98aae9847 0x2a8a613c2ef05a9 0x2efc1d34aa38832)) (q (w 0x30ae3aa87bc9853 0x122616c3a91485 0x167c5dc4c2f8172 0x11ec5e54c318c9e) (w 0x13340778b469867 0x2b9a61ac3bf0cae 0x24f261bc0f301d6 0x19ea61cc58307ce))) (q (q (w 0x30f62d38c3b864a 0x10841d34c3f8c9e 0x310e20d84349883 0x69a622c7391821) (w 0xecc2634c4786c6 0x1b7c19d4c4988ea 0x313615183849897 0x19d4324c49d0c91)) (q (w 0x149c0eb8b8c989f 0xf9c12585b6971b 0x18ec31c89b098a3 0x315620e808498a7) (w 0x24f262bc15309f5 0x3bc0fa4c598aae 0xffc43f4c5b8066 0x3176340867f10ee)))) (q (q (q (w 0x5ec20089f30399 0x14cc29a887710ea 0x58c4e947338e66 0x176c2ea887e93e7) (w 0x5f443b4c5f8bb2 0x3186341868110e2 0xab4631c6c51101 0xffc23d851098cb)) (q (w 0x19fc43b887f1106 0x18bc4414c678d02 0x20241ab8b8d0c6e 0x1abc0b180f101e6) (w 0x21c25c6c5350d66 0x1b841b5888312ba 0xdf455b8c670f06 0x221c35981cf0382))) (q (q (w 0x220425386c313b6 0x2844e985350d8a 0x70604f87e90146 0x5d46308b8d10e1) (w 0x274c3f481c10e1a 0x221c05180a1013e 0x70625386c313b6 0x257657384791105)) (q (w 0x181c2c686c31109 0x113455b87890f6a 0x31944ae887d0d66 0x318c0e088750236) (w 0x71c0b1880892bb 0x14425c6c1cf03ae 0x5dc23b84cf0866 0x2e344ae853310ee))))) (q (q (q (q (w 0x70443a811b0d5e 0x257404f87e892bb 0x2e36170820292bb 0x134426580f31455) (w 0x21d408d86af12ba 0x2844e941c18382 0x21da0e0c0a30382 0x21c24aec80902d2)) (q (w 0x317c34f4c6386d6 0x22043eb888706ae 0x1ccc28d86b30d8a 0x594404806901d6) (w 0x21c40bd88770d12 0x1cce0bc806718c6 0x101a62fc5570bad 0x274a631c43d08a2))) (q (q (w 0x3ac3998c67822a 0x31a61ab869e8e67 0xf0426684931285 0x31b63578c6b953e) (w 0x7043f4873315d9 0x149c28c895c8e67 0x165c2cc89b092bb 0x2bb4632860695db)) (q (w 0x64c34e849105d2 0x21c44048357131e 0x2104439817d02d2 0x1b0c442814510f2) (w 0x1ed43c786f518c2 0x152c3c289df0f12 0x1134359888712ba 0x263e39986c51102)))) (q (q (q (w 0x220a576cc650e65 0x17642c6887d1716 0x2a4443f86050c0e 0x1b0c4428aed0d66) (w 0x13f41f787890f6a 0x1de40a2898f10ee 0x1134359854b0f06 0x257439986c51102)) (q (w 0x31b24aec88718c2 0x5dc0bd89d3023a 0x14cc29a887710ea 0x25760e0887b12ba) (w 0x20224c7c16513e5 0x72c08a898f03ae 0x704399895d039e 0x25760f081c88e67))) (q (q (w 0xd3a0e0c1c10e66 0x1a0c438473384ce 0x2a2e33f8a8a93e7 0x1b52576c4570871) (w 0x2cca630c15502ae 0x344e94b338d12 0x3196004887b001e 0x31be24e84930c55)) (q (w 0x31ba638c1d31011 0x124c23e4c738aae 0x31ce3298c7298eb 0x31de28780f30a11) (w 0x19625a4c6c11691 0xd1a32cc5590c66 0x5d44e94c79859e 0x30ac31f4c7b82f2))))))) (q (q (q (q (q (q (w 0x319643d8c649857 0xae463ec31f0715 0xe1a640c6af18ff 0x1abc1b18c838632) (w 0x2bee1598afa990b 0xe1a643c2d30691 0x322e3578c8986c6 0x32361b2836318c9)) (q (w 0x323e0d680e50361 0x1e1c345891b123d 0x1a9c35f8547163a 0x2644e94b1d8b1a) (w 0x155c5b14c91813a 0x25d45e84b639716 0x190c3164c9393a6 0x197434c4c95859e))) (q (q (w 0x32660f1838a992f 0x326e1ae835b18c9 0x32761a580f1068d 0x6a40d5828d0109) (w 0x32860a987be993f 0x328e0758aeb13a5 0x329618c831f18c9 0x329e0a6853b0375)) (q (w 0x2472654c3b5074d 0x25b45068a1107e6 0x20e41298a729957 0x162c22784210baa) (w 0x161c3f183a70aaa 0x11d4234897f0b12 0x2c64016802f013a 0x10f404480611426)))) (q (q (q (w 0x1aac61b89b3077e 0x25b45068a11109a 0x75c4014a738a6e 0x32be23a883a995b) (w 0x25b4506884d153e 0x133c54b8c009963 0x1a7c1618a669803 0x2d9c2ec8a678c5e)) (q (w 0x1cfc3df4b678baa 0x2a1c659ca8b0f9a 0x19c414835716ce 0x20fc4018a130302) (w 0x2ecc0a280eb162a 0x1444289849b0942 0x1a9c35586a50a12 0xe9c2348c011072))) (q (q (w 0x21345088a0d12da 0x10b465584c696cf 0xe9c234884d16ce 0x115c4b68a0d1422) (w 0x25b25b3c45108aa 0xb421b4cab8a12 0x283a65ac3c1153e 0xd5c6594a0f8c6a)) (q (w 0xf0404e84369967 0x32e6288896c996f 0x21342dc8559141d 0x1cfc3e68744941f) (w 0x94c317833b0c6e 0x2f0c3a2c5d514ca 0xe9c2128a0f150e 0x200c1ab85090936))))) (q (q (q (q (w 0x3c40b684cb1052 0x32e40a280eb02fe 0x11dc21a83b3107e 0x284442686a70d56) (w 0x28345b389b312da 0x284c04c8438941f 0x2d9c5068cb7141e 0xf0404e843a941f)) (q (w 0xecc23683a6950f 0x284c50883f30876 0x10045068b67150e 0x32de426896d141e) (w 0x10cc50883f31505 0x2a1c5098477196e 0x283c2008a0d16ce 0x24742634a0f92da))) (q (q (w 0x2d9e5088a0d109a 0x10f448580610a15 0x2d4a65bc401086a 0x14444858437196a) (w 0x2d9c1f984c70a12 0x25b45068a11109a 0x29421c4b53941e 0x213425d8cab152e)) (q (w 0x2d4c1e08a0f1422 0x3ac2884b67941a 0x21345098b670996 0x28345a983c112da) (w 0xe9c435883a96cf 0x213465c8aeb083e 0xecc2b885591422 0x28245b38a0d16a6)))) (q (q (q (w 0x284a5b3c96d16ce 0xfcc20083a708da 0x2d4c1e083b316ce 0x25b45068a11109a) (w 0x2d9e0168cb096a7 0x25b45068caf16a5 0x32ae2108bfe96a7 0xf041d98a13074e)) (q (w 0x29dc2e88a0d1422 0x288c54c83a6995f 0xa146578ac10842 0x11a453285d10bae) (w 0x2834508847708ea 0x131a657ca7712da 0x32c649d8ac11216 0x29942ec835714cd))) (q (q (w 0x6042eb85d51052 0xe9c509876100ce 0x1a94600841f01d6 0x144c58c86a70d56) (w 0x200c53b8511028a 0x213465883b31766 0x28444b6893b141a 0x2f4c3a285d094cf)) (q (w 0x20a424d8357074e 0x3ac0bf80f10996 0x200c5338aeb1426 0x51465883b31766) (w 0x32bc49d8b190a22 0x1aac41f8b5314ee 0x2834508884d0d4e 0x1812353c57112da)))))) (q (q (q (q (q (w 0x25142bc47458bb2 0x17543d88744928b 0xab414f85550e2e 0x13323a2c83917ce) (w 0x2422533c4c718b6 0x21341f9883b123a 0x20d41df896d1422 0x142a484ca0d0d4e)) (q (w 0xbc4858a1308ee 0x25b4508884d14ce 0x28341df843d1366 0x1a9c41a890914e6) (w 0x2d9c23b8a1294ef 0x29dc2c485551962 0xefc21e8a11109a 0x1a9c41a8a73151e))) (q (q (w 0x284e506896d1212 0x11a42128bb30a61 0x155465885d50a1e 0x28444268ad10b12) (w 0x25b45398a8f1366 0x242421e8a1300c6 0x1a9c41a8a0d077e 0x2a641f1874494ef)) (q (w 0x10fc287841f074e 0xefc21e80891366 0x213435586a5151e 0x29cc50787e31422) (w 0x10f4509806312da 0x20d450683bf1212 0x1d1653b82190d4e 0x1d142348cb7168d)))) (q (q (q (w 0x1a9c41a83bf1426 0x25b45068a11109a 0x3b401681f888d3 0x1c7e38f829e8d4f) (w 0x254a352c6ab0d4a 0x11a23a2ca9104ba 0x3b40fc44698a6e 0x143c24a8bd69213)) (q (w 0xbcc16a49538a22 0x13324b6c6350c56 0x1a6a4a0c43b1282 0x46c4fd4a0d8bba) (w 0x284623a8634941f 0x11d431582f30c69 0x9ce1398a3c85e7 0x11d417982d50c69))) (q (q (w 0x29ce0508c229427 0x29de08e811b10a1 0x72c0e38c371085 0xefc2348a7314ee) (w 0x9141144b5392ce 0x18725b3c5830b12 0x2ac44654bd38d8a 0x91c12688cf17a6)) (q (w 0x1ac2558c3110642 0x16344678bd78d86 0x300622682ad0d4a 0x300446586c51335) (w 0x23324cdc2231562 0x1e6c2be854f0c62 0xa7c007871905fa 0xe2c1c382a3056a))))) (q (q (q (q (w 0x233a558c2230d8a 0xab436186a50b1a 0x2ac44658b73089a 0x1a963f882230d56) (w 0xab44ec84eb119d 0x2c2c46546ab89a2 0x266c35283110d56 0x132c1d4843109a2)) (q (w 0x71c07880f3099e 0x210c04f8a770fe2 0x11a442680890142 0x2d4c4db89671386) (w 0x259c234899310ee 0x124c26646a58a66 0x1722355c3c1153e 0x2fc42e848438a9e))) (q (q (w 0x284c43349678bae 0x213642689bb03f6 0x26f24cdc3bf0b11 0x21324dbc4690146) (w 0x28435289bf02fa 0x1a944fd84690146 0x15f2426c9b708d2 0x72c23449b78752)) (q (w 0x45423449bb909a 0x10e41ec8952937b 0x5ec0e443d9887a 0x26fc4de8994937f) (w 0x213429a86a508d2 0xee41d349bd9376 0x26ec08b89bc9387 0x5dc0e449bb88d2)))) (q (q (q (w 0x1a94234884d1376 0x21361df8b668d4b 0x28f24ddc3ff0bad 0x132a112c225043a) (w 0x32ca4dec46b09ca 0x78423449d98a4e 0xab43f544698d4a 0x27ee2ec85d48d4b)) (q (w 0x94c5534a7787de 0x1b3a553c29b061e 0x300c1d747138e26 0x107c22e4ab1871a) (w 0x2fc64eb829a96a7 0x15a42b58be711a9 0x2a4c4a08ae69803 0x12d44a14941877e))) (q (q (w 0xf742664c038926 0xa3c2fa4c2387ce 0x2cf62688b3c995f 0x32c601780310b11) (w 0x16ba1dcc3b90999 0x25fc6124c239846 0xd42c44c258736 0x32de08a8994996b)) (q (w 0x2d0423f84950a1d 0x32e621f8c0688ff 0x10ea65dc0ef0c5d 0x114c55e8cbd87ba) (w 0x33062cf8584997f 0xcda661c2190535 0xda61b482c506a6 0x3316088811510a1))))))))) (q (q (q (q (q (q (q (q (w 0x2f92663c0a3144d 0xf741e34a1f943e 0x33261ed83c697cb 0x332e2e9841b0bad) (w 0x92c338833f0709 0xf9c2d9820d05aa 0x1934316862b01ea 0xdcc1b78826867f)) (q (w 0x333608784ae8ce3 0x332a667c08101a1 0x15ac1f383a7067e 0x20b219fc64d18de) (w 0xc8c33a4cd18392 0x152219fc64d067e 0x2e9419f4cd38a4e 0x174a19fc64d178a))) (q (q (w 0xc8c33b4cd58bd2 0xd2a19fc64d067e 0x32be66585d3195e 0x335e1f083e30cf1) (w 0x219a544ca890e15 0x3366470800d0012 0x22440068009108d 0x33760be834e99b7)) (q (w 0x263266fc1770e19 0x19c2670c36f06d6 0x3386670838903c2 0x338e1b8836d10e1) (w 0x31ea66dc00f19b5 0x329413f834b12c2 0xdac4f5867106de 0xdd6670837f06ea)))) (q (q (q (w 0xdd4338836f0381 0x140c24a848086eb 0x24006875c98f7 0x3386419800f1066) (w 0x3396316892712f1 0x185c30e8421148d 0x33a62ab858899cf 0x2dba675c2f5068d)) (q (w 0x125423e41df83be 0x33be020813a99db 0x2082675c2ed19d5 0x202a678c5190a36) (w 0x1e5c10b4cf38a36 0x274a67bc6d719eb 0x149c4684cf986de 0xd2a678ccf11022))) (q (q (w 0x33ee0bc81c900c6 0xd2267ec36f10e9 0x21a353c1c90d4e 0x33fe06380cf0846) (w 0x33e2353ccfb0d4d 0x19c40e386710222 0x454534867099f7 0x19c2681c6711a03)) (q (w 0x33ee6818cfb13c6 0x5e40ba8d0119f1 0x4e267cccfb0ce2 0x45401f8141093e) (w 0x34061ad838699f7 0x212681c2490271 0x34160d381ab084e 0x2d3232cc6530cb1))))) (q (q (q (q (w 0xc841c54b4d8c6e 0x176c41b4d078d86 0x342e3ce85c29a13 0x8dc170840f100d) (w 0x1a6c34c860104ee 0x1742403c6b70c06 0xea686c5d300d6 0x1d7200bc3d5002e)) (q (w 0x1d721eac099013a 0x180a687cc171682 0x11409d4d118b1a 0x185a68ac1eb1a27) (w 0x1a40c14d178b3e 0x315e3448c569a33 0x143268dc45b074d 0x176c5bb4d1d82e6))) (q (q (w 0x9742e24b778d6e 0x348628c882e9a3f 0x348e1f383db0f85 0x2c3416a800b12cd) (w 0x18ac31a86431a4b 0x1d72693c5570ca6 0x1a043ee4d2997fe 0x11ec234882f095a)) (q (w 0x349c22f86711a52 0x20b42ab8ccb09a2 0x2e2c41f86b70842 0x20cc63983a707ea) (w 0x31cc1d38bbf1072 0xefc1d485571066 0x2ba23eec3b50786 0x155c3218ce10d86)))) (q (q (q (w 0x2e2c2ab8caa95d3 0x1d742018b630806 0x2ba43168b2d01ea 0xf0c2ab86530fba) (w 0x1d741fa8c088fbb 0x1f7414282651716 0x9961da83c31066 0x100c1d384730eb9)) (q (w 0x20cc13285d71996 0x9961da83c30aae 0xe9c66583f51a4d 0x20cc132862b0c82) (w 0xed41e185570ca6 0x135426d8bf484cb 0x1de425684f909f6 0x147434c87cd0ed6))) (q (q (w 0x26840d786811006 0x20ac23d80f3105e 0xbf422f882d1062 0x3a459a86370c96) (w 0x20fc59d8d2908f6 0x176421284290842 0xfd441c8b8b0d76 0x20cc1d08409177e)) (q (w 0x20f42ab86530b72 0x200c0e781a881d3 0x1b7c3c187df0a92 0x136425687750ed6) (w 0x1a2441f86b50a32 0x19c02e8829140e 0x1d7420185d7161a 0x1264239882f1342)))))) (q (q (q (q (q (w 0x21ac416845f08de 0x194c2ab89270586 0x155c69285d688e7 0x1f7c52086648fbb) (w 0x6bc5dc88030b16 0x9a45a2820b0506 0x20a434086b50586 0x8fc5e947df940a)) (q (w 0x335467085a30b0a 0x1f7e20184d90fbe 0xa4414781af1005 0x1a042ec85f51356) (w 0x16dc5dc49ab907e 0x26ac4fc82690416 0x25d407888290fbe 0xfbc21684030eba))) (q (q (w 0x268441f86b50fba 0x18dc32284a5105e 0x249c239862b1276 0x20f407483a710d6) (w 0xf0c1da882d04ca 0x155c3298833077e 0x1a0c35640e98752 0x179c2d083a684cb)) (q (w 0x16dc1cd8b6288e7 0x145b344a588e6 0x1f7607485570ca6 0x1f7e3298c9504d1) (w 0x194c31682cf04d1 0x268432284a49343 0xa142e68ce10fbe 0x194c2c482451066)))) (q (q (q (w 0x1f7407487c30aae 0x1c9e39386ce894b 0x26ae41985a11851 0xa44d58c39027d) (w 0x316c17f87c316ce 0xbe441986451676 0x1f7410887df1342 0x155c32980e90b12)) (q (w 0x1f7607a82d485f3 0x249c32585a517dd 0x2e2c41987dd0c5a 0xbe46708263094a) (w 0x155c3298589048a 0x2d9a252c0e90f86 0x1f7e32982d5000e 0x98c3ef84a50c69))) (q (q (w 0x162412282f919c2 0x3a43e185570ca6 0x155c07487de85f3 0xc4c18a8712894b) (w 0xa7c184805304be 0x1eec4eb87390536 0x32c3f182ad0c06 0x209c3388b671962)) (q (w 0x18b416184a5064e 0xe741f183eb0c96 0x20c4411883d0b6e 0x91410c858b0b72) (w 0x3a43e186530b12 0x20fc41c86b70bb2 0xa44145826f0422 0xbe42e98ccb0bea))))) (q (q (q (q (w 0x19c456744a58aae 0x20bc22f85d707de 0x194c320862b08de 0x3a43e185a5074e) (w 0x20cc2ab82f91996 0x4fa252c83f094a 0x16245b380330052 0x31cc49382ed05e2)) (q (w 0x129466a847319c2 0x194c2c482451066 0xbe42e980e90f86 0xffc21c40e98aae) (w 0x20a4341883e85f3 0x21c20e843688e7 0xbc06580cf033a 0x21e121822d000a))) (q (q (w 0x21e04380370459 0x90e35c86bd120d 0x12961b58153181d 0x16da2d2c35d0695) (w 0x24dc2bc471387c6 0x200c2268bb08f77 0x73c0f581e70fc6 0xd941b18ce08fbf)) (q (w 0xfc08c81409343 0xaec15a8ce09357 0x281e074883a940b 0x127450f4a41906a) (w 0x287e33d8ce70cea 0x18d2574c39b197d 0x16ac6734b358c9a 0x284632a8a10968b)))) (q (q (q (w 0x2ec6289850d19e1 0xc8c1af86c3070d 0x2fd61ef804897df 0x17e462983150cd5) (w 0x151c34e869f088e 0x247c37087c09813 0x107620e81ac981f 0x3192614c14b1011)) (q (w 0x50a64ac2b30572 0x4446334cbf81fa 0x29fe2b48a7e98cf 0x338a2adc5690ab5) (w 0x3cc63d4ce399f2 0x315602f8c5498f7 0x32125f3c65717cd 0x7ac6404c8583ce))) (q (q (w 0x5e11a80169903 0x2fba11ac09f07a9 0x1b145ba43d583ce 0x2f1e3618bc696eb) (w 0x2a42599c53b1665 0x19541794a918d6e 0x1f9e00787e685e7 0x2a2a1b4c68306d1)) (q (w 0x14f46664a8b8d6e 0x77e08a81de97df 0x25aa5bdc53b16f5 0xe7c552453b8a76) (w 0x2a9629e8c0492d7 0x347a509c6551425 0x285459d4c058d0e 0x1d961c887649677))))))) (q (q (q (q (q (q (w 0xfc231ec5670c79 0x1adc65943f1871e 0x276635f89d89967 0x2d12666c20d19f5) (w 0x1aec6074b458416 0x2b861098ae0981f 0x26c242fc39b10bd 0x194c62c49b18aca)) (q (w 0x314e2b28c5298b3 0x1642112c1ed0449 0x14f408345918ac6 0x129634484a4820f) (w 0x2dc23efc6bf0fbd 0x195c5a34b718d76 0x266e32b899a968f 0x2dea2c7c6bf0b1d))) (q (q (w 0xdb429d4b7b8d02 0x14ee32a8c4886db 0x2132552c3711549 0x1c666484d8cae) (w 0x2d163608b449893 0x2dda5afc1e916bd 0x7843ef4b778cfe 0x1d1635b87448fbf)) (q (w 0x101a3bfc6bb0efd 0x2082666c0690a0a 0x224466d4cfb83a6 0x249c325862c9123) (w 0x2df60168b7c99b7 0x347e00280070305 0xd8c07d81631a09 0x144c28640fb8016)))) (q (q (q (w 0x2d460028b509a0b 0x291a692c3ff07b1 0x1e5c2a94a478736 0x15ac2b686169a4f) (w 0x16d652385b49a53 0x16da523c06b0d91 0x241a5c9c5851726 0x722695c8f30b1a)) (q (w 0x18a45324d2d82ca 0x1ac13f82689a5f 0x3222698c9f91716 0xeac56e4c8983ba) (w 0x174c66585f49a67 0x23bc2c689029a6b 0x23ac2c688f89a6f 0x3400787929a73))) (q (q (w 0x1b2269dc8e50012 0x144269ec0050806 0x1a7a69fc5550c52 0x14326a0c69d18a6) (w 0x3c66c4d439216 0x3c0fd4cd991c2 0x35162b48009001a 0x199a6a3c253068d)) (q (w 0x11d43154d498b1a 0x11d458a4d4b8caa 0x51c36a4d4d8caa 0x5cc2874d4f8292) (w 0xd6c15c8ce09aa3 0x1f8c1c3838b06ba 0x2d026a9c1cf03ae 0xf6c54a4d55880a))))) (q (q (q (q (w 0x10da6abc4cb099e 0xa2c2e94d59876e 0xab43f14d5b9a6a 0x16d62da8ce69abb) (w 0x1a72682c45f1a09 0x1f345a6c4fb169a 0x1a044ab86e10efa 0x35862c685789abf)) (q (w 0xd7c401831f1aa5 0x354e1ae835b19c2 0x358e1a786250d61 0x20f26b2c6550d61) (w 0x29fc03780710b22 0x124422b86b10fc6 0x5140c9819505d2 0x153c2e585791ac6))) (q (q (w 0x3a441a88231056 0x175c1a0895280df 0x88c037845307fe 0x20ec41780e9106a) (w 0x176434f86a10d02 0xd44419861719ce 0xd6c67082bb104e 0x24443c786f506ba)) (q (w 0x152c3c289df0f06 0x1ae43628d53087e 0xd7c401883f0a4e 0xd042ea406f88d2) (w 0x20dc41783ff12a6 0x182c4ab867f0d02 0x152c4cc806f0b5a 0x33843388833087e)))) (q (q (q (w 0x1ae4234835d06b6 0xd7c401883f0a4e 0x2c7a037c6c51aa6 0x19fc41b807187fe) (w 0x359441684d9125a 0xba6338883b0d72 0xba441786810f9d 0x16ac2d185d9107a)) (q (w 0x1bc30e861b0b5a 0x1ae423483510ce2 0xd7c401883f0a4e 0xd741ad8ce10576) (w 0x1ac2037c6c51aa6 0x172e41d82e98c9a 0x1a8634086e116b1 0xae40438311146d))) (q (q (w 0x1f8c33580711582 0x10fc226891b106e 0x2c7441787870cfe 0x13643e28549125a) (w 0x163441d8d65105a 0x19c46a985cb107a 0x11a41ae835b19c2 0x200c41f85270d72)) (q (w 0x20d4037883906be 0x1f8c0438a368b97 0x10fc22680711582 0x1a0458e8837105e) (w 0x20d441c883f0cfe 0x3022043c4d9094e 0x1b843c187c10f9a 0x20ac26c80870deb)))))) (q (q (q (q (q (w 0xd4433888311046 0x209c41c883f0d72 0x1bd635c86f4810f 0xffc23a8b171a1d) (w 0x2c7441b882f087e 0x20ac37a867f0d02 0x19c441d88311046 0xffc23a8d0e8deb)) (q (w 0x19fc3408837105e 0x1b843e68d408f9f 0x134426f89ab0f9e 0x20ac043882d0dea) (w 0xd6c670822f1046 0x20d441c86b906ba 0xdf41bd8377104e 0x149c361883d1076))) (q (q (w 0xd4441f835f1006 0x1bc23485cb0ce2 0x20ec0748836810f 0x2a2a37ac67f0b97) (w 0x19c407488370fae 0x20ec37a85270d72 0x11a40378839010e 0x20fc1af880306a2)) (q (w 0x2b7c324867a80df 0x21e190864f0b4e 0x1eba074c8490c5d 0x2364007800d0012) (w 0x3c00481f68b4f 0x1f3e48a85788c93 0xcea3ebc14b1021 0xdac4f549158d0e)))) (q (q (q (w 0x1f5e0ad87d693d7 0x28de438825d10fd 0x21425acc6bd0db9 0x24604c7910a36) (w 0x24ba687c00d001e 0x56c4014d418d7a 0x5344054d5382a6 0x359e00680109ac7)) (q (w 0x3400780090f01 0xfbc2e348d591aa 0x2fc65f8870a9ad3 0x35ae442822311e1) (w 0x21c26b6c4570c39 0x35be32a888b021e 0x11d45658d570a19 0xf741f389b49ae3))) (q (q (w 0x3b420081f89ae7 0x302c2508d4d0c5e 0x35c45478d73074e 0x11d42868acb0caa) (w 0xdac35b82649ae7 0x35d6087830c84cb 0xa7c14d805304e5 0x35de188838284e7)) (q (w 0x2c3a6bcc1e30711 0x24242654b0f86d6 0x175c697834e9af7 0x34be5a0818104ce) (w 0x35f61d4808914d9 0x7246bfc02d038d 0x360e0448d249b03 0x183e2e9860f1ab5))))) (q (q (q (q (w 0x35c6c2c2c7061d 0x178434d4d8786d6 0x18b43cb86370dae 0x1acc357854f0aa6) (w 0x1abc4848cba9b13 0x10a621485f49977 0x30f22fac6c11a2d 0x2042974c3d8d86)) (q (w 0xa7a68bc1ab034e 0x15ac3394d8b8436 0x88c4754d8d8ade 0x363e14f896f10fe) (w 0x132a6c8c5db1809 0x364e35780f501da 0x2bea6cac2b30711 0xa2c0664d978d5e))) (q (q (w 0x23c4164d998522 0x367623486e09b37 0x88c43a4d9f8d66 0x10d41d4857b1b43) (w 0x1acc2c68601087e 0x369636288ba9b47 0x11a435689371b46 0x1acc67e8d9f0f62)) (q (w 0x368e1f788c10cfe 0x17642dd85d11171 0x2d922ddc3ef0a9e 0x1b3a6d3c43f10be) (w 0x230418983150bc2 0x22cc1d78021061a 0x180c30383cb1096 0x26743cd87b10af6)))) (q (q (q (w 0x1acc14d87190e2e 0x163443a822319fa 0xb0c49c4021917e 0xc4c4608cdb0c76) (w 0xaac15386d705b2 0x212c459858d0042 0x88c67e86b30d5e 0x2f82010c8bf10ea)) (q (w 0x1a7c13c89398c76 0x147c3aa4be18d3a 0x7240b289949b53 0x1a9e35381c69b57) (w 0x1d9634e86390ec9 0x13744d882330535 0x1a4c3338c0f05c2 0x2b6412980df0eca))) (q (q (w 0x22c42e98519159e 0x11046d385d90b76 0x227c3038603088e 0x22e42a7884b1166) (w 0x230445f858d0bee 0x1df435689b90f6a 0x246c57b89df12ae 0x11a42b886b30fb2)) (q (w 0x11045d545bb9b4a 0x137426f8bd88d27 0xcdc44547658cd6 0x26c41c182db06be) (w 0x303c12984df03ce 0x18042ec86910ba6 0x147c458880f1b4e 0x212c5f085190a4e)))))))) (q (q (q (q (q (q (q (w 0x1b7c2fb88b90a9e 0xa8c57b89df0e16 0x1a4c3b282370622 0x1f6448d86ad0f6a) (w 0x36942c688c108d2 0x22cc3598571117e 0x1d525d5c5bb113e 0x24e460784dd09be)) (q (w 0x2eac17082770406 0x16ec3498765046e 0x1ab43ec87b51236 0x1acc42588b3113e) (w 0x11a445f8da50b1a 0x94c4dd45bb9182 0x1e5c39787530042 0x22f42a988b10f2a))) (q (q (w 0x153c46085bb0d02 0x8667e8da51172 0x8c42ddc30910e9 0x18b413b82c30406) (w 0x18dc31d87551516 0x19ac33384dd0a7e 0x1abc42588b3113e 0x110422388bf0d66)) (q (w 0x35a23a9c46916ee 0x212431a493984a6 0x26404e899512ea 0x15ec44583a90876) (w 0x368c2e3829504ba 0x24dc3d487ef0c06 0x1ab421f844d0f6a 0x19fc2ed846916ee)))) (q (q (q (w 0x153c35986af1182 0x163401088bd0b72 0xb4c5e84021917e 0x148c2c848498d5e) (w 0x33f40108da48b23 0x14e029825e8043 0x97e291851f0ead 0x34d2010c6c30041)) (q (w 0xa7a5d5c26f04a6 0x36a2029c29b00a6 0x1e5410b4bd18a46 0x103c2478bd497b3) (w 0x2a2c34d860307a2 0x2f5633f85db1522 0x89a5f0c63b19ed 0x35a614d829d0036))) (q (q (w 0x368e0b582cd0691 0x18225bfcb7f0535 0x367a6d4c7650882 0x1d926cfc8c10d06) (w 0x151a6d4cda90bbe 0xd5436b4c97992e 0xb0c16288bd1b12 0x16642c282190612)) (q (w 0x15446d487970b16 0x22dc2a786af1096 0x1f043e6870b0e72 0x1b0c45f8d9f0f62) (w 0x22cc01086c51176 0x230434186b3113e 0x176457f4d8988d2 0x94c12a85d317c2))))) (q (q (q (q (w 0x16645e887111ad2 0x36243ca87970b2e 0x212c45c85511b52 0x1f0413289b90a9e) (w 0x22fc3418d9f0f62 0x22cc35980210d86 0x11a436288bb113e 0x2dfc30147119182)) (q (w 0x26e438885db04ba 0x153c35986af04ca 0x22ec2348021116e 0x367c3d888c10d8a) (w 0x197c22386088e23 0x178434f869b17a2 0x1b5a304c68306aa 0x21d45bfc3150626))) (q (q (w 0x1e543cb86091ad3 0x212c459889f0aa2 0x22ec46080210d66 0x1ec436188bf0d8a) (w 0x18263888d9f0f9a 0x197c1018bd115fd 0x180c22383550b32 0x176c5488bd512f6)) (q (w 0x1ec43e687110c12 0x22cc44f86831b3e 0x11a401086b31096 0x22fc36288bb1182) (w 0xf0c58646098d86 0x82c66d87119a6a 0x1abc2c48b93041a 0x153c3618021116e)))) (q (q (q (w 0x3641654b0d8d8a 0x14c184830d0402 0x22f443a8b0d0432 0x1cb438a87170e62) (w 0x22e401085510f2e 0x22f2396c6091116 0x267418482c319b6 0x34d4129829b0e32)) (q (w 0x21d45dc820d0416 0x36a42c585850432 0x22e439687b10f82 0x1acc35788b3113e) (w 0x230401088b70a9e 0x1b0c45f86c51176 0x10e403489948e5b 0x94c044834b193a))) (q (q (w 0xf0c10c829b053e 0xd442c585850b06 0x2a445ea8603087e 0x1c2c3d887cd13ae) (w 0x227c33f85db0dc2 0x153c35986af1166 0x23042348021116e 0x182444586c51176)) (q (w 0x2dfc5d5829a97ab 0x22f458688750432 0x22fc42588b30e2e 0x15443cb872d0d86) (w 0x222c5ea88b90042 0x2c36362854f0c12 0x21d430185e116fd 0x212c45985850b16)))))) (q (q (q (q (q (w 0x22dc2a786b30d5e 0x1b1445d88c10042 0x14a6c4c6c3117e 0x160a029c29b1756) (w 0x99c2c58995006e 0x9bc2f08d350c06 0x22c4424887516fe 0x26e43568681117a)) (q (w 0x1ec46c4821900a6 0x1cb43cb8715161a 0x222c5ea88b90aa2 0x1abc42588b30c12) (w 0x8445b854f0d66 0x1b1445d88c108d2 0x1c42029c6c3117e 0x8642c48b930416))) (q (q (w 0xb6466d82c30612 0x21d415582a70dae 0x22e42a888bd0f2e 0x1b846cf867f1116) (w 0x1acc357884b1166 0x11a401088b70a9e 0x1b0c36288bb1182 0x2dfa304c73100a6)) (q (w 0x15443cb8875054e 0x1b84304867f0e23 0x84359884b1166 0x1b1445d88c108d2) (w 0x182602986c3117e 0x265238ac6930ec9 0x222c5b18849080a 0x1a0434188bd1162)))) (q (q (q (w 0x19743aa8aff0812 0x2f442a3803709ba 0x17ec2ff85850b06 0x1e5438a858b0b2e) (w 0x22cc44f88b90aa2 0x22dc2a786b30d5e 0x22ec46084690042 0x14c36188bf0d8a)) (q (w 0x18243e087b10f06 0x23043a988bc8aa3 0x1c5636186c51176 0x2f4410182dd0b75) (w 0xa9c5f08aff0d36 0x165c2cc85850432 0x1c2c39c87150b16 0x227c2a8867f0bb6))) (q (q (w 0x1acc357884b1166 0x11a401088b70a9e 0x22fc36288bb1182 0x1f343e080530d86) (w 0x22cc38845518c12 0x1b1445d80211096 0x14c2a886c3117e 0x2f4413b8b8c8b77)) (q (w 0x165c32f8aff0d36 0x14fc3324711846e 0x2ddc1538be115fe 0x16ec33f85db0e22) (w 0x1acc42588b3113e 0x22ec46084690042 0x1f0436188bf0d8a 0x154411b86090f9a))))) (q (q (q (q (w 0x1a6a010ccfd00a6 0x2db2029c6030cbe 0x58c386453f82e6 0x16ee11185788aa3) (w 0x149c458853f101d 0x203a29fc5130a32 0x2640fd460982e6 0x11343f782f9013a)) (q (w 0x11ec542470d887e 0x1c5604e8a268e23 0x1792396c089180d 0x30cc40745e5882a) (w 0x144c28c85271162 0x1d9631d869a8ea7 0x152a542c7a90b89 0x79c4074b0d8a32))) (q (q (w 0x215633f885496db 0x199418984dd1361 0x180c2238c530cce 0x21d42c5822f0c0e) (w 0x212c44f85851726 0x22fc2fb86b30d5e 0x1fbc0f580cc971b 0xa44302843f089a)) (q (w 0x2242e98d350bb2 0x86414d829f04a6 0x230436185f7171a 0x1ab43da870b13ae) (w 0x11a435987d91236 0x2eae2ab88bc8523 0x2e5c06542918522 0xfd4219842d019e)))) (q (q (q (w 0x3425cbc5d11a1a 0x288c2148bd583d6 0x16141278589172e 0x1abc3618b930416) (w 0x6d466844298bee 0x2245ac8145039e 0x22c4150851915b2 0x174c1f783ff04a6)) (q (w 0x1b0c45f88c10ba2 0x2bdc3bd870b13ae 0x1b5a5cbc6b308d2 0x14fc12f888b12f6) (w 0x17643008597192e 0x212c459889f172e 0x1ed436188bf1182 0x266457b89df0d5a))) (q (q (w 0x14fe359846912ae 0x26543a98ab50d31 0x111c5ff8715117a 0x14fc21f85fd0882) (w 0x230442588b3113e 0x2bdc4ef86c3117e 0xa9c15586b308d2 0x10a410c82ad0fde)) (q (w 0x2eac14882ad0fde 0x2e3c58b89948523 0x2d945b085d10842 0x10a62ab884907fe) (w 0x1a0c45e88b11116 0x23042fb82910d02 0x137426f8ab08523 0x24dc6d085788a7f))))))) (q (q (q (q (q (q (w 0x11a401086b30d5a 0x1d4e36188bf0b1a 0x137c424cb7f0ead 0x1a2c58e866709ba) (w 0x181c30082a70d1e 0x24443d887c10d26 0x21d46d382230af2 0x227c3a986811162)) (q (w 0x84359884b1166 0x22dc2c688c10bee 0x15da55ac6c3117e 0x4c3d8853f1222) (w 0x1c344ca8607163a 0x22cc1ff8c171a5e 0x22dc2c680210d66 0x222c34088b114ca))) (q (q (w 0x180c34785df0d06 0x14fe45b858d0d66 0x137426f8d690ead 0x1a3c3458b1d0cce) (w 0x212c459889f0bfa 0x1b0c45f858d0d66 0xffc60b4b8f9182 0xa9c5c786010e1a)) (q (w 0x1ec43e086930a7e 0x222c6d085791222 0x1d4c34086831162 0x22dc2c68ab514ca) (w 0x230401086b30522 0x203a148c6c3117e 0xd441af8a8b0a4e 0x2c5c57589948e1b)))) (q (q (q (w 0x18244584911887e 0x2ddc64b85190a4e 0x1c3464e834b1222 0x171444583ef04a6) (w 0x277c4cc8d910b86 0x1ab457b89570f52 0x84359867f0bb6 0x1b0c45f88c108d2)) (q (w 0x2e341298cc28c13 0xa8c46086c30c1e 0x275c30488b90522 0x246c35687b50e16) (w 0x2eac23486b30fb2 0x22da307c6091172 0x10a2307c60f0ea6 0x22f430488b90bee))) (q (q (w 0x1a0c44586811162 0x14fa214c8c10c1e 0x2ad42c68da1128a 0xa8c3078429116e) (w 0x8430488b90522 0x8636188bf1182 0x34ba148c97b0405 0x5945594429880a)) (q (w 0x18262008c5a8a7f 0xc22307c3ff162d 0x100421c470d8e72 0x846d247538132) (w 0x55c363402199fa 0x25162cf8ade9223 0x9922f1c7050bc5 0x1c1634185db150a))))) (q (q (q (q (w 0x2b62542cc4b0e15 0xfbc1ff88b102b6 0x179c1fa85d4956b 0x4440b181c4971b) (w 0x18d4493847c838b 0x1a7c2e084fc971f 0x277c3bd8b4c8b83 0x2e5e1b28708969b)) (q (w 0xd945d5c31f0e11 0x2b6a5f0c3890716 0x2f84603c3630632 0x80a5f0c02103ce) (w 0xd8c5cb4c4b97a2 0x190c18d8676972f 0x1adc2268b0c9987 0x334608586c6961b))) (q (q (w 0x35400c83cf1475 0x1a74209804d0922 0x6ec0dc85490a96 0x26643e681950326) (w 0x1d0c39f86f30dfe 0xd5c0a585270672 0x1ae429b868306d6 0x35614481a6809b)) (q (w 0x10e20cac51b18ad 0x31f2209c90d16a6 0x1aec6a4449183c2 0x1a2428d86dc8de7) (w 0x1274570473f86d6 0x17d44a28a1f0cf6 0x8445a88bb13fe 0x1d0e32d8a53116e)))) (q (q (q (w 0x27e419f85d914ad 0x15f41e6859c867f 0x361c587459d8af2 0xdac3858739058e) (w 0xcfe2ab833e928b 0x155c698860d1771 0x42c18a8a3c8c1b 0xafc6b649ff820a)) (q (w 0x86c13c8a3c94a7 0xa74150869f0442 0xf6428780890a26 0x5140ad81571162) (w 0xcdc1b4833b058e 0x212c45a88b3113e 0x164251ec68306d6 0x1a7c4bd85790c72))) (q (q (w 0x17642a782230d36 0x317c2ea85d7116e 0x2ad451e825304aa 0x1ae4341884b113e) (w 0x255c3be88bf10ea 0x1f3438586df13ae 0x1a0c3ec879b0dc2 0xdac46086b908d2)) (q (w 0x1fbc0f483888b23 0xa6c15082a3011e 0xdac01088b70446 0x6ba52bc8751116) (w 0xf6423e849910d6 0x29bc033805d12da 0x155c62f89670016 0xc22570c8b50ca6)))))) (q (q (q (q (q (w 0x96c194830f13fe 0x2b8445b8a570446 0x212c459889f156a 0xd541a8887506d6) (w 0x23041ab880f06a6 0x1df445f85911116 0x1c2c39c89d712ae 0x230435c84690d06)) (q (w 0xe2a2c8c88b06d6 0x1fbc18681e90622 0xa84151808f036e 0x8445b82230536) (w 0xe9c52f8bac93ff 0x176c2a788bb124e 0xfbc1f985c70b92 0xb0c01088b5147a))) (q (q (w 0x22c44608683066e 0x9741b5891502b6 0x27fc51ec6531172 0xdac48a814b101e) (w 0xe224ffc8b904ba 0x9741b5829b0546 0xb1c5884a5786a2 0x2f825a9c36b02aa)) (q (w 0x1c2c4eb896f0546 0x203c1b586b90d06 0x86c52b4d0d86ae 0x1b1c3f786cf03d2) (w 0x34340488093011e 0xd5c1aa880f16a6 0x22e412e836913fe 0x212c459889f0b22)))) (q (q (q (w 0x1ce44eb88750042 0x1b843e6870b0dbe 0x1ae43418af70f3a 0x222c1b584691182) (w 0xa840db830e8b23 0x20b42c888bc93ff 0x22455a83d88b23 0x56c4588145116a)) (q (w 0x1b3c153874294af 0x88410d83230d8e 0xa7415082a30446 0x22cc44f815714ae) (w 0x1d0e460836b1096 0x1b3c2a982390af1 0x24c36a86c70f2e 0x88c14d82a10122))) (q (q (w 0x222c55a8ae09a1b 0x34be18381be95c3 0x203c6868ae1116d 0xcec1a8835706aa) (w 0x22cc44f85b90e86 0x255c3be8b531096 0xda43ec879b13ae 0x1ae4341870b0dbe)) (q (w 0x222c460887506d6 0x176c2ee82b08e87 0xc3434d8723046e 0x23c0db86370d96) (w 0xa6c150862d0126 0x34362b882230ab2 0xb0c6868a3d116d 0x227c48a833702ae))))) (q (q (q (w 0x1ae4341836b1096 0x28f645c88c10c9a 0x1fbc0f483230705 0xa6c15082a3011e) (w 0x2446978b109a1b 0x86c36786c702ae 0xd544078d0d0442 0x1d0c51e835106ae)) (q (w 0x1b7c3e6879d06d2 0x2d4c37f89d70e72 0x255c38586e115ee 0xdac42588b3113e) (w 0x1ae4445868310ea 0x55448847439182 0x203c1178b969223 0x73c0e98aad0706))) (q (q (w 0xcbc0df81bb0216 0xdac42588b3113e 0x17ec2ce4a3d88d2 0xb942a9869b0af2) (w 0x1b4c3d186cf0f2a 0xc2408582370d8e 0xa8c1918a3d061e 0x212c459889f053e)) (q (w 0x95412d825d0cb6 0x1ce44eb89570dfe 0x1e6c37087cd0e16 0x88c4a2836b0fb2) (w 0xb9634186b908d2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,145141507874825),(16,17248731222),(38,2535548808413768843689140559274013),(41,517290344804090521748420257033196610723888),(55,103916399476766),(56,8671005662968670716104),(67,9445854495102916264105),(106,56826044448500371395133588),(116,74357941011911029367914643),(125,54710239738186688332193936),(131,67962582269071984779177599206112215050),(195,981886983952629915),(196,125903880405126),(202,12765570287405265018909),(209,121508719665298),(224,17248280630),(226,720663362090983566),(239,10671497351),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(257,14905419600110310195234),(258,92918531571846),(259,95117554827398),(260,99515601338502),(267,23757373539),(274,255045873673483131460744527882),(275,10847144912192706764806),(276,11275657350),(277,15436415143),(278,15436406918),(282,80274080784414),(289,2031745),(303,15053106169082238533698),(306,1909594969065898043),(308,102266125508746),(309,128654404575370),(310,128655344099466),(313,3367548648892281095422663763574547942759088134),(318,18112759891526742782501742838389424141),(328,67133721412309223028738880079508340770),(356,1378131176279400466),(357,1378133375302656018),(362,102266662445202),(363,133052988022930),(370,338956796837698198207791873916929141104654),(371,4237315833064344102634289852899956437501411394),(372,17181909235),(373,127243722429311588778786836),(377,1094498968963571893),(380,129207314808974),(415,517271738066613282973536019302514810634300),(436,11585118260682304167978),(438,10551947470165694996494),(442,1515583),(460,14794739153262386675778),(471,1468220762355195910),(472,1468229558448218118),(476,9076838534540707831958),(490,16711639197),(492,1026941125120966798),(504,32040223946946570214768650),(521,1080985420160958606),(526,66498484158208914712928410),(532,1058472370967634059),(562,1522263958689046546),(563,1522266157712302098),(564,95),(566,135254360367251),(569,102265185591326),(575,599229175598864247485581377675),(584,140749300899999),(591,977380085656101010),(594,38689094629935189449990173),(607,9113750043683974733978),(625,1121521666105204940),(627,102266125508763),(631,136904500256972),(660,2515266406971510306941989988876316),(669,1094495120471548105),(671,720663362090967179),(680,87971601817747),(681,23757406307),(682,16242262243),(684,15705358563),(685,16577749207),(686,136355885326525),(711,1657386792527913033),(712,1117010367815598166),(713,13208413748962376736809),(717,14462751814677760114728),(722,102815948423322),(723,1053941280395296874),(727,1117024664621465800),(728,1117024664621465768),(729,1080992019110232232),(730,5192910949640838619587960852807848),(731,1117024664621220008),(733,1612345848116297783),(736,4237612559786820511574042027233526084966637594),(737,13356005721448725102666),(741,127004197077022),(753,2271899778577775211286597128749090),(754,2515288693821595332952751874785324),(759,131957302051020),(760,131957302050988),(761,75264524655623515829674192),(762,1121528814205984944),(772,986404330495336599),(774,609139950464337800419245170856),(775,129207314808967),(798,36272091504896278249619508),(799,931043344366755122988261769300),(803,77380440041889244422537397),(804,8412526040113959207050),(805,136355885252788),(812,614092919658015431038439407794),(824,1294399),(841,13577380167729594302541),(848,316950433268988321585116463164),(850,837748703111888945),(851,846779545021571226),(853,1108003720128544903),(854,1909596618937319486),(867,14351864145614343323654),(868,1035945575596540038),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,289708194478321370379007049746),(873,14942159955973048975366),(874,15089733908562725388294),(875,15089887040847405711394),(876,15532964688485360787494),(877,2941239),(878,38690127656611066598113312),(879,3547451),(880,1860057023036244030),(882,3350793),(884,3481873),(885,3514641),(886,3547409),(888,3416349),(889,13872496542763753201720),(890,1040418383730794526),(891,3383583),(895,3514655),(896,316949525762822723192563613710),(897,14499591230488700059682),(898,37783101309056862575353898),(899,14499591248083033849922),(900,963869287847886934),(901,1945625415956283454),(902,15975159621799385645094),(904,1094495670428459155),(905,1117024664621293736),(906,127007552839815),(907,3383599),(909,1364661064025489470),(911,316946806048744553038219624462),(915,11326751249810657181730),(918,13959258127),(919,3187043),(920,3383607),(921,1058448728715903115),(924,3547447),(926,3350841),(927,38689094625425541501812765),(928,3416379),(929,616567589703705150383324479519),(930,309519165923712735831820468238),(932,80273610948675),(933,3187015),(934,13097638698481107927106),(935,8412566572510404124811),(936,3285347),(937,120410483073163),(938,14942313105852063088706),(939,15052993570294320398402),(940,80273610948709),(942,711649014735487006),(944,134705946779861),(945,32039338462675541940060166),(946,940873120095352201166553841717),(949,3383639),(950,2842967),(951,3449175),(953,3514711),(956,3383643),(957,3416411),(958,3514715),(959,4103505916690493054526937070523963172245274690),(960,1035908187906162790),(965,3023201),(966,1080944184179867760),(968,702641815480746012),(969,1116972981198831736),(972,2941281),(973,3449191),(974,3416427),(978,129207784661101),(979,6235720152578331345032),(980,3481963),(981,1153054008375771281),(982,2271899778577775247328590166507564),(983,1053922586415644778),(985,13909421554458960920656),(986,3481969),(987,10551929453568162258970),(988,986376289995956366),(989,1914087023150120998),(991,11585118287070851473434),(993,1094503917638443206),(994,562999987106463776),(996,38690127629586719383674911),(997,4612095889978104741919),(999,1364647868610920486),(1000,911162559152480552172523331664),(1001,1661898639431942206),(1002,3088727),(1003,981870484633411611),(1004,1891582220427837502),(1005,5192910949640727921108022722134216),(1006,116010960453811),(1007,12987232976158591795230),(1011,1026919683100868776),(1027,284383374490721734512147088713562060227569061898690594),(1042,1053945129088532618),(1057,13356465093558519021610),(1059,837749804301860922),(1060,20106601885204116591857456178595725346),(1062,127008761372806),(1064,981864992377716826),(1066,316950433158366405036788400176),(1067,7822338331537795268742),(1069,11326598117525976858630),(1071,1035948325181456589),(1073,86441553801710807428620317),(1075,133050705985670),(1077,1108019114164330709),(1079,98967590600828),(1096,837768498281513018),(1130,1035926881885814886),(1156,98416425255046),(1157,125359158403281),(1158,13557637262),(1159,11142112670088564039697),(1160,117570471193471488694116358),(1161,1400653571791568910),(1162,94904624722236330264051738),(1163,770202407363797126),(1164,129206374768782),(1165,3449209),(1166,125358889951436),(1167,13872496542763753201752),(1168,8486484160886587252763),(1169,2892063),(1170,3088695),(1171,1108019114164265138),(1172,316949526759190131641443401784),(1173,316949525762957863620400627738),(1174,38690127656611067134984224),(1175,38690127656608867574857760),(1176,36574286196931022469922886),(1177,1080990364070625361),(1178,1080950781651853342),(1179,3481959),(1180,13356357034106503921771),(1181,129207382008018),(1182,614092617278932528298211213510),(1183,1108004270019051655),(1184,9076838541137777180814),(1185,1026940026280788110),(1186,316949525762813730838326591507),(1187,1026937277300441233),(1188,125358554357905),(1189,1026937276897755275),(1190,3547423),(1191,11142297325370740178986),(1192,103366643630123),(1193,8412701700842472407194),(1194,1080983767806247005),(1195,1927611017446801470),(1196,2482463),(1197,87971601735822),(1198,10671571086),(1199,110514207334542),(1200,10738720903),(1201,9076825023191331684487),(1202,128657491705979),(1203,1058470170803519626),(1204,990912328638914707),(1205,9187586567272771813577),(1206,9076892583233458749586),(1207,11142315339769518096398),(1208,91280762281327490861613070),(1209,896295497529737232),(1210,1094477525801844870),(1211,30225137972940911122120722),(1212,136355885252793),(1213,14020088512500382261301),(1214,1657391190910009385),(1215,1108003719860527254),(1216,77380144830940267289305264),(1217,91579599102934788543299598),(1218,102266997989522),(1219,914316493377454108),(1220,9445854497302006915256),(1221,103914385932346),(1222,103916264439862),(1223,716158662817660982),(1224,17181761751),(1225,118208238706830),(1226,963850593868234838),(1227,972865490375475257),(1228,3514721),(1229,127008761372838),(1230,3449143),(1231,2596381189803045075185964910067734),(1232,851272699154243614),(1233,707150362641645626),(1234,316949525689166382076667363354),(1235,119859250683962),(1236,2580767),(1237,7969961814928823419015),(1238,80273610948732),(1239,6862904954082770862138),(1240,2535581007851665260734022372622370),(1241,127008023118026),(1242,1094495120471548102),(1243,1612398074918617126),(1244,3481903),(1245,129207784661162),(1246,1108019113426067606),(1247,986376289995833483),(1248,16712130646),(1249,8523422700980582056135),(1250,94907281323600021660590106),(1251,10588710351726105116694),(1252,2810143),(1253,1906764406486890646808698917437462),(1254,10588710352276196573206),(1255,140749636501664),(1256,963857192078991494),(1257,80273610948662),(1258,38690127656594571776016398),(1259,3547439),(1260,4612194984013112516634),(1261,136353803870262),(1262,2892119),(1263,3416445),(1264,9445854497302812221624),(1265,87971601793163),(1266,102815075917963),(1267,103916399698044),(1268,64684431147823790921138262),(1269,1523775),(1270,14315123807345938333762),(1271,102815075917971),(1272,135256239546546),(1273,102262970998838),(1274,103366643826827),(1275,1589804756543782926),(1276,1094504467595583658),(1277,129206173646957),(1278,118211460276366),(1279,6288294711656125772187620891418651),(1280,1153054008375877792),(1281,936857584748593286),(1282,1085466478122352670),(1283,129208119705630),(1284,120960977617035),(1285,13208413754460270542886),(1286,940873120095352198417707663405),(1287,986406526632845459),(1288,1094498968963571890),(1289,8966135553749580988562),(1290,135256239546578),(1291,28411527819529241829228558),(1292,633900262407324427256386158760),(1293,16644964481),(1294,136354811551958),(1295,42540346794247963052697916861238870188),(1296,129206173802669),(1297,131957301846188),(1298,131955691233424),(1299,127007552815239),(1300,8634116677871190278348),(1301,10671571094),(1302,6494024117452704669832),(1303,87421711761558),(1304,118208171581594),(1305,8080646800016091431062),(1306,7932847631706153353351),(1307,128655343140907),(1308,126458467663911),(1309,2028448957264014187361744988487686),(1311,15200693644016407478328),(1312,129203220299806),(1313,13288718417),(1314,135799350411280),(1315,8486466138244425801862),(1316,16576725078),(1317,837748149664858128),(1318,16576593974),(1319,11142315339769518014478),(1320,977373487780929670),(1321,140753663492241),(1322,114359343890567),(1323,7018295619364085518158045395509263),(1324,121510196510876),(1325,990912328639144095),(1326,986403778591932555),(1327,132506453704913),(1328,129758144512219),(1329,1612345298024710199),(1330,16242229475),(1331,9076770979995400331402),(1332,87971601760391),(1333,129207784136843),(1334,129207314727054),(1335,129207784038539),(1336,1657395039200673809),(1337,108862389870731),(1338,1153022671824773280),(1339,129204025663563),(1340,7932897181747951812743),(1341,10551947470165694996502),(1342,94018982895755),(1343,16712130787),(1344,986406529451647123),(1345,8412683686993852940435),(1346,316949525762822738587605614618),(1347,118211459817607),(1348,316949525762822738587605680170),(1349,14020088508102268911676),(1350,990912325216297107),(1351,1094495120404332698),(1352,13577366650333239574576),(1353,127008023068814),(1354,1026942225639637192),(1355,74357350617011035043405974),(1356,132505581207753),(1357,633900262407324427256386420936),(1358,134704738697353),(1359,1108003719927218311),(1360,111063963263111),(1361,1026942225236975816),(1362,10551929453568162258958),(1363,6288294749438710144521720117379094),(1364,5192913427032332746305430307406024),(1365,77380440041889242476322985),(1366,16616688732438838669006218255830958086),(1367,1053962173532438726),(1368,30226318708690562383929350),(1369,720663361889640587),(1370,856725539473506272691500834847),(1371,12987016786332369551377),(1372,108862054187147),(1373,1094495120471548054),(1374,9445818461907918127308),(1375,9076892583234062950554),(1376,129207314809030),(1377,1108003719927636118),(1378,79168461332495),(1379,10589007610744807292960),(1380,2596381189803340223091144262893590),(1381,120410617782426),(1382,102816283861146),(1383,562999986703908926),(1384,1108012515953549478),(1385,232749654376493142173167042574),(1386,986391685037965471),(1387,9445854494553160679600),(1388,1558314196654440474),(1389,140750106329245),(1390,2028466291749516060052333485178886),(1391,9445854496202495418552),(1392,470991175885889050093710468049857048920095),(1393,316939249376847164780711198742),(1394,86441664356061815668711446),(1395,127008023134358),(1396,1153054011463114894),(1397,13959913611),(1398,132504708325518),(1399,10671538321),(1400,232759326963731764560974307354),(1401,1153022671019311249),(1402,9187573055923462799573),(1403,1873567821918355518),(1404,316950433490349248268661424157),(1405,1153016623101354129),(1406,140750039220381),(1407,316950433490448338457727828030),(1408,6789122477538799657095),(1409,124524082349806706056069180),(1410,1108013067185963143),(1411,55919313131749508331454604),(1412,75264709168105747360973009),(1413,2015473),(1414,106390084321064235808587793),(1415,38690127656593473002684442),(1416,316949525762822738037245820954),(1417,316949525762822736388313989142),(1418,1108004270019068039),(1419,13960298631),(1420,1108003719927644295),(1421,15680308985535077679152),(1422,309522188754919247798531194960),(1423,1035945575999684808),(1424,13356465095208189386826),(1425,307044494512725194975226642484),(1426,13208413754460270772294),(1427,316941063208415568323806494742),(1428,38689020824942297481789462),(1429,9187586568372283572440),(1430,1121530463808970968),(1431,777463220266303735857462722591),(1432,10671538318),(1433,12765561280205473407007),(1434,1121529913046352050),(1435,1058466873409683661),(1436,806232304901111955),(1437,9150693079674101858514),(1438,1108003715900186695),(1439,9445854497302812205240),(1440,986403780672577675),(1441,93694961032856553415655455),(1442,1121528814071316649),(1443,127008090284242),(1444,1121528814205984976),(1445,128654404575375),(1446,4650040252121596086284948347598748770292432922),(1447,1108013067185733671),(1448,981886983818403975),(1450,316949525762822723192563646486),(1451,140748226273329),(1452,36876702033700975416950816),(1453,140750106132537),(1454,8486466158589485056139),(1455,77379369964083836378890385),(1456,1080993118353596618),(1457,8966198612941531087050),(1458,1080993118353580236),(1459,1108012517094375558),(1460,91819019985034),(1461,2271899778577775247328590166507581),(1462,117658549403676),(1463,720663361621205127),(1464,1020139969527111784055414915152),(1465,9445813930816204701840),(1466,132503701921952),(1467,37783101309060161110409278),(1468,1108004270018576467),(1469,12765709898993713274909),(1470,1108003719927160967),(1471,123617129618052973334986786),(1472,1108004270019068063),(1473,8597155617034575544470),(1474,8929264583050610270409),(1475,1153054011597332679),(1476,74962366992199753001500882),(1477,1094504467595583690),(1478,132506923409578),(1479,74357904041852894002430098),(1480,8560118009301034123409),(1481,74962477695182193261084838),(1482,136355885252797),(1484,1040450275608019079),(1485,133053592002706),(1486,8929066403223441719442),(1487,1089973925570625682),(1488,1058449279075721355),(1489,427435531563078744922191275790020293132347),(1490,17181860071),(1491,7707632599821125231947614924537913),(1492,129205167038618),(1493,963872037163860054),(1494,9445818461907851018441),(1495,1108004270018027543),(1496,115459191160925),(1497,1026942225773822109),(1498,1153054008107335825),(1499,1040450275608092807),(1500,1108013067185963176),(1501,17181909223),(1502,8670996655769281716424),(1503,132506923581645),(1504,9187564044325960188108),(1505,8670987640872774353051),(1506,16712122609),(1507,16711549088),(1508,136905708339416),(1509,990912328638898323),(1510,1089974476467503274),(1511,1612416766616059942),(1512,14942425704639981224002),(1513,132506722107568),(1514,936845489248239752),(1515,2040054),(1516,27112816739),(1517,53199119357155448965939336),(1518,1153024321293516973),(1519,13097638680886774136866),(1520,117659556618326),(1521,87421711761553),(1522,1049465171377447046),(1523,127558852821207),(1524,87971601793169),(1525,1035947225669828810),(1526,129207314882773),(1527,12617969311018801094687),(1528,38690127656594571776049190),(1529,1103507267192979656),(1530,896308694488260742),(1531,9445854489604351524981),(1532,8412701696994047139994),(1533,846849518089057878094811643976),(1534,114362766680203),(1535,129207784571019),(1536,135255299907686),(1537,1026940026482221198),(1538,1630362445917470779),(1539,17181352093),(1540,8043483057952845250653),(1541,1026942225639629000),(1542,990912328639078547),(1543,302093943871829718097587798078),(1544,11437814525719537401894),(1545,129206576070795),(1546,9187586567821520969938),(1547,1094495119531794579),(1548,9187564044875716001996),(1549,9076892577736235860115),(1550,1058472370632261837),(1551,9445818460806795698345),(1552,136354006221005),(1553,74962477695183293041533078),(1554,9076852046439101571222),(1555,103916332540050),(1556,702593981086949403),(1557,511805950012342411480957120244380873588802),(1558,9530122311),(1559,7379494858986439647366),(1560,1121528813870399656),(1561,1094495670428213395),(1562,127008090284179),(1563,127008022683795),(1564,614092617278932528298211352774),(1565,9445854497302006923433),(1566,1121531562649387177),(1567,1153058409308422313),(1568,1067478470241165512),(1569,130306088214726),(1570,15975713567852087099430),(1571,6678442016945235722380),(1572,6789163015433742418055),(1573,2535548816574497813501294384840738),(1574,140750106329137),(1575,633900564823273794347313070260),(1576,1117024664621359281),(1577,2535600817311215543840439949131810),(1578,111611974123661),(1579,104575551798932480008347677),(1580,614091710584585833374241325254),(1581,116009685147786),(1582,111608819834934),(1583,1094503917571096746),(1584,123615100291544634567647238),(1585,70730204169233127588348042),(1586,98967590600758),(1587,87421308977206),(1588,940873120095352194018654511133),(1589,9076825023187707347079),(1590,9482653392809317482631),(1591,1108019114164297941),(1592,85765531115551),(1593,1094503917571219669),(1594,981904030141407378),(1595,120960977551507),(1596,1094478076094881962),(1597,133055739748507),(1598,140749300900000),(1599,140748831064209),(1600,16577274001),(1601,140750106304672),(1602,16577372317),(1603,1094478076094660755),(1604,1153022671824609437),(1605,1112490275178283165),(1606,103915124400182),(1607,8117414157133615882380),(1608,80274080784438),(1609,609139949910863396421443305526),(1610,98967925956662),(1611,517287686348098951916674426899430927728720),(1612,1153022671489065105),(1613,103916399558710),(1614,103366643761299),(1615,544755278406032920444406988938),(1616,11585118287072999202845),(1617,936833944778752054),(1618,12416548918),(1619,86441553689108172293513230),(1620,1040456872476901575),(1621,1067482319471353995),(1622,711654505246343185),(1623,8855495625550381531290),(1624,1108012517093924999),(1625,37783101309053561691414554),(1626,9076838540034977226887),(1627,7895922618911366922326),(1628,9530122315),(1629,77682487015805627181121670),(1630,128107064926350),(1631,7969822201690503487624),(1632,9187586566722344992934),(1633,9445854497302745120949),(1634,981872140075745370),(1635,127007552954503),(1636,1035947225669755014),(1637,129207784546474),(1638,1053963822531436699),(1639,62871706577752443885592712),(1640,963137299869344482792256454666),(1641,106390195055571873393016861),(1642,1085496717980573866),(1643,9187586568370135834808),(1644,133052987965608),(1645,9150693079674101596338),(1646,986391134678106271),(1647,120407261962387),(1648,810742502202261534),(1649,10737934367),(1650,9150693079674101637298),(1651,9445818461907917865132),(1652,9076892588182670459046),(1653,102816753819818),(1654,995415378779332754),(1655,7969898751338625532039),(1656,14631010397),(1657,837755298839748666),(1658,27381252195),(1659,30831298194872739230449698),(1660,12550668351),(1661,85770228736031),(1662,14362001471),(1663,435806883542358030672054009992),(1664,1153024321293557920),(1665,6789199049178630766740),(1666,120406858768467),(1667,136901010202784),(1668,8633787863964255625246),(1669,15385147569556775780426),(1671,68916815309192502525001821),(1672,111225898316026438285582384),(1673,7969898751338625532049),(1674,972888030498160785),(1675,539805937133561809179447034001),(1676,7490215850328657715346),(1677,8892357580805304320145),(1678,990912328639144093),(1679,837756402579759239),(1680,981871588574732318),(1681,1094503917571219657),(1682,1058471271455735950),(1683,27381284963),(1684,140753663467696),(1685,1117019159747502185),(1686,720663362090942603),(1689,17115838912022541379696567684838801414),(1690,1080993118353195178),(1691,1117025763930808425),(1692,9150639029324163661929),(1693,1116991675178483832),(1694,1058472370631721099),(1695,8634098664021563957402),(1696,36876702033698776393695264),(1697,8412701705241055862938),(1698,124806650757288),(1699,103366643826731),(1700,113643749955257346237980728),(1701,1099011914909573335),(1702,1094495120471548039),(1703,123615100178952994481725446),(1704,990912328102273181),(1705,711654509138894875),(1706,1058466323049701515),(1707,74357350617011035043365014),(1708,936859786657513607),(1709,1080993118353236138),(1710,711647913545441310),(1711,334878227961161274750054724889517603913754),(1712,13208413754460270772262),(1713,6862891406993494630427),(1714,17181860055),(1715,564555065922452710034360025104),(1717,136354877866023),(1718,1153054011328692369),(1719,9113786049380443480087),(1720,74357904050860643079897238),(1721,8966167083895043580058),(1722,93694961032856553415557151),(1723,103365905481785),(1724,1153024870512320657),(1725,74356907868128917389918342),(1726,129207313686543),(1727,720663361889624199),(1728,87971601793159),(1729,1058471271455735823),(1730,93694038682141518159069203),(1733,11142112673937257472014),(1734,1153058410315161816),(1735,91282533492993001875963918),(1736,13356005721448725102651),(1737,1157543865919889555),(1738,1153024870311002257),(1739,1112484226455019665),(1740,8744693534779314937998),(1741,963857187447382031),(1742,227057742069822),(1745,846779546430840979),(1749,529886699713699103678827380822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573315,get4 s2573315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e42be8595075d 0x1e543ad8aad0aa6 0x295c36986cb0672 0x88c4a282e50126) (w 0x22cc44f833f116e 0x94c43a80211096 0x97445c825504b6 0x1c2c36f89570efa)) (q (w 0x1f643cd86e10f9a 0xdac35c84690d06 0x1b3c1518d8a85cb 0x73c19186c70706) (w 0x6fc0dd81050216 0xcfe42588b3113e 0x9cc2a7823b0af1 0x2ad408288b70bae))) (q (q (w 0xa64187830915c2 0x203c19f82970126 0xd5c1a9832d0652 0x1ce43cd82e506a2) (w 0x1f6437f877d13ae 0x22cc44f89570e16 0x1a0c43a836b1096 0x96c12988c10d72)) (q (w 0x1d0c12e88b904aa 0x1b3a14bc88b08d2 0xd54110821b1222 0x2c4419b836913fe) (w 0x1c2c36f873913ae 0x22f2172c36b0d06 0xa5e4168591052e 0x334219fc2a90fdd)))) (q (q (q (w 0x154c2bc4591820a 0x88410d8aac8b2b 0x22da2cec25504b6 0x845d24743974a) (w 0xa8411188b70f47 0x5140e4494586d6 0x15455649ff8112 0x22c4110821b15b2)) (q (w 0x203c15187b90536 0xd441ab83550712 0x2244ff833d0676 0x212c459889f128a) (w 0x1d044ab877d0042 0x1a0c38589d715ee 0xcf61b586b908d2 0x22dc0818223061d))) (q (q (w 0xcbc0108ba5038e 0x1a0c3858739028a 0x25161b586b908d2 0x146456c8a770d3d) (w 0x2bdc4ef89570efa 0xcfc55649ff8d72 0x5dc4ca80130136 0x227c0e381cb00c2)) (q (w 0x27fc458884b1166 0xe2c188830d0206 0x2c3c2ce829f0546 0x8442588b3113e) (w 0x1a0c385873913ae 0x94c1b586b908d2 0x97445c825504b6 0x155c3068d5a8137))))) (q (q (q (q (w 0xa7c11188b71492 0xe241c382a3048e 0x21d4010809b06a2 0x1a0c14b870b13ae) (w 0xdac46086b908d2 0x222c12e88b904a6 0x3ac0bd8cb68137 0x27fa19fc1cb0392)) (q (w 0xe1a306c68306d6 0x18341a883291822 0x22414c833f1162 0x97445c89450136) (w 0x1ce40f0833d04a6 0x21d41b580210e16 0x11a414b888b0d06 0x26e45e88c10d72))) (q (q (w 0xd4414bc323070d 0xdac12e8a888653 0x742a9857c867b 0x244369433f8f2e) (w 0x256414e460d8126 0x14640ad8b4c928b 0x19c1ec49ff8d06 0x2b0251ec5d714de)) (q (w 0x27144ff4a5797ca 0x2716341836b02b6 0x1386383877709c1 0x1dde13f828b0ba9) (w 0x186c30e85ed1781 0x116622c8d1a8bdb 0x97419b45ed8bda 0x2a2603f80cc93ff)))) (q (q (q (w 0x116e2d0845b0c39 0x171a2d0c3ef086d 0x4ac064472d8e5a 0x287e50f86168257) (w 0x2ad633f86811191 0x233a42dc85b0595 0x20da570c9070a32 0x168c6b64b4d9482)) (q (w 0x1b34377816096a7 0x6f44ac82a082c3 0x1bbe33f892c8d9b 0x12ca4acc45f17dd) (w 0x216a5cbc38d0722 0x1eda42dc1f101ba 0x1a724e6c10f139a 0x17525e0c5190d02))) (q (q (w 0x1a044664c118bd6 0x334633f88f6996f 0x122686c08f0fc1 0x32dc48243eb87d6) (w 0x2b260a68ac8996f 0x152422684d911fd 0x19fc4434d1b8a96 0x1a8628c86a09a5f)) (q (w 0x115c2d582bd0c39 0x33561318cd49a63 0x2b1a324c00d0c91 0x13ea563c8630a36) (w 0x612254c77d0952 0x181a6b4c00f001a 0x88c4ea47d38fa6 0x255c2548b5493ab)))))) (q (q (q (q (q (w 0x146c56444a9925a 0x35b650a88e09593 0x361e1a389f504d5 0x1fc258dcb1b0df9) (w 0x20fa6c4c8010a32 0x5344654d219a42 0x35a41a74d8b9036 0x1a242544d698c92)) (q (w 0x1a245aa44a982b6 0xb0c5874d9f82b6 0x369634188d09b43 0x369e2b385630cc9) (w 0x21da6d4c59f0cf5 0x2daa6d6c8b1021e 0x2dae34c869d0822 0x361a544c2b71511))) (q (q (w 0x102c27e4daf859e 0x145c57b86dd0ef6 0x36c603f81ac8817 0x36ce00280070309) (w 0x35a26dac043018d 0x43c4434d698fce 0x240078d669b6f 0x14003818c9acf)) (q (w 0x2a2622b8a889b73 0x36ee4808683112d 0x6a26dec15b10e1 0x4e26dfc52b01fe) (w 0x1a246d24dc181fa 0x165639785949b4b 0xc3a15ec2bd16a5 0x1cc06449139226)))) (q (q (q (w 0x370e021813896a7 0x3716480867f11e9 0x2ad4468868511f5 0x126c251813a956b) (w 0x372616783489b8f 0x232a6e5c22d04a1 0x1e426e6c9010d02 0x373e0068009001e)) (q (w 0x374627680ff0279 0x34004800f0f19 0x37560b287ae9ba7 0x375e47d85191191) (w 0x37660ae815f0da5 0x12c233ac6430ce9 0x2cba699c4af1a66 0xa3c30b4b2f84ba))) (q (q (w 0x37760f083869bb7 0x202a6efc27f0c91 0x1a1c47b4de183a6 0xad46a24de39132) (w 0x379e00482289bcb 0x37a644d868711f1 0x37ae41b86871051 0x37b60e981d50fc1)) (q (w 0x2e3a6aecd5d1071 0x32844674def8fce 0x226c47c8907103e 0x37ce0a587be9be3) (w 0x226c483881f107a 0x37de34188949beb 0x37e6343867f1139 0x37ee35f86b91201))))) (q (q (q (q (w 0x21fa67dccfb107d 0x23d26fec8710d0e 0x20fa6ffc89704ba 0x320a700c89d06da) (w 0x19fc41f4e0386b6 0x8441604e05906e 0x7ac5da4e07841a 0x37b465687e29c13)) (q (w 0x382e548883e995b 0x27aa352c6a5112d 0x27ae33881e119f2 0x20ba4d3cda5134d) (w 0x21ba6d2c8290d12 0x2412706c8910d06 0x384644c8e0f8d06 0x231a709c6810fe1))) (q (q (w 0x384c4004e158d02 0x385e35c89049c27 0x3652563c1d3158d 0x11343ff4e1986ba) (w 0x387634488989c37 0x1a244384e1f919a 0x35146f74e2190ee 0x244284def801e)) (q (w 0x374a711c00f001a 0x56c44d4dd391ba 0x23147114e25919e 0x389e1598d789c47) (w 0x2e2a714c7f51acd 0x1faa715cc5f050a 0x149c40f4e2d811e 0x2404293881a9c5f)))) (q (q (q (w 0xacc15f8dd29c63 0x38be71789069c67 0x38d615c81e91a0d 0xe0a71bc2ad053d) (w 0x38ee0f48e398566 0x37da71ec36319b1 0x7a45da4df79bf2 0xacc5ed4bb58d8a)) (q (w 0x1eae36287aa9c7f 0x388a720c5f90cc9 0x1eaa721c36506c6 0x1a1c44b4e4583d2) (w 0x123c6154e4791ea 0x30ae6688904891f 0x143c288862916c1 0x39266fb88fa99a3))) (q (q (w 0x31bc59d4e4b9bf2 0xd941bf80d49c9b 0x38ee1b28e3a86ff 0x234644e815b11a1) (w 0x18a4727cc390999 0x15c457383bf1802 0x2bee0f48afa9ca3 0x1faa636c09d18d9)) (q (w 0x6e404787f102b6 0xd943a74e53837a 0x37d66fa88f88e9f 0x207a285c1710a15) (w 0x21a44718907009a 0x393a026c89b115a 0x26ca434c3bf1802 0x1c4c5a38b850c12))))))) (q (q (q (q (q (q (w 0x30045f38c39127a 0x18265c98571077e 0x160a389c57110d1 0x7a41c148698ad6) (w 0x288c2ea4b8586be 0x39561df84cc9c9f 0x28fa72bc2670bad 0x39662c68a3f8dc2)) (q (w 0x6aa72dc3bf1285 0x168c6734e5d83d2 0x397e362820b0576 0x1f042208447091d) (w 0x1b846a0892d181e 0xd942d3448f8b1a 0x301c6b346e1980e 0x359e0ea8ded0fea))) (q (q (w 0x37b60f3874f0705 0x1f4a538c58d14e1 0x29ec40847d38b1a 0x176c57f4e6195ca) (w 0x39961ff89b29cc7 0x399e130816f0b49 0x175a579c1eb15e5 0x260c14e4e6983ee)) (q (w 0x373e40a8dce9307 0x39ae1af81e70705 0x38e2736c9331521 0x113440d4e3986ba) (w 0x5944f14e6f8fc2 0x29f653e826882cb 0x3662738c097137d 0x17be2f885ef0842)))) (q (q (q (w 0x11d40bd8a151ae1 0xad46ed83888be3 0xdac51f4a158d8a 0x1e4c423878d0b1a) (w 0xd945004d998f02 0x2840e64a018d8a 0x333620c8ccc9bb7 0x30f26cbc1e91b2d)) (q (w 0x15ac6b94c3d8c9e 0xd861b08da29ae7 0x38ca529c6c514a5 0xdac19c4da38572) (w 0xcee1b5833a8673 0x250219bc36b066d 0xdac4b749418cae 0x24561b5891492df))) (q (q (w 0x6524c4c6511311 0x7640e241958a66 0x38263628e08838b 0x17c20edc1db0a7d) (w 0x84407d453f8caa 0x21e106808681f7 0x1a4a2f8c6551ae1 0x1c65d46938d6e)) (q (w 0x344635d8d109977 0x27fa586c5331619 0x1aec53849ff8d0e 0x31a63418c6894e3) (w 0x1d1250ccd291431 0x15943d6474586d6 0x3a616980e88f5b 0x178a19ec6870679))))) (q (q (q (q (w 0x15942f245e38aca 0x16760f8859c8bcb 0x2bc24e6c3711399 0x14cc563453d8a7a) (w 0x27561b789d4958f 0x2602342c685165d 0xdac58849819a52 0x14de29b899e95e3)) (q (w 0x2ab24cfc36b1b1d 0x84c2f64aad83e2 0x1a8635c86a08bdb 0x2a12564c5331591) (w 0x14d468d4a8586d6 0x244e1b789128a6b 0x3942377c6b90ddd 0xdac5d14b118caa))) (q (q (w 0x287e6948a1e965f 0x325a2e0c67f0b81 0x14e46994ba38d7a 0x271629989c48a73) (w 0x325e2ab86530c55 0x1ee268dc1e11325 0x1b046984d3383ba 0x3ee0ee80fa9a63)) (q (w 0x21a6b8c3711ae9 0xdc45a140878d86 0x2f0635c8bc09687 0x1a124ffc36b13fd) (w 0x1adc42a468586d6 0xade15b85ec90ab 0x2b22299c5330d41 0x195c38945ed83a6)))) (q (q (q (w 0x1c4e3608a1e8d43 0x2712304c6570c11 0xa1432449c58d72 0x287e13f826a850b) (w 0x1fc44678a711195 0x19fc3fc4ac9918e 0xea45364d759002 0x1fac34487f09b1f)) (q (w 0x37fc15687f89c67 0xd6c66c4e5184ba 0x5cc1a54e7386ba 0xd8c1c14e7586be) (w 0x39e62ed8d109cef 0x25f44bd856119ed 0x227a67bc5db1b22 0xa3c69a4b97972e))) (q (q (w 0x205c0a988c69cf7 0x222e26c888a9cfb 0x286269bcd37147d 0x34dc47e45b58b6a) (w 0x34de26c88c09433 0x8e2bc80231561 0x39fe47682ad0fed 0x201a740c44d1b11)) (q (w 0x91430448079362 0x9165f3899b0d42 0xce2304c4750a11 0x2de2350c3570296) (w 0x37cc47b4b7989a2 0x89a6f9c81d1132 0x1c0c4bb870f0002 0x1594602400183e2)))))) (q (q (q (q (q (w 0xb7411880010ac2 0x1a1448a82a104ee 0x1e744dc825d12de 0x56c37c86fd0e82) (w 0x89e4b888368003 0x1a164498689118d 0x1c3e38484d91a75 0x245647f84d91175)) (q (w 0x20ba445c88b1135 0x7da4bbcd530fae 0xae41c14d3b81d6 0x3a1621f8c129d07) (w 0x393e2018e4f1825 0x32a743c1f71a69 0x31da0cec0cf033a 0x2d8463b4e8987fe))) (q (q (w 0x26469e4e8b87fe 0x3a3e0b88bf89d1b 0x2c9a748c1670d4d 0x1444287845f0a26) (w 0x3a4e04c8c12964f 0x3a56423868910a1 0x3a5e07c81e50271 0x69a74cc3ff12cd)) (q (w 0x294409c4e9b83ca 0x1a244654a51827a 0x1140644e9d912e 0x2ff60358bfc9d3f) (w 0x7ec10481f919b5 0xe8c20d8a9a9d43 0x2a6e55784350736 0x1b22751ca5f0869)))) (q (q (q (w 0x18d2752c06900c2 0xf1a753c0f101e6 0x115c3a94ea987be 0x1aac2408a9e8ea7) (w 0x19421d4481800e 0x2c0c0847e8d57 0x2af42b587da88ff 0x15ac2b686148fb7)) (q (w 0x1004575850e957b 0x21a64348c389d57 0x266a609c0a11825 0xefc61a8a6703f6) (w 0x1d5412b8202986b 0x30e6050885684af 0x11fa756c3a91261 0x5f4353447f8802))) (q (q (w 0x2dbe08e8b6e8d4f 0x3a1a757c11b1835 0x8145c94e87840e 0x7ec6638eb183ea) (w 0x11ec4b44eb3998e 0x3a1e0fd8e8692d3 0x171a4e1c9c31369 0x8fc5a24eb58bb6)) (q (w 0x8fe618859f0b0a 0x29d64c28a7505a9 0x30c60ba81790f19 0x72232cc6590c5d) (w 0x10842e84eb794de 0x202465988809d73 0x2402659c88710fe 0x133275dc6bb0d6a))))) (q (q (q (q (w 0x13ea75ec031005a 0x3aba27dc46902b6 0x2d5c5454eaf8caa 0x3afe18d8c8896af) (w 0x357a5abcb571521 0x3686234836b1b42 0x14be1cd839d0a5d 0x341a596c6431659)) (q (w 0x277c5d34ec18576 0x88c38d82a0974f 0x17a4670471b88d2 0x3b0e30e861b0b56) (w 0x36861ab81531b41 0x3b1618a821f0619 0x1eba763c0970f5d 0xa0453e4ec983b6))) (q (q (w 0x2aa66c68aa89d97 0x20e23a0c7411389 0x2aac68349c59a12 0x2352555c6c30642) (w 0x1b0c75f8e3515f6 0xeee1dd89629a13 0x15a4107856b1771 0x25b4076863492c7)) (q (w 0x4ea6c6c6550996 0x13ea71ac0f90226 0x261465f44fb8d12 0x9744214ebf85aa) (w 0x341e15c8d069087 0x3b363fb82230fd1 0x9aa767c9751049 0x28c2768c07300fe)))) (q (q (q (w 0x7747484ed382ce 0x5ac0fd4e9186be 0x3b5e02181429dab 0x39aa76ac16f1da9) (w 0xa9c4244ed9863e 0x3b6e538887c9093 0x220276ec1d51c25 0x69a76fc8ed0446)) (q (w 0x88c4044ee1824a 0x24ae234892a9dc7 0x6e2026c04d1079 0x11a40de41b988d2) (w 0x12b623484ac837b 0x15222a6c4690a99 0x11a40dd454988d2 0x6fe23481be8377))) (q (q (w 0x13e227ec46909f9 0x11a42a544f988d2 0x151e23485468a97 0x12ca258c4690961) (w 0x11a425744b388d2 0x13fe23484fe895f 0x285a380c4690e01 0x11a45694a1788d2)) (q (w 0x24b6234892c95a7 0x2b9255bc469156d 0x11a45894ae588d2 0x24a623489289627) (w 0x1f62385c4690e15 0x11a457b47d988d2 0x255e234895695ef 0x2bc2356c4690d59)))))))) (q (q (q (q (q (q (q (w 0x11a45aa4af188d2 0x2fee2348bfa96ab 0x1292497c469125d 0x11a462b44a588d2) (w 0x2dde2348b7698af 0x303a36ec4690db9 0x11a43ef4c0f88d2 0x2bfe2348afe8fbf)) (q (w 0x357a587c469161d 0x11a46a04d5f88d2 0x2d662348b589a83 0x1c12132c46904c9) (w 0x11a42e0470588d2 0xcf6234833c8b83 0xb9242ac46910a9 0x11a45d142e588d2))) (q (q (w 0x1cfe234873e9747 0x2fc2377c4690ddd 0x11a42544bf188d2 0x275623489d48953) (w 0x2a12205c4690815 0x11a42474a8588d2 0x260e2348982891f 0x396250cc4691431)) (q (w 0x11a47314e5988d2 0x1b3623486cc9cc7 0x39826ccc4691b31 0x11a47294e6188d2) (w 0x334e2348cd29ca7 0x2be251fc469147d 0x11a45cb4af988d2 0x1f4e23487d2972f)))) (q (q (q (w 0x367a4e5c4691395 0x11a45934d9f88d2 0x2c9e1118a1688d3 0x30ea772c2fd19b1) (w 0xc6c3234c3b8b56 0xc846278c3a8c8f 0x12c261dc20d0b56 0x88c4894c4f8ee6)) (q (w 0x17a43bb861a9dcf 0x3ba64e484b28bd3 0x3bae40b83571125 0x1ac2661c64d1985) (w 0x29ec6b14eed8ca2 0x366c3f74a7b8372 0x366e75e8c349ac7 0x152a6d4c6c11b51))) (q (q (w 0x1cc0d44eef9246 0x3bce04c843a9de3 0x1ec42a584150c09 0x2fca20ac4410f06) (w 0x1b0433d86770b52 0x2ce22680b297e7 0x6f277ac14b0375 0x3bde0478945928a)) (q (w 0x3be637b87830a99 0x2b5a03ac0750525 0xa2e5a4828b0d82 0x2b5e4ab89990a8d) (w 0x59277dc6bd09b2 0x4444334efd839e 0x1e9c66c4eff822a 0x1e9e1b283630336))))) (q (q (q (q (w 0x382277ecefd1dfd 0x240a583c2bf160e 0x3345e3843f1df6 0x266421f85469e03) (w 0x276447b89571826 0x18f24ecc36b0d72 0x276433085df09ae 0x2414186869f0d3a)) (q (w 0xd445878a850b3a 0x1ce416c88ab11be 0x1afc6ce87cd0e16 0x13644ec45df86d6) (w 0xe1c3618903120a 0x24ac23085df0632 0xacc15c86bf19b2 0xdac58388fd1e02))) (q (q (w 0x16c70e851b1132 0x724466814502f2 0x25c44188bd1ce2 0x75c3fe81171dfe) (w 0x40c0e78efd103a 0xc5c11c8bf08bbf 0xebc48f825d0af6 0xe5424284890ec6)) (q (w 0x1d6c3b38465072e 0x183436580030e76 0xc3c18682c7058a 0x24c54988ef0446) (w 0x1f0449b81bf09fa 0x129c37f877d0e72 0x255c3858d9d0d5a 0x22ac44189d11256)))) (q (q (q (w 0x51441d810310ca 0x33621cbc6bf06d6 0x3f40638e3b0572 0x6c24ecc123024a) (w 0x33641cb83630a26 0xacc15f82b911fa 0x4a46f6439793b2 0x23341cb80c70086)) (q (w 0x5c403488991c3e 0x12c039806102de 0xe5e3fe88e1000a 0x50c587c31919b1) (w 0x6c448582b30572 0x23844ec80c9018e 0x387e060843a9c3b 0xe0c587c31f161d))) (q (q (w 0x1e9c70e807f1c3e 0x219c0168027006a 0x20743fe80eb072e 0x1e9e13a8aac872f) (w 0xcec27e869f00aa 0x1de44ef81bf0672 0x1e0c3c2894d0dbe 0x56c28c85470f1e)) (q (w 0x13c4249850d119a 0x50c26884ef07c2 0x220c67180cf087e 0x238400980270232) (w 0x1ae408188ab11be 0x15400e87a699c7 0xce419d84fd0d3e 0x1b7c3bc89df037e)))))) (q (q (q (q (q (w 0x1e3c3c18785129a 0x56c28c85471652 0x220c28688bd119a 0x3bc089843f09a2) (w 0x10c43380cf0286 0x8bc35c8ce306d6 0x69466c89051c22 0x22641a88363033e)) (q (w 0x22ac46f8b850706 0x2c3c04080730206 0xf6c4a1478580fe 0x32fc72e849b074e) (w 0x2fc66c80fd06c6 0x20458787850572 0x207441d88e100fe 0x336415c8db48f0b))) (q (q (w 0x27640d3836506c6 0x50a3c2c81d0f0a 0x219a3d3c1a91216 0x1e9c07189d98132) (w 0x38e01688e101a2 0x6fc594c6ff12ad 0x1434466815b19c7 0x1640d2886701de)) (q (w 0x241402186b901c6 0xd8c1b58e0f19b2 0x40c5c283831132 0x38e587802d0112) (w 0xae466c80fd188d 0x38ea071c0e3016e 0x38c03f83651dc2 0x1ff440e83970f0a)))) (q (q (q (w 0x177c41d81d503a6 0x107c4a340e3839e 0x69c251813101a2 0x1fc1b28e3b035a) (w 0xe9a1cbc8e10566 0x50406883e108a2 0x3f466c82b90086 0xe5c58788e101fe)) (q (w 0x69c0218e3c8bbf 0xe5c58785df0272 0x1e167418cd88bbf 0x251e58780fd033e) (w 0x10c05f8e7719b1 0x2c3c2ef89470272 0x74c3fe881d072e 0x73c0e3883b03aa))) (q (q (w 0x2fc09c439781c6 0x177e0cd81970706 0x2e40618c0b0871 0x33641b183830362) (w 0x4e409e8043008a 0x1e124a3cb0f11c2 0x177c4a3819901fa 0x27443345df961e)) (q (w 0x4c407c80c700c2 0x4ec48580d08f0b 0xacc05d8f00928f 0x3340448ce28177) (w 0x32dc45e810f0176 0x11409b8bb30996 0x6c42898c7b128e 0xdd435988830f0a))))) (q (q (q (q (w 0xd946cb8e3b15f6 0x23842ef82b300fe 0x370c66c40bb828a 0x1ff405d881c86eb) (w 0x38c0e781d503a6 0x28c43340bb872e 0x72c03081630bbf 0x75c04f87fc8f0b)) (q (w 0x20ec0e58785103a 0x38c0e783970176 0x38e06081b08177 0x2d4a1cbc1790e65) (w 0x4cc06847338132 0x4bc0d647858352 0x5bc1a5805d035e 0x6be12e8af0825f))) (q (q (w 0xf463ab83d10c7d 0x2bc61f083db1581 0x6cc33882ad121d 0x2d4e18184ae921f) (w 0xa36143828d01a1 0x291a623c10f142d 0x291e1358b4b000a 0x2f3263dc64d0ce5)) (q (w 0xc7433e4ceb99d6 0x27264e484ae863b 0xcea6dac02b0875 0x6ea13dc27b04ea) (w 0x27544384e0f811e 0x223270ec99f1126 0x23ca53dce6114f6 0x1ed43564e159c2a)))) (q (q (q (w 0x368628e8da09c3f 0x172271ec7730965 0x186a730c1ef03e6 0x358c0dd4e7788ae) (w 0xffc2884e83905a 0x73c0108e029dc3 0x31fc3844e038136 0x8404d8e191c06)) (q (w 0x7146d54c7f839e 0x203c0ea882d039e 0x71663f87ef03ae 0x26c6d5c35f0695) (w 0x7144ca806100c6 0x203c0ea882d0aa2 0x73c63f87ef03ae 0x28ac0b3809a838b))) (q (q (w 0x203c41681c5022a 0x31fc3f781d703aa 0x265628c8548838b 0x4ea63fc31f15f9) (w 0x33c0cb8e03805a 0x7da0cbc03d01a2 0xc6c33a4efd8786 0xd6c1ae87088ceb)) (q (w 0x3c0e3d486ac9e03 0x176c35b8d9d1605 0xc8c1c24b038cfe 0xab40f587ee9e0b) (w 0x16fc4874f078712 0x1ed44dc89570c0a 0x16fe15686fd0dfe 0xe1a784c02f0459))))))) (q (q (q (q (q (q (w 0x27a40e44f0b9e02 0x275c39c8aa693d3 0x152c29388c0954f 0xab42268aa70f1e) (w 0x203c08181e30fde 0x5f469981cd0392 0x2302553c6bf038a 0x2302786c1c5161a)) (q (w 0x3c343c18d9d0d02 0xae47854f0d8d7e 0x3c343f78c9903c6 0x8404d8aa71162) (w 0x22443a822319fa 0x3c040f58386954f 0x3c2e04d80210572 0x3c2c786c1eb0715))) (q (q (w 0x2a9c6b18f0b8042 0x8f41eb803a954f 0x1bac22680b30e3e 0x1afc156829f0e3a) (w 0xec37287568077 0x152c00a83d70916 0x10540598ab70e3e 0x227c45986bf089a)) (q (w 0x1c744cc86eb038a 0x1fbc156829f0e2e 0x122c13e40158446 0x152c058823d07ae) (w 0x2cc55b871f0c0a 0x1bac35f844d082a 0x1c5c3d8871d1332 0xc3c16d82ad053e)))) (q (q (q (w 0x1c644ce8015061a 0x3c2c3f782ad053e 0x212c4598223154e 0x33f443a81c5113e) (w 0x22dc3d188bc802b 0x32a200ac0150077 0x252421c843b07e6 0x9f6226854a847b)) (q (w 0x845f882a31e0d 0xf5e46086b719fa 0x1c7a20ac3191755 0x1fbc6b182ad089a) (w 0xd1a372c1e103d6 0x1b6614f87190db2 0x358c64e896113d1 0x386415186d90112))) (q (q (w 0x842c686e50712 0x22dc3d18cea8db3 0xc4467e88750db2 0x105404d88c10d6e) (w 0x1b6600a8323117e 0x98c1eb867f1171 0x230404d86d904a6 0xea1ebc015082a)) (q (w 0xee43a83d70446 0x26c01d835d0829 0x146c27e4015802a 0x203c0b98b5e8077) (w 0x5140be8e8287af 0x329c5b64415838a 0x27c21d46d9838a 0x6f40858d4e8dcb))))) (q (q (q (q (w 0x3cc23e47178376 0x1ca23d1c4950a06 0x36416585530ea2 0x88c184830d0af2) (w 0x1d4633f8d9c8e53 0x1c24f4c3ff0ba9 0x1b624f4c9e90c16 0x230435c86811652)) (q (w 0x15e438b8d268db3 0x1c6438e879b0dfe 0x22c44f482530542 0x20b47048d630db2) (w 0x71444f884b03c2 0x9341c585ad0b16 0x22dc11182bb0042 0x21d400a88bb0b46))) (q (q (w 0x18ec39445ad9172 0x246c4ce879b0cce 0x27a601084908e53 0xa942de87650d9d) (w 0xa7c15081bd0b22 0x3a0c3f78d630292 0x27a40f58579105a 0x1f344eb894d126e)) (q (w 0x19fc3a8870b0d5a 0x22dc1c582230b5a 0x168c126880f117e 0xd7c11782bb0b56) (w 0x227c42588b31e02 0x1ae40108875038a 0x26c00a88bb1182 0x168e67e83510b16)))) (q (q (q (w 0x19fc1618d470e35 0xc9c4ce87290612 0x10544a845ad8446 0x16b438c86fb0542) (w 0x22dc11186d91162 0x7ac3f7808f174a 0x1ae445e802110ea 0x33f42d1858b1182)) (q (w 0x78441683110136 0x168c0108389070a 0x8478245ad917e 0x10522d6c5ad0b46) (w 0x1a0438e88b10dfe 0x16f61118bf10536 0xd1c1a482530e86 0xad415f8709059e))) (q (q (w 0x1ae445e802110ea 0x26c00a88bb1182 0x92c1518cfd0b46 0x36bc38445a38b5a) (w 0x22ec15d82b51e02 0x16b604d88bd002a 0x22dc52485571771 0xd1c1a482530b7a)) (q (w 0xafc7808709059e 0x22f443a82bb056a 0x5445d88c10d72 0x33f415185a30136) (w 0x1c3438545ad8b5a 0x1b661888e088b7b 0x5445d88750612 0x144c29383d68e1b)))))) (q (q (q (q (q (w 0x10fc01081c50a96 0x1c2c34088b10c3a 0x1c3439b87391332 0x22ec46086b90042) (w 0x16b42d1809b002a 0x1c36010861c87af 0x19fc5ee8c450e15 0x1ae401088b919ce)) (q (w 0xd7c1c247299182 0x149c184880f0622 0x71438586dd0e72 0xffc4a947378042) (w 0x22d44a6841508a6 0x10fc39b86811162 0x1cde35c836f0446 0x152c2938be1101d))) (q (q (w 0x10fc39487370f1e 0x71416183d70e1a 0x5445d88c10d72 0xdbc2d685a30136) (w 0x2b321ebc8750446 0x149c407872982e6 0x22c430e843f0a96 0x7143c7870b0d02)) (q (w 0x22ec46086b90042 0x16b42d1809b002a 0x22ea39bc87506de 0x1d0e2d1801514a6) (w 0x1734150808907b1 0x22c420a834f04a6 0x22d433f86811172 0x203c20a8acc8b9b)))) (q (q (q (w 0x1b7428c85271162 0x1c3421f86170b9a 0x1cdc4eb894d0e86 0x230435c8021038a) (w 0x168c04d80151176 0x21d4111836f0b5a 0x2e9445e401587ae 0x560108015116e)) (q (w 0x26e1b58cf910e1 0x254c2ab81451965 0x21ec1ce886b0a56 0x38da1ebc6530a26) (w 0x252456887e90432 0x1e3c4eb83d7074e 0x144c44086bf0a96 0x21ec20f843f06d6))) (q (q (w 0x1bbc43f44158ca6 0x2bd42ab888713b6 0x194c20a8ea310d6 0x242c1b585131106) (w 0x21ec21a843d0112 0x14ac3f4880903ae 0x26d44388ea308ae 0x105643d84351216)) (q (w 0xab443f8745110d 0x25241f187e90f86 0x105444083d7074e 0x22420f843f10e2) (w 0xf5e43d8435087a 0x5a45398c67038d 0x7540eb88271012 0x31c44134415839e))))) (q (q (q (q (w 0x1fa44a4809f0a56 0x209a20ac87b082a 0x40c05085a3837a 0x22432b84cd1b36) (w 0xf5e1eb88828b5b 0x86423f865315a1 0x275c4a6829f0b5a 0x1afc156854b0f1e)) (q (w 0x144c20a83d71102 0x254c287845307c2 0x26403086710fd2 0x10d421f887b0142) (w 0x2da21ebc43d0112 0x254c2888ad108f6 0x12844a444158ca6 0x5dc07880a50c5e))) (q (q (w 0x10542818b6703f6 0x10d421e865312c6 0x11743098ba4882b 0x2740178ad10b0e) (w 0x10d420f843d082a 0x2a946f544158ca6 0x1c744dc86ff0d5a 0xa8472886a488ff)) (q (w 0x73c0a04503853e 0x286c1a7850308fe 0x86411482410cf2 0x114c1f283e315a2) (w 0x34fc30f8015023e 0x19c454789530a22 0xf5c5b3890b18be 0x18c050809900c2)))) (q (q (q (w 0x258c20a80050016 0x194c21e8089086a 0x121402a8a3a8483 0x102c62b8b3301b6) (w 0x1bfc0dd80190efa 0xf3c0a58b5512ae 0x1d5a06dc6dd125a 0x377a1ebc4d309ae)) (q (w 0x10561c48387048e 0x1b72229c06b0879 0xea2d6c6b90a4e 0x313c4ab403b82a6) (w 0x184e56e84ac8b9b 0x185e221844913d9 0x10e421d83db1815 0x142468c850c8e1b))) (q (q (w 0x5ac0b7878c8e6f 0x172678185c88e87 0x220c41d80bb1549 0x232c0ad88968e8b) (w 0x1fbe3278da88ecb 0xe5e1cb82671739 0x1a82416c1e70829 0x1adc4ab46a19352)) (q (w 0x378c12e8bf09097 0x22f243ac89911ee 0x2384081810f1282 0x113458d81ba9163) (w 0x31dc10248b3811e 0xbe41ff8eab0062 0xffc51e48b59582 0xad415d8cd8917f))))))))) (q (q (q (q (q (q (q (q (w 0x25460f28d129183 0x39524a9c3ff1219 0x22c447749638cae 0x27a657588669353) (w 0x28ee1c382ed0829 0x4e409e83e91529 0x28f60b581a687d3 0x38a54ac9230371)) (q (w 0x23c50b40c5818a 0x2a9e3618eec81c7 0x2b760878ee91549 0x2bd60e78cdf19f5) (w 0x29662878a590a21 0x1dbc4968d05095d 0x12141f84b1b8fb2 0x2d7e594836c9667))) (q (q (w 0x2da6449868311e5 0x170a254c5190951 0x19c46714b6d87de 0x147524b9d8366) (w 0x2f7625d8cc89757 0x105e21e84170875 0x292350c6a115c9 0x2bac1a74be19962)) (q (w 0x6044334c4597fa 0x247e26c891e989f 0x1522627c17f189d 0x13642a64c5789b2) (w 0x278632889e098e3 0x23e224fc49f0281 0x15b41424ca989b2 0x32ce7798a02850b)))) (q (q (q (w 0x338e15c831f0705 0x279c33f831f0b4d 0x279e725835d06b6 0xae4673c1d70ff1) (w 0x2002675c8190b4e 0x208443782b903ae 0x279c1c58ceb0cfe 0x73c1ad835d06be)) (q (w 0x9fc6c349e79c96 0x73c4f38389068e 0x74c40c427f9c96 0x5cc7028cfb0cfe) (w 0x2ad40e783490d4e 0x39c410249e79c96 0x38143fc8cdf1892 0x73c40c81d303ae))) (q (q (w 0x39c40fb4c49956a 0x5f4400834f1b02 0x208467d8af503ae 0x336c6a28c490cfe) (w 0xd6c1ae835f06ee 0x9fc35786c313ce 0x2ad472581cf1856 0x77c73887ae84ff)) (q (w 0x19fc4d649e799be 0x2c65d4af58f5e 0x32ee3618cc29893 0x334a661c1eb19c5) (w 0x1b1461d4cd38d72 0x191e36186469877 0x253a0ecc1d90aa1 0x1afc13e455186de))))) (q (q (q (q (w 0x19d6361867484fb 0xea4a7c6b91329 0xdac77a403b8d12 0xade36082b6932b) (w 0x366a1cdc39b0775 0x1a0c35043bb8cae 0x2d765ae8b1e8d43 0x1b324c1c3731305)) (q (w 0xdcc72946cd86e6 0x33ae1b58d9e99c7 0x3bda67cc6c11d85 0xdcc4a24cfd86e6) (w 0x65e0f2819686e7 0x398a4a2c0051965 0x1ae457c46b78d6e 0x1f4e35d87d29967))) (q (q (w 0x1c5a11fc64f047d 0x2c1cb437186e2 0x61b58000872f 0x11fa38bc6811b41) (w 0xab4459447f8ce2 0x286675d8a189167 0x2f7206dc36b01b5 0x193433a4bdd806a)) (q (w 0xe6e1cf839a8ceb 0x30d2682c6bb1cb1 0xdbc38d4c358cae 0x22ce35f88b28e37) (w 0x156250cc65b1431 0x11d450884cf078a 0x6e400a81030caa 0x9fc61586a90f6e)))) (q (q (q (w 0x34662758d4c9a27 0x241c693c4a71a6d 0xc3c2ba83b09a7f 0x1d9c3a5846701c2) (w 0x1494243839913da 0x18dc33283cd0a92 0x12bc4e5845f0cb2 0x1aa435189071a7e)) (q (w 0x4c279827f1856 0x1bdc3c1899d1236 0x344c37d876f172e 0x5140c0817f15ea) (w 0x5cc41084a7021e 0x3864738ab51c96 0xba636182e91855 0xc6400440e181c2))) (q (q (w 0x32a46694399863e 0x38433f881905d2 0x9fc68986f70f06 0x5fc57a8173028a) (w 0x3867258ab50302 0x1432174cd2f10fd 0x30ac32c83490aba 0x2fba1e6cab51c96)) (q (w 0xf42292c4a71a6e 0x24c36986d50f7a 0x2b3441081470a42 0x349c2a4854d081e) (w 0x1f043db8aa500a2 0x1dd43b5894d0f06 0x241c1e6845f0a4a 0x129c725827f0d46)))))) (q (q (q (q (q (w 0x21b445782e901c2 0xc8478643cd91ce 0xd24140886f0d86 0xf341ad8e4b069e) (w 0x392c17480e10692 0xab472f890087a3 0xd6c129886f19fa 0x43c13f83d11002)) (q (w 0x3841a783490502 0x31121e8ce4b05d2 0x143c28884951292 0x209467e806b1002) (w 0x23a40878ab504fe 0xba4070834f04a6 0xf44290c2a31c96 0x10dc75480ca87a3))) (q (q (w 0x1b3404788011292 0x88c002805d00d6 0x129c13f88251696 0xd2414088e9021e) (w 0x23cc725834f04a6 0x3841e88559157e 0x30ac1e6864d05d2 0xf62065c521156a)) (q (w 0xd3c412806300d6 0xba40708ab51c96 0x32e065867f11b2 0x2df46a6849d1cb5) (w 0x3860c0817f15ea 0x2a3c1a7806b1049 0x3847258ab51856 0x28444f8862f0ab2)))) (q (q (q (w 0x32c00a865508ea 0x32e55a8e4b1856 0x2b541408b4b12b9 0x32c702817d069e) (w 0x241a065ce4b156a 0x101a070c8f90cfe 0x5a4517427f8836 0x229c3438888879b)) (q (w 0x5dc1e281fa87a3 0x195429f85f1099e 0xf14434452188ea 0x25245434525976e) (w 0x15d6603882c8a7f 0xefc0028e5b14cd 0x1b36426899b1962 0x2d2c0318ebd040d))) (q (q (w 0x243462084388e97 0x20b61aa8a0c8eeb 0x221a474ca2106cd 0x16c0d8490d8d02) (w 0x1220c3c18d030e 0x4fe09f813d03d6 0x195423c82d30c69 0x2836030818c9397)) (q (w 0x28be3388d210db9 0xc34533c2db10b5 0x352441e4ad5861e 0x146c06d4bb7906a) (w 0x2d7e3448b5e81b7 0x192a2dec2230b79 0x3be40dd4c41893a 0x33f60898e96988b))))) (q (q (q (q (w 0x28ba689c91d1c69 0x28be417883f0d02 0x349e2ea82531305 0x3854111890d1471) (w 0x20bc340883e9a5f 0x61e0c381aa9a7f 0xa162e882850bad 0x3326a4c4011d1d)) (q (w 0x289423e4d6383ca 0x21f40878834944b 0x27ce4f988869b37 0x2f126cfc4ef1791) (w 0x36867088bc58c9a 0x2b026d4c45f095d 0x392c4d383e307ba 0x2bc4361867a9b5f))) (q (q (w 0x269c708864d1b5e 0x83416a4daf9c96 0x19e431785b301e2 0xe9c52c846f0942) (w 0x15a45d985570c9a 0x132a2d9c3ff16c2 0x2ff423a8a8f1a76 0x107c60e85d5162e)) (q (w 0x155c32685b3084a 0x2faa2d9c3ff16c2 0x155c2d9890b09d6 0x38441ff8b610ad2) (w 0x36bc72589a71b42 0x27764ee84ac8b67 0x16ca5f5c6c31551 0x84c70645b38646)))) (q (q (q (w 0x200269dc215041e 0x1faa6d0ccfb1c76 0x3684341880b1c76 0x36860d981d303aa) (w 0x1e0c3b58d8f0959 0x1a8c622854d0112 0x363e72589a70d52 0x10ac041807d0305)) (q (w 0xc8c6d08d8f087e 0x117c63b85eb0366 0x16cc28781450a12 0x1f64d38e4b07f2) (w 0x2a82215c43f1839 0x940e545eb8752 0x4e26c7c1cf022a 0x15340e78d8f0646))) (q (q (w 0x17ac256876b0f06 0x40410381150856 0x1f4239816902f6 0x142463b850f08be) (w 0x13b426885b30d46 0x384471584eb002a 0x269c69d84ef07f2 0x317c60e407d9c96)) (q (w 0x392c1fc800504d2 0x18417c442b934e 0x31dc708842b040a 0x16cc72583f90a1e) (w 0x1754725442b934e 0x10ac21084e789ce 0x16cc03e8e0d0a1e 0x34ec27783f909d6))))))) (q (q (q (q (q (q (w 0x143a03ec9a71c96 0x10844d385b309ce 0x8444d38e4b07f2 0x2c5c75582088857) (w 0xfe403e842b18ee 0x392c4d385b309de 0x1a0c400407d9a76 0x7ec31a442b8fd6)) (q (w 0x132c286890901d6 0x182423a8b15080a 0x139e1ff8e4a880b 0x1a0c41044ed934e) (w 0x2f0c5b145eb9016 0x2f0e2ab87c30b3e 0x22cc15685d91a4d 0x10ac051847303aa))) (q (q (w 0x25240448dbb1d0e 0x1aa4560843d1d46 0x30767258d3b134e 0x1dd42e8861f17d5) (w 0x34ec74383b70062 0x1f42028bab183a 0x1424237864d1c96 0x269c63b850f028a)) (q (w 0xede70884ed0b66 0x2c5c45a82091c19 0xedc3608a5f0bd2 0x1f42028d3b1756) (w 0x11bc63b850f0c9a 0x38442d984ed0a12 0x3bf203ece4b134e 0x155c62f8bc3117e)))) (q (q (q (w 0x34ec7258e1100fa 0x13b44d38c770a1e 0x1a24467407d8b66 0x2a621dbc07d1136) (w 0x10161d98a5f0d56 0x134426c8d4d0029 0x142607c8a3c89db 0x186a2d9c03d17b5)) (q (w 0x193455446ab8bb2 0x50417b813a916b 0x5346a9880a85ef 0x2a123ebc7d7111a) (w 0x36f443b4aa984ba 0x207c60788169787 0x19461a4beb9036 0x195c49f89b30876))) (q (q (w 0x8e0118576983b 0xd241a582cf0829 0x4260848d848aef 0x30d661582cf0195) (w 0x8ee11d82330af1 0x11343c18cd31201 0x52c4ca8c450dee 0x16443714c45811e)) (q (w 0x5c0dd8809009e 0x1bfc05980b1053e 0x1c044ab86e91372 0xab4132892f011e) (w 0x208440688050bd6 0x29c40d8e6f1006 0x1792027c3270ce2 0x9f426f84dd04ea))))) (q (q (q (q (w 0x22bc48388b3121e 0x1f46fc86831b76 0x1bfc4dc878312ae 0x265462286fd0dee) (w 0x9d6193808f0296 0x11cc41c844d0b59 0x19c40278275107e 0x37ec0538cad064e)) (q (w 0x7c48886e2809f 0x6f40dd80b3002e 0x275c4a686ed053e 0x2c200bc08f055a) (w 0x1bac4cc827d0322 0x155c75340b1889a 0x249c6378d7a8167 0x1b145d2419188d6))) (q (q (w 0x179672f8de484eb 0x24ba35cc6b915fd 0x9742a846e389b2 0x2fb457883a68dd3) (w 0x175e2ad85d68dd7 0x2df2376c65319d1 0x3722459c4750caa 0xd6c63c499586b6)) (q (w 0x91c18c88d495e3 0x2bfe49986dc848f 0x21a2127c24f07d5 0xfae35785830cde) (w 0x19be6398d23074d 0x2f2a434c5191df5 0x21a2238c4711766 0x35fc3dc48698d02)))) (q (q (q (w 0x51458d4b7d82d2 0x347c5d9893a9797 0x31161ce8d2508de 0x12b2303ce1f0c0d) (w 0x39e447b4c7989b2 0x33a64778903120a 0x349e3fd808f1071 0x22de45b8c7111e1)) (q (w 0x259a638c419162d 0x107c6384d3b87ea 0x29560168a5498e3 0x20c14984250359) (w 0x1a1c4dd87ae8527 0x354e74a81fb108e 0x35ee2018bfd0ba9 0x35fe07780eb1dc1))) (q (q (w 0x13fc27e848708c9 0x102c4ab87630efa 0x1862232c9eb0d7e 0x1b230cc41f084a) (w 0x2bac1fb807717fa 0x261c60b406d8132 0x1de340881d1022 0x2a1e21f8a871cdd)) (q (w 0x361621f87151cdd 0x1b0421d8a6d1449 0x368633f8956944b 0x261e340867f130d) (w 0x20441338c5f0851 0x208434085eb103a 0x36be410867f1032 0x306e3578c491835)))))) (q (q (q (q (q (w 0x312641089871b5d 0x25ec12f82a70dad 0x1f3411c85971746 0x367442a8b770f06) (w 0x10e40c0843f1016 0x2014409881507b2 0x1b0c40f86b3101a 0x20842ed8c4913d6)) (q (w 0x25f412b890e9b5f 0x112c222863b0c72 0x215435b87b11372 0x144c1568d9d0d5a) (w 0x28428787e11006 0x176c6d780610132 0x203440288131042 0x27ac361881f0d66))) (q (q (w 0x109452c42579892 0x184031850f0baa 0x2e8a222c2571032 0x18044bd85971896) (w 0x1e0c3d887cd12fa 0x202c2ec826f1b3a 0x60421f85d51c9e 0x11141ec843900ce)) (q (w 0x201440988151042 0x1b0c40f86b3101a 0x206462489eb0bee 0x39bc3e5425784ae) (w 0x2640508803195a 0x95c40889eb0bee 0x3b8c50544459042 0x1acc35689370897)))) (q (q (q (w 0x203a3e5c6c3103e 0x1f2c40b8a9310d2 0x10e421f86c3103e 0x2084222843d0752) (w 0x31244f582571022 0x11165bb882084af 0x10fc21d83a90895 0x16343568937088a)) (q (w 0x1b0c40f86b3102e 0x4346ed88028897 0x136425886130206 0x20144098441088e) (w 0x1a402586c3103e 0x1acc3ec876f1022 0x28a4407843b0752 0x20642258401087e))) (q (q (w 0x27ac62480650806 0x2e8a225c25707ee 0x207c4108cf10bb6 0x1f3422584450d86) (w 0x27ac3598d9d0f06 0x100c40c84011892 0x132c010425784ae 0x112e362881a888b)) (q (w 0x2c54010425784ae 0xea40448adc8c27 0x11ec55f8b3a8f97 0x13ea402c6af1d4e) (w 0x28ac4018bef0eda 0x33c44ca84d91016 0x3a9c40f880919b6 0x117c36188051022))))) (q (q (q (q (w 0x3d423c880f01de 0x390435c476d8d5e 0x207c67884d910d2 0x246c41088110d86) (w 0x18dc40d86b30fb2 0xb4c405868906d6 0x64440788051022 0xb4431586c30c96)) (q (w 0x1abc003876d0c6a 0x2c523b6c6c504ae 0xcc65a48139c9a 0x9345c94a298d5e) (w 0x2afc5de424d8b0a 0x204416a834319a2 0x82c4348cdb1a6a 0xef45c9880f041a))) (q (q (w 0x207c40a8037078a 0x20241b78d851042 0x1b0c12b876d0f22 0x289a01bc6c50d5e) (w 0x206401b893d07c6 0x206c40a858b16ee 0xdbc6c28cb11042 0x95c3b687910d8a)) (q (w 0x2c1440486af0d86 0x95c3b687910d5e 0x24dc111857a806f 0x2cc440143bd8ee2) (w 0x207c26c84b1021e 0x82582c6c31012 0xef45828b1598d6 0x163440486af102a)))) (q (q (q (w 0x1b1440d8037102e 0xd41d486c3103e 0x95c3b687910062 0xef61b788088063) (w 0x20644348a6d1021 0x16344108a4316ee 0x82582c6c3103e 0x206c01c8b050232)) (q (w 0x33c43408ad6960b 0x133445984d11022 0x208435986af150e 0xc41de8b05005a) (w 0x1e443628037102e 0x1f42543c2570eda 0x1ab477d8beb0f6a 0x206c40b858d0d66))) (q (q (w 0x1f46361881f09b2 0x1a3434787b3123d 0x163435987d1163a 0x207c26c881b102e) (w 0x274737468d8d86 0x2c14543880f0d1a 0x95c3b68791077a 0xdc40b88210d8a)) (q (w 0x27ac346468f8062 0xcc5218b151042 0xdc018868f005e 0x1db43c886af102a) (w 0x2c52018c6c504ae 0x290c2c483bd0d1a 0xac0128029004e 0x1e4436288210062)))))))) (q (q (q (q (q (q (q (w 0x95c35788150eda 0x1ab449b85ba8063 0x144c63b8cf0806f 0x327412e880a877b) (w 0x1f341de8a8b06a2 0x94c359867f1b3a 0xab404e87e0877b 0x36141e18a91087a)) (q (w 0x17141f783bd0f22 0x1ab43d887a90b86 0x19fc2ed85591b3a 0x153c12b86b30b72) (w 0x1acc01b43bd8bee 0x207c2c688090a9e 0x11d458c40378d86 0x2c5c21f868d0042))) (q (q (w 0x261c03b88110f22 0x205c01b85eb0d02 0x1abc1de88190aae 0x20842fb803104ae) (w 0x115c52a402193d6 0x134426c86128063 0x136422240378d5e 0x112a03bc6af09a2)) (q (w 0x174a010c81d0042 0x12ac50542579cf6 0xc54762821f147e 0x1aec38587390b1a) (w 0x15443068bd8843f 0x85a1dec25d12de 0x80c397860d0e36 0xef415382ab0d9e)))) (q (q (q (w 0x20e21dec25d1b22 0x284a222c83f16ee 0x17c4290817702fa 0x309c2ae862e8897) (w 0x148608b8a2a8957 0x174e5d2866d192d 0x184e6f38d451981 0x9a2336c417074d)) (q (w 0x113c5c683f50bd2 0x16ac60f867a84d3 0xad45e345e98d82 0x1a3657587808cf7) (w 0x7ec23c811b15cd 0x15a472d80a30142 0xefc600866c8d1f 0x1db60ee8d2c8cdb))) (q (q (w 0x1ece5a3846b0cd9 0x1f461b18365001d 0x72c0e681dd16a1 0x7cc2e2480f823a) (w 0x111c12f498783de 0xe12543c92d1a82 0xd0458b8611161e 0x12fc4dd85d1189e)) (q (w 0x23847088cd507fe 0x2c2c2ad86c5196e 0xdbc44143419856 0x3b40ba8a2a8ab7) (w 0xbb46ee461185ae 0x1846362861106b6 0x2a466158ee1196d 0x2a4469280f50bbd))))) (q (q (q (q (w 0x30ac65b817d072e 0x16b4482439791c2 0x78c40e87fd089a 0x23f42ad86a71d22) (w 0x266458645df8176 0xe14359890512ae 0x23f42ad87fd1c0e 0x27c0f181c895af)) (q (w 0x2ec2ef88cd15ae 0x2b5c0e7838283c7 0x233443381df1c0e 0xbb40f1817d02f2) (w 0xe5c3088b9b05ae 0x5d404f81cc83c7 0x9f40ee8bb0839b 0x7343fe80bb038e))) (q (q (w 0x3d470b89571332 0xe5c0f1817501da 0x5d62ad861111fa 0x156c38089d51351) (w 0x23c4418a910d7e 0x3c441d81cd855a 0x2c05287fd01ea 0x7760e78175000e)) (q (w 0x27040f1c10f0e01 0x1c021cbc8830ab6 0x32ca2efce170ab6 0xe5c4818af7174e) (w 0xd444828bb11616 0x1b142ad8311070a 0x3d454882cd1182 0xe5e40e8e1701e2)))) (q (q (q (w 0x2b4c45885bd11dd 0x2a4470b81e7072e 0x156c0e781dd11fa 0x3d407882c31106) (w 0x23c003800b014a 0x7760ba883b0ffa 0x23045ba8b0f0715 0x7540e688fd0d8a)) (q (w 0x20ec3fe80a503ba 0x3c4005800702ea 0x28620e6c0f5059a 0x1554357824d00ee) (w 0x386411489031856 0xc7c1918b751752 0x7ac2ad8311161e 0x77471c837483bb))) (q (q (w 0x3d407381cd03d6 0x1c07880ed059a 0x94c6c1837281cf 0x23846158cb7173e) (w 0x73626c8cd281eb 0x177a0eeca491206 0xa94367424d8176 0x94c150829d0436)) (q (w 0x6ec0a48b9f0b22 0x93438589d7129a 0x156c46f88ab10ca 0x207405d8e171106) (w 0x52641d87fd011e 0x243c4c180b10e39 0x3d2058c08f055a 0xe1445e82a3021e)))))) (q (q (q (q (q (w 0x2c447e86c50682 0x20740a48b9f04a6 0x220c0f581e70ffa 0x219a0a4c0bb1076) (w 0x3d413381031602 0xf0c43340f59856 0x15542e78267087a 0x23bc14e8b930112)) (q (w 0x1c2c10c822313ae 0xb0412980f517e2 0x1abc36286c3173e 0x5241c183870546) (w 0x220c2ad8e170176 0x8345cd81751076 0xbc417682d90422 0x27a207ac0e705ae))) (q (q (w 0xe1c09c8c6d0186 0x43c45e81eb0706 0x156c4708b550206 0x52605d81451106) (w 0x5243fe8b291c1d 0x5d441d855b1c2e 0xb5c17882ed1736 0x2ec07a814501ce)) (q (w 0x93621f860e8293 0x149c3c182cd8a96 0x1ff470789050dee 0x20ec2ad838703d6) (w 0xb5c1768b9b02ea 0x30ac351814501ce 0x32dc0b9881d189e 0xdce05d80f50292)))) (q (q (q (w 0xd40198c510b0d 0x299401e81390286 0x1b0c1c082c11ab6 0x8341b986af0d8a) (w 0xb5c17882ed0422 0x313c615834301ce 0xd0e07a8149196e 0x1ff4707892304f9)) (q (w 0x241447e852703d6 0xd0c1c183850d8a 0x32dc0b9881d0176 0xbb407a81450292) (w 0x20ec0738b9b05ae 0x313a073c55b02ea 0x152c65b843f0c1e 0x3684293870b11ee))) (q (q (w 0x156c35980bb120a 0x1bdc3c1894d0dfe 0x2ec29382cc81eb 0x313c4828c2b196e) (w 0x156c35d870b196e 0x1bdc3c1894d1206 0x22f41a0870a8293 0x32dc38541758ab6)) (q (w 0xd7c2ad834902e6 0x23842ba8346859b 0xb3216bc35f01ce 0x253407382d70d66) (w 0x1ff407b8ed6859b 0xddc487819309a2 0x334c1a88e7306fa 0x24141a482530a4e))))) (q (q (q (q (w 0x3d405d834f11fa 0x26e437c86f10d8a 0x3d637b87830dfa 0x23f40bac1cd02e9) (w 0x94c05d890f05af 0xbb648286b5103a 0x7441a7814905ad 0x1ad457987fd05da)) (q (w 0xd747398905161e 0x26e44a6890301ce 0x207437b87830dfa 0x73c0ba42d7859a) (w 0x320c20a41758d6a 0x52447e890502ea 0x238416b8349068e 0x1e0c4a6890301ce))) (q (q (w 0x526166881d0dee 0x39c166881d01ea 0xe1c5798e7281eb 0x5d60f58e19161e) (w 0x2e42166c1d11c1d 0x39cc1bb82d786f6 0x1ad457c42ed82ea 0xd0c359848e8687)) (q (w 0x313c0798cb700ee 0xbb44fa834910ce 0x25044778c23045a 0x22445e810318da) (w 0x23f40dd87b70372 0x5d435786c50176 0x237c45582cd0ffa 0x39c441855b11c2)))) (q (q (q (w 0x219a166c0f51206 0x5cc45e81030902 0x2b343db81b902d6 0x156c35789f50176) (w 0x2f32176c35f1106 0xd7c1768c070aea 0x238407a82cd103a 0x15d41a240f581ce)) (q (w 0x1e6c6b042cd86be 0x19fc38c88fd0aa6 0x88c38d82a10682 0x1d1445e86b11492) (w 0x1ad40d988830ab6 0x1e5c3fe808f1206 0x5241a7837104a6 0x23c05d82cd103a))) (q (q (w 0x22ac43281750ffa 0x514482888311c2 0x4020a4c0e701ea 0x24742728acb08ee) (w 0x22f408181410272 0x156c4708745037a 0x23ba080c0bb0366 0x88c45e843f1cca)) (q (w 0x1e0c15081cd0a96 0x40437e86f71372 0x28b467f88250112 0x5343fe88cd0086) (w 0xdec12985270162 0x39cc1ad837d06ee 0xd3c47e881d06ba 0x1b1405d8acd0692))))))) (q (q (q (q (q (w 0x51448286b50292 0x39c441855b01ea 0x28477f40f59206 0x4060f08a2b0392) (w 0x5e477f8a6910cd 0x4060f089ef0202 0x22f207ac0f51076 0x23bc4c48223188e)) (q (w 0xa8c73980870496 0xc8c4418bc7070e 0x23c1ea881d03a2 0x5d43fe81011076) (w 0x9f20a4c0f50d86 0x3bba166c2ad13ee 0x27045e98745087e 0xb3447e85ab1876))) (q (q (w 0x21c29388ef0446 0x156c7398379120a 0x20ec04781d11106 0x43c45e40879c2e) (w 0x88c4ea8a170682 0x2eec47742ed9106 0x20ec04781d105da 0x21c1c282a31c2e)) (q (w 0x5d43fe81010292 0x1b0c19183d5103a 0x351c05842ed81ea 0x52404382ed11fa) (w 0x1ff4080883b03a2 0x1b0c1ea8175103a 0x3912043c0e701ea 0x30ac38540b186be)))) (q (q (q (w 0xec40e40e78ab6 0x2c3c55483650ec6 0x21941c4838b06a2 0x3d62ad89570efa) (w 0xafc374846511f9 0xc3b388830546 0x2ac2080c8ab10ca 0x176c34c84df091a)) (q (w 0x2a1c50584650a32 0x240c36288fd120a 0x88c0808bc701ea 0x1b540f588ef0ece) (w 0x43c08288b10006 0x277c04480190122 0x2d5420589d70f36 0x1c2c3ec8af716be))) (q (q (w 0x237c45588650176 0x32dc0ad88830ab6 0x21c44c883b1c2e 0x23c5af40f5919a) (w 0x20ec07a87fd03aa 0x233404388990ab6 0xb6466c40f59c2e 0x104433e863d0496)) (q (w 0xa1c5e0869f0c6e 0x2f1c191838706a2 0x134c0f089030d86 0x277c26884d709b2) (w 0x22ac57b87c50dba 0x32dc48285190ab6 0x3d405d8e17119a 0x9741e78b328203))))) (q (q (w 0x102c49584a504b6 0x146c38d86dd125a 0x76461b881d11de 0x2840e38867028a) (w 0x346c4b081170112 0x220c2ad88df03c2 0x32dc46688bd0176 0x5d6051880e8293)) (q (w 0x226407a81010291 0x3a6207ace17010e 0x1ea43964101917e 0x35120a4c6ad0e02) (w 0x2f44e783891442 0x29942c08a6d1582 0xffc35881011902 0xbd83d6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,710609925079028620164577091598),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1753174),(11,71946757404517060816159789702340403217),(16,17248256028),(17,7261360160768999016161786257309768),(24,132501285773447),(27,1157540562015821913),(29,1558295503815794717),(38,74960263716556939869962272),(39,1080950782456979473),(41,517290344804090521748420257033196610723888),(54,114362967793803),(55,103916399476766),(56,8671005662968670716104),(58,71333560125763489681776779),(59,1157540563022454873),(62,16711630971),(67,1982651),(77,10737934390),(88,132503701790865),(89,9076892588182670106771),(93,1982497),(94,77380181737939214060175505),(98,66498631664601462463430801),(101,15704932475),(106,56826044448500371395133588),(109,21270122634145812824960871124212899869),(112,136355146326136),(113,1771058585456223633425),(115,237510753861760),(116,9076897096180545577107),(122,1982682),(125,815238954265763984),(128,1058471271926030522),(131,67962582269071984779177599206112215050),(132,93694961032858202682998803),(149,65591900280287259140407436),(151,8117544776917985763467),(159,65289373785574159735226502),(164,34562524340927094639958108921189883926),(176,1825580289944514897476308764278790),(178,87971601817739),(186,981902928750305415),(195,4462669911486872350414054800654482),(196,125903880405126),(200,74357904041851244667551878),(202,1558295504352665629),(203,65289668897444495090655367),(206,62871116281940435107168392),(209,121508719665298),(215,4722915980852016332826),(220,10551816850933027127318),(221,10551816850933027127310),(222,10551816850933027094542),(223,10551816850382935736334),(224,17248280630),(226,14362001441),(230,12987070844371237863453),(236,10671595667),(237,87421711687819),(238,871584750171505332786479497245),(239,10671497351),(241,316949525504568318805080793102),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(257,14905419600110310195234),(258,92918531571846),(259,95117554827398),(260,99515601338502),(267,23757373539),(271,7261404732051059115981976776400937),(274,255045873673483131460744527882),(275,91282533294887394091450382),(276,11275657350),(277,15436415143),(278,15436406918),(282,80274080784414),(285,1612345298024603689),(286,8523422703179604828302),(287,1121528814071767266),(288,8966158072847498035398),(289,2031745),(290,9150675063626660593879),(291,1035929631000461414),(294,129207314210897),(295,128102769434758),(299,1080993118353334442),(303,15053106169082238533698),(306,233104854622267),(308,9445818462455861821578),(309,128654404575370),(310,128655344099466),(313,3367548648892281095422663763574547942759088134),(314,16309428455),(317,11585104777371481120794),(318,1585329197415661585),(319,1067481769178652810),(322,1058470170803470504),(325,1121528813870252205),(326,7674696810111240904840),(328,67133721412309223028738880079508340770),(329,507612242114560930430376452250),(331,140754200002720),(347,1121528812594897041),(350,1153054011261526161),(356,1378131176279400466),(357,1378133375302656018),(358,34155548884266906508468238),(362,102266662445202),(363,77682044050771621692358801),(370,21270183481367067735327128899945775135),(371,4237315833064344102634289852899956437501411394),(372,15704481846),(373,127243722429311588778786836),(377,1094498968963571893),(379,972877036052988040),(380,129207314808974),(398,9445854496202495295669),(404,140754199773245),(411,11585104750433446281258),(412,11585104750433446281242),(413,11585104750433446215706),(414,576519580202524722),(415,123323641946887139759349767),(432,102816485187731),(436,11585118260682304167978),(438,10551947470165694996494),(447,6826092539524871831700),(460,125356742115463),(461,135254360268935),(471,1468220762355195910),(472,1468229558448218118),(475,119859250684024),(476,9076838534540707831958),(477,1040450275607961738),(478,2219279538096384781734414904776913919418243495090224095250),(486,120407194837142),(488,128655343706179),(490,16711639197),(491,15052993573043837698114),(492,1026941125120966798),(500,68916926097749932372050068),(501,9482707444806039838918),(504,32040223946946570214768650),(514,8892357582454773063819),(517,38690127643092020170588186),(521,1080985420160958606),(522,9445759889820504907936),(523,13758939278),(526,66498484158208914712928410),(532,1058472370967634059),(533,102264246067216),(546,72541378829947382803185694),(549,73450766964291902169669782),(553,108863127928971),(556,1085492868750647441),(557,9445818460256570048657),(563,1522266157712302098),(564,542278793643060783018334748694),(566,135254360367251),(568,8412701703041361092755),(569,102265185591326),(575,6146149522065722056140803522428942),(584,140749300899999),(591,455616342022563347078038306952),(594,4722780864068108902429),(596,316950432346619576207425142815),(597,614092617389567946846107025554),(598,1540279456911474758),(599,1540279456911474710),(600,1540279456911376406),(601,1540278906820018198),(607,9113750043683974733978),(624,297135835857889432578000748610),(625,1121521666105204940),(627,120410147864699),(630,1094495115034959961),(631,136904500256972),(636,12765696388745191374922),(637,12765561280206010277919),(638,12765696388745191309338),(639,12765696388194831515674),(641,747788327911460538985312731150),(644,6936818032816577208460),(645,8117553796212875042955),(656,14429708442),(658,614092617278932527197961052295),(660,2515266406971510306941989988876316),(663,14832845001),(665,563013731203137596),(666,871584749912737487254077046801),(667,316940458302666779409885904918),(668,465523393786755840861655188370248951742470),(669,1094495120471548105),(670,26599578080272879938953242),(671,1026938926768726151),(675,1585337443753328720),(676,1585337443753328672),(677,1585337443753263136),(678,1585337443484827680),(680,1360143716006101034),(681,23757406307),(682,16242262243),(684,15705358563),(685,1982527),(686,136355885326525),(698,1153046861550280861),(699,77380218599880171707433114),(711,1657386792527913033),(712,117570471175457090184601610),(713,13208413748962376736809),(714,14353179236293726232614),(717,14462751814677760114728),(718,30225580726326077035995175),(720,114362498007115),(721,86444025552826144068386830),(722,102815948423322),(723,1053941280395296874),(726,4612235501566553227293),(727,1117024664621465800),(728,1117024664621465768),(729,53199119357155448965939335),(730,633900262407315420053641724072),(731,1117024664621220008),(733,1612345848116297783),(735,710616272345482035728801325073),(736,63145347830456800377835441619514777626),(737,13356005721448725102666),(740,38690127715161159886159914),(741,127004197077022),(742,38690127629586719383732246),(745,9187573052624927924434),(747,1112518315006836906),(753,277331515939561726010775109666),(754,8892384612849636769969),(756,9187586566721338212521),(757,102265051373596),(758,38688983931440402878668822),(759,8855504637145870639246),(760,8966144560948835467414),(761,75264524655623515829674192),(762,1121528814205984944),(771,38690127742186056587919408),(772,1094495670428688586),(774,14942159955973921456143),(775,129207314808967),(777,616568497394396776992341328040),(779,14315123807346273828881),(780,1085495068377850032),(798,36272091504896278249619508),(799,931043344366755122988261769300),(803,1121531561642729653),(804,1026919682631098536),(805,136355885252788),(812,74962403921718345767469234),(822,74357461270452229597413478),(823,8966176092744169758924),(824,1294399),(826,136905507012789),(829,136905372311712),(834,1035947773545898086),(838,8486439107850836951142),(839,73450766959787203031105695),(841,1657393389933232205),(848,37781108803955435071840278),(850,1080966174814453809),(851,986391685037818015),(853,1153054009718079597),(854,233105056022590),(859,37783433390990833203511358),(860,4612235521360850026558),(867,14351864145614343323654),(868,1035945575596540038),(869,14499438098204019736582),(870,9076838541138515910868),(871,14315123789751604543522),(872,289708194478321370379007049746),(873,14942159955973048975366),(874,15089733908562725388294),(875,15089887040847405711394),(876,16174424121),(877,2941239),(878,4722915972607088508960),(879,3547451),(880,9445786911967219523690),(881,38690127778205507758047264),(882,114362498146449),(884,11142315362309506523184),(885,1058471271456252108),(886,1094503917571063974),(887,4612167954170957512736),(888,3416349),(889,13872496542763753201720),(890,1040418383730794526),(891,3383583),(895,3514655),(896,38690127512462889884762126),(897,14499591230488700059682),(898,4612194984015730008106),(899,14499591248083033849922),(900,963869287847886934),(901,237503102533694),(902,1026942225639669902),(903,9150548929847785488473),(904,1094495670428459155),(905,75264709154589997119439020),(906,127007552839815),(907,74357903600448994974064669),(909,4722915978652724576270),(911,316946806048744553038219624462),(915,11326751249810657181730),(916,120409074057373),(919,3187043),(920,3383607),(921,7674566196924947456136),(923,66499000698567076326113426),(924,3547447),(926,3350841),(927,4722776354420160725021),(928,1032516350667594068768183509023),(929,8855279414832968810608),(932,80273610948675),(933,74357571955421918803411087),(934,13097638698481107927106),(935,1026924630164873355),(936,1860057023237677118),(937,132505849176203),(938,14942313105852063088706),(939,15052993570294320398402),(940,80273610948709),(942,711649014735487006),(944,134705946779861),(945,32039338462675541940060166),(946,8855419042361449373723),(949,3383639),(950,87421711663243),(951,3449175),(953,3514711),(954,1067478470241108110),(955,129206173704365),(956,3383643),(957,3416411),(958,3514715),(959,4103505916690493054526937070523963172245274690),(960,1035908187906162790),(962,4462667441651053942844626727739532),(965,3023201),(966,1080944184179867760),(968,702641815480746012),(969,1116972981198831736),(972,2941281),(973,3449191),(974,3416427),(977,121510397894811),(978,129207784661101),(979,4624906904185493513141224045904008),(980,3481963),(981,132503768924305),(982,277331515939597768003812868140),(983,1053922586415644778),(985,609139950095317341756980314214),(986,3481969),(987,10551929453568162258970),(988,986376289995956366),(989,1914087023150120998),(991,11585118287070851473434),(993,1094503917638443206),(994,562999987106463776),(996,38690127629586719383674911),(997,60149335686491133622616095),(999,1364647868610920486),(1000,1026924630164873363),(1001,36876702119275415650943024),(1002,3088727),(1003,8043618172539943247899),(1004,230906032767038),(1005,633900262407315420055789469896),(1006,116010960453811),(1007,1585355587909984286),(1011,1026919683100868776),(1015,1121528813870317752),(1026,9482743480200128585875),(1027,19084645202558914143219784659779216488306733817225387635441698),(1033,74962477708690242626273415),(1042,1053945129088532618),(1046,940873120095352198417707655213),(1057,13356465093558519021627),(1059,837749804301860922),(1060,164715442963623635516992263646094129766434),(1061,1927609368179515454),(1062,127008761372806),(1064,981864992377716826),(1066,4612194984014522073136),(1067,7822338331537795268742),(1069,19949416080169151672434694),(1071,1035948325181456589),(1073,86441553801710807428620317),(1075,133050705985670),(1076,4612231004015917924414),(1077,1108019114164330709),(1079,98967590600828),(1082,73148646000651464736112678),(1093,1117010367815032890),(1096,837768498281513018),(1113,1094495120403849351),(1114,633900564749491326051021422792),(1115,871584749544189935140056203296),(1119,1058471271926030475),(1128,981886981669904411),(1130,1035926881885814886),(1140,8670879545684550647964),(1156,98416425255046),(1157,125359158403281),(1158,8255135798),(1159,1360149212691685393),(1160,117570471193471488694116358),(1161,2029367051181713702926),(1162,1117024663345430617),(1163,770202407363797126),(1164,129206374768782),(1165,3449209),(1166,125358889951436),(1167,13872496542763753201751),(1168,8486484160886587252763),(1169,2892063),(1170,3088695),(1171,1108019114164265138),(1172,38690127778221451213520952),(1173,38690127647603317721776154),(1174,4722915972607625379872),(1175,4722915970408065253408),(1176,36574286196931022469922886),(1177,1080990364070625361),(1178,1080950781651853342),(1179,3481959),(1180,13356357034106503921771),(1181,129207382008018),(1182,614092617278932528298211213510),(1183,1108004270019051655),(1184,1040456872677785742),(1185,1026940026280788110),(1186,114362498138251),(1187,4624936612328584691510067147669640),(1188,125358554357905),(1189,1026937276897755275),(1190,3547423),(1191,1585335794418778144),(1192,7969898749689358090385),(1193,129207314751630),(1194,1080983767806247005),(1195,235304079278142),(1196,12618523254323059023903),(1197,87971601735822),(1198,10671571086),(1199,110514207334542),(1200,10738720903),(1201,127008090284182),(1202,128657491705979),(1203,1058470170803519626),(1204,1094495670428229779),(1205,9187586567272771813577),(1206,9076892583233458749586),(1207,1360145915297792014),(1208,91280762281327490861613070),(1209,896295497529737232),(1210,1094477525801844870),(1211,981871590654828571),(1212,136355885252793),(1213,14020088512500382261301),(1214,1657391190910009385),(1215,1108003719860527254),(1216,9445818460807064248496),(1218,102266997989522),(1219,1630370142566047779),(1221,103914385932346),(1222,103916264439862),(1223,716158662817660982),(1224,17181761751),(1225,118208238706830),(1226,133603213615258),(1227,972865490375475257),(1228,3514721),(1229,127008761372838),(1230,3449143),(1231,11142887389281170882574),(1232,851272699154243614),(1233,707150362641645626),(1234,316949525689166382076667363354),(1235,14631256187),(1237,7969961814928823419015),(1238,80273610948732),(1239,6862904954082770862138),(1240,2535581007851665260734022372622370),(1241,127008023118026),(1242,1094495120471548102),(1243,1612398074918617126),(1244,3481903),(1245,129207784661162),(1246,1108019113426067606),(1247,986376289995833483),(1249,601708682971479263127449272524),(1250,8855491084563197567006),(1251,10588710351726105116694),(1252,1292581477406097430),(1253,1094498968694907027),(1254,26296202859679909463449626),(1255,140749636501664),(1256,963857192078991494),(1257,80273610948662),(1258,4722915978652724625422),(1259,3547439),(1260,1089951383904444550),(1261,136353803870262),(1262,1589819052812550214),(1263,3416445),(1264,1153058410180829368),(1265,87971601793163),(1266,102815075917963),(1267,8634062602786066014314),(1269,63),(1270,14315123807345938333762),(1271,102815075917971),(1272,135256239546546),(1273,12483256374),(1274,103366643826827),(1276,1094504467595583658),(1277,129206173646957),(1278,118211460276366),(1279,1414189110893436978),(1280,132502762291357),(1281,936857584748593286),(1282,1085466478122352670),(1283,129208119705630),(1284,120960977617035),(1285,13208413754460270542886),(1286,8043618172539877081231),(1287,986406526632845459),(1288,1094498968963571890),(1289,8966135553749580988562),(1290,132506721820832),(1293,16644964481),(1294,136354811551958),(1295,128654740119690),(1296,129206173802669),(1297,131957301846188),(1298,5213195833310331477522737871847566),(1299,127007552815239),(1300,1157552112995065991),(1301,10671571094),(1303,8043492055252602191902),(1304,118208171581594),(1305,8080646800016091431062),(1306,7932847631706153353351),(1307,128655343140907),(1308,126458467663911),(1309,9445759889820437799072),(1310,56826413324833400558870668),(1311,38690127778214854143754296),(1312,129203220299806),(1313,13288718417),(1314,135799350411280),(1315,1053968771004596395),(1316,16576725078),(1317,837748149664858128),(1318,16576593974),(1319,11142315339769518014478),(1320,55616786528940122130481286),(1321,16175136913),(1322,13959880839),(1323,71032989121046137846497414),(1324,986400482137440410),(1325,990912328639144095),(1326,986403778591932555),(1327,132506453704913),(1328,129758144512219),(1329,1612345298024710199),(1330,16242229475),(1331,19949416102687149809287174),(1332,87971601760391),(1333,129207784136843),(1334,129207314727054),(1335,129207784038539),(1336,1657391190909968401),(1337,108862389870731),(1338,1153023771202027666),(1339,129204025663563),(1340,7932897181747951812743),(1341,708167595791297905581151739926),(1342,837764100167827615),(1343,16712130787),(1344,986406529451647123),(1345,8412683686993852940435),(1346,4722915955013493014554),(1347,555362092998507425426413713933628575563808),(1348,8892109854235006476430),(1349,14020088508102268911676),(1350,990912325216297107),(1351,1094495120404332698),(1353,127008023068814),(1354,13023680556810107043862),(1355,74357350617011035043405974),(1356,132505581207753),(1357,633900262407315420056460591302),(1358,134704738697353),(1359,1108003719927218311),(1360,111063963263111),(1361,1026942225236975816),(1362,10551929453568162258958),(1363,2040023),(1364,4722915980852083515418),(1365,1121531561642369184),(1366,2028404386284037923462673126735878),(1367,1053962173532438726),(1369,720663361889640587),(1370,15705260155),(1371,1585329197147226129),(1372,108862054187147),(1373,1094495120471548054),(1374,140753663467728),(1375,9076892583234062950554),(1376,129207314809030),(1377,1108003719927636118),(1378,79168461332495),(1379,38688983931454148384645149),(1380,111230326070596813047595098),(1381,120410617782426),(1382,102816283861146),(1383,562999986703908926),(1384,1108012515953549478),(1386,51508923629221427410355070053747081222),(1388,1558314196654440474),(1389,140750106329245),(1390,26297162157928485549760526),(1391,9445854496202495418552),(1392,136354072559709),(1393,316939249376847164780711198742),(1394,10551803340134145040406),(1395,127008023134358),(1396,1153054011463114894),(1397,13959913611),(1398,132504708325518),(1399,10671538321),(1400,133603213615274),(1401,140749837770897),(1402,1053922586415644795),(1403,228707009511486),(1405,140749099475089),(1406,140750039220381),(1407,4868347800820524598778549647163424),(1408,6789122477538799657095),(1409,4612208498113751007292),(1411,8892051302491243004044),(1412,75264709168105747360973009),(1413,2015473),(1414,12987070839973459787793),(1415,16241860780),(1416,74962367014717750265667734),(1417,38690127512476085635137558),(1420,1108003719927644295),(1421,4442229027421943349555835808514070),(1422,309522188754919247798531194960),(1423,1035945575999684808),(1424,13356465095208189386826),(1425,307044494512725194975226642484),(1426,13208413754460270772294),(1427,31131869213115185679745038),(1429,9187586568372283572440),(1430,9187573055923462799541),(1431,52177188911508635854759677220461445179),(1434,1121529913046352050),(1435,1058466873409683661),(1436,806232304901111955),(1437,9150693079674101858514),(1438,1108003715900186695),(1439,9445854497302812205240),(1440,986403780672577675),(1441,11437373169657520209951),(1442,1121528814071316649),(1443,127008090284242),(1444,1121528814205984976),(1445,128654404575375),(1446,86868532969502),(1447,1108013067185733671),(1449,103366404595866018702090291),(1450,38690127512462889884794902),(1451,7708226850633704777434218491510864),(1452,4501550540122946519072),(1453,140750106132537),(1454,1035945575999668363),(1455,38688983814345163366719502),(1456,1080993118353596618),(1457,8966198612941531087050),(1458,1080993118353580236),(1459,1108012517094375558),(1460,126456320450662),(1461,34712091304463106807660369394347935324742397526082),(1462,13356357008817132494946),(1463,968361891486376071),(1464,1020139969527111784055414915152),(1465,9445813930816204701840),(1466,132503701921952),(1467,4612194984016132833342),(1468,1108003715900186707),(1469,12765709898993713274909),(1470,986376289995956359),(1471,123617129618052973334986786),(1472,1108004270019068063),(1473,8597155617034575544470),(1474,842274297200484497),(1475,1153054011597332679),(1476,74962366992199753001500882),(1477,1094504467595583690),(1478,132506923409578),(1479,74357904041852894002430098),(1481,74962477695182193261084838),(1482,136355885252797),(1483,188030850195478),(1484,1040450275608019079),(1486,4722915939068359655438),(1488,1058449279075721355),(1490,17181860071),(1493,126458199761035),(1494,9445818461907851018441),(1495,1108004270018027543),(1496,115459191160925),(1497,1026942225773822109),(1498,132503500464273),(1499,7626800098751578003513517774667806),(1500,1108013067185963176),(1501,17181909223),(1503,132506923581645),(1504,1711436585662898236),(1505,981886976972283931),(1506,16712098033),(1507,16711549088),(1508,136905708339416),(1509,4442164652725257397245239506460694),(1511,1612416766616059942),(1512,14942425704639981224002),(1513,132506722107568),(1514,936845489248239752),(1515,2040054),(1517,53199119357155448965939336),(1518,126458401448087),(1519,13097638680886774136866),(1520,74357461319962134926450826),(1521,87421711761553),(1522,1049465171377447046),(1523,127558852821207),(1524,87971601793169),(1526,129207314882773),(1527,12617969311018801094687),(1528,4722915956112266444838),(1529,616568497394383259598470086840),(1530,896308694488260742),(1531,9445854489604351524981),(1532,8412701696994047139994),(1533,103375185313602399407587400),(1534,13960044683),(1535,129207784571019),(1537,1026940026482221198),(1538,1630362445917470779),(1539,17181352093),(1540,8043483057952845250653),(1541,1026942225639629000),(1542,990912328639078547),(1543,36876702132791713634910270),(1544,1058458625931321514),(1545,129206576210059),(1546,9187586567821520969938),(1547,1094495119531794579),(1548,9187564044875716001996),(1549,9482725465800947982483),(1550,1040450275608494278),(1552,136354006221005),(1553,74962477695183293041533078),(1554,9076852046439101571222),(1555,103916332540050),(1556,702593981086949403),(1557,16242262139),(1558,9530122311),(1559,7379494858986439647366),(1560,8855279415932480438384),(1561,1094495670428213395),(1562,128655411290235),(1563,127008022683795),(1564,64080595611964766204059782),(1566,136904701575337),(1567,1153058409308422313),(1568,136355885293748),(1569,130306088214726),(1570,4929207434422672393055518208409735),(1574,140750106329137),(1577,2535600817311215543840439949131810),(1578,111611974123661),(1579,12987084355170455969824),(1580,614091710584585833374241325254),(1581,116009685147786),(1582,111608819834934),(1583,1094503917571096746),(1584,123615100291544634567647238),(1585,70730204169233127588348042),(1586,98967590600758),(1587,87421308977206),(1588,114852675792881974466011165),(1589,9076825023187707347079),(1590,9482653392809317507207),(1591,1108019114164297941),(1592,14832738439),(1593,1094503917571219669),(1594,981904030141407378),(1595,120960977551507),(1596,1540297598853333062),(1597,9445854496203233624280),(1598,140749300900000),(1599,140750039097501),(1600,16577274001),(1601,140750106304672),(1602,16577372317),(1603,1094478076094660755),(1604,1153022671824609437),(1605,1112490275178283165),(1606,103915124400182),(1607,8117414157133615882380),(1608,80274080784438),(1609,609139949910863396421443305526),(1610,98967925956662),(1612,1153022671489065105),(1613,103916399558710),(1615,544755278406032920444406988938),(1616,11585118287072999202845),(1617,936833944778752054),(1618,12416548918),(1619,86441553689108172293513230),(1620,1117021357562601559),(1621,1067482319471353995),(1622,86871888756769),(1623,8855495625550381531290),(1624,1108012517093924999),(1625,4612235505964599738397),(1628,9530122315),(1629,136905506881717),(1630,128107064926350),(1631,7969822201690503487624),(1633,12617851025),(1634,981872140075745370),(1635,127007552954503),(1636,1035947225669755014),(1637,129207784546474),(1638,128657693171867),(1639,62871706577752443885592712),(1640,73451099037210425460940954),(1641,1585335794216992797),(1643,9187586568370135834808),(1645,9150693079674101596338),(1646,986391134678106271),(1647,120407261962387),(1648,810742502202261534),(1649,86446239720610821031845910),(1650,9150693079674101637298),(1651,1053921484755705885),(1652,111230326079606212130644016),(1653,4722776342873476685846),(1654,995415378779332754),(1655,7969898751338625532039),(1656,14631010397),(1657,837755298839748666),(1658,27381252195),(1659,517290349550174368700384506403120398827554),(1660,616566986015657720641381187614),(1661,86871888592929),(1662,7932928700348072337544),(1663,435806883542358030672054009992),(1664,1153024321293557920),(1665,6789199049178630766740),(1666,36876702119275416187813944),(1667,136900540366993),(1668,9187514464043363606630),(1669,15385147569556775780426),(1670,702640708787601423),(1671,68916815309192502525001821),(1672,13577348635934797389872),(1673,68916704736807853516546184),(1674,972888030498160785),(1675,539805937133561809179447034001),(1676,1121529912576630919),(1677,14429708430),(1678,990912328639144093),(1679,837756402579759239),(1680,119857371389982),(1681,1094503917571219657),(1682,1058471271455735950),(1683,1080950781652107279),(1684,140753663467696),(1685,1117019159747502185),(1687,126458467934247),(1688,136905372278929),(1689,120407194837134),(1690,1080993118353195178),(1691,117656066662489),(1692,9150639029324163661929),(1693,1058470171004846218),(1694,1058472370631721099),(1695,119857371635742),(1696,4501550537923923263520),(1697,8412701705241055862938),(1698,124806650757288),(1700,1026941124986773643),(1701,1099011914909573335),(1702,1094495120471548039),(1703,123615100178952994481725446),(1704,990912328102273181),(1705,6862954487630217134203),(1706,1058466323049701515),(1707,74357350617011035043365014),(1708,936859786657513607),(1709,1080993118353236138),(1710,1080950781651591198),(1711,40878689936665194671628531908408213530),(1712,13208413754460270772262),(1713,7674638254518985408652),(1714,17181860055),(1715,9445507677243838832671),(1716,564566551271195428713596698780),(1717,136354877866023),(1718,16510656722),(1719,9113786049380443480087),(1720,11437373169657520111647),(1721,1094502817254269082),(1722,128652525133840),(1723,103365905481785),(1724,1153024870512320657),(1725,129758144364683),(1726,129207313686543),(1727,129207314342035),(1728,87971601793159),(1731,1053945679448522924),(1732,119856431865872),(1733,8855419025868774957083),(1734,8966135552100313743546),(1735,87420369428513),(1736,13356005721448725102651),(1737,1157543865919889555),(1738,1153024870311002257),(1739,135801297150097),(1740,337599989490859269897237404605288458944568),(1741,1035914782559625239),(1742,227057742069822),(1743,1121531562716594380),(1744,1927611017648234558),(1745,98967925956720),(1746,981886983952359454),(1747,1693423836756484184),(1748,1540347076943732758),(1749,102815746990234),(1750,981902372550991895),(1752,66497856833787026402918545),(1753,981871590655615111),(1754,114358739869831),(1755,68175559647255),(1756,981886983952621703),(1757,131953878589552),(1759,8080633258976881098892),(1760,6789217058629136597128),(1761,6789163015433138372753),(1762,131957099815024),(1763,995412626375884936),(1765,70126183868681498328629382),(1766,131956026073200),(1767,810742502202245148),(1768,9187437916593795080342),(1769,1080962878159519856),(1770,70728027219221609805037674),(1771,128657491050589),(1772,122407096840672632358789126),(1775,1026919682966642856),(1776,837755296490463263),(1780,1117021362931589240),(1781,1053944577990287390),(1782,8412544056711290527883),(1783,609139949984645883962880000168),(1784,94909827478771122207686776),(1785,94909606117824643493503007),(1786,94909827478753528142594168),(1787,128655343722619),(1788,12483256427),(1789,1966209),(1790,128655343706166),(1791,1080992565912535083),(1792,86445059002878322897321998),(1793,7969714097156363714695),(1794,128653464657950),(1795,131953543487632),(1796,16174743697),(1797,111227005084638763425333278),(1798,837768498281513083),(1799,10551816850933027127313),(1800,16241868923),(1801,119856432111632),(1802,126458467934310),(1803,1982593),(1804,1153024320555188369),(1805,1116971880479072337),(1806,747786514375157155659807850510),(1808,119859250683958),(1809,981883686357368922),(1810,9150566947541339070491),(1811,1153024870310994065),(1812,810742502202146832),(1814,837748699420680207),(1815,136349911810141),(1816,131951865233501),(1817,981886983012835344),(1820,842274296999182481),(1821,101166680875153),(1822,1932092074401251350),(1823,6383294111765278867592),(1825,981888633891168346),(1827,1080992565912625264),(1828,128655343706218),(1829,15704998011),(1831,8855495595862426501259),(1835,1058470170803527819),(1837,8523422702080295075982),(1838,8117414155484147122321),(1839,132506856513705),(1840,1630370142498668579),(1843,102815948316811),(1844,8670987639219748421766),(1845,102816686669981),(1846,7464521014881219551691028959117360),(1848,986376289995858059),(1850,120409073991837),(1851,1153054011597127825),(1854,8486484144393913065499),(1855,1080990364070625329),(1856,981863891188031569),(1858,129202146861137),(1859,1080993112984207494),(1860,129207382007955),(1861,1080993118353580179),(1862,1058472370631745675),(1864,12550660253),(1865,129206576095371),(1866,8043618165941666365563),(1867,6789108966739850436744),(1869,6936682921528617214092),(1870,1080983769819603056),(1871,7674750846158937112716),(1872,9150693079668732543110),(1873,1085492868750590150),(1875,1108019114163789971),(1877,120960977600651),(1878,60148524160373325248086104),(1879,1094493471136538771),(1880,614092617278932527193330368646),(1881,614092617278932517298598199434),(1882,109412398910643651826237482),(1883,8670987616130876784779),(1884,1058470171273437386),(1886,1108004270018519175),(1887,65288857254217700154163336),(1888,136905372278944),(1891,70728027169676516144496746),(1892,70728027219216661935603818),(1893,851282595631333535),(1894,126453501190160),(1895,8966171564950319874182),(1896,1053936331586150541),(1897,118210050646173),(1898,1022419930287661190),(1900,102816149741725),(1901,13577839532692562427921),(1902,981863891858628639),(1903,131956831289383),(1904,129207314825370),(1906,1103514962297716904),(1907,3800277004654282457102),(1909,8486340029207381065789),(1912,66496823744058005491163275),(1913,114362498031755),(1917,4501550540123416428606),(1924,15436406927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7462ad843f0dc5 0x20ec0878bcb16a9 0x144c755886719be 0x74438a84d918ae) (w 0x2ec3278a491206 0x15c42ad89571332 0x40c1e6883a83a3 0x334c2e687c9103a)) (q (w 0xbb62ad89571332 0xacc1c38ee50ced 0x240c5e383231556 0x22f417684d109b2) (w 0x1c545b3884d0752 0x74448285550176 0x238404380bd1856 0x3d444181eb1c2e))) (q (q (w 0x148c1e9874c83a3 0x2d5c5bb892f042e 0x252447e84830e0a 0x24140e8843f08ae) (w 0x2ec46f88ab0ae2 0x1ed444c825d03d6 0x23dc57b89df0d5a 0x2f46158e170ab6)) (q (w 0x746470808701ea 0x24146f981cb1075 0x2c3c1868afb0206 0x224151838b0622) (w 0x23bc111871b0aa2 0x275c39c86df03a2 0x30ac47b80e704ba 0x23840f58e17017a)))) (q (q (q (w 0x21c44c88830ab6 0x40c18740bd81ea 0x20ec55681e10396 0x224047808d0116) (w 0xaa4152825d0e36 0x1f6443a88f7133a 0x23bc53282230202 0x156c47088df1156)) (q (w 0x3d404388991106 0x278a045c0bd0ffa 0x258466f886702f6 0x1ac40f18a48811b) (w 0x156c046883b011e 0x1ff407a80bb1106 0x39e0458571017a 0x1e0c3588bbb03b9))) (q (q (w 0x20ec0a58e0f0dee 0x39c0f381e1103a 0x2ec04388990ab6 0x22c2b880bd0ffa) (w 0x385c0438e11120a 0x22f40b48a308117 0x5c26c881d1076 0x21942268ab70b5a)) (q (w 0x29b200bc55b1156 0x44c08c855513b2 0x22f412283bf12c6 0x2f648184d109b2) (w 0x31dc6c883ff11ed 0x3aac3ca8867042e 0x111c2898bd10e2a 0x2f4497892d087e))))) (q (q (q (q (w 0x156c46f88ab0ae2 0x23f413287a90176 0x2440498aac817b 0xa9c155871b05ca) (w 0x40447b8ce904ba 0x20ec05e88ef14ca 0x5c3fe81eb011a 0x238446f88ab10ca)) (q (w 0x240c07a80bb1106 0x9943da870b0d86 0x255c4cc89051132 0x21c70886c511fa) (w 0x5e2ad808b0d66 0x1e12043c03514d9 0x30b42a6408b83ca 0x1bdc3b787830962))) (q (q (w 0x56c0df408d8df6 0x18dc23a8b2e8177 0xe7420240bd802e 0x128424a862e81cf) (w 0x7461df8c1c81eb 0x27b20eec6ed002d 0xb920f1c5150a2e 0xb1c1de424584ba)) (q (w 0x9144eb87a9058a 0x5a122c70b0d5a 0x1d0400b42e59422 0x20f43388d4085db) (w 0x20f40ea87fe8683 0xd164928b428687 0xd2650d85350ffd 0x15321b8c31b0601)))) (q (q (q (w 0x52c71643738d7a 0x1c046868b550e02 0x23cc1568b2686eb 0x5a1bcc08f1202) (w 0x2f146fd427584ea 0x2f1400b437d802e 0x90e1be82428703 0x167c11f86750aa9)) (q (w 0xe16326801686fb 0xdc41cbc643002d 0xef631a801686e3 0x5a1e9c58b14a5) (w 0x25ac1d34405966a 0x5a232ccbb0c8e 0x32ec00b44818c82 0x32c4ba8c2a891f))) (q (q (w 0x321a29ac00b000e 0x3a9c3168927172a 0x1dc2a4455585a6 0x2cb4309455b8486) (w 0x19fc475428b8516 0x16ae6b38ce08b03 0x7bc0f881ed1225 0x173669c88f48b7b)) (q (w 0x34022efc9f9002d 0x5a18dc31b0d86 0x195400b447588ea 0xb3e16780168c23) (w 0x5a168c2d1002d 0x18b400b46358c8a 0x18ae31580168c5b 0x5a317c62f002d)))))) (q (q (q (q (q (w 0x18c400b46338c66 0x155e2ab80168c63 0x5a320c975002d 0x188c00b46298c52) (w 0x189631280168c47 0x153230fc61f002d 0x90c2a4454d8486 0x190e12186688a93)) (q (w 0x1992322c2430cd5 0x90c33346478486 0x11ae23580168c9b 0x5a237c46f002d) (w 0x11e400b447b88f6 0x189e313801688f3 0x1812310c621002d 0x90c30046058486))) (q (q (w 0x1956121869e8c03 0x1a6a301c2430c05 0x90c2a546658486 0x151e12185468a97) (w 0x5a333c2430d39 0xb4c00b46538ca6 0x19a6121870085a7 0x24b2335ca8f002d)) (q (w 0x2afc00b46758486 0x1a6659d80168cfb 0x2b8a34dc2431625 0x90c4d2469d8486) (w 0x1a8e12187c88d3f 0x5a359cb89002d 0x90c6ce46b58f86 0x1af612189288d77)))) (q (q (q (w 0x1f6235fc2430e15 0x90c57b46ed8486 0x1c2e12189568e03 0x18fa356c2430d59) (w 0x21ac00b463f8486 0x1c7649380168e33 0x5a396c24316a9 0x90c17347419716)) (q (w 0x1d164da801685cf 0x5a3a6cba5002d 0x316400b4785982e 0x1f2663780168f87) (w 0x5a29dc53b002d 0x30cc00b47d998e6 0x203e50980168ffb 0x24ba179c2f3002d))) (q (q (w 0x2d8c00b481d8486 0x219664980169077 0x5a252c2430949 0x348c00b4867990e) (w 0x21d6672801690d7 0x5a441ccdb002d 0x352c00b48999a9a 0x1b7612186dc9157)) (q (w 0x5a29bc2430a6d 0x25b400b48b19aca 0x23066b78016917b 0x23361218d5f002d) (w 0x5a46fcd73002d 0x3a400b45f18be2 0x170612185c081d3 0x5a19ec2430679))))) (q (q (q (q (w 0x90c39f48e1971e 0x23be62f80168e7f 0x2fc2388c711002d 0x90c56348f78486) (w 0x240e1218da691fb 0x27522f6c2430bd9 0x90c5b549058486 0x102e121840a9227)) (q (w 0x5a492c2431509 0x90c6cc49279622 0x24b666880169253 0x31a2497c243147d) (w 0x90c67549578486 0x11a6121846892d7 0x5a4b6cea1002d 0x90c38d49759d4e))) (q (q (w 0x260e6c680168e37 0x5a304c609002d 0x90c49549899386 0x269675780169257) (w 0x1c5e00b82430e2d 0x5a4d4cecf002d 0x90c38f496992d2 0x26d66f780168e3f)) (q (w 0x5a4e0c2431c39 0x90c23f46598cb2 0x16fe12185be88ff 0x5a2e4c2430b91) (w 0x90c06d42418482 0x1d46121875081b7 0x2c6a4e1c24318ad 0x90c5ce49d58486)))) (q (q (q (w 0x12a612184a893b3 0x5a4f4cd19002d 0x90c41649f193e2 0x27de60a8016905b) (w 0x6ba2bbc577002d 0x90c5db41af8486 0x28461218b5e93f3 0x28ba276c4ed002d)) (q (w 0x272c00b4a138486 0x22d645a80169397 0x5a4cac995002d 0x90c5544a1795e2) (w 0x112e22580169433 0x5a059c0b3002d 0x1a3c00b466f8cde 0x12ae25580168d1f))) (q (q (w 0x22da50dc24315fd 0x90c30348b78486 0x28b660d80168c0f 0x5a3d9c7b3002d) (w 0x2aec00b41918322 0x26f64de8016945f 0x3682409c813002d 0x311400b4a318486)) (q (w 0x29261218a86947f 0x5a402c805002d 0x90c0a445d38ba6 0x22ce45980168293) (w 0x5a046c2430119 0x90c3714a6598f6 0x3d607a80168dc7 0x912029c24300a5))))))) (q (q (q (q (q (q (w 0x90c1ba42458486 0xdd62aa80168487 0x211a00bc28b002d 0x18415087af04ba) (w 0xa2e0e381cb0112 0x14741ab85c10675 0x233a2aac68302a6 0x24d430245c189b2)) (q (w 0x6340d64a859072 0x271c0df4a87991e 0x290e0448a42938f 0x2a3e40c81d3106d) (w 0x2a4632c86370d79 0x274a554c6110999 0xa5a558ccdf1ce2 0x10c5ea42978d86))) (q (q (w 0x2afe0e78bc69577 0x19ac0c0817f13a5 0x21f458e89db1132 0x220444382e91076) (w 0x21ec4858513087e 0x115c563c885083e 0x2b4e44389f318ba 0x1444563846f14bd)) (q (w 0x221c4f9887b18ba 0x2b4c3f48e0f028a 0x1e3c4a688270d52 0x1aa621f85130a96) (w 0x20243f4835f0f55 0x1aa40e781d303aa 0x27cc4438c5d158e 0x243443b46a9904e)))) (q (q (q (w 0xe145eb46a98d52 0x1752354c6a9121b 0x176443f84a507de 0x29f432a8a8b10e2) (w 0x2bcc44083511936 0x149c6528e09070e 0x75c3f481d3104e 0x221c34086bb0f9a)) (q (w 0x1c5a563c1cf0136 0x35e44ed898d0c22 0x21dc4438abf0716 0x74c41381df1562) (w 0x26360e781d70fd2 0x21dc563c2b3158d 0x2b4e0e781df1562 0x1aec4c687830a8d))) (q (q (w 0x221c29381cf0136 0x21dc340843f15a6 0x221c0e781df1562 0xa340948aee931b) (w 0x73c1c58d79194a 0x20245638809131a 0x73c0ef8ab110ee 0xa340eb87e8851b)) (q (w 0x74c413428d9012 0xa36404828d131b 0x202414681c11319 0xe8425183e8851b) (w 0xe9c1ed843a931b 0x2040d081430936 0x21ec0e7828d0192 0x397452a89d09563))))) (q (q (q (q (w 0x247463382b9191a 0x73c43d81430272 0x3f464a4ac7851a 0x2040398ab1158e) (w 0xa340e780c9019e 0x73c0cf83829563 0x66c6a14ac7851a 0x21a424988770706)) (q (w 0xf8400a8885074e 0x2b1c0a1891d09de 0x221c0e7809b10f6 0x3041468423087e) (w 0x2b4e1b18c94958f 0x21ec0a1890b018a 0x252256bc28d039e 0x31c56b8ae381fe))) (q (q (w 0x73c43d8ab1158e 0x2b8c1464ab1851a 0xb44e94ad790f6 0x4e4571c06101d6) (w 0x21ec5638ad70f4e 0x2b1e558828d039e 0x73c0688ad31d35 0xbb43804ad3851a)) (q (w 0x209c44381cf0136 0x27cc2868c8110ee 0xd440d287d110e2 0x2b4c05b8383170a) (w 0x319c4e980ef01d6 0xb4563828d10f6 0x26455881cf0272 0x3e4648409b9562)))) (q (q (q (w 0x26e1468ab10136 0x325464689470361 0x73c43d8319063e 0x2ac609a812d051a) (w 0x2ac2563c0f10c5d 0x26c1468ca500fe 0xa3403f8ca49563 0x2b8c0d34ad38136)) (q (w 0xc7c64a8c8d018e 0x49414681cf0632 0x34204dcad30136 0xbdc07f8c951292) (w 0x2ac4569809b0276 0x26e14681cf10f6 0xe9c4e980630525 0x21ec0d380ff01f2))) (q (q (w 0xa34646828d039e 0x3f41b18e9a8527 0xa4e146829318ca 0x18bc17bc4a10c95) (w 0x329418c8d971563 0x3c464683830362 0x1844e980f901e6 0x11414681cf0526)) (q (w 0x2d405c8043007a 0x26c05c8abf0136 0x10c646828c816b 0x328c0d342938136) (w 0x48c1c180c3017e 0xa4c0e7803d0252 0x2612061c09b051a 0x1c643178ed501e2)))))) (q (q (q (q (q (w 0x33420f83a70942 0x21ec65282b31b2e 0x13c255fc28d039e 0x1e8c55f813f131a) (w 0x73c14681a710f6 0x252420c8438827f 0x4fc30889bd074e 0xa5c05a8043007a)) (q (w 0x11443d8293039e 0xfa205ac0c30136 0x2d4040807f194a 0x30c14681cf10f6) (w 0x4c464a8382816b 0x30e14681cf01fa 0x1fc05f8ca50705 0xa4c06180b50362))) (q (q (w 0x26e14681cf0136 0x25844c789e313a5 0x75441381d9039e 0x26e146809b0fd2) (w 0x182205ac2c30c5d 0x1a0436e40c387f2 0xd7c2bb413f8a32 0x1a2c34886dc851b)) (q (w 0xfe604789048527 0x1b42278c7830a95 0x15de184830d01b2 0x2052345c4410a8d) (w 0x50a368c83303a6 0x324c7c399007a 0x1e424f1c319063e 0x7540084abf83a6)))) (q (q (q (w 0x2b5e26c8d0495a7 0x2b8e71481d71b9d 0x202e40581d70fd5 0x2042578cce71031) (w 0x27240de481183a6 0x153c31b88aa9393 0x25d407685f095ef 0x203e308880f05ca)) (q (w 0x11d4565887b1239 0x19f456583a70a76 0x21ec2ac84750c22 0x19c454a8cd28a77) (w 0x20240a28827110e 0x26c68e850d14b6 0x184423a84cf0206 0x21ec407874509a2))) (q (q (w 0x274c6aa853a8ce3 0x2b2c27188991312 0x203c17282d308ea 0x27a443244e390f6) (w 0x11d434c84e30302 0x184438c887b101e 0x6041e0886489c7 0x203c271850d0ce2)) (q (w 0x138e23a861110f6 0x14ee23a8611153d 0xfcc1d346718232 0x28bc31783db093a) (w 0x274c07580f1099e 0x182428680690ce2 0xf6e23a861110f6 0x168a05ac6370169))))) (q (q (q (q (w 0x17c40fd81030236 0x253427185050802 0x26c43d85490f1e 0x27ac1ed851309a2) (w 0x209a24ec8b30112 0x2bac0dd81fb02ee 0x22cc24e866b028a 0x242c271870d0112)) (q (w 0x21ec2a4878f129a 0xf6c28984d10136 0x14dc413449d93d6 0x274c651817b087e) (w 0x15647708d7f028a 0x11d404d8b4713d6 0x22641ed851309c6 0xf6e24e8a2f0206))) (q (q (w 0x12760b6817113a5 0x211a01fc03f0271 0x1c02271c17702f6 0x2d6a2d1ca8b13be) (w 0xc4c40346718d5e 0x303c37984d509b6 0x163445188530abe 0x1ed438089df1236)) (q (w 0x1bb43cd821f0d5a 0x171c1388052843f 0x277c3da869516fe 0x2b5c33a8a490f3a) (w 0x176c38086ad043e 0x231403888d90cfe 0x1c3c58f87c507de 0xe7c46a86110e12)))) (q (q (q (w 0x21bc45188530abe 0x239410a8213041e 0x10fc55e88dd070a 0x1c643d86530d5e) (w 0x19fc46c83ff0509 0x231430887090dc6 0x21bc2b48071027e 0x239410a8213041e)) (q (w 0x2df461c4071870a 0x20cc4628d3303b2 0x10fc5718d6710d2 0xe7c30a8d29057e) (w 0x15b42b583a50746 0x84c107886f0d5e 0x135603881cf042a 0x2dc47488e0d0d75))) (q (q (w 0x1fd46b3844d1066 0x1abc109820f042a 0x215a26dc071039e 0xe7c0ec8b7d03b6) (w 0x24ba0edc3a50746 0x2424706813d0622 0x11ec07c86330c82 0x83c2b482150312)) (q (w 0x1c40e782130ade 0x18cc3b789588313 0x85470682d50dda 0x84c2b7820f0ad2) (w 0x189c52e469590f6 0x5c434a87291b56 0xd1432246f38016 0x2bf439483110586)))))))) (q (q (q (q (q (q (q (w 0x1bcc0c480070d2a 0x83c10a81db19c2 0x1c40e786af0426 0x135446e84db10f6) (w 0x26c41a886548313 0x18ec31c83150ce2 0x87c497844713be 0x146434088690e02)) (q (w 0x73c43788a310a6 0x163443d870f00e2 0x235438484d511ba 0x85410782130ca6) (w 0x28740c441db91ca 0x135446e858d0e1e 0x84c32988d50e12 0x23144728215041e))) (q (q (w 0x39c442b418983b6 0x1b445718cdf03be 0x8540ed88c50312 0xe8c109820f073e) (w 0x184403881cf074a 0x2982038c9eb070a 0x35b20c4c56d0ad2 0x1c410a89f10fba)) (q (w 0x87e1f78ace83b7 0x1ac21a2c1791565 0x62446c439f80e2 0xe8e340867f118a) (w 0x2fbc0e786a71065 0x117c384870f1386 0x168c1a88d6d1156 0x21ec038856f0ad2)))) (q (q (q (w 0x854109820f10de 0x1e0c1cf86c311ca 0xe96376876f0d76 0x5cc6a889390695) (w 0x144c293881506be 0x176c380879d074a 0x854109820f10de 0x1a4c4248308874b)) (q (w 0x88c688858f0586 0x235431c89f10b1a 0x231428c8bb90d6e 0x157c2b485db074a) (w 0x1c445188530ad6 0x84c107886f10f6 0xe7c36188e5042a 0x1afc39c86bb0f62))) (q (q (w 0x2b3c22f862a873f 0x1c42b78569118a 0x854109820f10de 0x23642e883ef0312) (w 0x23742b68569073e 0x84c107886f0746 0x6260ed89eb042a 0x1c60c480711615)) (q (w 0xe220c4c2ad07f1 0x1c6c63341db86be 0x2352107c0a10112 0x1ebc12e820f0e9a) (w 0xd3c4488d530202 0x81c104820503f6 0xb4050890903ee 0x1912109c07101de))))) (q (q (q (q (w 0x3a8a10ac4af0faa 0x39e03880e71296 0xe7e04c8949086d 0x105c568846f074d) (w 0xe8e038802d14aa 0x1c2a1cfc071073d 0x79477843a59c7a 0x19fc1bc880087f3)) (q (w 0xf8c6cf437985d2 0x105c1c2846f074e 0x47c016803514aa 0x241a26ac07101de) (w 0x23c0de44db9a6e 0x12bc26c883d0ffe 0x1e3c3c1894d0ed6 0x117c00a84d513d6))) (q (q (w 0x23c334455f8206 0x15ae4f58de90ad3 0x79c0d682830109 0x15ac7178dab06be) (w 0x1441e87ff0a96 0x15ae26c8372810b 0x54081855f010a 0x295421f841714da)) (q (w 0xd421e85010a0e 0x1354077811f005a 0x136c1518854810b 0x1abc257838b122a) (w 0x3afc38588830ee6 0x39aa2afc0151c96 0x1fe22b6cdab143e 0x15b42af883703aa)))) (q (q (q (w 0x3fc092812714be 0x73c6568c9f01fa 0x117c08189eb010a 0x10fc20b8027000a) (w 0x10f4280850714aa 0xb401a8a6d0ab2 0x1c426a80ef023e 0x2142378948810b)) (q (w 0x1c4077811f14aa 0x105e64f8cac810b 0xcc04286530745 0x216077811f006a) (w 0x263a146c0710519 0x113422243a380e2 0x111641b87e31072 0x23ac11182ad01c5))) (q (q (w 0x135647a887f0ff2 0xe7408f845d14a9 0x3bc042847d0742 0x152c26c8ae08abf) (w 0x1bdc3b78783095e 0xe14358456d8df6 0x19c62b68ce28adf 0x15ba20bc1cf082d)) (q (w 0x63420b8671144a 0x12641d0801508be 0x152a0c6cced08fa 0x1aec04787831b12) (w 0x2dd41cc44178cd2 0x63420b81cf0286 0x40c4f58a55087e 0x12640168027000a)))))) (q (q (q (q (q (w 0x21423e855f18ea 0x1c4077811f006a 0x6f41c0856c831b 0x23c52a843f03aa) (w 0x40c4f5818d1c26 0x157c08f801508be 0x10f20c6c0ef010a 0xb401a8005080e)) (q (w 0x27ac10f843c882f 0x105c0c6882f107e 0x47c016803508be 0x3bc042847d0742) (w 0x20bc567883e831b 0x20840f28142843f 0x136c10a85ed0622 0x105e5678d2b120e))) (q (q (w 0x16340f589970429 0x105c46388cf09b2 0x240210ac0150206 0x85446588ff10d2) (w 0x1b0c45a4215802a 0x101c0ee821f042a 0x295421e843f07de 0xcc002845f13d6)) (q (w 0xe740168027006a 0x11f424b84990742 0x2140c68c750062 0x26b2013c0ef023e) (w 0x21441f78031959e 0x252429f8ef3086a 0x1304077845f13d6 0x216038802708d6)))) (q (q (q (w 0x2ee6ae80bb0d49 0x63614f86051dbd 0x2ec33481d50fe1 0x1bfc4eb818d1aba) (w 0x1aec38586bf0f62 0x1764510834d134e 0x18a421f8a230baa 0x18403184350baa)) (q (w 0x25b42018a6f01ce 0x2ee044846b13d6 0x2ea0c6c55716cd 0x63404280ef0206) (w 0x9c26184c10232 0xe9c1918cd68177 0x29bc2ea861f0842 0x29450189170806))) (q (q (w 0x130c05d807108d6 0x9c08c80850982 0x100c52f8e86810b 0x464042843d0876) (w 0x9c23584c101de 0x79c0d4408580e2 0x636569875c8177 0x2120eecd5d1509)) (q (w 0x6f2042c02708ea 0x8563fd8d2703aa 0x87e3fb81d50ad1 0x20fa1a6c475004d) (w 0x1d7220bcd210d6e 0x125e01380ef0232 0x176c1f7839f03b9 0x117c690883f09f2))))) (q (q (q (q (w 0x1ec441788370982 0x2ad4385877d0d76 0x125c4f58085069a 0x125e013846b1072) (w 0x39c52f893f0eb9 0x12dc077849708d6 0x1c401384c10986 0xeec568866c892f)) (q (w 0x30742b884c318b6 0x29ea1ddc4c1096e 0x2b521fccce307f2 0x23c04987ed1d9a) (w 0xc9c02589eb158a 0x1afc39686690e72 0x7ac064449993d6 0xfdc02f83a7008a))) (q (q (w 0x1c44a48099073e 0x13e6314834e8193 0x1ecc03583e317ce 0x157e60e8571087a) (w 0x1403184f91099 0x18455c44f98abe 0x40c064849909f2 0xd3455a84c3096e)) (q (w 0x13042358497010a 0x2d2c22940c9804e 0x79474f8aa288a7 0x252404c839f00e6) (w 0x1bfc67141e580e2 0x1f5c0f284998e16 0x11ac55a89eb0e5a 0x484091873283cb)))) (q (q (q (w 0x5143eb83f919c6 0x27ac385872d0dfe 0x1262090cab50206 0x3240f281211292) (w 0xd3455a810313d6 0x13042358497010a 0x2002064c071004e 0x1fcc3f287f9048a)) (q (w 0x754090c7eb0fda 0x252438586ff042a 0xd3455a810313d6 0x11ac0738497010a) (w 0x32404d80270982 0x62409041e580e2 0x1c2c37f821f042a 0x3a7c1d3421593d6))) (q (q (w 0x2641cf83f700be 0x7940e88215043f 0xd3455a84b70206 0x11ac0738497010a) (w 0x26c0e780270982 0x1fc2073c0710192 0x114a0f2c7eb09f6 0x32b40b78dab04c2)) (q (w 0x1c44a4821e842b 0x87c10a80e6843f 0x21426080c9039e 0x2b4a064c02708d6) (w 0x15a400840e78232 0x40c073811913d6 0x2141a68ab501de 0x39e01380c9092e))))))) (q (q (q (q (q (q (w 0x211a10ac119004d 0x1cb44b581451352 0x40c4f5821510a2 0x2141a68ab501de) (w 0x10ea10ac0c9092e 0x11ac07389490982 0x211a073c071004e 0x276412e81451b56)) (q (w 0x1ebc3c08abf0e36 0x39c044802d0e96 0x130c25b80ef0206 0x125c042834d156a) (w 0x9c23580c90776 0x11f2013c2150136 0x3312042c3a107e6 0x27ac1ff84030062))) (q (q (w 0x4541f780ef08be 0x2844ae4031804e 0x45c042840700d2 0x32601880ef004e) (w 0x211c4b782a3178d 0x7840e48cdd0112 0x40c4ea870f03ee 0x81410482070a0e)) (q (w 0x32c3d786bf13ae 0x32420080311212 0x45c00a80ef022a 0x9a018c9eb004e) (w 0xea41d240c992ba 0xeec5b3801501cf 0x169c12e820f0f02 0xa1406588251122)))) (q (q (q (w 0x242410481fb0d5e 0x2841098207040a 0x143c24a80c9005a 0x3bc22f810313d6) (w 0x52064c031004e 0x40c1d484c10966 0x16b44d6420f88be 0x5a407787911aa6)) (q (w 0x5f40bd826d13d6 0xc45368437087e 0x45401380c90386 0x354c1d24213804e) (w 0x130401a801503ee 0x5f40bd82130752 0x117c08189eb0192 0xe92064c02701de))) (q (q (w 0x117c081821393d6 0x2ad426080150752 0x182c41d42158192 0x395c16a820d1772) (w 0x1d040fb871d17fe 0x194c1d088ef0aae 0xe741e3821504db 0x3bc260803508fa)) (q (w 0x26b210ac0c90062 0x214421a843f027e 0xc410a80ef0192 0x28421e40c993d6) (w 0xd360138031042a 0x9c1a68aa10191 0x24aa018c2150062 0x59c60489ad0d02))))) (q (q (q (q (w 0x33741a78851028a 0x141c27f88508193 0x5140e1843d07de 0x59e01380ef08be) (w 0x10bc52789670f5d 0x83c0b381c90112 0x1afc3b9877d13ae 0x3246a988470e16)) (q (w 0x7ec48481cf08be 0xc404d822303ee 0x59e4f5802701de 0x8dc1d283ad1559) (w 0x241400a827104b6 0x10ec04481170e36 0x2674107830d061e 0x211c38586ed0ee6))) (q (q (w 0x88c0b380c91aa6 0xc404d845f0206 0x1d640fb87491212 0x59e4f5802701de) (w 0x27ac32980e716cd 0x213400a845f0206 0x3bc0fd81670f02 0x27ac0648d5281cf)) (q (w 0x7dc484845f01ce 0x9c08a80ef004e 0x39e0e78a728193 0x27ac4f289650749) (w 0xf1c216826d0752 0x40c23e839d01ce 0x140e780ef08be 0x9c08b80150192)))) (q (q (q (w 0x73c4df40e78062 0x59e01380a10062 0x59c0738aeb0391 0x73c01380c90142) (w 0x2843b640278062 0x12ec27289428063 0x184426340c980e2 0x59e01383b301cf)) (q (w 0x69a073c02701cd 0x70e0f380bb0956 0x6b2107ca0b1135 0x17431586990942) (w 0x5bc5d0834b0ab2 0x3afc317421586be 0x128c09180fd0c96 0x393a136c1ad034e))) (q (q (w 0x1e603c805d00b2 0x37b422e812917b5 0x393c10587771822 0x79c0308aeb00ce) (w 0x944006412980e2 0x28841bb837b0246 0x4a413681c306c6 0x8544c1855900f2)) (q (w 0x79c3588aa70b5e 0x59c0028b47045a 0x1c401380e7098a 0x47c07384c51616) (w 0x36ac4c14079800a 0x100c2ac806b00d2 0x47c0138b4700f2 0xd7c2554079800a)))))) (q (q (q (q (q (w 0x1ec0f381a70176 0x39c03080c881cf 0x49c275891d097a 0x1408f802700f2) (w 0x1abc1c5407980e2 0x48e038874e81cf 0x49e76f8295121d 0x81a094cd5d044d)) (q (w 0x30d472541678232 0x85603883a68387 0x2472113c0711285 0x1c454b426d80e2) (w 0xe7e03884be869b 0x24f21d0c0711505 0x1c435943a580e2 0xeee03885f2874f))) (q (q (w 0x32007c071001d 0x1c4004400d80e2 0xfe60388c188013 0x2eca203c0711215) (w 0x1c4277442d80e2 0x114e03887c2885f 0x250222ec07118d5 0x1c41ec447d80e2)) (q (w 0x125e03887e687b3 0x297a24cc0711805 0x1c460544a380e2 0x12de0388d0e8957) (w 0x17c225dc0711aad 0x1c432444bd80e2 0x13060388e5a897f 0x3a8a261c07117f1)))) (q (q (q (w 0x1c422c44c580e2 0x13be038894688b3 0x35a227cc0711369 0x1c43d344ff80e2) (w 0x157e0388bf28a0f 0x377a20ac0710829 0x1c41f4456980e2 0x15b6038894887d3)) (q (w 0x14fa2b7c071117d 0x1c4636453f80e2 0x17c603886cc8bdb 0x1dd22bac0710ae9) (w 0x1c41cc45f380e2 0x182e0388d9e8733 0x8f2315c0711a91 0x1c4692423d80e2))) (q (q (w 0x112e038844a8c93 0x184a336c0710cdd 0x1c43e8461380e2 0x40603881008cdf) (w 0x28ea238c07108e1 0x1c451f467180e2 0x1a9e03886ea8d2b 0x5a232c07108c9)) (q (w 0x1c44c6401780e2 0x1b360388d128d67 0x203a368c07113c5 0x51450c407180e2) (w 0xd4402946eb86a2 0xc441c583870546 0x1bce65689c280a7 0x179225ac4b51991))))) (q (q (q (q (w 0x179611f85f506fa 0x17d644f810f172d 0xe4c1c7825d0b91 0x22241b585b907a2) (w 0x186c20d826c86d7 0x258a0e8c1d11366 0x18ba1e8cb47004e 0x5b40d5455d8aba)) (q (w 0x2efc3364709885a 0x1a0c457470d8aae 0x1c3638683d08e1f 0xffc49d8a990859) (w 0x40c29b471988ea 0x3ac25d434d869a 0x24ec57582690306 0x11d430887191dc2))) (q (q (w 0x1c6638788888977 0x1fb40be808f1055 0xbe404484570c92 0x337441547338112) (w 0x1a9c517889f021e 0x1ccc1508253171a 0x1c6418681030586 0x24dc35687390612)) (q (w 0xe4c2be87a113ae 0x9d44528223071a 0x228434088ae8e33 0x15f449b86ad0e32) (w 0x22941c9838d0446 0x25843a4471984ea 0x1cce60981e113de 0x227c0a2839f1141)))) (q (q (q (w 0x203456e81bb194e 0x1fb457e808f195a 0x1b141c886b10db2 0x20ac3d0894d0622) (w 0xe4c111857d0e66 0x1c6413a88a5071a 0x152c29388ae873f 0x1fb457e880d03ae)) (q (w 0x1b141cf843f08ae 0x15f43cf89990622 0x22941c683930446 0x1ab21cfc71904ea) (w 0x88c2be89370e1e 0xe4c1c6839f1112 0xe7e4f58275114a 0x24dc356867f115d))) (q (q (w 0x229c1b782230afa 0xe3413a88a5073e 0x1e6c376439f8726 0xe4c1c68a628db3) (w 0x2d0458c87488e1f 0x22841ff84750f0a 0x19fc34088a70c22 0x26442ab83ea8e33)) (q (w 0x229445383d1077e 0x1e6c3d4870f0b86 0xe4c1c786ed0d5a 0x1c641cf88a906de) (w 0x10843074393915e 0x15bc5b285d10e92 0x22942ab83ff1d16 0x24dc518870f114e))))))))) (q (q (q (q (q (q (q (q (w 0x12b445087710ee6 0xe3c1c684d9159e 0x22bc1cf836f0722 0xe4c44f890d115a) (w 0x10862ab81008727 0x229c34488a51142 0xdbc1b5870b0e1e 0x24dc3b983931112)) (q (w 0x2b3c45045c38ee2 0x22942ab8101115e 0x1f4376879b0e1e 0x229c1b78391071e) (w 0x31e21b7c39306d6 0x21321c6c391071a 0xe3e32985570a4a 0x1c3c49b8265115d))) (q (q (w 0x227c1c78391914a 0x229c1b788ad071a 0xe7c454836b0b86 0xf421b7c3931112) (w 0x1f242f8438d89d6 0xe3e308855707a2 0x170c45385f50722 0x22241b7882b06d6)) (q (w 0xdae1cf88a90726 0xd36289843f0699 0xdbe1e884071365 0x2f1a1b5c36b10e5) (w 0x116430d439183d6 0x268c34089ac8727 0xe7e0b7816b064e 0x2d941ff8eb90c1d)))) (q (q (q (w 0x149623c81f688b3 0x21da2e1c3ff0cd5 0x14453345d1954a 0x1edc552830f1ae2) (w 0x17c61b5894d0e72 0x1f1433a8e811201 0x17d635d87830a9a 0xdac28b85151645)) (q (w 0xefc35180148e1f 0x155c44147198752 0x14d629a8e4a8e67 0x184410a866d0771) (w 0x132c5cc85248773 0x1f6426045258c22 0x155c3088b991962 0x11e40c883a68e93))) (q (q (w 0x6462ab86110016 0x19b41dc846b0995 0x32ac3a043a78c22 0x1d240c881f700d6) (w 0x6462ab83a71996 0xee62ab8a6f08f9 0x7dc29284790ba5 0x332c3a481910772)) (q (w 0x133a0c8c557074e 0x2e641e283eb0c52 0x10fc2d043a78c22 0x27ac37643b989fa) (w 0x18dc22f863287d7 0x168631b862c8a4b 0x174e4f586d90af1 0x232a319c56d1d25))))) (q (q (q (q (w 0x27ac3fd81d50bea 0x11f429f80a31072 0x2e6426784d108d6 0xf166e683c50232) (w 0x75c41c8ed31035 0x37342fa446b83aa 0x1fec23584d11196 0x1074261446b93d6)) (q (w 0x79c2358173085a 0x107613684e906be 0x37344768d271209 0x1d0c0b98611078a) (w 0xe242ba82a31b56 0x22041af81e71da6 0x1b6675e845c88d7 0x1d063a186ed8232))) (q (q (w 0x17403584130359 0x364c37681f900c6 0xd7c0f38acd1b56 0x1abc3a086af083a) (w 0x32ba035c46b083a 0x99c477855700d2 0x5fc0c0878c80d3 0x2ce32980b2883b)) (q (w 0x1a9c49d841f05f1 0x3ac1728a2f0ab2 0x1cb220fc0f301e2 0x107c45d810f1b76) (w 0x20e40bf81450112 0x107e4f5888102ee 0x6ec37f8dbb0e15 0x20e40bf8145083e)))) (q (q (q (w 0x20e220fc9eb02ee 0x107c235c81b03a6 0x22ea20fc16d02ee 0x514396810f186e) (w 0x5dc0b6846b1072 0x107c05980cb1102 0x12f2059c9eb01e2 0x1bb6059841f8226)) (q (w 0x199a3a0c1111455 0xb0c4ef862f0c6e 0x43c57286a10df2 0x365c6e946a186ae) (w 0xc644bc831f0c5e 0x7a44a8814301da 0x13ba3a4c04501f2 0x4b46d18dd300fe))) (q (q (w 0x1d2e0f48319063e 0x31046d180e70c5d 0x178c306896e8e9f 0xc5433383550406) (w 0x1ae44dc89df0822 0x1ab43808efb0d7a 0xc041c186370546 0x3b43a782d906c6)) (q (w 0x1143a4874b07d2 0x236c43080d301f2 0x7a448088ff0a26 0x27523a4c9eb06d6) (w 0x36ec3a487fb03aa 0x1434565852b085a 0x43c44b847b0166 0x1bb448a88bb1072)))))) (q (q (q (q (q (w 0x248c4e1474993d6 0x1d2440d846b15ca 0x11ec059850d0a26 0x20e408788ff112e) (w 0x391a3a4c6ed1176 0x2cc23d86bb1dc2 0x144c4e1878313d6 0x22ec23d80b30a1a)) (q (w 0x1bb648686ed11fe 0x1bb40e78cdf0e91 0x3b82376c881121a 0x190441280b308f6) (w 0x2cc00580070dda 0x1bb63618bba8167 0x1d2632487cb1581 0x374a19bc351066d))) (q (q (w 0x24023a5c31f0632 0x206c05988cb0a3a 0x255a28ec74102c6 0x37fc3e683ef13f6) (w 0x249435d84a504a6 0x2cc74e81451196 0x24044f5889706ae 0x58c40d80071862)) (q (w 0x240228ec51d0e82 0x373439647418a32 0x1d664f588bb021e 0x50c24780431ba5) (w 0xb441b8476d8646 0x2aea1b8c66f1ba6 0x20422883710572 0x38ec07c876d085e)))) (q (q (q (w 0x74c3fd881b0646 0x2cc3ac81cf03aa 0xdc628e88391102 0x50c07780ed0e9d) (w 0x79c07c80431d2e 0x253c480474f841a 0x7543db86f70f06 0x308454e47598ff6)) (q (w 0x345c0758e97027a 0x374c16883010c6a 0x3e43ac874f0cde 0x245447e881b03ce) (w 0x220405988cb06e2 0xb4628e88391176 0x29441c180eb01a9 0xb441058e3b06ca))) (q (q (w 0x206c0f380f9000e 0x232c1b8891511fa 0x20e445d88810166 0xb7c38740d58a3a) (w 0x1e0c3218549129e 0x1bec37b83cb1236 0x1edc29e869d139a 0x2ac2168c9eb021e)) (q (w 0x6c40d380f101e6 0x7543fd807f1b2e 0xc643a5866f05a2 0x79c06a8311063e) (w 0x206c07c88ff11b6 0x232c1b8891511fa 0x20e445d88810166 0x1d0446540d58a3a))))) (q (q (q (q (w 0x373433a42d18166 0xb4616889eb0166 0xc5415186e90bc5 0xb641c189d706aa) (w 0x1afc29986bd0d72 0x23b431b8c4112f2 0x225c0788ae70c5e 0x22044308a3d034e)) (q (w 0x10244de88ff1b9a 0x240405988cb0e82 0x9b40ea87fb0102 0x184423c81130996) (w 0x74c40d80f901aa 0xb440e7851d1072 0x1d2c3a7437193d6 0x206c1b883650cde))) (q (q (w 0xb440ea81d30ff6 0x132a168c51d1072 0xb4426883718226 0xb4606a84790c22) (w 0x11e416884eb06e1 0xa7a06ac0d50c22 0x27ac14e429f93d6 0xa6e4f5829a853b)) (q (w 0x6e2150c9eb0541 0x27ac0de41b993d6 0x6ee4f581ba837b 0xc2a0dfc9eb037d) (w 0x27ac18642d193d6 0xc264f583088617 0x19a2186c9eb061d 0x27ac33a430f93d6)))) (q (q (q (w 0x14f64f58ace8a3b 0x1a6a2f1c9eb0f89 0x27ac34e466993d6 0x1a6e4f586ba8ceb) (w 0x1afa34ec9eb0d79 0x27ac38046bb93d6 0x1afe4f5870a8d7b 0xa356c9eb0d59)) (q (w 0xdac369400386d6 0x1b561b586d48da7 0x41e4f5836b020d 0x14a2380c36b0efd) (w 0xdac3aa452986d6 0x1d061b589ec8e17 0x1c1a3a5c36b0ead 0xdac363470786d6))) (q (q (w 0x1b2e1b586ca8d8f 0xb9a396c9eb0e59 0xdac31e42e786d6 0x1d3e1b589b08c7b) (w 0x31823aac36b18a5 0x27ac653475786d6 0x1db64f5881c8eb3 0x1b72112c36b0449)) (q (w 0x27ac29b46dd93d6 0x1dd61b58d4e8a6f 0x2f423bfc36b0f59 0x27ac35c47a786d6) (w 0x27ac1b582728d73 0x1eb64f588cc84e7 0x350212fc36b04bd 0x27ac5ac47b393d6))))))) (q (q (q (q (q (q (w 0x1f164f588548f87 0x1642306c36b0c19 0xdac556459186d6 0x1f2e1b589108f93) (w 0x1bba2cec36b0b39 0x27ac47b46ef93d6 0x14ce4f585328fa3 0x244a0b0c36b02c1)) (q (w 0x27ac20547d586d6 0x1f661b5885a8817 0x34123eec36b1bb1 0x27ac35b47e793d6) (w 0x1fb64f5892e8d6f 0x1f4a3fac9eb1965 0x27ac49547d393d6 0x1c7e4f5871e900f))) (q (q (w 0x140a406c9eb1df5 0x27ac2df450393d6 0x13861b584e08b7f 0xf5a407c9eb1605) (w 0xdac30b43d786d6 0x17264f585c88c2f 0x1d4206dc36b01b5 0x27ac425475193d6)) (q (w 0x16b64f585ac902b 0x12a240ec9eb13a9 0x27ac08444a993d6 0x20864f58a108213) (w 0x286a166c9eb0599 0x27ac707482b93d6 0x21264f588689067 0x28c2303c9eb0c0d)))) (q (q (q (w 0x27ac0a4484b93d6 0xdac4f582448293 0x90e4f58242848b 0x1b8a0f1c36b03c5) (w 0x27ac222436b93d6 0x105e4f58416888b 0x4fa371c9eb138d 0x27ac2d1413f93d6)) (q (w 0x214e4f58a908b47 0x15da42ac9eb149d 0x27ac149457793d6 0xa2e4f5828a8527) (w 0x2722090c9eb0241 0x27ac1a6485b93d6 0x17c64f585f0869b 0xc2a2fac9eb0be9))) (q (q (w 0x220476f86bb0e72 0x21a65668d8a90cb 0x190407580b301aa 0x74c39648738f1a) (w 0x2c03c881b1b16 0x373408181b310e6 0x11d42008b4090f7 0x45c41c887310f6)) (q (w 0x107620e84bc90e7 0x232c6c58955100d 0x36ac2b68bfc90f7 0x2de428e488980d6) (w 0x206c4aa887b03a6 0x37344de88891133 0x22263088873083a 0x373444487431131))))) (q (q (q (q (w 0x22263088873083a 0x190406a814510d1 0x21cc20e88890f1a 0x21a4290883890d3) (w 0x614444883890d3 0x5143a18c3101aa 0x356439841d10d2 0x140c281190a76)) (q (w 0x6160d980d5000e 0xe220ec11901a9 0x330c1e0809d0456 0xf141af806b007a) (w 0x5cc20e861101aa 0x7844b04185830a 0x3540c28839078b 0x274035887a830b))) (q (q (w 0xf0454f845f044e 0x61429088391b9a 0x35408c8611137a 0x184406a81190db2) (w 0x1ac08c84bc80d7 0x19a2035c0d5030a 0x36a05ac69d016a 0x6cc3eb40d58d12)) (q (w 0x61630889bc81b7 0x27da03cc00b00f1 0x193c309441d870a 0xdd635783748a77) (w 0x35200bc653002d 0x184440940d583a6 0x22404c85028c27 0x220413e87e88db3)))) (q (q (q (w 0x1fec09087e28e87 0x332420384368243 0x1364087883c886f 0x12b4259867313b6) (w 0x12ce00a83a917ca 0x1f8c41a8a711079 0x24d470546739072 0x75441c88371aba)) (q (w 0x204e20083d88faf 0x1f5a434c43f0db9 0x21ce34d81210f62 0x19cc43dc1d50855) (w 0x1dc43b987b50d7e 0x12b61a184d9095a 0x1b4425682b517a5 0x29646d581410646))) (q (q (w 0x47c00a81cf00c6 0x217c6648be50752 0x2c22f83df0862 0x2842008005078e) (w 0x100428888130132 0x10ac0ea8472895b 0x10fc6d5880d0857 0x6b4289842d07da)) (q (w 0xc7c1a183650b62 0x18c0a083230da2 0x2c0028015023e 0x2646568dbf098a) (w 0x73c40980590142 0x25121f6c4ad0802 0xf844a243e587ca 0x32b431583e507da)))))) (q (q (q (q (q (w 0x12b440980a10132 0xd9412081ac87db 0xf941f081410da2 0x32b431583b5086a) (w 0x2c002811f07da 0x28402c80990802 0x100433581cf1026 0x13541bc830e80b3)) (q (w 0x35740938ecc86f3 0x49e05080990db2 0x37d21f2c4010cd5 0x1aec4cc86df0de6) (w 0x21c21f6c0150d7e 0x4a2027c7e9009e 0x2d24027847f15ba 0x18ac10a842507da))) (q (q (w 0x9041d48431076a 0x204c05080990112 0x117c1f2801500b2 0x144428784950a26) (w 0x2f945e9404f8802 0xa8c09384a3098a 0x1435d89d71382 0x12541f288130112)) (q (w 0x13c20085110a1e 0x88c166404f9c96 0x209c41c87e3106a 0x21fc17485a28253) (w 0x43c1a888871102 0x18c04483790696 0x276c174851c86f3 0x217c1d483f915ba)))) (q (q (q (w 0x2241bc84a3098a 0x5402c88130132 0x1254289845f07ca 0x1004288804f0a1e) (w 0x276c5a48742809f 0x10943a886ef0f06 0x2b7410a888710fe 0x9041d48431076a)) (q (w 0x204c04c8089009e 0x117c1f2801500b2 0x144428784950a26 0x2e1c1e3404f8802) (w 0x13142ec83bb0d82 0x24d422182e7107a 0x1f3426b84d9087e 0x38143a886ef0dba))) (q (q (w 0x20c43f1883f106e 0x28404c8005009e 0xf9400a80591026 0x144428784950a26) (w 0x1b14259404f8802 0xea42be879f0ee6 0x20d40948223098a 0x27744e14129904e)) (q (w 0x2f94595888513b6 0x128c26287490752 0x10943538129002a 0x15bc2a786230c3e) (w 0x13c03185d511de 0x117c2878513092a 0x28402c83e50a22 0x100440980890132))))) (q (q (q (q (w 0x1bdc2784241800a 0xde63a48aa5087e 0x1134156878b0c09 0xde43f488810e86) (w 0x4a42ec80150482 0x188c30f84250d4e 0x1754477856f0a9e 0x144c24a804f00c6)) (q (w 0xf94288845f0a1e 0x22404c80a100b2 0x13e00284011026 0x1341a684730f85) (w 0x288c3a98b09195a 0x144c16182d50422 0x11d45f6876101ea 0x175c2f9843f0c12))) (q (q (w 0x2c2ea82f91a7a 0x5c403381450802 0x13c0bd818100c2 0x200c2d6883e809b) (w 0x1403886c880b3 0x13c0c080610802 0x6ea026c04d0ab2 0x18e37f810f158a)) (q (w 0x1acc07ac9850c5d 0x8f42378a090942 0x6040b8800b195a 0x5ec0308a9313a2) (w 0x13c20081cf000a 0x20fa094c04d0ca6 0x172c6f58a1906ae 0x514401882911de)))) (q (q (q (w 0x5ec0c0817100ce 0x5ee200804f009a 0x8f435f80630e59 0x1345498015028a) (w 0x4a402780610802 0x1a8440c406382f6 0x9060d7887f11f6 0x222c44a86ef1139)) (q (w 0xb0c4c286790482 0x144c20384a10c5e 0x11bc45e8a090afe 0x5c40a2800b00c6) (w 0x5421c843d0302 0x5ec09480611526 0x13c033840111de 0x23bc725804d0ca6))) (q (q (w 0x1004026818100ce 0x2492027c04f009b 0x2024438888706ae 0x3a247344063946e) (w 0x31dc02781fb009e 0x4a608181bc80cf 0x1c20bdc4750a19 0xe646e042419396)) (q (w 0x31c15c82b310de 0x754400803d0102 0x85441f81cf19f6 0x61430889ad0736) (w 0x2ec5ca8ac68777 0x1a621f2c0f90362 0x200457389190ab2 0x132c10a84eb03aa)))))))) (q (q (q (q (q (q (w 0x20fc1dd84791586 0xa821ddc1850c22 0x17543d0825313ae 0x1a642a785590afa) (w 0x109457388f30446 0x2041f288870832 0x13ac67d81d51002 0x133c26582150752)) (q (w 0x20fc0e784791586 0xf9604481850c22 0x26b40ea809d1001 0xeee41f83bb07ca) (w 0xf963f38b3d1415 0x40c50586db0615 0xfb63a28a2f0752 0x113c2f38d7b04d1))) (q (q (w 0x258466f89ac87f3 0x180a218c04f03c2 0x1a6c3e887b10ae6 0x183c1ff8066889f) (w 0x1b1415d8c7c88ff 0x280460385ab0577 0x20e2256c1cf0d8a 0x24ea259c7fb03aa)) (q (w 0x22f226ac45f085a 0x10bc0a144f18aae 0x35141424325864a 0x24941ab8790850b) (w 0x6e2217c14502d2 0x179c10a456f929a 0x15fe6f088288ae7 0x20e22d5c2230611)))) (q (q (q (w 0x1fb43f3858b14a6 0x175e22f88068b63 0x249412a825b0f91 0xce635d86df0672) (w 0x1cc0d382f113e9 0x1b2c3ad407386c6 0x46403c820485e3 0x17ce2c889d88bcf)) (q (w 0x67c045845104d9 0x4e40cc81410346 0x10c18f8cfd0bce 0x22e0e782b91986) (w 0xe64040897f10ad 0x2f6c06380cf0da2 0x61c07f8131024a 0x1fc43741258706))) (q (q (w 0x68e1c181ad0632 0x18261b1836510dd 0x283403081130775 0x1fc64781248777) (w 0x68c18c886f0776 0x73c04586090706 0x323c03081248347 0x388c03f81ad150e)) (q (w 0x146472183830632 0x144c04581cf0346 0x6c409a8ebc8347 0x1c21ddc07f040e) (w 0xc641dd86239a8a 0x18ae0b8816d0706 0x81a335c3190c45 0x5c4315866b0b66))))) (q (q (q (q (w 0x68c289808b02da 0x144c0bd81cf0706 0xd9431145b38346 0x68c2d9862b86c6) (w 0x22c31541a38116 0xc6404586228b67 0x18ae0e785b30706 0xe6c5ed842d0775)) (q (w 0x3421cdc207007a 0x69c216813112fe 0xe6c03c8171035a 0x16cc1c1862b00fe) (w 0x13a468a439b839e 0xe6c08980f90e12 0x132a1cdc1cf0b66 0x3a6c27780f3026e))) (q (q (w 0x3e4007807f150e 0x358a1ddc00b0226 0x15b40408d17141a 0x132c4a88495042a) (w 0x101c6674495830e 0x61c24a826d026e 0x12562b680d0830f 0x36c46a241a18342)) (q (w 0x6840928883141a 0xc8c0c380ff0262 0xe0c18c83bb130a 0x56c2eb8982824b) (w 0x211c74a875d03f6 0x46403c812d10a2 0xe0c18c83bb024a 0xe6c0d1808b039e)))) (q (q (q (w 0x351401388bc825b 0x1f342d08bc0830f 0x22446a284fb0ef2 0x13ac62086308343) (w 0x61c0d0845f0996 0x390c61386091a8a 0xd8c1b289a10cde 0x68c1cd812d06a2)) (q (w 0x125c43a412d8116 0x4642f641879a8a 0x399c0ed82070347 0xc640c3807f0a12) (w 0x4b473583d506be 0xd1a096c08b039e 0x61e1598569092e 0x1ca1cdc1191601))) (q (q (w 0x3f41cd820902de 0x22c0e781870632 0xd840074073825a 0x4b4159808b00e6) (w 0x24642ac897480e7 0x2fc13681a70982 0x44c67e813d0172 0x22f20c3c0fd08da)) (q (w 0x87c48c8559096a 0x2e413684e50982 0x82403c813d0272 0xc6407e839b030e) (w 0x351414b8882830f 0x73c0398187092e 0x1ce09682b30116 0x14640d0845f0779)))))) (q (q (q (q (q (w 0x18246a286231c46 0xd8c4d0866f184e 0xacc039835106be 0x1ce308808b025a) (w 0xe64670800f157d 0xe241c382b30da2 0x22e66181cf0d5e 0x4b66e781d319c1)) (q (w 0x36520c3c5410d39 0x330c09681cf0042 0xfb20d0c1d300e6 0x1c5c3f3882f09a2) (w 0x2bdc69f42978d06 0x1f0435d857913f2 0x1cd43988739126e 0x98c1a382c30612))) (q (q (w 0x88c2c682971052 0xd8641e8a07106a 0x85c41a8b6d1525 0x3a43cb8223046a) (w 0x25f441486d70aee 0x1ec41ab87390f52 0x1aec35686370c76 0x271435b87510b46)) (q (w 0x149c1b08a8f1c0a 0x22c362883919f6 0x208c418831104de 0xc8c41e809b1006) (w 0x73c0d082b30706 0x22e0398cc3025a 0x172c41a8223052d 0x149c1ab86830b46)))) (q (q (q (w 0xa5e081830a8343 0xe221b0c22307ca 0x330c09682b30116 0x22c2045c073039e) (w 0x1a621ddc08b06ee 0x220c613846d08f2 0x309c078841e87cb 0x199c23a86370c5e)) (q (w 0x1a6c38b87cd105e 0x107e29383ed86a2 0x39c67d84730afe 0x22c0e782b306ba) (w 0xeee1dd80731006 0xd9a236cc231b95 0x22c03983bb00de 0x207c27584c68777))) (q (q (w 0x15e42be858d0752 0x204403884750a9e 0x1af4111893705da 0x26c2ef881704ca) (w 0x12d60e9881b0c22 0x1b7c28980bd19e1 0x2a3c35d85a3101e 0xa3c67d85eb096a)) (q (w 0x15fc30883510502 0x1cc1b381d31036 0x8205ec3bb0116 0x4b418f8af303a6) (w 0x22c03980bd06ba 0xaec09640bd8776 0x39da140c1cf16ea 0xafc362808b051e))))) (q (q (q (q (w 0x2f41408367017a 0x3822045c0730116 0x204205ec08b0632 0x18bc35e847505da) (w 0x20a2140ccfb0afe 0xd441408803083e 0xbf4177861119f6 0xc641c380730116)) (q (w 0x1d3a140c1cf0116 0x6843e98315088e 0x195433388350c72 0x168c3e686110b96) (w 0xd5c411883d0d36 0xbfc1cd41a18a4e 0xe0c15181a085df 0x73c414852707da))) (q (q (w 0x22c18c82d90136 0x8435780bd08d6 0x1cc1408cfb0d86 0x1cc140802103a6) (w 0x17ac0e98472817b 0x18ba05ec073017a 0x11d40bf81f705de 0x26541678a170852)) (q (w 0x1abc61a8d3f0dea 0x68618c835b070e 0x94c50385511069 0x8441678a171b0e) (w 0x68435d89d706b6 0xe0c1518cfb0136 0xc6405e81cf06b6 0x840e980730116)))) (q (q (w 0xc6405e835b070e 0x1ce0e780730116 0x88436787cb0be5 0xa7c12d82550436) (w 0x22e35d89d7053a 0x83416086c5180d 0xc641b183830422 0x2f60398cad039e)) (q (w 0x32623e80c907a1 0x83452881130411 0xe6401f80088343 0x1e40c6403f8232) (w 0xa060398cad0226 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,710609925079028620164577091598),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1753174),(11,9187564043225643221160),(16,17248256028),(17,7261360160768999016161786257309768),(19,1728663),(24,10671595659),(27,1157540562015821913),(29,1558295503815794717),(31,7932910694196772503687),(38,14698111115),(39,1794187),(41,63145794360391309536781657977094242361),(44,5829873755909666373662),(49,8633913981796855758874),(51,1058466873409618054),(52,1080993118688862347),(53,131955825270896),(54,114362967793803),(55,103916399476766),(56,124259512541370),(57,118208104374305),(58,71333560125763489681776779),(59,1157540563022454873),(60,86871955923083),(62,16711630971),(66,963886332492996754),(67,1058466319089909895),(69,2474701577487046083154004043620366),(70,10589070657840719593494),(77,442401),(88,132503701790865),(89,131956093378672),(90,609129972435487401204353785878),(93,990878240020267148),(94,118209647984673),(97,1058466873409724621),(98,66498631664601462463430801),(100,15503909006),(101,15704932475),(106,3689758674745876013085),(109,981886983817388059),(112,136355146326136),(113,1771058585456223633425),(115,135802035503264),(116,1108019664456736915),(122,9076897078035382476946),(125,815238954265763984),(128,129207784661178),(131,1012721393541430119660534218762),(132,11437373171306787553299),(144,594281947880330431092402610192),(145,103915124400267),(146,2743288421370037645041027557574123320297832593),(147,747788327911658720464097861681),(148,1288112508703596558),(149,65591900280287259140407436),(150,6641602578040927518753),(151,8117544776917985763467),(159,68725584298016),(164,515019932565195068721147928598),(176,222846737750257574251306500102),(178,87971601817739),(179,968369037775093898),(186,981902928750305415),(189,120960977658010),(194,14430150806),(195,4501550553317958418465),(196,4501514517371563532305),(198,5829828732011913723937),(200,129208120172694),(202,1558295504352665629),(203,65289668897444495090655367),(206,62871116281940435107168392),(208,532369834158857803145422127238),(209,141301673762951),(215,549497982371119130),(220,1288047087694594070),(221,1288047087694594062),(222,1288047087694561294),(223,1288046537603203086),(224,17248280630),(225,15704957051),(226,14362001441),(230,12987070844371237863453),(232,9445818460257509834928),(236,10671595667),(237,1153024320756514973),(238,13577884589031882063902),(239,10671497351),(241,1747451637243011144),(242,856720400505489511869548060688),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(257,14905419600110310195234),(258,92918531571846),(259,95117554827398),(260,99515601338502),(263,886440028391846142643997720614),(265,549486988798509078),(266,14228750536),(267,23757373539),(271,954871983392301195),(274,31133529438102815655477258),(275,119311240315022),(276,11275657350),(277,15436415143),(278,15436406918),(282,80274080784414),(285,1612345298024603689),(286,1040451924674093198),(287,1121528814071767266),(288,124259512541331),(289,56220806644816672702324758),(290,2535603291982146893517931847893023),(291,1035929631000461414),(294,129207314210897),(295,128102769434758),(299,1080993118353334442),(303,1837537374155546696),(306,233104854622267),(308,9445818462455861821578),(309,128654404575370),(310,14564384972),(313,50180385232885341968700090921890496518),(314,1974503),(317,11585104777371481120794),(318,1585329197415661585),(319,1067481769178652810),(320,968360791437787169),(322,1058456975187476648),(325,6125867112462144312339380281851942),(326,1153024319682748570),(328,67133721412309223028738880079508340770),(329,563014282167058464),(331,1396198901371297830),(333,166029477363750),(334,166029477363726),(335,166029477330958),(336,166029074677774),(347,1121528812594897041),(349,16174620832),(350,1153054011261526161),(356,1378131176279400466),(357,1378133375302656018),(358,4169378512716945301518),(359,12550840499),(360,1396146674501828630),(361,12550824083),(362,102266662445202),(363,77682044050771621692358801),(370,124259512541362),(371,63140865403077601766902185187863003208),(372,15704481846),(373,127243722429311588778786836),(374,126039593055909341789904927),(376,1472695771055865862),(377,124259512541365),(379,136355885326516),(380,129207314808974),(388,1396146674501828646),(389,1396146674501730326),(390,1396146124410372118),(391,549456748805799950),(397,136901748498592),(398,9445854496202495295669),(402,9187397375950811463816),(404,140754199773245),(411,11585406525693340565546),(412,302087594944998184267169349638),(413,11585104750433446215706),(414,58827899101234),(415,123323641946887139759349767),(416,74959230536721839469887518),(417,1116979578671136801),(418,842261101920002187),(420,871584749912809560241613758496),(422,609133300412986626030239473690),(432,59489240967483600923038722833315725367),(436,11585118260682304167978),(437,549505680831807520),(438,10551947470165694996494),(439,127008425828554),(440,1108004270019068051),(441,1585333595194130464),(442,1157561458844197011),(444,39050514605198444086223232217339125774),(446,1121528814071767221),(447,6826092539524871831700),(448,2040049),(450,2040055),(454,16711999703),(455,15772475607),(456,16711549073),(457,9445818463006087315601),(459,16712114357),(460,12416548999),(463,842259452384034939),(464,968389382297403539),(465,7969768146949297545351),(466,74962477695182193261347014),(467,77682339387845028495933575),(471,1468220762355195910),(472,1468229558448218118),(475,119859250684024),(476,856714354252978881046036226074),(478,135255098540210),(482,1302663),(486,120407194837142),(488,15503917271),(489,16174424169),(490,16711639197),(491,1837523629521952844),(492,120410080493710),(493,14698602550),(498,74962477632122999901995188),(500,8154379716069413798036),(501,3440762),(504,32040223946946570214768650),(508,1153054011530256570),(514,136904365981874),(515,14832836817),(517,549489187485909018),(521,1080985420160958606),(522,1153024870780854432),(523,65892286889627516037586974),(526,136904366006482),(528,129208120205498),(533,837756401774190625),(534,121510733349021),(535,36390841671544595699127860493302587434),(536,14698143868),(539,69521389066120537608142982),(546,8855491084564472594462),(549,1040451924875534486),(551,36876406948852239436218410),(553,9150666053678626570438),(556,1080993118353580167),(557,9445818460256570048657),(558,1108003715900620935),(562,9187586566721338179765),(563,1522266157712302098),(564,66196141802109452939427862),(565,1080950782457413665),(566,337600986614789164199783578145108064796806),(567,14698586323),(568,986405429805555859),(569,102265185591326),(570,14698602707),(572,14430134419),(573,14698569875),(574,127008022642830),(575,129207382008016),(576,16712114389),(583,16711876789),(584,140749300899999),(586,7822212208757929246856),(587,98968060395688),(588,119311441748110),(590,986374640459890742),(591,455616342022563347078038306952),(593,16174973137),(594,414381198463688733),(596,4612095893826194112543),(597,121510599155912),(598,1085454382152155169),(599,1540279456911474710),(600,1540279456911376406),(601,1080950781652107297),(603,8043591158639566749789),(605,633898146565702603329471201438),(606,120410952908950),(607,98967590625448),(608,1040450825364340878),(609,986399382491603098),(610,132505379881158),(618,1058466322378367059),(621,136353804157017),(624,36271464338121268625244232),(625,8080511661237051899962),(627,120410147864699),(630,120405583929433),(632,9076856557185218855058),(636,9076779986643691339944),(637,12765561280206010277919),(638,12765696388745191309338),(639,65893357062023359596052636),(641,91282754872004460325158926),(643,517514552912656481250752692360),(645,8117553796212875042955),(654,67076384030752),(656,14429708442),(658,124256760275027),(660,307039356319764441765379637276),(663,14832845001),(665,68727262109756),(666,15704678523),(667,3394561215127013769238),(668,465523393786755840861655188370248951742470),(669,9187564043223227007144),(670,68725584314442),(671,118211728253063),(675,193520221225040),(676,193520221224992),(677,193520221159456),(678,193519952724000),(680,1360143716006101034),(681,23757406307),(682,940939013525403961419945697309),(683,15772475619),(684,15705358563),(685,106394954698379647324487712),(686,9150693067578400022706),(687,75264709154581202838585528),(692,98967926169768),(693,1585333595127021600),(694,14228791441),(695,1950076232918056982),(697,1085497818096500936),(698,140750106222749),(703,837756402578964513),(704,1053968765031506022),(711,1657386792527913033),(712,14351814606019314769930),(713,13208413748962376736809),(714,14353179236293726232614),(717,14462751814677760114728),(718,3689614557359917850663),(720,135255098278005),(721,4612235519711515476028),(722,102815948423322),(723,1053941280395296874),(725,1396172513092231218),(726,563017028999577629),(727,1117024664621465800),(728,391232880476691743346503647262),(730,633900262407315420053641724072),(731,1117024664621220008),(733,1612345848116297783),(734,30238918754318),(735,10588940063896416542737),(736,1117012560395837527),(737,129207314866330),(740,549497984988561450),(741,127004197077022),(742,9150666053128802877545),(744,86446239288233920722886670),(745,549496336056860710),(747,950326597759229978),(753,68725584363552),(754,1121528814206009575),(755,7932861146904088731794),(756,9187586566721338212521),(758,1157543311801720967),(759,8855504637145870639246),(760,8782498777479462647151603445055494),(762,72543592605879310505148448),(768,1657386792527921232),(769,1657386792527921200),(770,1657386792527724592),(771,549501283926147120),(773,136905708339404),(774,1823976542863245327),(775,129207314808967),(776,2023639),(777,1117016966831947911),(779,1747451636638949393),(780,1085495068377850032),(783,16443531475),(784,16443400371),(786,16577749171),(787,16577618099),(788,15235440819),(790,135256306630834),(791,135256306499762),(792,1108019663920054450),(793,129206844530827),(794,16443416757),(798,4427745545031283966004),(799,113652751979878863556247636),(800,102816350814342),(801,1693419988130136120),(802,1693419987324829752),(803,1693419988130267224),(804,129207314366606),(805,136355885252788),(806,1693419988130267192),(809,2023655),(810,14020088513050138345532),(812,9150684067526239469746),(818,14020088513050675347516),(819,14020088513050675216444),(820,549469944556175382),(822,129208120189132),(823,103915124400275),(824,1153024870713745568),(825,111230326070596809021063198),(826,3246987262537337356310),(829,136905372311712),(830,1108009767845666970),(834,1035947773545898086),(837,1585329197416120397),(838,8486439107850836951142),(839,8523418198480667705503),(841,1657393389933232205),(842,71032472535632734613258375),(844,1117027962686439634),(845,3383418),(847,36875632109031702491562010),(849,4501401918585793077279),(850,1080966174814453809),(851,129207314882764),(852,995410427218190390),(853,1153054009718079597),(854,3473530),(858,129208187412678),(859,4612235521361185693788),(860,563017031416119388),(861,3539066),(862,3407994),(863,3506298),(867,1751918947952836614),(868,1035945575596540038),(869,1769933346462318598),(870,7933018773990558294152),(871,14315123789751604543522),(872,12416549003),(873,1823976541990764550),(874,1841990940500246534),(875,15089887040847405711394),(878,67076383965216),(879,3547451),(880,9445786911967219523690),(881,16624574865262352122691598),(882,114362498146449),(884,11142315362309506523184),(885,851265549912334395),(886,2040039),(888,3416349),(891,3383583),(895,3514655),(896,500916249596007452945182747866694723174472),(897,14499591230488700059682),(898,4612194984015730008106),(899,1769969634775760968),(900,66196068168295132548989075),(901,1824012830304206920),(902,132506923622615),(903,37481017396577848586207284),(904,120960977428627),(905,75264709154589997119439020),(906,127007552839815),(907,1107954233917267997),(908,8523292045455774900255),(909,549495783079362574),(910,135255098564786),(911,4169432579003291844622),(915,11326751249810657181730),(916,120409074057373),(918,549456748805832726),(919,3187043),(921,9150693075276390629554),(923,66499000698567076326113426),(924,3547447),(926,3350841),(927,409871550515511325),(928,1747451636638908488),(929,12987588770973104914464),(933,1837523629186318408),(934,2097383),(936,27716984939),(938,309521584144435491191459741730),(939,15089702383366206349318),(940,10551947455322220896270),(942,711649014735487006),(945,32039338462675541940060166),(946,8855419042361449373723),(949,3383639),(950,67076115529760),(951,3449175),(953,3514711),(954,15089589791726120427526),(955,129206173704365),(957,3416411),(958,3514715),(959,33853944816845430664527916),(960,1035908187906162790),(962,120410080764051),(966,1080944184179867760),(968,702641815480746012),(969,1116972981198831736),(972,2941281),(973,3449191),(974,3416427),(977,121510397894811),(978,129207784661101),(979,1824026575273435208),(980,3481963),(981,132503768924305),(982,74355505510190471908392986),(983,1053922586415644778),(985,549505680898916384),(986,3481969),(987,10551929453568162258970),(988,986376289995956366),(989,1914087023150120998),(991,11585118287070851473434),(994,563012083009585200),(996,247605841542286926641138581510),(997,14351832620417824284678),(999,1364647868610920486),(1000,67073430863910),(1002,517249969382001811363295634590735041962056),(1003,111230030895630448544981009),(1004,2140056527770289782790),(1005,633900262407315420055789469896),(1006,14942272559708702466054),(1007,1585355587909984286),(1014,549505681972723768),(1015,1121528813870317752),(1018,563017029536448541),(1022,120960977182867),(1026,1157561458844459155),(1027,549489738181656602),(1029,837755302262030369),(1030,549505681167409232),(1034,235303877951601),(1038,66194370770563188746616854),(1040,409860003831472142),(1042,1053945129088532618),(1045,72544035327737080272617504),(1046,114852565098911132379734061),(1049,1288047087694594065),(1053,1080993118689001674),(1057,13356465093558519021627),(1059,837749804301860922),(1060,563016479982411856),(1061,28723617899),(1062,127008761372806),(1064,981864992377716826),(1065,5030617002329279606709001969664056),(1066,1360145915297710094),(1069,26599578134303431016497166),(1071,1035948325181456589),(1073,86441553801710807428620317),(1074,8855473050372605935638),(1075,103366643630227),(1076,114907153137696),(1077,129208120189129),(1081,594281947880330431092402610209),(1085,837748703782772767),(1089,1117027962686177458),(1093,1117010367815032890),(1096,837768498281513018),(1112,2097367),(1115,106394622747093496196890656),(1118,1108009767241466002),(1120,1112491366434463767),(1128,981886981669904411),(1130,1035926881885814886),(1135,128107803238554),(1136,9076816017642015309970),(1140,8670879545684550647964),(1150,3357703786014794047517),(1153,206716307021912),(1154,549495783079411726),(1156,98416425255046),(1158,249),(1159,1360149212691685393),(1162,1117024663345430617),(1163,770202407363797126),(1164,129206374768782),(1165,3449209),(1167,13872496542763753201751),(1168,8486484160886587252763),(1169,2892063),(1170,549472143847800858),(1171,9150666051478529400982),(1172,41210936217145906969877612866453569592),(1174,8855495621703097540762),(1176,36574286196931022469922886),(1177,1080990364070625361),(1178,1080950781651853342),(1181,129207382008018),(1183,1108004270019051655),(1190,3547423),(1191,1585335794418778144),(1193,129207314751630),(1195,14020088505352482938909),(1197,87971601735822),(1199,110514207334542),(1200,10738720903),(1202,128657491705979),(1203,1058470170803519626),(1204,120960977199251),(1205,409860003831472150),(1206,1117027957317124230),(1207,1360145915297792014),(1208,91280762281327490861613070),(1209,896295497529737232),(1211,981871590654828571),(1212,136355885252793),(1213,14020088512500382261301),(1216,9445818460807064248496),(1217,1017932277471658170),(1219,1630370142566047779),(1221,103914385932346),(1225,118208238706830),(1226,12550840474),(1228,3514721),(1229,127008761372838),(1230,3449143),(1231,11142887389281170882574),(1232,851272699154243614),(1233,707150362641645626),(1234,118761685508243),(1235,14631256187),(1236,1053945127477788806),(1237,7969961814928823419015),(1238,80273610948732),(1239,6862904954082770862138),(1241,127008023118026),(1243,1612398074918617126),(1244,3481903),(1245,129207784661162),(1248,91282533493061175824744462),(1249,1585333595462623264),(1250,8855491084563197567006),(1253,124259243876499),(1254,26296202859679909463449626),(1255,140749636501664),(1257,80273610948662),(1259,3547439),(1260,549456198714441742),(1261,136353803870262),(1263,3416445),(1264,1153058410180829368),(1266,102815075917963),(1267,8634062602786066014314),(1268,136903896260743),(1271,102815075917971),(1273,12483256374),(1274,103366643826827),(1278,118211460276366),(1279,1414189110893436978),(1280,132502762291357),(1282,1085466478122352670),(1283,129208119705630),(1284,120960977617035),(1285,13208413754460270542886),(1287,986406526632845459),(1289,981871585554333726),(1290,132506721820832),(1291,12550840490),(1292,549497982438301722),(1295,128654740119690),(1296,129206173802669),(1299,127007552815239),(1300,1157552112995065991),(1302,1157559259150082195),(1303,120411020517526),(1305,8080646800016091431062),(1306,7932847631706153353351),(1308,126458467663911),(1312,129203220299806),(1313,13288218639),(1314,135799350411280),(1315,1053968771004596395),(1317,837748149664858128),(1318,16576593974),(1320,55616786528940122130481286),(1321,16175136913),(1322,13959880839),(1323,71032989121046137846497414),(1329,1612345298024710199),(1330,1153058410180968664),(1332,87971601760391),(1333,129207784136843),(1334,129207314727054),(1337,108862389870731),(1338,1153023771202027666),(1339,129204025663563),(1340,7932897181747951812743),(1342,837764100167827615),(1343,16712130787),(1344,986406529451647123),(1346,111230030553349177867632670),(1348,8892109854235006476430),(1349,14020088508102268911676),(1350,990912325216297107),(1351,1053929184693141537),(1353,127008023068814),(1357,633900262407315420056460591302),(1359,1108003719927218311),(1362,10551929453568162258958),(1364,118761685827734),(1365,1121531561642369184),(1367,1053962173532438726),(1370,15705260155),(1371,1585329197147226129),(1376,129207314809030),(1377,1108003719927636118),(1378,79168461332495),(1379,1108019662845862035),(1380,111230326070596813047595098),(1381,120410617782426),(1382,102816283861146),(1388,1558314196654440474),(1389,140750106329245),(1391,9445854496202495418552),(1392,136354072559709),(1393,6641602578040793202721),(1395,127008023134358),(1396,1153054011463114894),(1397,13959913611),(1398,132504708325518),(1399,10671538321),(1400,1053928084376207393),(1401,140749837770897),(1402,1053922586415644795),(1405,140749099475089),(1406,140750039220381),(1411,8892051302491243004044),(1413,2015473),(1414,12987070839973459787793),(1420,1108003719927644295),(1424,13356465095208189386826),(1426,13208413754460270772294),(1435,1058466873409683661),(1436,806232304901111955),(1439,9445854497302812205240),(1440,986403780672577675),(1441,11437373169657520209951),(1442,1121528814071316649),(1446,86868532969502),(1447,1108013067185733671),(1449,103366404595866018702090291),(1454,1035945575999668363),(1456,1080993118353596618),(1459,1108012517094375558),(1460,126456320450662),(1463,968361891486376071),(1465,9445813930816204701840),(1466,132503701921952),(1469,12765709898993713274909),(1470,986376289995956359),(1471,123617129618052973334986786),(1472,1108004270019068063),(1473,8597155617034575544470),(1474,842274297200484497),(1481,74962477695182193261084838),(1484,1040450275608019079),(1488,1058449279075721355),(1493,126458199761035),(1494,9445818461907851018441),(1495,1108004270018027543),(1496,115459191160925),(1498,132503500464273),(1504,1711436585662898236),(1505,981886976972283931),(1507,16711549088),(1508,136905708339416),(1511,1612416766616059942),(1513,132506722107568),(1514,936845489248239752),(1517,53199119357155448965939336),(1518,126458401448087),(1519,13097638680886774136866),(1520,74357461319962134926450826),(1521,87421711761553),(1522,1049465171377447046),(1524,87971601793169),(1527,12617969311018801094687),(1530,896308694488260742),(1531,9445854489604351524981),(1533,103375185313602399407587400),(1534,13960044683),(1538,1630362445917470779),(1539,17181352093),(1542,990912328639078547),(1552,136354006221005),(1553,74962477695183293041533078),(1554,9076852046439101571222),(1555,103916332540050),(1556,702593981086949403),(1559,7379494858986439647366),(1563,127008022683795),(1566,136904701575337),(1567,1153058409308422313),(1568,136355885293748),(1569,130306088214726),(1574,140750106329137),(1578,111611974123661),(1585,70730204169233127588348042),(1586,98967590600758),(1592,14832738439),(1599,140750039097501),(1600,16577274001),(1601,140750106304672),(1602,16577372317),(1604,1153022671824609437),(1605,1112490275178283165),(1607,8117414157133615882380),(1608,80274080784438),(1612,1153022671489065105),(1616,11585118287072999202845),(1620,1117021357562601559),(1622,86871888756769),(1624,1108012517093924999),(1628,9530122315),(1630,128107064926350),(1631,7969822201690503487624),(1633,12617851025),(1634,981872140075745370),(1635,127007552954503),(1638,128657693171867),(1646,986391134678106271),(1647,120407261962387),(1648,810742502202261534),(1649,86446239720610821031845910),(1655,7969898751338625532039),(1656,14631010397),(1657,837755298839748666),(1658,27381252195),(1659,517290349550174368700384506403120398827554),(1660,616566986015657720641381187614),(1661,86871888592929),(1663,435806883542358030672054009992),(1665,6789199049178630766740),(1667,136900540366993),(1668,9187514464043363606630),(1669,15385147569556775780426),(1672,13577348635934797389872),(1677,14429708430),(1678,990912328639144093),(1679,837756402579759239),(1680,119857371389982),(1685,1117019159747502185),(1687,126458467934247),(1688,136905372278929),(1689,120407194837134),(1690,1080993118353195178),(1693,1058470171004846218),(1694,1058472370631721099),(1695,119857371635742),(1698,124806650757288),(1708,936859786657513607),(1709,1080993118353236138),(1710,1080950781651591198),(1712,13208413754460270772262),(1715,9445507677243838832671),(1717,136354877866023),(1720,11437373169657520111647),(1722,128652525133840),(1723,103365905481785),(1724,1153024870512320657),(1726,129207313686543),(1727,129207314342035),(1728,87971601793159),(1731,1053945679448522924),(1732,119856431865872),(1735,87420369428513),(1736,13356005721448725102651),(1739,135801297150097),(1741,1035914782559625239),(1746,981886983952359454),(1748,1540347076943732758),(1749,102815746990234),(1750,981902372550991895),(1753,981871590655615111),(1754,114358739869831),(1755,68175559647255),(1756,981886983952621703),(1757,131953878589552),(1759,8080633258976881098892),(1761,6789163015433138372753),(1762,131957099815024),(1763,995412626375884936),(1766,131956026073200),(1768,9187437916593795080342),(1770,70728027219221609805037674),(1771,128657491050589),(1781,1053944577990287390),(1784,94909827478771122207686776),(1787,128655343722619),(1788,12483256427),(1790,128655343706166),(1792,86445059002878322897321998),(1793,7969714097156363714695),(1794,128653464657950),(1795,131953543487632),(1796,16174743697),(1801,119856432111632),(1802,126458467934310),(1804,1153024320555188369),(1805,1116971880479072337),(1808,119859250683958),(1809,981883686357368922),(1810,9150566947541339070491),(1811,1153024870310994065),(1814,837748699420680207),(1815,136349911810141),(1816,131951865233501),(1817,981886983012835344),(1820,842274296999182481),(1821,101166680875153),(1823,6383294111765278867592),(1828,128655343706218),(1829,15704998011),(1831,8855495595862426501259),(1835,1058470170803527819),(1839,132506856513705),(1840,1630370142498668579),(1843,102815948316811),(1845,102816686669981),(1846,7464521014881219551691028959117360),(1848,986376289995858059),(1850,120409073991837),(1851,1153054011597127825),(1854,8486484144393913065499),(1855,1080990364070625329),(1856,981863891188031569),(1858,129202146861137),(1859,1080993112984207494),(1860,129207382007955),(1862,1058472370631745675),(1864,12550660253),(1865,129206576095371),(1867,6789108966739850436744),(1869,6936682921528617214092),(1870,1080983769819603056),(1878,60148524160373325248086104),(1880,614092617278932527193330368646),(1881,614092617278932517298598199434),(1882,109412398910643651826237482),(1883,8670987616130876784779),(1886,1108004270018519175),(1888,136905372278944),(1891,70728027169676516144496746),(1892,70728027219216661935603818),(1893,851282595631333535),(1894,126453501190160),(1896,1053936331586150541),(1898,1022419930287661190),(1900,102816149741725),(1901,13577839532692562427921),(1902,981863891858628639),(1903,131956831289383),(1904,129207314825370),(1907,3800277004654282457102),(1909,8486340029207381065789),(1913,114362498031755),(1924,15436406927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c1bb8d671341 0x1332160ccad06ca 0x9b4357813b0056 0x36e4144808303b6) (w 0xe0a0edc119007e 0xa2618f81390492 0x20c3668bf50741 0x6340798289001e)) (q (w 0x6c402d81db0502 0x1cc65681cf0356 0x108c21c41db817a 0x3cc563428998aa) (w 0x9b462082890352 0x92409e80e709d6 0x2c33780a5063e 0x76c1b2803f0502))) (q (q (w 0x73c05e8073195a 0x20bc69087ac8017 0x1fc2144c351107e 0x7543f5880105da) (w 0x6a40a286bd0512 0x4f4073826d00f6 0x309c09186d10492 0x269c1a8800b031a)) (q (w 0xd9401f828106be 0x2f40398cad03b6 0xb0409c400b839e 0xd9401f82810016) (w 0x1cc65681cf03b6 0x5b40c6400b817a 0x130a03dccad02e2 0x11c03d80bb18aa)))) (q (q (q (w 0xa041608a510272 0x32b40e78365007e 0x11e00580bd00e6 0x1040158a330429) (w 0xfc041826d0276 0x6ac0d8807b0232 0x32b40e7800b008e 0x33ba005c0bd00e6)) (q (w 0x1b4201fc4e90232 0x11dc1c4818d06fe 0xf7c26684c90d5e 0x1ec1f4813b0582) (w 0x14b4274803f0502 0x1cc65681cf085a 0x49c4e0403f8016 0x22448b80a50baa))) (q (q (w 0x1aec4eb841306de 0x12ac4d384250c32 0x92409e8e6b07d2 0x93c2978049063e) (w 0x2c0398cad039e 0x29201fc281007e 0x32b2020c41315d6 0x69c0208047895a)) (q (w 0x9b420384ab084e 0x4e409d82c109d2 0x32b40e78281007e 0x2aa201fc00b00e6) (w 0x4641e08c7104da 0x632005c00b007e 0x11a01fc009001a 0x7546c4404180e6))))) (q (q (q (q (w 0x75441f40479a42 0x179c5c1407b9002 0x13ac3288bc90646 0x1334015824e8107) (w 0x1e40b340bb8282 0x2f24041803f0176 0x73c32884eb0646 0x32b400580f9017a)) (q (w 0x464140407980e6 0x2ee6c481e48107 0x2ea093c3fb0985 0x168c2e540bb83aa) (w 0x2c9405d8d21106a 0x1afc1f5877d0f36 0xf942a7842b0966 0xe0c1a88199024e))) (q (q (w 0x85402482491db2 0x133422f83a907be 0x10407f80bd0996 0x20c0a080790686) (w 0x2c07c818d039e 0x48a024c073195a 0x1abc07383870492 0x2c07c818d0092)) (q (w 0x20c0a08073195a 0x1abc56d4049839e 0xfc26683650247 0x50402489ab0056) (w 0x2c07c80bd039e 0xae0418073195a 0x12631d835305d5 0x161c4e083f50eed)))) (q (q (q (w 0x1aec4eb829f0432 0xfc1b28ada824f 0x32b405e800b01f2 0x1f5c3fb413b80e6) (w 0x1a6c04487b1120a 0x356c1158ab50072 0xd1c0b98629074e 0x20c04d80410696)) (q (w 0xfc2b482a306ca 0x2f4656800b01f2 0x224113403980e6 0x133c01c842b024e) (w 0x20c07f813b0782 0x13a42db813304da 0xa8c03c80410056 0xd9409181cf0706))) (q (q (w 0x2f400580f9007e 0x1dda01cc073195a 0x1f5c090412387fa 0x1a6c3d88123024f) (w 0x26c6568e670856 0xd941c18039031a 0x3e405e81cf007e 0x9b40208cad0016)) (q (w 0x18ba01cc0730056 0xfd421e84990972 0xc4c024403f8112 0x1f8c3f5808b0b3a) (w 0xa740f7829f07d6 0x2902024c6bb13ae 0xfc482804903aa 0x1ec43e08903024e)))))) (q (q (q (q (q (w 0x13441a182a30d36 0x162c303403f8856 0x12410c844d04a2 0x1f044eb8903053e) (w 0x26c259869b0d76 0x1ccc61140498856 0x15e40c88e7e8117 0x49e3d382028247)) (q (w 0x165c2fd897b0caa 0x94c69a854f0246 0x22c12882190542 0x4843e689d70f36) (w 0xfac15387f30fca 0x12cc0ea869b0d76 0x8bc10580830117 0xe0c1a880e70856))) (q (q (w 0xfc02486a51aba 0x192c13680f905aa 0x4cc04d80bd01fe 0x1e41a1802b09a2) (w 0x32b457e800b01ee 0x1040e7803900e6 0x1174260846c8243 0x39c09081238112)) (q (w 0x73c57e82d5007e 0x10407c80f70136 0x3fc03c864b0106 0x1cc13680bd195a) (w 0xe4005802b0266 0x357404586a48243 0xe0c1a881230092 0x73c16a842b007e)))) (q (q (q (w 0xd0c02080f901ee 0x1e432580830136 0x134405e8cad01fe 0xac099807304da) (w 0xe4117820b0016 0x19ca01fc1210d5e 0xe9c3fb804983aa 0xd2c1a3816f0c82)) (q (w 0x1ec44eb829d04a6 0x1e434d86bb120a 0x32b41af80830136 0x30a045c04100e6) (w 0x381469f80bd885a 0x384c05e87f88187 0x2f633f80c303aa 0x6341fb8413025d))) (q (q (w 0x30e656808914f2 0xa8c27480bd0115 0xfc735835f0186 0xac13680390242) (w 0x2c07c80410106 0x25ca015c073195a 0x1e6c1b083d10092 0x1aec1f587b10e72)) (q (w 0x129c10a80bd0d36 0xecc2598343195a 0x1e407f809b099a 0x10409a83110106) (w 0x1cc656800b0056 0x2e039807b0c22 0x3c248831f1a05 0x27c4c9400f81ca))))) (q (q (q (q (w 0x184423c8ac68057 0x7ec0fc88828073 0x192c01c8a69007f 0x14844c980610d86) (w 0x10608b8611030a 0x2942024c11714d1 0x18c2039cadb0332 0x1cc19189790bae)) (q (w 0x388c57186810a32 0x26b40fc820505ca 0x264c030800f03f6 0xac0c28521028a) (w 0x12402081170c22 0x18ba007c1cf0016 0x3c44d284eb1882 0x124007820708f2))) (q (q (w 0x14840e7899300c2 0x30ba007c00b0c22 0x4f409c84e91b1e 0x264c4e7838705f6) (w 0x8340058117039e 0x2e41c1402b8632 0xe409c81a105fa 0xc64030820901ca)) (q (w 0x4e417d83828093 0x1245b780251c0e 0x3c18c802b0d8a 0x45c29081cf1326) (w 0x3b2c20a400b8016 0x962b68438801f 0x20da015c4d107a1 0x133a039c8291432)))) (q (q (q (w 0x195203cc4cd0932 0x180c101854304ee 0x1a4c3aa870b0c02 0x1a4430040838c72) (w 0x191c0418447101a 0x1ec43e083150626 0x1af434d87ed13be 0x39c4578408389b2)) (q (w 0x12fa045c1cf1d22 0x36ac73387f91986 0x20dc54781d506be 0x2f52045c1810116) (w 0xf450f8dbf0ada 0x5cc3fc834b1da2 0x20dc54781d506be 0x70c04587af039e))) (q (q (w 0x2f629a8e4b156a 0x1ebc05e817d1b01 0x392c29a81cf0116 0x2ce2045c1c3156a) (w 0x2bca05eca7502ee 0xf0c63140c3863e 0x141a072c0050e2a 0x3de07c8e9701d6)) (q (w 0x4860168ec7023d 0x48409c80ff0ad9 0x2c06380d101ee 0x169c18f82b90086) (w 0x3de0e7836506c6 0xf8410a84930c5d 0x2c6138121033a 0xd8c2d382b906be))))))) (q (q (q (q (q (q (w 0x3bc317412386ca 0xc94620812301da 0x67c04081430272 0x320418f804301ee) (w 0x73c1b183650b4e 0x12c41d4843a8103 0x1afc26881030ee6 0x2dc05f8cbf0272)) (q (w 0xc6407e83830182 0x7140e7807f0b4e 0x204661800b0116 0x2fe090812a816f) (w 0x20dc21b87190875 0x4e4577803d0172 0x2e6666887f017e 0xe8c09e8dd5023d))) (q (q (w 0x101c05c40bf9c76 0x3a6c0d880bf09a2 0x38ec1c185a701fa 0x330c005808b039e) (w 0x2f5205cc0b70102 0x1eba05fc407026e 0x3be066819700c2 0x2f6a07ac16f01e9)) (q (w 0x3d43d7803d1c06 0x1e1c48d86430c6e 0x2fc077843f0a8e 0x3a6c0d885130f46) (w 0x136418880b7039e 0x2c0e2832311f2 0xc642d382b31b2e 0x2fe0408cc30172)))) (q (q (q (w 0x2fc07f81310929 0x2e418c85a70566 0x2dc0408cc3039e 0xc6417b86588173) (w 0x2fe74d87a30646 0x169c61083970601 0x2fc71d83e9027a 0x323c74d80f101d6)) (q (w 0x330c05b80b901f2 0x20600581cf0102 0x178412f8b7f030d 0x18142cb85470d22) (w 0x23e447a8083089a 0x2b6c15186c30d8a 0x73c46b885d0706 0x1afc4cc887f038a))) (q (q (w 0x22c005869b0f62 0x2de04087f911f6 0x40c0328da90a15 0x34cc5be83cd0f5e) (w 0x11342a385131bae 0xd942d382bb11ea 0x1dcc0e280b706c6 0x2c04586bf1332)) (q (w 0x73c0ea883703b2 0x199a05bc0810ff2 0x1b841a8824b17ee 0x23e45e386c3070e) (w 0x2dc26884d90a82 0x277c0e281cf11f6 0x2de045800b0d7a 0x151c47d863b024d))))) (q (q (q (q (w 0x23d422685970b32 0x190c3f6826f1402 0xc6447c85a709b2 0x2dc1888323063e) (w 0x1afc34d89990f82 0x235c42e80810ff2 0x2c04581c5039e 0x1a2c22383f08103)) (q (w 0x14cc4cc84890a8e 0x23d435f8807094a 0x232428d808b11ae 0x23ec1ab804b13ce) (w 0x73c54781d70ff2 0x225458380811032 0x72c0a2805b02f2 0x2a3c0e780970392))) (q (q (w 0x20440c81d70ff2 0x1ebc0888aee80b7 0x1fe40ef805b012f 0x20440c8a8f03ae) (w 0x162c17e831c80b7 0xe1c47a86070b4e 0x341c70482a30566 0x23e419183910d86)) (q (w 0x16c268854509b2 0x20440c81d70ff2 0x73c00581c50116 0x16c55a86dc80b7) (w 0x1eba040c8c90a36 0x22e0ef89ef068a 0x25c46b804b07e1 0xec0ca840b090a)))) (q (q (q (w 0x2041e786bf0efa 0x54c55a81df00b6 0x279c464808b112a 0x3b2201dc81903c2) (w 0xec025c1df03b2 0x12c40c851b0a3a 0x16c4f388c9156a 0x13c3d7403b83c2)) (q (w 0x25846eb8cdf0097 0x2060f0805b0a3a 0x16b2045c3230fdd 0xa3c40c861b087e) (w 0x273c1c485a70dc2 0x78415d86c500b6 0x93c30a409791f6 0x50c21f85d9022a))) (q (q (w 0x16b42938957027a 0x301c1c3881905f6 0x25c15a85a70632 0xaec362803b00b6) (w 0x1a6c3e688fb03c2 0x72a04bc3271c96 0xbf42d340b7804e 0x1b0c1c386771556)) (q (w 0x193c65488b88173 0x3cc3d740bf8cae 0x14845cc806180c2 0x7844c981171702) (w 0xe1c14380b881df 0x2e61918bc70d86 0x3bc45c84d911f2 0x2fe26880bf03c2)))))) (q (q (q (q (q (w 0x18205cc1e10171 0x264c5c085211d7a 0x2e447c84d91172 0x1932030c4d103c2) (w 0xa4c12f85e116fe 0x173426f87010c02 0x16c46b885d11f2 0xe1424588f511d6)) (q (w 0x25c47a844d04fa 0x1f0426880bf00c2 0x1a6c04087830f62 0x21fc02d83271c96) (w 0x1eba01dc03b0ff2 0x22541e289ef13ca 0x1eba01dc1e10076 0x237c03882410302))) (q (q (w 0x2bf444a406193d2 0x12145bd84fb1032 0xf3c208877d09c2 0x178c09f86bf0d72) (w 0xec41b805b11ae 0x1844648ab51bae 0x129c47d838d0ab2 0x19442758bc90cb6)) (q (w 0x1b0c19189e10c6e 0x1cb45d7880680c3 0x1c40b9817a8103 0x1fd42898dd71032) (w 0x25e47d805b0a3a 0x2a7a05cc6111615 0x13c32080bf8232 0x32c55a84750c22)))) (q (q (q (w 0x137c26e870a81df 0x1e5447d80970d26 0x1ec43cd85790aa6 0x88c077869b07d6) (w 0x156447c887f11ae 0x2e42e688eb11ea 0x154c01140ef80c2 0x137c26e87410e5e)) (q (w 0x235c47d80970d26 0x23d42ac88f9094e 0x1e6c34d87b10b9a 0x1c455a88eb07d6) (w 0x1842ac80b901de 0x2322077c02b012f 0x9b404483f306da 0x10fc1e880c91366))) (q (q (w 0x20dc02d80ef0eda 0x1bfc44a80970076 0x12a077ce4b0d7e 0x11d457381190226) (w 0x2b3440c404b812e 0x117c34f8145029a 0x9d402d8ae7124e 0x253409483d109a2)) (q (w 0x2246eb85490f1e 0x2ad41e880c909a2 0x25c077804b1192 0xec41b805b00c2) (w 0x16c2f188fa8097 0x20543ea40619192 0x1be437f853713be 0x18dc40c8863029a))))) (q (q (q (q (w 0x1b0c1c2867707aa 0x136426b88f90646 0x23ec6eb84d109a6 0x43c02d88d700c2) (w 0x20dc43f804b1172 0x2252030c8c90076 0x43c02d806112d6 0x20dc43f804b1172)) (q (w 0x18655a88c90076 0x21741eb80930ead 0x20dc02588b911ae 0x21fc02d87b70076) (w 0x12c45c803b106e 0x32637f86be812f 0xc5c17182e10325 0x43c4e6830d0466))) (q (q (w 0x1bec4ce86f90de2 0x38243fc40ef8f6e 0x3c6220844311ea 0x6b4141805d04d5) (w 0x79c1af81730696 0x1d5c06487b680bb 0x85400983c904be 0x11bc20080850f5e)) (q (w 0x21743fe850d0a1e 0x144c45c805b11ae 0x20dc43f85271032 0x392c44a804b0076) (w 0x144c293881900ba 0x514396408580c2 0x206402e8e4b010a 0x22e4087805b0a4e)))) (q (q (q (w 0xec41b887f0096 0x17647d851300c2 0x1ae437f8411012d 0x392c35f830f0dba) (w 0x21fc087805b112a 0x23ec02e803b106e 0x1b0c1c286770c6e 0x22e426c88f90646)) (q (w 0xf5a042c4d10096 0x24c0a380f10daa 0xc3c39686dd00a2 0x43c02d88d710ba) (w 0x17401d883710fe 0x22e426c88f90646 0x1cf41eb40978096 0x51429b80ef01e2))) (q (q (w 0x32c16186210a1a 0x2141ea8819012e 0x21fc087805b11ae 0x174030803b106e) (w 0xc8c36183850cee 0x12c45c84d911f2 0x117c28640c989a2 0x1dac3db84af028a)) (q (w 0x15243c78783129a 0x22e4087805b0192 0xec41b887f0096 0xc32064c05d00c2) (w 0x207411180cb0586 0x1d9c23383950762 0x37c36580030eb6 0x12c4028801d028a)))))))) (q (q (q (q (q (q (q (w 0x1dac55287b7095e 0x1e3c3c1894d0e72 0x43c02d885d0a92 0x20dc43f804b1172) (w 0x17403084f30076 0x2b2c0a280ee8007 0xf5c16186210e7a 0x14c404b84090196)) (q (w 0x235c04283d51032 0xec41b887f00b6 0x19dc250805d00c2 0x23e41c286c30646) (w 0x134402588b909b2 0xa6a001c0c90006 0x107200ec2370466 0x144c28e403b88de))) (q (q (w 0x176223876c8097 0x1860f781ed0541 0x1fc2042c94d0379 0x25e46585c1156e) (w 0x1b72064c58d0105 0x1b543cb40df926a 0x240c47140ef8aa6 0x3ce12288c881e3)) (q (w 0x40c08781910029 0xae015801481eb 0x3de164860d0e55 0x23f208bc1f51335) (w 0x222c4a7412189b2 0x1c1c0fe859a8247 0x145428b84490e1e 0x190c32285490ad6)))) (q (q (q (w 0x4a6473890709b6 0x222a000c00106d9 0x34ea095c4d107a2 0xe92036c45100da) (w 0x276438c808912be 0xed422a8434825f 0x4ce4e1889a8263 0x1cb4289814502f5)) (q (w 0x144c09941358a3a 0x1bdc22f87830e6e 0x4de0d981bd10b6 0x18b209dc4bd0029) (w 0x177431b85c50a9e 0x50e3438259105a 0x59e39681451039 0x7ec0b8c43f14a9))) (q (q (w 0x13440a28c370cea 0xc320bcc10307a2 0x40c09a4181865e 0xefc23a84d1099e) (w 0x59a09ac65307a2 0x4d400a84d9021e 0x23fc6c88906826b 0xd5467b418791f2)) (q (w 0x1f2c46186ce831b 0x137c3ea419382b6 0x146409f85e309ba 0x17120cac69b0f9a) (w 0x17120cbc2590bba 0x1f520ccc25904f2 0x6762a58549079e 0x4ee081810f0275))))) (q (q (q (q (w 0x67e2b689fd0429 0x40c3fb8919030a 0xef450481f88343 0x6a621f847e834f) (w 0x6ae4e1856b0a26 0x14642f184d10101 0x159c2b2866483b7 0x6e40a2846883bf)) (q (w 0x13f453b865483cb 0x226c341890683db 0x7e61dc880c83eb 0x5e32785e9002d) (w 0x7f60ab81550449 0x7cc42e870510d9 0x162c35a41ef83de 0x83626c81668417))) (q (q (w 0x1db208bc1fb022d 0x89638c830f1486 0x852117c92303c9 0x117c2378bfb0792) (w 0x143c286875f07e6 0x221a119c1450eae 0x1ff411bc809039a 0x6ec0448a2713a6)) (q (w 0x270c21f85130466 0x21042b8836b09b2 0x1dcc37f869b0f06 0x221a119c04f0d7e) (w 0x21c443b82498952 0x221443882330497 0x38842108dfc8467 0x540868232849f)))) (q (q (q (w 0x2240004233849e 0x64423e887710fe 0x15c4081823307b6 0x8345e1400190e2) (w 0x64644280150e5a 0x6441ed896b10ed 0x6438824f0002 0x2119c481167d)) (q (w 0x19f411e40018dda 0x4d42e487ff0a9e 0xfbc001868704ba 0x23c0a283d90c92) (w 0x455287b70112 0x392209ac0150ca6 0x1bfc35f86870842 0x34c16a4135826a))) (q (q (w 0xffc0b080cb0386 0x1edc0f280510126 0x211408784f3154a 0x37dc29440d3831e) (w 0x6ac24383cb081e 0x2fbc25881330ad6 0x1bec37b876f0f06 0x43c279818f01a6)) (q (w 0x34e44d888f002a 0x117c2898c0d0195 0x2fbc09981ab026e 0x2343b787830112) (w 0x226c08786fb0dee 0x4cc27381e48267 0x226c095820d01a6 0x400a810f026a)))))) (q (q (q (q (q (w 0x1e3c044808481a7 0x144c24d85490982 0x1344027817902f6 0x11d4573810307a2) (w 0x892042c0d300e2 0x34e08784d9134e 0x2144b588cf0002 0x4ce0008015021e)) (q (w 0x226c00080d30029 0x32c2069c0850266 0x19441088511086 0x26cc044847907de) (w 0x10fc23e8ae70006 0x1db43ce810301ea 0x432986bd044a 0x34c1e884d1010a))) (q (q (w 0x1c34435845280cb 0x1941df83d1156a 0x2272032c08501a6 0xf4426880f58bc6) (w 0x194042888d01a6 0x172436a8cf480cb 0x1af43ce825d1cc2 0xfbc0aa8003010b)) (q (w 0x11bc2a7841c81a7 0x225414c823d0b92 0xfbc06985f10fd6 0x23c0a283d90c92) (w 0x1aec04480510126 0x15c4087830f0e5a 0x34e032807d0002 0x194069838d0029)))) (q (q (q (w 0xc8c71d8ce281a7 0x224209ace230267 0x30f409a815b0266 0x1bfc11284d1091e) (w 0x43c39686bf01b6 0x19403e8001002a 0x6032838d01a6 0xffc0d584d9045d)) (q (w 0x44c08c811680cb 0x4ce2758bc881a7 0x268a09ac96f00b5 0x89c0a04137813a) (w 0xcc014802f1ba2 0xa6327858916ce 0xa8c14a83370705 0x3e43378708805f))) (q (q (w 0x115c15e8715108e 0xafc362845b009e 0x1344045888a8067 0x2740fd8b668117) (w 0x11bc109823d0752 0x194c3fe850d08be 0xc646a24161809e 0x69403f83831986)) (q (w 0xe0a03fc04501a2 0x31c5ed819b0732 0x1a1c72440d1807a 0x63e0d9887282f3) (w 0x1154280807f0d31 0x10b429582a30262 0x5140da8161026a 0x1b0c329810f039e))))) (q (q (q (q (w 0x71435d89d70e9a 0x1084000809b0016 0x3441bd80c480ff 0x22f40fd871501fe) (w 0x11bc29584710a1a 0x2764044823d073a 0x13c08781cf00fe 0x2c0e2874d0ca6)) (q (w 0x2a3a03fc0010136 0xd5c492842104ba 0x6cc0108cfb0296 0x10840c740c58002) (w 0x404d80c500fe 0x1084725407f8e9a 0x230c079407f80fe 0x56c3b288d10b7a))) (q (q (w 0x2c0e2810f036a 0x159420683d6818b 0x85c21e8c050e32 0x1b54042879507de) (w 0x6bc0f882c70c1a 0x22435e879d0ae2 0x43c4ec80910126 0x3cc062809a81e7)) (q (w 0x2742198b66818b 0x2594062805a81e7 0x16e00581c50136 0xfbc3b184091075) (w 0x1ec05d8ad908c6 0x16e400581c50366 0x2ee04787f10fca 0x170404187190415)))) (q (q (q (w 0x234471285bd1186 0x43c0da815b0eca 0x269c00581c50136 0x2b6426d40c580b6) (w 0x20ec1f7812f0b82 0x1afc3be865300da 0x2ec4d3810f0aae 0x3144ec80930122)) (q (w 0x269c35f877d00b6 0x26c087874d0d86 0x1fc000800b038a 0x1bf44dc82a080b7) (w 0x1fe37181bf0662 0x66202dc27500b5 0x2c8407940bb842e 0x8f444e813107de))) (q (q (w 0x5843ce852b085a 0x225472586530d7a 0x1f144c581b0818b 0xa8c060850501fe) (w 0x34421e843f0ada 0x268c1e18715013a 0x73c2798895018a 0x2c0e2809b021e)) (q (w 0x7543f581b30afe 0x2d2060c00100b6 0x20c5f7865f08be 0x223c087889b1116) (w 0x71435f8773108a 0xa8c30140c58016 0xc8c56f83830b16 0x18dc1a880c50d86))))))) (q (q (q (q (q (q (w 0x176c28c86b90caa 0x1ec402d8653039e 0x404d869b0f9a 0x3044468965113a) (w 0x30602d8895112e 0x115c73b8c43155d 0x259435183a9018b 0x1b1404582bf0066)) (q (w 0x71404d81cf0182 0x1fac0d9857f0016 0xce02d800103aa 0xc44334408b8842) (w 0x3e407682c3027a 0x155c32984f1077a 0x222c19180288183 0x117c1098bef0752))) (q (q (w 0x73c35f87730182 0x2c0e2809b021e 0x1fac2ab806d0cda 0x40d9857f03aa) (w 0x22c4d3803300b6 0xa6545889c8003 0x11544e98c911ab1 0x13c28884c308f6)) (q (w 0x127404e80d08067 0x18a02dc1e90066 0xfbc151805b1852 0x176c6c885c7089e) (w 0x21f435e879d110e 0x974440890f0fd2 0x5e435d89d70006 0x914479405b8002)))) (q (q (q (w 0x77c473406391a6 0xa9c186832b0f92 0x18c37482230556 0xc5a036c15703de) (w 0x83400e83690e76 0x218443289010c1a 0x1f34001825d00da 0x275c1f5899d0d36)) (q (w 0x55408786bb0dbe 0x1bfc55280930f6e 0xa9c3e4406d8d7e 0x1b402d408b8556) (w 0x5e42ac8071002a 0x18c476405b8002 0x97438d85bd00db 0xa8c6bb830a8183))) (q (q (w 0x1b4068c6e90446 0x6bc50c81f106a2 0xfac4ce80c1036a 0x26c0e786bb13ae) (w 0x16c036c09b021e 0x42ac8071002a 0x76a02dc00302f2 0x221c2548015149a)) (q (w 0x16c5e1887702f2 0x213c46182448183 0x3b60ad876511a2 0x22c2b185610af1) (w 0x7c41f5879b00c6 0x232a031c25d0fa2 0x1844031890103b6 0x5408583070122))))) (q (q (q (q (w 0x1edc39681af0376 0x30435f86ff01da 0x16c00181790002 0x2c03681c480b7) (w 0xc0bc800100b6 0x18e044864880b7 0x1542036c34d1275 0xc3a060c32f0116)) (q (w 0x3b60a2813b00c6 0x134428e85131275 0x40c00a8a2f08ea 0x1bfc076872d0f6e) (w 0x162c09940ed8d7e 0x154c18985791c4a 0xaac3cb83090326 0x1d5c308832f04aa))) (q (q (w 0x42c6d6871b120a 0xfac3cd899d036e 0x213c0008a391242 0x24c06040f382b6) (w 0x230c079830f061a 0x55c49087651472 0x275c1f5899d02b6 0x3ba060c0010d76)) (q (w 0x88c4db40ef83e6 0x184407781a100f2 0x42c0448091002a 0x6ec3db8103020a) (w 0x3b406088330e5a 0x1afc37f805b0b72 0x30600083eb0f36 0x172076c919033d)))) (q (q (q (w 0x144c3a1405d89be 0x1e0c1ff80330a1e 0x52c5e188090d36 0x8cc0124033828a) (w 0x2243618a7f0646 0x20cc0dd88850fd2 0xffc3c186ff0356 0x5434d86bf0202)) (q (w 0x76c44340f387b6 0xcc079861110ee 0x5207cc0c100b6 0x3cc43b80f90492) (w 0xce02d80c10066 0x28e42c687cf0541 0x3bc3428e9d076e 0x51408581b70276))) (q (q (w 0x3e603281f48183 0x51403e85c3002a 0x55c0aa83350182 0x1eea07fc5b90d12) (w 0xc34049873501de 0xedc51c8ee70b1a 0x30407f86851d3a 0x55c0aa8333066a)) (q (w 0x9b2060c6890b72 0x3fe23a842d166e 0x7d401c86371261 0x13c0c18b691b76) (w 0x2b0c26883a901fe 0x11d4517854f099e 0x40d9813b00e2 0x54081861100fa)))))) (q (q (q (q (q (w 0x96c0774039821e 0x1e6c4dc85790542 0x3fe0dd86fb0dfa 0x22404780ed1c65) (w 0x28e42c6818501fe 0xe43428e9d076e 0x43c082810b002a 0x30434485b90206)) (q (w 0x3b6000805b0066 0x2da46dd8d2b0b75 0x1a0c03e80710a9e 0x3fe0dc86fb0f36) (w 0x35ac2be8d7d00fd 0x404032854f11e2 0x1e6c03e80ff002a 0x3ba07fc1b90df6))) (q (q (w 0x15e40498091058e 0x28e42c6807f061a 0x3fc3428e9d076e 0x6e437d899d0f36) (w 0x16c2dc80c101da 0x27cc01986890002 0x135410940338066 0x29b436483a91a3e)) (q (w 0x3061ff864912a6 0x3b611181810e35 0x3b8404e847b03f5 0x1fdc080804f0c92) (w 0x43c0a281b501da 0x16c0ea809b038a 0xcc00583eb133a 0x22406040ff8002)))) (q (q (q (w 0x16c0d980ff13b2 0x2c0e2810f0002 0x3b2060c0330136 0x2c0e2810f036a) (w 0x6d4076892081ff 0x30404d81c5021e 0xcc00583eb133a 0x3240e2412f8002)) (q (w 0x32f410a40c98016 0xc8c119860b0ada 0x18fa098c6c3070a 0x14643de81e30b2e) (w 0x11840fc860d0d8e 0x1a8c25783a908c6 0x246409888f109b2 0x216447688c70fee))) (q (q (w 0x1a6c3e081d511a6 0x22435f877d0ee6 0x43c4ec80910126 0x4ce04d800b038a) (w 0x1f2409ec27704e5 0x174c11d85630672 0x4240f882c501de 0x4cc111830d0616)) (q (w 0x4bc4ec80930122 0x1aec4ce879b13ae 0x402d85b907d6 0x26c00581c5021e) (w 0x2da2060c0330182 0x43c097c0011dce 0x6d404d800b038a 0x30419a83330066))))) (q (q (q (q (w 0xcc43d80c08267 0x6060008b6882c3 0x29b410a8695078d 0x24644d3818392a6) (w 0x604111807f0112 0x43c00081b302c2 0x4cc04d800b038a 0xce02d80330182)) (q (w 0x6dc09d871b118d 0xe142af405b828a 0x1ffc268850d0622 0x83421683f30616) (w 0xf64766801502ce 0x224047807115d2 0x16c121830f19c6 0x1564362814502b6))) (q (q (w 0x267435f86ff04ba 0x2602060c00107d6 0xa8c0c283a9179e 0x291404487d100f2) (w 0xc1c3fb8103002a 0x20cc39687b70376 0x97436280c1035e 0xfac3cd86bf0dfe)) (q (w 0x17640a440c18002 0x56c02d84571cee 0xafc000825d0d8a 0x3540ed835880b7) (w 0x15ec1d4807881ab 0x7fc11c80d5118e 0x1c843a382770562 0x16443e8861100e2)))) (q (q (q (w 0x40c00a80890122 0x6ec0f882c5060e 0x6bc50c872d0f6e 0x1e6c06080a700b6) (w 0x17dc35f83eb0dfe 0x16e12e80010ab2 0x148c30b83d70ed9 0xcf416f86670a3e)) (q (w 0x4340fe87cb06a6 0xc3c42a8107054a 0x21f43f48ac51382 0x1f340ab884110f2) (w 0x275c35f86ff0d36 0xb2419e40798d76 0x1cac158820106aa 0x1f2c369821d0e42))) (q (q (w 0x6dc08689c110aa 0x5540ab884110fa 0x1aec4eb83db002a 0x3065e18001110e) (w 0x1344544848f18c9 0x6440b380891a62 0x29c0f480c1061e 0xf6c00a888700f2)) (q (w 0x17dc0a58bc31012 0x6ea03cc05b0002 0x1bfc06c82dd01ee 0x1afc0d78a190e5a) (w 0xc02d884100f2 0x280446a405b8066 0x43c05c801480f3 0x1fc41e985788183))))))))) (q (q (q (q (q (q (q (w 0x3bc03189211472 0xc3c3cd8093011e 0x5142dc800107d6 0x117c289837880c7) (w 0xffc77080890a1e 0x55403140d58c92 0x16c060815b02ae 0x1b425d40638066)) (q (w 0x1b630881b308ea 0xcc06080630e59 0x22142d48a6480c7 0x6ac353861f0986) (w 0xfe40808ee107fe 0xf6c00a869b0f06 0x5140a58bc31012 0x16c01980630d8a))) (q (q (w 0x2e605c803281b3 0x2e400a80f30495 0x16e02d806301b2 0x1e5c1588217032d) (w 0x1f2c3ab88f30e42 0xa7442a821b0442 0x43c0da80ff0b7a 0x267412e809b038a)) (q (w 0x1e7435d89d707d6 0x18e000800b0d7a 0x2143fb83ef15d9 0x224049809101a2) (w 0x28644ec82c706a2 0x26744eb8063035e 0x17dc00183eb0d76 0x43c00081cf0066)))) (q (q (q (w 0x75404d800b038a 0x16a42b9406380b6 0x8cc15b87130726 0xafc36283850646) (w 0x12bc22f8ee08173 0x1fdc05c88f109b2 0x1dcc4ce80ff1242 0x71408786bf07d6)) (q (w 0x40ea809b0016 0x16c0a2803300c6 0xf7401e83c68173 0x294c21d80d9819e) (w 0x73c3fb82bf08ae 0x4f419c40f38016 0x174c30685630406 0x3bc0f882c50476))) (q (q (w 0x88c084830d0616 0x224049809101e6 0x27644ce879b13ae 0x71408783eb0d76) (w 0x16e405c809b0016 0xcc00081d500c6 0x43c4f9405b80b6 0x12f44d34063802a)) (q (w 0x2e60a2810300c6 0x3be0a285c3134d 0x269c079c07d01f1 0x2e605c80ef002a) (w 0x18c036c06d134d 0x88c03f40638d8a 0x1fc044808c81ef 0x3cc7108a390b82))))) (q (q (q (q (w 0x18c0dc806d002a 0x1f436280010172 0xcc02d81790d12 0xccc19a812e80c7) (w 0x714087805b036a 0x1fe031809b0016 0x60c04480f716d1 0x1fc1fc89a70366)) (q (w 0x2c0e2809b021e 0x1b1402d817900c6 0xeba019c0010066 0x43c085810505e2) (w 0x4fc2c785ff0af6 0x330c092405b8bb6 0x2414151805b1316 0x6cc0db80db02b2))) (q (q (w 0x1a6c3d88895108a 0x40c11183eb0f36 0x6243f581eb1182 0x54038888d1126) (w 0x42ac8871021e 0x76c44e405b8066 0x54038888d00b6 0x42ac810f1182)) (q (w 0x16e019889710e2 0x244031c2db0fb1 0xc3c186830b0126 0x88c02d807f8e5a) (w 0xfac4ce88711126 0x1ada02dc0330002 0x117c31b8bef0a82 0x226c1c284050c5a)))) (q (q (q (w 0xc34161889d0192 0x15644498845111e 0x267435f8773112a 0x43c44b800107d6) (w 0x16c438800b038a 0x21c444982230066 0x131202dc0330002 0x162c20d857b0752)) (q (w 0x30945e9861b042a 0x2702046c6c50946 0x275c15182bf1c5a 0x23205cc0010d76) (w 0x230400a8071030a 0x1e6c2ac8103021e 0x224c438822307d6 0xcc02d80b90002))) (q (q (w 0x21c4449822300fe 0x401983eb133a 0x18e031830a80ff 0xd8c4488b451105) (w 0xc4471d838301ce 0x88c186830b0586 0x15fc08787eb057e 0x73c00581c503aa)) (q (w 0xfac4ce805b00fe 0x444981b30ab2 0x83a02dc03310e2 0x133c26583a909d6) (w 0x18cc29f884680ff 0x6243f5807f08f2 0x1e6c44b88930446 0x540c288c107d6)))))) (q (q (q (q (q (w 0x16c0818871021e 0xc3203fc0010066 0x144111809300c6 0x1fc396830f00c7) (w 0x444983eb133a 0x21c203fc03310e2 0x1fe03f80330182 0x1cb4187899d00c5)) (q (w 0x21c4000889307d6 0x1c9a03fc07f0066 0x241416582710556 0x2360da80dd0e36) (w 0x14e41d5870f0d15 0x22340648a0b123e 0x4c40c1889b1116 0x22404880931232))) (q (q (w 0xc2c16d808d13b2 0x21144478223061a 0x43c0d9805b1126 0x1fac438800b038a) (w 0x1e0c44b807f03aa 0x1afc3b9869b0f82 0xcc1f5879b133a 0x32444e405b8002)) (q (w 0xc2c1888bb4811b 0x16c11183eb133a 0x7542bf810f0fd6 0x6cc03f800b038a) (w 0xcc43880011126 0xcc438803900b7 0x15ba01cc05b134e 0x15e42e187a1028a)))) (q (q (q (w 0x404032854f002a 0x6e403181bc80ff 0x269a031c94d0e72 0x88c03e889b00fe) (w 0x163401c807f9126 0x16c03e889b112e 0x4019889310e2 0x29b201cc05b1c96)) (q (w 0x117c1d48ee1026e 0x1e7c3b984af0962 0x13cc080854f0af2 0x16341118091934e) (w 0x226c0008893112e 0x714087807d1116 0x7543f588710016 0xcc0d980390afe))) (q (q (w 0xe602d8e4b00b6 0x43c00a80ef00d9 0xe4362803310e2 0x198c1b9406d80b6) (w 0x18744ce843f0616 0x38c0de82a30df6 0x1e3c52987eb011e 0x1b403f80630b16)) (q (w 0x21c400088930446 0xcc02d807d1136 0x242036c0390d8a 0x21c41118a530b16) (w 0x15fc445810f0fd6 0x1b400581c503aa 0x21c400088930366 0xe4019805b00fa))))) (q (q (q (q (w 0x8d2000c05b1c96 0xce770864908f6 0x348450985fd0ca9 0x241438d832d107e) (w 0xe641a869b0f9a 0x16e04a86cb0dcd 0x348432a40198032 0x20e473b85d91c02)) (q (w 0x1c6c01c82a3065a 0x20bc0af8019120a 0x71c4118829106a 0x1bfc000810301ae) (w 0x29c34d87cd0d7e 0x1b5c19f4039828a 0x154400e82a70116 0xc2c18682db065e))) (q (q (w 0x20e40af80ed0446 0x208c4148835105e 0x275c0008be31062 0xfac3cd86bb0e72) (w 0x292c0e4401d828a 0xc32036c0011052 0x348411186550656 0xafc73b85d9107e)) (q (w 0x45f1801d106a 0x1a6c3e686bb0e72 0x16e4053814500da 0x401989770072) (w 0x5145f480a700da 0x5145f485b90b96 0x35c00c401d8002 0x11410a403980a2)))) (q (q (q (w 0xf642b683f3019e 0xc4416180e70e3a 0x22401c830b061a 0x88c374871b0546) (w 0x208c053806d04ba 0x2fa40008835106e 0x1682022c559028a 0x20fc188853301ce)) (q (w 0xc3418582c30656 0x1ba438d82a30072 0x114417825d0446 0x1ce44eb88350ab2) (w 0x208c053806d0d76 0x2fa4000801d106e 0x15c75a4051828a 0x80c39186d30562))) (q (q (w 0x20fc02bc3690e06 0x88418389ff04ee 0xe44b888550462 0x1aec36f89d701ae) (w 0x20c405386bd0f3a 0x1fe12e80011046 0x1b7c3348311005d 0x194c0a1402f8d76)) (q (w 0xbc16180dd00ae 0x25c442a82310442 0x1f3435d86df13ae 0x20c435e879d0d36) (w 0x15e12e80011046 0x88438186e70129 0x27fc18683550436 0x1b7c12e83690e72))))))) (q (q (q (q (q (q (w 0x14ac237850c8117 0x20fc02b8089047a 0x514036800117d2 0x1e5c05d4057814e) (w 0x88401786d50f92 0x275c4b888550462 0x20c435e879d0d76 0x20fa048c0011046)) (q (w 0x22e41188310116 0x11bc28684a10c5d 0x8f404582c30ca6 0x5440a780910112) (w 0x1aec03f80571006 0x441b80a700da 0x15e2b8814517d2 0x13dc60285fd0db9))) (q (q (w 0x9dc1588085042e 0x1f744ff87950e4a 0x21541188221060e 0x1b7c4eb803912e2) (w 0x208c35e879d0d76 0x5742b88001106e 0x1e5405d403982be 0x88401787dd0f92)) (q (w 0x275c4b888550462 0x20c435e879d0d76 0xbe0af80011046 0x123420883cf0c79) (w 0x4fc29986550cc2 0xb1441f8d21129e 0x884186830b0656 0x57c01c802f00b6)))) (q (q (q (w 0x15c402b882f02ba 0x266400e883700a2 0x1f3435d87390d7e 0x208c053806d0d36) (w 0x76000814517d2 0x14f4089845f0ab5 0x24fc74983f10eba 0x137421f8441002a)) (q (w 0x253c09f89c309a2 0xcc4178d2102be 0x1abc41881450b72 0x33a017c83f107a) (w 0x15b411a875d1b6a 0x344433e88050546 0x20f435788350ab2 0x1c543ae4033809e))) (q (q (w 0x144c21f88030ffa 0x13c4e1836b039a 0x5ec268804a8073 0xcc01c801507a2) (w 0x1a6c3d886bf1332 0x1b52019c83d028a 0x1d2c1848669003e 0x18e433084410656)) (q (w 0x57c4a7813f1516 0x20bc690841702ba 0xbc41b89c50066 0x20f441c883f00ba) (w 0x208c00e86c30d8a 0x5140368be91062 0x1ce435f89990002 0x29c34d87cd0d76))))) (q (q (q (q (w 0x3a2428986dc803b 0x29b45608235087e 0x153c5318b4c803f 0x16e41f5879b0202) (w 0x400f83a90002 0x115c01a8e86803f 0x27c6bf82f914da 0x7e027801f15de)) (q (w 0xfc4044825b0e35 0xf3c1f784850872 0x2b644a78807087e 0x20d441f8d211426) (w 0x16e435f89990efa 0x20bc20588291062 0x172c000801d003e 0x1e02017c0010b72))) (q (q (w 0x95a019c8b702e2 0x322c5da82b91a8a 0xc2c1888c99070e 0x2bec53e80330446) (w 0x22c44868e8d0316 0x1afc4cc874d0d62 0x40c00f86bb0e72 0xbc5f48aef01d6)) (q (w 0x227468d81228067 0x32e409f404b911a 0x88c51c88f315b2 0x233c6b088ca80a3) (w 0x4547434057918e 0x2f02036c0eb14e6 0x3a1c47980311dd6 0x1b41d4803514c6)))) (q (q (q (w 0xb0c317863700ae 0x22f42a78051061a 0x1aec39c86bf0efa 0xfac3cd869b0f9a) (w 0x40c04f801f003a 0x2fa457780eb004e 0x1b1436186af005e 0x4ac07a401f8066)) (q (w 0x13c400f4051911a 0x9c07580330d5e 0x7e0178aef17d2 0xc8c41e84d90b61) (w 0xa8c18180150706 0x156437480d100e2 0x1aec39c89d7106a 0x742017c0011052))) (q (q (w 0x5441c82bf08ae 0x1afc4cc803919ee 0x1e7434d87cd0f62 0x441488230d7a) (w 0x17944e240338ae2 0x8f201cc83f0bb2 0xef438e847b046a 0x20f401c8c050a9e)) (q (w 0x194c41f83550066 0x28641618351005e 0x1e740008829035e 0x7c001801d0d7a) (w 0x15e08a84e28067 0x35e41c380d1048d 0x15c50c83511c4e 0xc35d873913ae)))))) (q (q (q (q (q (w 0x1d345f48aef0206 0xce00f801d0066 0x22436b821b10a9 0xf3c24284390e96) (w 0xd5440383ef087e 0x348456c894f027e 0x6bc50c82c5107e 0x208c414882f0816)) (q (w 0x26643be80011062 0xc35d89d70d7e 0x3224679802880af 0xacc1a888971122) (w 0x32641c382bf0572 0x2bac67988688053 0x224c0728847135e 0xa4188830b0446))) (q (q (w 0x1f3435d8739111a 0x40c04f80030d36 0x1b65778be901d6 0x158410b827b17bd) (w 0x86c02a85c90b8e 0x25bc3e8801b00b6 0xd446bc80d10546 0x28640f882c5058e)) (q (w 0x40c036825d035e 0x4019805715de 0x1aec36f873913ae 0x7405386bd0f3a) (w 0xba00dc01f0006 0xd441aa8cf70ae2 0x20e441f8073035e 0x44118829107a)))) (q (q (q (w 0x1e7434d87cd0f62 0x7c001801d0d7a 0xce00d86c50d86 0x226c44e80370fe9) (w 0x1efc218403789c6 0x9c6998021006e 0xcc577809f17d2 0xc00e86bb0dbe)) (q (w 0xce00d86c3003e 0x5421c8a2d0469 0x270c1f784d1087e 0x2b644a7813f0c6e) (w 0x20e441f84171a42 0x26643be882f107a 0x266402540378d7e 0x33c44e140578d7e))) (q (q (w 0x7ec5498031002a 0x17240c380e507de 0x97445e854f0ab2 0x27c013895b00ae) (w 0x1b14019803715de 0xc00d86af0d86 0x2664000801d003e 0x6e35e879d0d7e)) (q (w 0x243400a81ab1079 0x1afc4cc80011162 0x7e05686dc803b 0x1b743b684d704bd) (w 0xaa405680150dae 0x1ba438d8071054a 0x20c44eb88350ab2 0x20a412e83691046))))) (q (q (q (q (w 0xce35d86df0002 0x266428e89c30055 0x2eb449a402b8d7e 0xfcc1b58215087e) (w 0x5ec287846f002a 0xde01585130a1a 0x153c1f78be107b1 0x20f401c8c050b8e)) (q (w 0x9740198653006e 0x1af43ce8145107e 0xc3f18829009e 0x15e00d8001003a) (w 0xfbc1e1871d0989 0x30142e3875d0a9e 0x33dc34b816d1072 0x1f343d8802b006e))) (q (q (w 0x13c35e879d0d36 0x20a41aa825d1046 0xde3298571107e 0x30142a7823f03b9) (w 0x200c01b883d0072 0x28643df80330586 0xc02b883f035e 0x441487e3003a)) (q (w 0x1a6c3d886bb0dbe 0x7600d86bd0f3a 0xce0bb8d7f038d 0x404019896103f5) (w 0x25842714037809e 0x1c427688528073 0x2dc2ac878111e2 0xc444b786e90112)))) (q (q (w 0xd441c483870546 0x1aec4eb80391432 0x29d40a2804f006e 0x222a02bc74d02ee) (w 0x28c40e8909080a 0x71c0e48103004e 0x1c400a804f0072 0x1c6c66f878080b7)) (q (w 0x13c0e480890146 0x15c1948a1880db 0x16c12e806d028a 0xdc3a685590006) (w 0x1d803a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,1917034),(4,98967590600839),(5,1761313),(6,98967590600843),(7,9445570734237504766111),(8,657604719695413264),(10,1753174),(11,1121528813870317776),(12,10276976374961458666135562),(13,6862909451083113226272),(14,77379332966998051773669408),(15,4501419912091031183375),(16,17248256028),(17,7261360160768999016161786257309768),(18,116561789722766),(19,1728663),(20,63143522557211349896097356713739116602),(21,1040398592252805152),(23,2609500284397080109125681354090379626410336307),(24,10671595659),(25,1058466319694028947),(27,1058466321438867615),(28,8080511661787076321338),(29,136904366055637),(31,9150693045034116268166),(32,1157543313815109791),(34,422000318085457941136900319414058991673371),(35,981871589849800737),(36,64986441246302163596075142),(37,871584749101341993626574995488),(38,14698111115),(39,1794187),(40,9150625511933110337568),(41,63145794360391309536781657977094242361),(44,5829873755909666373662),(45,559615093308525243981413957664),(46,549505682576580640),(48,20267163662),(49,130870020263801809434566678),(50,71032472121247134612971542),(51,1058466873409618054),(52,1080993118688862347),(53,131955825270896),(54,569518612663573087999303802922),(55,103916399476766),(58,71333560125763489681776779),(59,1157540563022454873),(60,72846266944795616811917414),(61,86871083286561),(62,16711630971),(64,4990007617579546432791279153963034),(65,20771662187726601516753021808081649697),(67,1058466319089909895),(70,30907025655586585010751046552381571105),(75,871584749913142839808044490784),(77,442401),(88,132503701790865),(89,131956093378672),(90,609129972435487401204353785878),(94,9445719356324279746719),(95,135254360342663),(97,17181253777),(98,77380144839941968046194833),(100,2535603294400219907209413582405665),(101,15704932475),(104,6288294749741163163042634174750742),(105,127008022651018),(106,71032472269865923859709983),(108,4726370954754116574936580775616654),(111,72541378996590465425604638),(112,136355146326136),(114,8634116677866492117127),(116,1108019664456736915),(120,206724829847640),(125,815238954265763984),(128,129207784661178),(132,11437373171306787553299),(139,1040449721221595270),(144,4464521941236249255965),(145,871584748953768022341778358304),(147,309515236398254119927551426594),(148,4193019256106790443995828413463083700459929617),(150,6641602578040927518753),(154,11142887295272188387342),(159,68725584298016),(178,87971601817739),(186,981902928750305415),(188,128655343706171),(193,581901339779394357147844460686),(194,14430150806),(196,4501514517371563532305),(198,517290349550174368700384506403120533168162),(202,2535603294400330628209554041298976),(206,517287686287244293651762923520721077043232),(209,141301673762951),(211,74357276825533339600568454),(212,129207382007889),(213,12987566294208600530976),(215,549497982371119130),(224,17248280630),(225,15704957051),(226,14362001441),(230,12987070844371237863453),(236,10671595667),(246,63145348095389569864595380220344107034),(251,94018043199622),(253,124804368777350),(258,92918531571846),(259,95117554827398),(260,99515601338502),(262,66193190174438318261133334),(271,954871983392301195),(274,69819967484645825895981078),(276,11275657350),(277,15436415143),(278,15436406918),(283,12987210455959686529056),(288,124259512541331),(294,129207314210897),(306,233104854622267),(308,9445818462455861821578),(309,128654404575370),(314,1974503),(318,1585329197415661585),(319,1067481769178652810),(322,1058456975187476648),(325,6125867112462144312339380281851942),(326,1153024319682748570),(328,67133721412309223028738880079508340770),(331,1396198901371297830),(333,166029477363750),(335,166029477330958),(349,16174620832),(358,4169378512716945301518),(359,12550840499),(360,1396146674501828630),(361,12550824083),(363,77682044050771621692358801),(370,124259512541362),(371,63140865403077601766902185187863003208),(372,15704481846),(377,124259512541365),(389,1396146674501730326),(397,136901748498592),(413,11585104750433446215706),(416,74959230536721839469887518),(417,1116979578671136801),(420,871584749912809560241613758496),(437,549505680831807520),(440,1108004270019068051),(442,1157561458844197011),(446,1121528814071767221),(448,2040049),(450,2040055),(455,15772475607),(460,12416548999),(463,842259452384034939),(466,74962477695182193261347014),(482,1302663),(488,15503917271),(490,16711639197),(501,3440762),(508,1153054011530256570),(514,136904365981874),(535,36390841671544595699127860493302587434),(536,14698143868),(546,8855491084564472594462),(549,1040451924875534486),(553,9150666053678626570438),(556,1080993118353580167),(562,9187586566721338179765),(563,1522266157712302098),(565,1080950782457413665),(567,14698586323),(569,102265185591326),(570,14698602707),(572,14430134419),(573,14698569875),(575,129207382008016),(583,16711876789),(584,140749300899999),(587,98968060395688),(591,455616342022563347078038306952),(593,16174973137),(599,1540279456911474710),(600,1540279456911376406),(601,1080950781652107297),(603,8043591158639566749789),(621,136353804157017),(632,9076856557185218855058),(636,9076779986643691339944),(638,12765696388745191309338),(639,65893357062023359596052636),(641,91282754872004460325158926),(654,67076384030752),(656,14429708442),(658,124256760275027),(665,68727262109756),(666,15704678523),(667,3394561215127013769238),(669,9187564043223227007144),(676,193520221224992),(677,193520221159456),(678,193519952724000),(680,1360143716006101034),(682,940939013525403961419945697309),(683,15772475619),(684,15705358563),(686,9150693067578400022706),(692,98967926169768),(694,14228791441),(698,140750106222749),(704,1053968765031506022),(713,13208413748962376736809),(714,14353179236293726232614),(721,4612235519711515476028),(722,102815948423322),(725,1396172513092231218),(726,563017028999577629),(727,1117024664621465800),(730,633900262407315420053641724072),(735,10588940063896416542737),(740,549497984988561450),(741,127004197077022),(744,86446239288233920722886670),(753,68725584363552),(758,1157543311801720967),(759,8855504637145870639246),(762,72543592605879310505148448),(768,1657386792527921232),(775,129207314808967),(776,2023639),(777,1117016966831947911),(779,1747451636638949393),(786,16577749171),(787,16577618099),(791,135256306499762),(793,129206844530827),(794,16443416757),(798,4427745545031283966004),(800,102816350814342),(802,1693419987324829752),(804,129207314366606),(809,2023655),(819,14020088513050675216444),(824,1153024870713745568),(825,111230326070596809021063198),(826,3246987262537337356310),(829,136905372311712),(838,8486439107850836951142),(839,8523418198480667705503),(845,3383418),(852,995410427218190390),(853,1153054009718079597),(854,3473530),(858,129208187412678),(859,4612235521361185693788),(860,563017031416119388),(861,3539066),(862,3407994),(863,3506298),(868,1035945575596540038),(872,12416549003),(873,1823976541990764550),(878,67076383965216),(879,3547451),(881,16624574865262352122691598),(882,114362498146449),(884,11142315362309506523184),(885,851265549912334395),(891,3383583),(895,3514655),(904,120960977428627),(906,127007552839815),(907,1107954233917267997),(908,8523292045455774900255),(909,549495783079362574),(911,4169432579003291844622),(916,120409074057373),(924,3547447),(927,409871550515511325),(929,12987588770973104914464),(934,2097383),(936,27716984939),(940,10551947455322220896270),(942,711649014735487006),(949,3383639),(950,67076115529760),(953,3514711),(954,15089589791726120427526),(957,3416411),(958,3514715),(959,33853944816845430664527916),(960,1035908187906162790),(962,120410080764051),(966,1080944184179867760),(968,702641815480746012),(969,1116972981198831736),(972,2941281),(973,3449191),(974,3416427),(978,129207784661101),(980,3481963),(981,132503768924305),(985,549505680898916384),(986,3481969),(987,10551929453568162258970),(988,986376289995956366),(1000,67073430863910),(1005,633900262407315420055789469896),(1007,1585355587909984286),(1018,563017029536448541),(1022,120960977182867),(1026,1157561458844459155),(1027,549489738181656602),(1029,837755302262030369),(1030,549505681167409232),(1034,235303877951601),(1042,1053945129088532618),(1045,72544035327737080272617504),(1059,837749804301860922),(1060,563016479982411856),(1061,28723617899),(1062,127008761372806),(1064,981864992377716826),(1066,1360145915297710094),(1071,1035948325181456589),(1075,103366643630227),(1089,1117027962686177458),(1093,1117010367815032890),(1096,837768498281513018),(1118,1108009767241466002),(1136,9076816017642015309970),(1140,8670879545684550647964),(1154,549495783079411726),(1158,249),(1162,1117024663345430617),(1165,3449209),(1172,41210936217145906969877612866453569592),(1174,8855495621703097540762),(1177,1080990364070625361),(1178,1080950781651853342),(1181,129207382008018),(1190,3547423),(1191,1585335794418778144),(1195,14020088505352482938909),(1197,87971601735822),(1200,10738720903),(1202,128657491705979),(1203,1058470170803519626),(1204,120960977199251),(1206,1117027957317124230),(1211,981871590654828571),(1213,14020088512500382261301),(1217,1017932277471658170),(1219,1630370142566047779),(1225,118208238706830),(1226,12550840474),(1228,3514721),(1231,11142887389281170882574),(1234,118761685508243),(1235,14631256187),(1236,1053945127477788806),(1238,80273610948732),(1244,3481903),(1245,129207784661162),(1249,1585333595462623264),(1250,8855491084563197567006),(1253,124259243876499),(1255,140749636501664),(1257,80273610948662),(1259,3547439),(1261,136353803870262),(1263,3416445),(1266,102815075917963),(1268,136903896260743),(1271,102815075917971),(1274,103366643826827),(1280,132502762291357),(1282,1085466478122352670),(1283,129208119705630),(1285,13208413754460270542886),(1287,986406526632845459),(1289,981871585554333726),(1290,132506721820832),(1291,12550840490),(1292,549497982438301722),(1295,128654740119690),(1296,129206173802669),(1300,1157552112995065991),(1306,7932847631706153353351),(1308,126458467663911),(1315,1053968771004596395),(1318,16576593974),(1321,16175136913),(1322,13959880839),(1323,71032989121046137846497414),(1329,1612345298024710199),(1332,87971601760391),(1333,129207784136843),(1334,129207314727054),(1337,108862389870731),(1338,1153023771202027666),(1342,837764100167827615),(1344,986406529451647123),(1346,111230030553349177867632670),(1349,14020088508102268911676),(1350,990912325216297107),(1357,633900262407315420056460591302),(1362,10551929453568162258958),(1365,1121531561642369184),(1370,15705260155),(1371,1585329197147226129),(1380,111230326070596813047595098),(1382,102816283861146),(1388,1558314196654440474),(1392,136354072559709),(1395,127008023134358),(1396,1153054011463114894),(1397,13959913611),(1399,10671538321),(1402,1053922586415644795),(1406,140750039220381),(1413,2015473),(1414,12987070839973459787793),(1420,1108003719927644295),(1440,986403780672577675),(1441,11437373169657520209951),(1447,1108013067185733671),(1449,103366404595866018702090291),(1454,1035945575999668363),(1456,1080993118353596618),(1459,1108012517094375558),(1465,9445813930816204701840),(1466,132503701921952),(1470,986376289995956359),(1474,842274297200484497),(1481,74962477695182193261084838),(1488,1058449279075721355),(1493,126458199761035),(1496,115459191160925),(1507,16711549088),(1517,53199119357155448965939336),(1518,126458401448087),(1522,1049465171377447046),(1524,87971601793169),(1527,12617969311018801094687),(1534,13960044683),(1539,17181352093),(1563,127008022683795),(1567,1153058409308422313),(1574,140750106329137),(1599,140750039097501),(1601,140750106304672),(1602,16577372317),(1604,1153022671824609437),(1612,1153022671489065105),(1616,11585118287072999202845),(1622,86871888756769),(1624,1108012517093924999),(1631,7969822201690503487624),(1633,12617851025),(1634,981872140075745370),(1635,127007552954503),(1646,986391134678106271),(1647,120407261962387),(1648,810742502202261534),(1656,14631010397),(1659,517290349550174368700384506403120398827554),(1660,616566986015657720641381187614),(1661,86871888592929),(1663,435806883542358030672054009992),(1667,136900540366993),(1668,9187514464043363606630),(1669,15385147569556775780426),(1677,14429708430),(1678,990912328639144093),(1680,119857371389982),(1687,126458467934247),(1694,1058472370631721099),(1695,119857371635742),(1698,124806650757288),(1710,1080950781651591198),(1720,11437373169657520111647),(1722,128652525133840),(1731,1053945679448522924),(1732,119856431865872),(1736,13356005721448725102651),(1741,1035914782559625239),(1746,981886983952359454),(1749,102815746990234),(1753,981871590655615111),(1755,68175559647255),(1761,6789163015433138372753),(1762,131957099815024),(1763,995412626375884936),(1766,131956026073200),(1781,1053944577990287390),(1784,94909827478771122207686776),(1788,12483256427),(1794,128653464657950),(1796,16174743697),(1801,119856432111632),(1802,126458467934310),(1804,1153024320555188369),(1805,1116971880479072337),(1809,981883686357368922),(1815,136349911810141),(1816,131951865233501),(1820,842274296999182481),(1821,101166680875153),(1823,6383294111765278867592),(1829,15704998011),(1831,8855495595862426501259),(1835,1058470170803527819),(1839,132506856513705),(1843,102815948316811),(1845,102816686669981),(1846,7464521014881219551691028959117360),(1850,120409073991837),(1851,1153054011597127825),(1854,8486484144393913065499),(1855,1080990364070625329),(1856,981863891188031569),(1858,129202146861137),(1859,1080993112984207494),(1862,1058472370631745675),(1864,12550660253),(1865,129206576095371),(1878,60148524160373325248086104),(1880,614092617278932527193330368646),(1881,614092617278932517298598199434),(1883,8670987616130876784779),(1888,136905372278944),(1894,126453501190160),(1896,1053936331586150541),(1898,1022419930287661190),(1901,13577839532692562427921),(1902,981863891858628639),(1903,131956831289383),(1909,8486340029207381065789),(1913,114362498031755),(1924,15436406927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x137432e85950c2d 0x2c341f5879b032a 0x15e35f8999129e 0xe142328a0519f1) (w 0x13441fc8057107a 0x284c4a780df087e 0x20d4111883f1a42 0x1afc4cc85b9140e)) (q (w 0x1f8c00e882f1062 0x1c6a02bc01b0002 0x1c612e86e9015a 0x20d401580171079) (w 0x37c268843f00e2 0x20fc690894f027e 0x20bc3f180570006 0x1afc4cc80011052))) (q (q (w 0x7400d86bb13ae 0x3b7c58688f2802f 0x214202bc2231d9a 0x1ce0b2896103b2) (w 0x1ffa03fc32316e5 0x136c48a84d9161a 0x266456480858bea 0x22e34d87b10d7e)) (q (w 0x24644681231139 0x233c4e1807319e1 0x7644b089ac80e7 0x270c2f18cf102ca) (w 0x24e35f899909b2 0xb9c31e82010efd 0x134c26b8443033a 0x238c3ff851d0dba)))) (q (q (q (w 0x1afc4cc8ae1120e 0x1cc049869b0f9a 0x1afc4cc808b0bee 0xe1430880150b72) (w 0x7400d86b10e9a 0x22468d408b802e 0x13444d28846812b 0x2274025894f0142)) (q (w 0x2152025c175111a 0x148204ac223012a 0x134421f89a50d1a 0x23cc463894f027e) (w 0x26640ba804b012a 0xc35d89d70d7e 0x2b8400f87fe8097 0x275c04986e90e36))) (q (q (w 0x253a00fc25d0d76 0x7c47988f109b2 0x12c00a809100e6 0x7e00186bf1332) (w 0x72c01380eb1179 0x123c03c404b8392 0x20ac26888171d82 0x231c28c894f0aaa)) (q (w 0x12a039c89311e6 0xe142ac85030112 0x123c33d88908097 0x223444e894f09a2) (w 0xc4414b40799d82 0xa8c044838b0396 0x12c03c86e910aa 0x1df400f80730446))))) (q (q (q (q (w 0x1ce44eb86bf1332 0x1a6c3e686bb0dbe 0x46c08b401f8006 0x1a3c2498a73099e) (w 0xf441df8175109a 0x21404b404b8ca6 0x2142039c6bf1332 0x28046638e2301f6)) (q (w 0xdac678843f02ca 0x1e4a015c8cf0056 0x13646f8816503b2 0xc140944079802a) (w 0x14744a784b11b12 0x16241d483c300f2 0x1afc4cc87730432 0x1a6c3e086bb0dbe))) (q (q (w 0xac2fb86530ae2 0x21600a80731cbe 0xa8c0e486eb0711 0x275c42a87d10112) (w 0x1e2048c25d0d76 0x2d4c0d7407992c2 0x362427b84f50252 0x172403c851d129e)) (q (w 0xac04880850a9e 0x5403985f71cbe 0x26643b9825d0096 0x1f0435d86df0d7e) (w 0x1442b880030d36 0x7400b808b003e 0x2c3444b402b8036 0x14644687eb113a)))) (q (q (q (w 0x232c55584d1156d 0x2dca03cc7f100fe 0x17d42688323187e 0x1e635f899900f2) (w 0x3b042cf8a150a75 0xac329807906fa 0x7400b808b003e 0x153c3d240178036)) (q (w 0x163401184450c02 0x148c00a83d1106a 0xdac02e84d109ba 0x20e441f83410dba) (w 0x1ec4418883d126a 0x761f5879b0d36 0x3a1c53480a3010d 0x7e02786c50066))) (q (q (w 0x1b4534842f1359 0x16c45e825d004e 0xc3578559100a 0x1b1400e804f003e) (w 0x5c000801b0d86 0x283c08e81168047 0x2402015c04f0896 0xce40084db156e)) (q (w 0x13644b08cdf0f25 0x25a4759405b809e 0x1db428e843f0a26 0x8c015801500b6) (w 0x1abc00d8001003a 0x13c00b86c50d86 0x20e4586883e803b 0x52011c82f0fc6)))))) (q (q (q (q (q (w 0x1cfc010402b80e6 0x3a1c01880a11d0a 0x1b142fa84d1134a 0x264c024804080b7) (w 0x33c40b28521198a 0x16c3f888cb04fa 0x1b14011817500a2 0x10600086bf1332)) (q (w 0x26944c180270515 0x2b242fa805709a2 0x5d4020804b0ab2 0x266400080230056) (w 0x1ec435d89d70d7e 0x1b14361801b0d36 0x32a00bc01d002e 0x7c00dc037017a))) (q (q (w 0x423989a71c96 0xae0ec8780803b 0x39f419d825303d9 0x10646388931dd6) (w 0x274a00bc01d002d 0x144c4048b7d0ffa 0x293444289c3039a 0x13c44386b1121a)) (q (w 0x70400d86bf1332 0x6e00b8001104e 0xe144ed85e3110d 0x209c0e086b10c22) (w 0x5c00d88770002 0x3c1088a7c802f 0x6e5358eb6801f 0x72a00ec47706e1)))) (q (q (q (w 0x242024ca291962 0x342440b404b8446 0x149c4ab40519942 0x16b202ec5db00b7) (w 0x26643ef406d889a 0x20e4239883f102a 0x5c0f08001002e 0x16c21f86aa80e7)) (q (w 0xafc0f4880300b2 0x1a6c3e6883f0d8a 0x1dfc12a855080f3 0x199c30d848d0546) (w 0x10fc1e784430bb2 0x16c29383570fea 0x20d40f3880300b2 0x20fc2dc86c50bee))) (q (q (w 0x1a6c3e686bb13ae 0x20a423980790fc6 0x281c000801700e6 0x6a4678405b8002) (w 0x26642a4876d0a26 0x11bc25140798d7e 0x16a03fc47f1276 0x16202dc01703c2)) (q (w 0x7ac0f387e300e2 0x275c4148003002e 0x402d8deb0d76 0x1fc202dc001106a) (w 0x1c640087e10aaa 0x1d3400b81e100b5 0x7b202dc0730d8a 0x7ec758407386ae))))) (q (q (q (q (w 0x21e00581c4810b 0x208c41f84730191 0x20f441a88391062 0x3382045c05b0002) (w 0x24e15d8c851402 0x1eac70482f511d1 0x43588093195a 0xa4204ac6c5039e)) (q (w 0x17541d685d90da6 0x9c412d8a630b26 0x2414084854f04a6 0x1f3411181010e36) (w 0x1e6c35d87390d36 0x60c04483ff07d6 0x208c414804f04d2 0x1b1441e88351062))) (q (q (w 0x40458473107e 0x25e02d800b010e 0x24c1f7897715b1 0x20a40e786b1012a) (w 0x441f882f0d8a 0x2bc055829e8127 0x1af43bd8092812b 0x16c04580971b4a)) (q (w 0x1f6a049c90d0002 0x2ba43f1845710be 0x1ba442a80890152 0x20dc41a800b0446) (w 0x24c0bc86bb13ae 0x1b1402d80011052 0x36452940978116 0x2a43f18457018a)))) (q (q (q (w 0x1ba442a82a30112 0x20d400581cf0446 0x5e435d89d7106e 0x16c00088290126) (w 0x22e04b808b0d8a 0x6bc19d8351005d 0x1b7c39c89d7008a 0x20dc414825d0d76)) (q (w 0x64068402f8002 0x2a2c2e3835100aa 0xbc41f8d210bb6 0x21540848d5d055a) (w 0x73c111825d0dd2 0x1f3441b88351046 0x1aec39c89d70d36 0x24c0bc86bd0f3a))) (q (q (w 0x20e402d80871052 0x9fc21c40458002 0x115c73b802f16ba 0x2a404487e315d2) (w 0x88c37488550546 0x20dc41a800b039e 0x24c0bc86bb13ae 0x1b0c02d80011052)) (q (w 0x211a017c08b008a 0x22022c1d90062 0x38ec64c8c890572 0xc2c743818b0622) (w 0x2bbc746810301d6 0x3a1a045c03717d2 0x34f2049c1d90062 0x288414240978142))))))) (q (q (q (q (q (q (w 0xfbc1c489cf0922 0x51448284fd0546 0x4440e581c70112 0x25840498e8719e2) (w 0x25c111808b1592 0x1dec34d87b10016 0xdc35d87390d7a 0x22e02d81cf005e)) (q (w 0x14c01a81631251 0x1043728be915de 0x146421f89330bf2 0x23cc26c88490106) (w 0x234c47888ed118e 0x1b7c3bd808b10b2 0x1aec35e87b10f9a 0x2c04b80870d36))) (q (q (w 0xbc02d81cf006e 0x16c0e78037134e 0x23444b4053805e 0x22e44788451136) (w 0x27c4ad89611d0d 0x16c0058097039e 0x1c5c400408d805e 0x258404940a183ae)) (q (w 0x28e3f280c88127 0x2b2405080930041 0x1ec4357808b011a 0x14c00f89a70d36) (w 0x23602d81cf005e 0x23cc28c80930081 0x1b7c3bd808d118e 0x1a6c35d86bd0f9a)))) (q (q (q (w 0x73c029801f134e 0xd9a020c02f00b6 0x33430d828f0336 0x115c15f87ab139e) (w 0x14e362809f17d2 0x76442888491359 0x1ca046c80d19e2 0x440ec87e102a6)) (q (w 0x2543f588010fe2 0x207a039c9a70a86 0x1e4c3ff81d903ae 0x73c4b08073011a) (w 0x2c04b89a7010e 0x1f341118053001e 0x1dec35d89d70d36 0x1b1401b89a70d7a))) (q (q (w 0x16c01781cf0082 0x25840158816801f 0x14c00787f703ae 0x16c00581cf012e) (w 0x2122007c041005e 0x2434007402b812a 0x73c025808a801f 0xc6fc802f00b6)) (q (w 0x39fc7364037801e 0x337c4b088468083 0x1e02029c04f0096 0x13c0298cdf12c2) (w 0xbc02d8df9039e 0x2862029c00f0006 0x216447888f3031a 0x1ec401b88ed1126))))) (q (q (q (q (w 0x1af43ce869b0f9a 0x3c001805312ca 0x2a6c52a8be4806f 0x51401b845714a6) (w 0x2c0e78be915de 0x14c007802f00b6 0x227401587ea806f 0x88c025889b111a)) (q (w 0x21c35d89d7039e 0x2bc055899e8057 0x23cc46387f71092 0xdc015889311e2) (w 0x14c4b286bb13ae 0xc017805b010e 0x73c01c402b801e 0x9c53a8404806f))) (q (q (w 0x73c5f48aef02ee 0x3c0158559005e 0xc44014403980b6 0x88c025830b111a) (w 0x1a6c3e6802f039e 0xac03e86bb0e72 0xe402d800f0006 0x23cc02888c68053)) (q (w 0x40c57740519126 0x1b7c01c80510052 0xc015807d0d76 0x112014c02f001e) (w 0xe60e7880b12c2 0x205c0ec80310f01 0x12c76681d712c2 0x1f401480390122)))) (q (q (q (w 0xbc02d81cf0056 0x224a014c00f0006 0xd44068402b8116 0x72c0a281031432) (w 0x275c38d80890392 0x11612e86bb0e72 0x2bbc013895b1179 0x23b402086af013e)) (q (w 0x1ec4015804511e6 0x1b143618df90d36 0x3c00185590052 0x3e02d81cf005e) (w 0xa667b83551515 0x212015c74d001d 0xc40ec802f92c2 0x2bac0c54031839e))) (q (q (w 0x1065f48aef01d6 0x2a1415781271019 0x20c441187e3126a 0x15400c40459072) (w 0xea442a81090962 0x171c2c285830432 0x176c6c8825d0a9e 0x1ea44dc884b0ee6)) (q (w 0x29c35d873904ca 0x16643e6897b008a 0x1a6c3da858b0b2e 0x172c2ed82650106) (w 0x20e441888230d5e 0x20f426c883f0d8a 0x20a423980870d86 0xac007805b0002)))))) (q (q (q (q (q (w 0xe401b8be88033 0xde00c805b039e 0x1adc041865f0169 0x40c01384f10006) (w 0xe404f8aef12b6 0xdc4d3888d0a32 0x222c44d8897113a 0x2c0e78845111e)) (q (w 0x1abc007805b010e 0x6401586c30d8a 0x200401487fe804f 0x2cc54682ad0a26) (w 0x71c0428061026a 0x5a45be8089013e 0xc01385710f72 0x275c34d87cd0f62))) (q (q (w 0x13c35e879d0d76 0x1abc362801f1c96 0x73c00c800f0d86 0xba014c05b0056) (w 0x73c218805d0166 0x1f340148021009e 0x7c0018e4b0d36 0x1abc362805b039e)) (q (w 0x64007802b0d86 0x1b14018401f804e 0x6400786c30d5e 0x256a014c05b0056) (w 0x259c5b3896d0866 0xc2ab80490036 0x1b0c357805b039e 0x6e0158019001e)))) (q (q (q (w 0x2034038843f0081 0xc40108cf103ae 0x1abc36281cf120e 0x9c00c800f0d86) (w 0x1b7c34d87cd0036 0x269c35e877b0d76 0x16c043802b003e 0x155402e88ca801f)) (q (w 0x1dec00780290042 0x1aec35e87cd0dbe 0x269c01386c50d36 0x3e00d802b003e) (w 0x209c04d81e1002d 0x282a000c00f0002 0x2d84033400f8752 0x35200bc3ff08b2))) (q (q (w 0x7200cc7b7028a 0x136428e401b89d6 0x7e1938000803b 0x2013ce750001) (w 0xd6c0004029859e 0xbe13180008057 0x2018c2670001 0x5fc00040378c82)) (q (w 0x1060b980008073 0x2022c17d0001 0xd7c000404982de 0x1460b580008097) (w 0x2029c3470001 0xd3c00040558696 0x176169800080b7 0x2030c2610001))))) (q (q (q (q (w 0x27d4000406793de 0x1ce5ba800080e3 0x203ecba10001 0x2d0400040898f0a) (w 0x23643380008117 0x2048c5a50001 0xf5400040939a3a 0x1be0378000812b)) (q (w 0x204bc0e90001 0x39ac000409f8e22 0x29e5c280008143 0x2054ce390001) (w 0x2bf400040ab9c32 0x2be76a8000815b 0x2059ce910001 0x26a400040b5904a))) (q (q (w 0x2e672b8000816f 0x205dc4ff0001 0x31fc00040bd9b56 0x31656680008183) (w 0x2067c9cb0001 0x265400040b18162 0x35e50b800081a3 0x206cc7290001)) (q (w 0xdd400040db8636 0x37e66e800081bb 0x2071cd870001 0x279400040e7851a) (w 0x3ae1cf800081d3 0x2076ca810001 0x1ac000406980d2 0x6733800080d7)))) (q (q (q (w 0x221200fc01f00c5 0x184c01f4063846e 0x184423a824105e6 0x159c2b286b8807f) (w 0x233c340890681df 0x24405e80ba81e7 0x17d474088ca81eb 0x3de26c836b0a3a)) (q (w 0x27e23d855d013d 0x20207cc49700a5 0x28e2040c4d1029a 0x7ac6e1405780ae) (w 0x6243ff40fb863e 0x200207fc83d11e2 0x221c41f88f30312 0x1cc5e385b48203))) (q (q (w 0x7ac36282bf0576 0x30c1158a3480e7 0x152a082c5ed007a 0x1947178793049a) (w 0x136c1124065809e 0x3a1a083c015021e 0x42602786490072 0x4b205cc4030171)) (q (w 0x42e0e78cad0156 0x1b0c0e780db012a 0x9c0258670821b 0x341c086411181b2) (w 0x2740724117839e 0xc840568cac81cb 0x2b608686c3022e 0x1aea076c3ff01d9)))))))) (q (q (q (q (q (q (q (w 0x155c00b410d803e 0x46e23a8b18822f 0x10ea08ec58111e5 0x32c435a845307c6) (w 0x37447080370786 0xe3c2ab811700d2 0x194c358890d04ea 0x3b408d8e8680d3)) (q (w 0x3b6308804f07fe 0x10437b878300c9 0x45e030809080cb 0x46e014802b01c5) (w 0x22406a80650031 0x43200cc10f07fe 0x3a4c7434065821e 0x48e0a2853681ab))) (q (q (w 0x496308847906e1 0x69c04584190a61 0x11d400d82e5006e 0x6e01d838513d2) (w 0xee106810d11e1 0x21c041865f0d6d 0x1abc06e88e08117 0x1f84040851c81bb)) (q (w 0x20600587e30fe2 0x30c055811b1a89 0x344006411b83d6 0x12c24f400d809a) (w 0x1b44661804301f6 0x1340688117001a 0x360f5811f12da 0x10e02e809f0119)))) (q (q (q (w 0x9440a083e70b5d 0x33fa016cf09005a 0x2415c802d014e 0x7ac002803d0732) (w 0xb6021800c800b 0x320a021c5ab1b35 0x30c085802b8056 0x10c168404d83d6)) (q (w 0x2a444183110586 0x442021c1eb0422 0x2ac05d405d83ce 0x2543618d0701b6) (w 0xac05d408d83d6 0x27e0f580c30156 0x29e41a80c91079 0x27a064cd3f0191))) (q (q (w 0x1c7a058c6c50162 0x385469782ad0b1a 0x3b440d640db9c26 0x3ee02581eb00aa) (w 0x19c0fb803701bd 0x78402281c7022a 0x1b0c08d801a808b 0x34c573401b812a)) (q (w 0x3b400d803f0ab2 0x2fba00dc04f08ea 0x1dd43b5876908ce 0x19d42418783028e) (w 0x21b421f856d0a9a 0x43c26c80130e2a 0xba40708af50cfe 0x1a40018e050a6a))))) (q (q (q (q (w 0x1642d681068027 0x5435f899900c6 0xb401c800c807f 0x84009803e801b) (w 0x1ac400a804f09e6 0x194c0068715087e 0x24a009c90d0036 0x342c35e402d8a56)) (q (w 0x11bc016801280b3 0x194c00687150ada 0x24ea009c01b121a 0x29b423780351b8e) (w 0x183c01e809d0ada 0x5c1ff808903f6 0x2a200bc04f03d6 0x143e386450622))) (q (q (w 0x43c2c6801f09b2 0xba407081c315ea 0x381408e8dc50a6a 0x1edc3ae403583d6) (w 0x24e05b81450072 0x30c055802b0011 0x35c002402b83d6 0xac3578043148e)) (q (w 0x156400a804f0126 0x1ce435f86ff002e 0x6c48680130d76 0x10428980fa8087) (w 0x10c44280631386 0x13c01a86bf1332 0x5c00d890d002a 0x19fc02c40138026)))) (q (q (q (w 0xb42a7846b19f6 0x11541f7846f074a 0x1c5404e843d0ada 0x2434329800d0786) (w 0x5c00980030036 0x208c41880a6801b 0x33ec010867f03a6 0xc486804d08d6)) (q (w 0x34009809b002e 0xf404e8bda8027 0xa401b8a470ad2 0x12c06c80271986) (w 0x34009804f03d6 0x2da006c01b002e 0x139410f8085186e 0x194c0f583d1077e))) (q (q (w 0x3bc173401380d2 0x136426b84410bb6 0xfc28e891509b6 0x1af44ef80150006) (w 0x194c358802100d2 0x3940098cf1002f 0x340348ab5011a 0x2dc03084f88037)) (q (w 0x2e4c05780d1017a 0x6c0258cc30452 0x194c03480e50026 0x3ab2009c00d011a) (w 0x153c26780770c6e 0x11e406781130c5e 0x6e308803712da 0x393c04881030245)))))) (q (q (q (q (q (w 0x2640188185087e 0x3cc00d86331d26 0x4c0468d3f1c2a 0x34678809f00d6) (w 0x10fc09280d48037 0x6c03c86dd09a2 0x27c0d1800d19e2 0x1b4416b401b801a)) (q (w 0x24402a80f50b5e 0x3bcc57580d70766 0x68c116808d17fa 0xb421f854a805b) (w 0x1afc067899912da 0x68c00d8ab50ab2 0x234009809f19e2 0x31200dc611001a))) (q (q (w 0x68c01b896d00a2 0x12c30886b100fa 0x34424b80c4805b 0x412000c0490002) (w 0x44b68119013a 0x330c0168559019e 0x234308801b0096 0x270a00dc013001a)) (q (w 0x37342c685790f32 0xb670a8d2f01e6 0x276c41e806511e1 0x4c016851d09b2) (w 0x6c00a800d011a 0x10fc15c80cc805b 0x45c36e805f0176 0x2645d58ab50d92)))) (q (q (q (w 0x33c40f580370172 0x23404f80dd0052 0x24414180c68063 0x2746d980050566) (w 0x3740148031007a 0x27c678802d0a9e 0x4c046801b03d6 0x1440fb402d801a)) (q (w 0x12c01b80c500a6 0x4e45ee843c8063 0x32fc47080e30b9e 0xe6401480d701fa) (w 0xac3578e3f000a 0xc4003803d013a 0xb40258cc30002 0x2340f580130036))) (q (q (w 0x18403a4005801a 0x17bc01484970566 0x25c042809900e2 0x1adc1a886371986) (w 0x1a40018ab50b46 0x20d2009c6af03d6 0x208c418883d0192 0x6e67d809b03a6)) (q (w 0x6c03480e50025 0x33ec235802119e2 0x340468005013e 0xc0431a80248027) (w 0x3f447080e30b9e 0x13e41cc802901ae 0x2740158e3f0d5e 0x40188007007a))))) (q (q (q (q (w 0x2c009804b1986 0x60f5800d000a 0x2dc172803903f5 0x11d407680bf006e) (w 0x42002c04f0c22 0x1e443c689ad00da 0x42405a80cb0072 0x13c00080a5006e)) (q (w 0x2024087801e800f 0x402005c803102e 0x2a92006ce310a4e 0xba4047844d0b7e) (w 0x46ba8e051b8a 0x149c01940118006 0x1ac40108001002e 0x4435f89990ca6))) (q (q (w 0x144868069002a 0x12bc6db86728027 0x2c3b587b50a4e 0x117c3c787830f12) (w 0x38bc49d84d90356 0x54009890d0a26 0x221200dc001000a 0x643f488811db6)) (q (w 0x152c3c487b50ce6 0x1c307843f0036 0x1400a8013121a 0x7341a440078002) (w 0x26640058033001a 0x1c00886bf0d76 0x1400a890d0026 0x134428e40078002)))) (q (q (q (w 0x2ad4678800d87a2 0x2ad400b800700d2 0x24340038cf100d2 0x34bc04782cc8027) (w 0x9f200bcd3f1c26 0x5c35f80811332 0x33c4000861100d6 0x373200dc013000e)) (q (w 0x1c6788001002e 0x26641a440138026 0x5400986bf01ee 0x1c678890d0036) (w 0x270c1a440078002 0xa0c4cc81ad0a26 0x4008826b0d7e 0x9c02781e70096))) (q (q (w 0x25400280150082 0xffc4964005800e 0x36402080050023 0x13443d94005800e) (w 0x2ad403583d11d02 0x52009cae100d2 0x2ad4570801301ee 0x2ad4006401380d2)) (q (w 0x2452006c01300d2 0x147436e80f71c36 0x2ad4009800d002a 0x1c04a800100d2) (w 0x23c06d400d800a 0x384c0798dcd089a 0x1c04a80011a7e 0x2402009c00d000a))))))) (q (q (q (q (q (w 0x3c07f40178202 0x54308806b099a 0x15c0868103021e 0x146409f87431266) (w 0x8c56485f509a2 0x1e6c35f8999000a 0x25435687b507d6 0x340098017000e)) (q (w 0x271454240058002 0xc4439c8b431aba 0x1d4405086bb0f62 0x21c0018a1f0cfe) (w 0x9c027807b0136 0x1465680d90586 0x36402080110002 0x1e0008005195a))) (q (q (w 0x24d46b88719169d 0x162c023880d0116 0x176c07889870106 0x26c04384b309b2) (w 0x1aec39c834300f6 0x1d443e086bd0f3a 0x194c0348003156a 0x14056800100f6)) (q (w 0x3b7469f4003800e 0x3c40518932801b 0x19cc26c884903aa 0x246c04384b31592) (w 0x3435687b507d6 0x1ec1a180070006 0x4002809b015a 0x294c0158a568003)))) (q (q (q (w 0x9d4362807308ae 0x1b8a001cb0b0c22 0x23c1118bb1028a 0x47408782c30c4e) (w 0x1fc17480cb1aea 0x184400a82750a26 0xc362805d1616 0x274c354860e800b)) (q (w 0xffc00c807f0112 0x2c2c30880150702 0x1740018cad009e 0x1e3a003c0010d8a) (w 0x47408789c3003e 0x1400382e901c2 0x184400a838104ea 0x1740018cad1616))) (q (q (w 0x14a002c0010d8a 0x3132003c9bb0c4a 0x94c017829b0732 0x2244eb875d000e) (w 0x73411183ff0f1e 0x200c41e88351c0a 0x140378827107e 0x184400a838104ea)) (q (w 0xc656804f1616 0x1600086c500ba 0x221c4ed87f51011 0x1e58586110702) (w 0xe0413a810f0075 0x1c5858611002a 0x1fd2007c6c500ba 0x20fc401883d09b2))))) (q (q (q (w 0x184400a8381001e 0x1740018cad1616 0xe00280010d8a 0x253400587590ba1) (w 0x9d467889c30f1e 0x3cc5858611002a 0x384c047800d0702 0xc69f80010162)) (q (w 0x30400480ea800b 0x79c50080e7180e 0x1600086c5000a 0x23c44638121102d) (w 0x14003810f021a 0xe045858611002a 0x1e001800104ea 0x301c2ba80c101f1))) (q (q (w 0x1b1402581e71402 0x1c00e883c8013 0x2c2c30880150702 0x40048cf1000a) (w 0x2c40048cad0006 0x14ca000c0010006 0x1a041a888070a4a 0x388c02984b7028a)) (q (w 0x8244d6804500b6 0x81c0fb820503f6 0xf1403380e9006e 0x80b303c2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h48 h55 h57 h59 h76 h91 h95 h96 h97 h103 h111 h112 h119 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573315 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3917 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z894 18),(R u103 Z1893 103),(R Z2880 u55 55)⟩,⟨⟨Z288,(R Z4046 u91 91),Z288,Z288⟩,(R u82 Z1107 82),(R Z2115 u97 97),(R u63 Z3127 63)⟩,⟨⟨(R Z510 u66 66),(R Z4164 u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1337,Z2307,Z3467⟩,⟨Z664,(R u96 Z1652 96),Z2634,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3960 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z934 23),(R u98 Z1943 98),Z2948⟩,⟨⟨(R u103 Z341 103),Z4083,(R u103 Z341 103),(R u103 Z341 103)⟩,(R (R u23 Z1155 23) u55 55),(R u98 Z2160 98),Z3203⟩,⟨(R u76 Z592 76),(R u96 Z1438 96),(R u48 Z2342 48),Z3545⟩,⟨Z715,(R u98 Z1739 98),Z2679,Z3792⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z3983 u91 91),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u82 Z998 82),(R u48 Z2025 48),Z2994⟩,⟨⟨Z395,(R Z4123 u126 126),Z395,Z395⟩,(R Z1231 u87 87),Z2211,(R u127 Z3295 127)⟩,⟨(R u76 Z616 76),Z1481,(R u48 Z2448 48),Z3591⟩,⟨Z752,(R u103 Z1790 103),Z2710,Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4009,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,Z2065,Z3087⟩,⟨⟨(R u1 Z426 1),(R Z4148 u57 57),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),(R Z2247 u12 12),Z3341⟩,⟨Z643,Z1532,(R u34 (R u18 Z2551 18) 34),Z3661⟩,⟨(R u96 (R u76 Z809 76) 96),(R u98 Z1836 98),Z2768,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3944 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),Z1905,Z2885⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,(R u82 Z1114 82),(R u34 Z2125 34),(R u63 Z3140 63)⟩,⟨Z528,(R Z1363 u59 59),(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z668,(R u96 (R Z1656 u95 95) 96),(R Z2646 u119 119),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3965,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z964 u87 87) u91 91),(R u98 Z1950 98),Z2958⟩,⟨⟨Z361,Z4095,Z361,Z361⟩,(R u23 Z1188 23),Z2174,(R u63 Z3240 63)⟩,⟨(R u76 Z599 76),Z1452,Z2354,Z3559⟩,⟨Z719,Z1746,Z2690,Z3806⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3991,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1008 82),(R u48 Z2029 48),(R Z3016 u126 126)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R Z1259 u57 57),(R Z2218 u111 111),Z3318⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),(R u48 Z2458 48),Z3613⟩,⟨(R (R Z774 u95 95) u111 111),Z1799,(R Z2726 u55 55),Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1070 u87 87),Z2091,(R Z3094 u59 59)⟩,⟨⟨(R u65 Z441 65),(R Z4152 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1308 18),(R u76 Z2258 76),Z3395⟩,⟨Z648,(R u63 Z1566 63),(R u98 (R u82 Z2577 82) 98),Z3706⟩,⟨(R u96 Z817 96),(R u98 Z1840 98),Z2783,(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3951,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),(R u34 Z1917 34),Z2901⟩,⟨⟨(R u23 Z314 23),Z4058,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1121 82),(R u34 Z2137 34),Z3194⟩,⟨(R u76 Z539 76),Z1394,(R (R Z2328 u111 111) u125 125),Z3506⟩,⟨Z680,(R u34 (R u1 Z1668 1) 34),Z2655,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z971 18),(R u103 Z1991 103),Z2962⟩,⟨⟨Z377,Z4114,Z377,Z377⟩,(R Z1208 u32 32),(R Z2195 u59 59),(R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127)⟩,⟨(R u76 Z605 76),Z1465,(R (R Z2381 u112 112) u126 126),Z3572⟩,⟨Z723,(R Z1769 u39 39),Z2695,Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1021,(R u103 Z2041 103),(R u127 Z3050 127)⟩,⟨⟨Z405,(R Z4132 u126 126),Z405,Z405⟩,Z1271,Z2223,Z3324⟩,⟨Z626,Z1500,Z2511,Z3635⟩,⟨Z779,(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨Z262,(R Z4034 u91 91),Z262,Z262⟩,(R u18 Z1077 18),Z2097,Z3117⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),(R Z2270 u112 112),Z3452⟩,⟨Z653,(R u63 Z1572 63),Z2594,Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1875 u39 39),(R Z2801 u126 126),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,(R u98 Z1936 98),(R Z2908 u119 119)⟩,⟨⟨(R u103 Z330 103),(R Z4062 u57 57),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u23 Z1141 23),(R u98 Z2152 98),Z3198⟩,⟨(R u76 Z547 76),(R u96 (R u76 Z1432 76) 96),(R u48 Z2332 48),Z3539⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),Z2665,Z3784⟩⟩,⟨⟨⟨Z139,Z3977,Z139,Z139⟩,(R u18 Z983 18),(R (R (R u103 Z2008 103) u111 111) u119 119),Z2977⟩,⟨⟨Z385,Z4119,Z385,Z385⟩,(R u96 Z1225 96),Z2204,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u76 Z612 76),Z1470,(R u63 Z2394 63),Z3579⟩,⟨Z747,Z1780,Z2700,Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4005,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1032,Z2053,(R Z3068 u91 91)⟩,⟨⟨(R u1 Z420 1),Z4144,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1288,(R u48 Z2229 48),Z3333⟩,⟨Z633,(R Z1526 u32 32),(R Z2537 u97 97),Z3642⟩,⟨(R u76 Z804 76),(R u98 Z1826 98),Z2753,Z3883⟩⟩,⟨⟨⟨Z281,(R Z4042 u91 91),Z281,Z281⟩,(R u18 Z1089 18),Z2106,Z3121⟩,⟨⟨(R u76 Z486 76),Z4160,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u82 Z1329 82),Z2297,Z3462⟩,⟨Z658,(R u96 Z1646 96),(R (R Z2616 u55 55) u59 59),Z3733⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,Z2871,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),(R u103 Z1894 103),(R Z2881 u55 55)⟩,⟨⟨Z293,(R (R Z4047 u57 57) u91 91),Z293,Z293⟩,(R u82 Z1108 82),Z2117,(R u63 Z3128 63)⟩,⟨⟨Z512,(R Z4165 u57 57),Z512,Z512⟩,Z1344,Z2309,Z3488⟩,⟨Z665,(R u96 (R Z1653 u95 95) 96),(R Z2641 u119 119),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3961,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u23 Z935 23),(R u98 Z1944 98),Z2952⟩,⟨⟨(R u103 Z344 103),Z4088,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1182,(R u98 Z2161 98),(R u63 Z3232 63)⟩,⟨(R u76 Z593 76),(R u96 (R u76 Z1439 76) 96),(R u48 Z2343 48),Z3546⟩,⟨Z716,(R u98 Z1740 98),Z2680,Z3793⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z3984 u91 91),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u82 Z999 82),(R u48 Z2026 48),Z2995⟩,⟨⟨Z398,Z4125,Z398,Z398⟩,Z1235,Z2212,(R u127 (R u96 Z3297 96) 127)⟩,⟨(R u76 Z617 76),Z1490,(R u48 Z2450 48),Z3595⟩,⟨Z761,(R u103 Z1791 103),(R Z2721 u55 55),Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,Z2077,Z3091⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1302 18),Z2252,Z3351⟩,⟨Z645,(R u96 Z1538 96),(R u34 (R u18 Z2557 18) 34),Z3670⟩,⟨(R u96 Z811 96),(R u98 Z1837 98),Z2776,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),(R u34 Z1906 34),Z2897⟩,⟨⟨(R u23 Z303 23),Z4054,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3182⟩,⟨Z529,(R Z1364 u59 59),(R Z2324 u111 111),Z3495⟩,⟨Z669,(R u96 (R Z1657 u95 95) 96),Z2647,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3967,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z965 u87 87) u91 91),Z1955,(R Z2959 u125 125)⟩,⟨⟨Z362,(R Z4097 u57 57),Z362,Z362⟩,(R u23 Z1189 23),Z2179,(R u63 Z3246 63)⟩,⟨(R u76 Z600 76),Z1453,Z2362,Z3560⟩,⟨Z720,Z1754,Z2691,Z3813⟩⟩,⟨⟨⟨Z194,Z3995,Z194,Z194⟩,(R u82 Z1009 82),Z2030,(R Z3017 u126 126)⟩,⟨⟨Z402,Z4129,Z402,Z402⟩,(R Z1260 u57 57),(R Z2219 u111 111),Z3319⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R u48 Z2459 48),Z3620⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1800 34),Z2733,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1072 u87 87),Z2093,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1311,(R u76 Z2259 76),Z3397⟩,⟨Z650,(R u63 (R u23 Z1568 23) 63),(R u98 (R u82 Z2583 82) 98),Z3716⟩,⟨(R u96 (R u76 Z820 76) 96),(R u98 Z1841 98),Z2789,Z3902⟩⟩⟩,⟨⟨⟨⟨Z88,Z3953,Z88,Z88⟩,(R u82 Z912 82),(R u34 Z1918 34),Z2902⟩,⟨⟨(R u23 Z317 23),Z4059,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1126,(R u98 Z2145 98),Z3195⟩,⟨(R u76 Z542 76),Z1398,Z2329,Z3517⟩,⟨Z694,(R u34 (R u1 Z1669 1) 34),Z2656,Z3771⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z972 18),(R u103 Z1997 103),(R Z2963 u125 125)⟩,⟨⟨Z378,Z4116,Z378,Z378⟩,(R u96 Z1222 96),(R Z2196 u59 59),Z3264⟩,⟨(R u76 Z606 76),Z1466,(R u63 (R u48 Z2385 48) 63),Z3575⟩,⟨Z724,(R u103 Z1777 103),Z2696,Z3828⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4002,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,(R u103 Z2043 103),(R u127 Z3055 127)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,Z1280,(R u48 Z2224 48),Z3325⟩,⟨Z628,Z1507,(R Z2512 u57 57),Z3637⟩,⟨(R u48 Z781 48),(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨Z275,(R Z4036 u91 91),Z275,Z275⟩,(R u18 Z1081 18),Z2100,Z3118⟩,⟨⟨(R u65 Z450 65),(R Z4157 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),Z2276,Z3456⟩,⟨Z654,(R u63 (R u23 Z1573 23) 63),Z2598,Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1880 103),(R Z2804 u126 126),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3957,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z922 23),(R u98 Z1937 98),(R Z2909 u119 119)⟩,⟨⟨Z331,Z4063,Z331,Z331⟩,(R (R u23 Z1151 23) u55 55),(R u98 Z2154 98),Z3199⟩,⟨Z551,(R u96 Z1433 96),(R u48 Z2333 48),Z3540⟩,⟨Z705,(R u98 Z1735 98),Z2670,Z3787⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),(R Z3978 u57 57),(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u18 Z985 18),(R (R (R u103 Z2009 103) u111 111) u119 119),Z2978⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,(R u96 Z1226 96),Z2205,(R u63 Z3269 63)⟩,⟨(R u76 Z613 76),Z1471,(R u63 Z2398 63),Z3586⟩,⟨Z748,Z1781,Z2706,Z3832⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u23 Z1037 23),Z2056,Z3071⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),Z2231,Z3335⟩,⟨Z634,(R u96 Z1527 96),(R Z2538 u97 97),Z3644⟩,⟨Z805,(R u98 Z1827 98),Z2755,Z3884⟩⟩,⟨⟨⟨Z282,(R Z4043 u91 91),Z282,Z282⟩,(R u18 Z1094 18),Z2109,Z3122⟩,⟨⟨Z491,(R Z4161 u126 126),Z491,Z491⟩,(R u82 Z1331 82),Z2299,Z3463⟩,⟨Z659,(R u96 Z1647 96),(R (R Z2619 u55 55) u59 59),Z3735⟩,⟨(R u82 (R u65 Z866 65) 82),Z1887,Z2872,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3941,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),Z1898,(R Z2883 u55 55)⟩,⟨⟨(R Z296 u66 66),(R Z4048 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),(R u34 Z2119 34),(R u63 Z3138 63)⟩,⟨⟨Z524,(R (R Z4166 u57 57) u126 126),Z524,Z524⟩,Z1349,Z2311,Z3489⟩,⟨Z666,(R u96 (R Z1654 u95 95) 96),(R Z2642 u119 119),Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3962,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z936 23),(R u98 Z1948 98),Z2953⟩,⟨⟨(R Z347 u87 87),Z4091,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u23 Z1185 23),(R u98 Z2163 98),(R u63 Z3235 63)⟩,⟨(R u76 Z594 76),(R u76 Z1440 76),(R u48 Z2344 48),Z3550⟩,⟨Z717,(R u98 Z1742 98),Z2681,Z3794⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3985,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u82 Z1000 82),Z2027,Z3001⟩,⟨⟨Z399,Z4126,Z399,Z399⟩,Z1236,Z2216,(R u127 (R u96 Z3299 96) 127)⟩,⟨Z618,(R Z1494 u95 95),(R u48 Z2453 48),Z3596⟩,⟨(R Z771 u95 95),Z1792,(R Z2722 u55 55),Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4011 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,(R Z2088 u57 57),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4150,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1303 18),(R u76 Z2253 76),Z3359⟩,⟨Z646,(R u96 Z1540 96),(R u34 (R u18 Z2560 18) 34),Z3697⟩,⟨(R u76 Z814 76),(R u98 Z1838 98),Z2778,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),(R u34 Z1911 34),Z2898⟩,⟨⟨(R u23 Z306 23),Z4055,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1119 82),(R u34 Z2131 34),Z3183⟩,⟨Z530,(R Z1366 u59 59),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨Z670,(R u34 (R u1 Z1663 1) 34),Z2652,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3970,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z969 u87 87) u91 91),(R u103 Z1985 103),(R Z2960 u125 125)⟩,⟨⟨Z363,Z4099,Z363,Z363⟩,(R u23 Z1192 23),(R Z2191 u59 59),(R u63 (R (R Z3247 u55 55) u59 59) 63)⟩,⟨(R u76 Z601 76),Z1455,Z2364,Z3561⟩,⟨Z721,Z1766,Z2692,Z3816⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3996,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1011 82),(R u48 Z2031 48),(R u127 Z3045 127)⟩,⟨⟨Z403,(R Z4130 u57 57),Z403,Z403⟩,Z1267,(R Z2221 u111 111),Z3321⟩,⟨Z622,(R Z1498 u125 125),(R u48 Z2460 48),Z3632⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1802 34),Z2736,Z3873⟩⟩,⟨⟨⟨Z244,(R Z4015 u126 126),Z244,Z244⟩,(R Z1075 u87 87),Z2094,Z3109⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),(R u76 Z2265 76),Z3399⟩,⟨Z651,(R u63 Z1569 63),(R u98 (R u82 Z2586 82) 98),Z3718⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2795,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3954,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z914 82),(R u34 Z1922 34),(R Z2906 u119 119)⟩,⟨⟨(R Z322 u39 39),Z4060,(R Z322 u39 39),(R Z322 u39 39)⟩,(R u23 Z1130 23),(R u98 Z2148 98),Z3196⟩,⟨(R u76 Z543 76),Z1403,(R u48 Z2330 48),Z3525⟩,⟨Z695,(R u34 Z1720 34),Z2657,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z973 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R Z2964 u125 125)⟩,⟨⟨Z380,Z4117,Z380,Z380⟩,(R u96 Z1223 96),Z2198,(R u63 Z3265 63)⟩,⟨(R u76 Z607 76),Z1467,(R u63 (R u48 Z2388 48) 63),Z3577⟩,⟨Z726,(R u103 Z1778 103),Z2697,Z3829⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4003,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1025 23),(R u103 Z2044 103),(R u127 Z3056 127)⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1282 u91 91),Z2226,Z3327⟩,⟨Z630,Z1509,(R Z2513 u57 57),Z3639⟩,⟨(R u48 Z786 48),(R u34 Z1814 34),(R (R Z2750 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨Z276,(R Z4039 u91 91),Z276,Z276⟩,(R u18 Z1083 18),Z2102,Z3119⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),Z2281,Z3458⟩,⟨Z656,(R u96 Z1643 96),Z2604,Z3724⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1881 103),(R Z2805 u126 126),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3958 u57 57),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z924 23),(R u98 Z1938 98),(R Z2910 u119 119)⟩,⟨⟨(R u103 Z333 103),(R Z4064 u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,(R (R u23 Z1153 23) u55 55),(R u98 Z2157 98),Z3200⟩,⟨Z556,(R u76 Z1436 76),Z2339,Z3542⟩,⟨Z711,(R u98 Z1736 98),Z2673,Z3789⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3979,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u18 Z986 18),(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z2989 u57 57)⟩,⟨⟨Z389,(R Z4121 u57 57),Z389,Z389⟩,Z1227,Z2206,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u76 Z614 76),Z1473,(R u63 Z2401 63),Z3587⟩,⟨Z749,Z1782,Z2707,Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4007,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1038 23),(R Z2063 u112 112),Z3085⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1293 18),(R u48 Z2235 48),Z3337⟩,⟨Z637,(R u96 Z1528 96),(R Z2539 u97 97),Z3649⟩,⟨(R u96 Z806 96),(R u98 Z1828 98),Z2762,Z3885⟩⟩,⟨⟨⟨Z283,(R Z4044 u91 91),Z283,Z283⟩,(R u18 Z1095 18),(R Z2112 u97 97),Z3123⟩,⟨⟨(R u76 Z497 76),(R Z4162 u57 57),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u82 Z1332 82),Z2300,Z3464⟩,⟨Z660,(R u96 Z1648 96),(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨(R u18 Z891 18),Z1888,Z2875,(R Z3915 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R Z1903 u97 97),(R Z2884 u55 55)⟩,⟨⟨(R Z298 u66 66),(R (R Z4049 u91 91) u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),(R u34 Z2122 34),(R u63 Z3139 63)⟩,⟨⟨Z525,(R Z4167 u126 126),Z525,Z525⟩,Z1355,Z2320,Z3491⟩,⟨Z667,(R u96 (R Z1655 u95 95) 96),(R Z2645 u119 119),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3964 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,Z941,(R u98 Z1949 98),Z2954⟩,⟨⟨Z353,Z4093,Z353,Z353⟩,(R u23 Z1186 23),Z2170,(R u63 Z3239 63)⟩,⟨(R u76 Z595 76),Z1447,(R u48 Z2345 48),Z3553⟩,⟨Z718,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,Z3803⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3986,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u82 Z1007 82),(R u48 Z2028 48),Z3007⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,Z1247,(R Z2217 u111 111),Z3317⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),(R u48 Z2456 48),Z3598⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1796 u97 97),(R Z2724 u55 55),Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4012 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1069,(R Z2089 u57 57),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z440 65),(R Z4151 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1306 18),Z2257,Z3384⟩,⟨Z647,(R Z1551 u126 126),(R u34 (R u18 Z2561 18) 34),Z3703⟩,⟨(R u96 (R u76 Z815 76) 96),(R u98 Z1839 98),Z2782,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u34 Z1916 34),Z2900⟩,⟨⟨(R u23 Z308 23),Z4057,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3185⟩,⟨Z531,(R Z1367 u59 59),(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),Z2653,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3971,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,(R u103 Z1988 103),(R Z2961 u125 125)⟩,⟨⟨Z373,(R Z4101 u126 126),Z373,Z373⟩,Z1198,(R Z2193 u59 59),(R u127 Z3249 127)⟩,⟨(R u76 Z604 76),Z1464,(R (R Z2376 u112 112) u126 126),Z3566⟩,⟨Z722,(R Z1768 u39 39),Z2694,Z3823⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3997,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1012 82),(R u103 Z2040 103),(R u127 Z3049 127)⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,Z1268,(R Z2222 u111 111),Z3323⟩,⟨Z624,(R (R Z1499 u95 95) u125 125),Z2488,Z3633⟩,⟨Z777,(R u34 Z1810 34),Z2745,Z3874⟩⟩,⟨⟨⟨Z261,(R Z4016 u126 126),Z261,Z261⟩,Z1076,Z2096,Z3114⟩,⟨⟨(R u65 Z447 65),(R Z4155 u57 57),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),(R u76 Z2269 76),Z3445⟩,⟨Z652,(R u63 (R u23 Z1571 23) 63),(R u98 (R u82 Z2587 82) 98),Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R Z2800 u126 126),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3955,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R Z2907 u119 119)⟩,⟨⟨Z328,Z4061,Z328,Z328⟩,(R u23 Z1132 23),(R u98 Z2151 98),Z3197⟩,⟨(R u76 Z545 76),(R (R Z1420 u12 12) u32 32),(R u48 Z2331 48),Z3536⟩,⟨Z702,(R u34 Z1723 34),Z2664,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R (R u103 Z2006 103) u111 111),Z2965⟩,⟨⟨Z382,Z4118,Z382,Z382⟩,Z1224,Z2200,(R u63 Z3266 63)⟩,⟨(R u76 Z611 76),Z1469,(R u63 (R u48 Z2392 48) 63),Z3578⟩,⟨Z735,(R u103 Z1779 103),Z2699,Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4004,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1027 23),(R u103 Z2047 103),(R u127 Z3061 127)⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1285 u91 91),(R u48 Z2228 48),Z3328⟩,⟨Z632,Z1510,Z2525,Z3641⟩,⟨(R u48 Z792 48),(R u34 Z1815 34),(R (R Z2752 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨Z277,(R Z4040 u91 91),Z277,Z277⟩,(R u18 Z1087 18),Z2103,Z3120⟩,⟨⟨Z459,(R Z4159 u57 57),Z459,Z459⟩,(R u82 Z1328 82),Z2285,Z3460⟩,⟨Z657,(R u96 Z1645 96),(R (R Z2615 u55 55) u59 59),Z3726⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1882 103),Z2859,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,(R u98 Z1942 98),Z2946⟩,⟨⟨(R u103 Z335 103),Z4081,(R u103 Z335 103),(R u103 Z335 103)⟩,(R (R u23 Z1154 23) u55 55),(R u98 Z2158 98),Z3201⟩,⟨(R Z564 u91 91),(R u96 (R u76 Z1437 76) 96),(R u48 Z2341 48),Z3543⟩,⟨Z714,(R u98 Z1737 98),Z2678,Z3791⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z3980 u126 126),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u82 Z997 82),Z2011,(R Z2990 u57 57)⟩,⟨⟨Z391,Z4122,Z391,Z391⟩,(R u96 Z1228 96),Z2210,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u76 Z615 76),Z1478,(R u48 Z2446 48),Z3589⟩,⟨Z750,(R u103 Z1789 103),Z2709,Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1048,Z2064,Z3086⟩,⟨⟨(R u1 Z424 1),(R Z4147 u57 57),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),(R u48 Z2240 48),Z3339⟩,⟨Z638,(R u96 Z1529 96),Z2541,Z3651⟩,⟨(R u76 Z808 76),(R u98 Z1829 98),Z2767,Z3886⟩⟩,⟨⟨⟨Z287,(R Z4045 u91 91),Z287,Z287⟩,(R u82 Z1103 82),(R Z2114 u97 97),(R u63 Z3126 63)⟩,⟨⟨(R u76 Z498 76),Z4163,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u82 Z1334 82),Z2302,Z3465⟩,⟨Z663,(R u96 Z1649 96),Z2623,Z3745⟩,⟨(R u18 Z893 18),(R u103 Z1892 103),Z2878,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
