import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 524346) (lf 90119) (lf 90119)) (lf 90068884532266470469812234) (lf 1761367) (lf 3244303)) (node (node (lf 25840603750411) (lf 131956025983066) (lf 25840603750411) (lf 25840603750411)) (lf 16443220149) (lf 121510733455517) (lf 3342667)) (node (lf 10330428900450345598996) (lf 1745101) (lf 132506789159081) (lf 3187075)) (node (lf 53330676293649) (lf 15906611405) (lf 68727597867123) (lf 136349911810076))) (node (node (node (lf 2617434119) (lf 14362001472) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 16711868617) (lf 3522847)) (node (node (lf 720655664502898824) (lf 16108003440) (lf 720655664502898824) (lf 720655664502898824)) (lf 66524816023577) (lf 9298167940976408625308) (lf 3473755)) (node (lf 50029859659795) (lf 127008023109831) (lf 129207784521898) (lf 9664225296)) (node (lf 434211) (lf 6510207049) (lf 9298262528114529304756) (lf 16107044894))) (node (node (node (lf 900812294652502150) (lf 15435874371) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 1558296054712647706) (lf 3522863)) (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 35738222026805) (lf 958565) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 1663051) (lf 139104396091597) (lf 10939990040)) (node (lf 56628003266567) (lf 50033483997203) (lf 16712114361) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 138552290541646) (lf 13624500363) (lf 13624500363)) (lf 133602810945683) (lf 68725718605909) (lf 3440961)) (node (lf 1237015) (lf 35738222010417) (lf 127558852591782) (lf 3375473)) (node (lf 18144022470681) (lf 129207314768011) (lf 1990771) (lf 138548666662936)) (node (lf 15637749927) (lf 1744981) (lf 139104060407996) (lf 16912769148)))) (node (node (node (node (lf 9518817198302440800262) (lf 14630469690) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 1540278906820018198) (lf 3375385)) (node (node (lf 43432789794823) (lf 15033213024) (lf 43432789794823) (lf 43432789794823)) (lf 12416606375) (lf 139103322218709) (lf 3490127)) (node (lf 10268893321) (lf 1630279) (lf 9150666052578913616040) (lf 3416479)) (node (lf 123705863905425) (lf 1695823) (lf 139104933028083) (lf 376862))) (node (node (node (lf 11208351879) (lf 1876032) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 15101239449) (lf 3260709)) (node (node (lf 792721505079361672) (lf 16644874360) (lf 792721505079361672) (lf 792721505079361672)) (lf 12416524441) (lf 15101296800) (lf 3318163)) (node (lf 50031738707987) (lf 963883583378350214) (lf 62129722712109) (lf 123154966773776)) (node (lf 1384611) (lf 7583948817) (lf 991319) (lf 376867))) (node (node (node (lf 2885804043) (lf 16643981379) (lf 2885804043) (lf 2885804043)) (lf 132503030833297) (lf 121510733373595) (lf 3326259)) (node (node (lf 14161240211) (lf 138554706460786) (lf 14161240211) (lf 14161240211)) (lf 33539064504349) (lf 2007269) (lf 3342697)) (node (lf 6936696433977169445004) (lf 99739700883462732043010058) (lf 8855504637150434525356) (lf 10201096216)) (node (lf 127004935774343) (lf 133605092925651) (lf 68726792364093) (lf 1876131))) (node (node (node (lf 86321394720907) (lf 15369683030) (lf 86321394720907) (lf 86321394720907)) (lf 3825639475) (lf 68725718605853) (lf 3547567)) (node (lf 47830836371475) (lf 1441187618644951072) (lf 62129454243881) (lf 3539313)) (node (lf 18144022437905) (lf 1053962173398212746) (lf 7718330419) (lf 10469457948)) (node (lf 12416524425) (lf 6241820693) (lf 3195139) (lf 13825065006)))) (node (node (node (node (lf 1204363) (lf 15435874362) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 118211661586583) (lf 3277083)) (node (node (lf 113809185431691) (lf 131956428636256) (lf 113809185431691) (lf 113809185431691)) (lf 12013854871) (lf 139103322218653) (lf 3277139)) (node (lf 6789122479188201341064) (lf 56630151012359) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 319523) (lf 113813078204559) (lf 139104664576181) (lf 13825064990))) (node (node (node (lf 13356032135) (lf 16241279040) (lf 13356032135) (lf 13356032135)) (lf 1360113478899384334) (lf 16711950489) (lf 3211559)) (node (node (lf 3422740499) (lf 131956831289446) (lf 3422740499) (lf 3422740499)) (lf 136901614182553) (lf 133606435250403) (lf 3473761)) (node (lf 120407060603019) (lf 598087) (lf 110016824868412175078228012) (lf 128652524994576)) (node (lf 1482921) (lf 7584096329) (lf 1684412238985478230) (lf 524323))) (node (node (node (lf 9597722763) (lf 123159127523406) (lf 9597722763) (lf 9597722763)) (lf 131953275011216) (lf 120960977617050) (lf 3473723)) (node (lf 29139004497941) (lf 68723839311925) (lf 6913024039) (lf 3457387)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 7584194665) (lf 123155503644696)) (node (lf 3288670247) (lf 133605361377491) (lf 1711436585126035516) (lf 15704809578))) (node (node (node (lf 112710479126669) (lf 133055269191766) (lf 112710479126669) (lf 112710479126669)) (lf 7852204085) (lf 53332555702301) (lf 3293509)) (node (lf 118207768879251) (lf 811075) (lf 108807751456828358694338600) (lf 3162487)) (node (lf 53328528793617) (lf 7315497035) (lf 134706483716275) (lf 117658213859356)) (node (lf 1400875) (lf 16443416787) (lf 3326211) (lf 827438)))) (node (node (node (node (lf 1105927) (lf 16643981370) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 14430150809) (lf 3408159)) (node (node (lf 1187857) (lf 15435874405) (lf 1187857) (lf 1187857)) (lf 35737953542169) (lf 8265136760400524181660) (lf 3473751)) (node (lf 50029859676187) (lf 127007486189767) (lf 130307900137643) (lf 10939924496)) (node (lf 1368227) (lf 13893157006) (lf 136905641074869) (lf 827422))) (node (node (node (lf 84122371432583) (lf 14362001475) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622121) (lf 1117010369560772760) (lf 3359023)) (node (node (lf 5570453523) (lf 131957099724906) (lf 5570453523) (lf 5570453523)) (lf 1414163272303001626) (lf 1876069) (lf 3162467)) (node (lf 119857170497674) (lf 13490512009) (lf 132507057873069) (lf 138548129792016)) (node (lf 1876149) (lf 1728595) (lf 8121032761) (lf 13825761358))) (node (node (node (lf 11476787339) (lf 128656685744206) (lf 11476787339) (lf 11476787339)) (lf 63225878437907) (lf 53332555817045) (lf 3309885)) (node (lf 99516339658901) (lf 139100905971869) (lf 128108608413863) (lf 3260781)) (node (lf 1288047087694594062) (lf 129206375243915) (lf 132506990739632) (lf 128653061865496)) (node (lf 3288670217) (lf 981902380739747986) (lf 139104127525053) (lf 16241680498))) (node (node (node (lf 1171471) (lf 14630559834) (lf 1171471) (lf 1171471)) (lf 16443154611) (lf 123709890977997) (lf 3162443)) (node (lf 14429642899) (lf 11953940565911115726914) (lf 136904835915977) (lf 3309943)) (node (lf 35736342732817) (lf 7315496973) (lf 134156727894194) (lf 126454307012636)) (node (lf 58827831894059) (lf 1745045) (lf 3547567) (lf 16107044910))))) (node (node (node (node (node (lf 155655) (lf 548922) (lf 155655) (lf 155655)) (lf 129204227498123) (lf 5839151175) (lf 3457297)) (node (node (lf 43432789794827) (lf 133055537627226) (lf 43432789794827) (lf 43432789794827)) (lf 16443154581) (lf 139103053766861) (lf 3359055)) (node (lf 10330428900450345598984) (lf 1876173) (lf 136904835670185) (lf 3219847)) (node (lf 88521223381137) (lf 14832738445) (lf 68727597867093) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 14630469696) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 14430052505) (lf 3178789)) (node (node (lf 792713258540826760) (lf 16241279077) (lf 792713258540826760) (lf 792713258540826760)) (lf 11511308765289616048152) (lf 1843297) (lf 3490139)) (node (lf 32437673615371) (lf 118211393151111) (lf 1941613) (lf 113259361976336)) (node (lf 368681) (lf 7583948873) (lf 9298276040562678857908) (lf 16241279006))) (node (node (node (lf 900812294652559497) (lf 15704342595) (lf 900812294652559497) (lf 900812294652559497)) (lf 62126769446957) (lf 1558296054712582170) (lf 3162419)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 35738222026797) (lf 1876195) (lf 3178857)) (node (lf 85837127663781805736280076) (lf 58829979639883) (lf 139104396091565) (lf 10200924184)) (node (lf 10847144904496058220550) (lf 50033618214931) (lf 16712016057) (lf 15033172003))) (node (node (node (lf 7453250302387237781643) (lf 119861129461846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16308920467) (lf 51133398294557) (lf 3473729)) (node (lf 17044108140563) (lf 1441187618913452080) (lf 127008761233574) (lf 3457393)) (node (lf 18144022470673) (lf 981897982156300426) (lf 7852679219) (lf 10469228572)) (node (lf 12416589993) (lf 6241820755) (lf 1139544861982818492) (lf 475182)))) (node (node (node (node (lf 1138823) (lf 15033172026) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 14430134471) (lf 3424537)) (node (node (lf 43433863536647) (lf 15369764960) (lf 43433863536647) (lf 43433863536647)) (lf 1515687) (lf 123709890928797) (lf 3539279)) (node (lf 10268876937) (lf 47834058006599) (lf 1925227) (lf 3473789)) (node (lf 88521156264080) (lf 5302214727) (lf 136905641320661) (lf 475166))) (node (node (node (lf 13355835527) (lf 15435874368) (lf 13355835527) (lf 13355835527)) (lf 26941189349391) (lf 16711852185) (lf 3309861)) (node (node (lf 1204243) (lf 16912449637) (lf 1204243) (lf 1204243)) (lf 16711622825) (lf 1859683) (lf 3375457)) (node (lf 50031738707979) (lf 1035941177416278150) (lf 68726792478765) (lf 9664503824)) (node (lf 1417379) (lf 7584096333) (lf 942183) (lf 1335342))) (node (node (node (lf 5033287691) (lf 16912449603) (lf 5033287691) (lf 5033287691)) (lf 132503030800529) (lf 120410684874907) (lf 3211577)) (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 68723570860085) (lf 1892455) (lf 3359083)) (node (lf 8117288054694580748428) (lf 99740291179273090748661770) (lf 9298226494919463764140) (lf 113259898847256)) (node (lf 15503515783) (lf 118211795902611) (lf 1711436585663037532) (lf 15435874339))) (node (node (node (lf 112709673787531) (lf 126458199326806) (lf 112709673787531) (lf 112709673787531)) (lf 4094074931) (lf 68725987057749) (lf 3178821)) (node (lf 47830836371463) (lf 581699) (lf 66528037642313) (lf 3277173)) (node (lf 35736342749209) (lf 1679437) (lf 7718199347) (lf 10469507100)) (node (lf 15637881001) (lf 7852433429) (lf 3227907) (lf 14362001454)))) (node (node (node (node (lf 1335435) (lf 15704342586) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 118211594469526) (lf 3375389)) (node (node (lf 113809185431687) (lf 133055940280416) (lf 113809185431687) (lf 113809185431687)) (lf 1368215) (lf 139103053717661) (lf 3342675)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 352291) (lf 13893189830) (lf 134706483601589) (lf 14362001438))) (node (node (node (lf 7305658333200028598407) (lf 16643981376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360112928808026126) (lf 16711753881) (lf 3309863)) (node (node (lf 5570224147) (lf 133056342933606) (lf 5570224147) (lf 5570224147)) (lf 1116994424494424216) (lf 1053968771944571042) (lf 3490145)) (node (lf 85772310036618) (lf 860233) (lf 110016824881924623227781164) (lf 131951059927056)) (node (lf 1876137) (lf 6510157841) (lf 2039929) (lf 1335360))) (node (node (node (lf 11476770955) (lf 13825253454) (lf 11476770955) (lf 11476770955)) (lf 131953274978448) (lf 120960977551514) (lf 3506491)) (node (lf 46731190542357) (lf 68723839311917) (lf 6912794663) (lf 3506539)) (node (lf 8117414157133615890572) (lf 113813212455051) (lf 1657386792527921200) (lf 10201374744)) (node (lf 3825541159) (lf 120410953375891) (lf 139104664527069) (lf 16107044899))) (node (node (node (lf 112711552868493) (lf 136353804124246) (lf 112711552868493) (lf 112711552868493)) (lf 4094074901) (lf 68725987057693) (lf 3342661)) (node (lf 10268893319) (lf 598083) (lf 136905372803303) (lf 3211639)) (node (lf 53330676293663) (lf 761933) (lf 134706483585203) (lf 119857237147676)) (node (lf 32438747504683) (lf 14295916693) (lf 3350935) (lf 1876014)))) (node (node (node (node (lf 1006706695) (lf 16912449594) (lf 1006706695) (lf 1006706695)) (lf 11611234445) (lf 15101255881) (lf 3440927)) (node (node (lf 82208726765350394861289480) (lf 15436914790) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 66524816023605) (lf 9298167940976811344028) (lf 3539287)) (node (lf 32437539397651) (lf 113812943986823) (lf 129758144512202) (lf 9664053264)) (node (lf 1400995) (lf 113813011087502) (lf 139104664330421) (lf 1875998))) (node (node (node (lf 92919001325703) (lf 14630469699) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688745) (lf 1117015867118911640) (lf 3408175)) (node (node (lf 10134659219) (lf 133056611369066) (lf 10134659219) (lf 10134659219)) (lf 1414163272302936090) (lf 827491) (lf 3195235)) (node (lf 1286173) (lf 1908937) (lf 139104127639757) (lf 85772107743256)) (node (lf 1026919682631073954) (lf 50033618231379) (lf 1693419988130267192) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 131955220676686) (lf 13624270987) (lf 13624270987)) (lf 11289920812058490978322) (lf 53332555817037) (lf 3350935)) (node (lf 117108525703317) (lf 139100905906333) (lf 127008828350631) (lf 3309933)) (node (lf 1288047087694561294) (lf 129207314800843) (lf 16175169712) (lf 131951596797976)) (node (lf 7046897705) (lf 1089988771796639890) (lf 139104597410012) (lf 16643981347))) (node (node (node (lf 25840603766799) (lf 15369715802) (lf 25840603766799) (lf 25840603766799)) (lf 12685090997) (lf 139103322218715) (lf 3195211)) (node (lf 14429642887) (lf 1679561) (lf 136904835915945) (lf 3342711)) (node (lf 53330676293661) (lf 14832738507) (lf 134156727763122) (lf 128653330300956)) (node (lf 58827831861259) (lf 16443482325) (lf 3383707) (lf 16241279022))))) (node (node (node (node (node (lf 548871) (lf 13825065018) (lf 548871) (lf 548871)) (lf 94569476931722) (lf 5839151127) (lf 3211543)) (node (node (lf 43433863536651) (lf 136354072559706) (lf 43433863536651) (lf 43433863536651)) (lf 9002857885867424759956) (lf 121510733389981) (lf 3408207)) (node (lf 10268893333) (lf 1876181) (lf 8855486620552901755048) (lf 3375485)) (node (lf 123705863938201) (lf 15906480269) (lf 68727597867061) (lf 286750))) (node (node (node (lf 13355786375) (lf 15033172032) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 16711868569) (lf 3195173)) (node (node (lf 792721505079378060) (lf 16242221170) (lf 792721505079378060) (lf 792721505079378060)) (lf 12416622745) (lf 6510321697) (lf 3539291)) (node (lf 50029859659787) (lf 127007486173319) (lf 68727060930667) (lf 117657408552976)) (node (lf 434217) (lf 7584096335) (lf 991347) (lf 16643981342))) (node (node (node (lf 1138699) (lf 16107044931) (lf 1138699) (lf 1138699)) (lf 62126769446953) (lf 1558295504352788506) (lf 3195187)) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (lf 35738222026781) (lf 1908965) (lf 3211625)) (node (lf 103914654638235) (lf 58829174300683) (lf 132507057627309) (lf 10201022488)) (node (lf 11342766215) (lf 102158438002440724053245970) (lf 136905574121656) (lf 15033720928))) (node (node (node (lf 9887797121270329483274) (lf 123159664394326) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1089970077883973778) (lf 68725718605901) (lf 3506497)) (node (lf 17044108140551) (lf 1441187618913452064) (lf 1908841) (lf 3482023)) (node (lf 35736342749213) (lf 1053955576194228362) (lf 64329148424243) (lf 10940022812)) (node (lf 11879653513) (lf 7852433491) (lf 3162371) (lf 524334)))) (node (node (node (node (lf 1204359) (lf 827450) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 14430134423) (lf 3522841)) (node (node (lf 43433863667727) (lf 126458870415456) (lf 43433863667727) (lf 43433863667727)) (lf 1466535) (lf 139103322218701) (lf 3293521)) (node (lf 12416458905) (lf 43435608825863) (lf 59930564976683) (lf 3539325)) (node (lf 123156108116120) (lf 5302214671) (lf 136905641320629) (lf 524318))) (node (node (node (lf 11208417415) (lf 15704342592) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417126) (lf 16711950537) (lf 3326245)) (node (node (lf 1812111379) (lf 16913309820) (lf 1812111379) (lf 1812111379)) (lf 16711622809) (lf 63229100089443) (lf 3408225)) (node (lf 85232590957988797898440714) (lf 1035945575462789254) (lf 68727060930605) (lf 15369109520)) (node (lf 1482915) (lf 6510190609) (lf 942167) (lf 475171))) (node (node (node (lf 2885902347) (lf 117661569302606) (lf 2885902347) (lf 2885902347)) (lf 97318323159184) (lf 120960977617098) (lf 3359035)) (node (lf 7748434236364146507923) (lf 68723570860077) (lf 7047274535) (lf 3391851)) (node (lf 8117414157133615939732) (lf 99740291233316286277107722) (lf 9298240007367613317292) (lf 117657945423896)) (node (lf 1035920284480454790) (lf 133605361361107) (lf 1711436585663037500) (lf 15436374118))) (node (node (node (lf 112710479093899) (lf 128657222615126) (lf 112710479093899) (lf 112710479093899)) (lf 7852171315) (lf 53332555767837) (lf 3195205)) (node (lf 10256777027746147745798) (lf 614467) (lf 66528037642281) (lf 3309941)) (node (lf 53328528793625) (lf 630859) (lf 63228563054643) (lf 10469531676)) (node (lf 15637749897) (lf 1745107) (lf 3260675) (lf 14630469678)))) (node (node (node (node (lf 1335443) (lf 16107044922) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 15101255893) (lf 3391773)) (node (node (lf 79174434898054) (lf 136354475212896) (lf 79174434898054) (lf 79174434898054)) (lf 101167016493206) (lf 139103053652125) (lf 3359063)) (node (lf 17044376608779) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 9663922192)) (node (lf 417827) (lf 113813011087502) (lf 139104933028053) (lf 14630469662))) (node (node (node (lf 13745036271623) (lf 16912449600) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 1117015867253227720) (lf 3162411)) (node (node (lf 3422773267) (lf 136354877866086) (lf 3422773267) (lf 3422773267)) (lf 33539064422427) (lf 1089997568963535010) (lf 3514795)) (node (lf 119857237680274) (lf 1646791) (lf 139104396091627) (lf 133050571571216)) (node (lf 1482925) (lf 7584096273) (lf 8121131113) (lf 1335363))) (node (node (node (lf 13624254603) (lf 15369617486) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 120410617757850) (lf 3522875)) (node (lf 86321931657363) (lf 68723839311901) (lf 128108608643271) (lf 3539307)) (node (lf 17044242358287) (lf 129207314784459) (lf 16175169768) (lf 15369175064)) (node (lf 7046766631) (lf 133605092909203) (lf 139104664527037) (lf 16107462768))) (node (node (node (lf 112711552966797) (lf 138552827412566) (lf 112711552966797) (lf 112711552966797)) (lf 7852171285) (lf 105180088500219139439820828) (lf 3293511)) (node (lf 118207768879239) (lf 630851) (lf 132506789404873) (lf 3252619)) (node (lf 35736342732825) (lf 893005) (lf 133605898215603) (lf 123155772080156)) (node (lf 58827831877675) (lf 1810645) (lf 3482023) (lf 15435874350)))) (node (node (node (node (lf 1543626759) (lf 548928) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 16711950551) (lf 3473695)) (node (node (lf 97317584773263) (lf 15705350250) (lf 97317584773263) (lf 97317584773263)) (lf 35737953443865) (lf 9298167940976811278492) (lf 3359067)) (node (lf 50031738724379) (lf 127008023060679) (lf 129758144512170) (lf 9664151568)) (node (lf 1466531) (lf 6510207053) (lf 9298276040563618513076) (lf 15435874334))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 1794139) (lf 3457327)) (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 1414162721943142426) (lf 860261) (lf 3260771)) (node (lf 51131384569883) (lf 1646729) (lf 139104127639725) (lf 10200793112)) (node (lf 1368103) (lf 47834460741651) (lf 16712114409) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 133054732320846) (lf 11476885643) (lf 11476885643)) (lf 12148170899) (lf 68725987057755) (lf 3375425)) (node (lf 954862087250813074) (lf 103915929829532) (lf 127558852821190) (lf 3342701)) (node (lf 1288046537603203086) (lf 120410416439435) (lf 16175136944) (lf 133051108442136)) (node (lf 11879653543) (lf 1089990970819895442) (lf 139104597409980) (lf 16644333688))) (node (node (node (lf 43432789811215) (lf 126458467762266) (lf 43432789811215) (lf 43432789811215)) (lf 12416622741) (lf 123709890977949) (lf 3244363)) (node (lf 963853893275631750) (lf 1745097) (lf 136905372803273) (lf 3424633)) (node (lf 35736342700049) (lf 15906480331) (lf 133605831098546) (lf 131951865233436)) (node (lf 90067113590792198824411146) (lf 14832803989) (lf 3293453) (lf 16643981358))))) (node (node (node (node (node (lf 155659) (lf 14362001466) (lf 155659) (lf 155659)) (lf 1417261) (lf 5839052823) (lf 3277079)) (node (node (lf 25840603750407) (lf 138553095848026) (lf 25840603750407) (lf 25840603750407)) (lf 1515699) (lf 139103053766813) (lf 3457359)) (node (lf 10805780631) (lf 125358554317000) (lf 9150634525732254580904) (lf 3391869)) (node (lf 123705863938193) (lf 1062970472097464460) (lf 112434528969722038816768052) (lf 1335326))) (node (node (node (lf 10134610055) (lf 827456) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 16711950549) (lf 3227941)) (node (node (lf 792721505079378056) (lf 16643981413) (lf 792721505079378056) (lf 792721505079378056)) (lf 16711622837) (lf 193520556802080) (lf 3244381)) (node (lf 50031738740763) (lf 127008023044231) (lf 62129722712141) (lf 119856431841296)) (node (lf 10773348927599370633250) (lf 6510206993) (lf 991335) (lf 16912449566))) (node (node (node (lf 1812062219) (lf 16241279043) (lf 1812062219) (lf 1812062219)) (lf 62126769446929) (lf 121510733439179) (lf 3309875)) (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 68723839311931) (lf 1941733) (lf 3309929)) (node (lf 103914654638221) (lf 58829979607051) (lf 139104127393965) (lf 10201071640)) (node (lf 15503532199) (lf 120410953392339) (lf 2072701) (lf 1335397))) (node (node (node (lf 9887797121271134789642) (lf 14362124374) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1482805) (lf 51133398229021) (lf 3522881)) (node (lf 47830836387863) (lf 1441187618913386528) (lf 66528037642343) (lf 3506545)) (node (lf 53328528793629) (lf 1053962173263995018) (lf 7718330451) (lf 10469359644)) (node (lf 15637815465) (lf 7852499029) (lf 3187075) (lf 548910)))) (node (node (node (node (lf 1335431) (lf 1876026) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 14430036119) (lf 3244315)) (node (node (lf 81605370651179753903570950) (lf 128657893703776) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1466519) (lf 123709890863261) (lf 3162451)) (node (lf 12416393353) (lf 47834057990151) (lf 1630362445917470794) (lf 3383707)) (node (lf 123156108083344) (lf 1504245711217672206) (lf 139104664576213) (lf 548894))) (node (node (node (lf 13355901063) (lf 16107044928) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417102) (lf 15101141145) (lf 3162407)) (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (lf 136901614280857) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 120407060603027) (lf 1646665) (lf 110016382146554406048989228) (lf 126453501706256)) (node (lf 1417385) (lf 7583932433) (lf 843863) (lf 1335354))) (node (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (lf 131953275011240) (lf 990912328639266970) (lf 3391803)) (node (lf 15944596496403) (lf 68723570860061) (lf 6913024071) (lf 3441003)) (node (lf 8117414157133615939724) (lf 120410416455883) (lf 1974385) (lf 119856968712216)) (node (lf 1384489) (lf 133604958691475) (lf 1711436585662906428) (lf 15704342563))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 4094107701) (lf 68725987057741) (lf 3227973)) (node (lf 10268893331) (lf 680003) (lf 108807456308923179341512744) (lf 3342709)) (node (lf 35736342749201) (lf 6241755211) (lf 134706483716307) (lf 113260167282716)) (node (lf 8560118009301034123400) (lf 14832804051) (lf 3293443) (lf 15033172014)))) (node (node (node (node (lf 89070240874630) (lf 16241279034) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 16711868629) (lf 3359007)) (node (node (lf 113259295359110) (lf 138553498501216) (lf 113259295359110) (lf 113259295359110)) (lf 1515577) (lf 9298167940976811344076) (lf 3424599)) (node (lf 32437673631771) (lf 118211393167559) (lf 130307900334283) (lf 9663963152)) (node (lf 811043) (lf 13893189774) (lf 139104933028021) (lf 15033171998))) (node (node (node (lf 40134926082057) (lf 13825065027) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622125) (lf 1008923978503880856) (lf 3244331)) (node (node (lf 5570256915) (lf 138553901154406) (lf 5570256915) (lf 5570256915)) (lf 1414163272303001642) (lf 1089999767986790562) (lf 3539297)) (node (lf 119857237680266) (lf 15638012103) (lf 132507057873101) (lf 136349106503696)) (node (lf 1876141) (lf 12396644405983100600336) (lf 8121131065) (lf 13825064995))) (node (node (node (lf 10403045515) (lf 126457662455886) (lf 10403045515) (lf 10403045515)) (lf 63225878454323) (lf 1810525) (lf 3277117)) (node (lf 99516339626131) (lf 95509714816837451367415836) (lf 128108608643239) (lf 3244397)) (node (lf 1288047087694594070) (lf 120410282221707) (lf 132506990739632) (lf 126454038577176)) (node (lf 3825606697) (lf 133605361344659) (lf 139104664395965) (lf 16241279011))) (node (node (node (lf 918828891648401546) (lf 123159932829786) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685058227) (lf 123709890978005) (lf 3342663)) (node (lf 14429659287) (lf 696387) (lf 132506789404841) (lf 3277175)) (node (lf 53328528777241) (lf 7315628109) (lf 134156727894226) (lf 15369207836)) (node (lf 32438747488267) (lf 2007253) (lf 3514795) (lf 15704342574)))) (node (node (node (node (lf 2617368583) (lf 13825065024) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 15101255833) (lf 3490079)) (node (node (lf 6493974569610265067656) (lf 16107044965) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 66524816023593) (lf 9298154428528259072156) (lf 3391835)) (node (lf 32437673615379) (lf 127007083520135) (lf 129758144315562) (lf 9664200720)) (node (lf 1859747) (lf 7583948877) (lf 9150688575524852891828) (lf 15704342558))) (node (node (node (lf 110511187435657) (lf 1876035) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 1558296054712647754) (lf 3506479)) (node (node (lf 14161191059) (lf 138554169589866) (lf 14161191059) (lf 14161191059)) (lf 1548349) (lf 893029) (lf 3309923)) (node (lf 85835946946058649289785356) (lf 15638012041) (lf 130307900154029) (lf 10200834072)) (node (lf 56628003282983) (lf 63228026200147) (lf 136905641238713) (lf 14630469667))) (node (node (node (lf 13624369291) (lf 136353267253326) (lf 13624369291) (lf 13624369291)) (lf 16308936883) (lf 53332555816989) (lf 3408193)) (node (lf 954862087519273109) (lf 138551150149804) (lf 127558852821158) (lf 3285391)) (node (lf 1318945) (lf 129206509461643) (lf 132506990739632) (lf 136349643374616)) (node (lf 11342766217) (lf 1089990970954113170) (lf 139104597278908) (lf 16912449571))) (node (node (node (lf 43433863553039) (lf 128657491050586) (lf 43433863553039) (lf 43433863553039)) (lf 16443187381) (lf 139103053766869) (lf 3293515)) (node (lf 1253401) (lf 1876169) (lf 136905372803241) (lf 3449251)) (node (lf 53330676293657) (lf 13758980237) (lf 2007157) (lf 133051376877596)) (node (lf 90068884478223274941366282) (lf 16443416725) (lf 3211535) (lf 16912449582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f92466c4bf0a61 0x1c7a467c241048e 0x2346467871b047e 0x2254469c3a510bd) (w 0x185a46bc8c311ab 0x236e32e88d98e1e 0x197246ec059072d 0x236c17348df8e1e)) (q (w 0x238e093815691c3 0x22143d2881902e6 0x239e02c809491cb 0xba4333c5f90ccd) (w 0xba42fb866491d3 0x1bfc37e48eb8c3e 0xe62476c6610dfb 0x49c40548ef804e))) (q (q (w 0x23ce25884dc91e3 0x18e247ac423060d 0x49c40848f78e1e 0x236435548f990fa) (w 0x23f603c839691f7 0x1aac326c70f0c99 0x22c41da872e91ff 0x1e841da87149203)) (q (w 0x19c4354862a9207 0x18e2482c2f9034e 0xd6c226463991be 0x24262088392920f) (w 0x1422485c3210725 0x1c3c370490d83c2 0x244602d8398921f 0x114c489c057072d)))) (q (q (q (w 0xd441cb491586ba 0x18862fc8620922f 0x1b5a48cc0930731 0x14c4313891b8dea) (w 0x14c448d866e923b 0xed439b453185f2 0x146a48fc8951237 0x23dc37049218ade)) (q (w 0x249601483989247 0x1df2493c23f05d1 0x1872494c88108be 0x1df2495c63d0dca) (w 0xc241cc492d858a 0xb941628772925f 0x24ce1da871e9263 0x24d62d385a910d5))) (q (q (w 0x24d445a85af10e5 0x24e60938158926f 0x16a43f5493b82e6 0x71c458493d8ffa) (w 0x250602b8452927f 0x1e2c4a1c1f9045d 0x5bc39449458f12 0x12c443e494782e6)) (q (w 0x25262d285a71106 0x96c31187010c85 0xb1c1714643834e 0x9fe13f85a29297) (w 0x13b611d84ed0aa5 0x19724a6c92b02b1 0xb9415b894f8c9a 0x15524a8c173058e))))) (q (q (q (q (w 0x1bd433749538a6a 0x11d623a82f90d4e 0x56a353c5890af5 0x1ab24aac2e711b6) (w 0x5a4abc7070e12 0x17ec38249598f7a 0x2576154811092b7 0x1994359c6b50d65)) (q (w 0x1a1e372868692bf 0x185a344c6b50d11 0x1c2432f461792b6 0x4c400b495b8e0e) (w 0x1c3c34e4961825e 0x194a4b2c6ab12c7 0x1c2432749678bee 0x1a8a4b5c61912d3))) (q (q (w 0x2584404496792ce 0x1f0400b49618f5e 0x25b64b187048f83 0x5a4b7c7e1002d) (w 0x1f1400b47b38f66 0x1ebe3d780168f8b 0x10a4183848d0951 0x12241834971885e)) (q (w 0xd3c2294973891a 0x106447a49758906 0x25de23d84a891eb 0x8c431ec5f50c79) (w 0xb742ee49798cc6 0x6dc0dc84c70992 0x4dc008813492f7 0xc1c3e48016826b)))) (q (q (q (w 0x1f2612a82b8826f 0x25f626384c90bb5 0x1a5234bc6ff0d2d 0x16a446546958e1e) (w 0x17e4320497f90ea 0x260624183068c83 0x187a4c1c7090e0d 0x1c0c31245f78bee)) (q (w 0x225230fc1a70c96 0x6ea4c2c8650b52 0xbe23dec8690f7a 0x13242ee49878cd6) (w 0x1f840dd4989898e 0x16a440c47e1915a 0x16a43d2498b900e 0x17cc316498d8f26))) (q (q (w 0x13242bc45f3834e 0x257c173462d8986 0x26462a08554931f 0x264e41985a51061) (w 0x265641085ad1061 0x15e248ec91d034d 0x12c428e49978b12 0x266e4bc82e69333)) (q (w 0x1aac341c70f0d05 0x267e384869e933b 0x268645b84f31189 0x18724d1c3210731) (w 0x13cc43549a58d0e 0x15042ad49a790de 0x26ae27b84e09353 0xe641c9805b0129)))))) (q (q (q (q (q (w 0xe4c1bd8306935b 0xd4c1cb49af8952 0x26ce1ae844c9363 0x26d616382c50f05) (w 0x26de40882c50ef1 0x26e63bf82c5102d 0x26ee3b382d50ffd 0xa8a4dec8eb02b5)) (q (w 0x5a30fc8a70c3e 0x1ee400b49bf8f56 0x130c26485768f73 0x8c4495815a9383) (w 0x7360cc81cc9387 0x27160ee81e10ab9 0x271e2d785ab10e1 0x20443ce81170ef1))) (q (q (w 0x131426485c49393 0x273619d855c9397 0x12da4e7c5f50dc5 0x21da4e8c05f0a3e) (w 0x274e3ba889708d2 0x275610c82270a3d 0xe62387c70f0d95 0x7e415d49d7864a)) (q (w 0x8f417449d9859e 0x27764bc82e893b7 0x1b2a491c9230aa5 0x243e2888553121e) (w 0x155a4efc5230ab5 0xc8c1cc49e18a46 0xb9446f86ca93c7 0x237e0f1824c8d97)))) (q (q (q (w 0x1c124f2c95b05c9 0x131c2a549e78e1e 0x27ae017839893d3 0x188c4f6c7010bc9) (w 0x156a4f7c1a70012 0x7e411949f1846a 0x27d6291855493e7 0xb9a4fbc65d05cd)) (q (w 0xb1c4fcc22f0c72 0x179c2f2800893f7 0x179e1ae83968bcb 0x18ea4fec94f05cd) (w 0x193e32789ff8e12 0xaea500c94f05c9 0x7e43fe494f929e 0x17e432a4a039032))) (q (q (w 0x195629185d08bf3 0x12d60cf84c30969 0x1482502c64d0e09 0xe5a503c05d00be) (w 0x16c2904a0986b6 0xed442d4a0b80b2 0x283e29a851c941b 0x17d637185f50cc5)) (q (w 0x2132371c5350bb5 0x11fc4c04a11872e 0x8ba509c44d1303 0xc5c1c94a159246) (w 0x286637286d0942f 0xa042ed4a1b8ca2 0x7e42894a1d8bc2 0x286e50d82ba943f))))) (q (q (q (q (w 0x1c243664a218a26 0x289618c83989447 0x1552513c5230bc1 0x27fc3664a2989ea) (w 0x27fe11a855c8d9b 0x1a3a515c3fb0bc1 0x19e2347c66b0e02 0xd2433586798e02)) (q (w 0xd6c22a4a2d85f2 0x28c62ca85de945f 0x28ce19c833703dd 0x28d63fc823d0e65) (w 0x234451a4a37847e 0x28e629285d0946b 0x104c18b8415060d 0x28f61f683069477))) (q (q (w 0x8c251fc3d108a9 0x11e422949239246 0x290e23c83069483 0x1daa522c4790899) (w 0xc42094a47859e 0xfd41834a49805a 0x156c0f385069497 0x106c1834a4d8aaa)) (q (w 0x87c16e4a4f882a 0x294e191841294a3 0x295618383f508a1 0xc1a52bc42d060d) (w 0x6bc1594a59866a 0x296e1bd84508567 0xc1a52ec1f91001 0x11dc5214a5f87de)))) (q (q (q (w 0x94c0d782509487 0x94e1a7839484a3 0x5a530c0270729 0x1c142e847418e82) (w 0x27b433545fb8bf6 0x5a335c2f90012 0xc0421c41a98352 0x13942e249ed85f6)) (q (w 0x299611a855e94c7 0x1dc2533c3f70bb5 0x12ca534c863023a 0xcd419444b38986) (w 0x263e4c784a694d7 0x126e24d83010939 0x114424ec3fb0aed 0xd6c1c94a6d879a))) (q (q (w 0x29c623d85de94df 0x1522539c3350825 0x15dc1be82270a2e 0x129a53ac5df0bb6) (w 0x29e60ab8a7791f6 0x28fc226811308ae 0x296c22a4a7b87a2 0x29f6063813294b7)) (q (w 0x186253fc0e702ad 0x25ac0ac4a818e12 0x2a0e163816f0572 0xaea542c4b10aed) (w 0x45c53f8a8792d6 0x113402f83649513 0xb541724a8b88a2 0x152e1c0854a951b))))))) (q (q (q (q (q (q (w 0x17ee21f85fb0d39 0x10234ec5250a1d 0x1572547c0250672 0x2a0434f4a9189e6) (w 0xf0c1dd866a8d3f 0x10bc21483068777 0x295e2138a568853 0x2a061a181190885)) (q (w 0x15742aa82230a95 0x1b4437286a08a97 0x2a4e08b81568da3 0x16fe2df828b09bd) (w 0x2a5618383c706c5 0x2a405280230081 0x2a5e19084128047 0x26b254cc45d0885))) (q (q (w 0x244a54dc3990052 0x2594253491380be 0x1a0254fc441153b 0x241a585f10cb6) (w 0x2a8e29d851a9543 0xed438d4aa586a2 0x2aa61e887ec954f 0x1c6a555c3a50fdd)) (q (w 0xe943fc4aad874e 0x2ac627b84de955f 0x1a40504ab3838e 0x2ade0ee81cc956b) (w 0xbe255cc6ad094d 0x72455846738ce6 0x1fd20e4c1bb0a9a 0x2aee3fe8ab18b4e)))) (q (q (q (w 0x2aea55ec0f70e85 0x256c2e84abf882e 0x2b0e04883969583 0x1f94562c2c70fc5) (w 0x2b262d387fc958f 0x1faa565c5af0fe9 0x1fd455f8acd8b5e 0x23ee47d8156957f)) (q (w 0x1adc567c6671519 0x2b4e1d287e895a3 0x2b561cb802b0725 0x2986529832314c1) (w 0x1faa56bc2cf0571 0x57c2544ad99596 0x2b761fb857695b7 0x2afe55f8adf8962))) (q (q (w 0x2b861c98ad50659 0x2a9e00b8091154d 0x2b4c3d5839715aa 0x1f92571c7f904c6) (w 0x129c572c78902e6 0x1c1c38486ad15cf 0x2b8c2bd857f0b96 0x117429b837d0a46)) (q (w 0x2afc183853b0ffe 0x16410247078fe6 0x2ba620e8acc95c7 0x1fbc575c7f51592) (w 0x11343f647078e0e 0xc1c1c0837d0e0e 0x137a383c7f3157e 0x168c576c4fb038e))))) (q (q (q (q (w 0x15dc2be82790376 0x14ec29f87070962 0x1fcc3d58abf060e 0x2b841ea8aa68e0f) (w 0x1c1c3d5839715aa 0x2a9e3fc87ef15a6 0x2afe18383c91599 0x1c1c3f98aa70a6e)) (q (w 0xdf455f4aa78fea 0x1fd438387f3154e 0x1c6a553c7f515d2 0x2a9c5644abf8752) (w 0x5cc54f4aa78fea 0x1f8c3c487e5024e 0x2bbe1dc845d1593 0x1484229805d0409))) (q (q (w 0xc1c1be83810a7e 0x28f2578c4b1079a 0x1fb457787ff0a76 0x1c1c3f987ab15e2) (w 0x1eac5784af3954e 0x2bc655387070fe6 0x14fc00882050a41 0xfb418383d906fa)) (q (w 0x2bc457987ef083a 0x12c438387f30f56 0x97c2bc4af1954e 0xbe257ac58d15e7) (w 0x97c0dd466f8cde 0x137c018832895ef 0xe5a57dc4dd15f3 0x24342714ae395c6)))) (q (q (q (w 0x102c383490d89ba 0x1fcc258890d127a 0x1482578caf1154e 0x12c400b835f15c6) (w 0xc9449284e295c7 0x2b8e2588ae315fb 0x12c457d84f715ed 0x14e43d58ae295ef)) (q (w 0xf241f8857915ee 0x14e429b8307079e 0x1c1c3f987ab15e2 0x1e22383caa70962) (w 0x16242ed4aa7824e 0x2bc646e851e95c7 0x6bc0e64af786a2 0x15ec2e08295040a))) (q (q (w 0x2bdc00b826301f2 0xd44530851f0f56 0xd0428f4af78e0e 0x2b4c3fc4aff83e2) (w 0x2b4e3f9830715ee 0x2b4e569841d0fdd 0x1f8c57bc1270579 0x2c0e1a88ae09603)) (q (w 0xd545224b05860e 0x2c1e0f08504948b 0xea425481870e35 0x163412f857a9613) (w 0x2b4e5698ad89617 0x1714586c2ad086d 0x1fa455587f8961f 0x2c4e09384429623)))))) (q (q (q (q (q (w 0x2c5620980f70875 0x1132338c67105f1 0x2b4c55d4b1786aa 0x15f413c85a295a7) (w 0x27c44c74b198aee 0x1f8c0b682c71637 0x2c7622e87890fca 0x1d0a58fc17f0fc9)) (q (w 0x1fd45668425163a 0x1fba58ec70715a6 0x2ba63fa8b1d15d2 0x2b4c3f987071499) (w 0x13fc0dd4ae995d2 0xdec13b89d50aaa 0x1624571857b0bba 0x1eac57487ff149a))) (q (q (w 0x2b4c3f983070e0e 0x2ab61248aac95d3 0x156a58ec1270fc5 0x1741028b21842e) (w 0xd5428f87ab14b6 0x1a3e34782f89647 0x2b4c5748b230fd9 0x2b4e38387f3060e)) (q (w 0x2b62574c6b50d45 0x147a569cad3082e 0x2b4c55d4b219642 0x9540f88b009577) (w 0x4743f14ad38f12 0x129c47f82b89603 0x2c8e0b9812711ff 0xd8a568cad1094d)))) (q (q (q (w 0x2c9628e851b00c2 0x2af2578c35f15e1 0x176a55ec7e50542 0x2ca62c78b278912) (w 0x115c22e85db0ffd 0x2cb612a82b69657 0x176a597c3f50951 0x8641024b3192e6)) (q (w 0x10742de8afa9667 0xd442f08b19166b 0x1fcc56e830706f6 0x146c0308b330aee) (w 0x1c1c55d89990962 0x2a9c54c4add8f56 0x1f8c32986b50d46 0x2b7c55d46a395a6))) (q (q (w 0x2a9e50285ce8d6b 0x1fb42f086a30ffd 0x1ad4183835506f6 0xd043f98add0fde) (w 0x15f428d80611666 0x1c1c55d89990962 0x13cc2aa46a38f56 0x12ce0cf84b28d6b)) (q (w 0x167a132c19d04c9 0x13242d0459f8992 0x12de0cf84b68b43 0x1672102c19b0409) (w 0x132413f459d8992 0x168e26485a284ff 0x14122a4c4c70a91 0x13142844505898a))))) (q (q (q (q (w 0x1536263854c8a13 0x2cca283c4c50a0d 0x64c0ff47ab833a 0x13be25e84ee83ff) (w 0xd3218ac2eb0629 0xbb41a5434d85da 0xd2617683488697 0x13c2100c1930401)) (q (w 0x13042c344f1897a 0x96e0ca825a8b0f 0x14ba299c4bf0a65 0xbbc1e2452f897e) (w 0x7f60c981fc878b 0xc4a0e1c1910385 0x65c257431385d6 0x12be0ca8642832f))) (q (q (w 0x2a8230fc7db0c3d 0x67c4e8464385da 0xeee17783ba93a3 0x7224d7c2fb135d) (w 0x17bc00441c9801e 0x17c62f880088bdf 0x222f4c5e90011 0x17b400445eb8bd6)) (q (w 0x17b631181a68013 0x69a311c625034d 0x18a40d346258c4e 0x69e31581a68c4f) (w 0x16c217cc66d05f1 0x1bcc2d846298dee 0x19b637c85b08c57 0x16c2379c6fb0b61)))) (q (q (q (w 0x1c2430a45b18de2 0x182e37f860a8c2b 0x1832301c6e50c05 0x1c0435c460d8cd2) (w 0x18be380862e8cd3 0x16c231ac7010c69 0x1c0c35d45b18e02 0x191638186448d73)) (q (w 0x17a233dc7030cf5 0x1c0c31145e98e06 0xbe638182f88c47 0x18922f5c6f50bd5) (w 0x1bd433746258dea 0x1aee36f86bc8cdf 0x2235ec6df0db1 0x1b7c31340098dbe))) (q (q (w 0x17f635485fc8c4f 0x19fa33ac6a90ce9 0x1aa4346467f8d52 0x17be35485ee8d1b) (w 0x1922338c6a90ce1 0x196c2f846498cb6 0x6660cc80168be3 0x5a0d6c1ad002d)) (q (w 0x66c00b419f833e 0x6760ce80168337 0x5a0d5c1ab002d 0x1f1c00b465b8f6a) (w 0x1b663c380168d53 0x5a36fc7cd002d 0x1f5400b46e58fb2 0x1bd63b280168de3)))))))) (q (q (q (q (q (q (q (w 0x5a37bc7dd002d 0x1c6400b46f98fa2 0x3e00781ba802f 0x6ea009c0130375) (w 0xbc40cb4015802a 0x130c25b41978976 0x12de02e89d08377 0x26ba37dc1611511)) (q (w 0x131c0e446ff8606 0x1c060e584e28393 0x6741ec8703864e 0x1c040cd47098196) (w 0x2cd449e83d50816 0xc0403087090af2 0x266451e835506a2 0x12c428d87f30d46))) (q (q (w 0x1572380caeb0e0e 0x27a411181af0a0e 0x1c2608e8ad68a0f 0x67238cc4b30aed) (w 0x29fa3b2c013001e 0x6143a18789024e 0xb14172478782be 0x1d9a3e3c2a10f6b)) (q (w 0x32c2bc47cd823a 0xe042ad47d187b2 0x1f662a08b308fab 0x144a3eec5411499) (w 0x1a7c0ac49af856a 0x96c2f7864693a3 0x2a8616382b89513 0xae255dc35708a5)))) (q (q (q (w 0x2b5e1628ad3822e 0x1fa256ec34f15c1 0x61c1a7871b00fa 0x2a4c089876708a6) (w 0x11e40738a7f02b6 0xfbc24e407d82be 0x15e41f8857c893b 0xe3c4d2815895bf)) (q (w 0x2cd60ac87889667 0xe4c59bc05b06cd 0x295c49e4b398732 0x1fcc18387f3082a) (w 0x157411189e89677 0x89c2a449e98aaa 0x2c9e5938b3d8bbe 0x56c07580e90be1))) (q (q (w 0x2d0616985f2967f 0x4742e8896d0885 0x2a025a1c2cf08d2 0x61c55f4b4588d2) (w 0x2d1e1dc8a96957f 0x2a34220893d157a 0x1c34382866712c6 0x26ec23481190ba2)) (q (w 0x1ff43f285c70ece 0x139454d84e09693 0x273c49e85530642 0x234415082e90cc6) (w 0x2d240c281870e86 0x57c3fe87e50f12 0x2d2e56082e69693 0x15f25a6c0c507b1))))) (q (q (q (q (w 0x123c5844b4f8956 0x61c2544b098ece 0x1f8a5a9c48f16a3 0x2c241a18b559686) (w 0x1fdc3fc85251676 0x185c0ac4b098e02 0xb3c0b286178ba2 0x2c043c487e30fca)) (q (w 0x2b144aa4b0188d2 0x1f943c4874301ce 0x1c6c0af8185119e 0x1d9c2478b530952) (w 0xe5c3f580791602 0xb1c4704b019216 0x1fac3f1878716af 0x23443f28b49083a))) (q (q (w 0x57c5aa876716a6 0x2c041a0837b0952 0x2cec5758b090fd2 0x1c043fb87f90a4a) (w 0xd0c48587e88f0f 0x23844714b018682 0x1d0c07387e3058e 0x12a40af87e50f12)) (q (w 0x10c42ae854b046a 0x1fcc3f5893d09e6 0x238657585c70e02 0x2c261e285f10d25) (w 0x7407181fb08c2 0x56415d8443088a 0x2364326896302ae 0x49c16382e50cba)))) (q (q (q (w 0x1ea43f3816b0fc6 0xa8458084010ac2 0x1ff43a187e50f12 0x1fdc470841d083e) (w 0x1e1e3c38aeb0e02 0x4c00a800f137d 0x2d261dc857a91c3 0x33c2574b5584aa)) (q (w 0x7f403282b9027e 0x65c2878511068e 0x19a431a85fd0ece 0xa642f681a7030e) (w 0x75c46888cf0486 0x288c32e82e705ca 0x186446c861512d2 0x1fc40738b1d02ae))) (q (q (w 0x1f940af82bf0f52 0x12a421887430f12 0x177c29185410ff2 0x1fac49e858915c6) (w 0xdac57584cb0ac2 0x1ffc24687010fee 0x19aa032cb3b0f0e 0x7407183e309d6)) (q (w 0x110c22285bb0106 0x258c37e815902ae 0xb9432e866111b2 0x17842bf82bf163a) (w 0x1f9c3f887f31662 0x1ffc246836b0f52 0x33e1508b3b0f0e 0x4fe12a83b9169d)))))) (q (q (q (q (q (w 0x1c3c15c84450a1e 0xb9432e864d12c6 0x5620fec7e3058a 0x19741cc88d900f2) (w 0x2c743f482e50642 0x2c042f080cf057e 0x1f9415084a902be 0x1ff438087f715d6)) (q (w 0x2cec246841f0e86 0x33e03287870ffe 0x2afc3b3811903f9 0x148c1be890b0fd2) (w 0x12a40af8b01019e 0x1fdc57587e50542 0x123420f87430ffa 0x1943c387ff1676))) (q (q (w 0x33e3c487010ff2 0x139417288ed0b75 0x17842aa857f057e 0xa8406785411662) (w 0x107c0af87430fca 0x12343f987fd0952 0x19459d87870ffe 0x29fa032c065083a)) (q (w 0x13cc2a540cf8232 0x148c11a8b4a83fb 0xd1e27985550aba 0x178427b821f0499) (w 0x13ae2a085550ab6 0x2afc36a8acf0ecd 0x18d63f2815f0d3a 0x1e1e07c80fb137d)))) (q (q (q (w 0x1fe42aa84d50826 0x1ffc58c84ab0c6a 0x143a31ac7f70fe6 0x29f42be84ab0aa2) (w 0x233e2aa87f88aa3 0x1bf42dd84e50aa2 0xb9432e86610e1e 0x17842bf82bf028a)) (q (w 0xdf43f486351662 0xa841a08357069e 0xf443a18a5b089a 0x57c3f2893d083e) (w 0x1c043fb87f30952 0x1fb423c830115d6 0x15463fe8b3b00ca 0x241231acac505c9))) (q (q (w 0x17442e681f507ce 0x1f8c18582c70576 0xa6414e83930fd2 0x197420486350612) (w 0x23644b489830d2e 0x39c53f86190c36 0x44c3d487e70fe2 0x18d622684530772)) (q (w 0x12ac2e6857f0aed 0x260c0c3869d1376 0xea430c871b1446 0x57c52d811314fe) (w 0x261a476c7ff0a4a 0x17442e6866907ce 0x10240cb830b058e 0x288c4c186970d3a))))) (q (q (q (q (w 0x1fc403e86190c36 0x39c292836b0fce 0x1fa447683b90fc6 0x1e2431a8341069e) (w 0x1fdc2b087f90a4a 0x57c3ff836b0996 0x1e2203ec4790952 0x1554291837d0c6a)) (q (w 0x10c43a1807d09e6 0xdac3f284a902be 0x1f63fb87ff08f2 0xcc4287838b076d) (w 0x17b43468669032e 0xa6414e8243034e 0x197420482e505ce 0x236404c8a230d2e))) (q (q (w 0x29fc0c586190c36 0x1f943c4815f01ce 0xee408984310e86 0x114c25482bf028a) (w 0xdf42ef87f9089a 0x2b8c2c485230a82 0x154420e87eb00fa 0x1fc403287ed08f2)) (q (w 0x1fdc2b084a30f52 0xdac57584cb0e02 0xc9c20940659676 0xe2e29185ca80fb) (w 0x1fec1dbc5a50ff9 0x14941a185fa8aa3 0x8d44ef85d08bf7 0x1c242b284408c6b)))) (q (q (q (w 0x236c172468d8b9e 0x1c260ab87888e03 0x14843d4c21d0a99 0x244c56a89be91db) (w 0x2cf42ed444b8896 0x114a55fc59513bf 0x1a32567c3410226 0x1102346c469023a)) (q (w 0x1782575c11908d2 0xa042cf4b3b8502 0x53c05e80dc967b 0xac2094b4b82a6) (w 0x176c59e85e0969f 0x2d661bd851a967b 0x2d6e287820d0a65 0x1552470c7f311c1))) (q (q (w 0x164416d88e109ee 0x115c2a08b2b0bc2 0x263a5aec45f0ece 0x8d43f28b5f82f6) (w 0x125415f855b0ece 0x2d862a085db0bba 0x156c27b8aad11c1 0x2ab65b085910aaa)) (q (w 0x10fa347c68f0789 0x2243354b638686 0x124c24a830696cb 0x15525b4c5e116cf) (w 0x2c743c44b6b89aa 0x146c1a0843e963b 0x2db635184b10772 0x129a533c3f514cd))))))) (q (q (q (q (q (q (w 0x1b4c3598b6f963e 0x23d425587430a1e 0x163c1f6893d0aee 0x15043fb83070686) (w 0x2dc63f985230e0e 0x1fd25b9c3b91591 0xc1c3fe85a7155a 0x1fec3f98b7114ce)) (q (w 0x1ffc3f487ef076e 0x2cf2556c7ed1622 0x1b2c2874b7194ce 0x1d0c255817f0542) (w 0x1b2e3f988f50aee 0x177c15f87e5127a 0xc1c1a1858f07da 0x148c38385410fee))) (q (q (w 0x1fb43f487fd0fe6 0x2ac25bac7ff0ff6 0x2dd4533830716ba 0x2ab422b83b70ff6) (w 0x1ff43f787f31622 0xb92556c7ff0fda 0x14942e54b1182fe 0x14be36b852e96eb)) (q (w 0xc745bbc4f509b9 0x2dee18e84dc96f3 0x15525bec4b116f1 0x2df43834b7f866e) (w 0xf5438189be9703 0x146c59286a306b2 0x1ffa5c1c4b116fa 0xf9418385cb0a82)))) (q (q (q (w 0x2e1629187f307c2 0x2e0a5c3c4b11631 0x12ac58c4b839702 0x1c142a0870f0a1e) (w 0x1a3c1f08b85060e 0x110c21f80b70772 0x1fec3f387f10fe6 0x160c2e54b858a46)) (q (w 0x65c35f8aad0ce2 0x258c50c87050a1e 0x1f9c3f88b850d42 0x2e0c3fb84a30ffa) (w 0x148c21e87fb0fea 0x1b4c3598ae68b07 0x160c5bc84ab0a1e 0x16a429183a1073a))) (q (q (w 0x1fd45c187f70686 0x1fe449e87fd0b4e 0x10f41db87fb074a 0x136458a45838712) (w 0xa5c55e825f052a 0x13dc12485bb11c2 0x1ff42aa855b09ca 0x2b9c35786fd09b3)) (q (w 0xee434783e107ca 0x1fc4221843f016e 0x1fdc1a184a30fce 0xe2421e87fb1706) (w 0x129c35589631452 0xe741d3871b15ca 0x16a43fa85830742 0xe943fc85a7127a))))) (q (q (q (q (w 0x146a2c1c3b70ffa 0xf242bb468f8962 0x2de418383f7155b 0x1fdc1a1850f0956) (w 0x2d743f985231702 0x138255ec45d0ffe 0x2e2618e8b85838e 0x1d0a556c58f1559)) (q (w 0xba43f282a10846 0x13d42ae82350fca 0x1f9415f86ca9717 0xc1c2c783c90bbe) (w 0x115c3f984a51716 0xd0c22e87ff16ba 0xe2421e8b830fee 0x2af436a86670a46))) (q (q (w 0x160c49e85a70fea 0x1b2e3fe83b70ff6 0x238418384f71711 0x2cac16d82d90b1e) (w 0x1fcc5ae86cb0bc2 0x1ffc22f876708ae 0xedc3fd858308ba 0x1ff42d387f5127a)) (q (w 0xd842294583955e 0x4bc4df46cb8262 0xf445be86a2957b 0x14dc1aa851a9707) (w 0xf4c09889be9713 0x2825c5c44d08a6 0x3ec03e4b8d86fe 0x43408780a080fb)))) (q (q (q (w 0x2a2c21d829506fe 0x12c419a84db0e36 0x15f420983a707ee 0x31c07c80970af6) (w 0x114402f807d137e 0x1fd43fd83d1089a 0x1ff41c485a70b4a 0x1fb449e84570946)) (q (w 0x17cc364410d8b06 0x28fc09884a08d93 0x174e2e98554971f 0x173c5c8c957094d) (w 0x1e2416381731727 0x129a5cac7e50fc6 0x5cc5cbc2e512be 0x1f8c3f28789058e))) (q (q (w 0x1ff40868b950b6e 0xc042a084d89733 0xa4c27044d985f6 0x2e6e18e84f514e6) (w 0x2d84275857f09b1 0x1bf45cd89811516 0x1e240b984a70d5e 0x128c3f98b830fca)) (q (w 0x2e643ff8aaf07a2 0x169c2d287f50ff6 0x1fb43fe8389127a 0x2e3a086c10d0b06) (w 0x1a8c1b082fb05fa 0x86410244d987a2 0x1abe0988a3e8b07 0x15325c1c03d03dd)))))) (q (q (q (q (q (w 0x1484383821d05f6 0x138a5c7c4b10d1e 0x1742904b99863e 0x2e625cec36108a6) (w 0x2e7e4df8b998396 0x137a5d0c4b104c6 0x2d7a5d1c4e3066e 0xa042d14b5f858a)) (q (w 0x14d449086e2974b 0x1a3c1bd8b249243 0xcec4a94ba78962 0x3d407889be9753) (w 0x2eb606a80cc9757 0x2ebe22980c907b5 0xc0423c8355148a 0xd8c00883d89763))) (q (q (w 0x154420d80649767 0x43608687ef127a 0x154617d84f513d1 0x114a5dac5411679) (w 0xf6c00880c906ca 0x13d425a4bb79516 0x2ee629a8953164a 0x1bba5ddc41b1279)) (q (w 0x8d44f04bbd8be6 0x1214240830693c3 0x14841c087a8977f 0x11cc1a347a98a36) (w 0x189431b81fe9783 0x2f0e2d587f483ff 0x2abc5e2c5350d69 0x255c2e84bc7821a)))) (q (q (q (w 0x2f2e2a085da9793 0x1fcc1d281fd0ff1 0xba25e6cbc3021a 0xa5c2e24bcf852e) (w 0x2f4e29b855497a3 0xc1a5eac5370a35 0x105c1834bd789fa 0x13e426e4bd98842)) (q (w 0x2dee27c8b7a97b7 0x2f7626e833515f5 0xc1a5e7c667179d 0x2d925efc4330856) (w 0x2f4c5ec4b658106 0x16ac3f587f509e6 0x1fec08687f30b5a 0x11325f0c7ef155e))) (q (q (w 0x27542f04baf975e 0x14ec1834be38a7a 0x2f9e16382e497cb 0xf4c5f4c12f08a1) (w 0x2e2e5c58357137e 0x1f943b389bb1781 0x1fcc5ec87ff1716 0x2e2e16382e69377)) (q (w 0xc9c3a1816d1375 0x13cc5ee84dd084a 0x2abc0dd810d0712 0x1fbc3f687fb1786) (w 0xa524ddcbe10f12 0x26445ec4bc184aa 0x17124c8c4f317ba 0x2aba5f5c597054e))))) (q (q (q (q (w 0x4341c487f31322 0x2fb62f786329323 0x2f0a5f7c541155d 0x1fbc3fd89bb1322) (w 0x1fea4c8cbe10376 0x2f643f549bb979a 0x26444dd84830b5a 0x1fec08687f317c2)) (q (w 0x2a8a4c8c7ef0fda 0x16b43f549bb86aa 0x26445e6c41d1547 0x15724c8c7fb021a) (w 0xa042d04be183c6 0x2fc616d85e08b43 0xaac4704bf38a7a 0x2fde2798aae97eb))) (q (q (w 0xb6c4704bf98fea 0x2fdc0864bfb85b2 0x1c26070870897fb 0x157411a8ac5131d) (w 0x10943a187e502fe 0x263a5ffc3a50ff2 0x2ff45ff4c01858e 0x264422e85ad0fd6)) (q (w 0x1d9a4c8c10d0ff6 0x2ffe22b845f17e6 0x2f1e4c88bc70ffd 0x23841d28547119d) (w 0x1fcc5ec8beb15da 0x2ff44c887ff021a 0x2ff41c48bdc919f 0x6ec4678bc70376)))) (q (q (q (w 0x1fec5e187ef178e 0x233e08687fb179a 0x264619d8aef0d45 0x1fac2d7868f0fe9) (w 0x26443f683d106aa 0x1a8c38383ed060e 0x1a8a4c8c7f30676 0x12c419a8bdd0816)) (q (w 0x2dcc3514aef91e6 0x1fd42d787eb0842 0x233c086899115de 0x1a8c554845d0712) (w 0x1fd42d787eb0842 0x233c1c4899115de 0x27942e74991821a 0x2f1e1eb857c93cb))) (q (q (w 0x26463f789910ffd 0x1a8c3838b2b16e5 0x1f3454f4bcd8676 0xee40bf84950fc6) (w 0x1d0c3f28ae31656 0x1084212853b0d46 0x1fd42d787eb17b2 0xe243f98bcd15de)) (q (w 0x2b8a3e6c7ef0b12 0x1fcc3838aef9302 0x10844798ad8979b 0x1fb45e683350676) (w 0x43446789910f9a 0x12cc5b985768f9b 0x16f44678bf90996 0x17124c8c10d08ba))))))))) (q (q (q (q (q (q (q (q (w 0x129c2c686b7179e 0x924125817f11c2 0x1c6c2ae87e5046a 0x233c1d283a70ff2) (w 0x10943a18ad9821a 0x157a5e7c45d021a 0x300e2a28bfd8492 0xd1a5e7c991179d)) (q (w 0x2b141a34c05858e 0xab43f2874302fe 0x117408685c5158b 0x2e562bf8b94980f) (w 0xe943fc845d180e 0x1fac2d787f51322 0x1fbc3e687ff179e 0x177c5fd87669323))) (q (q (w 0x2caa5e7c45708be 0x12cc2bb8b7317de 0x2d745574b2b8996 0x2cac3fa8bf915b2) (w 0x1fcc5ec84250e86 0x2abe467810d0b12 0x155256cc5af17f1 0x23841d287f90a86)) (q (w 0x2b642e282ab17d6 0x1fac08688cf0b12 0x1fbc3e68991155e 0x27864f0850e9323) (w 0x15dc3fc84f30965 0x15ea557c5bd074a 0x113256cc5c5050e 0x2382595c38106fa)))) (q (q (q (w 0x2dce38d824b1806 0x2b642c683a70abe 0x2cac55783a50ff2 0x1fcc086855f97b2) (w 0x2b8a557c8cf07a2 0x2b140864ad98906 0x2e542e24ac58ffe 0x2fdc1d287f9158a)) (q (w 0x1fac2d787f50ffe 0x1f344c887ed155e 0x2a2562c10d0fde 0x8a419e8a35031a) (w 0x17744c084870a86 0xb9411a82bf0bbe 0x129c35b866705d2 0x1d0c3f288e102fe))) (q (q (w 0x171414b82ad0556 0x2b142c48bf717d6 0x2abc3f585af0fea 0x1f343f7810d0fe6) (w 0xcf646789910fda 0x157e3f983d10abd 0xe9c4f48b730ab9 0x2aac3fc84f31616)) (q (w 0x157c3f585af0fea 0x1fbc3e689910fda 0x2c3a557c10d119e 0x154455783ed0ade) (w 0x2aac3fc84f317ba 0x157c3f585af0fea 0x1fbc08688cf0712 0x157e4c887ed0f9a))))) (q (q (q (q (w 0x1f361e88b2b17b1 0x2fdc5f58bf50b89 0x1f343f585af0fea 0x162457185df044e) (w 0x1fcc19e84570abe 0x26443f687ef021a 0x1f3456c433d919e 0x150c2ee455f97b2)) (q (w 0xc1c2a08ae28f9b 0x2aae1e689811323 0x2dea3e8c7d10aed 0x10b40324aaf8962) (w 0x43608688cf067a 0xc8419ec3510725 0x1fac3fa8bd9119f 0x1fec3f985ad0b56))) (q (q (w 0x1a32562c10d0fd2 0xd041c9468d859e 0x16ac48587f495b3 0x10fc2b3869c961f) (w 0x1c3c2798b010ff2 0x16ac35587f512c6 0x1ffc3fd8b1f094e 0x10943a187ed0fee)) (q (w 0x2dce3fd8aa3158a 0x1fcc5ec834f161d 0x2dcc551810d0fd2 0xc1a587c7fb0fde) (w 0xc8426e4b738a6e 0x1fa45518bc3172b 0x1fec56281bb021a 0xcd45704ac5961e)))) (q (q (q (w 0xfb44834b0f8726 0xdec1be85da9787 0x2fbe2d587f51216 0x1fec562810d0fd2) (w 0x2b162de87f317b2 0x1fd45ca88cf0375 0x1fcc5ec87fb0b56 0x4343f48ac5119f)) (q (w 0x2cd2562c7fb1546 0x18841cc8b3580f2 0x2fde1a78bae97eb 0xe6a5fcc21d0409) (w 0x2444df4bfb8122 0x19e41a54c038126 0xfc44834679930e 0x2afc1834c0787f6))) (q (q (w 0x2fde1808bf6957f 0x1e2206bc0d70509 0x2efc2294c0982b6 0x30260708c089817) (w 0x14ec59e4c0d80f2 0x23742904c0f860e 0x2f0a609c35f1823 0xc641c94bc387ea)) (q (w 0x305e1ad890a982b 0x2b163fd8ac5076d 0x112a5eac35117a9 0x241c229844b8192) (w 0x3e454b4c1986b6 0xa418389bf078e 0xe6419d834f06ba 0x306e19087f31216)))))) (q (q (q (q (q (w 0x17ca60ec2fd0931 0x12ba60fc243048a 0x9140598c2184d2 0x90c4718b2305ca) (w 0x1f943c482c7131e 0x15843f88ac90fc6 0x1fc635b86210cce 0x2c8e1e884210d45)) (q (w 0x1fbc59187f10fd9 0x1d0a3f8cac50ffe 0x1fc4591cb1f084a 0x15f23f8c7f90fde) (w 0x10fc1dc86a31742 0xd041ad835f0fda 0x16bc3fa84b1171e 0x4343f487f10fd6))) (q (q (w 0x1fc63558963158a 0x2b9a5c7c3cf060d 0x17423f8c7ef0fe2 0x14943568983158e) (w 0x161a5d0c7f70ffe 0x2b9a376c6710dda 0x1fe43f787f11742 0xd4434747f18ffa)) (q (w 0x2abc5568707060e 0x1fb2557c4b10fe6 0xa345648ba3179a 0x2a141dc84b10af2) (w 0x29cc3514ba18b12 0x2b2409383b90e12 0x1c263c487e315ca 0xe625e6c7f30abd)))) (q (q (q (w 0x1c243f64c23981a 0x2e843fa8acd179a 0x1c2657386b70c42 0x2c046068b47087d) (w 0x258c35b86210732 0x2a5a5d0c3210d56 0x2aa25e6c3211846 0x1adc3108bcd1742)) (q (w 0x1fb2554c7ef1646 0x15dc1dc83d11592 0x4343f48aa90966 0x1fc438487f70b12) (w 0x1c263f78ac50ffa 0x1ff43848b23094d 0x101447147098fde 0x1f8e3c487e31592))) (q (q (w 0x13e44c08a750899 0x16242bd82870b8a 0x138414585c494eb 0x25d2554c4f90632) (w 0xf3455483070896 0x1fcc3f187ed14ea 0x1e41cc47e38b12 0x1adc31087e29553)) (q (w 0x2b2c572810d0fd2 0x2b261bd8a4a8fc7 0x1c243f587e315cd 0x2b143f787fd0fe2) (w 0x1e2458f8a7a8e13 0x3dc3c3874306ba 0x1f8e070810d0fd2 0x1fc63f683d1152e))))) (q (q (q (q (w 0xbf426c8abd0941 0x241c530845505f6 0x13661e8835b0d46 0x23cc351c33b1219) (w 0x298619087f30962 0x16c21f8787168d 0xc8448583991602 0x4343f486ab12c6)) (q (w 0x1fdc3f887ef15ce 0x1c242d987ef14c2 0x24f408687e9158a 0x23d23c3c7090b66) (w 0x1e1c55847f1869e 0x2ef42c347098e12 0x29ee1af83968f0f 0x155255ec58b0aed))) (q (q (w 0x13cc4858ae786fa 0x1f942918b1a9603 0x1ab44c18ac70ba2 0x10943a18b1f094e) (w 0x2b941a387e49637 0x1fac2d787f5158e 0x1ffc38487ef1636 0xc1c27e89e8958f)) (q (w 0x2c0e17d8b029637 0x1ff2591c3cd0aed 0x299c1834ac7958e 0x1ada5a3c5351752) (w 0x2dbc3f288e991d2 0x8d43a18297163e 0x13f44e684330b8a 0x2e865f085c496df)))) (q (q (q (w 0x9dc25988e109e6 0x177c2bd85770a86 0xc1c1fa83ed14ce 0x16243f98b61168e) (w 0x1ff4563858916de 0x2b1e3848ac50fde 0xc844858b370731 0x1ab40b884a6966f)) (q (w 0x300c4cf87890e36 0x2a5c1dc83d5087e 0xd4c1a78bab0fda 0xc8448583990682) (w 0xbec180843b1562 0x4343f48ac50fde 0x1fb25b0cac70b66 0x13645c08b7d16da))) (q (q (w 0xf446048a9689b3 0xe6403c84d9166e 0x18844b18ab10642 0x2c7c25386b70d56) (w 0x1fcc5b088f50e86 0x1fa43848ac50fde 0x16cc49e8ac7021a 0xc5c59c44d9958e)) (q (w 0xdf42834ab185f6 0x2b9e57389e88a0f 0xe6a283c5071499 0x2c7459a4b1f8682) (w 0x303420983d10fda 0xe6425386b70c42 0xc1a58ec10d0fd2 0x1c1c2a084b3155a))))))) (q (q (q (q (q (q (w 0x1fcc58e8321149a 0x24f42d9810d0fd2 0x3c42094b1d8b66 0x2cd61cc8c0307aa) (w 0x2ce258ecae51639 0x30345398b4707a2 0xe6425386b70c42 0x2c7417d87f3062e)) (q (w 0x15ea58ec10d0fd2 0x23844df859104c2 0x13842a189c50052 0x24f2130c4f50aaa) (w 0x156a58ec5b3163a 0x2b9458e4b618a6a 0x1fbc3848ac709b2 0xdec52f44d9958a))) (q (q (w 0x15dc1f687d08e13 0x16bc2c487f50962 0x138a562c7eb127a 0x2b1e1908b951836) (w 0x113a572c4f31729 0x143a58ec4130722 0x115c60c4b6d8692 0x136422e87ed16df)) (q (w 0x2e0608687e90fde 0x6ec2d58ac70fe9 0x1fb408687e91702 0x1fec3f784d908ba) (w 0x2a8e3fd8aa30ffe 0x4343f48b6f09b1 0x2dbe0fd8514958f 0x2e0619188ef14a5)))) (q (q (q (w 0x26cc228812f137e 0x11cc3b3845707a2 0x1fb4551810d0fd2 0x1fbc26c87ff08ba) (w 0x117456387ec9757 0x2b1e3f784d90ffe 0xd3c1eb8b9f060d 0x114c2288a6d06ba)) (q (w 0x2bf44df4b9f8fe6 0x2e7e5cf8131025e 0xc6c5dec1cb09c1 0xf5c18389bf09f2) (w 0x11441ae834f079a 0x1b525e6c7f308a6 0x2fd608687e917ea 0x2fd434e834115a9))) (q (q (w 0x4c409789bf064a 0x2e7c2558bcd0226 0x115c49e85af0fea 0x11743f684730ece) (w 0x1fa43f784d90ffe 0x2eac3f58aa3021a 0x1fde56387f70ff2 0x1382563c3d717d1)) (q (w 0x26fc5cfc1cb064a 0x1fdc2798bcd0262 0x1d9c5638bab127a 0x1ffc22e87ed08e6) (w 0x1fa426c84570fde 0x13823b3caa3021a 0xc1c19284f5124a 0xd741a783cd137e))))) (q (q (q (q (w 0x1fde3f9845308a2 0x2eac3f587671595 0x2f642de8bee8ecf 0x1fcc2d287fd119e) (w 0xfb41ee47ff8ff6 0x2a8e0ee84e0919f 0x2b2e06480c1152d 0x14745d5c35f0409)) (q (w 0x2fa629a8bff0a36 0x1fa43b387ff0fd5 0x1a8c26e47ff821a 0x2ed61808bb48d47) (w 0x1ffe3fd85ad0ffd 0x27ba5edc31917b5 0x2abc53041fb83f6 0x1fa42588be9158a))) (q (q (w 0x1fbc3f684d9021a 0x1c1a530c7670ffe 0x169c3fe8ae30842 0x29843fa8457158a) (w 0x1c1e26c87670ffe 0xc041be8ae30875 0x2cdc4858b3505f6 0x1fa419083b50e36)) (q (w 0x136422b87ef021a 0x1fe43b387ff0e0e 0x13ec15585c48ff3 0x24f42c48bcf14c3) (w 0x1fe45ae8b36955f 0x1fbc08687e9155e 0x1fb43b387ff09b2 0xdf41c947ed8e0e)))) (q (q (q (w 0x15dc21083070816 0x1ff4556858915c6 0x1fcc2d785a70fd6 0x1fb43fa84b308ae) (w 0x1d9c3ff810d0fd2 0x26fa383c70709b2 0xc8454b8acb11de 0xc5c3f184128fdb)) (q (w 0x1fb42598aad0876 0x1144483834f11ea 0xf442af844d1366 0x136422b87ef0fe6) (w 0x1fa438387670ffe 0x112c53a47e3821a 0x1fb63f9893d179a 0xd3c4ba844b0899))) (q (q (w 0x136422b87ec8ff3 0x1c1c3ff87670fc6 0x26aa3f6c10d0fd2 0x2384477c3250396) (w 0x15ec0638277137e 0x1fda470c9b308a2 0x150c47083d70896 0x982225c5db0bbe)) (q (w 0xe6426e835d0ade 0xc1c18c84f50726 0x112c2c787f30ff2 0x1d9c26c84570fda) (w 0x1ffc08687e90e0e 0x1fd43f18acc821b 0xc6c1cc410d821a 0x1364252810c84c3)))))) (q (q (q (q (q (w 0x10741db410d8fde 0xede08685ad0fd6 0x1fec032842d1775 0xaea032c10d076e) (w 0x25cc607410d92ce 0x112e19a8b38876f 0xbec19a8ba91671 0x13661c085dc894b)) (q (w 0x1c1e254842d12e5 0x1d9e18383810aa9 0x15042aa85bd0bb5 0x1fa62de85548fc7) (w 0x14223f6cbc9094d 0x11023f7c33b03ce 0x12c448647f3823a 0xb406281988feb))) (q (q (w 0x1fde22e8c00805b 0x263a3fcc47315a1 0xb9a3ffc2d508e6 0x12c429048e1858a) (w 0x24f616785d0921b 0x16ea4d5cac11715 0xa845cb44ef89de 0x29d631c822e937f)) (q (w 0x2abe08f81230be1 0x2b1614d82d105c9 0xb4417282710b9d 0x8dc11c85ec959b) (w 0xb1c4a78b8a95a3 0x48409285ee966b 0x123c245830696bb 0x2f2622f8b5e9777)))) (q (q (q (w 0x2f36160829905c9 0x69a5e7c4931461 0x15da5f4c2370472 0x12c45f7c3f707da) (w 0x2ffe1f683d897eb 0x300622980c90899 0x295a601c2d90bbd 0x115c2534c0997a6)) (q (w 0x2d361f68b4c981b 0x25962538965087d 0x54a607cb530851 0x8a05ec14f017a) (w 0x306605481ed067e 0x306e10f82230bc1 0x23b634784b111d9 0x2fd45ee833b060d))) (q (q (w 0x89403b4c238962 0x276203bc14b029a 0x4640ac4c25823a 0x30a618c8306984f) (w 0x7a40214c2b92ea 0x281451c4043821e 0x2462087c2cf13b2 0x260422841e98646)) (q (w 0x286e50d85149233 0x672616c94f05cd 0xcd41954c2f8186 0xf4c618c4130657) (w 0x30d61d487289867 0x15f261bc3d10af9 0x30e61e8857704f2 0x295261dc20b13dd))))) (q (q (q (q (w 0x5fc3a74a5594b6 0xb140bc82e6987b 0x31061ea8bac987f 0x2952621c3ed14a5) (w 0x2fe428d4c4594e6 0x1b342894c478a42 0x312e19d84e09893 0x27ba626c32109c5)) (q (w 0x1262627c1c1037e 0x31462ef85dd0702 0x314e13282790b89 0x226a62ac6410459) (w 0x315e26184c5172a 0x8b262cc40b0731 0xd0428a4c5b8c72 0x16862eb85a098bb))) (q (q (w 0xcae209802b0655 0x175e014802b09c5 0x317e209831d14a9 0xf6a630c23d1715) (w 0xf3448c4c6387de 0x13cc26f4c65860e 0x31a618c8c4a98cf 0xcb2635c31912e5)) (q (w 0x13f42aa432d866a 0x14741be852098db 0x31c61d4871c98df 0x207a50ac23f1429) (w 0x31d64128c73874a 0x1c5263bc3a70e65 0x1c8a63cc07f011a 0x31e663c879100f6)))) (q (q (q (w 0x20ba63dc3a51049 0x1c40544c7d874a 0x31d663a882e98ff 0x20943c681710e3d) (w 0x1e441d287969903 0x29061aa8a409907 0x22c2642c3a510a9 0x1dba643c88d074a)) (q (w 0x32264028791022e 0x20543d081170ef9 0x323623984a69917 0x1e82647c5390a39) (w 0x16bc4584c919906 0xe943c84c9390de 0x325e1d2884c992b 0x114c2a683010fa1))) (q (q (w 0x18402e87a90a36 0x207c046878c9933 0x4c00786e49937 0x3c3d74c9d914a) (w 0x1c7264fc80f0026 0x5464f4ca1874e 0x328e1d28804993f 0x1b62652c3a90f21)) (q (w 0x543cd800f0026 0xea438a4ca78f36 0x32ae00a87b29953 0x32b638f83a9103d) (w 0x32aa657c3b51049 0x32ae414800f0026 0xca658c3a70e3d 0x2e8c1944cb3864a)))))))) (q (q (q (q (q (q (q (w 0x32be657871e996b 0x137a65bc4b109c5 0xed44174cb98962 0x32f61f783d89977) (w 0x20122cfca2b0b3d 0x28ae38e880b074e 0x28322cec59f0b39 0x117c3c1459f874e)) (q (w 0xed438e4a0d88ba 0x2202660c815197f 0x33164278cc3874a 0xce01984210085) (w 0x10e405845f0ed1 0x65a663c5350aad 0x332e2f98cc98d82 0x20ba666c3d51861))) (q (q (w 0xe943994ccf98e6 0xf2e1e5830699a3 0x28343b98473110d 0x334e1da8734941b) (w 0x177248dc91b1185 0x18bc3614cd58b12 0x15261c0854899af 0x2d2265dccbb0e3d)) (q (w 0x30d44484b498afe 0x33443914c3590a2 0x274a2cfcc350b3e 0x14943cf49d3941a) (w 0x17742a485de941b 0x30d610e8ca68a93 0x2c1e2e2833b160d 0x2632668c13108a5)))) (q (q (q (w 0x24c36c4cd9855a 0x139c2a94cdb8122 0x9241258ca689cf 0x150c0ee8ca699bb) (w 0x1b8a66fc5550aba 0x155a59dc5351676 0x17c0994ce189e6 0x5fc47484a699c7)) (q (w 0x2f7c14b873d0f1a 0x115c2cb879b0b8a 0x2f8627f8be091d3 0x13fc5f085d30b89) (w 0x1e6c3ec8a568ba7 0x2f862d787928fb3 0x1e6c2ed854117b2 0x3396279879d0b7a))) (q (q (w 0x15043c689f11791 0xfd43ca8763060e 0x1e5c672898116ce 0x1e6c27e85bd0fb2) (w 0x8d447447d98f16 0x150452b87970aba 0x329a474c5550f36 0x174e3ec88e90ba6)) (q (w 0x137c5ec89c70f39 0x16240dd87e319be 0x329c3cd89531742 0x17123f1c5d30fb2) (w 0x1f8c2cb85df04f6 0x110a2e9c7d90ba6 0x2f645ff47d98686 0xdf42bc80cb0fc7))))) (q (q (q (q (w 0x120c2ed48e98a2e 0x7ac19d85089743 0x69412d41eb8b86 0x17bc31986470386) (w 0xadc15d801f016a 0x23dc326822d045e 0x18ce0fc82e30cba 0x193411780470575)) (q (w 0x18cc32e8cdf91ee 0x337a319c1f905c6 0x7e42884cdf83f2 0x29041cb8c8299cb) (w 0x147c102805d00b2 0x103406283d906aa 0x2c1c18381af052a 0x15ec25883ed0a0a))) (q (q (w 0x1e6c2de85c30af2 0x11743ca45058f42 0xcec19a88f29907 0x33a60e38ca699cf) (w 0x12c42bb8ceb8b1a 0x15cc64c86d899db 0x33ac2bc4c998196 0x12c46378ced1932)) (q (w 0xd44347853b0a7e 0x33ae3cd8bf5060e 0x32662bb8c990af1 0x32642de8ceb09bd) (w 0x2f541a8868f0a76 0x12c43cd8bf5060e 0x326618c83250642 0x1a3c36c8351171d)))) (q (q (q (w 0x1e6c64c821d0406 0x1b625c7c319064a 0x31bc1af8307079e 0x12c43cd8b8f0a42) (w 0x137a5c7c319064a 0x14fc6768ca709f6 0x163418383510d1e 0x1e6c5c785770b16)) (q (w 0x329a29fc3190962 0x1484476821d1566 0x1d8a5c7c4b10d1e 0x2d0c114822702a2) (w 0x32663d385230a9a 0x14fe190853f1319 0x98c36c83271319 0x341ec4ceb80c2))) (q (q (w 0xf5436c4ced8652 0xd546764cef864e 0xf5c36c4cf1860e 0x33c417d831f164a) (w 0x33ac2be8adf19de 0x12c43cd851900c2 0xd8436c4ceb8a7e 0x33a25d9cbb307ae)) (q (w 0x15f458c82790a7a 0xc7c5d18bb30aee 0x14fc3cd82fd063a 0x12c46758c6f0a3a) (w 0x30c62f832899d3 0x1422679c00d018e 0x72457d81af191e 0x163c67986d9064e)))))) (q (q (q (q (q (w 0xd841e685770b26 0xc1c56f851d0a7e 0x1e6c6758c6f19d2 0x32643c541c98962) (w 0x127428e8ca7191e 0x12c43cd8c6f060e 0x6bc559854c99e7 0x15dc2c983ff19e6)) (q (w 0x17c19483c9155a 0x7243ca83630016 0x14746378ce9060e 0x12c43cd834119d6) (w 0x164c5c741c98a7e 0xc041e48aad0aee 0x102c58c43ff8962 0xca41ff83070a76))) (q (q (w 0x1a3c29f879b0016 0x2c625c7c4b10392 0x1e6c67783ff17ca 0x26340e4868f0962) (w 0x15743d041c9971e 0xffe05187150752 0x7260e4831d1319 0x31bc34784fb1869)) (q (w 0xcd41838cf115f6 0x14fc258879b19de 0x2e3e0e4858d0b16 0x137c01882630db1) (w 0x12c42be81c90b7a 0x2fd46784b8f971e 0xc7c2588577188e 0x15e467780cb0db2)))) (q (q (q (w 0x12c43cd8b8f0aee 0x23a42bb431f8a7e 0x147429083610f36 0x12c40e4831f0406) (w 0x23a42c58a5891d3 0x2bb4653820318de 0x72418f879b04be 0x77c1ff48e98962)) (q (w 0x8740298ca703ba 0xc745d943ff8f22 0x1e6c2908c6f060e 0x15f418f800b0a7e) (w 0x2e3e25888e915be 0x1a3c505853f07fd 0x329c27d84df00c2 0x163418f8b8f0406))) (q (q (w 0x12c40e488e90af2 0x14dc27a83068393 0x142417d88ec863f 0x2b7c2c68591063e) (w 0x1a3c653825f0af2 0x7843cd80610406 0x72447984b109c6 0x81229fcbf907ff)) (q (w 0x2e3e1ff88e9836a 0x168c27c84f30a09 0x2e3c29f83f10ae6 0x1b621f8c1c911e6) (w 0x14fe06585058396 0xffc29f83f10af1 0x72425884e30b8e 0x138c131850487e3))))) (q (q (q (q (w 0x16241ea898c8a7f 0x15f42bc83f10f4e 0x72425883ff0a7e 0x12c427183ff0a0a) (w 0x164457943f18392 0x78429e8ca707ff 0x14740e488f309c6 0x248a282c4b107e2)) (q (w 0x28c38a8c790482 0x139429f8a0b06be 0x72427181bd11e6 0xfc428e85230a42) (w 0x168c2bc87890962 0x78428482fd067e 0x1e840e488f309c6 0x15341148223036a))) (q (q (w 0xfc428e850518de 0x17c64c47898962 0xfcc3ca878b0a7e 0x127456f8577079a) (w 0x1e2427c83070b16 0x14740e488f30f36 0xfc4290834118de 0x2b7a282c5050962)) (q (w 0x323c18f8ca704be 0x138c0f0879b0a0a 0xfc428e81c911e6 0x17c09c41c98962) (w 0x2d9c16d85e287e3 0x14fe06582648a0b 0x22fa2b9c2790ae6 0xe943d047898686)))) (q (q (q (w 0xee457487f29247 0x2e3e0e487a295e7 0x2ece2d385a50f3a 0x2f9617d8367072d) (w 0x70a5fcc4ff0ab9 0x1b1431782f9000a 0x12f40ea84f10d86 0x1c540c08796800b)) (q (w 0xdfc1cb4947928e 0x326629d85e0986b 0x147a674c6ab094d 0x11f42544ceb83e2) (w 0x12a4247842899df 0x33ce18c8a6e99e3 0x290a2cdc59b060d 0xb742f04cf58836))) (q (q (w 0x10da67bc38500e2 0x2d3267cc2fb0602 0xfec2d04cfb881a 0x16864a38c8087f7) (w 0x12da3b2c0150ec9 0x58406744b78986 0xc7e263831e819f 0x2c6237fc3010dfd)) (q (w 0x13043764b199382 0x19e617686788ddb 0x1ffa583c9cb160d 0x6dc28247ff82f6) (w 0x2b7617d8adc8a0b 0x33da627c191189d 0xbec5dc407380e6 0x26fe0bf89be9773))))))) (q (q (q (q (q (q (w 0x327a039c38300e5 0x168c2bc4383901e 0x9c5a74c8195be 0x2c0068132969f) (w 0x33de2d78810993f 0x2be647984b115f1 0x1ce267ec6b3094d 0x2d0a67fc861074e)) (q (w 0x131c5924b438686 0x131426385569a03 0x137c5d185089a07 0x1cbc1d488569a0b) (w 0x34261d487369a0f 0x2aea685cac90951 0x81255dcc651302 0x319628e851b00c2))) (q (q (w 0x1a3c03082170409 0x1b242784d0d9332 0x343e14085c48d93 0x344628e8c6f0a99) (w 0x3c00980150ded 0x32d42714d139152 0x34561a18444996b 0x27a268bc3430a29)) (q (w 0x2b5268cc555070a 0x150c2ad4d1b86b6 0x10619f80409a3b 0x1f32368c6d10a29) (w 0x293a2cec5430b3a 0x540cf4d1f891e 0x3486261800f0026 0x195a691c0150331)))) (q (q (q (w 0xd042214d258c4e 0x329665287149a4f 0x17c2694c3d10aed 0x307c3394d2b81ca) (w 0xe9c3cb4c1f8746 0x104c19a8a4a9a5b 0x107421880fc9497 0x34c629185529a5f)) (q (w 0x2d262208b490b9d 0x1e7a699c4f70ab9 0x34de3d18d358392 0x34e615382ab1a41) (w 0x34ee02e8061147d 0x1d5400980150e81 0x1be269ec755001e 0x227400a8013001e))) (q (q (w 0x8bc31c82e29a7f 0x54007819a9a83 0x4c00787b89a87 0x1dca6a2c855002a) (w 0x56449c8d47822e 0x7e462489429a93 0x131426385549893 0x7e408b877a9a97)) (q (w 0x18644b482b70572 0x16242e24d4d9a92 0x28860fc8a209a9f 0x3546428834310ed) (w 0x1f026a3c1271a8d 0x354e37a87c508be 0x4c00a800f0f89 0x47409387629aab))))) (q (q (q (q (w 0x1e2c07388069aaf 0x24ac49c4d598e8a 0x4c00b4d5b845e 0x35564458d54802f) (w 0x4c00a800f0dbd 0x5464e4d5d9136 0x357e1a08512993b 0x31126b0c07b1ab5)) (q (w 0xcec5644d6387a2 0x35961e88451147e 0x15326b3c23f05cd 0x7542784d69870a) (w 0x28a45b34d6b899a 0x35be04688509adb 0x2baa6b8c08d1385 0x1c424b4d738d3e))) (q (q (w 0x2f7a6bac14d0292 0x26f26bbc6b50a6e 0xc1a6bcc23d00f6 0x19243774d7b97b6) (w 0x1926136825b0b0e 0x35f651b88d1105d 0x3392560cac11295 0x7941274d7f8a4a)) (q (w 0xaca0f2c0a50142 0x43422142b3836a 0xb0414d86329b03 0x34126c1c5a50b4e) (w 0x81411681af037a 0x1a3c4cc806103e2 0x1ec0ac4d858962 0x7e46b04d87824e)))) (q (q (q (w 0x362e1ad884c9b13 0x19c26c6c6671621 0xa845884d8f88d6 0x2d061688b409623) (w 0x3646237846b0ce5 0x332a6c7c46f1b1d 0x16062e685810b0a 0x154c1d881db0d91)) (q (w 0x8bc00f81c29997 0xe946c54d93845a 0x11ac1d28a2c9b17 0x218a516c45d08de) (w 0xec45164d959b16 0xb9c32f89831472 0x365e03c8a08945b 0x364a6cccba3060d))) (q (q (w 0x21c26cdc5ed0c5e 0x21cc49b85a50962 0x367e1ae8ac29b3b 0x14c26d0c09313ad) (w 0x2b1c3b8437786ee 0x115c22e847310c6 0x368e1ad8c008a63 0x256218ac6770629)) (q (w 0x19de229813115aa 0x2e5e5c985b7172d 0x1c3c15d8acf0a29 0x48c2f24da58c9a) (w 0x36a627985c49b4f 0x171427c8c0b17fd 0x18942974dab90d2 0x21bc4d3855c8a5f)))))) (q (q (q (q (q (w 0x12a26d7c4cb1b5b 0x49c54c4db1830a 0x36ce1a0835b10c6 0x218c22b85310ced) (w 0x11cc3b8867788ba 0x36cc28f85230ba2 0x197432f89631306 0x36d6163817305ca)) (q (w 0x199c2ae82351295 0x15fc18f85cd0e1a 0x12c4291857915be 0x147a6dbc2c71332) (w 0x36ee29b8db986a2 0x36f629b83550a3d 0x1dc26dfc5230d69 0x27a26e0c725181e))) (q (q (w 0x171c33b86b506fa 0xd1c239877109e6 0xe94437434782e6 0x36841ae89589b87) (w 0x5946e088649b8b 0x1d34434817302de 0x2b7c1ec4dc182d6 0x14342214dc78afa)) (q (w 0x267c5a44dc98ba2 0x28244264b499306 0xaec4b5815c9b97 0x373627a855c82bb) (w 0xb3c08b847311fd 0xb6416d87bc91ff 0x331e27b8cc69b9f 0x36c26e8c69f1501)))) (q (q (q (w 0x114c4314dd38922 0x25c26eac113024e 0x117c3f94dd78312 0x9dc13c85de9bb3) (w 0x377627e855c9bb7 0x7ea1fcc3f902a5 0x16242ef41fb83ea 0x15fc6df85cc9bbf)) (q (w 0x3786435886f1b52 0x30461ad8c11188d 0x156c4e68381060d 0x379662e83969bc7) (w 0x295a6d3c11f1b4d 0x123c52b4de788f2 0x21ba6f5c4a91bd3 0x37b611a823f16c2))) (q (q (w 0x37be29a8d0d0ab5 0x1b4a6f8c541060d 0x33940bf8df399fa 0x12c45ef886d0e9a) (w 0x125424387d10956 0x377c29184570926 0x2194434858919aa 0x8d41184df590d6)) (q (w 0x1e40468dca9bef 0x127455f4dcb8fd6 0x177a6fcc2fd0602 0x2042f74dfb9302) (w 0x163c2ef4dfd810e 0x154c19984f09bff 0x1c92700c20f0426 0x3662701c23d16a2))))) (q (q (q (q (w 0x378a6ccc4b10b1e 0x12443b84de387ea 0x381615f82c51bbe 0x8ba703c4910951) (w 0x49c5a44e099256 0x2e644ac4e0b88ba 0x29b41aa8361060e 0x372c0ac81131baa)) (q (w 0x24dc40388691b3a 0x320413384ae9733 0x8dc12a811f0956 0x254415d8da50472) (w 0x2e6443681f90c66 0x115c22e853110c6 0x219c41c85a7172e 0x1fac2b088730f76))) (q (q (w 0xb9432e864d11b2 0x201c43a82c702e6 0x21c24a8c79310ca 0x21cc4a88e0d8b4a) (w 0x1c946e2867692a3 0x218c2398771047a 0x366a33bc53108ba 0x1734436852b03f2)) (q (w 0x236447b89831732 0xb9c2db865d0cbe 0x219c49b84cb0cee 0x1fac14d829f0f76) (w 0x14c422e886308ae 0x21cc3c98173172e 0x25444328807058e 0x363c5f4467790ea)))) (q (q (w 0x19745c583a11b8b 0xadc11b84ae9c1f 0x21b405781f91286 0x19345cc815b02b2) (w 0x23470788d911ee 0x20e42988677109a 0xa6c14f87bb10ce 0x218c22b87eb0ac2)) (q (w 0x5cc4a88b9708ba 0x201c16388730f26 0x21ca298c87510ca 0x14c433bc8710b4a) (w 0xa63 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,564555065922452710034360025104),(17,60452784991338113027678348),(22,116009685147786),(25,5050852365374812762992500056113287),(32,1049431082355728518),(33,1008892084679827514),(50,46),(57,1139523417747366029),(59,544755278406032920444406988938),(62,127008023134343),(94,8117414157133615882380),(103,10551947485558790660121),(107,73751411801025943633633427),(134,1562782060006162458),(135,309519165923766777377276010522),(154,14631010459),(155,7822338331537795268742),(159,133597307232307),(174,18136064199188363872485390),(203,194621209362531),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(221,16242262243),(225,1324114368224616454),(228,133606435250206),(230,126455112851590),(242,8855211862487154671756),(244,118211392708743),(245,16108036281),(253,17780452848009533727295386665674227718),(254,76171514199766513923948765),(255,2150183021712667094620374800023562),(256,10994736881380184383498),(258,11544125578),(296,16107577488),(297,986402131606552718),(301,1378164161628233746),(304,113812943519879),(306,133052988022930),(319,1135043461982617785),(345,136351858401432),(380,14499591248083033849922),(393,12027736546106405347334),(394,15053002578592818323462),(399,8892398125847945208020),(405,8486470663288824971407),(406,126458200121478),(414,129206509478086),(419,22747329099574884451684448713766137851462451429407),(420,12175256455500821782538),(421,12175328513094859710474),(422,12175328519691929477130),(443,2515288693821595332952751874785324),(449,98967590600762),(453,1711498158918238300),(475,626472622208501129055070486728),(477,2028466291749516060052333485178886),(482,12470512451469814947858),(485,8412683687543608770707),(504,119860391796882),(508,8117526762517664342156),(509,134706416558269),(511,139104530219189),(532,125359426732185),(549,1053962173465329865),(570,2028478672963555933725056765018140),(589,1135030266232520860),(590,133605831188693),(594,1139543211507310793),(599,34458075442046894512341010),(601,15705358563),(602,16242229475),(603,1090000867430719627),(620,1139544860976062652),(627,13577348635934797389872),(629,9335137995815588044944),(630,13577348635934796931113),(631,7627077364375599745628965194629160),(632,13282196222757367775272),(642,9335151509361906786461),(643,623996742093032377857938645192),(644,1117024664621220008),(663,2271899778577775211286597128749090),(664,9298276029016866209857),(665,13429788193594314162220),(671,133055068405939),(676,9335151511563211866284),(677,9298244509318241878237),(678,1135039063399170220),(680,1135039612953878729),(687,9335174031210213761239),(697,16443400371),(704,517249969361699591696479483595737455198242),(705,12684976266),(707,13724918087124272185396),(717,9335156008563756302517),(718,76473708765689468830515373),(719,131956429406352),(720,15033565217),(721,1135043461982617780),(728,1751966233396035670),(735,1121531012893655225),(745,1139547611097038878),(747,127008760782983),(754,14351864145614343323654),(755,120410415939723),(756,14499438098204019736582),(757,14647012050793696149510),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,3023169),(763,3514655),(764,3547451),(765,309519165923766794971811274812),(766,3318029),(769,3481873),(773,3449113),(774,3547417),(778,3416349),(779,309517654212945806846964482062),(783,74957828291418468139728920),(784,3547423),(785,14499591230488700059682),(786,14647165183078376472610),(787,14794739135668052885538),(788,1801505829297111126),(789,1765477032278147158),(790,16309330098),(791,3186983),(793,155186539809360769894013406616960666820642),(794,14020610932255106760753),(796,2629935),(798,3481903),(800,3547439),(801,262466865186225991416331452422),(802,3219763),(804,4427745561524495081490),(806,3383611),(807,2580783),(810,1711498158918041660),(813,80273610948675),(819,3547457),(820,3187043),(821,2028448957264014187361744988487686),(822,1819520227806593110),(823,14647165200672710262850),(824,14942313105852063088706),(825,15052993570294320398402),(826,3318087),(827,136355683942486),(828,262473514573395310948597170186),(829,3219787),(831,3318091),(833,3383631),(835,3481935),(836,3514703),(838,940939013525403965817992208413),(839,1094504467595583690),(842,3383639),(843,3449175),(846,13356005721448725102666),(847,2842911),(849,9150666051479402201286),(851,1139547611231568050),(852,80273610948709),(855,8966104026352293486731),(857,3514721),(858,136905372827879),(860,3219811),(861,3285347),(862,3285357),(868,2434149150677748454006948261855266),(869,1058466873409249419),(870,2973999),(872,1562807901146923050),(876,80273610948638),(879,1035908187906162790),(881,1139544862318485724),(882,1089951383434608754),(886,297140974714950986839901093940),(888,1080944184179867760),(889,1837534626316075094),(890,702641815480746012),(891,1116972981198831736),(892,1053922586415644778),(893,26296350451642499535708185),(894,3449209),(895,1013423729370775712),(896,1292568831210225696),(897,127008761372807),(899,1139547610225057952),(900,1026942225236975816),(903,3383659),(908,1099011915446534354),(928,684627416971264024),(946,1026919683100868776),(947,8892375604000712196296),(963,2434178864865468816020628893401122),(964,9298212923638247186507),(980,9298240006267967611082),(981,103915862712458),(983,80273610948666),(985,80273610948672),(986,11806208973589243494429),(988,927821796849270862),(990,963869287847886934),(992,981864992377716826),(994,1008886590141939808),(995,96718529974002585207808025),(996,1414228693312036890),(998,1139544862318100653),(1000,9003105606939157643476),(1002,132505983885488),(1004,12765628834750780792858),(1006,76473708761179824573751496),(1008,1135006073687965820),(1009,9187505489283326247058),(1012,136905641304300),(1014,4612172460519632371744),(1015,136355549880497),(1016,8412701704141342859417),(1017,12765561280206010277917),(1018,614091710584585833374241325254),(1019,37782510941170765541015584),(1020,4612122903329129103389),(1023,563003284097728541),(1126,13429788191944845393964),(1127,133055538421906),(1128,9664602161),(1129,1117005965339533409),(1130,1117015866715603057),(1131,1117024664017289336),(1132,3383583),(1133,2629919),(1134,113813010866315),(1135,101716705247376),(1136,11806208973588706623517),(1137,10551947470165694996502),(1138,86447346669357241903620118),(1139,94017909022854),(1140,12148105354),(1141,1292568830941724704),(1142,76171292834334579537576138),(1143,1085494517682217095),(1144,1008859099196284955),(1145,1094503917638443206),(1146,125358755643545),(1147,3383599),(1148,1035947767907999771),(1149,1589788262728417302),(1150,13893189647),(1151,37782510797047329315872797),(1152,1080990364070625377),(1153,131951059804190),(1154,2028448957264014187371642338213922),(1155,1058466873409683663),(1156,968389932254576791),(1157,127008023109834),(1158,1094503917571096746),(1159,34156139382775536758947882),(1160,113813078196363),(1161,13892804747),(1162,120960977592459),(1163,129206509478030),(1164,9335079442422691332250),(1165,1117024658647875681),(1166,2515288693821595256373964144181282),(1167,1117015862554853489),(1168,76473524293741835720483018),(1169,131947905540126),(1170,113812742398087),(1171,11806425149669892284448),(1172,8855419025868775497821),(1173,2482463),(1174,8855139778499468304443),(1175,13892698183),(1176,792347517355601883927392223264),(1177,79172421296192),(1178,15436791929),(1179,16644882646),(1180,10551947470165694996494),(1181,86441775180659589822799886),(1182,14020088505352482938909),(1183,1080956830509564006),(1184,990912328101912715),(1185,11142315338119512449038),(1186,1360145914559447054),(1187,123154966519841),(1188,1058470721632542810),(1189,11806479192865622130736),(1190,1364608281359892494),(1191,1445688469694529562),(1193,139104396075240),(1194,19647258394216945615552526),(1195,3121505),(1196,963850593868234838),(1197,3121473),(1198,6235720156976914792584),(1199,2892097),(1200,707150362641645626),(1201,3383643),(1202,3579082731498653696032),(1203,2842939),(1204,3416379),(1205,2580767),(1206,3121499),(1207,1134987379708313724),(1208,1139536065151107225),(1209,1139536065151606984),(1210,1139531116141191322),(1211,139103322202272),(1212,1445681871819423758),(1213,16980418716),(1214,16980418780),(1215,138555109851260),(1216,1139536064883155144),(1217,3416445),(1218,136354475982944),(1219,14315123807345938333762),(1220,16980418748),(1221,16644751418),(1222,16644751390),(1223,3579082717203525926944),(1224,626472924476876542457211945160),(1225,16644980800),(1226,16242098240),(1227,1139547611231699122),(1228,1094504467595583658),(1229,19647258394225192422604814),(1230,2892111),(1231,3416411),(1232,9298280537558256320614),(1233,127008023109774),(1234,2744607),(1235,9187528005075795230806),(1236,139104395829424),(1237,309517654212968340240143351840),(1238,113812742209670),(1239,109411771653769707727052827),(1240,113813211955339),(1241,990912328639307915),(1242,1134992872366907451),(1243,1035913683047817277),(1244,1089956879381569597),(1245,1139539913509396685),(1246,19647110820264355939139598),(1247,4464548965583463874585),(1248,16309330130),(1249,14508844000472858901004302),(1250,16174620839),(1251,16242098279),(1252,126454307012635),(1253,16711983288),(1254,16174882992),(1255,3481969),(1256,1562766664964194318),(1257,1135030266030686301),(1258,129206173802669),(1259,127007485706375),(1260,94905289007684416478355482),(1261,11806208971939372072977),(1262,19647110820272602746191886),(1263,9335151511563212128460),(1264,109416679050661412314103857),(1265,118211392684167),(1266,37783211921949166198521888),(1267,3121515),(1268,1135039612953886924),(1269,113809588076679),(1270,136353804820632),(1271,2028404384168011861222355525255174),(1272,16175169585),(1273,11142315338119445266446),(1274,16175136877),(1275,1855518784631472160),(1276,19647258394225192691040270),(1277,309504657042845805770052993038),(1278,1418669620776534048),(1279,16175136817),(1280,1418669620776599584),(1281,136347495784491),(1282,3121467),(1283,129207784136843),(1284,129207314800782),(1285,129207784038539),(1286,1053911039865626654),(1287,1139543212648317098),(1288,963881380461854798),(1289,9335079442422691348680),(1290,34156139369243293977493518),(1291,118211393175753),(1292,3481963),(1293,32342381569829139229523994),(1294,139104060407989),(1295,13355929156954310008879),(1296,32644945066126123295170586),(1297,3416427),(1298,127007486189710),(1299,139102986403949),(1300,132506990731465),(1301,123159127916602),(1302,1393950400318465135298120220238428231199621130),(1303,1058466323049865370),(1304,1139547609688088764),(1305,7416487435123968778406),(1306,131951059542065),(1307,1080943079768596527),(1308,14020088508102268911676),(1309,68917073721256414755258518),(1310,125358487208136),(1311,1094495120404332698),(1312,1058469622188712090),(1313,1026944424931451080),(1314,1058469622188753101),(1315,702630265642000443),(1316,118211594215559),(1317,8412710711340798935190),(1318,9150670557827942875336),(1319,125359426822348),(1320,103915929870492),(1321,968389382498336903),(1322,1026941125658214554),(1323,136904500322508),(1324,125358554316999),(1325,120410617782426),(1326,58828167438379),(1327,1026942225236984008),(1328,136905574113449),(1329,136905573728361),(1330,132506990739505),(1331,16980476117),(1332,8043744272225300602907),(1333,117661570228358),(1334,1094498968963555482),(1335,129207314800838),(1336,1139544861244612796),(1337,118211594494102),(1338,1445681871819456526),(1339,157786428899360),(1340,3579082699059637731350),(1341,129206508961931),(1342,98416760938634),(1343,10551929440923711389721),(1344,104576031414278396255133725),(1345,309504657042854804172140847118),(1346,1099011915513651410),(1347,1292566082363932698),(1348,282270278151781429998077952006),(1349,8634067138824709456076),(1350,11806479192865420607517),(1351,109412682498185),(1352,136905372786864),(1353,10551803340134145040406),(1354,564565645462391544464620978314),(1355,1040449725517127830),(1356,12765709902292852490266),(1357,113812742398096),(1358,190771777732640),(1359,3579082731498653351962),(1360,11585118263981107462170),(1361,1044962120431968425),(1362,1139539913509298381),(1363,1418702609883824188),(1364,13893156879),(1365,626472924476876542457144828104),(1366,1139544311555875029),(1367,123615100291544634567647238),(1368,1053962174002225353),(1369,132506655146153),(1370,5903665248452677296264),(1371,126455716831366),(1372,228704928890912),(1373,76473524235186243129000075),(1374,1121529913046376658),(1375,626472924366164552817562976456),(1376,309517654212968340240143417392),(1377,113813010653323),(1378,11806479223652350337056),(1379,1094495670428213395),(1380,125359158288584),(1381,1040449725315375251),(1382,114859759342597481028821024),(1383,120960976511003),(1384,117269494144196338226946082),(1385,11584825526706189361181),(1386,13893189767),(1387,11584848044704326213661),(1388,13893156939),(1389,15101296673),(1390,1035948325181448397),(1391,133605831123122),(1392,1035945575932575944),(1393,1139547611231781084),(1394,9187564043226314367183),(1395,1135039612953886923),(1396,3514715),(1397,12765709898993713274909),(1398,136904701657257),(1399,76473745663678469782593736),(1400,129758144356491),(1401,15828256725347812728861),(1402,136905506963637),(1403,11584965138294637936671),(1404,73450914556265487358607560),(1405,8560329705974331457736),(1406,127008761307271),(1407,129758143275051),(1408,9187564043225576104141),(1409,1058472370632253645),(1410,71032878431571747421151432),(1411,9187577558973266985127),(1412,2312407645893552182416986062536710),(1413,136905506832565),(1414,9187487472685860585657),(1415,126458200187082),(1416,11806461196059701379097),(1417,12765561280205473407007),(1418,74961665925842512922607814),(1419,1058466873409683661),(1420,9298276039463033012434),(1421,76171514199766513722491084),(1422,544759813907237043329574289551),(1423,113812742193227),(1424,1085497268340605101),(1425,1099011914909573333),(1426,8707921672962785788108),(1427,626471413208890032881827225804),(1428,1139544312227045589),(1429,130306826453197),(1430,1414228693312036906),(1431,15101239456),(1432,9335151509363786260680),(1433,23879015370781403396653070),(1434,37781330205425513064038426),(1435,8634116677871190270156),(1436,1053962173465329862),(1437,1139543212648267957),(1438,9335169527061367455956),(1439,8296213655892576140887563882840074),(1440,123617277192009961460531234),(1441,37782916841612276182507549),(1442,104576695564619044209549341),(1443,1139543212648333516),(1444,1032515441575152628765896966170),(1445,544757697290793403921059741836),(1446,119861130453143),(1447,118211594018951),(1448,123709823361169),(1449,123708816728209),(1450,134156726722611),(1451,10588994084000791658528),(1452,1062978719844114637),(1453,7383693401798483610300883088785451),(1454,122407096840658888262115334),(1455,3579082717203458818077),(1456,139104396075184),(1457,12765628834750780817487),(1458,16617053865335653605904364094353457167),(1459,1139536064882999453),(1460,9335115476166841434269),(1461,1085497268072374471),(1462,7343049349592778218679346689310730),(1463,13355924648406880313355),(1464,1139547061408858332),(1465,8892398125847609508040),(1466,14020088509751939129436),(1467,1085494518957547718),(1468,1085494518957662409),(1469,1121523315976626377),(1470,8966203116541158547657),(1471,132506990485703),(1472,118211594543239),(1473,70124486732194071539032209),(1474,127558852591785),(1475,623996742166823858302160109778),(1476,1085496717980950733),(1477,11806479192865622065184),(1478,7564079388915934544008),(1479,129208119345182),(1480,209463475404832),(1481,4612208489316651335712),(1482,1044962122311327951),(1483,37783396411922745173442592),(1484,389324238754630366598981327228675945660447),(1485,1085494518219423945),(1486,1058470172011749515),(1487,127558852665479),(1488,1139544861982810317),(1489,127008761258150),(1490,1135043461982617789),(1491,73450951463264434129682638),(1492,139104396075209),(1493,1058459725510049963),(1494,63475173277808086433841299),(1495,8929215044004330766538),(1496,8929282601297611768013),(1497,15771574302),(1498,9335169527061703000269),(1499,599233709292125307270466224332),(1500,76473487400253688167121097),(1501,1026944424931295389),(1502,127558852591751),(1503,1026942225773822109),(1504,101166211055667),(1505,129207314849999),(1506,1139547611097555175),(1507,1094498968963268755),(1508,3579078213603831447581),(1509,1139544862318362829),(1510,11806208973589042167833),(1511,1139547609218121885),(1512,136905574121529),(1513,132506923630797),(1514,1085496717980852429),(1515,9187564044325960188108),(1516,136904500240588),(1517,1121523315976560841),(1518,1044962122311319758),(1519,136904500150425),(1520,14362140702),(1521,1139539913106604205),(1522,8634058125027780444298),(1523,11806479192865622130720),(1524,122105197422654854925770786),(1525,139104932921525),(1526,10883876259756947619846),(1527,16309305557),(1528,1139540462862180509),(1529,1139539913106366621),(1530,133606435250389),(1531,8929215044004330725581),(1532,136905372336297),(1533,932356186828841099),(1534,1085497268139040913),(1535,119861130453138),(1536,120960977551507),(1537,1139544860908757149),(1538,616566985867709920896671506464),(1539,1103511116020621519),(1540,9187564045425740382433),(1541,8412701696994047139994),(1542,193528878342176),(1543,1026944420635943057),(1544,129207784661199),(1545,129207784562827),(1546,127007486197961),(1547,1058472920723677391),(1548,8596975459854200217740),(1549,139102986313901),(1550,8265136760399987286172),(1551,18777373889420107560892317077718048802),(1552,34458075464564892649193490),(1553,73450914551760238463795404),(1554,94905289007702009469853725),(1555,10551947455322220896270),(1556,8523422699330979070151),(1557,626467483757186866425871523994),(1558,19647258443765338347929626),(1559,98416425255046),(1560,8486470663288824971398),(1561,69521315270132641979064454),(1562,113813211955341),(1563,1094498968963571890),(1564,1094498968963571893),(1565,16616688737389691836617105506075492358),(1566,8043465016613079097377),(1567,11806208973588706598929),(1568,601703845423247139973876596883),(1569,968391031765778567),(1570,8412701704141543784598),(1571,129207784521866),(1572,32644945066125572801159182),(1573,127007083511974),(1574,1040455773166624934),(1575,2089335797133173826439968242941962),(1576,76473561110659443088392348),(1577,9187568547372878684306),(1578,1950085030084952102),(1579,125908511481958),(1580,118211661652110),(1581,1445681871819456550),(1582,1630414672719790122),(1583,69823878784448976383066262),(1584,96718677547955175890878481),(1585,1089992620221554834),(1586,129758144512172),(1587,1121528813870399654),(1588,127007486189734),(1589,76473081513331774044364999),(1590,136905372827849),(1591,129207784546474),(1592,79172421148730),(1593,113257281757248),(1594,131956429406272),(1595,1080943082923106383),(1596,113259361722383),(1597,123152886259776),(1598,131947905540160),(1599,7563957791726800871560),(1600,9298276039463032750258),(1601,981853444753825822),(1602,125907906732129),(1603,1080990369439334479),(1604,113260167282715),(1605,131951865233435),(1606,1585335794820972573),(1607,1085496717980573866),(1608,131956429406238),(1609,131956832125040),(1610,113257281757214),(1611,963883577539043414),(1612,1139539913106628796),(1613,113253993013263),(1614,8929251051358054056050),(1615,10470252679),(1616,79171347406906),(1617,113257281757242),(1618,113259362263070),(1619,98967590600734),(1620,79172421148702),(1621,98967590600768),(1622,113259362263104),(1623,123154966913088),(1624,79171347406912),(1625,69823103782471361639809159),(1626,8523413693231168536710),(1627,1094503917571063974),(1628,1094503917638443174),(1629,131951059804224),(1630,995415378779332754),(1631,79172421296186),(1632,131951059804218),(1633,1080983763846643791),(1634,1080983771161567322),(1635,9335137998015349260457),(1636,224308023312483),(1637,4103500470843292901774160405783952673166688290),(1638,73450730012249808406995078),(1639,131955220553792),(1640,990912328102027403),(1641,1089950282312196193),(1642,1139547611231781052),(1643,2957607),(1644,117660160565278),(1645,932325396946477086),(1646,1085466478122246174),(1647,124825538748690652589318155),(1648,1121528814205984944),(1649,111610900471954),(1650,13355929156955920621615),(1651,133606435250377),(1652,226505905635360),(1653,129758144315435),(1654,65894353330339971014918343),(1655,123709756276893),(1656,1026944420837302425),(1657,1058472920723611849),(1658,1026944424931451095),(1659,15435751482),(1660,123159665287320),(1661,14631461015),(1662,235851754471456),(1663,1135020365459718241),(1664,8671001163217602461900),(1665,16175112368),(1666,9150666051479267508390),(1667,1035941173657477222),(1668,1116971880479072335),(1669,1026944423723335840),(1670,1094504467595583665),(1671,1121523863249158325),(1672,9298240006267967209642),(1673,1116991675178483832),(1674,12765628834200420999194),(1675,13355924648408021327914),(1676,1135039612953886861),(1677,129207314800775),(1678,139104395591853),(1679,1026944424931418269),(1680,124806650757288),(1681,68915413320611904489603206),(1682,11695686131284848214050),(1683,1558357077675171866),(1684,1099011914909573335),(1685,1012654900665982928595003260938),(1686,123150604156945),(1687,1121520012408012934),(1688,1657454962584387632),(1689,132506654736553),(1690,133606165790750),(1691,127001244287006),(1692,136904432885932),(1693,1094495120404078731),(1694,810742502202212376),(1695,1053941280395296874),(1696,19647258430254539801444366),(1697,8412526040113959207050),(1698,927840490828922958),(1699,981870484633411611),(1700,86446239585456102966550542),(1701,1974501),(1702,38884340828257813667862648739894386702),(1703,1139547611231748280),(1704,8265123242997524987979),(1705,67707889381477186628796509),(1706,1008905284121591904),(1707,85768014356507),(1708,117657945194519),(1709,225322920576877649162462814222),(1710,1035926881885814886),(1711,1630414672786972714),(1712,225322920576877649162462814225),(1713,8966144560948835467414),(1714,8966167083895043580058),(1715,11806425149670160719904),(1716,1135039063398908045),(1717,1621361843598065703),(1718,76473450484245344259121309),(1719,8265069139324829949967),(1720,23878056036510077672480790),(1721,10588994098295986184221),(1722,41875225666782005104206695762565955729),(1723,9187564045425673273497),(1724,19647110815760756311769105),(1725,75264155693717694021492940),(1726,131951059410991),(1727,109412398870107956040917039),(1728,27808651491857247890653210),(1729,2454436501159933558788927737159714),(1730,6125901792013389058371242980409391),(1731,86441553675605619815735313),(1732,264946673646399610962649014289),(1733,71032472540145677069197398),(1734,15975317252734481530905),(1735,122408351372412926619615298),(1736,123315045737123898500644930),(1737,91284746525813397331984424),(1738,71032288023115864975556694),(1739,129207314800655),(1740,626471715551029907880077263014),(1741,50180425894263872336332128754988285986),(1742,1117021915439611990),(1743,120410415964299),(1744,127007485730951),(1745,1058466873409659027),(1746,1022604971449958754996294475818),(1747,117570471193471488694116358),(1748,1121530463808970936),(1749,338961783592892670102284983832972620873814),(1750,9187442415792154263638),(1751,9187518997880835539030),(1752,123709823361177),(1753,57493877713855375860888194889378390047),(1754,2709860442607424160824096706160303961717276703),(1755,40380189014582940190043355682095718456),(1756,1062978718568915114),(1757,1085496716705767594),(1758,1085496717511073962),(1759,136905372786797),(1760,963817603619627039),(1761,1080981564823355471),(1762,170157800778040553344717729201773397532706),(1763,8966135553199758000274),(1764,7708172341677700124820318760296474),(1765,8670956120615399186447),(1766,132506654941360),(1767,9335016375532414804054),(1768,86744375574962615928217629),(1769,139103321694361),(1770,66498816195042559985442843),(1771,1139536065151049873),(1772,12765583798204147130397),(1773,139102986346675),(1774,136905372541104),(1775,1139547611231649980),(1776,7707932208211519194690174132600892),(1777,132506453778608),(1778,13356375032561088086058),(1779,1121521666642125019),(1780,1121521666642124957),(1781,1121521666641625245),(1782,76473229024157542409183279),(1783,1139544312562671847),(1784,9335137999114659856584),(1785,199567870754848),(1786,2821383229231421243727077616628822230138576943),(1787,1360184397399375886),(1788,626472924476872042156656443605),(1789,9335151504965135564988),(1790,122406174417886809864421391),(1791,1139544311153205436),(1792,911232676665532739478851264552),(1793,557139516494413504281762471983),(1794,5132066197313982276875049620709435),(1795,139103321718941),(1796,1292559484488859662),(1797,8458366497383650357368226083987487),(1798,133055269249110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254609387c91c15 0x382e32e865f0c9a 0x1ef2707c3431625 0x2c2a708c2a70556) (w 0x13f418387bd079a 0x157429c853709fe 0x2c4a709c8690ab6 0x17441a0870512c6)) (q (w 0x156c27e852315c2 0x30145c582350aba 0x5cc163845d1c16 0x85c6da4ae190ca) (w 0x2c3a6dac8071c22 0x38562a78de10996 0x36cc70a82971b69 0x197c4c1865d12c6))) (q (q (w 0x201c163823505ce 0x13446f24db382e6 0x250c435822d00f2 0x36cc436834703f2) (w 0xb9c32e88f70e1e 0x21940b982c7046a 0x21d429887930fd6 0x162c5914347900e)) (q (w 0x2b7427e83071647 0x36b426584b30aba 0x2b8443183471c26 0x21d440388690a9e) (w 0x147a1a3c7930a62 0x144a570c2170446 0x7e42928cdf145a 0x8fc173865d0e1e)))) (q (q (q (w 0x148c5604a2d858e 0x7c46ea851f08ae 0x197446c8d4102b2 0x21940b982c705ce) (w 0xa542ba8a2e9583 0x38408982970a42 0x56456081bd03e2 0x365c11889f902b6)) (q (w 0x218c516886d06b6 0x197470588d911ee 0xd1c437823f05ce 0x21d416388671072) (w 0x21943c98173100e 0x2e432443478fd6 0xae422085cf07ca 0x18644b4899f1306))) (q (q (w 0x350622e81271272 0xa641c783411581 0x18a40768c4f09a6 0x47c01080090c0e) (w 0x23dc34181590462 0x19740fb81f311b2 0x20e417389f912aa 0x213404687bb10ce)) (q (w 0x1e4c0b987eb068e 0xb1c29885b30ac2 0x18a6403886510ea 0x218c31482351c25) (w 0xd1c426808d1a82 0x15843c981730fd6 0x21d416385310b66 0x2f5a314c80710ca))))) (q (q (q (q (w 0x15162ad855d0a8a 0x12cc57a87bd17de 0x2fe46d684cb17af 0x8d42a7853110d2) (w 0x7e40b982c713f2 0x219443a862910da 0xd1c426808d100e 0x21346e187eb0f26)) (q (w 0xada1a3c865068e 0x2d4610462983f2 0x36b26a0c2bb056e 0x3844714db38b56) (w 0x370e03780a49b6b 0x53c25a84571809 0x44c08b8771191e 0x1c940c7807b02b2))) (q (q (w 0x92410b821f0442 0xd1c29882ad1c22 0x197446c87930fd6 0x21d4163823505ce) (w 0x3782110c821100e 0x197c4c182210b56 0x21d4163823505ce 0xd1c4388531100e)) (q (w 0x36b2110c86f1042 0x14c41108c8f938e 0x190a110c821068e 0x21c04080b10756) (w 0x238c58983a50572 0x236422e81271272 0xb9c32e89630c9a 0x2b02321c2c7047e)))) (q (q (q (w 0xa5c1d2884d1b2e 0x142c32188631b16 0x201c43a823f0f76 0x36aa560c8650fd6) (w 0x28bc3b880cb0ae6 0x44c08b81bd052a 0x56c0ac823101c2 0x23dc46c85311b2e)) (q (w 0x362c1a389c710d6 0x218c16382e70cba 0x219443a850b0c86 0x325c11f87bb100e) (w 0x1fac43282211582 0x1c92110c7931042 0x8d4124894300f6 0xb9432e8db311ee))) (q (q (w 0x21d416382971c22 0xd1c4388531100e 0x260c6f0457390de 0xb1c173865f138e) (w 0x2b061a08dd48c87 0x15cc3218235191d 0x21b41a3853110ea 0x21b451687eb100e)) (q (w 0x219c41c87930442 0x1fac43a8865100e 0x5cc3c942219042 0x21944108221068f) (w 0x273455583d88443 0x15e42bb8bef04c6 0x2562298c8690b12 0xcec5b3457381de)))))) (q (q (q (q (q (w 0x1672321cd4f1bbe 0xa522cec7bd043e 0x12c41ff4aab837a 0xaec57f8442992f) (w 0xb9c32e864d12c6 0x218c5348771058a 0x115c434898116ce 0x208411a8a2914d3)) (q (w 0x201c59d8b610a6a 0x13dc4a94aff8442 0x2bfc5b08def0b3a 0x177a2cec221126e) (w 0x2eac3474aff88ae 0xe94291884d1332 0x2eae33189cf0aa6 0x17842ef853b1b31))) (q (q (w 0xafc162877116ce 0x2e8c2728bab05ce 0x21a43de81c709be 0x325c258823f100e) (w 0x18fc22b8cfc9757 0x7c410c822d0bc2 0x14f46828999037a 0x8fc2588bab035e)) (q (w 0x167449b8e0d10de 0x1fac110882110ca 0x19ec1a4459d90e6 0x1454318836d071a) (w 0x1c3c66f8d931792 0x1dc432e829f11ee 0x373c17389f90c66 0x7e43dd8839057e)))) (q (q (q (w 0x37cc672436d900e 0x17742ef852308ae 0x16441ff84ab06da 0xdb62b088070362) (w 0x197438789f519c9 0xdc4299438d85ce 0x288c1b8cce50a2a 0x1b743188d930c76)) (q (w 0xe3416185f30c46 0x13dc0e384df0956 0x360c1b687bd039e 0x21943dd88671072) (w 0x201c0fc88730b8e 0x35021b6c54f0996 0x18cc32e829f0c9a 0x1dc21c6c1f905ce))) (q (q (w 0xafc16285e11ada 0xdb41038543071a 0x21a443388390ac2 0x132c40388730f76) (w 0x12ba1b6c8731c1a 0x46e15b82bb0236 0x46c3288a1906e1 0x17cc25587710dba)) (q (w 0x219c13383ff05b2 0x201c0fc85c70f76 0x150452f411b8ac2 0x46c2bd85dd0bbe) (w 0x34cc3de825f0b22 0x46e6e6854f10d2 0x177c2a0858f060d 0xb143b88b670bc2))))) (q (q (q (q (w 0x46a1b8c869057e 0x373440383711a3a 0x1dc408b87928237 0x46c7064371900e) (w 0xdb411a8239046e 0xdb649b886d10e6 0x14a42dcc5b90aa5 0x16944e7838d0c66)) (q (w 0x19ee11f82e70cc6 0x148c4facc0d0bc1 0x288c3598ce514bf 0x65c6c9863b0c7e) (w 0x17cc31186c10c62 0x2c7a360c56103f2 0x12ac5b385150632 0x6f42918d050bc2))) (q (q (w 0x8b4276884d00f2 0x1c3c4e783a51286 0xba432e866311ee 0x21a436081cf053e) (w 0xb0c15f823f03f2 0x19ec16287710582 0x201c439886f0996 0x383441c88670f76)) (q (w 0x1674436893706da 0x884432882110e6 0x115c4c7436d8fd6 0x14d466a8ae3057e) (w 0x81410b8d1c89db 0x12d4507851b00c2 0x2d82276c53509da 0x265a276c4ed046a)))) (q (q (q (w 0x19744e3864d165a 0x1f34708459d85ce 0x271c43485890c86 0x167415f82c50ee2) (w 0x271a360c80703f2 0x14c636082350a62 0x21ac276886d0966 0x1bca360cbc509db)) (q (w 0x137c2f881bb0ac2 0xadc0de801f016a 0x193466f822d0576 0xb9c4fc865d11ee) (w 0x1ef23e6c1f90996 0x8d467085431a66 0x201c3dd88390f9a 0x21b42798beb0b66))) (q (q (w 0x1ef42a186b4965b 0x1dc46fa81bb15da 0x1b0459682bf058a 0x13b426584f317d6) (w 0x2b8a276c865100e 0x263c2a984570a46 0x2b8a360cd4f09ca 0x1b04708853d181a)) (q (w 0x21bc43585ab10e2 0x19943598663139e 0x2eae43282bf05ce 0x384429e82191331) (w 0xb9c33189cf0d82 0xd444264d6d857e 0xc1c1d28073070e 0x138453383fb066a))))))) (q (q (q (q (q (q (w 0x6c427d81c70b8a 0x35b44348251049e 0x13b4437823f1756 0x208443282210fd6) (w 0x1c921fdc36d1c22 0x28cc1da8437007a 0x71c27081ef14ce 0x176a01ec86509f6)) (q (w 0x2fac2cb84f914d2 0x2eac1fd803d0f7a 0x1fac276886f047e 0x384440388210442) (w 0x298c2a9403d86da 0x384401e85230baa 0xafc1738663139e 0xdb4276886f047e))) (q (q (w 0xf641087eb0442 0xae42b58dd91b29 0xb6c4ea877106e2 0x2eac6b68871007a) (w 0xb9c32e864d12c6 0x8fc4328807057e 0x20841b684ed10de 0x21c201ec2210fd6)) (q (w 0x198c2d589cf0d82 0x190c4e341ef85ce 0x38440f782c50ee2 0x21ac432880710d2) (w 0x14f466a89c683df 0x21bc11f886b03de 0x31a421b41ef89da 0x1ef42ca8bdf038e)))) (q (q (q (w 0x154c2728beb0b8a 0x21344fa85230a76 0x19944e786b3074a 0x384443288690cc6) (w 0x175619a84e087f7 0x29a43de84f9038e 0x201c2ee85e10b2e 0x71c2ea84368bbb)) (q (w 0x17143de859517be 0x1756708886917d6 0x1b061838b671461 0x177429d85d509f2) (w 0xfec17382c50ee2 0x263a1fdc80710d2 0x349c28f45d5847e 0x258c11681f1056a))) (q (q (w 0x1adc35581bd0c82 0x218c19a84a709c2 0x17541628771090e 0x178422b8a6909f2) (w 0xf40f783fb0a7a 0x21bc11f8865100e 0x2084110836d09da 0x12cc2ce403d8fd6)) (q (w 0x4741a441ef90d6 0x145429383a50ee2 0x13ec2b485531b9e 0x132c3e6866d09ca) (w 0x17bc2f5867d03de 0xaec15b801f016a 0x1c3c66f89cf045a 0x197433188f70c9a))))) (q (q (q (q (w 0x20e415f82e713f2 0x7e411f85b30f76 0x1f421fdc80710da 0x16246fc8ddf090e) (w 0x7bc1628771138e 0x8fc434886b0966 0x7be43681f910de 0x273c3598a5f0aa5)) (q (w 0x1f34331866509ca 0x16cc3dd883905ce 0xfec403886d047e 0x15262cb85488b3b) (w 0x37d40dd8aed0f7a 0x132c2ce82c50ee2 0x13b443783fb03de 0xd222cec80710ca))) (q (q (w 0x15a40478515024e 0x17ac33686010cfa 0x149c1d283b50bde 0xadc2a9801f016a) (w 0x337c4e7822d0576 0x139447b864d0e1e 0x27e43e6865d0cc6 0x132c0fc823f05ce)) (q (w 0xd4c05e89588bbb 0x1d439283870306 0x10dc18383b516ce 0x17142ca833517ba) (w 0x23dc32e82e9052e 0x13740de81cb045a 0x8fc432886909be 0x2da2300c4ed10de)))) (q (q (q (w 0x1806434860109f2 0x19743708ccb05d1 0x2e8c360495991ee 0x151c4ac822d037a) (w 0x37d40dd86010a46 0x177416282c10ee2 0x7bc265859d040e 0xf443681f907f6)) (q (w 0x16cc276886f047e 0x219c41c87eb06da 0x219440387bb10d2 0x2da201ec2211042) (w 0xd1c01e41ef9452 0x96a01ec82110ca 0x9543238db70536 0xae40588dfd03e2))) (q (q (w 0x49c47189390576 0x193446c8561058e 0xd1e67383068443 0x372c0ac811314da) (w 0x236411088631712 0x201c3dd88691072 0x8863c984b11042 0x37345f78b730ab5)) (q (w 0x88432e8b8b046a 0x12c4410880710d2 0xdb62da85528443 0x273c6c285230b9a) (w 0x197c33188f71306 0x21bc11f8b8b0cba 0x208440382c70442 0xe32110c93710e6)))))) (q (q (q (q (q (w 0x20e4291852b13e2 0x201c16387bb10ce 0x1604672438d9042 0x8e411b8a190e0a) (w 0xaec59a86510c9a 0x10e21fdc1f9058e 0x12a42288185079a 0x45c4318771177e)) (q (w 0xfec0898793024e 0x19ec4378551071a 0x20e42b0822110da 0xf43dd886910ce) (w 0x21cc4108807058e 0x21d43f589370996 0x2d42110c8731c1a 0x23449c438d88fa))) (q (q (w 0x13b60c38dea87f7 0x16064348d870e4a 0x16764348b0314ad 0x8d42ad853714ad) (w 0x236432e8b8b0b6b 0x213404688691272 0x2b041c745dd8b3a 0x8c41b884d308fa)) (q (w 0x236447b868302b2 0x20844038b8b0cba 0x1e4c0468875007a 0x218c2da83718fd6) (w 0x21ac2ce884d0bba 0xf4410880710d2 0x1e4c3f5822110ea 0x16d62798c088b3b)))) (q (q (q (w 0x88401e88690b3a 0x9542348b488b3b 0x49c2c082b90ee2 0x21a456e8a568bbb) (w 0x18041b8884c8c03 0x21ac4e385dd10c6 0x1e4c11082c7007a 0x197432688d90cbe)) (q (w 0x1674437823f1716 0x208440388750fd6 0x15ac23487f286e3 0x177415c877110e2) (w 0x2aba2eec1270b02 0x25540ac82310042 0x20e42b08dcb0de6 0x132c3f588070f76))) (q (q (w 0x19ee5d88a568c03 0xdc42ee88630c02 0x236447b864d12c6 0x8fc5c5865d0cbe) (w 0x21a43c9859d10de 0x201c43a82c7007a 0x1fac11085b31042 0x16760598b0886e3)) (q (w 0x1dc42ad84690ca9 0x17dc382886f0b02 0x194c3268235047e 0xb1c09382bb166a) (w 0x218c3f581f90f26 0x21d401e8821100e 0x17761b8886d0442 0x1c94701807b1285))))) (q (q (q (q (w 0x1dc423e84a9030e 0x23dc32682bb022e 0x2fe45eb460183f2 0x8fc6d6886f0996) (w 0x180432e8b8b046a 0x21d4163803d10d2 0x21b41108821100e 0x8d43e6468386e2)) (q (w 0x148c43789a719c2 0x158c2b485cd1afe 0x16ac4c182b710d6 0x197432f864d0e1e) (w 0x16cc16387bb1072 0x1b06436880703f2 0x2e2c11a823f191d 0x201c43a88710d82))) (q (q (w 0x8861b882211042 0x1fac11086830f25 0x374c3a642218bba 0xba416282a10ee2) (w 0x16941e2437185ce 0xf8c05985f10d26 0xe5c1a084451626 0x2040468087109a)) (q (w 0x49c49c88e300f2 0x258c46c87bb1072 0x37b41b8865d0f26 0x20844398221007a) (w 0x2a221b8c8070fd6 0x20404382c10162 0x24e447182bb057a 0x19342d28793024e)))) (q (q (q (w 0x7e43dd883911b2 0x61c4b845dd900e 0xb1415087710e9a 0x358417382e90e4a) (w 0x1404183468390d2 0x12cc1ff8bef0f7a 0x15744d4811b0a86 0x8e411b886f0ab6)) (q (w 0x21c43418235047e 0x7e401e88690b4a 0x21b42ee865d100e 0x88443987eb06e2) (w 0x2f1a08dc7931042 0x21c45cc837184c6 0x11ec43985a51b3a 0x218c32e88d9007a))) (q (q (w 0x2842280c2210236 0x250c1a08079011a 0x1dc42918e030a26 0x180415f82c50bc2) (w 0x201c280886d03f2 0x218c23d87eb1042 0x23dc110803d0236 0x14063c9865d0e1e)) (q (w 0xa843b88db10e99 0x177617382e9058a 0x61c3a687c70ee1 0x1c944d484a90852) (w 0x8d411f823d10de 0x218c23d85010bba 0x21a443987eb0236 0x88401e8821100e)))))))) (q (q (q (q (q (q (q (w 0x213448b8a568237 0x24e43f58079011a 0x236440388690f26 0xaec16287708a03) (w 0x7e43c981270b02 0x193446c88210fd6 0x218c280886d100e 0x295a280c03d0236)) (q (w 0x11ec4348ae30a76 0x18022eec8690cf6 0x357c5d746019c0a 0x29c42f085950a46) (w 0x2bb46e7467b88f6 0x45c256877110d6 0x19ec15f82bb1b4a 0x7e430088710376))) (q (q (w 0x1e4c3f585dd10da 0x1934387850108f6 0x88401e8821100e 0x326452b44ad8236) (w 0xafc16287710922 0x1fac6f6886905ce 0x88401e8821100e 0x14c4596886a8a03)) (q (w 0x21b4173823f10de 0x1ef403a83868a63 0x178c2ca8597060e 0x21345ed849110d2) (w 0x2bb41a083430a46 0x15a4435844519ca 0x288c15e89c70ad6 0x49c30c8969133e)))) (q (q (q (w 0xb143b887930b02 0x21c40dd8531057e 0x884431803d1042 0x21b440387eb03f2) (w 0x46c256865d0a02 0x12cc6d4886e80eb 0xb94298823f052e 0x1d42c48e0505ce)) (q (w 0x88401e8821100e 0x46c256865d0a02 0x150452b40758fd6 0x36bc259458190d2) (w 0xb9c2988235047e 0x12b432e85011042 0x14c608d82210fd6 0x154c0e983330d91))) (q (q (w 0x21bc17489c7045a 0x148c2c08e030c82 0x19ec2f087710daa 0xb0c16282c11c0a) (w 0x1eec4338531057e 0x11ec37085b31042 0x1d43f581f9007a 0x140443688070442)) (q (w 0xf608d84ad0cba 0x25ca03ac343143d 0x624254411b9772 0xf46e087928443) (w 0x193c15d403d9042 0x361a256c1f91286 0x231a280c45d14ee 0x4b2298c5a90b5a))))) (q (q (q (q (w 0x8ca2c0c5eb0c1e 0x18622eec15b1256 0x8f44fc45eb9692 0x129c20288fa8c03) (w 0x349416b460f953e 0x19ee02981508c9f 0x2552341c45d0b9d 0x12c463746c180f6)) (q (w 0x1eee1d288b88e9b 0x33823e3c24b17f1 0x1b023e6c227043e 0xe9c39a46c1847a) (w 0x46453c47eb90ba 0x219e0438b5c900f 0xfd419dc33b086d 0x2340ad48738b8a))) (q (q (w 0x350a4acc0e711f7 0x16243e849a78026 0x284629d8db893eb 0x1d922fac5f50aa5) (w 0x2fa250fc2490496 0x117c4034a3196ba 0x28ce4528c9c900f 0x297e11e807f13f1)) (q (w 0x230a533c4ff0aa9 0x8fc64d4a69874a 0x29c61a18a9894db 0x231253ccc830f4d) (w 0x220254cc77d05aa 0x309a560c77d0232 0x11b43394b099ba2 0x18846134b2d88e2)))) (q (q (q (w 0x183e093860e96d3 0x2dce427811d0edd 0xaea5ccc2b5045d 0x194c173822b8456) (w 0xec43394bab8cca 0x9246e14bb188b2 0x2f1e1af80629773 0x3cc04981cb1965)) (q (w 0x1bc0a74bd78072 0x1a404880a097f3 0x36c4e684349907 0x3c00a8016886b) (w 0x273613c8764802f 0x323e005800d0271 0x2fe264ecb351189 0x36c0a54bf985b6))) (q (q (w 0x3640884cb38902 0x337e11e8d889997 0x3496098812f0f71 0x2172693ca031179) (w 0x18140764d438b4a 0x14f416d8cd48c0b 0x35b6134861e9abf 0x2cca6c2c3a11b21)) (q (w 0x34ca6c5c2eb05da 0x99c5f44d958496 0x366613885cc9b2f 0x19da6cec3a51029) (w 0x3bc36c45318a62 0x12cc0e5819e8cef 0x2164292885a9b57 0x36be6ce88049b5b)))))) (q (q (q (q (q (w 0x271c43585ad1165 0x36ce2d3879c9b63 0x543784db78f4a 0x1dba6dcc013001e) (w 0x20ec4824dc182f6 0x24126e1c8790f7e 0x24163e9889f108a 0x21fa55ac03f1569)) (q (w 0x52a6e5c8bf08ba 0x34726e7c2df044a 0x1ac04f4d1d843e 0x217204fc10917be) (w 0x150435a4dd1874a 0x376635a84b49bab 0x1daa6f0c58d0b89 0x7e457b4de582ce))) (q (q (w 0x37b622f876a95ef 0x2c4a6f7c45f1501 0x269a6f9c1f90da2 0x37e60f38df5842e) (w 0x59c5b4cb690d49 0x546e34def9bde 0x361c3984e038eca 0x371a702c8130f3e)) (q (w 0x45c4ec4e0b8eca 0x206446587810f4a 0x20540fc88b89c1b 0x2da65b48b449c23) (w 0x384e402808d0f15 0x319270ac5ab115d 0xea439c4e17898e 0x386e2d4885e9c33)))) (q (q (q (w 0x1402702ce0510fd 0x5fc417417182e2 0x5b43a345018eb6 0x5fc39e4e1d82e6) (w 0x34847054e1f82e6 0x3c3e04e0b802a 0x1d7a710c0150026 0x36e2711c5a901ce)) (q (w 0x21ec7104db99142 0x5e39680169c43 0x3896486821d0d1d 0x389e3a58c8914fd) (w 0x2182714c4730f01 0x1df2715c76f08e6 0x232a716c8c508e6 0x16a43de4e299c52))) (q (q (w 0x213670d884c9c5f 0x386e43185af10f9 0x38c643a85af116d 0x218e44285a910c5) (w 0x38ce3c085a90ee1 0x1fe427807f0e4d 0x1c9c03f82410461 0x16a4461407f9102)) (q (w 0x36b42e8424190de 0xff406e4e3590c2 0x311a1fec149029e 0x9c4eb4e3786b6) (w 0x38ee3b289969c73 0x353c5f78503086d 0x38f629a8c648a07 0x168a71fcc0704fd))))) (q (q (q (q (w 0x136c20945a3980e 0x206c0938886980f 0x390e1be855a9c83 0xe62722cb371216) (w 0x169c40c4e478122 0xc0421d4e499022 0x3e407d819e9c97 0x16942d388b29c9b)) (q (w 0x383670688bc9c9f 0x28a728c5ab118d 0x169439b4a8f951e 0x242a72ac7351ca7) (w 0x23fc3c04e5786ba 0x1a8a72cc8191196 0x22fa72dc32118ae 0x396a72ec81b03f2))) (q (q (w 0x234c4614e5b8996 0x393c72888b49cbf 0x398626284dc9ca3 0x217a731c5a51185) (w 0x16ac4584d439a86 0x215c2d5885c9ccb 0x1e0408b82ba9ccf 0x348a734c8191a4e)) (q (w 0x213a691c013001e 0x55c0468e13024e 0xcd421d4e6b82b6 0x16245834e6d8826) (w 0x10e0218808960f 0x29aa737c3091629 0x2022535c02f081e 0x1bda738c7690232)))) (q (q (q (w 0xc40e64e73825e 0x1e040b38e589ceb 0x39e61d288569cef 0x39ee0e381e709bd) (w 0x8ba73ec19b0a41 0x16b43c9494d929a 0x3a062d3889a9cff 0x21b645785af10d9)) (q (w 0x1dc2741ca391101 0x22123b8c7790b5e 0x22f2742c87d0b4e 0x7b40204e878b4e) (w 0x35a61148d688083 0x2c9a6b2c4c51ac9 0x12f43644b278912 0x14be25f852e897b))) (q (q (w 0x1b021bbc4bf06ed 0x5bc6bc46c182de 0x6860d08d828d93 0x380247fc16711fd) (w 0x6dc2a24d798346 0x2c9e2c78b268a8b 0x1512681cd031bc5 0x59c4034d838492)) (q (w 0x1fe60bd87f8900f 0x2ce204fc107013d 0x233c5a74de38602 0x3a2610e89a69c03) (w 0x3a2e39285a90e6d 0x223a717ce2f1a25 0x11ec3e84e8d8a4a 0x11341318ce29d1f))))))) (q (q (q (q (q (q (w 0x2a4a748c57d08a2 0x13cc4ff4a9381ce 0x1e4c2d687a293ff 0x2cbe59784388f27) (w 0x1e0a749c11d0f05 0x1df274ac7a702c2 0x2cba74bc7a102c2 0x43a225c9ed0896)) (q (w 0x66465a410f823a 0x27b60078013002a 0x13241828e8f12f9 0x1e84549877c965f) (w 0x38a43f64cb58eb6 0x1e723f6c8951196 0x20443ab87791526 0x32d440a486b90d6))) (q (q (w 0x3a5c3ad4cb590de 0xd2634083489d1f 0x3a5e39883b5111d 0x1fca72cce591129) (w 0x19344b182b916aa 0x3a661e8844c8fe7 0x43a569c2cf15a5 0x1e7c3b1879508d2)) (q (w 0x5843bf410f8f16 0x2342564e9b8eba 0x43e08787a09d3b 0x309a6dac6211b69) (w 0x20243b4871d00f6 0x3a4424e8b189d3f 0xc0e14e9187a2 0x65431184af0c62)))) (q (q (q (w 0x12ec25f8ce48007 0x83c13581d10006 0x250c57b82bb0466 0x288c31e819583f2) (w 0x49c30c861d12d2 0x9ae4a2879e83a3 0x1e4225dc25515ed 0x328c40544bf9c4e)) (q (w 0x22342d38894928b 0x355c6a387949947 0x3a7e74f878a9c4f 0x3a8604681d107f5) (w 0x2a2688c19b1a21 0xfdc7364ea380de 0xf5413180f90af6 0x3a9e2d386de9d4b))) (q (q (w 0x3aa670e8e1f0f19 0x51e05381470145 0x29b61168a6d0465 0x3aae400817f0e89) (w 0x168c14a81b10399 0x4c422845a39c7e 0x115c43e877907a2 0x8fc4df87f70ffe)) (q (w 0x20ac4588757058e 0x3a9c72485a7116e 0x128c0328ea51d52 0x1a0a71fc9371ca2) (w 0x20aa753c45d1722 0x241c6184ead8b4e 0x2e5c43e845707a2 0x28b416387f7115e))))) (q (q (q (q (w 0x3dc4208899116e 0x8fc49a8e490b4e 0x5cc6d94eaf9d5a 0x1947568eaf1b67) (w 0x29ee0488a7a9d5f 0x38fe71f8eaf1ca1 0x22c2757c1311815 0x38fe71f8eb18b4e)) (q (w 0x27da759c5a7116d 0x25d418349f7857e 0x3dc2b94975862e 0x316e62d82e68ae7) (w 0xa8447188db124d 0x169c6db875710fa 0x199c4934eb59c92 0x17c45d84eb78d6e))) (q (q (w 0x1acc1d580e3094e 0xa8407289270cca 0x22643ab879d10fa 0x3ad42d387cb1082) (w 0x2fe25d8c04500ca 0x2840f2803f16ce 0x2440c1806903cb 0x215c44d890117f3)) (q (w 0x8fc5e48779074a 0x169c408887d00ca 0x2ec671f8ead1762 0x115c24389b7131d) (w 0x114c1ae8e789d6b 0x3ab42d3823f1d6a 0x2ec60328e3f1762 0x796034809103c9)))) (q (q (q (w 0x1e340b3876b18e6 0x20a41da871f1d52 0x79464a4c7382be 0x3aa42d087630f36) (w 0x128c639817b02e6 0x79671f8bb102be 0x44606a81830221 0x3e475282631881)) (q (w 0x2ec625189351c9e 0x21f45d88bc90ef1 0x39425d8c811047e 0x8fc75a845107ae) (w 0x38fc2d386df1762 0x36cc0328ead03ca 0x37943c641e59d5a 0xe9448988569763))) (q (q (w 0xe1a620c1e50b4e 0x2d9c039853b06a2 0x163c2c884b3060e 0x15ec2be890114e6) (w 0x24d472787791862 0x204444d823f1792 0x3a92639c0650b4e 0x24d47278c310fe2)) (q (w 0x31cc43e8eb51802 0x1b7c06380c10192 0x8fc25185a71136 0x19471f81e51d5a) (w 0x5cc6db41e59882 0x19e20f2cead03ca 0x19e6221844107ca 0x39b20f2c1e51d61)))))) (q (q (q (q (q (w 0xf1407683e101fe 0x17c400486930c0e 0x238c49c801d0166 0x2a7c35b83b90c42) (w 0x3b609384a3094e 0x121c3ab89b7137d 0x358c22880f708ae 0x15ea303c89b07a2)) (q (w 0x37b441143c98792 0x5ec0b987628fe3 0x5cc3c849bf9762 0x121c2284bb1903e) (w 0x20ac0b9879c9883 0x1ecc0b986d898e7 0x36ce01f80a0992b 0x217c1da8a7b0e6d))) (q (q (w 0x232c51688bd074a 0x234a6f2c8a71092 0x349c15d48d386ba 0x217c3268a7b1bdb) (w 0xed41d2865d0e6e 0x8fc162811d05ce 0x1a9271fc8190ffa 0x37cc22184d118aa)) (q (w 0x2d9c18b83950682 0x2fe406e815108ae 0x356c39b807900d2 0x349c55683ff1b12) (w 0x22d445484b3117a 0x20cc46187fd047e 0x49c72889370022 0x2b0c48d4bf99032)))) (q (q (q (w 0x38fc3c08bf906be 0x20646f283a510be 0x246e46187fd1066 0x7c46938069178d) (w 0x361c15d80790e6e 0x197446c864d1272 0x217c48d82bf05ce 0x1e043d28127074a)) (q (w 0x206411f88851c7e 0x79441988c30ffa 0x246c4698a3e9237 0x79446189371ca2) (w 0x1e0406a8ea491a7 0x358c06688851792 0x394407c826307aa 0x206446986f7126e))) (q (q (w 0x22a425187fd047e 0x234e0f288331186 0x35b248dcd9905c9 0x244c42f4ac3848a) (w 0x79446188d3074a 0x39a411f89fc978f 0x20643c082c50ffa 0x27f641987a51186)) (q (w 0x2fe6259857d1ca1 0x39447528a1111e9 0x2d9c5fc8bf3040a 0x1ff411f87f71196) (w 0x30c406388a90946 0x32409a8413066a 0x221446189370182 0x20cc5e386f71032))))) (q (q (q (q (w 0x2b0a3fec8d303ca 0x1fb44c787f90a5a 0x115c07f88cb1cee 0xcd44838e6d1426) (w 0x104c6188bc306b6 0x1e04162893713fa 0x20643fe812f0f4a 0x2f1c37b80c10192)) (q (w 0x20cc46188a90946 0x1e92296c8d303ca 0x20cc29687ed82e6 0x60c052452d83ca) (w 0x1ff603088dc8ff3 0x2ac43eec7dd060d 0x23761638b9691a7 0x234c42b49fd88ba))) (q (q (w 0x22bc44d8db71d42 0x20ac4fe88b7155a 0x24dc469ce490b4e 0x39442b0852d00ca) (w 0x36d435b4ac38966 0x1f72076c4a701da 0x115c371858f1752 0x22dc6db80ed1136)) (q (w 0x1f2c420882b13fa 0x392449a85a70b52 0x2b0c7288561008a 0x283c6404bc78a5a) (w 0x67c0cd81ad033a 0x108c29b8a4c97f3 0xf5475289c111ea 0x2b0c7288bf9126e)))) (q (q (q (w 0x2b0e5e3852d0946 0xbec181837d1499 0x21f25e3cb390726 0x2b0e5618c558b4e) (w 0x2d826b6c08d1285 0x371255bc295156e 0x27140e64d99958a 0x11441e889369b6b)) (q (w 0x22da6e2cac31ca2 0x39242d3882b11ba 0x37166e284571bcb 0x20aa71fc2351715) (w 0x371449a85a70c0e 0xa52303cac31ca2 0x3242be4dc59b6a 0x234c2964e69818e))) (q (q (w 0x19449b84b30ac2 0x36da469ce5118aa 0x129c35b862102ae 0x115c2418a4b01c2) (w 0x17c098844d1d22 0xf4461b89c1033a 0x234c7348113126e 0x234e3038e510966)) (q (w 0x128273bc3fb0f4d 0xf442268e7987ea 0x147c29a8537126e 0x2fe402f805d0262) (w 0x234c29686070946 0x2b825fccac31ca2 0x78c6908c1b0892 0x11262c88ab716c2))))))))) (q (q (q (q (q (q (q (q (w 0x11242d18c31126d 0x3040648e690af6 0x181c2968bf9018e 0x11265618e5111a6) (w 0x168e0c0817f0e21 0x181e3cf87d90f21 0x1124469c5a718e5 0x2ade24e84968893)) (q (w 0x2b0e3cd81731051 0x2fe64b482c712a1 0x358a748c3411665 0x29bc0dd4ea581f2) (w 0x3ae612a86289d6b 0x2b5275dc34f14ad 0x5ac3a54ebd869e 0x147c57082049d7f))) (q (q (w 0xf745294ec18ab6 0x3802761c00d1886 0xd4456a4e01801a 0xbec29d8b309d8b) (w 0x130c0db8e169d8f 0x13840f582949c2f 0xf22764cc4d0aea 0x24441c943c98b1e)) (q (w 0x98c1ea857c8b1f 0x106c1e58a3a9223 0x28ee1ab844c8797 0x141e28384c515cd) (w 0x25e2619c0f91865 0x1a8a4bcc927047e 0x28ec54546a39cc2 0x398611f85529477)))) (q (q (q (w 0x1e443b78ad31009 0x2a2c1b0844c9d97 0x3b3e1a78a4e9d9b 0x293a768c351149d) (w 0x3b444858a4d0a6e 0x38454b4ed38836 0x106c45483069dab 0xdec59b4ed7883a)) (q (w 0x1c243d44ed99216 0x291276dc49d1632 0x25f41db8a4f07a2 0xf345454edd882a) (w 0x6ac6884edf8602 0xd9e00583669a23 0xe4a688c19f1a21 0x13cc5ee4ee18a2e))) (q (q (w 0x2c6e6a58b1a9dc7 0xc1a5d7c35b175d 0x290c76f4ee59142 0x3ba629a8b249dcf) (w 0x3bae3a281750ed1 0x22fc43087d9110d 0x3a4e74988869ddb 0x21fa500ca010575)) (q (w 0xea43884e839d06 0x1a440eb86269ddf 0x2e2c56682090982 0xb942e783e5078a) (w 0x21fc1fd88589de3 0x2cd432e81f911b2 0x14945a14ef385ce 0x208c416881f106a))))) (q (q (q (q (w 0x1c4a5a1c82f0ed6 0x110277ac16f02ca 0x169c42b4ef7824e 0x1a7c77b4ef990be) (w 0x33fc44b4efb91c6 0x3bfe0fc8d5a9dfb 0x20b25d8cbb110a1 0x208a780c88f02e6)) (q (w 0x2c42574f0382e6 0x75c1218f0584d2 0x2e2c17288e30572 0x1c3433386210bf2) (w 0x207c09382c71c6a 0x1e44429885b109e 0x2c4c4b68a389e0f 0x223c6a88797058e))) (q (q (w 0x25b6412889110ee 0x248e63e81731245 0x1e7a781cf030f29 0xe944624f099e02) (w 0x258c4c18dc89e17 0x28045f3865d0cbe 0x1d2c5dd82a116e6 0x107c20d82c710be)) (q (w 0x2154427881f083a 0x115c428885910c2 0x1dac61280649403 0x20d2612c2351716) (w 0x17e4612878311c2 0x355c3ec86a50cce 0x3bcc03248e1846a 0x208c6a38c25858e)))) (q (q (q (w 0x372611a8795110e 0x1e7c45f8c251059 0x8d46e48d5711c2 0x106c6a58d031776) (w 0x5d43b748e188ae 0x107c20d8bbb0e96 0x30964288855103e 0x37261a18d571b01)) (q (w 0x3bce3ca81650ee5 0x1e32786c9b51b92 0x5863b5874702c2 0x1dea786c1f91e19) (w 0x584786879f02ca 0x106c6a58bbb00ca 0x192786c457083e 0x3c466c08f0f83f2))) (q (q (w 0x35443cb82c7024e 0x225c43b888f104a 0x3c3661284571e1a 0x3602789c16b0e75) (w 0xd0c78ac11d059e 0x267c3ec88229e2f 0x250c256863b058e 0x30f661e88229e33)) (q (w 0x1e1a78dc7f718f9 0x1f4c44f83e50a56 0x28e434185d103ae 0x14ae1638acd17ce) (w 0x20bc51c8525135d 0xd0c21f8f1b0a56 0x258c35b86670fb2 0x1ab44c186ab0e1e)))))) (q (q (q (q (q (w 0xb1c741452b894e 0xe9428049af9046 0x207c5d887f68a03 0x3a0e2518861109e) (w 0x208c4168e0f0f19 0x1aac33389631716 0x3c1a78dc4a70d6e 0x1e32783c8611762)) (q (w 0xd0c2958b1313fa 0x14ae25386ab12c6 0xb1c15d80b31de1 0x20b409388e31dee) (w 0x260c295879f0f9e 0x199c31085f912c6 0x129c35b86ab0d5a 0x1e82295ccc31246))) (q (q (w 0x202a3e7c8811c1e 0x127424f4923874a 0x27f65d384b10702 0x1fca707c1f91e2d) (w 0x2f9c4f2865d0afe 0x7e46e449e5859e 0xfec12a85ea9b93 0x1dec04681651a9a)) (q (w 0xb1c6ab8dc90f3e 0x130c68045eb80ca 0x1f263e48b489a03 0x2d2617d82fd092d) (w 0x18a428a813f087d 0x258c326834303f2 0x1fdc447413f8e1e 0xb1c5c5865d027e)))) (q (q (q (w 0x1d440be87289a9b 0x1a7c3ec45a38b46 0x3bc61fd80649b93 0x49c3ec86a50c42) (w 0x49c1a18f109e3b 0x21da780c4571e02 0xe0455b4f1f9e06 0x1f2255bcba70962)) (q (w 0x1f2632e865f0c9a 0x19432e88d907f5 0x92c1248e209e43 0x49c0868ef69e47) (w 0x3c961c08a4c821b 0x3c9e40f82c71c69 0x20ca794c08d00c9 0x15847834ead9d5a))) (q (q (w 0x3cae66288769e0f 0x19411180a300fd 0xcfc320836300b6 0x17442a688f30e1a) (w 0xe046b4831d037a 0x3b6c3d48ba30a46 0x25242d3887d174e 0x221443d8457058e)) (q (w 0xcfe657882e80ff 0x18641b1c96912a1 0x17e425d85789293 0x1f646f986a50956) (w 0x1e8225dc1270686 0x8fc0324951941a 0x2802657cb8b141b 0x3c344704a01984a))))) (q (q (q (q (w 0x2d0a470c4a31402 0x280422b88e10bd6 0x26ba2f5c4a313fa 0x2a3432f898311c2) (w 0x208c3b982a102ea 0x27f42f588850e9e 0x17ae20f841d08ae 0x13144e0840b09b9)) (q (w 0x17ae2f58d1f0986 0x238620d841d1499 0xa840ba811d13c9 0x20bc461875b0efa) (w 0x27960b28f12935f 0x355c3e48db7195e 0x23844d78ead058e 0xe04742841d083e))) (q (q (w 0xfd422b849f0606 0x22a224fc5eb083a 0x127c68f88e19d02 0x3a0a24fc41d0bd6) (w 0x21447838d03046a 0x17ae24f8ab708ae 0x4fc2db87050d05 0x1e943c2879f0c66)) (q (w 0x35347808f0d0f1e 0x8d42658561058e 0x26be22b8ab71a06 0x20b43c681271e31) (w 0x115c03289af1936 0x340c11a85eb156e 0x14ac4b649af893e 0x10042f589af0a57)))) (q (q (q (w 0x127c55b856108ae 0x2fe40b98ab88bd7 0x25b641988950f4a 0x340c11a8f03131d) (w 0x330c4d7c82308ae 0x213c4118877058e 0x2e422f5c49f0bd6 0x207c3a58f2702fe)) (q (w 0x3a344484a0190a2 0x7f42958a009687 0x100455b85eb084a 0x125c181856108ae) (w 0x22322f5c49f07ea 0x17ec7584a018b4e 0x169c163882a9723 0x2e4650087bb1722))) (q (q (w 0x20cc45e82c70bf5 0x3a145268b911186 0x12cc58c83b91df2 0x2ec45fc8ab88bf7) (w 0x234c6f24ab98f22 0x234e22b896d1402 0x234c4118a4d00fd 0xc0c5a484570bf6)) (q (w 0x127c1fa84970702 0x17e475c407f8bd6 0x18a22fdc0650af2 0xee412a843f12ce) (w 0x173c2bf85770af2 0xb1c1a1813f0e0a 0x207a469c825111e 0x25b6428884f1572))))))) (q (q (q (q (q (q (w 0x1e7a469c8d300c9 0x8d46814ab996c6 0x234c7548f1b16c7 0x17ea469c45712da) (w 0x129c5c986b70afe 0x21dc43f8f03058e 0x25b429588d31046 0x158422b84010966)) (q (w 0x1fc21285eb093e 0x8446758d408a57 0x260c5f385d103ae 0x1ab426086670bf2) (w 0x129c4c78b930d6e 0x283444845eb858e 0x1f245c582351a06 0x1d44163812702d6))) (q (q (w 0x115c43b88250f2e 0xe042f545fb884a 0x1e322f5c45706f6 0x18842f588231de2) (w 0x17ec75484a70d6e 0x1fc212852b12da 0x127c24b856108ae 0x149403a407f87ea)) (q (w 0x127e3e788b880eb 0x1e5a295c3430d39 0x3aca2f5c87707f6 0x19744b18eed13fa) (w 0x26d4150817505ca 0x20d4749878308ae 0x107c68f88cb0ec2 0x17ee03f88ad083a)))) (q (q (q (w 0x1e0e0b98a9d1625 0x218445f83430f4e 0x1f264438897106a 0x2adc1d28a4d1189) (w 0x225c43084570f92 0x125c1c088ad1692 0x1f262fd807f07ea 0x18844438e7700c9)) (q (w 0x21840bf84a70d6e 0x1f2422b84250ec2 0x1fc2fd8897106a 0xb142d3878080ff) (w 0xfec3cf45fb936e 0x22ba3e4cd570fb2 0xb146c047cf9d0e 0x1dd46a881f9023a))) (q (q (w 0x5943cb48d3911e 0x25b64df88250eea 0x321a4dfcef71571 0x2a7677c88d70b4e) (w 0x36dc75681731945 0x2e4675888c29573 0x12c41c08aad0931 0xbec60e4bf9974e)) (q (w 0x309611f82e2983b 0x21dc42884bb0f2d 0x355c15c4c87911e 0x258c1d2849e9947) (w 0x106c4b9449f8d56 0x234e4698824995f 0x3b2661cdc1103d 0x110c3db8d490096))))) (q (q (q (q (w 0x18844b187c90c0e 0x2a7c35b86ab05de 0x234c4b68d57094e 0x32bc032856108ae) (w 0x181e200807f12f6 0x1f2660e8bf91e49 0x21dc3b982c5135d 0x12643e486071046)) (q (w 0x1fc1fa897b195e 0x2e6c2b78c8691a7 0x169c446806516f2 0x115c445889516ce) (w 0x26be03f88d30922 0x3b449c804b0f05 0x20dc3db881f0f22 0x1adc31085610802))) (q (q (w 0xee45cd404b894e 0xfec4df8db701db 0x1aac31089630096 0x23d475484a70d6e) (w 0x19424a845716ce 0x227425d879a8097 0x19402584c910aa 0x234c03f8457135e)) (q (w 0x12ee6808b468097 0x148c4d7c70f19c9 0x28a435580650956 0x30f474284a716f2) (w 0x21dc43f8b6711ea 0x125425d804b10f6 0x1fc22b88d30922 0x12ee4bd8cae8097)))) (q (q (q (w 0x1dec45c823f1791 0x24b441748d3905a 0x2e441d28ef8925b 0x181c5fc8a9c937f) (w 0x181e03f84bb0096 0x1dcc4408a0d16bd 0x12ec303882310ee 0x181e025807f08ae)) (q (w 0x1943cb816b1d41 0x21442b0888f0b4e 0x280254ec8950ea2 0x2d9c47a8a9d19ce) (w 0x12444458895104a 0x2a7603f8607092a 0xa842538eb700c9 0x217c42d874b02fe))) (q (q (w 0x127c2534bf9903e 0x2fe463e84571c3e 0x102c351449f88ae 0x23d426189c111c2) (w 0x181c24a804b093e 0x26fa24fca9d00fe 0x26fe1fa843b19ce 0x23d42638ba711c1)) (q (w 0x12c54e849f137e 0x1fc30384950922 0x12c30384911e56 0x474788404b80fe) (w 0x107444787751aa2 0xb7410f8d02893f 0x1ad4259899704ee 0xe0403f858918a2)))))) (q (q (q (q (q (w 0x12c20e83f50932 0x4fc5b982ba8c0f 0x7e435b86ab0bf2 0x129c2808cc2827f) (w 0x4fe09f88d28a03 0x355c6518b550881 0x1aac4b186b70bf2 0x140409f806491a7)) (q (w 0xafc24f84250c0e 0x10742c483f518a2 0x4fe22b807f0096 0x1dcc0bb8b63131d) (w 0x314415f887708ae 0x107403f858907ea 0x208c02584250e9e 0x127c5068880893f))) (q (q (w 0x115c24fc823131e 0x16241fa8c51057e 0x1d3c3b9817700fe 0x107409f8877084a) (w 0x3634352413f8096 0xd0c15f843f1052 0x1d544c483b9052e 0x21544e089cb113a)) (q (w 0x4fc5b3888b10f6 0x109420e807f08ae 0x194a09fc04b0842 0x9dc15d857b15e6) (w 0x147c4ea8d5503e2 0xafc2c4895309fe 0x307c173443f823a 0x344069843f1122)))) (q (q (q (w 0x1fcc32e86130282 0x1dd4412811d02ea 0x20f43e188510ea2 0x10942c4841d1112) (w 0x4342e940d1857e 0x7c413b857b0772 0x146c28f89d51a42 0xafc2c4895309fe)) (q (w 0x34c469850081a7 0xafc212858901a2 0x5dc15f849e81a3 0x21dc212874f0ee6) (w 0xdac1c0837b01a2 0x16241fa8c510932 0x107422b807f027e 0x34045b340d18096))) (q (q (w 0x108409f80d1092a 0x1e2a025c07f0096 0x2a3432e89631502 0x1d1477582a108ae) (w 0x206c3b488191002 0x12c20f88051026 0x5d43b1407f8936 0x3460b089e50e7a)) (q (w 0x1fc4fe804b1c91 0x1fc025880880ff 0x1e2c6b98e9e80ff 0x34e404881b0ed2) (w 0x1fa086c95b1acd 0xc1a03fc49b083a 0x122c24785511a96 0x125c18181fc823b))))) (q (q (q (q (w 0x4fe5a483f50876 0x1fc08e804b1455 0x2fa40728b5c82c3 0x18841748e6b02b2) (w 0xb4425386b70cce 0x1d1440c8b970542 0x20043c58e131016 0x5d63d6880d1006)) (q (w 0x28aa0bbcacd15a1 0x474025813f0306 0x352c0fe413f80fe 0x122e2a88bba887f) (w 0xe0a247cdc902b1 0x35d224dc2490496 0x97c06c828507ee 0xfbc52540d9854a))) (q (q (w 0x36424d87d5060e 0xafc07b848f0226 0x1e2c7098175172e 0x58409f84571032) (w 0x206c402881300ca 0x122c4058b491002 0x7f4025807f101e 0x12c404804b101e)) (q (w 0x4fe407848a81b3 0x200440581730f15 0x1fc09f80d902c3 0x12c72480d98096) (w 0x2bd424d87d4827f 0x12c20e84971456 0x4fc06c84b3093a 0x4fe0c783fc81b3)))) (q (q (q (w 0x201440a8d1f1245 0x12c03f80d9101e 0x2014491881481b3 0xa164f38a3882eb) (w 0xff61c783430f75 0x28e2245cb43112d 0x2adc724410d821a 0x203c68f807e893b)) (q (w 0x36424e807f8096 0x31e4117449d8096 0x2c67d8dc4893f 0xe0c102825f1616) (w 0x147c57084ff1a72 0xdec3ea85550a36 0x12c1fa84970702 0x36403f8ab7093a))) (q (q (w 0x1fc025880b1b5e 0x1e2c7098dee80ff 0x1f246ce40d9900a 0x20145be8d9c892f) (w 0x1fc025880f16ce 0x125c24c449d9c92 0x5e438a449787ea 0x1fb444a41798ec6)) (q (w 0x181e6908e3a8a03 0x12ec40580d900c9 0x204c404807f0ed2 0x3b44b240d98096) (w 0x202c2118eab1c92 0x204c1a1880b1b3a 0x201406c849116ce 0x12c22b880f1012)))))))) (q (q (q (q (q (q (w 0x12ec03f40ed80fe 0x1eec24b880a8f77 0x201440780ed00fe 0x127440544978096) (w 0x3b403f84970922 0x12545ec40ed8096 0x1fc07680d9092b 0x27e206cc04b101e)) (q (w 0x147c11a8e1303e2 0x205224bc37b0faa 0xafc2ec84970baa 0x5ec1fa8c510932) (w 0x115c3b484bb1016 0x19402588010b12 0x36603f80ed01b2 0x12c06c880f0929))) (q (q (w 0x5e2025c07f01da 0x39643d2407f9dea 0x18847948c2681b3 0x25f44c840ed8d4a) (w 0x2c3c6a58eba82f3 0xe6463c417b883a 0x11a478a449580f2 0x12661a18c48892f)) (q (w 0x295a24ec5391641 0x123423d87d10986 0x122620e85890912 0x20144098b090ed1) (w 0x1bec3bc44bb9012 0x14e63ab88110f3a 0x52a2eac2d50b9d 0x229468f45d980d2)))) (q (q (q (w 0x12a404e824c8f77 0x2acc11187c9872e 0x1ad40fe8ae71dc6 0x107460481bb0aba) (w 0x295a0fec4f3114a 0x7f645281fd1baa 0x1f5649c88db17cd 0x7f60fe841d1b61)) (q (w 0x1923f6c65d1715 0x20c416a87f39ace 0x220c06788d90cba 0x1dfc521875d1d36) (w 0x37ac464842d0862 0x230445287070952 0x2a4c40b40cf83fa 0x1c1c218875c8e0f))) (q (q (w 0x33c0af865d11b2 0x1dfc3d1841d10e2 0x230441889b90fe6 0x21c4067815f03fa) (w 0x192383c7a3083a 0xebc03348d38d82 0x70c00080350136 0x17b40d3862f0bfa)) (q (w 0x180c31e822f0416 0x270c137829d0c3a 0x1fec03d86c902b6 0x1cd4073824711a6) (w 0x6140c388310eba 0x33c0af87070276 0x228c20e8871138e 0x1e8c0fe88c10fae))))) (q (q (q (q (w 0x22ec5208a4e806b 0x5644a188830226 0x197446c88f71b0e 0x22943ae82a113b6) (w 0x1ec40b816f118e 0x39543fd823d0f46 0x19e01a85311062 0x30fc04dc8db02b1)) (q (w 0x19c0c2877f022e 0x205c3fd807b047a 0xd44188e5502de 0x347c3bf40678f46) (w 0x23640ac81170952 0x1d7415089db0cba 0x205c3fd807b083e 0x39540b788c7114a))) (q (q (w 0x1e8c01a85311062 0xe6442e406780ce 0x2172067c079011a 0x33e04680cf0642) (w 0x1dfc0c387bb0951 0x197446c8159022e 0x1fec067881705d2 0x1d7415087a302d6)) (q (w 0x20c47288067083e 0x4ee01a88c70a62 0xb920fecd030951 0x1dfc4dc81170136) (w 0x8fc46081fd030e 0x5ac150813b046a 0x1fec067841f0eba 0x20c43d18067102e)))) (q (q (q (w 0xd47288531118e 0x19341158158806b 0x45c172865d11b2 0x205c418877f1372) (w 0x2322033c7a30ff6 0x129c2bf82bf15fe 0x1aac2dd82e517ce 0x186c46c86fd0cba)) (q (w 0xc1a09dc0351126 0x311460583c706fa 0x24e408980e11106 0x4ec0fec15902b6) (w 0x20c40af88a500ce 0x232209dc7a3102e 0x33942e688bb16c2 0x56430c8a231306))) (q (q (w 0x19a43bf8197022e 0x16dc3ae8ad10306 0x4ec15082e10536 0x231c2658dcd019e) (w 0x57c3eb88a31ca2 0x156c29187a3102e 0x8fc460855d09ca 0x2f6209dc8310ff6)) (q (w 0x22940fc88bb0a6e 0x3114133853e8457 0x3844418c4f052a 0x6f408980af0246) (w 0x8cc0ac815b1272 0x1944329863d0bee 0xa5c170822b1a82 0x205c42388a3114a)))))) (q (q (q (q (w 0x230411b82390f46 0x8ae41887fb047e 0x37c20fec8a503f9 0x2f9c15f88c9179e) (w 0x7f446c865d05ca 0x205c452822b00ce 0x1fec11f88c10f46 0xdf45ec40679062)) (q (w 0x1e4046885d072e 0x13cc27e88b300ce 0x23042ad855d0276 0x20c43fd87a3047e) (w 0x20c209dc15f114a 0xd7437241fd847e 0x224a115c39713ae 0x1b92123c03519a6))) (q (q (w 0x5621d7c0fb01f2 0x3aa44de453f822e 0x224c07080f70f46 0x56a2dbc831006a) (w 0x17f603d85bb9c12 0x180e005801101f9 0x224c383c1730f45 0x54a3ddc831006a)) (q (w 0xc1c08383850702 0xe5442e48d3886e 0x6f44e18d7100f2 0x154426e84e10a2e) (w 0x1dfc35a88d3066a 0xa042cc82830ffe 0xa9c5f58da91192 0x8d4124824b1466)))) (q (q (q (w 0x224c45284f30aba 0x3843fd8831006a 0x1e8c2988db10f76 0xc4c1de84088503) (w 0x21c33a86711bfa 0x220c1dd84088627 0x3bc1cc822b0612 0x35e40d3829d0eba)) (q (w 0xec41d583130d8e 0x9bc03c80870102 0x273c17482e702b6 0x1ac433386210d2a) (w 0x211c45186b70d56 0x7f42d488310fae 0x1eec3d183a510ba 0xd444987fb01c2))) (q (q (w 0xf8c05b866a877b 0xf8e497885c816f 0x2ac090822b1105 0x19ae0e9822c8b33) (w 0x35e416b81a7056a 0x37f432b86c51b22 0x166400485e90be2 0xba4173826f027a)) (q (w 0x1a643338641139e 0x2dc1f184090d36 0x56c03c80870102 0x1f5c42388a302ae) (w 0x21740fe85a91062 0x129c3fd80e1074a 0x1e8c1de83ab0762 0x2de01a88930f76))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282281160255049905683988545575),(2,36271648864107700828045351),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,810742502202146832),(17,60452784991338113027678348),(22,116009685147786),(25,5050852365374812762992500056113287),(26,16242188402),(30,1753174),(32,128103306305670),(33,1008926173768163386),(37,1094496220117393614),(50,46),(51,41377130298778156011659223075840589838),(57,1139523417747366029),(58,896306371543924372040243961903),(59,544755278406032920444406988938),(62,127008023134343),(63,85771571175457),(77,1445673074652561422),(79,616563054829780458474331816075),(91,708174851006400070584661491799),(94,8117414157133615882380),(103,73148535450783714084380687),(104,10470228001),(105,623987672013033370266770989088),(107,73751411801025943633633427),(108,76171477229674284435521568),(118,12802450258153376571421),(134,309519165923766780676683456544),(135,72544183234974735615254558),(136,55616380669045303061651592),(141,5132048865549338369752181948235982),(142,76171219020334487509377181),(154,14631010459),(155,7822338331537795268742),(157,73147944979358815011881009),(159,4543725271080200331882919317602444),(163,6973661979718022447240),(174,18136064199188363872485390),(176,15032860705),(184,37782510941167466200686609),(186,131956429406266),(187,528181378281776867204016186337521666637856),(188,76473745663681218024734920),(189,9187564042676491477199),(202,4036862325767564787853464871448045751810342926),(203,194621209362531),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,299613830707999702000601530415),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(221,16242262243),(225,1324114368224616454),(228,133606435250206),(230,126455112851590),(232,5821333838919515698717910129434638),(242,9150666050923337293921),(244,118211392708743),(245,16108036281),(247,76473450484245344258850973),(253,17780452848009533727295386665674227718),(254,1089933789570146351),(255,2150183021712667094620374800023562),(256,10994736881380184383498),(258,11544125578),(272,123709823328401),(277,73148535468849246529241202),(288,136355549724784),(291,133050571571313),(296,16107577488),(297,986402131606552718),(301,1378164161628233746),(304,113812943519879),(306,133052988022930),(309,1360215733547810830),(319,1135043461982617785),(320,8929309616843498070130),(322,13392899209596144156732),(345,136351858401432),(380,14499591248083033849922),(393,303088220251908109697359516577748758688178843645296655),(394,15053002578592818323462),(399,8892398125847945208020),(405,8486470663288824971407),(406,126458200121478),(413,1049461872842670232),(414,129206509478086),(415,131956428898368),(419,8966176092744169717964),(420,15052948530999511834634),(421,12175328513094859710474),(422,12175328519691929477130),(433,1032515439619671655611281924127),(435,1053962173263995015),(438,13577348638134156230704),(440,133605831172243),(443,307042076882487431396084695084),(449,98967590600762),(453,1711498158918238300),(454,123709756252305),(471,1089989317458215026),(475,626472622208501129055070486728),(477,2028466291749516060052333485178886),(478,874058816270641027421144137815),(482,12470512451469814947858),(484,1139544310817661106),(485,68917073721254765286047891),(504,119860391796882),(508,8117526762517664342156),(509,86441553765684210439553055),(510,827016490425324027076103684110),(511,139104530219189),(532,125359426732185),(538,614091105531285609867438661781),(543,9298280541963685781725),(548,1117019160418656353),(549,614088989948012807706387939480),(570,2028478672963555933725056765018140),(580,1139547611231690973),(581,9298240005718076661856),(583,264946977058585738679398121486),(586,108861315211279),(587,4612095886679368613917),(588,267427390608980068933149515790),(589,1085466478122246202),(590,132506923385005),(591,11142761241211866308650),(594,1139543211507310793),(598,32340979549718945017839630),(599,34458075442046894512341010),(601,15705358563),(602,16242229475),(603,1090000867430719627),(605,4746623651377054813670966399590414),(606,297137347494716228791800496162),(607,86445796863649464919375904),(620,1139544860976062652),(627,13577348635934797389872),(629,9335137995815588044944),(630,1121521666641600657),(631,7627077364375599745628965194629160),(632,13282196222757367775272),(640,1117015860943790113),(641,5132066197314019215469570044534936),(642,9335151509361906786461),(643,76171477306278366437531848),(644,1117024664621220008),(661,109412398870107956041179215),(662,1117024664419352673),(663,277331515939561726010775109666),(664,16644980950),(665,13429788193594314162220),(668,69518990696595399218004010),(671,10551803340134145040398),(674,1121528812594921645),(676,76473745650166568704188588),(677,9298244509318241878237),(678,1135039063399170220),(680,1135039612953878729),(687,9335174031210213761239),(697,689133765377704022),(704,1825580289944514897476308764278790),(705,12684976266),(707,13724918087124272185396),(711,13893157003),(717,9335156008563756302517),(718,2312407645893552182416986398081030),(719,131956429406352),(720,15033565217),(721,1008889889078911009),(728,1751966233396035670),(730,9187564045425673273569),(731,73147944866742979831136270),(732,13577348635934797013040),(733,14508844018487257410486286),(735,1121531012893655225),(745,1139547611097038878),(746,14020088509750529499165),(747,127008760782983),(748,66496823744058005491163275),(750,14206428078128464511811598),(754,14351864145614343323654),(755,120410415939723),(756,14499438098204019736582),(757,708169410360348741612343779360),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,1445717610041507888),(763,3514655),(764,3547451),(765,9150620974240502358075),(766,14508844018487257410486289),(768,19647258389718843613388814),(769,117657945956491),(770,14462634676551925514246),(771,76473745663674068514472104),(773,3449113),(774,3547417),(775,29319845736439718850330655),(778,3416349),(779,309517654212945806846964482062),(783,74957828291418468139728920),(784,3547423),(785,14499591230488700059682),(786,14647165183078376472610),(787,14794739135668052885538),(788,11585037196439035723823),(789,1765477032278147158),(790,16309330098),(791,3186983),(793,155186539809360769894013406616960666820642),(794,14020610932255106760753),(796,2629935),(798,3481903),(800,3547439),(801,76473745663674069051441309),(802,3219763),(804,4427745561524495081490),(806,3383611),(807,2515266397298923014271456770277404),(810,1711498158918041660),(813,80273610948675),(819,3547457),(820,3187043),(821,11142090152090762821673),(822,1819520227806593110),(823,14647165200672710262850),(824,14942313105852063088706),(825,15052993570294320398402),(827,689133765377703966),(828,470970237928200221631537325737655631298570),(829,66497856824778177679360139),(831,3318091),(833,14020088509750865256508),(835,3481935),(836,3514703),(838,940939013525403965817992208413),(839,1094504467595583690),(842,3383639),(843,3449175),(846,13356005721448725102666),(847,2842911),(849,1117024664487215302),(851,1139547611231568050),(852,80273610948709),(855,8966104026352293486731),(857,3514721),(858,136905372827879),(860,3219811),(861,3285347),(862,3285357),(864,2398346971400487747601),(868,2398328957001978265617),(869,1058466873409249419),(870,2973999),(872,1562807901146923050),(876,80273610948638),(879,1035908187906162790),(881,1139544862318485724),(882,1089951383434608754),(886,297140974714950986839901093940),(888,1080944184179867760),(889,1837534626316075094),(890,702641815480746012),(891,1116972981198831736),(892,1053922586415644778),(893,26296350451642499535708185),(894,3449209),(895,1013423729370775712),(896,1292568831210225696),(897,127008761372807),(899,1089933788496535585),(900,1026942225236975816),(903,3383659),(908,1099011915446534354),(928,684627416971264024),(934,1094503917571121322),(946,1026919683100868776),(947,8892375604000712196296),(952,126458199769116),(961,29319845736432572427624479),(963,2434178864865468816020628893401122),(964,9298212923638247186507),(969,16242098206),(980,9298240006267967611082),(981,103915862712458),(983,80273610948666),(985,80273610948672),(986,11806208973589243494429),(988,927821796849270862),(989,16241279009),(990,963869287847886934),(992,981864992377716826),(994,1008886590141939808),(995,136905372278929),(996,68010194853071508699709608),(998,1121528813870096557),(999,136355147202666),(1000,9003105606939157643476),(1002,309512515282083774287235506190),(1004,12765628834750780792858),(1006,76473708761179824573808840),(1008,1135006073687965820),(1009,9187505489283326247058),(1012,136905641304300),(1013,1089984369185931361),(1014,15200680102428179562528),(1015,136355549880497),(1016,981870487184056384),(1017,1441214007528095776),(1018,614091710584585833374241325254),(1019,37782510941170765541015584),(1020,6493961063209630810252),(1022,13892935819),(1023,563003284097728541),(1027,436899193714614294),(1062,136353804828750),(1073,136354073329754),(1075,1002758937318736161087940681743),(1077,86446682568575984750870560),(1078,128658297241706),(1081,75264635291046463315312792),(1126,13429788191944845393964),(1127,133055538421906),(1128,9664602161),(1130,1117015866715603057),(1131,1117024664017289336),(1132,3383583),(1133,2629919),(1134,37783396411922745173434400),(1135,101716705247376),(1136,16644882661),(1137,10551947470165694996502),(1138,86447346669357241903620118),(1139,94017909022854),(1140,12148105354),(1141,1292568830941724704),(1142,76171292834334579537576138),(1143,1085494517682217095),(1144,1008859099196284955),(1145,1094503917638443206),(1146,125358755643545),(1147,3383599),(1148,1035947767907999771),(1149,10551893420373096783894),(1150,13893189647),(1151,4612122900030191558685),(1152,1080990364070625377),(1153,131951059804190),(1154,594245071879327059109264850984),(1155,1058466873409683663),(1156,968389932254576791),(1157,127008023109834),(1158,1094503917571096746),(1159,34156139382775536758947882),(1160,133605831139475),(1161,13892804747),(1162,120960977592459),(1163,129206509478030),(1164,9335079442422691332250),(1165,940931148534630622182609690656),(1166,2515288693821595256373964144181282),(1167,1117015862554853489),(1168,76473524293741835720483018),(1170,113812742398087),(1171,11806425149669892284448),(1172,8855419025868775497821),(1173,2482463),(1174,1080949679992578107),(1176,792347517355601883927392223264),(1177,79172421296192),(1178,15436791929),(1179,16644882646),(1180,10551947470165694996494),(1181,86441775180659589822799886),(1182,14020088505352482938909),(1183,1080956830509564006),(1184,990912328101912715),(1185,11142315338119512449038),(1186,123159127662650),(1187,123154966519841),(1188,710651029405472784137509625887),(1189,11806479192865622130736),(1190,14508844018487257410519054),(1191,1445688469694529562),(1192,1080992561818869790),(1193,139104396075240),(1194,19647258394216945615552526),(1195,3121505),(1196,86441406191725022686732313),(1197,3121473),(1198,6235720156976914792584),(1199,2892097),(1200,707150362641645626),(1201,3383643),(1202,3579082731498653696032),(1203,2842939),(1204,3416379),(1205,2580767),(1206,15033663521),(1207,1134987379708313724),(1208,1139536065151107225),(1209,1139536065151606984),(1210,626466576730762747728709083290),(1211,139103322202272),(1212,34154552733070276633559054),(1213,16980418716),(1214,16980418780),(1215,138555109851260),(1216,1139536064883155144),(1217,3416445),(1218,136354475982944),(1219,14315123807345938333762),(1220,16980418748),(1221,16644751418),(1222,16644751390),(1223,3579082717203525926944),(1225,16644980800),(1226,16242098240),(1227,1139547611231699122),(1228,1094504467595583658),(1229,19647258394225192422604814),(1230,2892111),(1231,3416411),(1232,9298280537558256320614),(1233,127008023109774),(1234,2744607),(1235,1026919682631098536),(1236,139104395829424),(1237,309517654212968340240143351840),(1238,113812742209670),(1239,15237497052474294886447),(1240,113813211955339),(1241,990912328639307915),(1242,1134992872366907451),(1243,1035913683047817277),(1244,1089956879381569597),(1245,1139539913509396685),(1246,19647110820264355939139598),(1249,14508844000472858901004302),(1250,16174620839),(1251,16242098279),(1252,126454307012635),(1253,16711983288),(1254,1103507265045233832),(1255,3481969),(1256,1562766664964194318),(1257,1135030266030686301),(1258,129206173802669),(1259,127007485706375),(1260,94905289007684416478355482),(1261,11806208971939372072977),(1262,19647110820272602746191886),(1263,9335151511563212128460),(1264,109416679050661412314103857),(1265,118211392684167),(1268,1135039612953886924),(1269,113809588076679),(1270,571997215260455925765106925736),(1271,2028404384168011861222355525255174),(1272,16175169585),(1273,11142315338119445266446),(1274,76473745663672971553325268),(1275,1855586954687938592),(1276,19647258394225192691040270),(1277,309504657042845805770052993038),(1279,136905372786737),(1280,126458870571104),(1281,136347495784491),(1282,3121467),(1283,129207784136843),(1284,129207314800782),(1285,129207784038539),(1286,7583834161),(1287,1139543212648317098),(1288,1139539912234213546),(1289,9335079442422691348680),(1290,34156139369243293977493518),(1291,118211393175753),(1292,3481963),(1293,32342381569829139229523994),(1294,139104060407989),(1295,8892357563211104788625),(1296,32644945066126123295170586),(1297,3416427),(1298,127007486189710),(1299,139102986403949),(1300,132506990731465),(1302,20771479611373918284407259527203119136),(1303,1058466323049865370),(1304,136128068075627420567365118791552516448262),(1305,1089970077414260850),(1306,131951059542065),(1307,1080943079768596527),(1308,14020088508102268911676),(1309,8634067138824709456011),(1310,125358487208136),(1311,1094495120404332698),(1313,1026944424931451080),(1314,1058469622188753101),(1315,702630265642000443),(1316,118211594215559),(1317,8412710711340798935190),(1318,9150670557827942875336),(1319,125359426822348),(1320,103915929870492),(1321,968389382498336903),(1322,1026941125658214554),(1323,136904500322508),(1324,125358554316999),(1325,120410617782426),(1326,58828167438379),(1327,23878683284360327426474001),(1328,136905574113449),(1329,136905573728361),(1330,132506990739505),(1331,136905372827817),(1332,1117024657037074511),(1333,13826056343),(1334,11142761224169368928294),(1335,129207314800838),(1336,104576695564622343550132250),(1337,118211594494102),(1338,1445681871819456526),(1339,157786428899360),(1340,1135026959375114270),(1341,129206508986507),(1342,98416760938634),(1343,10551929440923711389721),(1344,104576031414278396255133725),(1345,309504657042854804172140847118),(1346,1099011915513651410),(1347,1292566082363932698),(1348,282270278151781429998077952006),(1349,8634067138824709456076),(1350,11806479192865420607517),(1351,60150553536430057217704076),(1352,136905372786864),(1354,564565645462391544464620978314),(1355,1040449725517127830),(1356,9298239962829606625341),(1357,113812742398096),(1359,3579082731498653351962),(1360,11585118263981107462170),(1361,1044962120431968425),(1362,1139539913509298381),(1363,1418702609883824188),(1364,13893156879),(1365,101167016362023),(1366,1139544311555875029),(1367,123615100291544634567647238),(1368,1053962174002225353),(1369,132506655146153),(1370,60754426100887966954143883),(1372,136354878717985),(1373,76473524235186243129000075),(1374,1121529913046376658),(1375,626472924366164552817562976456),(1376,8855419025868774957083),(1377,15368724513),(1378,11806479223652350337056),(1379,1094495670428213395),(1380,125359158288584),(1381,1040449725315375251),(1382,114859759342597481028821024),(1383,120960976511003),(1384,117269494144196338226946082),(1385,11585118260681968443421),(1386,13893189767),(1387,11584848044704326213661),(1388,13893156939),(1389,15101296673),(1390,1035948325181448397),(1391,133605831123122),(1393,1139547611231781084),(1394,9187564043226314367183),(1395,1135039612953886923),(1396,3514715),(1397,12765709898993713274909),(1398,136904701657257),(1399,76473745663678469782593736),(1400,129758144356491),(1402,136905506963637),(1403,94904624852840169098043423),(1404,73450914556265487358607560),(1405,8560329705974331457736),(1406,127008761307271),(1408,9187564043225576104141),(1409,1058472370632253645),(1410,71032878431571747421151432),(1411,76473745663680668939780263),(1413,136905506832565),(1414,9187487472685860585657),(1415,126458200187082),(1416,11806461196059701379097),(1417,12765561280205473407007),(1418,74961665925842512922607814),(1419,1058466873409683661),(1420,9298276039463033012434),(1421,9298280541963685626060),(1422,544759813907237043329574289551),(1423,113812742193227),(1425,1121529913046425813),(1426,8707921672962785788108),(1427,76473524289237686672859340),(1428,1139544312227045589),(1429,130306826453197),(1430,123314123386407213708361757),(1431,9335147001915733975254),(1432,9335151509363786260680),(1433,23879015370781403396653070),(1434,37781330205425513064038426),(1435,8634116677871190270156),(1436,1053962173465329862),(1437,1139543212648267957),(1438,9335169527061367455956),(1439,8296213655892576140887563882840074),(1440,123617277192009961460531234),(1442,104576695564619044209549341),(1443,1139543212648333516),(1445,544757697290793403921059741836),(1446,119861130453143),(1447,118211594018951),(1448,123709823361169),(1449,123708816728209),(1451,10588994084000791658528),(1452,1062978719844114637),(1453,7383693401798483610300883088785451),(1454,122407096840658888262115334),(1455,3579082717203458818077),(1456,139104396075184),(1457,16175046705),(1458,16617053865335653605904364094353457167),(1459,1139536064882999453),(1460,309517351944682983435171766286),(1461,1085497268072374471),(1462,7343049349592778218679346689310730),(1463,13355924648406880313355),(1464,1139547061408858332),(1465,8043708243427744768027),(1466,14020088509751939129436),(1467,1085494518957547718),(1468,1085494518957662409),(1469,1121523315976626377),(1471,132506990485703),(1472,118211594543239),(1473,70124486732194071539032209),(1474,127558852591785),(1475,623996742166823858302160109778),(1476,1085496717980950733),(1477,11806479192865622065184),(1478,7564079388915934544008),(1479,129208119345182),(1480,136355549855856),(1481,4612208489316651335712),(1482,1044962122311327951),(1483,37783396411922745173442592),(1484,91276150149420264703877134),(1485,1085494518219423945),(1486,1058470172011749515),(1487,127558852665479),(1488,1139544861982810317),(1489,127008761258150),(1490,1135043461982617789),(1491,73450951463264434129682638),(1492,139104396075209),(1493,1059696320886729280101571313679),(1494,63475173277808086433841299),(1495,73148683047312037466767567),(1496,123159127375905),(1497,15771574302),(1498,9335169527061703000269),(1499,599233709292125307270466224332),(1500,8892109854235006476430),(1501,1026944424931295389),(1502,127558852591751),(1503,1026942225773822109),(1504,101166211055667),(1505,129207314849999),(1506,1139547611097555175),(1507,74962293200719308108980422),(1508,3579078213603831447581),(1509,1139544862318362829),(1510,11806208973589042167833),(1512,136905574121529),(1513,132506923630797),(1514,1085496717980852429),(1515,1040445323644903559),(1516,136904500240588),(1517,1121523315976560841),(1518,1044962122311319758),(1519,136904500150425),(1520,14362140702),(1521,1139539913106604205),(1522,8634058125027780444298),(1523,11806479192865622130720),(1524,122105197422654854925770786),(1525,139104932921525),(1526,10883876259756947619846),(1527,16309305557),(1528,1139540462862180509),(1529,1139539913106366621),(1530,133606435250389),(1531,8929215044004330725581),(1533,932356186828841099),(1534,1085497268139040913),(1535,119861130453138),(1536,120960977551507),(1537,1139544860908757149),(1538,616566985867709920896671506464),(1539,8523418197380820164758),(1541,8412701696994047139994),(1542,193528878342176),(1543,1026944420635943057),(1544,129207784661199),(1545,129207784562827),(1546,127007486197961),(1547,1058472920723677391),(1548,8596975459854200217740),(1549,139102986313901),(1552,34458075464564892649193490),(1553,73450914551760238463795404),(1554,11806425149670160793647),(1556,8523422699330979070151),(1557,626467483757186866425871523994),(1558,19647258443765338347929626),(1559,98416425255046),(1560,8486470663288824971398),(1561,8486488680436113498246),(1562,113813211955341),(1563,1094498968963571890),(1564,1094498968963571893),(1565,16616688737389691836617105506075492358),(1568,1139531116342124698),(1569,968391031765778567),(1570,8412701704141543784598),(1571,129207784521866),(1572,32644945066125572801159182),(1573,127007083511974),(1574,1040455773166624934),(1575,2089335797133173826439968242941962),(1577,9187568547372878684306),(1578,126458467917914),(1579,125908511481958),(1580,118211661652110),(1581,19647258394225192691089440),(1582,1630414672719790122),(1583,69823878784448976383066262),(1584,96718677547955175890878481),(1585,1089992620221554834),(1586,129758144512172),(1587,1121528813870399654),(1588,127007486189734),(1589,76473081513331774044364999),(1590,136905372827849),(1591,129207784546474),(1592,79172421148730),(1593,126450683093025),(1594,131956429406272),(1595,1080943082923106383),(1596,113259361722383),(1597,123152886259776),(1599,7563957791726800871560),(1600,9298276039463032750258),(1601,7637672708777528352904),(1602,125907906732129),(1604,113260167282715),(1605,131951865233435),(1606,1585335794820972573),(1607,14631002247),(1608,131956429406238),(1609,131956832125040),(1610,657601420891791393),(1611,1139544312159985845),(1612,1139539913106628796),(1613,113253993013263),(1614,5111761465191399221044627149946906),(1615,10470252679),(1616,79171347406906),(1618,113259362263070),(1619,98967590600734),(1620,79172421148702),(1621,98967590600768),(1622,113259362263104),(1623,1139536065151606999),(1624,79171347406912),(1625,66196547657538609962229900),(1626,86447051503457458941984800),(1627,1094503917571063974),(1628,1094503917638443174),(1629,131951059804224),(1630,995415378779332754),(1631,79172421296186),(1632,131951059804218),(1634,1080983771161567322),(1635,9335137998015349260457),(1636,224308023312483),(1637,55617266144289887205113992),(1638,73450730012249808406995078),(1639,131955220553792),(1640,990912328102027403),(1642,1139547611231781052),(1643,2957607),(1644,117660160565278),(1645,932325396946477086),(1646,1085466478122246174),(1647,264946673867810079443064709137),(1648,1121528814205984944),(1649,111610900471954),(1650,13355929156955920621615),(1651,133606435250377),(1652,226505905635360),(1654,65894353330339971014918343),(1655,123709756276893),(1656,1026944420837302425),(1657,1058472920723611849),(1658,1026944424931451095),(1659,15435751482),(1660,123159665287320),(1661,14631461015),(1662,235851754471456),(1663,1135020365459718241),(1665,16175046832),(1666,9150666051479267508390),(1667,1035941173657477222),(1668,1116971880479072335),(1669,1026944423723335840),(1670,1094504467595583665),(1671,1121523863249158325),(1672,9298240006262598221958),(1673,1116991675178483832),(1674,12765628834200420999194),(1675,13355924648408021327914),(1676,1135039612953886861),(1677,129207314800775),(1678,139104395698349),(1679,1026944424931418269),(1680,124806650757288),(1681,1026919682631073959),(1682,8080601732130087682126),(1683,136355146301483),(1684,1099011914909573335),(1685,1012654900665982928595003260938),(1686,123150604156945),(1687,1121520012408012934),(1688,1657454962584387632),(1689,132506654736553),(1690,133606165790750),(1691,127001244287006),(1692,136904432885932),(1693,1094495120404078731),(1694,810742502202212376),(1695,1053941280395296874),(1696,6368958896100940945220405467365416),(1697,136355683876942),(1698,927840490828922958),(1699,981870484633411611),(1700,86446239585456102966550542),(1701,1974501),(1703,1139547611231748280),(1705,67707889381477186628796509),(1708,117657945194519),(1709,225322920576877649162462814222),(1710,1035926881885814886),(1711,9335174031210683146397),(1712,225322920576877649162462814225),(1713,8966144560948835467414),(1714,1094502817254269082),(1715,11806425149670160719904),(1717,1621361843598065703),(1718,91277847339953085911261215),(1719,8265069139324829949967),(1722,41875225666782005104206695762565955729),(1723,9187564045425673273497),(1724,111234457600773039487164461),(1725,75264155693717694021492940),(1726,131951059410991),(1727,109412398870107956040917039),(1729,1121528812594897041),(1730,123315045737123898500702274),(1732,264946673646399610962649014289),(1733,2914887322415409610766),(1735,122408351372412926619615298),(1736,123315045737123898500644930),(1737,91284746525813397331984424),(1738,132506654679185),(1739,122108185952827929656680482),(1740,29231426707906249435325580566021436396928479019040),(1741,50180425894263872336332128754988285986),(1742,131947905540154),(1743,120410415964299),(1744,127007485730951),(1745,1058466873409659027),(1746,1022604971449958754996294475818),(1747,117570471193471488694116358),(1748,1121530463808970936),(1749,1053967118582825098),(1750,8855491110951476633678),(1751,131955220553786),(1752,16242229462),(1753,7416311777693990502540),(1754,132506587553926),(1755,16644882462),(1756,1080962878159519856),(1757,1085496716705767594),(1758,1085496717511073962),(1759,136905372786797),(1761,539769061058762446553242501160),(1763,8966135553199758000274),(1765,9298212975316300472413),(1766,132506654941360),(1767,623988277693590458920372224148),(1768,1089984367172657249),(1769,139103321694361),(1770,1139547611097522381),(1771,1139536065151049873),(1772,1121529364297384163),(1773,139102986346675),(1774,136905372541104),(1775,1139547611231649980),(1776,1121529913448792245),(1777,1053962173868007622),(1779,1121521666642125019),(1780,1121521666642124957),(1781,1121521666641625245),(1782,94909827478717237681414170),(1784,9335137999114659856584),(1786,1026919682966642856),(1787,1360184397399375886),(1788,1049464069583937707),(1789,9335151504965135564988),(1790,122406174417886809864421391),(1791,1139544311153205436),(1792,1089990971020664967),(1793,601707776203323071159241900200),(1794,86446830160536372779540512),(1795,139103321718941),(1797,73450656238788712510881960),(1798,94909975115782900746747951),(1799,309517351981630540618521763869),(1800,1080992560945946667),(1801,113253590360079),(1802,128658296430698),(1803,1925349),(1804,1134986279256989775),(1805,126458468679770),(1806,83569393541151),(1808,981883686357368922),(1809,1116976276310319127),(1810,1094503917571096749),(1811,119857236893723),(1812,9298275991627162722397),(1813,9298086840441269624910),(1814,9298239962829606887517),(1815,1117010367413059752),(1816,138553901891708),(1817,136353804419100),(1818,940910601039015841510602686524),(1819,1058470171944542346),(1820,127007485780103),(1822,1139543212648317100),(1823,11806713413031996907552),(1824,1135026961186545691),(1825,132504910127280),(1826,72846414748459278966317232),(1827,113812742217867),(1828,16644882490),(1829,1117015866649149592),(1830,124808999395466),(1831,16242229369),(1832,16644980966),(1833,136349106462736),(1835,1040451924875927691),(1837,9150666051479267893455),(1838,1135035757279698987),(1839,1117024662808625249),(1840,13577312604388730609711),(1841,136355548913776),(1842,131956831314032),(1843,133056343687246),(1844,133605830647955),(1845,86446239810629487265308694),(1846,74961665925842512922214550),(1847,74961665925842512922607687),(1848,981870484566302747),(1849,74961481197161656525832312),(1850,126457193234599),(1852,1135030266232406172),(1853,127008761061545),(1854,8670987639219748421766),(1855,14362239006),(1858,136354878668890),(1860,1067478468093370536),(1861,136353804320784),(1863,1080949682677350433),(1864,61355900246275644908060686),(1866,1134992876326101017),(1867,1053965467771609194),(1868,1094495670428688586),(1870,264943046905883795369207521306),(1872,2312459644815663563120083462258719),(1873,6494033124652764766344),(1874,8966144560948835467411),(1875,4612208489316584226848),(1876,10201341985),(1877,83569393745953),(1878,16644882496),(1879,8412701696994047139979),(1881,138553901154425),(1882,1089995919091949766),(1885,9187505493132153839819),(1886,120410416455815),(1887,7600743148397011410975),(1888,1085497268340605066),(1889,8929206034605582499975),(1890,129206509478023),(1891,9335151508814030446797),(1892,4929219814729612028620997706170518),(1893,11585483105583132950578),(1894,8117553796213143863435),(1895,8412728727938667241675),(1896,8670996659068017959115),(1897,74962293205221808694550735),(1898,1040449725517127703),(1899,1013428127887097976),(1900,8634116679520659103951),(1902,626472621950201671628413919432),(1903,8966171583096624423118),(1904,1067482319538479302),(1905,9187564043226314358990),(1906,1080980472493310064),(1907,601709589665870997346227699912),(1908,76473450479738995181469900),(1911,684626315781464088),(1912,10551947481162623221791),(1913,981870486714064929),(1915,12765561280206010277919),(1916,136354878570574),(1917,27808651527885493341773846),(1918,1135030265225281660),(1919,264946673646399610962649014286),(1922,34458075464564892649193495),(1924,128657893703713),(1925,1135039055814991951),(1927,7181131819),(1931,309517351981630540618521722909),(1934,32342160285471893740584991),(1935,123159932780577),(1936,11843219566322291834911),(1937,8892312527214696603738),(1940,5301854223),(1941,1080987070502649946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e4441880705ad 0x3bc2e488cd0456 0x74c3ae8553045a 0x35e40d3829d03b6) (w 0xc4c32c86c70db6 0x1f5c42388a300f2 0x3841d2885d0b52 0xef41d583b1094e)) (q (w 0x1a5c01a88930f46 0x187431e89cf0c36 0x197417382e904de 0x1fec0fe80b711b2) (w 0xb5a09ec8310f76 0x363c59688cd03f2 0x17cc32b86d70aa6 0x189c31284bd034e))) (q (q (w 0x270c2dd81d30416 0xba4173826f027a 0x187446c89cf0cba 0x129c1d883ab016e) (w 0x1f5c42388a3077a 0x38441880351126 0x7f43d185a90f76 0x36c414088c10ff6)) (q (w 0x205a05bc871138e 0x103c1cc413d8586 0x1fec046885d00f2 0x2fa2115c0b70f46) (w 0x3102140c10104e6 0x220c3bf8131081a 0x1164236846b1192 0x1aac25380b7075e)))) (q (q (q (w 0x384115815b11b2 0x1eec01a88930f46 0x255410585ba85af 0xa6414e8be9034e) (w 0x16dc14082e48627 0x20c43eb88a30626 0x2dc07b875d0ff6 0x236432e861b0c16)) (q (w 0x1eec070822b02b6 0x103c72342818f46 0xa0433883a110ba 0x228c253837305ae) (w 0xebc01a8893108e 0x56c46c86ab016e 0x1e8c3dd80e10456 0x11644ba8882816f))) (q (q (w 0x23244d6891307c2 0x1fac1d98d8f0ce6 0x22941d780fb094e 0x17cc01a8893108e) (w 0x270c0e9826f034e 0x17f410587d70d92 0x228c41886c1047a 0x1ec0ad88d90d56)) (q (w 0x3843fd80b70e6a 0x10da115c7a30f76 0xfdc07f87eb0632 0x13cc6d482a309c2) (w 0x21c46d885310b52 0xa5c01a88930456 0x9bc311864b037a 0x1b2403d89c303a6))))) (q (q (q (q (w 0x1eec11e85fd0416 0x1e8c05b87350d82 0x1f5c3fd80e11062 0x2dc123422b9146) (w 0x23041d6822a848f 0x224c05b8735048e 0x74c61d40b7806a 0x8bc057804d0042)) (q (w 0x19040ad81590462 0x393a115c26f0c42 0x38c43882a31346 0x188c2f2864b01d2) (w 0x1f5c42388a30bda 0x4f609e8830848f 0x22ec5078d770969 0x22945c581f91192))) (q (q (w 0x205c0f887fb1062 0xa7c3ae822d118e 0x19043fd829d03a6 0xa06418866705d2) (w 0x268c16bca910a61 0xdf45ef80408627 0x4ec2ae855b014e 0x36c472881e9072e)) (q (w 0x1cd411a88a50626 0x10641887fb047a 0x36c41e98d031639 0xc4e1e98a96814f) (w 0x44c44180a705ae 0x2440ac893b0dca 0x205c02080790126 0x8d405b80351126)))) (q (q (q (w 0x20c43fd823d0e6a 0x20c41608816814f 0x129c4ce838e85af 0x193c0e18d9109a6) (w 0x13408a804f0466 0x19040468da70bde 0x17cc31088fb015e 0xad440b404f8c5e)) (q (w 0x2b4402780210466 0x228c17282d717d2 0xe8404687d7108e 0x8dc11c80351126) (w 0x188447d86411062 0x2e5a027c85d0ff6 0x37346f841159b22 0x393c08a88c90ab6))) (q (q (w 0x224c42388a3114a 0x205a08ac831006a 0xa8c07282b59b4e 0x19c432583e1022a) (w 0x2fa456885f30c46 0x8d43eb88471146 0xb843fd82370472 0x10946d841159062)) (q (w 0xa64463875d1522 0x23ec02781150536 0xe843fd88310c42 0xd4449885d073a) (w 0x19c2ad404f846a 0x8d45488db11166 0x2174046806789fa 0x45611a855d0ff6)))))) (q (q (q (q (q (w 0xf8451986711b2d 0x150c2a0830709ee 0xb5e2ad8dcd0aba 0x39444638d991192) (w 0x13c35b84a7022a 0x1f5c42388a3114a 0xe741d087fb1062 0x8d401a889310ba)) (q (w 0x228c45282d6809f 0x1fec41887d7108e 0x16142774115846a 0x363c2f986c70536) (w 0x132c08a88c91b22 0x211c4518e51118e 0x153c01a88930fae 0x20c43fd82370472))) (q (q (w 0x8a4113814e822b 0x36c427f8a330276 0x27c42ae82351522 0x32342f9877f04ce) (w 0x1f5c42388a31b22 0x20c43fd82370472 0xd444984a708ae 0x15045ec413b846a)) (q (w 0x4ec464855b05af 0x129c08a8a911b62 0x198433286fd0d66 0x1fac4528113009e) (w 0x224c42e839d0742 0xb5a027c235006a 0x2d0448d413b914a 0x4ec4648d910be6)))) (q (q (q (w 0x1f5c42388a30a46 0x156c41880351126 0x20c43fd82370472 0x36c401a8893094e) (w 0x129c08a82351522 0x260c37e865d0d56 0x56430c861b11b2 0xe843fd808d009e)) (q (w 0xd4449885d073a 0x3124567894c809f 0x1164327888303f2 0x224c2f98673165a) (w 0x9bc2e38457006a 0x1fec41882e905ce 0x45645188470fae 0xa7c3ae8bdf118d))) (q (q (w 0x4ee41888a5053a 0xd041a184531105 0x82c4a685130226 0x8ac36a813b022a) (w 0x211c45182e905ce 0x1fec04688310fae 0x1164096413b88ae 0x17c43088673165a)) (q (w 0x2bc010804d0012 0x564118822f1286 0x197446c88f711f6 0x14d42a088bb0276) (w 0x224c3eb88471146 0x148c3fd808d006a 0x8402685f08013 0x564118822f015e))))) (q (q (q (q (w 0x23446c88f711f6 0x4ee5c58816825b 0x23246c8812d0cba 0x1f5c42388a30012) (w 0xe741d087fb1062 0x13c01a889310ba 0x232409d88308013 0x20c417382bf0bc2)) (q (w 0x3764507420b88ae 0x16044a188bb167a 0x1341f084591192 0x3644057802103e2) (w 0x8c41178673165a 0x23dc09688fb02b2 0x24105865d11b2 0x1f5c42388a308ae))) (q (q (w 0xe741d087fb011a 0x13c01a889310ba 0x199c11582e88013 0x2be253898f0d6e) (w 0x2174046804f0012 0x224c3eb88471146 0x263fd8831006a 0x91c2f682b502ad)) (q (w 0x1e404380810502 0xba4137822b027a 0x199c31080a7131e 0x211c45184a70d6e) (w 0x20c401a88930fae 0x35ea027c0090ff6 0x232429a85410376 0x36a41fb88171716)))) (q (q (q (w 0xba414b88a50d6a 0x178446440a79062 0xdf41a7888308ba 0x242c150875d11ea) (w 0x22940538531118e 0x115c00480351126 0xafc17487a3009e 0x1782053c83105ce)) (q (w 0x39446d888a505ae 0x4f409d88c8827b 0x20c417382bf014e 0x29e3d1804f08ae) (w 0x7e46d284d10459 0x1fec48a8e371176 0x205c45984b511ee 0x11744418817058e))) (q (q (w 0x115c41880351126 0xd042ce84448277 0x1e40438081072e 0x116449d88e3024e) (w 0x28ca105c96311b2 0x34742aa84ff143a 0x4ec464813d05ae 0x115c4528db11ca2)) (q (w 0x6ec5768a328277 0x13cc29a854317d6 0x36ec183413d8d6a 0xfb46268c690376) (w 0x8c411781bd03e2 0x1fec45280cf152e 0xaac51940cf816e 0x17342bf8da9054e))))))) (q (q (q (q (q (q (w 0x88c4648817058e 0x1ad4548813d0a46 0x260c09d80cf0a62 0x29c32e865f11ee) (w 0x1e8c02780091062 0x23245b08e44814f 0x14c4189888308ba 0x2dc01a88931522)) (q (w 0x19c2ae40cf8dca 0x24404980cf1ca2 0x8f4020873500f2 0x2402780a7046a) (w 0x263d187fb1062 0x71c27b82a91705 0x1ad41118a908083 0x7e45c588cc809f))) (q (q (w 0x29e0ed84bc80cf 0x29c067ca270aa5 0x1f5c47b865d05d2 0x2446081fd1062) (w 0x12f209dc4cb0ff6 0x148c5198553039e 0x1f5c2ef85e10b2e 0x231c26587fb03fa)) (q (w 0x8b40ea80ce827b 0x2fcc45d81f91b36 0x7f43eb88a3027a 0x33e40b84cb0ff6) (w 0xd444983b10276 0x26e415f80091182 0xb1c46482c10586 0x4ee22b8831102e)))) (q (q (q (w 0x31a209ec66b1b35 0x14ec5198307038e 0x177c2f085970b2a 0x4f40fc88bb17e6) (w 0x1ba4333864105d2 0x228c45284570276 0x21743fd81fd0fae 0xd444984cb074a)) (q (w 0x26e415f80091182 0xb1c46482c10586 0x4ee4638831102e 0x1b5c3ae829d0c49) (w 0x154c5b380670866 0xba4053813d019e 0x1ac43338641139e 0x232409d84a70d6e))) (q (q (w 0x26e416382c30582 0x228c45282bf102e 0x1fec0fe88310fae 0x132c1d583b1118e) (w 0x2446080351126 0x11641ad8882819f 0x211c2e383770a3e 0x147a09dc5231176)) (q (w 0x23243fb888306b6 0xd444985230276 0x2446081fd1062 0x1fec0fc88bb03e2) (w 0x2fac5f98a328277 0x1fdc5e488c90efe 0x8c403c8a091106 0x139425e81d5039e))))) (q (q (q (q (w 0x7e445d813b0aa6 0x1fec0fe88310fae 0xe9442e83b1118e 0x2446080351126) (w 0x7c54441db88ae 0x316c4fc8047016a 0x211c0ed82bb056e 0xd4449898f0fae)) (q (w 0x197432688f703fa 0x20c46b38663139e 0x76e3fd80091182 0x11c05a801f17d9) (w 0xadc62d89f91b26 0x2ebc44140478576 0xbe420083e108b2 0x13c436186c50b62))) (q (q (w 0x7e409d88bb0aa6 0x228c0ed81a5008e 0xeac1d887d7108e 0x263c22b83a510ba) (w 0x23dc0fe80351126 0x198c4e7865d0c9a 0x2446088311ace 0x7cc023413b8ff6)) (q (w 0x1f5c423813b0346 0x197432688f703fa 0x2446088311ace 0x132c06788170ff6) (w 0xa840de89dc808f 0xfb4183875d18d2 0x6ec03c833d11ea 0x396c4d18a970642)))) (q (q (q (w 0x16cc29883a510ba 0xd444988a5008e 0x23040fe80b71062 0x220a023c7fb0012) (w 0x22ec1a781f91ab6 0x23040fe833d0726 0x1e8c40b87fb0012 0x2f642058c5900f2)) (q (w 0x11c7288db1114a 0xba411582e6816f 0x148c08a40cf8cce 0x232464c85e11176) (w 0xb9c5c582bf0586 0x2446081fd1062 0x1e8c40b836b0ff6 0x241c45d411588ae))) (q (q (w 0x23dc10589431106 0x115c02388b30b5e 0x7f406786b7094e 0x20c43fd80091182) (w 0x224c45188470fae 0xa7408a413b806a 0xec409d865d05d2 0x228c06786b7094e)) (q (w 0xd444987d7108e 0x2446081fd1062 0x22945ec875d0ff6 0x205c0238e511b62) (w 0x178205bc0b70f46 0x1e0c464820b13ee 0xd3c45d8883145a 0x245c1a0837d06f6)))))) (q (q (q (q (q (w 0x1e8c05b8079072e 0x1f5c42388a3102e 0x7f441880351126 0x16bc3fd80091182) (w 0x36c44528bd91166 0x55a05bc0471ca2 0x2b60718101015a 0x39446d88425016d)) (q (w 0x244608dd1008e 0x20c438380351126 0x2a2004c0351126 0xd6038814b0216) (w 0xe4a023c08d1665 0xcd453740b789aa 0x4ee06786e8822b 0x68e10f82250151))) (q (q (w 0x1e5a0d2c69f0889 0x76e394888f1b12 0x2c0a0fecc6b1671 0x82e63683070d6a) (w 0x8960fc82550579 0x2f641968367161d 0x12345da422b9672 0x91e0b58958845f)) (q (w 0x46a137c4570fb1 0x13cc57d411b88f6 0xd040898b328503 0x2fc2154c44d1232) (w 0x69449c42b58a86 0xdec56a41a5824e 0xbe60b58a7e85af 0x55a1b3c1650edd)))) (q (q (q (w 0x3cc4ae4373880a 0x1174253403b8076 0xebe02184ba875b 0x29d213dc27b1a1d) (w 0xece11f8927011a 0xe5c1cc834f1851 0xbf45e18abe877b 0x15221f0c47f0602)) (q (w 0x61467841b5836a 0xfde1bd839287c7 0x27ba207c9311045 0x76400d820f04e6) (w 0x40c17480ad0202 0xcd4564401b82b6 0x3b72056c3970732 0x338c22841d98836))) (q (q (w 0x5943da420f889a 0x6e00d82e484e7 0x12ee07c80fb0de1 0x342a25ecef31045) (w 0x2c4c3b444ef885e 0x103a278c7630ee6 0x14c2207c809097a 0x107c2778b030d1e)) (q (w 0x88421483810862 0x20cc0b2878089ff 0x160601e85498b52 0x1e0416a8d2713f1) (w 0xf421885a91066 0x107c4c6858112fe 0x25c427f80650862 0xe5c03c8c0f046a))))) (q (q (q (q (w 0x49c40a44ef89de 0x387441244ff9102 0x165e11f822c8b0b 0xbb4178850f1085) (w 0x16662d580088a1f 0x82a2cec3b90889 0x85c5b0420b8a6e 0x147210bca0f1c7a)) (q (w 0x114a2d8c5e10432 0x26c17345b79c86 0x172617d88f48137 0x15ca305c07b1299) (w 0x8d4663457381e6 0x17142ca8a588c23 0xe3e046838e8c5f 0x88e1118c6d04a1))) (q (q (w 0x1612128cd7d093d 0x3aa43a8879702d6 0xb9c4ad8682893f 0x193e2d680088b0b) (w 0x195e5ec8bdf01f9 0x2094448848b1cc1 0xb9a330c3a50cb3 0x1e5a335c82f1532)) (q (w 0x26941c7467594f2 0x8fc2c2469991f6 0x2184428881f109e 0x2b0c445469f90b6) (w 0x1e74360872e8d63 0x76c43b46c39056 0x1dd2362c80b03b7 0x223c44b88511c1e)))) (q (q (q (w 0x1b1e4e9880b10ee 0x21a436dc7d10c9d 0x10742e08a570986 0xc1427646e596a6) (w 0xdcc57546e58dca 0xdce4b188d90232 0x17441b981c912a1 0x193c32e865f1306)) (q (w 0x36fc2e846fd88d2 0x1e343ce82d50dfa 0x197c1b989830f4a 0x11a42d485af0cba) (w 0x1fcc54887a08dfb 0x1f4a383c2e7046a 0x36a437586270fe6 0xfac260857f0b0e))) (q (q (w 0x175456685d1042a 0x184c38281430282 0x16b4383811906e6 0x75c14b84690b52) (w 0x1c1e54682d505ce 0x8dc39ac3eb0f0d 0x1940a085d5159a 0x4641b986130e0a)) (q (w 0x1c1c3d288a70fb6 0x75c23485a90b5a 0x1c1e54682d505ce 0x2b342e882150e69) (w 0x1c140a181410baa 0x226408c83730c26 0x75c38387cb0f3a 0x16b416a8a8d05ce)))))))) (q (q (q (q (q (q (q (w 0x175623485a90b5e 0x7c41a084971001 0x40a24bc9990d1e 0xab43a380e7006e) (w 0x14944178da9052e 0x1bac3138497105a 0x148c2bf85870dda 0x8541bc83eb04ea)) (q (w 0x50c0a085d10b9e 0x20743d8883308d2 0x200201bc119104e 0x184c3828037059e) (w 0x1e3441583730c12 0x16b432786fd0baa 0x20ba01bc5a90b5e 0x40e29185250d6a))) (q (q (w 0xf3c1f783f102a1 0x12c454287d107e6 0x5445ed87088233 0x69406480bf1936) (w 0x20a421e83b907b2 0x11120a0c3410f1a 0x8565748157080a 0x95415e86530bee)) (q (w 0x4642c581410afa 0x8640328801024e 0x2bd470181418436 0x12c40f8834115da) (w 0x40c41689990d1e 0x10f432784010a46 0xdc3b585a91066 0x16bc415878d1052)))) (q (q (q (w 0x1e340f881408207 0x10047018e250682 0x12c457a8aed1052 0x20ac21e85a91066) (w 0x1920a0c64f0b5e 0x207c1848047808e 0xc1c27c8bdb11e6 0x464400858b024e)) (q (w 0x14746378229044e 0x380c71283410282 0x10042588aed15ea 0x16a4419843d0c9e) (w 0x16bc415878d1052 0x1b4c31082148283 0x183a10ac5130daa 0x7440ac422988ba))) (q (q (w 0xd0447e8275824e 0x3a840fc881f042a 0x1f942d685af024e 0x40c0a08801105a) (w 0x40e01b876b0f1a 0x29e2a98333014d 0x70c00082010a4a 0x188c31286310c6e)) (q (w 0x16ec4e182d103a6 0x273c11f89271ace 0x56c46c865d0c3a 0x135c6f08d208003) (w 0xa520a0cd39038e 0x97c585820199f6 0x8062ba8200842b 0x41c08289130291))))) (q (q (q (q (w 0x4163d780fd00da 0x2eec04a8c3502a1 0x2ec060843709da 0xc1c082801101de) (w 0x13840178a6b066a 0x2ee407857b0b16 0xbc53581050cad 0x203c05d826309c2)) (q (w 0x15c42e2410589f6 0x8040828107852a 0x85416f8e0b09f6 0x4160a08d39101e) (w 0x3a9c38e84ed1015 0x16f405d82bf0d82 0x10f467d857b0afe 0xa54070880f0f16))) (q (q (w 0x2044327840100ca 0x2ee2d488190b5e 0x1e47098b1f0d39 0x1ba437080cf0e1e) (w 0x139426a823f0aa6 0x1494147810700ca 0x2ec2b88da9102a 0x16a440c87ad0f16)) (q (w 0x204c255880d1006 0x16bc408864f0962 0x6c02485108177 0x1884306870f02b6) (w 0x129c35b86ab0cce 0x203440187ad08ba 0x1b2438e401b8e8a 0x202c14b80650dca)))) (q (q (q (w 0x356414b85250036 0x204c21e80bb055a 0x2064255864f0962 0xdc3b4878b0b52) (w 0x100408185af1022 0x2064082804f102a 0x204401b87690b52 0x193c21e85c70b5e)) (q (w 0x2aa4000401b8802 0x20342d487ad0b5e 0x33c36a40bb80ca 0x1e2c4028e130a56) (w 0x8fc40688030f5a 0x1e422e80ae820f 0x356421883991016 0x100411f81070176))) (q (q (w 0x16a440c87ad0f16 0x204c255880d1006 0x16bc408864f0962 0x13c40a40af80ca) (w 0x81c00d84db015e 0x10f43278401020a 0x16bc40881030b8e 0x16a440c80370ed2)) (q (w 0x2be02783828037 0x2ee153858d1b51 0x2a7a057cab3015e 0xec41dd840902aa) (w 0x1a5404380810756 0x129c35b86ab019e 0x203440187ad08ba 0x19411f84dd0612)))))) (q (q (q (q (q (w 0x16a440c80af102a 0x41632785af1022 0x356438e807b0001 0x414405843109da) (w 0x203c40687ad0f16 0x16a440c80af102a 0x204403284010c9e 0x81c1c141058b5e)) (q (w 0x16bc408810515da 0x193c2d4881915ea 0x384c09d8552820b 0x200c3d6878b047e) (w 0xeb44054107901a 0x1acc03d871d09da 0x154c37486e7019e 0x200c2d488190f5a))) (q (q (w 0x205411f880f101a 0xc1c2c581188277 0x14741a8821b0432 0x148c29288131c4a) (w 0x4ec0324119901e 0x2bc40a878b0232 0xe0c27c84e50802 0x16bc408810509f6)) (q (w 0x10f42d4881915ea 0xd0471241198c9e 0x1a2c2038813071e 0x41c06780010a4a) (w 0x2014032823f1c26 0x13ec1c182070232 0x205457a810509ca 0x200c406801b015e)))) (q (q (q (w 0x1da43c587ad1032 0x16a42d7864f1022 0xd2a000c103006e 0x173428684090616) (w 0x118423285870ce6 0x1c1e18ef7088a 0x17cc25786810dde 0x2e2c5e681d70412)) (q (w 0x260c34b865d17ce 0x186430d88d9133e 0x16a42d680e714fe 0x1d5a00dc2c7024e) (w 0xaec00d80af8862 0x21043e58401126e 0x8a444681271132 0x6e2d7882b058e))) (q (q (w 0xa8c12d86450c95 0x2e2c07481d704d2 0x19744718a7f17ce 0x6c329864d0bee) (w 0x20ac09385a90b5a 0x29fc057401b8b5e 0x6c15c86530bee 0x24dc114888d024e)) (q (w 0x16bc41582c70802 0x66a00dc5af0f3a 0x6c45b40af818e 0x1e9a00dc5af1c36) (w 0x40e72e87390bfa 0x4160e68e751249 0x110c27882cf110d 0x18644b4899f0572))))) (q (q (q (q (w 0x182a083cd471a92 0x12944b94119822e 0x4ee6a589770952 0x50677b85650d05) (w 0x25a44cf89830572 0x117449c81270c32 0x556190858e8293 0xc841ea80f90825)) (q (w 0x85675f87908403 0x37ea10dc4831769 0x2462147c2fd0b2a 0x982151c2fd078e) (w 0x131c744430b8126 0xf4460384b28697 0x8fc7084373986e 0x25b21ddc2330462))) (q (q (w 0x58c38f43c39882 0x1fe03f876b0f1a 0xfae068843112d9 0x3b5a1f7c0f30ced) (w 0x16242bb43f1882a 0x11961808b26880b 0x10224bc00d1865 0xc1414740418496)) (q (w 0x13c62618b2e851f 0x28ea286c3031d8d 0x26cc766451d9366 0x11a62348f168a57) (w 0xa8a0c4c18909dd 0x352c2a542a3860a 0x152e6a58a4c89df 0x7fa2b2ce8f1969)))) (q (q (q (w 0x15042f041ff8326 0xd60c180348b0f 0x19a2cacec9152d 0x130433c4067841a) (w 0x11262d98448841b 0x7622e4c2ff0b91 0x16cc0f241d9883a 0x1656190859483cb)) (q (w 0x26a0cac1270329 0x33ba04dc07b047a 0x8f42fe45d5830a 0x183627d84b28c17) (w 0x184e2ef838119a9 0x1382311c0791345 0x2a1a313c4f7138a 0x345a31bc53f022e))) (q (q (w 0x1d3a2b6c4450ada 0x267c137464581ce 0x9be4a1863b0952 0x11cc22989610ed1) (w 0x1e72325c43d08ae 0x39c361467797c2 0x6c40846798eae 0x326c0d246818b5e)) (q (w 0x1a0e41188010f1a 0x1e5a34aceab1015 0x376c3b246c1894e 0x1b964e884408d87) (w 0x1bae16389491275 0x14dc2ad8df90aa9 0x373c0a646ef98de 0x221c750881a8dfb))))))) (q (q (q (q (q (q (w 0x1c1e43087a7117e 0x1cd63a282a11031 0x1e4442781271009 0x1dfe0938d148ebb) (w 0x1e0e6a38a871a91 0x220440a86eb105d 0x39c40ac4787918a 0x1e1c44847bb9a92)) (q (w 0x1f5e02b81388f0f 0x206c45f83430349 0x1f6643087a7110e 0x1d423c4c789110d) (w 0x89c3b247eb8542 0x1fee4cb8ddf15c6 0x205e0af814f12d9 0x3ba2280c5011065))) (q (q (w 0x28c2cf48318dde 0x21441d98890908f 0x288c68b485d8f2e 0x89c57148718c32) (w 0x1e1c3d042279bbe 0x56451880ce9107 0x1884735808d01ca 0xeb45cb86b705a2)) (q (w 0x200c406874508ba 0x224e40488050f5a 0xe1a451cd6f0f2d 0x117443048a580e2) (w 0x1e84046885a9167 0x3c607880cc9177 0x26d43b482d51035 0x231e2c88c029183)))) (q (q (q (w 0x1c9a459c8b3109d 0x1c40a748c9847a 0x318c22a48d38306 0xb1c4d5491988a6) (w 0x260c1c5851e9237 0x6bc22e86ad040a 0x7342bf8835075a 0xa542bd86a7093e)) (q (w 0x207c100826301f2 0x208c41283d5001a 0x146c1a585208717 0x248e1ae8eae8a43) (w 0x147a492c41b0a95 0xfd43b345838b06 0x121c4bd89808ecf 0x1abe1b086ae925f))) (q (q (w 0x24c629e89d519a9 0x17ca4a4c53714cd 0x28f42bd495b84d2 0x4da4aec5911bb6) (w 0x3c690801515be 0x4de4ae80130eca 0x7fa4aecd85094d 0x1e92003c4af000e)) (q (w 0xc1a0ffc73d0542 0x36da2c3cb670b0e 0x16e417149719346 0x1c343858667139e) (w 0x174450282ba85c7 0x1c2e5a98a4e8b73 0x18024bdc41d0ced 0x19438a85a103f2))))) (q (q (q (q (w 0x18063c6807919b6 0xf5410084b30af9 0x107c39e499184c6 0x8f430089f902fa) (w 0x336c032871503f2 0x8044d1860180f2 0x1e3420e8db71a6a 0x10746db499d8f16)) (q (w 0x230430049a58392 0x1e7c4c8878d0f16 0x2eec4b989a50c03 0x26963cd8a430096) (w 0x26924b8c41d12e1 0x12a4b8c9710836 0x25c63cd897119ea 0x2eec3d3810f00c9))) (q (q (w 0x7242168a4312e6 0x1e6c4b88677131a 0x7262798766821f 0x1e4a087c79b021e) (w 0x1e92087c10f083a 0x267402547938b4a 0x43c3c987a3131a 0x1e9c521878d05aa)) (q (w 0x1e6c5dd876312e6 0xb5621880d0821f 0x43c6db810f12f5 0x1e8e2198e8a821f) (w 0x1dde248877712e5 0x28a24b8cd471ce1 0xb1440f499d8a86 0x7e442c49a58ede)))) (q (q (q (w 0x1e840b2877c9357 0x26ce5e98a4e82cb 0x12a10ac215103d 0x3466649b5947e) (w 0x366c29485109373 0x19740e988f70e1e 0x74e26587f318b6 0x251c0b584310e21)) (q (w 0x18cc0e9871f0e2a 0x158438b872b0e42 0x12ac39982670996 0x7e438f80bb146a) (w 0x74e25887310e36 0xafc16381b50e71 0x2ec57a84b103a6 0x26bc38d41d38e3e))) (q (q (w 0x129c3e886ab0956 0x168c6af8bd90e62 0xaac1568729002e 0xe0424984870922) (w 0x377c321852308ae 0x1ce4389858919aa 0x1c7c39682c7058a 0x168200bc71d057e)) (q (w 0x353a294c15f0952 0x89c3038d3909f6 0x1c743968e8b03a6 0xffc57687fa8b47) (w 0x16c629e85b08e2f 0x98c5d1898117fd 0x265c2028717051a 0x1c4238bc72d1d16)))))) (q (q (q (q (q (w 0x121c3d187130df6 0x1c9c0e98017125e 0x1cc40fc82751d16 0x132c38b84b10b46) (w 0x1c6c38a871d0ac2 0x7e44fd40178e4a 0xd5400b87310e72 0x1c7c228845307a2)) (q (w 0x1cc200bc71b0e3a 0x1c740f881f90e9a 0x44c00b41d38e36 0x74c6ad894d0e4e) (w 0x5e38d87150e3a 0xc1a0e9c3010415 0x12c4734420b9bba 0xb144a782728b47))) (q (q (w 0x1c5e0b7809a8e27 0x12a249c4931bfd 0x1784241837b1216 0x2cdc02544838a82) (w 0x1c6c1e88b9a8e37 0x271469085910bbe 0x13d45bc899d09c2 0x120c1838b47063a)) (q (w 0x252c34a44839312 0xb746ef469585d2 0xc1a38dc3ff044e 0xaea392cbc3022a) (w 0x16bc415472d954e 0x20823d1c8210e9b 0x32dc3d1494b8b5e 0x3ab23d1c0290056)))) (q (q (q (w 0x32dc3d1894f883a 0x3ab24c4c0290056 0x20d24cec49f084a 0xd04667845d1242) (w 0x49c4ce8683153e 0x208c3c6804b1002 0x20943d18b4f0772 0xa40158cb71312)) (q (w 0x2b640d2468380ca 0x1a0c04985a11002 0x1e8c5a783b91312 0xac3c680791046) (w 0x1e8e1e88b4e8d07 0x32dc41586831296 0x1eca341c0290056 0x290a490c057025e))) (q (q (w 0x2914214494b885e 0x2626414896d01a2 0x12c450583710f65 0x267634185af1056) (w 0x1ecc06185a31ac5 0x20a42588a0b186e 0x30e4ce88210d06 0x28bc02d84970f65)) (q (w 0x20841e88683147e 0x2e4a4d7c0c3133a 0x115c4128835059e 0x241c4c48a451302) (w 0xcac2bf8725022a 0x31c06088010af6 0x15c49087b30ed6 0xf443418829135e))))) (q (q (q (q (w 0x30e061899d1042 0x1a0c490c0f90f65 0x10ec2e0838a9303 0x105c1ea82630af6) (w 0xe243d98ead084a 0xe4418b80c3129e 0xf544c0832b0826 0x2f621c5c6830f66)) (q (w 0x32ec6dd8ead1052 0x1a0c473894f104a 0xe44048838a8723 0x14d45ac8ee88717) (w 0x2f7c52b88728723 0x226c6f3443b8b12 0x1ccc0b787a08d07 0x2fd41a34829905e))) (q (q (w 0x288c56c8514868f 0x1ec0fc89430c76 0x1c7c400806511a2 0x138c2558cb7105a) (w 0x13cc41783250396 0x20cc2d7882b173e 0x20ac3c68da10b52 0x1ecc41089950b5e)) (q (w 0x21ce09384449043 0x234611e807b019d 0x1e82361c97d0d85 0x27aa473c73300f6) (w 0x5ac3d2494f804e 0x13645ef497d8ebe 0x9e613c82771bb6 0x2b5226cc5890c25)))) (q (q (q (w 0x162416b85db06fa 0x3413c826517be 0xed436242799396 0x168451a8883002e) (w 0x13545eb8da9092a 0x20842e287d10966 0x9e40058065001a 0xc0415680f3052a)) (q (w 0xf200bc351069e 0x68c16f44958d02 0x57c4a388170072 0x5c2b88afd092a) (w 0x2b541a7837f191e 0x9e4005800d1042 0x3cc156829504be 0x68e1a88c46802f))) (q (q (w 0x2b541bf88170929 0x3b1464781bb15fa 0x5c1328bf704ee 0x3cc14a8279001a) (w 0xab44e58bdf055a 0x5c16b8bde802f 0x41200bc2ad1396 0x5e00b81c50396)) (q (w 0x22344088a2d116d 0x16bc082c8411132 0x9e601e8c9310da 0x1e8427f82f90eb5) (w 0x1a062798b9e8c27 0x13942ed89cf1a61 0x16246a784570c3a 0x386c00d860f11c6))))))))) (q (q (q (q (q (q (q (q (w 0xf8419d48838c9e 0x282413c433b9a9e 0x275c44d88830676 0x34410854f047e) (w 0x5c2d7864f0016 0xf407384a300ca 0x2eac15f8dde8677 0x183c2fb81d108ae)) (q (w 0x22440328613093e 0x2c0068821002e 0x22e440a85af0b5a 0x193c0e58325196e) (w 0x1a0427f8881007a 0xe4c1be8ee483a3 0x16240e884651662 0xc9465b868109f2))) (q (q (w 0x131401e864f0396 0x12b403241d1973e 0xe646d08079146a 0x231416388b9064a) (w 0x3441084ff03a2 0x72c1928cb70016 0x1a0440a803d0c9e 0x1ca20e8c6810f42)) (q (w 0x202c3cb88971506 0x1c8451687388c27 0xed438e87310e56 0x20547088c9c8e53) (w 0x114408986130e52 0x295c21583f5093e 0x162c2bd825507c2 0x3af46be8307079a)))) (q (q (q (w 0x1e404987a31042 0x34005806513ae 0x32dc262868109f2 0x3ad45cf83250396) (w 0x3b0a309cafd064a 0x72c0058e4d0b2a 0x378c21b472b95fa 0x2e7c27c8325002e)) (q (w 0x220e34086130e56 0x2364387869d1c09 0x27e40e8865d1cba 0x89c0a882bf05ce) (w 0x97c3b280dd146a 0x12ac27d829500ca 0x1cac647882115fa 0x57c16b84270c26))) (q (q (w 0x1a040f586ff0316 0x3684218800d0016 0xdfc1a089d700f2 0x32dc4418a5715aa) (w 0x2e7c26283250396 0xf432789d7004e 0x74634086130e56 0x2b24254815f0929)) (q (w 0x132456a81d1085a 0x2c1438c41eb8b12 0xf640f581d1085a 0x238a0f5c427001a) (w 0xa5c16bcbe711b6 0x21ec3f0816b01ce 0x1d544e5879b09e2 0x6e40d981b7101e))))) (q (q (q (q (w 0x34410843103d6 0x36c20f5c03d0016 0x10740f5832583a2 0x1dc42ea875683d7) (w 0x5bc305811901ce 0x26dc29c41198b5e 0x464397822109da 0x1940fc823f0d06)) (q (w 0x324c43688111136 0xd6c01e85af0cee 0x20840f581d115aa 0x5ec005800d083a) (w 0x314a08cc1d103d6 0x93446f82950a06 0xc2c1118a9b004e 0x82c18d84fd04c2))) (q (q (w 0x352c0068b1b060e 0x12cc56e8119002e 0x7ae0e88ad506b6 0x7ac2598b230649) (w 0x7ae0e88ad506b6 0x10dc1808b470455 0x7ac24a8d4b094a 0x4640e88017093e)) (q (w 0x34c083860083d7 0xa540a5825513a6 0x2bd42e18c8f01ba 0x233c259855515c6) (w 0xdf41bf849f00ca 0x63c1a0834f067a 0xee438480790052 0x2b545ec84250842)))) (q (q (q (w 0x294c62189e303d2 0x352c0f580fb0646 0xa608c81d1001a 0x2b8a069c1d11202) (w 0x1bf40a58077070a 0xa2c01980790f76 0x236435984a708ae 0xba406e865d0cca)) (q (w 0x340058297054e 0x310c1918029146a 0x323c08c8425031e 0xce07d8a5307a2) (w 0xdf457187290f0d 0x1e45ec8709067a 0xf4421083991396 0x294c481803315aa))) (q (q (w 0x166401e80fb0646 0x34c01481190b5e 0x226c1298bd88067 0x3ec1918ec30b32) (w 0x36c4019809303a2 0x282470d407783a2 0x89c45b8279075a 0x357435984a708ae)) (q (w 0xf449385af0cca 0x74401481191926 0xaac15380330126 0xcc0f4829700ee) (w 0x204419d879c80ef 0x324c01e85af0eae 0x4640e881e9002e 0xcc03b80930052)))))) (q (q (q (q (q (w 0x224411f86c48067 0x19401481190066 0x16641e8833d03d2 0x3ec1918a5317b2) (w 0xcc0e8888d1116 0x219203bc0650232 0xcc44680770b5e 0xce0e880650232)) (q (w 0x20bc41281e91265 0x3400580331042 0x5a014c0290232 0x464014849f084a) (w 0xa61528cca802f 0xce06280c1145d 0x1de4b6841f01a1 0x1dc01e84310a91))) (q (q (w 0x18a069c0d112da 0x244c1a9806b0ffa 0x32bc25440638122 0x4664af8be6820f) (w 0x319a0e8c41d0b3d 0x2b220f5cd231a42 0xc841c98ed919ce 0x1274102420b8096)) (q (w 0x8ae6dd83510447 0x94e124806f0ff1 0x1eca130c079122d 0x1aa432d86f9145a) (w 0x371a152c96f0de2 0xe9c44a430b84be 0x8840c48d028637 0xc8e1ba891c8313)))) (q (q (q (w 0x2a8a192c96b0a7d 0x3ec49041e783ce 0xdd63e682de8677 0x1d5a1c2c5a70ebd) (w 0xd4448584278b4e 0x10743af8755149e 0x10741c2449d8e96 0x2744d643858eae)) (q (w 0x380472d8e450952 0xc8420e85610376 0x242c1a789a306f6 0x1d54527874b070a) (w 0x1c442948cde89e3 0x1d040f480650e7a 0x1d6410087470e8a 0x13c4004874f0e96))) (q (q (w 0x242c1a9834f06f6 0x1d543a58a4f070a 0x14dc492449d893a 0x140e29b8d0c89e3) (w 0x140c294c5a50011 0x14dc2ad841d0ebe 0x140e1c28755149e 0x14a229cc20b0a51)) (q (w 0x1d545218381174e 0x1074294875e8a93 0x1fd42058b868a53 0x10743aa85c70a52) (w 0x140c1c284150836 0x16c41ac82048a07 0x14ec258851b1332 0x10542818761076e))))) (q (q (q (q (w 0x12741c483850a92 0x1d54527841d0ebe 0x7e450d43858836 0x1d0c08984ab058e) (w 0xd0452a8b190e8e 0x16940048e9907a2 0x10743af84150b8e 0x290c1c287450eb2)) (q (w 0x2a3a1dbc41b0eaa 0x104c04b818b035e 0x3040a282dd14a2 0x25dc2f08a1d0e82) (w 0xdfc1be807d14aa 0x2474c83d106ae 0x10743af8a4f0b4a 0x1d54521849d0712))) (q (q (w 0x5161db87610836 0x234093815f04dd 0x1d0c39e823f1d42 0x127420e875f0b4a) (w 0x1d1426583850eb2 0x9be3a381450e9e 0x155468e84f71a79 0x1d6c2a085e1143a)) (q (w 0x293c20d897304de 0x1c2c388426f8eaa 0x7e42348a5f0e76 0xe143ac849d0eaa) (w 0x1d3c3a28065058e 0x1d1c1378761028a 0x1d5429c84a902be 0x109c0a2841d0ebe)))) (q (q (q (w 0xdb20a2c41d0ebe 0xb8c33185cd139e 0x2e24611426f85ce 0x32dc00442e38962) (w 0x116422d898686db 0xede26c8008870b 0x2220dc48517b1 0xd8c0044427986e)) (q (w 0x7f623d81fc86c7 0xe5a22dc4c91399 0x183420244698a0e 0x11ec228449d9a9e) (w 0x140e543853e89b3 0x58e03d811702c6 0x22283c57d0011 0x95c15c45299dce))) (q (q (w 0x2e9c00442c98592 0x152635380088a73 0x222bec04b15c5 0x12340fe45999372) (w 0x107c2c0898c83fb 0x12364b680d107d6 0x8821b3c367103d 0x5ac388410f821e)) (q (w 0x5bc39e45818e2a 0x2a822c0c58102fa 0x164c54245b1824e 0xb1c0a44593970e) (w 0x182e4cc80088c03 0x22306c4b115e9 0x158413243d187a2 0x97e12f800884cb))))))) (q (q (q (q (q (q (w 0x222c6c58d0011 0x15e400445918b22 0x15de2bb80088af3 0x222bdc57b0011) (w 0x15840dd44b18962 0x15c62b880088377 0x222bac5750011 0x15841ee456f8ade)) (q (w 0x16262c4800887bb 0x221e6c3cd0011 0x15841ed43cf879e 0xf7e2b083de87b7) (w 0x221ebc3d70011 0x162c00443d587aa 0x98e13180088b17 0x264a309c5611329))) (q (q (w 0x158425b464f8ac2 0x198e51f8008896f 0x2225ac5610969 0x2b8c00446819632) (w 0x1aa658580088d4f 0x22362cb290011 0x2e1c004446588ca 0x1c262b08b3c8dff)) (q (w 0x22388caad0011 0x2b7c004471991e6 0x1a3e34780088e53 0x22395c561176d) (w 0x1f44004455f8abe 0x1d0e2b08b708e83 0x223aacbef0011 0x30e40044787958e)))) (q (q (q (w 0x1f4647680088f37 0x223fac9970011 0x2be400447f99902 0x21b6694800890cb) (w 0x22441cabb0011 0x34ec00448df9a9e 0x23ce577800891db 0x2248ecd650011)) (q (w 0x377c00449219ac6 0x190e3218008924b 0x224afcc970011 0x2bd400443ff87fe) (w 0x26266e380089303 0x14c2486c90d0011 0x15846d845318ac2 0x265671280089327))) (q (q (w 0x399a4cbc5611ca1 0x15846a149998ac2 0x26be5428008933b 0x224dccb070011) (w 0xdc400449119222 0xf261e4800886e3 0x2210dc5610435 0x3a9400445958b2a)) (q (w 0x27067348008937f 0x22025c04b0011 0x3a6400449c79dbe 0x8be2b0822e939b) (w 0x224e8ce0b0011 0x101400449d593ea 0x12262448008880b 0x46a0bcc1790011))))) (q (q (q (q (w 0x32e4004411b8ac2 0x2ee05d800893bb 0x22467c561119d 0x18b4004437386e6) (w 0x80610080088c5b 0x24624f2cabd0011 0x89c00445618ac2 0x24664988008844f)) (q (w 0x22303c6070011 0x231c0044931936a 0x1fee3fd8008918f 0x22357c6af0011) (w 0x4dc00449919322 0x1bae3758008826f 0x22105c20b0011 0x124c00444838906))) (q (q (w 0x10ee21d80088927 0x22185c30b0011 0xd1c00445a38b46 0x30e0618008868f) (w 0x2238dc71b0011 0x1e8c004438b8716 0xb8e17180088f47 0x2224ec49d0011)) (q (w 0x164c004457d8afa 0x2630680088b27 0x2052110c94b0441 0x2bdc416460d925a) (w 0x24b6411878d1002 0x19ea2b6c3430ad9 0x15042cd467b80ba 0x166e0dc85e10bbe)))) (q (q (q (w 0x252e05d84b31301 0x53a2e8c9830ba1 0x141205ec0bd0272 0xbec72541398a8e) (w 0x141608580a0829f 0x246a4dac0c70af5 0x178a4f3c2350a46 0x13f45fe47778eee)) (q (w 0x27ac5b382b493d7 0x2dda4f5c543036e 0x16b401e49ef96fe 0x27d62d4850093e3) (w 0xf24fbc2491d45 0xcd462549fb8b52 0xf0e26c83c2866b 0x17d66b3823f0be9))) (q (q (w 0x27f629a8ba911e5 0x2bea502c33d0375 0x286e26182ff098a 0xaac1538d3913d9) (w 0x291c41a49ed9436 0x1ddc4564a1b9182 0xbfc15f82c7058a 0x299217fc4c70992)) (q (w 0x8fc45084c7098a 0x12b4592889c8eef 0x203c04682ff024e 0x6e47178b9510aa) (w 0xc0c0db81b30986 0x1ddc43d84c7098a 0x107436d87bc85ff 0x1324261806505fe)))))) (q (q (q (q (q (w 0x6cc6538cab060a 0x21a217fc1b9036e 0x357447085af083a 0x6dc0d981b905fe) (w 0x13242d2886c85ff 0x107445484c305fe 0xbfc2d687bc85ff 0xc0e0db81b90366)) (q (w 0x272c44d828909bd 0x13142618e2f0b5e 0x6cc0dc81b70f7a 0xbfe17f83030c5a) (w 0x237c7178b951909 0x131426184df0512 0x6cc31682ff1116 0x352c45081b70372))) (q (q (w 0x131414388de8513 0xa2614488e10c5a 0x222c2d58c571909 0x21a46a588a105fe) (w 0x28b2144c2890b5a 0x385c44e80650d62 0x12e440782890fc2 0x6e40d98cab107e)) (q (w 0x228417f888b036e 0x32543e241b39a96 0x6e62d08091036f 0x31436c805b1211) (w 0x1d8a144c677004e 0xb1c16281030c86 0x1e2c0fc89f9057e 0x263466c8b8f1a6e)))) (q (q (q (w 0x1c540c0823d1cfe 0x38407e81b30f1a 0x19401380c500f2 0x1b6402d82891216) (w 0x3f2013c0c5004e 0x5c4c64103929e 0xe5a07ec0c501fa 0x2d343cb835d004e)) (q (w 0xef2013c0fd07de 0x2d341e680270122 0x39fc07e83ef0cee 0x3cc4c68d2f0366) (w 0x9e20680c501fa 0x40a07ec5ab1021 0x1b7a081c40d018a 0x40c07985730b5e))) (q (q (w 0x38e40cf4103818a 0xb4062810309c6 0x15402f814a8207 0x17e2c7810280ab) (w 0x56c30d86970811 0xf418483b900f2 0x1682081c35d072e 0x248c23e83391906)) (q (w 0x6cc081815f01a6 0x104401380e1122a 0x60c2ec410380be 0xa266f6898a8303) (w 0x2ffa17fc173105d 0x17c20880c50206 0x6a41ef89d08207 0x40c0d681ab0822))))) (q (q (q (q (w 0x6cc062805f005e 0x6ac0d48e2e8607 0xf841ed4305835a 0x6ac0d482a50c0e) (w 0xcb219cc1b3035a 0x38dc032833918ce 0x1f140b983050f5e 0xc0c697819f1042)) (q (w 0x10440178103005a 0x38bc062802700be 0x40c0d481ab035a 0x31402f8411005e) (w 0x286c4608800804f 0xbe4728832805b 0x17e4e989710881 0x1560af805512d9))) (q (q (w 0x66a081c4471979 0xf7402541a99826 0x6b60d9870a8357 0x6ae18084850355) (w 0xc1a181c1b30ddd 0x6cc4b943058366 0xce60d988f4860f 0x2a521edc1b3149d)) (q (w 0x6cc52b43dd8366 0xf860d9842887bf 0x521f7c1b30dfd 0x6cc00940158366) (w 0x3e0d9800e8027 0x2afa208c1b317b1 0x6cc5a344298366 0x12b60d9855e888f)))) (q (q (q (w 0x2f7a25cc1b3177d 0x6cc62244c38366 0x131e0d98b66898b 0x284a264c1b30ec9) (w 0x6cc62f44df8366 0x157e0d98c2a89c7 0x2b222b9c1b30fc5 0x6cc44145d98366)) (q (w 0x18b60d98a4a8c37 0x2482358c1b311e5 0x6cc32146db8366 0x7be0d981ee8c87) (w 0x37a2377c1b3181d 0x6cc6f546ff8366 0x1d960d989a68e17 0x302a04fc1b3013d))) (q (q (w 0x6cc3ee47778366 0xf2e0d983ca8f7b 0x26fa3eec1b31d75 0x6cc4ba47e38366) (w 0x20860d98ece901f 0x3b4241fc1b31da5 0x6cc50f48558366 0x21ee0d98a4290d3)) (q (w 0x2eea441c1b31a3d 0x6cc6fd488b8366 0xaa60d982a89137 0x46a44ec1b313a1) (w 0x6cc1f1411b8366 0x2b60d980ac87c7 0x37d2450c1b31bad 0x6cc1de48a98366)))))))) (q (q (q (q (q (q (w 0x13b60d984ec877b 0x18ba456c1b31a45 0x6cc32b462f8366 0x181e0d986068caf) (w 0x161a3fdc1b30ff5 0x6cc3b345878366 0x16d60d985b48ecf 0x248a470c1b31365)) (q (w 0x6cc0e948e58366 0x4de0d9813683a7 0x82a418c1b31061 0x6cc21d420b8366) (w 0x7260d981c88877 0x7aa1a3c1b3068d 0x6cc0c441eb8366 0x1c960d987248313))) (q (q (w 0x882083c1b3020d 0x6cc29442218366 0x106e0d9841a8a53 0x7f22c9c1b30b25) (w 0x6cc17141fd8366 0x23ce0d98cf485c7 0xe5a0d9c1b313f9 0x12cc21348f595ce)) (q (w 0x248667984b89213 0x15ce1ae83530ae5 0x200a491c40b0659 0x18ec511851503f2) (w 0x200a4b9c2f105da 0x10424b9c9731286 0x2f541a349759602 0xbb443949a78962)))) (q (q (q (w 0x2e241a3487385de 0x162453149b38962 0x5cc385883c937f 0x57c40e878f07d6) (w 0x272e1d2883c87d7 0x137a4e8c4b11821 0x4561e8835b022a 0x4bc04680771b15)) (q (w 0xd3c32d878f106e 0x296c4e6851d0226 0xf441ed88f3148a 0x27f61e8807d0fce) (w 0x162c509c5a91091 0x196c0e58ba3060a 0x20e44d78a450a56 0x14ae258837113fa))) (q (q (w 0x2e8c1828355188d 0x12c41b8865b0396 0x14ac1e68b9d1437 0x2604509452b8962) (w 0x286c0e383610a42 0x14ac43d84771746 0x14ae4fe88390962 0x230442282850d39)) (q (w 0x11ec23e85511096 0xbc4176845710f6 0x30b2142c843103a 0x200c3b681f9058a) (w 0x20740898131091a 0x1a9c42548c19086 0x1448785230a4a 0x145436a86410b2e))))) (q (q (q (q (w 0xbb411f880303f2 0xbdc17982f505e2 0x212442187e7103a 0xaac2b785c4800b) (w 0x1ad40f58b2b1566 0x211402784f30176 0x16a442483df000a 0x20e4265852b050a)) (q (w 0x16bc41c400593fa 0xa160028841083a 0xa14179c5a71091 0x6a2002c0051082) (w 0x12c41ad890d06e2 0x199c1f587f28353 0xbb4163869d0daa 0xa16422881d05e2))) (q (q (w 0x2894180847f0851 0x8fc4b98079077a 0x210c142884b0fce 0x20dc00b88030352) (w 0x21042d48849103a 0x6a641c88450b5e 0x6a4142c0051395 0xa1442241a9908a)) (q (w 0xbd653b8158850b 0x1e3c0b98a0900f2 0x241c51784570226 0xf44002883d103a) (w 0xbde14288370352 0x198c3f3823f1181 0x26445c0865b06ba 0xf44142883705ee)))) (q (q (q (w 0x6a640e88450352 0xa161ae89130cc5 0x44c599808d0fcd 0x1e3c0b982ed05d6) (w 0xbde002883d103a 0x1b6c07086990fcd 0xbac3c7817305ee 0x1441e881d05da)) (q (w 0xbca142c285106e 0x26cc1aa88410822 0x28a179c9cd0352 0x941bf872110d2) (w 0xd94213879b074e 0x2e042598413106e 0x20f43d1807d01f6 0x27340d48285000a))) (q (q (w 0x2daa17bc2f307a2 0x125c1b284131656 0x196c4c880f906e2 0x6a44e682f305ee) (w 0x2d7a179c28507a2 0x4bc401876d16c6 0x1441e881d0fc6 0x4ca17bc4570352)) (q (w 0x3ec36d862d090a 0xbcc14283d10cb6 0x20e2142c2f305ee 0xb8a179c2850b52) (w 0xf5c59542e3934e 0x1d2435a865b0986 0x102422b80e7122a 0x20740b982ef094e)))))) (q (q (q (q (q (w 0x1b3c34b8005107a 0xe3c41b80170d66 0x7e428a86d30d12 0x210417188431006) (w 0x6a414288390b5e 0xbb417587e705e2 0x1617988490f1e 0x2d820d4c45d172d)) (q (w 0x2acc4af8a0f1152 0x78c46f42858962 0x2ec548804f0c0e 0x1b4443942e389e6) (w 0x200c179c78f03f2 0x1441d82f105da 0x16245e5841085ef 0x1e3c1f581a486cb))) (q (q (w 0xc14131872886ff 0x14841af83510cb6 0x12c44c08bdb15da 0x21043f382f71086) (w 0x16a442480170b5e 0x20da17bc8371072 0x1e41bf43eb872e 0x1441d82ef05da)) (q (w 0xd44208437f9006 0xbdc41b837f07d6 0xdfc179884286ff 0x20ec40182f105da) (w 0x2102178c7e7000a 0x1d22179c5a71346 0x5cc0b5883d083e 0x207417782ed034a)))) (q (q (q (w 0xbdc40180051076 0x212417980790f1e 0xbc641b82f705e2 0x1a84343838f0fcd) (w 0x200c002883b10e6 0x1e3c17682eb05e2 0x142d58840800b 0xbce2d6883885e3)) (q (w 0xbb40d280791346 0x1e3c0b9800505de 0xbde178883d103a 0x142d6890b1071) (w 0xbdc41d835b05e2 0xf7422842f79006 0x12e41b0837f86aa 0x1db41eec4210eee))) (q (q (w 0x20e408981171076 0x16b459981a51092 0xbdc41b808d0b4a 0xbbc17682eb1006) (w 0x20743c78173000a 0x8fc4b942ef907a 0x169442442f7903a 0x1e417b884515ca)) (q (w 0x6ec17888431346 0xbbc00282f3000a 0x6f46fb8ce085e7 0x21142878c670a46) (w 0xbdc42486411446 0x2342d2868b0d0a 0x6ec1798837071e 0xbb417582ef1086))))) (q (q (w 0x1f9c178878f000a 0x212420e883885d7 0xbac00285a50b5a 0xbae42a890a800b) (w 0x127c3a880e71379 0xbb63cb8297055a 0xdb2177c4b10ea9 0x31bc1a342f18396)) (q (w 0x1f4217bc4b105e7 0x1ca418f850905f6 0x148412f898107fe 0x12c417b80610d1e) (w 0x7861b6871903c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,562999987039322144),(1,282281160255049905683988545575),(2,67),(3,2312457168329683110406533138440232),(4,1121525515335147634),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,16711803015),(13,76170813119897916750127136),(17,60452784991338113027678348),(19,14161666199),(20,6678442016945168629896),(22,16912711741),(23,10552654622724272693270),(25,1058466322848080019),(26,66498484036594681941008529),(27,562999987039109149),(29,761196308224704647),(30,1753174),(32,1085494515131949201),(33,1008926173768163386),(35,2914918868503589281818),(37,995415378846400626),(39,136905372786861),(42,8265132248550264102945),(47,856730677777242087376860889119),(49,113813211979915),(50,46),(51,60486364449180741304786930597185806368),(57,1139523417747366029),(58,896306371543924372040243961903),(59,14429683745),(62,127008023134343),(63,10470162465),(77,19647258389713345988214801),(79,75262126214058377735159947),(83,61146921975065661993044060364001869858),(86,14832754830),(87,806238351946498182),(91,1049465722005741770),(93,1121528813870030962),(94,66498963705985443386458250),(97,1058466318552809536),(103,71946493676246668789299004826024402958),(104,10470228001),(105,10469253151),(107,73751411801025943633633427),(108,76171477229674284435521568),(118,12802450258153376571421),(120,64987511238522682488291475),(126,15435980858),(129,995413179554685074),(130,5111736740242307566282292647551008),(131,139103322169504),(134,309519165923766780676683456544),(135,1013419877589983262),(136,55616380669045303061651592),(138,9335110967620418527346),(140,13023964301730452537376),(141,76473450479738445626982515),(142,76171219020334487509377181),(150,8377647825138995449960361045000223),(154,14631010459),(155,76472675576862014193336434),(156,9335151492319476555933),(157,1139543211977072800),(158,50180425894265383641185104880162127906),(159,4543725271080200331882919317602444),(160,517286689366230118061172669833153459150879),(162,123709487775768),(163,6973661979718022447240),(164,2535585955985303143781221217329166),(167,136354475909272),(170,127008023109771),(174,18136064199188363872485390),(176,15032860705),(177,18136064221712409658892305),(178,1080949679992610849),(184,37782510941167466200686609),(186,131956429406266),(187,528181378281776867204016186337521666637856),(188,76473745654662473360932978),(189,9187564042676491477199),(192,66496713050082214595928203),(196,1085491219147202705),(202,492781045625923436017268661065435272437774),(203,194621209362531),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,299613830707999702000601530415),(209,1058470171139219594),(210,27506087995559712257204238),(211,14905419600110310195234),(212,37783396411922195417628704),(213,66801084584032741841150098),(214,123709487816849),(217,9335174030111171895410),(218,9335174029561348718773),(219,1008886590141939745),(220,8265073670418691309601),(221,15705333875),(225,1324114368224616454),(228,1121528813870358728),(230,126455112851590),(232,1121528263040680080),(233,9187564045424532250829),(236,9335110970919289053399),(237,4746638510283860993235333023129632),(240,1058472919313768562),(242,1080990363399692385),(243,127006882013353),(244,118211392708743),(245,9187564043223227007144),(247,9335137998565105172637),(253,17780452848009533727295386665674227718),(254,9335106470618532126927),(255,1116976274834137118),(256,1040449725315309682),(258,11544125578),(261,1040453024588947570),(262,57491484122092335728539755907505143818),(263,990912328638890130),(266,113259898847265),(267,139104396075234),(269,9335169526510470668403),(272,123709756219537),(273,1085496716369944714),(274,11585361481450729627674),(275,1139547609687761010),(276,37782510941182860168790047),(277,1085496716705767562),(279,9335169526510873321587),(288,136355549724784),(291,86441406191734919298015257),(296,11142914397690499817514),(297,8892109852585470599310),(301,1378164161628233746),(303,12148170866),(304,129206509477903),(305,12013690994),(306,98968060182643),(309,1360215733547810830),(311,309521583996838996413585424416),(313,11806208973589243486237),(314,2312459644815663473041492838440974),(316,5111761502069724888020340655382560),(317,136904768463029),(319,1135043461982617785),(320,75264524642109967228846280),(322,1139543212648358002),(324,94909827478768918754459674),(327,1139547609620979900),(337,1139531116678127770),(338,41875550224929795667250472380984057888),(340,42041298039091981039655947453574930446),(345,136351858401432),(346,1139543211641249949),(356,11585073224685896048666),(362,136904298430497),(363,309512515282083774287235506198),(369,1139547611097522290),(373,1058472921126330575),(374,616561846235745496803427352590),(375,129208120156274),(376,1058472919313735794),(377,1058472921193070706),(378,3579082699059637731342),(379,129208119804018),(380,10551929459065653248025),(383,1080925489729904671),(385,1085496717980836020),(386,14228750536),(387,139103322218696),(389,8338910223695376171122),(393,8523382168583599734931),(394,15053002578592818323462),(397,1117015860943904785),(399,8892398125847945208020),(401,307042076882518938999410982946),(402,11621714496409299034126),(405,8486470663288824971407),(406,126458200121478),(410,15503794342),(412,14430077081),(413,118207634554944),(414,129206509478086),(415,131956428898368),(419,129208120082546),(420,15052948530999511834634),(421,130304208887976),(422,12175328519691929477130),(433,1032479775902164654429017956383),(434,9335174030110165229682),(435,927827290380050463),(438,1058472919313989746),(440,124259511984242),(441,70730241089731879131857010),(442,9298280541963484111028),(443,307042076882487431396084695084),(447,4766911016672049768654339180806282),(449,98967590600762),(450,117269494288334069109948482),(453,71032878373021099343364160),(454,123709756252305),(455,12322780866295170981919),(456,76473450479738995382894798),(470,1585335794821455904),(471,4746638510286148659715899820072974),(473,279798327561762288056119066655),(475,1139547608681250930),(477,91282754871937933362118670),(478,1040451924674601102),(481,1139531116342100001),(482,12470512451469814947858),(484,1139528917520367730),(485,8302003220902327795859),(486,120410819158130),(487,117112149532786),(488,120410953375858),(490,118211661160562),(491,120410684416114),(493,15101255884),(494,75264303227131839334555802),(495,16711950540),(496,15101165721),(497,15100780697),(503,76171477279255118197964914),(504,123709488201848),(507,121509928083654),(508,8117526762517664342156),(509,86441553765684210439553055),(510,827016490425324027076103684110),(511,139103388999794),(514,1139547610090717298),(519,1441271737995706424),(520,16711868620),(525,1121517817948725405),(531,1017933926738837618),(532,76473745650166570851860680),(538,614091105531285609867438661781),(541,76473745564587181741637746),(543,9298280541963685781725),(547,139104396075212),(548,126452830773345),(549,614088989948012807706387939480),(557,134702188298408),(562,9335133493865563725938),(564,623996742093032377856529334414),(570,2028478672963555933725056765018140),(577,76473450461718548955234418),(580,1139547610023698546),(581,9298240005718076661856),(582,1277985),(583,264946977058585738679398121486),(585,1139527816330846322),(586,1135033564566044704),(587,1035948325248549011),(588,267427390608980068933149515790),(589,1085466478122246202),(590,76473745623131776531898482),(591,15033630753),(594,1139543211507310793),(598,1139547609620996210),(599,34458075442046894512341010),(600,129208120270962),(601,15705358563),(602,15436898419),(603,1062974317032202355),(604,121510733349021),(605,1080982118203474032),(606,119857237147681),(607,86445796863649464919375904),(609,16711778457),(610,986406529988247702),(611,139103053611165),(612,98968060395688),(620,1139534415481421978),(623,1139531116342493384),(625,8523382168583801094294),(627,13577348635934797389872),(629,9335137995815588044944),(630,136904298438801),(631,1135039612953886941),(632,74962293205222908206178509),(639,1080983764852793371),(640,136354475212833),(641,148570637919755583192276615182),(642,5903647236253392421004),(643,124258908258418),(644,1117024664621220008),(646,1139544861915750605),(654,1053963273782313099),(656,1058470170803470504),(660,70730462468694406227099762),(662,1117024664419352673),(663,277331515939561726010775109666),(664,16644751475),(665,13429788193594314162220),(668,71335294367430789385797746),(671,10551803340134145040398),(674,1121528812594921645),(676,1139547609016713330),(677,1117025214578606280),(678,1135039063399170220),(680,1135039612953878729),(687,76473081472792229632860314),(688,8080637785666051260531),(690,10552618591730646843504),(694,7343088965789655503642497999257626),(695,134705409843314),(696,134705409581170),(697,9187428922041809649803),(698,124808731189362),(699,134155586912370),(700,134155586650226),(701,134154512908402),(702,76473745632143375913828466),(704,83572547919905),(705,1062978718233239690),(706,309520072249192106574746091552),(707,9335137985368885264541),(708,139104933027954),(709,136905641074802),(710,136905640812658),(711,13893157003),(712,139104664068210),(713,76171477279255118063509618),(714,72544072541027534774648946),(715,11142342363015744405542),(716,8486470661086043594866),(717,9335137989766931775669),(718,1558361475654434842),(719,131956429406352),(720,15033565217),(721,1058472916428152946),(728,94905288935630121780789279),(730,1121528814138876129),(731,8892321555856307388570),(732,37782916774041237999403034),(733,14508844018487257410486286),(735,1121531012893655225),(740,14430052505),(744,1878069771338743868),(745,1139547611097038878),(746,123709756252313),(747,127008760782983),(748,14832722120),(750,14206428078128464511811598),(754,14351864145614343323654),(755,120410415939723),(756,14499438098204019736582),(757,708169410360348741612343779360),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,34156139369243294849949728),(763,3514655),(764,3547451),(765,9150620974240502358075),(766,14508844018487257410486289),(768,2535585955985303166299219354181646),(769,117657945956491),(770,14462634676551925514246),(771,9335173996571838972018),(773,1062978720179241074),(774,131951865233469),(775,29319845736439718850330655),(776,9335137998015349202993),(777,14362239040),(778,3416349),(779,309517654212945806846964482062),(781,9335038899576925937778),(783,74957828291418468139728920),(784,3547423),(785,127008023109647),(786,14647165183078376472610),(787,132506654916777),(788,11585037196439035723823),(789,1765477032278147158),(791,9335174025161289031864),(793,155186539809360769894013406616960666820642),(794,14020610932255106760753),(795,18136064199188913963900942),(796,2629935),(798,3481903),(800,3547439),(801,9335174000970690699378),(802,8043465012764586795031),(804,4427745561524495081490),(805,66196141712057802028720186),(806,3383611),(807,16643940416),(810,1711498158918041660),(811,1121508467535921286),(812,911200040096166724809433808943),(816,7464550728467797809643830102319151),(817,986406529451376754),(819,3547457),(820,3187043),(821,96723363809133163582980128),(822,1819520227806593110),(823,14647165200672710262850),(824,14942313105852063088706),(825,15052993570294320398402),(826,1135030266030170142),(827,15436791838),(828,569498362565541990585361358879),(829,8117414163180929843339),(831,3318091),(832,9298276030116244635762),(833,9187514500331542896742),(835,3481935),(838,940939013525403965817992208413),(839,1062978720179503218),(842,96722330395131223055204400),(844,23879015370789649801011222),(846,13356005721448725102666),(847,41875550200192758054972048994059280416),(849,1117024664487215302),(851,1139547610761887858),(852,136903292002418),(855,8670956121169920614514),(856,9335174027361318928498),(857,3514721),(858,136905372827879),(860,3219811),(861,3285347),(862,3285357),(864,1585390220311003166),(865,1139531664017686696),(866,1139540463198052466),(867,623992510225402357356692242479),(868,2398328957001978265617),(869,1058466873409249419),(870,2973999),(876,80273610948638),(877,986406526230118514),(879,1035908187906162790),(881,1139544862318485724),(882,27808651527870649867649038),(885,309519467786282299260091490318),(886,297140974714950986839901093940),(887,123705595469969),(888,1080944184179867760),(889,1837534626316075094),(890,702641815480746012),(891,1116972981198831736),(892,1053922586415644778),(893,26296350451642499535708185),(894,76170444013849974603464852),(895,136904298963101),(896,1292568831210225696),(897,127008761372807),(899,5111746641952664290868051273179168),(900,9335169523761758765171),(901,136904298463389),(903,3383659),(904,1139534964968824946),(905,19647221536763092773609498),(907,2398346971400487780369),(908,1058473471284658290),(909,9335174021863827538034),(914,129207314800844),(917,579422437386274564424498511987),(918,37783211921946417352228890),(922,1116976274834145337),(928,9003029041347177382002),(929,1139547061006073971),(934,15435751488),(938,15168348274),(942,119860592492571),(946,98967590625448),(947,132506722214088),(952,126458199769116),(955,986399382491603098),(959,104576031409769848825667615),(961,539789007449265794708884676622),(963,990912325082046578),(964,9298212975317508284491),(969,16643940382),(977,986406525491798130),(980,9298240006267967611082),(981,103915862712458),(983,80273610948666),(985,80273610948672),(986,11806208973589243494429),(988,927821796849270862),(989,10552519480644684996622),(990,9335169526511208923336),(992,981864992377716826),(994,1008886590141939808),(995,136905372278929),(996,68010194853071508699709608),(998,1121528813870096557),(999,136355147202666),(1000,76171182131349938308202610),(1002,309512515282083774287235506190),(1003,119857170497679),(1004,623992510003987340191705858062),(1006,1121520016971915467),(1008,1135006073687965820),(1009,986406526230093938),(1012,136905641304300),(1013,8264825958692135903289),(1014,15200680102428179562528),(1015,136355549880497),(1016,981870487184056384),(1017,1441214007528095776),(1018,1139547610090455154),(1019,37782510941170765541015584),(1020,9298276030114096889970),(1021,76473745587108476802629746),(1022,13892935819),(1023,563003284097728541),(1027,436899193714614294),(1031,76472638732920062094139546),(1035,8265132240304329556001),(1040,1013430327111704779),(1044,131951059927073),(1048,76473450479738995181469876),(1055,9150670557277851410639),(1059,72543814246061062153666696),(1062,136353804828750),(1070,4868332964277222529890815106695200),(1073,136354073329754),(1074,71032952232058840738758770),(1075,1002758937318736161087940681743),(1076,1085466478256726161),(1077,86446682568575984750870560),(1078,1099002568590942322),(1080,10588913037351588585514),(1085,123709890977992),(1089,123709890945181),(1093,123709890822301),(1097,296760454659185583062250184679708034334751),(1101,1139544860841803964),(1102,8043744285425212391538),(1104,139103321661585),(1105,1008919572671488015),(1106,8707854107422428995729),(1110,98967590600871),(1113,9298140911124588765262),(1117,1080977167783157775),(1123,1139531664151781490),(1124,8043428983966091583535),(1126,13429788191944845393964),(1127,119860928594035),(1128,8782530966338704681682979587874833),(1129,66498484090637877469454481),(1130,1117015866715603057),(1131,1117024664017289336),(1132,3383583),(1133,2629919),(1134,37783396411922745173434400),(1135,1139547610493157490),(1136,1085496718383653079),(1137,10551947470165694996502),(1138,986402131270672523),(1139,1080943082922696719),(1140,12148105354),(1141,1292568830941724704),(1142,986406527370879090),(1143,1085494517682217095),(1144,1008859099196284955),(1145,123709890978007),(1146,9298244509318241706126),(1147,3383599),(1148,1035947767907999771),(1149,10551893420373096783894),(1150,13893189647),(1151,4612122900030191558685),(1152,1080990364070625377),(1153,131951059804190),(1154,594245071879327059109264850984),(1155,1058466873409683663),(1156,8634112174821318475890),(1157,127008023109834),(1158,1058472919582457970),(1159,34156139382775536758947882),(1160,124259243548786),(1161,13892804747),(1163,129206509478030),(1164,9335174026810422042738),(1165,37782916774043986778521632),(1166,1049459124130234482),(1167,1117015862554853489),(1168,8671010167668145250461),(1169,126457998794886),(1170,1139547609687883890),(1171,11806425149669892284448),(1172,8855419025868775497821),(1173,2482463),(1174,11585609240453465915439),(1175,139103053766856),(1176,8154429267762761384050),(1177,79172421296192),(1178,15436791929),(1179,16644882646),(1180,10551947470165694996494),(1181,86441775180659589822799886),(1182,14020088505352482938909),(1183,1080956830509564006),(1184,990912328101912715),(1185,11142315338119512449038),(1186,123159127662650),(1187,123154966519841),(1188,1121528814138663081),(1189,1121528814071357554),(1190,14508844018487257410519054),(1191,13892771975),(1192,1080992561818869790),(1193,139104396075240),(1194,19647258394216945615552526),(1195,3121505),(1196,86441406191725022686732313),(1197,123616354661143794283773986),(1198,1010265462141132823406800551968),(1200,707150362641645626),(1201,3383643),(1202,3579082731498653696032),(1203,2842939),(1204,3416379),(1205,2580767),(1206,15033663521),(1207,1134987379708313724),(1208,119857236664347),(1210,1121528813870309583),(1211,139103322202272),(1212,34154552733070276633559054),(1213,136904634540062),(1214,1116976278525190177),(1215,138555109851260),(1216,136904365744242),(1217,3416445),(1218,136354475982944),(1219,14315123807345938333762),(1220,8338910223695174844530),(1221,16644751418),(1222,16644751390),(1223,3579082717203525926944),(1224,1053960524197421170),(1225,15436791923),(1226,1058472919582482546),(1227,16644882547),(1228,126457662562382),(1229,19647258394225192422604814),(1230,136353267212366),(1231,3416411),(1232,9298280537558256320614),(1233,127008023109774),(1234,927827290380279867),(1235,1085496718316396658),(1236,139104395829424),(1237,8634004010904221769771),(1238,113812742209670),(1239,1099007517198532722),(1240,113813211955339),(1241,1085496718316494962),(1242,1098993768202395762),(1243,1035913683047817277),(1244,76473745650164369412382834),(1245,1139539913509396685),(1246,19647110820264355939139598),(1247,1139547607271358569),(1248,124255217016946),(1249,14508844000472858901004302),(1250,16174620839),(1251,8634067138824910782578),(1252,126454307012635),(1254,990912328974811250),(1255,3481969),(1256,1058472920723611762),(1257,1135030266030686301),(1258,76473745587107379573063794),(1259,127007485706375),(1260,94905289007684416478355482),(1261,11806208971939372072977),(1262,1058473471284396146),(1263,9335151511563212128460),(1264,109416679050661412314103857),(1265,118211392684167),(1266,1121520566325100658),(1267,71635385522569407101362208),(1268,1135039612953886924),(1269,9335174030107010637969),(1270,9187518997882849403052),(1271,1085497268072366281),(1272,1753203),(1273,11142315338119445266446),(1274,136354474942497),(1275,8892109854235006476424),(1276,19647258394225192691040270),(1277,1753209),(1279,136905372786737),(1280,126458870571104),(1281,136347495784491),(1282,1022430928625516659),(1283,129207784136843),(1285,129207784038539),(1286,7583834161),(1288,1139539912234213546),(1290,34156139369243293977493518),(1291,118211393175753),(1292,3481963),(1294,139104060407989),(1296,32644945066126123295170586),(1297,3416427),(1298,127007486189710),(1302,20771479611373918284407259527203119136),(1303,1058466323049865370),(1306,131951059542065),(1307,1080943079768596527),(1308,14020088508102268911676),(1314,1058469622188753101),(1316,118211594215559),(1320,103915929870492),(1325,120410617782426),(1326,58828167438379),(1327,23878683284360327426474001),(1328,136905574113449),(1332,1117024657037074511),(1333,13826056343),(1334,11142761224169368928294),(1336,104576695564622343550132250),(1337,118211594494102),(1339,157786428899360),(1340,1135026959375114270),(1341,129206508986507),(1342,98416760938634),(1344,104576031414278396255133725),(1347,1292566082363932698),(1349,8634067138824709456076),(1350,11806479192865420607517),(1352,136905372786864),(1355,1040449725517127830),(1356,9298239962829606625341),(1357,113812742398096),(1359,3579082731498653351962),(1362,1139539913509298381),(1365,101167016362023),(1367,123615100291544634567647238),(1368,1053962174002225353),(1369,132506655146153),(1370,60754426100887966954143883),(1372,136354878717985),(1376,8855419025868774957083),(1378,11806479223652350337056),(1381,1040449725315375251),(1382,114859759342597481028821024),(1384,117269494144196338226946082),(1385,11585118260681968443421),(1387,11584848044704326213661),(1389,15101296673),(1390,1035948325181448397),(1395,1135039612953886923),(1398,136904701657257),(1400,129758144356491),(1403,94904624852840169098043423),(1405,8560329705974331457736),(1406,127008761307271),(1409,1058472370632253645),(1414,9187487472685860585657),(1415,126458200187082),(1416,11806461196059701379097),(1418,74961665925842512922607814),(1419,1058466873409683661),(1421,9298280541963685626060),(1426,8707921672962785788108),(1429,130306826453197),(1430,123314123386407213708361757),(1433,23879015370781403396653070),(1434,37781330205425513064038426),(1435,8634116677871190270156),(1436,1053962173465329862),(1437,1139543212648267957),(1439,8296213655892576140887563882840074),(1442,104576695564619044209549341),(1445,544757697290793403921059741836),(1447,118211594018951),(1448,123709823361169),(1451,10588994084000791658528),(1453,7383693401798483610300883088785451),(1454,122407096840658888262115334),(1455,3579082717203458818077),(1458,16617053865335653605904364094353457167),(1460,309517351944682983435171766286),(1462,7343049349592778218679346689310730),(1463,13355924648406880313355),(1465,8043708243427744768027),(1466,14020088509751939129436),(1468,1085494518957662409),(1469,1121523315976626377),(1472,118211594543239),(1474,127558852591785),(1476,1085496717980950733),(1477,11806479192865622065184),(1478,7564079388915934544008),(1479,129208119345182),(1480,136355549855856),(1481,4612208489316651335712),(1482,1044962122311327951),(1483,37783396411922745173442592),(1484,91276150149420264703877134),(1485,1085494518219423945),(1486,1058470172011749515),(1487,127558852665479),(1488,1139544861982810317),(1489,127008761258150),(1490,1135043461982617789),(1492,139104396075209),(1493,1059696320886729280101571313679),(1494,63475173277808086433841299),(1496,123159127375905),(1497,15771574302),(1500,8892109854235006476430),(1502,127558852591751),(1504,101166211055667),(1506,1139547611097555175),(1507,74962293200719308108980422),(1508,3579078213603831447581),(1510,11806208973589042167833),(1512,136905574121529),(1513,132506923630797),(1517,1121523315976560841),(1518,1044962122311319758),(1521,1139539913106604205),(1522,8634058125027780444298),(1523,11806479192865622130720),(1524,122105197422654854925770786),(1525,139104932921525),(1533,932356186828841099),(1535,119861130453138),(1536,120960977551507),(1537,1139544860908757149),(1538,616566985867709920896671506464),(1542,193528878342176),(1544,129207784661199),(1545,129207784562827),(1546,127007486197961),(1547,1058472920723677391),(1548,8596975459854200217740),(1549,139102986313901),(1552,34458075464564892649193490),(1554,11806425149670160793647),(1558,19647258443765338347929626),(1559,98416425255046),(1560,8486470663288824971398),(1568,1139531116342124698),(1571,129207784521866),(1574,1040455773166624934),(1575,2089335797133173826439968242941962),(1578,126458467917914),(1581,19647258394225192691089440),(1582,1630414672719790122),(1584,96718677547955175890878481),(1586,129758144512172),(1587,1121528813870399654),(1588,127007486189734),(1590,136905372827849),(1591,129207784546474),(1592,79172421148730),(1593,126450683093025),(1594,131956429406272),(1595,1080943082923106383),(1596,113259361722383),(1597,123152886259776),(1599,7563957791726800871560),(1604,113260167282715),(1605,131951865233435),(1606,1585335794820972573),(1608,131956429406238),(1609,131956832125040),(1613,113253993013263),(1615,10470252679),(1616,79171347406906),(1618,113259362263070),(1619,98967590600734),(1620,79172421148702),(1621,98967590600768),(1622,113259362263104),(1624,79171347406912),(1625,66196547657538609962229900),(1631,79172421296186),(1632,131951059804218),(1634,1080983771161567322),(1636,224308023312483),(1639,131955220553792),(1640,990912328102027403),(1643,2957607),(1645,932325396946477086),(1646,1085466478122246174),(1647,264946673867810079443064709137),(1650,13355929156955920621615),(1652,226505905635360),(1654,65894353330339971014918343),(1655,123709756276893),(1659,15435751482),(1660,123159665287320),(1662,235851754471456),(1663,1135020365459718241),(1666,9150666051479267508390),(1667,1035941173657477222),(1668,1116971880479072335),(1672,9298240006262598221958),(1673,1116991675178483832),(1675,13355924648408021327914),(1676,1135039612953886861),(1677,129207314800775),(1680,124806650757288),(1682,8080601732130087682126),(1683,136355146301483),(1685,1012654900665982928595003260938),(1686,123150604156945),(1689,132506654736553),(1691,127001244287006),(1692,136904432885932),(1695,1053941280395296874),(1696,6368958896100940945220405467365416),(1698,927840490828922958),(1705,67707889381477186628796509),(1708,117657945194519),(1709,225322920576877649162462814222),(1710,1035926881885814886),(1712,225322920576877649162462814225),(1715,11806425149670160719904),(1717,1621361843598065703),(1718,91277847339953085911261215),(1722,41875225666782005104206695762565955729),(1726,131951059410991),(1727,109412398870107956040917039),(1729,1121528812594897041),(1735,122408351372412926619615298),(1736,123315045737123898500644930),(1738,132506654679185),(1742,131947905540154),(1743,120410415964299),(1744,127007485730951),(1745,1058466873409659027),(1746,1022604971449958754996294475818),(1747,117570471193471488694116358),(1748,1121530463808970936),(1749,1053967118582825098),(1750,8855491110951476633678),(1751,131955220553786),(1753,7416311777693990502540),(1754,132506587553926),(1755,16644882462),(1756,1080962878159519856),(1758,1085496717511073962),(1761,539769061058762446553242501160),(1765,9298212975316300472413),(1769,139103321694361),(1770,1139547611097522381),(1782,94909827478717237681414170),(1790,122406174417886809864421391),(1794,86446830160536372779540512),(1795,139103321718941),(1798,94909975115782900746747951),(1800,1080992560945946667),(1801,113253590360079),(1802,128658296430698),(1804,1134986279256989775),(1805,126458468679770),(1808,981883686357368922),(1809,1116976276310319127),(1811,119857236893723),(1812,9298275991627162722397),(1813,9298086840441269624910),(1814,9298239962829606887517),(1815,1117010367413059752),(1816,138553901891708),(1817,136353804419100),(1818,940910601039015841510602686524),(1823,11806713413031996907552),(1824,1135026961186545691),(1825,132504910127280),(1826,72846414748459278966317232),(1827,113812742217867),(1828,16644882490),(1830,124808999395466),(1833,136349106462736),(1835,1040451924875927691),(1837,9150666051479267893455),(1838,1135035757279698987),(1839,1117024662808625249),(1841,136355548913776),(1842,131956831314032),(1845,86446239810629487265308694),(1846,74961665925842512922214550),(1847,74961665925842512922607687),(1849,74961481197161656525832312),(1852,1135030266232406172),(1853,127008761061545),(1854,8670987639219748421766),(1855,14362239006),(1858,136354878668890),(1861,136353804320784),(1863,1080949682677350433),(1864,61355900246275644908060686),(1866,1134992876326101017),(1867,1053965467771609194),(1870,264943046905883795369207521306),(1872,2312459644815663563120083462258719),(1875,4612208489316584226848),(1878,16644882496),(1881,138553901154425),(1888,1085497268340605066),(1893,11585483105583132950578),(1898,1040449725517127703),(1900,8634116679520659103951),(1904,1067482319538479302),(1905,9187564043226314358990),(1906,1080980472493310064),(1911,684626315781464088),(1912,10551947481162623221791),(1915,12765561280206010277919),(1916,136354878570574),(1917,27808651527885493341773846),(1918,1135030265225281660),(1919,264946673646399610962649014286),(1922,34458075464564892649193495),(1924,128657893703713),(1925,1135039055814991951),(1927,7181131819),(1934,32342160285471893740584991),(1935,123159932780577),(1936,11843219566322291834911),(1937,8892312527214696603738),(1940,5301854223),(1941,1080987070502649946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e21f5c4b10d45 0x11fe258828d0b7a 0xa3414288e90ff1 0xdb4258847f07d6) (w 0x12c417981e10e32 0x6641af886483c3 0x6bc68285090062 0xd1a018c4b10a9a)) (q (w 0x102c67642f38a76 0x1b1459282fb07d7 0x11fe25881e105e6 0x142618c83510609) (w 0x11fc2f087ab0a0d 0x1a3c03085090a72 0x78425882f30d8a 0x16f443242f385ee))) (q (q (w 0xfac2bb83ef083a 0xfae17981e10962 0x12c42848b2505f6 0x12c43aa868f03c2) (w 0x97c0e3852088ff 0xfaa284c4b113ba 0x4410243eb85de 0x1d040ee845b1312)) (q (w 0xcdc18e87d10aba 0x78425882fb1746 0x11fc10e851905e6 0x68a0f0c2ef05ee) (w 0xfac25883051826 0x5620f0c2ef03c2 0x34aa041c083024a 0x20aa10ec00501c6)))) (q (q (q (w 0x12c1b242ef8b56 0xdf44858cce85e7 0x107420888250a6e 0x8c10f824e85ef) (w 0xcde38081568047 0xc121b2c8eb02b1 0xcd41e3877706aa 0xc121f5c07d0396)) (q (w 0x3004099445b878e 0xc5c2cc447f88a6 0x1782287c3d50826 0xd6c3314519898e) (w 0x153654381568a57 0x1e32316c4fb13b9 0x16043a3871f02d2 0x196e093854c8b03))) (q (q (w 0x172a344c75513a9 0x172e22e83ad12ae 0x1ce234bc0f90625 0x5b40b48897035a) (w 0xf6a0b4c7a71d2a 0x276a0b6c3d1148a 0xc9c178417d82fa 0x1a86488819a85e3)) (q (w 0x31bc29d868f06b2 0x1b1617884b1068e 0xf54367c75507dd 0x7b442346d18962) (w 0x1fe400985091cf6 0x7b62588a0b03c2 0x234119892b0f75 0x205c33d802d0d3e))))) (q (q (q (q (w 0x6f42bf8ba50506 0x6c412f8d050af2 0x19429b8b8f03da 0x1a3c60980531262) (w 0x66c02e80610406 0x7c418082f10da2 0x784258834718de 0x7740ef884680bb)) (q (w 0x282c0f080130c5a 0x146c29b89810962 0x14c1ac82031346 0x12c41a38c6f1416) (w 0xbc435086c500ba 0x4e258834718de 0x23b436d80af084d 0xbc41a38c6f0026))) (q (q (w 0x219c0ab40138962 0x2312029c00502b6 0x10943ad405d8c86 0x2be1c88b3a80c3) (w 0x66e2c98591135d 0x672057c0af1061 0x16ac01e84271222 0x2a6430b41b18b5e)) (q (w 0x77e46287a102ca 0x50c56683790a5d 0x185454c87d303be 0x2a340eb86191306) (w 0x1974335877d118a 0x8443d0815911b2 0x236432e866b03be 0x1920a1c7a102b2)))) (q (q (q (w 0x398c2d141df9176 0x158c2bd41ed9722 0x23fc1678b930afe 0x11fc26f8457118a) (w 0x7b4539841106aa 0x32406380c10022 0x1df44488167102a 0x168a0f6c7a1025e)) (q (w 0x7b44378c930b5a 0xaec0eb81fa83db 0x17e413982e7179a 0x6c20fdc0050cce) (w 0x4400688b10966 0x11e1a080468423 0x1adc2538e2d09be 0x394417860d03f6))) (q (q (w 0x44c44f87d30156 0x1df40b388150192 0xaa20fdc7a1025e 0x115c716846d16ca) (w 0xe841ce86ab094e 0x216c0fd815711b2 0x29cc18482111596 0x1f4c05588b90826)) (q (w 0x3240608113113e 0x1e84097877d02ce 0x2b2c0ef4167800a 0x20543be85650a7e) (w 0x59a07fc7a101fe 0x14520b3c4a303da 0x1941a081df9c22 0x169448889cd0956)))))) (q (q (q (q (q (w 0xf6c4618a451172 0x59c448887b083a 0x186451180c914e6 0x22ea064c12f01fe) (w 0x136c1a080790736 0x17dc14a85150a7e 0x194432982971432 0x384425582bb0e26)) (q (w 0x44c2d189c11172 0x20543d080c70182 0x20bc0b2860d0efa 0x182063c065025e) (w 0x16b4731886f0192 0x4bc41781650182 0x10740f64061818e 0xdc42598c931722))) (q (q (w 0x137a060c8b10b56 0x302063c50f06b6 0x3844032406180c2 0x162446282c70e5a) (w 0x90425884570afe 0x1f8c1b884510af6 0x205403083d704c6 0x12ec26240c1905e)) (q (w 0x3042d6886f07a6 0x1f8a060c0610022 0x3260308c931cca 0x1c1438781df00c9) (w 0x115422b83410b9e 0x22e42bf84ab0f0e 0xb1c06483710962 0x98c2bd8589118a)))) (q (q (q (w 0x1843f1824107ae 0x350207fc815105e 0x17e417382e503ae 0x8d44fc41678cce) (w 0xf4c25d84e283bf 0x322c07f85ad10de 0x32403080110182 0x30603c83bc80c3)) (q (w 0x326054803f0971 0x222a07fcc8b0285 0x21ba0f6c4a9085e 0x39c19b41fb883e) (w 0x230c43782c70542 0x124437f8883118a 0x2054417816b0952 0x1d6c03087a109fe))) (q (q (w 0x26c03241ed83da 0x28d403d83648423 0xa5c27f827380ca 0x20bc0af87a100c2) (w 0xb3e0f681870e66 0x1d6c46182a104e5 0x1843d084ff0e66 0xafc163805c84e7)) (q (w 0x205427f82730422 0x6140af87a100c2 0x7b40c38733105e 0xb1c40a405d859e) (w 0x8443994185905e 0x1e842d6886f035a 0x13fc163882f00ba 0x20bc03087a1102a))))) (q (q (q (q (w 0x28d4473836483db 0x230a108c7a100ca 0x8444d182a103a2 0x13fc417800d012a) (w 0x443ad80610f42 0x21bc0d6805d1cca 0x23146e9805d0b5a 0x1bbc414405d83da)) (q (w 0x1e8402e816b0eb6 0x220c254405d905e 0x21bc20e8e6283db 0x10c412042118b5a) (w 0x345a0fdc1fb0802 0x872139c34316b6 0x1b5431081570106 0x1aec35e819704e6))) (q (q (w 0x1522041c6910d26 0xf14200824104c6 0x118c23383b90106 0x2d145408445118a) (w 0x2b043be87d30156 0x174747875b0f42 0x78445c83430996 0x216c03088810422)) (q (w 0x1e843be888101da 0x216c02e8e8f00c2 0x1662076cc930107 0x20c07682cf81f2) (w 0x324a041c21103f6 0x2b5a076cb91083a 0x25a414e8299095e 0x1bec30c833703ea)))) (q (q (q (w 0x1834437856501ce 0x78445c8201102a 0x3a3c417808301da 0x227c05581fb0eb6) (w 0x1e8402e8ac10efa 0x22e202ec21100c2 0x804009885b1d42 0x20bc0b980611102)) (q (w 0x132c02e88910f42 0x14b440a80650482 0x3bc02e8891001a 0x1fd426b88de8107) (w 0x7d60b9822881db 0x21ba0fdc0ed1371 0x7ec46281f5084a 0x22041568295102a))) (q (q (w 0x17444887a100c2 0x846077882f04c6 0x20a0c2c1851189 0x192415c40838422) (w 0x2a7c35b83e50bf2 0x61422e83ad1d4e 0x16cc40a8549118a 0x98c03088810156)) (q (w 0x22443d0882f02e6 0x6a2108c3d500ba 0x39b41e488c5030a 0xf5407c82111186) (w 0x5cc13180611102 0x17444887a1105e 0x7ec14a41858106 0x314108cd3903f7))))))) (q (q (q (q (q (q (w 0x9042a482270fea 0x129c1d68457118a 0x21bc17c88d90d56 0x5cc041875b030a) (w 0x1844408263105e 0x17602e88910f42 0x17c2041c0050bdd 0x1459f40c5800a)) (q (w 0xbe6002866e830b 0x261a1acc0050ce1 0x143394379800a 0xe6e00285e48723) (w 0x1bb21dec0050bd1 0x1423a43c5800a 0x11160028b5c87cb 0x313a231c005155d))) (q (q (w 0x143194467800a 0x13160028d8e88eb 0x36420d0c0050341 0x1451644e3800a) (w 0x143e0028dfc8a13 0xdda28dc0051b4d 0x145964377800a 0x33e00280ce8a5f)) (q (w 0x2572096c0050259 0x144684565800a 0x1600283848b27 0x44c1c2c8d902b1) (w 0x23cc0ec45e58cba 0x7962a781e483b3 0x2a5a00dc01b0079 0x15c2f345e9919e)))) (q (q (q (w 0x262c08b809a8bdf 0x17c6719898d1d16 0x7e40b1461580ca 0x20b43c688010ed6) (w 0x123401686150e3e 0x157c21f831911ca 0x367c3318453121a 0x11541e683930ffa)) (q (w 0x1cba0b1c35d00ca 0x45c162809b0b5e 0x19dc01e877119ee 0x157e01e848d0e9a) (w 0x2e64173461580ca 0x198c0b18b0e8c2f 0x244499416386ba 0x20bc1ae8825072e))) (q (q (w 0x10b4419462d82c6 0x114c43d86338b52 0x18b41ae8663007a 0x127c0dc8ab48c5b) (w 0x1234472847d128e 0x1926008800b02be 0x1c940328c1504f1 0x19240b18663090e)) (q (w 0xbec1ae84530c5a 0x24460a861484f3 0xd7433182790bce 0x39740868e9684f3) (w 0x24451a89f91c22 0xd74229845700f2 0xe04578839700ca 0x186c4728305005a))))) (q (q (q (q (w 0x18b4324816304f2 0xd742298455079a 0x185418c858e82c7 0x11f443d85e70122) (w 0xd74229866302c6 0x43440941638bde 0x9e640088151036 0x1e7c398809b1059)) (q (w 0x58c72b89f08703 0x1004489856088ab 0x179e0b1835d0022 0x1e3438a823d04d5) (w 0x285c47245ef80ca 0x1c5c032461586ba 0xb1c30a879d1392 0x2044415872f116e))) (q (q (w 0x58c2f3803d0b56 0xe4a22ac4551b3e 0x442b082a3101e 0x244c22a816306ba) (w 0xd760af8cee82c7 0x67c0b18da31cf9 0x11421c9cc0102c6 0xe45c6445587a2)) (q (w 0x225c0b988348ac3 0x1d8230ac7a70bcf 0x1e9c2f38169083e 0x12cc2ba807c82d3) (w 0x179e1dc81a48aeb 0x1f8444383410d52 0x14dc4a48dbd0a3e 0xee41e887d88c37)))) (q (q (q (w 0x1e247208b328c5b 0xc9e1938bbc8c93 0x186a335c8b71342 0x33fc3168d83040a) (w 0x1d840bf87a7011a 0x104420b8065112e 0x104c40d841d084a 0x2184005883501f6)) (q (w 0x26845de417f802e 0x5fc43a85af116e 0x2cac2aa417f8a9e 0x5a4046862d0c92) (w 0x5c20888610f4e 0x16f42bb461b8612 0x1e9c0b4808d0c5a 0x12cc30d801710c2))) (q (q (w 0x5fc2a7866b0996 0x360c4a487e08aef 0x1074354889719fe 0x105c208817f0816) (w 0x15dc032417f802e 0x2bc4115417f82fe 0x824610422b8a6e 0x91c3a2457783ae)) (q (w 0x2dba30dc8050f16 0x13415c4345868a 0x1bbc3ad404d856e 0x20a40b9816b1122) (w 0x59641787a102ca 0x17b2316ca5d1059 0xd6c1c945ed8736 0xbfc3d0466b9a36)))))) (q (q (q (q (q (w 0x19be690852085ff 0x166e16c84c70b35 0x216a338c3b10009 0x19ce11a823f1522) (w 0x388233dcbe900c9 0x2002153c2a70556 0x1812347c823024e 0x5143a84605877a)) (q (w 0x1a4e1ab87768d23 0x7b234fc3d51369 0x12cc34046a182be 0x1a86350848c8d77) (w 0x127c2d085610671 0x1e8c0af89cd0d42 0x12e4211849e8ac3 0x158624685611106))) (q (q (w 0x25b42e4c5c90971 0x1a8656d88f3093e 0x109435ec5a50a01 0x1a8424f85610da3) (w 0x1b4e639888c8ac3 0x27dc1258029001d 0x57c01c80a901ea 0x16844b6833900e2)) (q (w 0x169c369400f883e 0x2f410f824f170a 0x284054802b0016 0x16844b6807102be) (w 0x2d3c0d5800f0fde 0x10942808561001a 0xe405080930152 0x25b419c807102be)))) (q (q (q (w 0x1602005c41f0b42 0x3624f80d1035a 0x4bc227400b8016 0x33440db400f87a6) (w 0x17244b6800b001e 0x5a2015c96d093e 0x25b41e9812f0786 0x5a66d9830481eb)) (q (w 0x15402d835701b6 0x18540db848700d2 0x127c005815f01ea 0x36e01585a112da) (w 0x16c1ab8cb302d1 0x25b424f815f00d2 0x9dc37e40f58b42 0xf4c07885c9029a))) (q (q (w 0x57c07a81b701aa 0x171c4b6849f0016 0x4c409781b681e3 0x25b401580db01e2) (w 0x88403f402b8016 0x1a8401540db81a2 0x3c653983048057 0x15ea07ac2ff1121)) (q (w 0x107c2d0414d8b16 0x2ae20d5c58102d3 0x6b4068421f883e 0x3460d5821f093e) (w 0x127a0d5c97d1065 0x346068841d084a 0xdec48586d10095 0x1064015888b060a))))) (q (q (q (q (w 0x2884032421f81a2 0x9de1a183870a46 0x442d18f0906d2 0x16945d88f1f0226) (w 0x2b2c15f81610a02 0x52c0a9841f084a 0x108c182821f00e2 0x34420c802b02be)) (q (w 0x1de03b816901aa 0x205c0a987d70a09 0x52e2d0896d02be 0x176448585a50095) (w 0xac21180d10296 0x6dc03484250a02 0x16844b6800b00ee 0x8d424c414b883e))) (q (q (w 0xe1c01a8f090a46 0x1942d2804b121a 0x16c02c87d71762 0x58406880790372) (w 0x108c182802b1e3e 0x1a421285010832 0x25b40058077036e 0x9da01ac41f0b42)) (q (w 0x60402a8f090226 0x1a478f804b0026 0x16945d885a112da 0x268c05081090216) (w 0x1a40a582bf006a 0x5840db83050a02 0x108c212896d0b42 0x57c03b841f0832)))) (q (q (q (w 0x34068802b0016 0x3629d86a68017 0x192015cd951a89 0xd6201ac62111f6) (w 0x129c1ce867b07d2 0x1aac5e682e90202 0xeb202ac65d0c12 0x17cc2b2405b8232)) (q (w 0x1aac068cbcd00ef 0x8dc11c81018cba 0x2344ac895511b2 0x1dd2084c2c701ce) (w 0x12c4057410b890e 0x1f6420186488233 0x5a61d28c928297 0x20543e9889f0211))) (q (q (w 0xf344f24181874a 0x87e11480008373 0x360c3e683f507f1 0xfb4182406f80de) (w 0xba6478887684ef 0xbfe1748b35112d 0x183a1abc0610de1 0x8ca1b4c87f1b96)) (q (w 0x183a1e1c1930322 0x2064442878108be 0xfa601e85a9130a 0x2eb2064c1830191) (w 0xf5c13180ef025e 0x208c1fd881e87eb 0x117c53b8ef087f3 0x221444a88190f02)))))))) (q (q (q (q (q (q (q (w 0x29da201c96d0b4a 0x6543bd888f08be 0x18645118969075e 0x25b43dd861d0c7a) (w 0xd040cd8520832b 0x17c22183b91566 0x654258811913a6 0x267c03289710996)) (q (w 0x17e4b687bb0c32 0x11c41ac867b05cd 0x11b41628ad704d2 0x1dcc2078a770742) (w 0x21e443b88091046 0x18f432e83c300be 0x186430e88d912d2 0xe24032808d0f76))) (q (q (w 0x2cca0cac40312da 0x1804465419b8612 0x7be29a81ee8807 0xb6c17386111a25) (w 0x103e0f782bf05b2 0x22f4693856d15ed 0x108e0328819024e 0x1974211840f0805)) (q (w 0x23644b4899f1446 0x19404683fb0c32 0x221444a85011032 0x100e0ca85a50c9e) (w 0x1a140678a2313c1 0x2e14184838f0d16 0xe0c55984f70956 0x12c1a188c7056a)))) (q (q (q (w 0x20343d6898b1026 0x2340ca868f024e 0x100c1c4811900ca 0xe0c18486268887) (w 0xd0c46382b51666 0x4644c588130096 0x92c398444f8712 0xad469f83a71a66)) (q (w 0x16a401e804b118e 0x113c750888f117a 0xe2426581190886 0x1940468403032a) (w 0x1c7446983388887 0x224c02582bf074e 0x20644c5845d172e 0xba434781271c82))) (q (q (w 0x224a227c3890226 0x262c40d801301ee 0x126640588011032 0x141641986eb1195) (w 0x22ac3b082a100a9 0x20d202ac3a10dd6 0x38407b8055075a 0x14142d4803d0026)) (q (w 0xa8434840558d56 0x225c00987d501ee 0x1544128985112a 0x15604683890932) (w 0x12664058a711025 0x20b445e8dcb11b9 0x1c1c24c8ea1111e 0x267c31e83c300aa))))) (q (q (q (q (w 0x56430c861d11b2 0x1940468443089e 0x100c0ca83890996 0x2c4fa803c80ab) (w 0xafc0ef405580aa 0x1d3a0efc5e10aae 0x106433382bf1622 0x339418286d50926)) (q (w 0xc740ef85230a82 0x2acc0468b850956 0x388403281f909ee 0x46446382b510fe) (w 0x2c4220cc3890096 0x39ac3a788d90cba 0xaea221c0e101ee 0x39ac4f980210a36))) (q (q (w 0x197446c88f70c9a 0xe841bc8dc3158a 0x7e44fc8239046e 0x234221801310fe) (w 0x2e5c235846f00ca 0x218c20c8887058e 0x202443c87bf0712 0x21dc78f8823110a)) (q (w 0x1560ca840300aa 0x1d0a0cac5a51031 0x288c21185350236 0xfec30c8969133e) (w 0x1541c485a500ca 0x1a343c0411b832a 0x25a44cf8983035a 0xfec38b86191ca6)))) (q (q (q (w 0x193c46582c700ca 0x46c09385a50a62 0x14c208dc055032a 0x46e08d83798016) (w 0x6b44d48a1d14a1 0x120c1ed84eb0a82 0xcc418a4403882a 0x1974072838f025a)) (q (w 0x5f411e86c90d16 0x1d1439a871d0b26 0x2da43b483e3035a 0x100c40d8065011a) (w 0x262c2d483430096 0x1eb440088191026 0x7841c484cb101a 0x512096c0550236))) (q (q (w 0x1c1c3ea82a1083e 0x16a401e804b0806 0x234750882d117a 0xe24265812d00ca) (w 0x4b602a811b03c2 0x123425484910239 0x46c0f0812d02be 0xf8c3a7411b80aa)) (q (w 0x47641184bd02d6 0x1e0c52f81ad0e4d 0xb1c032808d03f2 0x218c0258403110e) (w 0x47441188090712 0x22142d281e110fe 0x2f202ac11b00aa 0x188c298411b8432)))))) (q (q (q (q (q (w 0x47622f8a770a7e 0x26c6898d951ca5 0x7bc15f82d905b6 0x19444a811d0f02) (w 0x6542d28833024e 0x4b41178446825b 0x2672096c055133a 0x27405e416b80aa)) (q (w 0x3b641cc8e4700e2 0x5f61908b371c8a 0x391415f82351859 0x1e0466f8e5302fa) (w 0x225445e8d27023a 0x49c03285a50a62 0x4b40b581950c9e 0x391404e8a9a823b))) (q (q (w 0x5f64d18c4d0642 0x5ac08e813b0a62 0x2eaa08ec12d0376 0x4b60a483ad0d66) (w 0x232c09382c700ca 0x169432788951032 0x14c208ec11d0277 0x7be0b5811d05d6)) (q (w 0x5f60be8ed90951 0x7bc0dd811d0a62 0x231c690411d82d6 0x33f45d5416b856a) (w 0x17c3b789a508be 0x1d74402881f023a 0x17e02a885100ca 0x17c15a88c70055)))) (q (q (q (w 0x337c391804b0806 0x46442c8065103e 0x213402a811d100a 0x231c1c1402b80aa) (w 0xee476a405f856a 0x10c3b48a9f100e 0x202c313805f12e2 0x47410583210806)) (q (w 0x1bd2021c98b0056 0x8d43e28d5316be 0xe6472284eb0126 0x17e1908b370b1e) (w 0x5ac08cc1991899 0xe6402f84eb0126 0x269c2018b370b1e 0xc8431382010416))) (q (q (w 0x13ac04987b280bf 0x17c59b858f0732 0xc84100820b134e 0x8661fb8b3883df) (w 0x86418c84c707d1 0x92444e422f83fa 0x1504275855b143a 0x388a124c6271672)) (q (w 0x196c2f881898312 0x16a47198d27058a 0xa141f4803d00ca 0x474015804303de) (w 0x30b40fc838085d7 0x8d41828493057e 0x22746ca8d3309d6 0xc64175859b056a))))) (q (q (q (q (w 0x194093822f0492 0xac142804303de 0x16a4419422f823a 0x7bc01e822f0493) (w 0xae021802b023a 0x10e43088b3172d 0x5140fc82a10e25 0x6b420f88590ede)) (q (w 0x1c8c021885103c2 0x217c42680650136 0x1d7440f8861058e 0xac08e8055100a) (w 0xc2c4ca866e8087 0x8be258801106be 0xa160f48e470f5d 0xa540f382b30499))) (q (q (w 0x26b454d8e4d0aea 0x5f420f8e450b1e 0x164c35b83ad1016 0x80403282850e3a) (w 0x20043d6880d0642 0xac02189a71036 0x2c52142c98b023a 0xc041a080790bce)) (q (w 0x2cdc485839905f6 0x15d414a42eb8642 0x93404a8e4d0566 0x163c6d581e7013a) (w 0x5f420f84a91c8a 0x80419089a71346 0x269c175817d8416 0x82e142811d0086)))) (q (q (q (w 0x2612185c5a91179 0xb1c0fa865b0312 0x7e466f8e8b12fe 0xf4032830b0492) (w 0x10c4d382850416 0x2212015c11d0056 0x47601580438b4a 0x202408e81ef10c5)) (q (w 0x47602a802b109e 0x1f044fc81e91191 0x1941cc858f00f2 0x218c41183210402) (w 0x269c43f806503f2 0x47444382c70086 0x208c4048055109e 0xf8c1b3402b8056))) (q (q (w 0xaa08ec2151762 0x2c4c2418986f2 0x7bc1f1844a83df 0x2c0af8173134e) (w 0xac08e818901a6 0x2c01e824900aa 0xe94731402b8056 0x225208ec99d00ab)) (q (w 0x47608e81898b4a 0x61c703420b8056 0xa1679087f2842b 0x1fca185c781058a) (w 0x6b4185431591b6 0x169446185311a12 0x82c0158195133a 0xea45a887268417))))))) (q (q (q (q (q (q (w 0xb1c4b888870922 0x10e10580428617 0x129c053845906ed 0x33c1d886b70dd2) (w 0xb043f9420b847e 0x23640f9865d0416 0x1e449c8d5b06ca 0x142c032823f1346)) (q (w 0x49c09d81bb0b8e 0x1f6c44288951cb6 0x16942988e63114e 0x654021802b0996) (w 0x396c50283f08277 0x4ec2d285310642 0x2aaa021c0430056 0xde4021413b81c2))) (q (q (w 0x3a8403240438c9e 0x1b14198c8b90417 0x1d6c150805b118a 0x220440a80430996) (w 0xac46182411122 0x3dc009833086cf 0x216c265824106ce 0x10c0158881102a)) (q (w 0x22e4265820a8663 0x2054440833103c2 0xcc6021802b10b6 0xa8400980f70d21) (w 0x1947508927111e 0x238c46c865d074a 0x23542d4803d0996 0x82c4474367928a)))) (q (q (q (w 0xd9c0708013074a 0x23542d4803d0996 0x11641ac4367928a 0xa7c2538377834e) (w 0x19449383ab0762 0x1aac3f982c30582 0xe0e3db88530cba 0x2c412d80830c8d)) (q (w 0x8fc0408af70342 0x384009885900ca 0x193449c88e3003a 0x1edc428838311b2) (w 0x23542d4803d06ce 0x10c1988f2b128a 0x6b44b841a18056 0x26f420f873484b7))) (q (q (w 0xcc40328e13047e 0x96c2ce43678342 0xea4184871d0826 0x33c34586a5071e) (w 0x3840328e13047e 0x262c409834306ce 0x784198880d0f5a 0x1dea12dc0430342)) (q (w 0xb1472e87591ba6 0x22f45c58d5b0542 0x8fc04689271ace 0x236432e80651d42) (w 0x6840f083310996 0x96c778825b0086 0xd9e66f806484b7 0x269443082150e46))))) (q (q (q (q (w 0x3c3c15d4383858e 0xe0c3f9865d0c9a 0x96c402875d10b2 0x10c0d081e10662) (w 0x27e4185894c84b7 0x19411f808d03f2 0x96c427880910fe 0x10c0d081e10662)) (q (w 0x1a8c25882ea8343 0x96e40a82410642 0x163c38e80930f5d 0xc8410083b50732) (w 0x182a185c80b1316 0x4f405381f10a46 0x1fcc49382c30582 0x23644e7863d0cba))) (q (q (w 0xcc611f84cb0c3a 0x24ec03c8917068d 0x1f6c44a80650662 0x68412d830b114e) (w 0xf21c1c02b0086 0x12c41c185a91cb6 0xe0e0d080430056 0x8fc1f4c13d124d)) (q (w 0xb0c16080651a4e 0x236431e865d0fe6 0x1f6c45384cb0c3a 0x10661cd867087ef) (w 0x19430780e90102 0x1e400e89a3007a 0x22541fb802f1276 0x96c18588a70fb6)))) (q (q (q (w 0xe0c01580430342 0x16a4175803c805f 0x96c1858383005e 0xbe0d080430056) (w 0x3a603c827500c9 0x205412088b91346 0x165212dc1e10996 0x8fc4de81bd01c2)) (q (w 0x1e4032873512f2 0xbae4c589a3083e 0x1e0410a83670e6d 0x85616382c51196) (w 0x1fcc32e864d1bd9 0x49c45e82150617 0x8fc1508364842b 0x107c03c8065028a))) (q (q (w 0x8542d4803d1346 0x78412d82eb024e 0x684021802b005e 0x242c36a8c5c805f) (w 0x7e44d18079019e 0x12c443f8065047e 0x218c19086a30956 0x1efc43c88091102)) (q (w 0x684021802b005e 0x20b40f08c7a805f 0x208c26587e51d42 0x20bc021881f1002) (w 0x9d20a2c02b005e 0x396c258882d0c46 0x10c4fd87e50996 0xbc41988011046)))))) (q (q (q (q (q (w 0x6aa015c1450056 0x16a44c28e8b0dde 0x5cc246800b007a 0x35b2017c02b02de) (w 0x7ba021c065047e 0xbc124414582e6 0xae015800b007a 0x16944ce831b1ca5)) (q (w 0x115c32a851e805f 0x25c02c86cb06c2 0x1de14c807680b3 0x10413382531a25) (w 0x16403b875f0c3e 0x8dc46582c717ce 0x1aac30b840f0472 0x23644c1863d0cba))) (q (q (w 0x1f6c45386190c3a 0xa8c384405980ca 0x5be29884870a6a 0xa640e18be91335) (w 0x1acc2b24173853a 0x18c40b98be70cca 0x39410e83bd0106 0x3243654173858e)) (q (w 0xce2028c09700a2 0xa401f877706aa 0x8d402882531a26 0x1040c180211336) (w 0xb1c0b9875f0c0a 0x56c070816f1196 0x47c3c083eb00b2 0x132c08981170246)))) (q (q (q (w 0x1f6c45385ad133a 0x862d2853100ca 0xd641a6830d1665 0x11c40fb867f0106) (w 0xb9c5f4825908da 0xb2456b8a770576 0x197430c8969058a 0x187a028c15911b2)) (q (w 0x8dc12b805980ee 0x2e2c5f382b90472 0x1e0420788cb058e 0x25a432e86ab00a2) (w 0x840ac861911b2 0x229c4ce850b087a 0x2342d280650fb6 0x267440c889500ca))) (q (q (w 0x86017802b0b4a 0xbe365837f0eed 0x152028c3d30ded 0x860c4899d0042) (w 0x15601089b30055 0x20e25889bb068d 0xf4436740c98056 0x29a406489fb0962)) (q (w 0x32602a80210056 0x38407b87eb1379 0x23411f89850026 0x154448889500ca) (w 0x247202ac0210192 0xa4461789dd140e 0x12c400982f1084e 0x154015884d0027))))) (q (q (q (q (w 0x14d476040218042 0x14c202ac16306b6 0x2744010802b182e 0x193c010c02b0042) (w 0x333c01589b30193 0xe5a0b7c021104a 0x5bc1ad80c90186 0x88a010c02b0042)) (q (w 0xc7c5c48dbd096e 0x238420a83db08a6 0xd541f840c991e6 0x1974046838482df) (w 0x44c16387f300ca 0x23cc0ec84531196 0x20640b780c91186 0x1694015802110be))) (q (q (w 0xac4d980c98a62 0x1ea408183ee82df 0x3192081c4b108ee 0x2e8c6828031035e) (w 0x34441aa81cb06da 0x12c41b88013188e 0x5bc0418103173a 0xac010801306e2)) (q (w 0x21ea018c0c90962 0x20e1ad866b182a 0x8601580210062 0x4c4fd40318c9e) (w 0xc401088330056 0x36a018c1450043 0xac01880c986ba 0x2c4fd40318042)))) (q (q (q (w 0xc44fd883281b7 0x14c2010c0210016 0x6ec497803196f2 0x158c693872c8207) (w 0x232c3c080d9022e 0x40c01680d98b4a 0x115c010802b032a 0x2344f94103823a)) (q (w 0xc20b7c85f117a 0x192018c0210376 0x22f446581898a12 0x169473188a7112a) (w 0x121c25c803102ea 0x1af4010802b0206 0xac1e385308063 0x1cac5bc83048207))) (q (q (w 0xac10d8a8b0206 0x2252081c0210376 0xb42d280d91c52 0xc401081950206) (w 0xbf45bc872a81b3 0x1144349845a8207 0x39cc22841758262 0x1c0c0ba805100fa)) (q (w 0x3640dd85a50a62 0x14601580210062 0xac02882fb0205 0xc601880210376) (w 0x14610d845b1515 0x206408b82c50615 0xde4018811c81b3 0x1a5c29840318c9e))))))))) (q (q (q (q (q (q (q (q (w 0x58c0dd8afd0dee 0x662081c0210056 0x2bf40b18c4d0d2e 0x40e2d28102823b) (w 0x39bc15440318062 0x194497808d138e 0x129a0cac3d11736 0x59c35b866d098a)) (q (w 0x2344fc83a1046e 0x232c16380651a4e 0x229c265803d032a 0x68642f88951032) (w 0xb1429f896b0511 0x1b520d5c819022e 0x148c11a8511019e 0x5ac27b81df0aba))) (q (q (w 0x2340d58781090e 0x1f6c45380651a4e 0x684200885f117a 0x229418241d98956) (w 0x156427a84b9138e 0x339428a85230682 0x8d411b81670daa 0x6ac4fc8e8b0f02)) (q (w 0x194693808d14be 0x229c0ec88cb058e 0x100442f88bd1032 0xc428084ab0342) (w 0x1e020ecc02b0042 0x27bc0d5892f056a 0x38bc0328543011a 0x25a0efcab307fe)))) (q (q (q (w 0x2ee41a080391282 0x65c717851513ee 0x17cc0c186bf04ce 0x15943af8457098a) (w 0x1b541d08109094e 0x8dc11c81670d6e 0x3a2c0d589f90f02 0x1946938a5f011a)) (q (w 0x132c0ef88cb058e 0x22f440c87db114e 0x764559840110be 0x140401580310342) (w 0x42646b8021112a 0xf4408e8e4d152d 0x286462e41a182c6 0xa2403c8651072e))) (q (q (w 0x1e0408b82c50356 0x76669388bd1032 0x1e1c0b588ef0ded 0x6840b181d9090e) (w 0x1b344f941ef8956 0xe640de851500f2 0x13d460a84e10682 0x368474541f78632)) (q (w 0x369437b865d18c2 0x7640fb84b90f0e 0x20640f788cb058e 0x12ac0d08163117a) (w 0x8401580651a4e 0xdc457e86f683ef 0xd2428a421582c6 0x253436a812308c6))))) (q (q (q (q (w 0x1e450a8527019e 0x645cf84e513ae 0x232c24387870dee 0x194693823f0a12) (w 0x7dc46180d90f02 0xe240b182150956 0xc4015843d0212 0x206428087db114e)) (q (w 0x6601088bd112a 0x206c0168473172d 0xc4015898b032a 0x8440588050032) (w 0xd435b41098ed2 0x11540708457094e 0xf4403e89610db6 0x4244c58805087a))) (q (q (w 0x3674405802b0062 0x2a2a01ac8051016 0x129c22b89cd1c86 0x255446c82350d56) (w 0xb4032808d11f6 0xc41e88021032a 0x3c3c2a641098056 0x42442c8c89134a)) (q (w 0x2732084c0350042 0x23641a086ab181a 0x19404681591666 0x104c18486db0226) (w 0xac1e8810901c2 0x14cc67241f78062 0x1b5c646819706d6 0x286435986690672)))) (q (q (q (w 0x8dc568874b0c4a 0xa8414d86510ca6 0x1c4c15d8c2d053e 0x1dbc4d2806503f2) (w 0x7dc42987b710b2 0x42407086db0226 0xd400c80210996 0x426018802b0a9e)) (q (w 0x1e1c28e819f0d01 0x29dc47d41f7938e 0x115c25c8a7301c2 0xf4403e819503ee) (w 0x115c46e88608437 0x86c69284551882 0x64010810900ca 0xac1e8807d006a))) (q (q (w 0xc944ec41098062 0x1dd408b80651146 0x3840de85dc8447 0x13d418e8a7309c2) (w 0x19425c88a303f2 0x65444b822303ee 0x1f4084888f10a2 0xc4015802107a2)) (q (w 0x42600c89fb006a 0x83c29f845714ed 0x2341d280610efa 0x94e11f8c2c8447) (w 0x32244d2885b03f2 0x109a12bc22310b2 0x1e1c28e819d033e 0x95c12dc3d1090e)))))) (q (q (q (q (q (w 0x1944fd83d100fa 0x2182133c0210056 0x260c47d8e35058e 0x129c35b86ad0c42) (w 0x115c25c8a7301c2 0xf4403e825703ee 0x99c03285a9007a 0x64018802b0042)) (q (w 0x1b6a133c109006a 0x25344c280e10226 0x228c0fc823f0b76 0x99c447889100ca) (w 0x8401580350212 0x1f4a01ac1450062 0x27ea084c1910b2e 0xc401a81458342))) (q (q (w 0x6da00cc0190056 0x18dc3b5403587ea 0xc40ca821b005a 0x20040fc88250056) (w 0x326c40f8021105a 0x20cc4fd80190fca 0x644128ccf0032 0x51400c883301b6)) (q (w 0x64419802b0062 0x1e041928e0c8033 0x23452f8e53030e 0x232c16380651a4e) (w 0x2de443d80510952 0x20644ce85310376 0x148c38440318b4a 0x44c05388cb0546)))) (q (q (q (w 0x1ba416182c70582 0x220c06789f9129a 0x1e04046823f0766 0x230c06c80651a4e) (w 0x229c3ed88190062 0x132c2d28531133a 0x193c01080190056 0x71c19a84388063)) (q (w 0x77c3c0816b07c6 0x21342d4808d0356 0x11ec4e38403007a 0xc400c80650042) (w 0x135420940518056 0x14743408ae71c9a 0x1e0206dc3d1139a 0x16a404683e30356))) (q (q (w 0x36c01e884d0872 0x1442a8852910f6 0xc400c802100ca 0xacc14a40518056) (w 0x29f416e80f906e6 0x28742f0841f041e 0x1f428e8b2b04b6 0x11ec1e884551516)) (q (w 0x1e042ea8e2281b7 0x8fc69381ab0b76 0x213412085a9011a 0x8403280db007a) (w 0x14401580310032 0xdcc13f8294828b 0x83c72682630d3e 0x115428e81f70d02))))) (q (q (q (q (w 0xf4403e88f3138e 0x197447b804282d7 0x16a416388bd0fe6 0x21344c5824112fe) (w 0x1440a2816b007a 0xac01880190042 0x14606d816a8087 0xc4021883313f6)) (q (w 0xc600c80210056 0xc2021c16f1031 0xc601580190192 0x33bc06940c98206) (w 0x7bc10a40db82be 0x840d0803d0b52 0x40e01580310192 0x19741c68c611d15))) (q (q (w 0xb1c2558da503b2 0x262c45e82151a4e 0x68401e85a912fe 0x40c2a8887b00ca) (w 0x6401580c90042 0x68401e82490062 0x40e01580c90062 0x10e418c8a9b18d1)) (q (w 0x18ca0a2c3e3071a 0x56430e863d0776 0x6642b780cd0226 0x6f4149828d00f2) (w 0x31a45128da10d46 0x16440c580df0632 0xd3c4ef83e1060a 0x1194032814508fe)))) (q (q (q (w 0x64010847b12ee 0xc40d0803d02c6 0x516081802b0192 0x16a412080d91c65) (w 0x64010847d007a 0xac06480310342 0x349c6d240d98206 0xb1c3f984ab0cba)) (q (w 0x262c12088bd042a 0x68401e85a912fe 0xc4064810301b2 0x9240a2802b0042) (w 0x32401881a1007a 0x6401580db0056 0x8641089cc8033 0x79404989e30891))) (q (q (w 0x260c0a085b08057 0x197432f864d12c6 0xec42714031858e 0x139c10983228127) (w 0x1d5c14d829f05c2 0xa843ad87530e7e 0x36600c89968193 0x3a1206dc0191c91)) (q (w 0x6406d8103824e 0x121c22a89368283 0x45c08988cb0f02 0x22dc62089c8828b) (w 0x44c49a85a707a2 0x1364620877482d7 0x42e23d810a82df 0x50406d816b0289))))))) (q (q (q (q (q (q (w 0x11220a0c0d90032 0x5ae36d814581f6 0x62e29a8ba90a95 0x349c02184d11a2d) (w 0x288c31e818b0f9e 0x217c1fd86190c3a 0x10e0328885116a 0x1ef20c8c22b088d)) (q (w 0x12cc3888bc7062e 0x24dc02181958316 0x6b42fd8d668087 0xea446c87370cba) (w 0x19442f88c307f6 0x247a0d5ce5f112a 0x128c29688c303d2 0x7c450883da83b3))) (q (q (w 0x37a0efc0651ac2 0xf24066857b0b22 0x1bdc13183d501f2 0x6b40f48a7b026a) (w 0x8fc0ef87371142 0x6ac0ec889500ca 0x37e02188c3110a 0x1cdc16281870f01)) (q (w 0x349c66f8c2d020e 0x19411f80df117a 0x22140d581d9112a 0x232c49b80431186) (w 0x36c0a080d90032 0x1f3c750887c8087 0x62c06fc5a71df2 0x2284397413580ca)))) (q (q (q (w 0x24da0d5c88d0eae 0x36400c8135032a 0xe946e9888c826b 0x359c49385fb0192) (w 0x3be40328b910b4e 0x187446c89cf0cba 0x3ca477c40c98a16 0x192064c0c902b2)) (q (w 0x4d400c80c901be 0x3640a080db0086 0x24d4015890081bf 0xf2a015c5a71722) (w 0xcdc36f891701c2 0x17ec0f48a7b00f2 0x1cbc15081ad06ca 0x223449a81df0356))) (q (q (w 0x2e44032823f0b4e 0x30b40c385fa832b 0x337c0fc81070e5e 0x19411f81950f9e) (w 0x2e4443e802b111a 0x4d400c89350b4e 0x37c0a080db0086 0xae00c80431d66)) (q (w 0x12cc3e78225084d 0x56430c89690316 0x19449b8ef9011a 0x2e040ce84268087) (w 0x37e1b8816307a2 0x10c02a84b3126e 0x5b406488d68087 0x2344a64055926e))))) (q (q (q (q (w 0x3260328d27047e 0x3ec1a0819b0825 0x1de4243825b139a 0x56430c896915ae) (w 0x12cc213825507a2 0x15406485a71e52 0x24dc0218b911df2 0x67c72680c68087)) (q (w 0x58c5c080df0966 0x10e49b83d10086 0x10c45b85a71195 0x50406c801901b6) (w 0x3a444e6402b8056 0x29cc20984b90612 0x11240b58145193e 0x13c41f8404387a2))) (q (q (w 0x2254794850480ab 0x15644285c700aa 0x9a41218245000d 0x19742d88b8b1ace) (w 0x153430c88d912d2 0x49c16382d711c6 0x15414288c2800f 0x221401582c70032)) (q (w 0x15da02ac0d91032 0xaec5f38b8b0162 0x23644b4865d0b62 0x31e09382c70c32) (w 0x3261b186ad0759 0x20fc083c885112a 0x344209ac819058e 0xe5c1af83510796)))) (q (q (q (w 0x1e44f181070283 0x1c07080c702b2 0x15442f81351186 0x49c45380d90a16) (w 0x171c40c82c7110a 0x6440c801b0056 0x315202ac02b0b8e 0x2802083ce49024e)) (q (w 0x4d662a82c70352 0x392409a84f107b5 0x62e46d8d66828b 0x1940468b9102b2) (w 0x41c72482c7028a 0x51600c802b00aa 0x4d477c822b07b5 0x278c0a041959c92))) (q (q (w 0x384063815900f2 0x169c77c8899000e 0x31542e3850b1722 0x5147248195026a) (w 0x1540158019020e 0x15600c893701b2 0x1e442f8ab108d1 0x31c5c8815907f6)) (q (w 0x19459a854d047e 0x171c45388851406 0x21f2083c7cf058e 0x11a209ac5a70416) (w 0x21f45e3831701d2 0x1494506826e81d3 0x4d477c80e91722 0x171c3e781070b4e)))))) (q (q (q (q (q (w 0x6406d8103058e 0x24dc06c80550056 0xd8435d40558032 0x3a63c086f70902) (w 0x169c4e488831119 0x115407d80e902d6 0xf443f186db0cc6 0x6408b89370226)) (q (w 0x36c02a80d90b8e 0x82402c40e98056 0xae45c5826903ae 0x23644b4865d0d56) (w 0x55c19b854d0c32 0x1663ed88a7058e 0x12e418480471399 0x30c45398413193e))) (q (q (w 0xe2402c80e10db6 0x15fc5c9404787a2 0x14ac483869f08ae 0x37c5c084b30dee) (w 0xb1c023885f02c6 0x5b4259404787a2 0x25a415c8255084e 0x3ca4010885e80b3)) (q (w 0x16430c815911e6 0x861638047112a 0x2e0477c8f290085 0x1a42021c3d10892) (w 0x197c5f382a1083e 0x169c021888d00b2 0x3a449b8021058e 0xac06c801901b6)))) (q (q (q (w 0xd8c32f402180aa 0x83c6de8e788057 0xf4400888ed0d5e 0x640108eac8087) (w 0x2c00c89368043 0x2c4f840198042 0x11e29b84108043 0x16b401e80558d6a)) (q (w 0x271412640d98032 0x319c06dc04f1522 0x3a600c80d90376 0x13c6ca8beb03d5) (w 0x263c363410389e6 0x1922083c9d3005a 0x3a7209ac861011a 0x2024427887f058e))) (q (q (w 0x228c163899a8283 0x4d40a085cb1016 0xa0c08381510226 0x1941458da90afe) (w 0x7ac11a852304f6 0x2a4435a8d191b2a 0xc2463381bd009e 0x2dec0e484f309ba)) (q (w 0x6ec07481031dc6 0xd1a06cc01901b2 0x3a600484b10606 0x78c19a8767026d) (w 0x13c5488dd501b6 0x174206dc4f311be 0x54c32f89d3005a 0x171414b827d0d2a))))) (q (q (q (q (w 0x19209bc58d04f6 0x4dc1ba8b4b020e 0x8d468c843f031e 0xc0435a85231522) (w 0x13cc06d80e913d2 0x163415785c4820f 0x5062b88294826f 0x7746d48a6b0502)) (q (w 0x4dc0f582b103ce 0x2a4477e8107084a 0x3a4279804f0aa2 0x36e06c801901b6) (w 0x13c6ca80bb03d5 0x36606d801901b2 0x36e32083c3019d 0x41e15f85190c19))) (q (q (w 0x15ac48284590dc9 0xb9417382b903ae 0x25a432e8bcd020e 0x81c29e861911b2) (w 0x22ec1ce83a107f6 0x216c40a8db90eb6 0x2bda09bccc509fe 0x18640d289690ad6)) (q (w 0x22e445d83fb0686 0x19a0a2c85b102a 0x176a033c6250dae 0x236429d86ab181a) (w 0x13fc7728159028a 0x5ae66283a5011a 0x131c09c8c031a89 0x19cc2088bc90ede)))) (q (q (q (w 0x13e4662816b100a 0x19420b85bd09f6 0x19c053416b8032 0x19740f9829d0532) (w 0x23644a68365139e 0x24e41cf823f0c3a 0x21dc17488910d22 0x202c3e1888910a2)) (q (w 0x1940b580679146 0x109406c84cb0b66 0x5120b5c9f10032 0x129a09bccc5026e) (w 0x238c071839b000a 0x20404388d90d66 0x1d2c1b2865d0cca 0x214c40287b70eba))) (q (q (w 0xe941d8823f124e 0x5b65e082b8800b 0x1384083896914d6 0x24fc155853b0c32) (w 0x3b9409b814507f6 0x132c27f885b102a 0x41e662801917d6 0x30b44c781f306ed)) (q (w 0xefc22c8a9e826f 0x4dc16185f30722 0x1d2c002829d0532 0x214c40287b70eba) (w 0xe941d583b1047e 0x1940338cc5020e 0x5ac06c84cb0b66 0x642128421082e)))))))) (q (q (q (q (q (w 0x3ca40a4406793e2 0xe944628815058e 0xb1c01887f2820f 0x216c40288611166) (w 0xa12083ccc5020e 0x21dc44b8891058e 0x56a09bc80b10a2 0x48c231821d0112)) (q (w 0x19c08381368113 0x3445c406781b2 0x12c03284111d42 0x1272083c85b0996) (w 0x2ffc30389af0556 0x115c4948227118e 0x174083803d0c1e 0x2f42083c1270b12))) (q (q (w 0xafc2fa800509ca 0x24942918065084a 0x162c4804b0afa 0x89c3b788c70c0d) (w 0xf4307845708be 0x36bc08383a5000a 0x162c48a61198a 0xfec7508331111d)) (q (w 0x222442888771122 0x41e265880b0f86 0x41a0a2c2d90c0d 0x162d98065000a) (w 0x231403288bb0dd5 0xb1c01587f2820f 0x36bc08383a510c2 0x19c0028137198a)))) (q (q (q (w 0x9ca002c01901b2 0x267c511877f0ace 0x19c30c8ef080cf 0x3c7422c82f90dae) (w 0x153c2d58e151132 0x3f44cc839d0742 0x19e25a85c7015e 0x2662057c5ab116d)) (q (w 0x2bc16381491e52 0x1a22033c06701fa 0x115c37180d98966 0xbcc01e8cf70c1e) (w 0x8d406741078b12 0xeb429b86b70ab6 0x20340328e130822 0xe6c0bb41378f5a))) (q (q (w 0xc444c1865d1386 0x1a6430c88d909a6 0x940a341499cd6 0x544618832b0826) (w 0x259406e80710772 0x3842cc84250822 0x44c09281210292 0x19470983af091e)) (q (w 0x252c409849b0686 0x20341d3871d026e 0x117440288110f5a 0x125420b804b1036) (w 0x103414a40dd820e 0x1f842e186a904be 0x36d4208894917a6 0x21c2090cd8302fe))))) (w 0x397409a83fb099e 0x22dc43088bf00ca 0x24b 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,562999987039322144),(1,282281160255049905683988545575),(2,69823731205987829545173023),(3,170160127251583925510346532044369136181270),(4,1121525515335147634),(5,1761313),(6,9335174026811630264434),(7,8117553798961654112403),(9,1058472920723677298),(10,98967590600851),(11,16711803015),(12,2031647),(13,9298194960925038436384),(16,942113),(17,594271672121589215981055647884),(19,14161666199),(20,6678442016945168629896),(21,794795288359371641648386105375),(22,16912711741),(23,581898317464849825274986209434),(24,6510963002542203947807878729392159),(25,1058466322848080019),(26,554663332081441029865205547041),(27,562999987039109149),(29,761196308224704647),(30,1753174),(32,1085494515131949201),(33,623994626251442081327907692658),(35,1121528814273126615),(37,995415378846400626),(38,1414163272303001611),(39,136905372786861),(40,614088990169405264537610469490),(41,1002817873374779577945752330262),(42,1121528814138876119),(44,8458334325150975837276229318696986),(45,37782510941170765541081120),(46,1080944732324888602),(47,5132046386646318002099855146098747),(48,131956093378672),(49,113813211979915),(50,46),(51,40047658867033551606748684966449905695),(55,75264524642080826546430097),(57,1139523417747366029),(58,896306371543924372040243961903),(59,3925101312742167678799194081404364583195639833),(62,127008023134343),(63,10470162465),(65,1058472921126363343),(68,8296213653474466247241273599811609),(73,15053106176229534081117),(77,19647258389713345988214801),(79,75262126214058377735159947),(83,61146921975065661993044060364001869858),(86,14832754830),(87,138553901154419),(91,1049465722005741770),(93,1121528813870030962),(94,66498963705985443386458250),(96,1040451924674600975),(97,1058466318552809536),(98,1841990940500246534),(99,47688589932264868859384327928994324503),(100,309519467786282296511312429087),(103,8782530966035846037480816169443342),(104,32156604310669429878189600942421055399524454105113),(105,10469253151),(107,73751411801025943633633427),(108,76473745623142773930246258),(109,1072086299564922611997035716622),(110,22747306783855599977854123644159620380165987893279),(111,1017933926739075186),(116,1121528814138876018),(118,76473745609606683595956338),(120,968390482211733654),(122,131956428636193),(126,15435980858),(127,5111761478491317442441850055294990),(128,4594123668698086373045265703370791723213258777),(129,1139547611097522321),(130,5111736740242307566282292647551008),(131,344407132433988763323660821832790110896159),(132,11142914320168420458531),(133,1139532216457232412),(134,309519165923766780676683456544),(135,1013419877589983262),(136,55616380669045303061651592),(138,9335110967620418527346),(140,69823804979453880693768326),(141,544759510126079971256888819850),(142,1040455773435125967),(144,41875732783974291076331801614035681394),(146,41875428520590416616410104553118367775),(150,170160293080527696185980710040078572052506),(156,9335151492319476555933),(157,101167015452695),(158,50180425894265383641185104880162127906),(159,4543725271080200331882919317602444),(160,9039927014399304450162),(161,41875550031800872488483635652976656398),(162,76473745420448901505458290),(165,41875428490876225870669466194554380302),(166,1121513419297931378),(167,136354475909272),(170,127008023109771),(174,18136064199188363872485390),(176,15032860705),(177,14698537099),(178,16107044897),(179,8782565638935674197615564604915744),(180,1080990368768204879),(182,94907465989247520872030234),(183,9335038905074483724316),(184,37782510941167466200686609),(185,6277727068405099112476466201133901462504067078772358119538698),(186,8117553798961519894667),(188,76473745654662473360932978),(189,9187564042676491477199),(190,614091105789589589588910399602),(192,39879375414934597318735920192360275993),(194,1012721393541430119660534218762),(196,309519165923802827066224107552),(197,10588940040805330313248),(200,139104396075215),(203,194621209362531),(204,91819019944070),(206,98416089710726),(207,124804368777350),(208,1040451924875927666),(209,1058470171139219594),(211,14905419600110310195234),(213,9335088385292863995920),(214,123709487816849),(216,1017933921571094631),(217,9335174030111171895410),(218,9335174029561348718773),(219,1008886590141939745),(220,1121520566727778418),(221,15705333875),(225,1324114368224616454),(228,1121528813870358728),(230,126455112851590),(232,1121528263040680080),(233,9187564045424532250829),(237,4746638510283860993235333023129632),(240,1058472921126355058),(243,127006882013353),(245,9187564043223227007144),(246,123709487841437),(250,37782510941182860571664415),(251,41875712484228992996991608041315025010),(253,76473745650139080242151538),(254,9335106470618532126927),(255,1116976274834137118),(256,1040449725315309682),(258,11544125578),(262,57491484122092335728539755907505143818),(264,626472924366133000129159020658),(267,139104396075234),(268,1053963823470993606),(270,15089589791725851959306),(271,4612122917624860639263),(272,123709756219537),(273,39881282241232644088785909360850370591),(275,1139547609687761010),(276,37782510941182860168790047),(277,132506923425997),(279,581901641973955774305778360434),(291,86441406191734919298015257),(296,11142914397690499817514),(297,279794096136939706915794190362),(299,2676407964510988976093374654383867224140283935),(301,76473192153258317801635954),(303,12148170866),(304,129206509477903),(305,12013690994),(306,98968060182643),(309,1360215733547810830),(314,2312459644815663473041492838440974),(315,14161641672),(316,623994323982499126950670753824),(317,136904768463029),(320,75264524642109967228846280),(327,1139547609620979900),(338,41875550224929795667250472380984057888),(339,1121516166399230042),(340,42041298039091981039655947453574930446),(346,1139543211641249949),(359,1035946125620830322),(362,136904298430497),(369,1139547611097522290),(372,1008926169741123611),(374,616561846235745496803427352590),(375,15435980864),(377,76473745654661374050680946),(378,3579082699059637731342),(379,9187546031027163684928),(380,1787984033285242952),(383,41875225666746941717083905890684502047),(386,14228750536),(387,139103322218696),(393,8523382168583599734931),(394,1292595219824869408),(403,127558852731015),(406,126458200121478),(410,15503794342),(411,19647258430245742634549270),(412,14430077081),(413,118207634554944),(414,129206509478086),(415,131956428898368),(418,13355924648407215857675),(419,129208120082546),(421,130304208887976),(427,1080984316354281584),(433,1032479775902164654429017956383),(434,19647110820264355939172366),(436,5111746641948974820441273131073567),(440,124259511984242),(448,70727473587163584075661338),(453,71032878373021099343364160),(455,12322780866295170981919),(456,1837523629186318408),(457,8670960626971927199878),(461,1751918947952836614),(470,1585335794821455904),(475,1139547608681250930),(477,91282754871937933362118670),(478,1769933346462318598),(482,36272091640008665385730100),(485,8302003220902327795859),(486,120410819158130),(487,117112149532786),(488,120410953375858),(490,118211661160562),(491,120410684416114),(494,75264303227131839334555802),(495,16711950540),(497,15100780697),(498,247617025508246573941046968348),(500,29233400312967616021780419998690572339975823835168),(508,708167596528753335715554918431),(509,86441553765684210439553055),(510,827016490425324027076103684110),(514,1139547610090717298),(520,16711868620),(524,2292159902540378463859745679818758),(525,1121517817948725405),(531,1017933926738837618),(532,76473745650166570851860680),(538,614091105531285609867438661781),(541,76473745564587181741637746),(543,9298280541963685781725),(546,14942272545964605792262),(547,139104396075212),(548,126452830773345),(554,990912328974418034),(561,15089702383366206349318),(562,9335133493865563725938),(563,255045873156951779398740230154),(570,18943669410322057190275958781101072418),(575,990912328102019210),(580,1139547610023698546),(581,9298240005718076661856),(582,1277985),(586,1135033564566044704),(587,1035948325248549011),(589,1085466478122246202),(591,15033630753),(594,1139543211507310793),(598,1139547609620996210),(599,34458075442046894512341010),(600,129208120270962),(601,15705358563),(602,15436898419),(603,1062974317032202355),(604,121510733349021),(605,1080982118203474032),(607,86445796863649464919375904),(609,16711778457),(610,14942425704640249831496),(612,98968060395688),(623,1139531116342493384),(625,15053106169082507141192),(630,136904298438801),(631,1135039612953886941),(639,1080983764852793371),(641,148570637919755583192276615182),(643,124258908258418),(644,2535581007247792759326507889188896),(646,1139544861915750605),(647,14942074387581001416719),(654,1053963273782313099),(656,1058470170803470504),(661,8670956121173276180594),(663,15052993577442286829597),(668,71335294367430789385797746),(671,10551803340134145040398),(674,1121528812594921645),(676,1139547609016713330),(680,1135039612953878729),(687,1035945572509548591),(690,123323420671525002857275424),(695,134705409843314),(696,134705409581170),(697,9187428922041809649803),(700,134155586650226),(701,134154512908402),(702,76473745632143375913828466),(705,1062978718233239690),(706,309520072249192106574746091552),(707,9335137985368885264541),(708,139104933027954),(709,136905641074802),(713,1072086299564918101250582765585),(714,72544072541027534774648946),(715,11142342363015744405542),(717,1139543210299138205),(719,131956429406352),(720,15033565217),(728,94905288935630121780789279),(730,1121528814138876129),(731,8892321555856307388570),(732,37782916774041237999403034),(733,14508844018487257410486286),(735,1121531012893655225),(741,4612208495364301086752),(745,1139547611097038878),(747,127008760782983),(750,14206428078128464511811598),(754,1445740694684819470),(756,69823509831548701609443443),(757,708169410360348741612343779360),(758,247603725516224686323537100806),(759,1360215739990261774),(761,15089887040847405711394),(762,34156139369243294849949728),(763,3514655),(764,3547451),(766,14508844018487257410486289),(769,117657945956491),(771,9335173996571838972018),(774,131951865233469),(775,29319845736439718850330655),(777,14362239040),(778,138553498501153),(781,86445796845599330805432367),(784,3547423),(788,11585037196439035723823),(789,1765477032278147158),(790,128647155802155),(791,9335174025161289031864),(794,14020610932255106760753),(796,2629935),(798,3481903),(800,3547439),(801,9335174000970690699378),(802,8043465012764586795031),(805,66196141712057802028720186),(806,3383611),(811,1121508467535921286),(812,911200040096166724809433808943),(813,27505276271257128777539606),(816,7464550728467797809643830102319151),(819,3547457),(824,14315182362938596630619),(826,1135030266030170142),(827,15436791838),(828,569498362565541990585361358879),(833,9187514500331542896742),(835,3481935),(836,9335174021863693795442),(839,119851062648859),(841,8080597252170094690443),(846,13356005721448725102666),(851,1139547610761887858),(852,136903292002418),(855,8670956121169920614514),(856,9335174027361318928498),(857,3514721),(858,136905372827879),(860,3219811),(864,1585390220311003166),(865,1139531664017686696),(869,1058466873409249419),(873,126458870415393),(876,80273610948638),(877,986406526230118514),(879,1035908187906162790),(885,309519467786282299260091490318),(888,1080944184179867760),(889,1837534626316075094),(892,1053922586415644778),(893,26296350451642499535708185),(895,136904298963101),(897,127008761372807),(901,136904298463389),(903,3383659),(909,9335174021863827538034),(914,129207314800844),(928,9003029041347177382002),(938,15168348274),(946,98967590625448),(947,132506722214088),(952,126458199769116),(963,990912325082046578),(969,16643940382),(980,9298240006267967611082),(983,80273610948666),(985,80273610948672),(986,11806208973589243494429),(988,927821796849270862),(989,10552519480644684996622),(992,981864992377716826),(994,1008886590141939808),(995,136905372278929),(996,68010194853071508699709608),(1006,1121520016971915467),(1012,136905641304300),(1014,15200680102428179562528),(1016,981870487184056384),(1017,1441214007528095776),(1018,1139547610090455154),(1019,37782510941170765541015584),(1021,76473745587108476802629746),(1022,13892935819),(1023,563003284097728541),(1070,4868332964277222529890815106695200),(1076,1085466478256726161),(1077,86446682568575984750870560),(1078,1099002568590942322),(1085,123709890977992),(1101,1139544860841803964),(1105,1008919572671488015),(1110,98967590600871),(1113,9298140911124588765262),(1117,1080977167783157775),(1123,1139531664151781490),(1126,13429788191944845393964),(1132,3383583),(1133,2629919),(1134,37783396411922745173434400),(1135,1139547610493157490),(1137,10551947470165694996502),(1146,9298244509318241706126),(1147,3383599),(1148,1035947767907999771),(1149,10551893420373096783894),(1150,13893189647),(1153,131951059804190),(1156,8634112174821318475890),(1159,34156139382775536758947882),(1160,124259243548786),(1161,13892804747),(1163,129206509478030),(1164,9335174026810422042738),(1165,37782916774043986778521632),(1168,8671010167668145250461),(1169,126457998794886),(1170,1139547609687883890),(1171,11806425149669892284448),(1173,2482463),(1174,11585609240453465915439),(1175,139103053766856),(1180,10551947470165694996494),(1182,14020088505352482938909),(1185,11142315338119512449038),(1189,1121528814071357554),(1190,14508844018487257410519054),(1191,13892771975),(1192,1080992561818869790),(1193,139104396075240),(1194,19647258394216945615552526),(1196,86441406191725022686732313),(1197,123616354661143794283773986),(1200,707150362641645626),(1201,3383643),(1203,2842939),(1204,3416379),(1205,2580767),(1206,15033663521),(1207,1134987379708313724),(1208,119857236664347),(1210,1121528813870309583),(1213,136904634540062),(1216,136904365744242),(1217,3416445),(1220,8338910223695174844530),(1222,16644751390),(1223,3579082717203525926944),(1224,1053960524197421170),(1225,15436791923),(1227,16644882547),(1228,126457662562382),(1229,19647258394225192422604814),(1231,3416411),(1232,9298280537558256320614),(1233,127008023109774),(1234,927827290380279867),(1235,1085496718316396658),(1236,139104395829424),(1237,8634004010904221769771),(1238,113812742209670),(1240,113813211955339),(1241,1085496718316494962),(1243,1035913683047817277),(1246,19647110820264355939139598),(1247,1139547607271358569),(1248,124255217016946),(1251,8634067138824910782578),(1252,126454307012635),(1254,990912328974811250),(1255,3481969),(1256,1058472920723611762),(1258,76473745587107379573063794),(1260,94905289007684416478355482),(1261,11806208971939372072977),(1263,9335151511563212128460),(1266,1121520566325100658),(1267,71635385522569407101362208),(1269,9335174030107010637969),(1270,9187518997882849403052),(1272,1753203),(1273,11142315338119445266446),(1275,8892109854235006476424),(1276,19647258394225192691040270),(1279,136905372786737),(1283,129207784136843),(1288,1139539912234213546),(1290,34156139369243293977493518),(1296,32644945066126123295170586),(1303,1058466323049865370),(1307,1080943079768596527),(1308,14020088508102268911676),(1316,118211594215559),(1325,120410617782426),(1327,23878683284360327426474001),(1328,136905574113449),(1333,13826056343),(1334,11142761224169368928294),(1340,1135026959375114270),(1341,129206508986507),(1347,1292566082363932698),(1349,8634067138824709456076),(1352,136905372786864),(1355,1040449725517127830),(1357,113812742398096),(1359,3579082731498653351962),(1362,1139539913509298381),(1369,132506655146153),(1385,11585118260681968443421),(1389,15101296673),(1390,1035948325181448397),(1395,1135039612953886923),(1398,136904701657257),(1403,94904624852840169098043423),(1405,8560329705974331457736),(1409,1058472370632253645),(1414,9187487472685860585657),(1419,1058466873409683661),(1421,9298280541963685626060),(1429,130306826453197),(1433,23879015370781403396653070),(1434,37781330205425513064038426),(1451,10588994084000791658528),(1462,7343049349592778218679346689310730),(1465,8043708243427744768027),(1466,14020088509751939129436),(1469,1121523315976626377),(1474,127558852591785),(1476,1085496717980950733),(1477,11806479192865622065184),(1479,129208119345182),(1482,1044962122311327951),(1483,37783396411922745173442592),(1488,1139544861982810317),(1493,1059696320886729280101571313679),(1496,123159127375905),(1497,15771574302),(1506,1139547611097555175),(1510,11806208973589042167833),(1517,1121523315976560841),(1518,1044962122311319758),(1521,1139539913106604205),(1522,8634058125027780444298),(1523,11806479192865622130720),(1525,139104932921525),(1533,932356186828841099),(1535,119861130453138),(1536,120960977551507),(1538,616566985867709920896671506464),(1544,129207784661199),(1548,8596975459854200217740),(1549,139102986313901),(1554,11806425149670160793647),(1558,19647258443765338347929626),(1559,98416425255046),(1560,8486470663288824971398),(1574,1040455773166624934),(1581,19647258394225192691089440),(1584,96718677547955175890878481),(1587,1121528813870399654),(1590,136905372827849),(1591,129207784546474),(1592,79172421148730),(1594,131956429406272),(1595,1080943082923106383),(1596,113259361722383),(1599,7563957791726800871560),(1604,113260167282715),(1605,131951865233435),(1608,131956429406238),(1609,131956832125040),(1613,113253993013263),(1615,10470252679),(1616,79171347406906),(1618,113259362263070),(1619,98967590600734),(1620,79172421148702),(1621,98967590600768),(1622,113259362263104),(1624,79171347406912),(1631,79172421296186),(1632,131951059804218),(1634,1080983771161567322),(1636,224308023312483),(1643,2957607),(1645,932325396946477086),(1646,1085466478122246174),(1647,264946673867810079443064709137),(1650,13355929156955920621615),(1652,226505905635360),(1660,123159665287320),(1662,235851754471456),(1663,1135020365459718241),(1667,1035941173657477222),(1672,9298240006262598221958),(1682,8080601732130087682126),(1686,123150604156945),(1691,127001244287006),(1692,136904432885932),(1696,6368958896100940945220405467365416),(1698,927840490828922958),(1708,117657945194519),(1709,225322920576877649162462814222),(1710,1035926881885814886),(1715,11806425149670160719904),(1717,1621361843598065703),(1722,41875225666782005104206695762565955729),(1726,131951059410991),(1727,109412398870107956040917039),(1729,1121528812594897041),(1738,132506654679185),(1745,1058466873409659027),(1746,1022604971449958754996294475818),(1748,1121530463808970936),(1750,8855491110951476633678),(1751,131955220553786),(1755,16644882462),(1756,1080962878159519856),(1758,1085496717511073962),(1765,9298212975316300472413),(1770,1139547611097522381),(1794,86446830160536372779540512),(1800,1080992560945946667),(1801,113253590360079),(1802,128658296430698),(1804,1134986279256989775),(1805,126458468679770),(1808,981883686357368922),(1811,119857236893723),(1813,9298086840441269624910),(1814,9298239962829606887517),(1816,138553901891708),(1818,940910601039015841510602686524),(1823,11806713413031996907552),(1824,1135026961186545691),(1825,132504910127280),(1838,1135035757279698987),(1842,131956831314032),(1853,127008761061545),(1855,14362239006),(1867,1053965467771609194),(1872,2312459644815663563120083462258719),(1893,11585483105583132950578),(1900,8634116679520659103951),(1904,1067482319538479302),(1905,9187564043226314358990),(1911,684626315781464088),(1915,12765561280206010277919),(1917,27808651527885493341773846),(1919,264946673646399610962649014286),(1922,34458075464564892649193495),(1924,128657893703713),(1925,1135039055814991951),(1935,123159932780577),(1937,8892312527214696603738),(1940,5301854223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48620b812119fd 0x41e0838495024a 0x37408382c70191 0x19e00c800500ce) (w 0x19c00285ab10f9 0x3761798e1a8193 0x4ea023c0470ab5 0x3c8c4aa899b04be)) (q (w 0x360c1538047046a 0x19404683a70e4e 0x49611a8046820f 0xb1c4278417020d) (w 0x125440480dd110e 0x10943a7410781ba 0x4d643c87bf00ee 0x27cc0e084630ac9))) (q (q (w 0x197446c88f702b2 0x59c35b813517ce 0x7e44fc8239046e 0x1efc43e8065011a) (w 0x221c163884f10f2 0x41c43f880901ba 0x19c00c80050192 0x19c06480dd092a)) (q (w 0x3992033c019000a 0x144cc80c9874a 0x3420840dd80ce 0x1bac1d288c5001b) (w 0xac5c54107811a 0x8fc0068861058e 0x12c032810710b6 0x41e1148f0a8057)))) (q (q (q (w 0xf40b485af10ad 0x1400c8daf0056 0x22ba015c0dd00ce 0xeec1fe84d31d42) (w 0x23430e863d0d0e 0x4d66d7806507f6 0x2f9c4718f050b61 0x90c33386210bf2)) (q (w 0x28e448d870d048a 0x218445982c71b5a 0x4de42c885b10a6 0xaac03289bf0be9) (w 0x24943fd8523057e 0x4d442d81370afa 0x36bc25989810096 0x1a240838860826b))) (q (q (w 0x36bc09a803d0452 0x64002802b0966 0x19c66280dd00ce 0x19e2d5888c8057) (w 0xbcc44b81251715 0x23642d7865d007a 0x6403380650bd6 0x2144002888d1016)) (q (w 0x17ac03240dd8056 0x3444b8007018e 0x16ac2d7803d0096 0x6428580dd1122) (w 0x2224002888d1016 0x1e015887710a2 0x17ac0fc80c70cb5 0xbcc44b82c700ca))))) (q (q (q (q (w 0x21dc42888891016 0x16bc01e400d911e 0x223400c800d018f 0x228c11f8efe801b) (w 0x19c006889100ca 0x202c43b8007111e 0x1a9a002c0050056 0x10840e440078a6a)) (q (w 0xae1aa8410801b 0x258206ec00d08a6 0x129c2398769064e 0x44c0ac88d90d56) (w 0x64279843d01ba 0x645e289f11036 0x41e0328e131366 0xc24497840b0551))) (q (q (w 0x2b9c226412596f6 0x4de279840b026b 0x4da09dc04f1159 0x6ec26e8125001a) (w 0x384c771813789e6 0x6440281bb00ca 0x126c6504107820e 0x6408380bb1522)) (q (w 0x41e0028daf100a 0x254c0dd812509b9 0x1940468136824b 0x6400289f100aa) (w 0x51e6ea8410826f 0x13cc06e83271a49 0x5264ff8c5a81bb 0x319c0de806503f2)))) (q (q (q (w 0x38ac06e81bb10b2 0x51c43082c7180a 0x64002813713e2 0x306c12740dd820e) (w 0x16f429d8ba0826f 0x1cc1c341478822 0x1044497853b06aa 0x145f5859f0842)) (q (w 0x6400281470032 0x1ac0c68c1882d3 0x1c0c09b86f102ea 0x167c1d28061125e) (w 0x10a40dd8aed084a 0x1400c84f9125e 0xbd2035c0dd02d2 0x115c24381379916))) (q (q (w 0xb6c0c6802282d7 0x10a403985470bc2 0x24bc2cf83a51b72 0x2bb40358beb0842) (w 0x1421281690376 0x3fa011c0dd0032 0x50a035c4570972 0x5b2039cc8b1c5a)) (q (w 0x56430c89690b86 0x5d401784bb0226 0x13e4285806b00e6 0x3ca426589a1058e) (w 0x1ea4229406b89ae 0x1c0c6888361140e 0x641d2806100d6 0x1cc20d86ca80d7)))))) (q (q (q (q (q (w 0x1843788065011a 0x1ac193850b074a 0x8c06e81070032 0x12e409b4061800a) (w 0x38b417a406b88ae 0x1c0c1ab40739916 0x4de071817281ff 0x8dc47d88d90201)) (q (w 0x1144fc81370472 0x231407f875b058e 0x132c3e9889f1c22 0x10941d2808d0376) (w 0x64011806100ca 0x27c406e8107000a 0x14ec3178b848047 0x2f8c25b8d451a72))) (q (q (w 0x1865f5836108a6 0x1482015c02b1801 0x1ee41b0806115da 0x51c1938beb0056) (w 0x184210892e80c3 0x173c2b18eca80c3 0x40622b84b901ff 0xbe089802f1911)) (q (w 0x96406280930b9d 0xae4024801d0ac6 0xbc0ac82bb02ae 0x1edc42984f90202) (w 0x260c32e864d11b2 0x218416387f30cbe 0x1084080401d80c2 0x3fa017c06110c2)))) (q (q (q (w 0xac68886cb1c56 0x260c00e8327005e 0x1fcc32e865f0c9a 0x216c0308861058e) (w 0x17842a38d44803b 0x15a4314402f836a 0x1fcc32e864d1b4a 0x24bc214802f057e)) (q (w 0x7e40dd8aed10b6 0x6ec0328b7b10b2 0xbc0c48860805f 0x216c429801d10b2) (w 0x6406e802313e2 0x1ad200ec107000a 0xf4420880239656 0x106c12b8064805f))) (q (q (w 0x12600c801307a2 0x12428e83a506ad 0x4c1e8807d005e 0xd541a340138032) (w 0x12c457689810a42 0x33e41568da88093 0x271c57d83050ade 0x13cc171843f026a)) (q (w 0x12417185510092 0xa5402b809e80c3 0x3b4229847f18ee 0x1b0c1be82ad118e) (w 0xe9421b8607049e 0x24bc4e382270852 0x162453080490d62 0xe940b540578032))))) (q (q (q (q (w 0x23402b82fb13be 0x64024858900ca 0x1ae1d2806a80af 0x25c049c1310d25) (w 0x60c05480a50072 0x8d403881810eb6 0xb1c52f89f90e66 0x2344628e1100e6)) (q (w 0x271c18283a500ca 0xf4032808d00d6 0x6403080570092 0x14083801d0026) (w 0x59c35b84a680d7 0x384416389f9046e 0xe94046889f118a 0x6144b58d4080e7))) (q (q (w 0x1b5432e834505ca 0x8dc0cb81671b4a 0x13144fc86bf0472 0x231470884e3058e) (w 0x2343e9889f1172 0x1941d2807308ae 0x18402b806b065e 0xf426580190092)) (q (w 0x14083801d0026 0x115403e8d248027 0x8d43f6405787a2 0xa042558a911b4a) (w 0x38ac02b8551058e 0x19460281f908ae 0x12442c82e310c2 0x121c4d2898e80af)))) (q (q (q (w 0x13942fa406b88ae 0x351415f852317d6 0x1ac11389250d4e 0x16245308065047e) (w 0x65c0268b6c80d7 0xf1435f867d04da 0x11bc23584c505f2 0x260c71a85cd0762)) (q (w 0x197432f864d0e1e 0x21841638dad0fe6 0x214c02b885b00d6 0x74024801310b2) (w 0x642d984cb020e 0xbd2009c005087a 0x121c2d5801d9392 0xa3c2c3404d88ae))) (q (q (w 0xa5202bc2bf136e 0x1b7c15580fb038a 0x27ac0ba82651aba 0x2724281406b8b36) (w 0x297c397806b0ef2 0x7e42d5808d00ae 0x19425a82171c2a 0x3f424b804d0842)) (q (w 0x264c00c8065011a 0x742398778809b 0x1ae543815880af 0x44c18284b90b6d) (w 0x15c4fc823500d6 0x385445b81f9058e 0x105c1828b890b56 0x19404684b50842))))))) (q (q (q (q (q (q (w 0x4c02680fd0032 0x159445b404d800a 0x1344c940739132 0x121c00e404d8026) (w 0x4c064401d88ae 0x1360098999009a 0x1b6c52d80fb0cad 0xdf43f4409787a2)) (q (w 0x129c22b89cd1516 0x44c0ac88d90d56 0x11c259886d012e 0x20541d3871d0936) (w 0xf4416786a9074a 0x27e0468811018e 0x2960238e3f0241 0xae415e82c71cb9))) (q (q (w 0x294259850704aa 0xe3a052c3d1095a 0x121418489cd0682 0x12ec054c4110826) (w 0x197405282230262 0x187446c89690d0e 0x25c08981590c32 0x2341e882cf074a)) (q (w 0xaac46f40a5813e 0x5e416c84fd0ff6 0x177c25989c70e36 0x762c481b3003a) (w 0x15746c1824b1ab9 0x120425c84fd0193 0x256c03940dd8b5e 0x1aac0f981d70572)))) (q (q (q (w 0x57419b895512d2 0x564203861911b2 0x11441a081131666 0x226435480dd089a) (w 0x2341d3872f0f96 0x157206ec2c70b5e 0x12e427e8c6d13ce 0x145c4c040ed88ae)) (q (w 0xc1427e8c6d0192 0x326076845306aa 0x118c18780eb0811 0x59c34d86b700e6) (w 0x22bc0fc89f9046e 0x1f2c44c81130192 0x16bc04683a70e5e 0x8e44ad40c9858e))) (q (q (w 0xb9c172807303e6 0x197435582b90576 0x56430c88d912d2 0x3741dc83cd0192) (w 0x7471882c700ae 0x22643e583a51926 0xf404f808d0b5e 0x4c00c8065014a)) (q (w 0x25a00ec005009a 0x11c42c4073859e 0xaec17381f9046a 0x186446c89690cba) (w 0x21a4484409f900a 0x1c44e680a306aa 0x3c464f8025090a 0x38403c8c310826))))) (q (q (q (q (w 0x1c8c04f815702b2 0xb1c03981130136 0x2014256806510c2 0x961e886a9082e) (w 0x186435789831c69 0x3ec22b815b0f72 0x322436d845501c2 0xc540ac40738226)) (q (w 0x2184163885b00e6 0x1abc42c4073900a 0x3ec03287b90a12 0x214c0898c890db6) (w 0x12b443082cf100a 0x29242e08140813f 0x95461884270af6 0x19340ab82b901c2))) (q (q (w 0x359c5d5865d0bee 0xb1c039809f00ca 0x9442d84ad10c2 0x201400c83d1059e) (w 0x13400e8857018e 0x492009c0050026 0x13cc42880651146 0x27fc4fc401d8032)) (q (w 0x154447802583f2 0x225c16380651146 0x202c00c8005003a 0x1b2c3e2401d8026) (w 0x5bc3ba810b07a6 0x2332026c113022e 0x29c20886dd06d6 0x7cc14c829d0be6)))) (q (q (q (w 0xc9c026894d06ca 0x171c26587c30b66 0x222411f80db0dd2 0x1360a3850b00ca) (w 0x48c08f80e50bd9 0x16ec14c829d0586 0x7e442e89f9129a 0x8fc3a8804d111e)) (q (w 0x1f0c03284251146 0x223a026c8911112 0x250c089877507ba 0x228c11f81590a7e) (w 0x197446c88f700ca 0x13444b82c70fe6 0x1400c801d1122 0x19c4f880131016))) (q (q (w 0x228c012401d8026 0xb8c44b8065058e 0x2732012c049111e 0x1a7451c834108ae) (w 0x1ae43878983032e 0x1fcc315865d0cbe 0x10042568897058e 0x223c265880b0b66)) (q (w 0x13e444d404d8092 0xbb44fc88df057e 0x194451823f03f2 0x156024888f0b12) (w 0xf141f2826d15a5 0x17341f383a3073e 0x197c32689831472 0x122c16387f30cba)))))) (q (q (q (q (q (w 0x13401e8055112e 0x12444780251122 0x2224405843d0b66 0x12b4063402590a2) (w 0x8d4023888e809b 0x197415d8b8b03f2 0x56430c88d912d2 0x228c16780970226)) (q (w 0x1940268897058e 0x1400e8025111a 0x31c009880b0032 0x1400e8025111a) (w 0x359a023c0130032 0x19445180970bca 0xb3c2568897058e 0x31c44880251016))) (q (q (w 0x74012888d008e 0x1600280190026 0x462009c41d0079 0x314664401d833e) (w 0x58c189801c804b 0x9c6178506803b 0x23c1de85fe808f 0x156239893c809b)) (q (w 0x152039c45713bd 0x1f7423f40558a4a 0x2c01e408f82c6 0x28e37f8ada813f) (w 0xeb2052caa5088d 0x1a053c6530d66 0x24846d140078912 0x2004002878a818b)))) (q (q (q (w 0x376102851e8193 0x3012064c1610191 0xcf420840e588ba 0xf3c4f240eb8642) (w 0x3c40d1830481e3 0xd3c26f40f18022 0x42207fc41105f6 0x231c65541018326)) (q (w 0xc641824107844e 0x42e25682f28213 0x45e0dc8add1635 0x4660cf819918cd) (w 0x2022018c0311715 0x1912000c81b0002 0x1cea08fc15b1272 0xf3c0a641218a7e))) (q (q (w 0x49600c8db68247 0x4d600c8bb30f49 0x2a6c4d6894f0b29 0xc844c889a319b6) (w 0x4de3d285a5131a 0x17c3d38a7911b9 0x1e942d2898d0342 0x1e2c3c68135026e)) (q (w 0x5f202fc019024a 0x1e5c2d2898d0342 0x49409a813700be 0x263202fc0190f4a) (w 0x6402f81358016 0x2a94208899280bf 0xc209bc4b500be 0x8fc43e88b708ba))))) (q (q (q (q (w 0x12d46088e650b56 0x16ac3ce403180ca 0x50c01880668287 0xc607e82ef026e) (w 0x14ec1db87fd0b05 0x19e2088a1106a2 0x204402f85af007a 0x25843ff8768826f)) (q (w 0x17c00b843d0a56 0x24466041479002 0x3720aec35f072e 0x172c0e68523035e) (w 0x15fc2e0814106a2 0x98c07c857b0822 0x5743d7891107aa 0x16bc01e81471012))) (q (q (w 0x202c11f81371036 0x5c40088151022 0x376018806500be 0x24645818d390875) (w 0x30441ad81150726 0x17a07cc05f002e 0xcb4770406780ce 0x183c22b86a70d12)) (q (w 0x19dc70d85af111a 0x5c07c8067007a 0x19e06e803100be 0xe5c0f882530185) (w 0xb42508b2b0a3e 0x48c5178113025e 0xd5c688826307ae 0x1940b1835b0726)))) (q (q (q (w 0x1042061c05f002e 0x17c00d838b122e 0x456208805e81f3 0x37401880c30036) (w 0x13342a9412380ce 0x147c31e85230462 0x24e40f886e90c3a 0x245c03c8d5b01b6)) (q (w 0x1e9c45b88ab110e 0x17d2097c23f06a2 0x7c4266851f0a46 0x245c03c89f91336) (w 0xb1c1a8836310fa 0x4de11f8b8b0cbe 0x8fc09b87f70f29 0x24e209bc065025e))) (q (q (w 0x4dc3cb887704c2 0x4bc5c5865d11b2 0x30c03280f9047e 0x48c01880dd00ce) (w 0x220413086ea825f 0x4bc3d08891118a 0x19c06180f90246 0x27c2018c03101ba)) (q (w 0x19e018805f01d6 0xd7c208819d1311 0x2604078852106a2 0x12c44e88aed17b6) (w 0x17c00b803100ce 0x19e20e89928063 0x1daa061c05f0062 0xf7a06ec71f09da)))))))) (q (q (q (q (q (q (q (w 0x17c01885890a1a 0xf2c06340c38186 0x67c23c86830066 0x30440b1835b0726) (w 0xce018805f002e 0x125206ec07b01b9 0x17c01880eb883a 0x27c2019c0330186)) (q (w 0x3e602f80c3883a 0xcc04181e10062 0xcf418240318062 0x444215803f065a) (w 0x5c53d81b701de 0xab42d0896d0016 0x3140cf4033893e 0x25b400b8c1102c6))) (q (q (w 0xc201fc05f0066 0x8bc0db40838042 0x12c45768bdb01e2 0x5c019803f0106) (w 0xfe018800b00be 0xfc041c0a305a9 0x1b7a018c05f0062 0x264c2d580ff07a6)) (q (w 0xfe02f8163002e 0x412062c509116d 0xbbc01f8e150b56 0x5c1ab803100ca) (w 0x2a7a078c16300be 0x38c2b5839b0ce2 0x236432688e315ee 0x96457b40ff8cba)))) (q (q (q (w 0x69c31d850f12d2 0x3fc493829d027a 0x21c04082c10586 0x23e46ad8757185a) (w 0x1f2c44c888d10fa 0x16ac11f81f9084a 0x17c7328e151326 0xbbc07e80650062)) (q (w 0x1b7a078c14301e2 0x5c0b183710362 0xc425980ff80be 0x2fec19f410581e2) (w 0x12cc20289230ae6 0xc407889910f66 0x69a088c05f002e 0x27cc116850f0476))) (q (q (w 0x259c496412388ce 0x200405980b11dee 0x25a4496412f9046 0x55c77d86190172) (w 0x208c3478801025e 0x48c67e863e8173 0x16e416682cb0172 0x44441a852508ba)) (q (w 0xf44c887b3008a 0x209434788230b5e 0x20bc415882d0c5a 0x5c40087b1104e) (w 0x3c4082806500be 0x2fec65f40b98062 0x12cc20289230ae6 0xf44c887af102a))))) (q (q (q (q (w 0x17c00b88110b5e 0x1334268890e8223 0x1b9a097c23f0b2e 0x110209bc55319fa) (w 0x23644b180530166 0xeec04384450a1e 0x13a40d38ce911ee 0xb4c1688137099a)) (q (w 0x206c292845d04f2 0x202c404823f0222 0x203440988151022 0x356a029c0650f5a) (w 0xed41ca872700f2 0x19474b81f900ca 0x248c2b98bfb03b6 0x10143fa8263033a))) (q (q (w 0x14c259805f002e 0x8fc01880f1020a 0x832059c0650172 0x16141d883ab12c6) (w 0xb1c02281270cba 0x1be46e5887f1716 0xce2088c88f117e 0xf0477b41379362)) (q (w 0x18641c8899f08b2 0x1d8407181570762 0x149c0df85f3026e 0x11409785970246) (w 0x253403c88ab0fbe 0x732071c23f03f2 0xa5c14a84af039e 0x249c12a80e10162)))) (q (q (q (w 0x17dc32e82bd11c6 0x18ec31f88f712d2 0x30b416082c301c6 0x5c72088ab110e) (w 0x1940fc823f00be 0x13042c288788163 0xa940588509058e 0x19411f805f002e)) (q (w 0x226406240b19322 0x4440fc82ff0162 0x8fc05984951322 0x17c00b80650712) (w 0x3c408280b900a6 0x15cc5fd40b18062 0x2ce00b84051246 0x29e16380a70575))) (q (q (w 0x1ccc37880b3118a 0x220427f8cdf00ba 0x2c44488e111172 0x19408280b900a6) (w 0xc4259805f002e 0x2cc481405381e2 0x1e9c3fa8263033a 0x1e843cb879f0a12)) (q (w 0x14c3c587990f1a 0x17c00b84b301e2 0x27ca029c0650062 0x1a3c0de81591256) (w 0x268c08e8c4d00f2 0x200403281bb0c26 0x115c3c340b1905a 0x1c1402a8b750ed6)))))) (q (q (q (q (q (w 0x20d42bf8d7f0e1e 0xf5c25585490af6 0x58c3d9826306e2 0x29840834055802e) (w 0x115c3f888350b12 0x268c01e860f043e 0x154411827500f2 0x20bc41688250162)) (q (w 0x194018805f1002 0x54202ac0530996 0xafc04a845700e2 0x104400880bf094e) (w 0x13fc3dd82e90fe6 0x38400e85e9152e 0x19740ac815b0226 0x18fc47b85f70d66))) (q (q (w 0x268c0de80790776 0x6ec2d6803d189a 0x154032805f002e 0x192a00ec03100a6) (w 0x1c3434e8b750682 0x30406d40b18daa 0x206c2bf858b0162 0xf5c25585490af6)) (q (w 0x58c3d7826306e2 0x19411f805f002e 0x8744aa40b1901a 0x1e41db8045057e) (w 0x104437987450f5e 0x100421282011346 0x1eb426580170b66 0x2c3414a404580be)))) (q (q (q (w 0x1fd45f2839909b6 0x26f2059c549004e 0x1e414b82ad1ab2 0x9c1e780b303f6) (w 0x5c3d782630a92 0xc400e804500be 0x181a05cc05300aa 0x2fe3548457044e)) (q (w 0x33c35b8bff094e 0x20343d6805f00ca 0x181c0568226818b 0x31403c8bff0d52) (w 0x298402280b90022 0x14c02a805f0b12 0x1eba022c80b003a 0x32fc10089a30122))) (q (q (w 0x2c40228001007a 0x17c00b88131016 0x8fc00e80530062 0x1522022c06500aa) (w 0x15e2056c26307ae 0x2b4058c19f033a 0x2b62c4801702c6 0xf45ff80bf0c1d)) (q (w 0x223c43f86f902aa 0x16245308031002e 0x17c00e80ad00a6 0xedc15f89f88173) (w 0x2fe4d1841100f2 0x237c21d837b016d 0x15243038287044e 0x2fc5ff84050d52))))) (q (q (q (q (w 0x15411f80b903f2 0x1624530804500ca 0x17c00e80ad00a6 0x249c46d811e816f) (w 0x2cc14b82ad00f2 0x152401383cf03f6 0x441008263007a 0x17c03280ad016e)) (q (w 0x7402a80530062 0xa943e240b7808a 0x11cc3c3877a8173 0x197c4c185cf08ae) (w 0x223c45f82c71716 0x33406a8760818b 0x39c01682c70226 0x16ec4fc894d01c2))) (q (q (w 0x162c06281f90182 0xf5c01e857b0afe 0x58c05c820104c6 0x19411f805f002e) (w 0x390443c85088183 0x244c0a840c5824e 0x1a603483d907e6 0x3361cc80630211)) (q (w 0xfa2067c05f029a 0x1944326863d0cba 0x1a40678255057a 0xb0c307873908ae) (w 0x1ec15f802d0582 0x22ac443803d00f2 0x5544a68c2d0fbe 0x7e417f80c5166a)))) (q (q (q (w 0x5c1c481110172 0x19411f84cb00be 0x7402280b70182 0x1a6018805300aa) (w 0x183a05cc369111d 0x221c04380810832 0x2cd44a687df1156 0x2e40fc82ff018a)) (q (w 0x1a40558201007a 0x8fc02280b70182 0x15402980650062 0x1cc3074045803a) (w 0x554066803d0602 0x9d4378873300f2 0x13fc440805d19be 0x17c00b8589015a))) (q (q (w 0x22e440a84cb00ca 0x7d401e40698062 0x20540b1888102aa 0xd5c27f805c80e7) (w 0x1a446280730de2 0x15400e80451122 0x76029805f002e 0xafc2918ed90bc5)) (q (w 0x16f403c8c5b142a 0x268c08e81bd09ca 0x6ec73f8c4d172a 0x135410c4045847e) (w 0xa1c26488df044e 0x2b420285490d52 0x9aa02ac58914c2 0xa5c03c89270c72))))))) (q (q (q (q (q (q (w 0x98c1e781fb0166 0x1540138bff0022 0x1e9c02280bf015a 0x1e7c284823f03f2) (w 0x1e643c687a10f2e 0x17c029801d0f16 0x1dea008c0650062 0x17c0328e0509da)) (q (w 0x4200ec0110062 0x10743a0404581f2 0x14e2c484650966 0x2ffc06582270421) (w 0x1540fe89d5004e 0x11940568053083a 0x12cc02280fe804f 0x9c07540538062))) (q (q (w 0x17c0188011008a 0x1e1c047405380a6 0x16fc14a405d80be 0x2c40ce8199008e) (w 0x58c43d805d033e 0x11e02f842d002e 0xf401880270001 0x14c023805f083a)) (q (w 0x372000c011008a 0x20d44118275006e 0xc40138065105a 0x17c20e803d0996) (w 0x440228053008e 0x13b439c405d8002 0x22fc6168cdf005a 0x19472088871cba)))) (q (q (q (w 0xdc00e406980be 0x107401e803110fe 0x114029804700be 0xf9c1e2401d8022) (w 0x17341b782690666 0x18a423a85f50a26 0x740fc8525021a 0x193438789830202)) (q (w 0x197432f88d911ee 0x16cc03482c71716 0x132c02f8031004e 0x440228053008e) (w 0x19402e823f0002 0x28dc276877c803b 0x22044628b35006e 0x17400e8e1109fe))) (q (q (w 0x107401e80470002 0x17c022802700a6 0x600880650062 0x13340e18cd71ad5) (w 0x316c0ea8333003e 0x254416385f513f2 0x7e402280270f4e 0x1e343d0879f047e)) (q (w 0x16cc00880010f16 0x6032803100be 0x16bc36940118042 0x512013c09f003b) (w 0x130c2198a610272 0xde15685890c86 0xd624f81630069 0x1c426d82190179))))) (q (q (q (q (w 0x35d421983051382 0x3bc06a842b052a 0x57c01881b704c6 0x127c01b82ad0b42) (w 0x17c00b8001006a 0x24421580cc808b 0x424f85a1008a 0xccc1e2404580be)) (q (w 0x196461285cd04e2 0x1174230836f104a 0x273c29285b91442 0x1934382865d0ca2) (w 0x3d4023c1f90576 0x3c7c0938045057e 0x9c01b8615006a 0x127c0b08f090022))) (q (q (w 0x17c00b85b300ca 0x28c00080d30062 0x14e000805f01a6 0x13202ec00b0ced) (w 0x19041358597003e 0x11c386812b0252 0x185433a82bf1472 0x3c7c02e8037008a)) (q (w 0x168404c8011006a 0x16cc1c4849f12da 0x1e14000805f002e 0x7e43c687a1047e) (w 0x1e2c03280310f3e 0x17c000808300a6 0x405280ae8003 0x4b443e4011896a)))) (q (q (q (w 0xb1c2d588f9111a 0x304407e801105de 0x35a008c4b500ca 0x357415f89b704ba) (w 0x30b42e185bd0dbe 0x15543e380631b06 0x26a42a0872f046a 0x7e4208841719be)) (q (w 0x264c47c882b10fa 0x3f401f85ab1c2a 0x17c0008065002e 0x3b4007401f8022) (w 0xd3c1cb807900ae 0x223441586df0822 0x16ac4c98811116e 0x402f801702c6))) (q (q (w 0x7e4053400f803e 0x22dc47c888d10fa 0xbbc2d58e151022 0x194008801f001e) (w 0x460e98446801f 0x6ec6338aed0275 0x25d42798beb0022 0x3c4ba89f08023)) (q (w 0x2007c00100be 0x8640bc401f8322 0x12cc20287551246 0x5c05684a5003e) (w 0x125200fc00100be 0x8ac392801f022a 0xd600780010063 0xfe25980df022d)))))) (q (q (q (q (q (w 0x1c742c986b70759 0x26443d7841100c6 0x202c40d8809092a 0x5c3d6880d1002) (w 0x3c032801f007e 0x116000805f006a 0x22fc66f80630e71 0x11e41a888712de)) (q (w 0x1ecc03181710e3d 0x104402388251046 0xfc022801b1322 0x4007801f006a) (w 0x136032805f002e 0x1c9c11a807b13f1 0x38840fc80630a8a 0x14e180887f0f82))) (q (q (w 0x15e37c80630701 0x1e411a8e43072d 0x15c0fc806b166a 0xb7c09f4057858e) (w 0x1b403181af084a 0x49c4b887c100a6 0x13416380570226 0x6c4c88411008e)) (q (w 0xd401f894b008a 0x19402f8017003e 0x2c6a01ac00f0002 0xf5c2bd858b0046) (w 0x58c08c82e304c6 0xfb45864023802e 0x13cc02a88df094a 0x202201fc02312ea)))) (q (q (q (w 0x116405881b043e 0x221c13a807911e9 0x11e02280b900ca 0x13641282291045) (w 0x8d457388fd13f1 0x13416384f31522 0x11405c81f9008e 0xf44d38023007e)) (q (w 0xd426584f312ea 0x17c0008065001e 0xc401ac143001f 0x1e44fc40318002) (w 0xd4c38a8397047a 0x264420886d900c6 0x7c3d382c70cee 0xc43cf81f9006a))) (q (q (w 0x1e2c02f8065002e 0x39fa018c00f0f1a 0x3943d3403592ea 0x2e3c011803f0f2a) (w 0x1e343cb8031006a 0x402f800f0f16 0x8e02f8067001f 0x13bc0dd8e7b0f91)) (q (w 0x16d4548801115ce 0x17c01184f3009e 0x3aa008c001001e 0x7c007805f02f6) (w 0x50200fc0010022 0x71c53080950c06 0x12a404e8ab30556 0xf7c1be839703d6))))) (q (q (q (q (w 0x2a4405d84310ece 0x25d4027842d0d6a 0x5c008801f09e6 0x3e000800f00be) (w 0x18c6c18015036d 0x16ac261842b1296 0x127c00b86d30066 0x54a008c5a10f8e)) (q (w 0x7ac141807104f6 0x10cc6d487670986 0x1f1c00884f3009e 0x127c4b685a1055a) (w 0x3c0af805f0002 0x602f800f0106 0x14648400f98ea 0x2012007c001001e))) (q (q (w 0x30b2008c0011356 0x20145b98011134a 0x465640158002 0x7e217810e802f) (w 0x2044009c5af0025 0x3c03389968047 0x4e009882a8063 0x16bc33c4033824a)) (q (w 0x2494218803d057e 0x494276847d095a 0x324c2d78d06806b 0x494276841d007a) (w 0x49201fc00f0002 0x21aa011c00f0046 0x1dc42d782c50316 0x116092841d007a)))) (q (q (q (w 0x322c29f80590c31 0x22ec306877d1926 0xc4032800f0002 0x157a018c023007e) (w 0xc420e80450442 0x3c0328033024a 0x4944bd8023007e 0xfe43c64031801e)) (q (w 0x3a019c0011002 0x3a009c1250026 0x2344aa403f80ce 0x6ac162885701ce) (w 0x6c3b885af047e 0x1074276803d1926 0x3c25180010132 0x494009802300ca))) (q (q (w 0xafc04d40458062 0x1624248872f0bbe 0x386c00d85af024e 0x74200dc125007a) (w 0x11e02281250002 0x114023801b0abd 0x194007803f0046 0x25ec00981250062)) (q (w 0x11d2009c00f024a 0x6b40ff8763058a 0x34dc6548785003e 0x1e343c885a5047e) (w 0x1e944c687a10f16 0x4c265800f0002 0x21fa00dc0650032 0x7e446c879f07f6))))))))) (q (q (q (q (q (q (w 0x8fc6b38c2d0cba 0x3c061801a8047 0x3c20e801a8063 0x11602481e0807f) (w 0x1d1c31686fb0ed5 0x482023c8010f1a 0xb2026c959011a 0x92029c2bf124a)) (q (w 0x18a46168da5016a 0x1e7c042808b03f2 0x186c080804d04d6 0x236447b864d097e) (w 0x11c11f8d670cba 0x884216887b00a6 0xf4265800109da 0x6c0328045007e))) (q (q (w 0x96018800f0026 0x1d2c39180e70bf9 0x31c4008c0010022 0x1364ac8eee808f) (w 0x2e2c15f89251c31 0x13446c865d0fe6 0x3294026c011008e 0x5c216843110f6)) (q (w 0xf400080251afa 0x1940188045007e 0x5e00780130036 0x326c41182751059) (w 0x9600088010f1a 0xb6016830700a5 0x236430d8e270045 0x540168d670cba)))) (q (q (q (w 0x42768431085a 0x9411f803f007a 0x3c00d8045002e 0x19400984cb0062) (w 0x11c5ab811e802b 0x8e0008c79047e 0x52a016c0011949 0x440268023060e)) (q (w 0x31e42168431005a 0x5c012823f002a 0xc401f803d008a 0x132c007800100ca) (w 0x18a2008c01b0026 0x8e427680030c1a 0x17741288bcd046e 0x25a431e865d0b76))) (q (q (w 0x187446c8e111172 0x39c12380450c32 0x10c401e875b0b5a 0x4c265800f083a) (w 0x2054417889f0036 0x19445d87a110b6 0x4d4001c0010022 0x9c001400f8032)) (q (w 0x4e38582d48023 0xc007815f0022 0x1684385807e8023 0xc007801582be) (w 0x6e0108002802f 0x1d9429c82030235 0x246378aed0696 0x57c00080490962))))) (q (q (q (q (w 0x138427286608013 0x19043708a6d037a 0x45d886d50e1e 0xc0b08f0903f2) (w 0xdc404981b68047 0x35fc03a84ab1e3e 0x2ec400583290046 0x18540b0896d0002)) (q (w 0x282005c0031e12 0x25b4038815f0bae 0x8a013c49f0072 0x50467285c509aa) (w 0x127c15681610956 0x18540b28f090a4a 0x72c07980270006 0xc1403880090016))) (q (q (w 0x6c01b84330856 0x4424f896d00ca 0x5c001800f02ca 0xc007815f0026) (w 0xec19c84348007 0x337463f89f7194e 0x112401c80f30052 0x1e9400183e30f2e)) (q (w 0x643c940098032 0x19d41e881f68017 0xb1c4c68b9708ae 0x1e343c587a50f4e) (w 0x3e00080190f2e 0x12c46382b5194d 0x2e3c007898d04b6 0x1041f180010016)))) (q (q (q (w 0x2e00180190012 0xe401489f7194d 0x24020800b01e6 0x329a004c0190006) (w 0x12c46382b51b2a 0x2ecc005c00f04b6 0x26340f687a50b4a 0x6400181250002)) (q (w 0x53c19a8276801f 0x3c008c07d0396 0x24092898d03da 0x2c4c640098032) (w 0xc00085a51766 0x240c381250f4a 0x4944c680110032 0x640048183030e))) (q (q (w 0x1e441f18d2c8013 0x6400487150002 0x197447b85ee8017 0x2c0ff89db1766) (w 0x2438a806518f2 0x400c878d0f4a 0x44c36d8e268013 0x129c2f9852e8017)) (q (w 0x19741d082e50536 0x193411b82390d66 0x2c15d8c2d0ca6 0x297c38a801f0f2e) (w 0x263469b80f703f2 0x1e643c287a50b4a 0x1d8c16280010f22 0x2e00c878b0f1a)))))) (q (q (q (q (q (w 0x115402884570d81 0x7e415d81131c4e 0x2ecc32686b31a6e 0x197433285a5131a) (w 0x49400581ff0f6a 0x243b182c500ca 0x643c6878b0f4a 0x2600c81350002)) (q (w 0xf2002c0010009 0x1441585af084a 0x2a2005c0090862 0x3e1e881310676) (w 0x4cc4ec80431059 0x25a4343800f0ed6 0x44c0ac86190c3a 0x326c40f8801012e))) (q (q (w 0x16ac0858835059e 0x19400280031056 0x33a2007c0090002 0xcc41188d908ba) (w 0x16ac0858835001e 0x1441588250006 0x31c004800100ca 0x22007c0051056)) (q (w 0x264c008c00f083a 0x1cbc6308e308027 0x4c00484ed006a 0x91c46c865d1022) (w 0x16bc41588570eae 0x2c0328001001e 0xf7a00bc011007a 0x7c40fc88af1b7a)))) (q (q (q (w 0x5c3b880530df6 0x4c00180090d06 0x3c2d787571022 0x2c008803d00ca) (w 0x125400380d88017 0x3c00880130016 0x1cf2003c0090006 0x121464f400b884a)) (q (w 0x3ec20886db162e 0xc08580430db2 0xf4400082cf0012 0x8dc11c80d0801f) (w 0x193459a86b30cba 0x25c15b81130ca6 0x1e7c21381f904aa 0x1e643c2800f0966))) (q (q (w 0xb3c032800b0f22 0x16ac08587a7058e 0xc000879d0f2e 0x1c3c6878b0012) (w 0xb1c11b898e801f 0x260c31a8b8a8023 0x1dc35b86ad0cce 0x1e1402d829d0022)) (q (w 0x1e5453c82c70f32 0x16ac08587a7001e 0x1e443c6878b0f2e 0x194005879d0002) (w 0x10740018009000e 0x1e00386770012 0x207c00181031961 0x240038001104a))))) (q (q (q (q (w 0x184c17b86b48017 0x2242b2400f8006 0x18fc2fb86b302b2 0x18b463381bd0466) (w 0x10943a3800f0376 0x326c00588350c26 0x1ec4413881f104a 0x1c03280c90006)) (q (w 0x2e00280010012 0x132c00180e90049 0x3c0178060801f 0x40058065000a) (w 0x1600380090006 0x2e4f88009083a 0x79c2b88a6b0529 0x27b40f58da903ba))) (q (q (w 0x157420e8bdd0176 0x4002800b009e 0xc003800909e6 0x2e02785d2800b) (w 0x1b2c08c400f8006 0x4627983270056 0x7e463381bd0291 0x1e9c163879f0376)) (q (w 0x19d400887628027 0x1e9c3cb8c0508e6 0x39fc009800d083a 0x1c0018065001e) (w 0x143c6878b0012 0x1c5466e8a90801b 0x2c3d382c714be 0x34dc05d806503f2)))) (q (q (w 0x1e2c3c68791001a 0xc0008007000a 0x1601080018012 0x2ec037804103d5) (w 0x1234385849f003a 0x57c04f8015000a 0x180090002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h40 h59 h91 h95 h97 h108
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4050 u93 93) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1048,Z2170,Z3385⟩,⟨⟨Z314,Z4129,Z314,Z314⟩,(R u82 Z1332 82),Z2362,Z3670⟩,⟨(R Z588 u44 44),(R u98 Z1739 98),Z2692,Z3866⟩,⟨Z797,(R u98 Z1948 98),Z2966,Z3959⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4068 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1114 82),(R u108 Z2257 108),Z3467⟩,⟨⟨(R Z401 u104 104),Z4146,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1413,Z2381,Z3738⟩,⟨Z631,Z1789,(R (R Z2752 u119 119) u125 125),Z3904⟩,⟨(R u18 Z887 18),(R u40 Z2016 40),Z3016,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4091,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,(R (R Z2299 u47 47) u61 61),Z3543⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1501,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z694,Z1852,Z2793,Z3921⟩,⟨Z936,Z2071,(R u108 Z3113 108),Z3998⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4113,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1271,Z2335,Z3616⟩,⟨Z512,Z1617,(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨Z778,Z1898,Z2912,Z3939⟩,⟨(R u82 Z1000 82),Z2117,(R (R Z3227 u125 125) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4055 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R (R Z2192 u44 44) u47 47),Z3432⟩,⟨⟨Z318,Z4133,Z318,Z318⟩,(R u91 Z1369 91),Z2367,Z3686⟩,⟨(R u108 Z600 108),Z1746,Z2699,Z3875⟩,⟨Z821,Z1958,Z2992,(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4072 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R u108 Z2262 108),Z3493⟩,⟨⟨(R Z405 u104 104),Z4150,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u91 Z1428 91),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3756⟩,⟨Z637,(R Z1794 u97 97),Z2757,Z3909⟩,⟨(R u82 Z901 82),(R u40 Z2021 40),(R u63 (R u59 Z3024 59) 63),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4099,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1224,Z2311,Z3561⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1506,(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨Z718,Z1874,Z2802,Z3926⟩,⟨Z953,Z2093,Z3197,Z4004⟩⟩,⟨⟨⟨Z275,Z4117,Z275,Z275⟩,(R u18 Z1290 18),Z2339,Z3620⟩,⟨Z525,(R (R Z1631 u31 31) u64 64),Z2654,Z3832⟩,⟨Z782,(R Z1904 u97 97),(R u59 Z2927 59),(R Z3945 u93 93)⟩,⟨(R u82 Z1010 82),(R u34 Z2135 34),Z3319,(R Z4022 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4059 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2211,Z3446⟩,⟨⟨Z330,Z4137,Z330,Z330⟩,(R u91 Z1381 91),Z2371,Z3703⟩,⟨Z612,Z1765,(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨(R u18 (R u1 Z833 1) 18),Z1997,Z2998,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1154 u31 31) u55 55),(R u108 Z2268 108),Z3500⟩,⟨⟨(R u1 Z420 1),Z4154,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1440,Z2525,Z3761⟩,⟨Z653,(R u40 (R u34 Z1800 34) 40),Z2778,Z3913⟩,⟨(R u82 Z907 82),(R u40 Z2028 40),(R u59 (R Z3042 u27 27) 59),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4105,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1232 u87 87) u96 96),(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨Z471,Z1513,(R u59 Z2609 59),Z3806⟩,⟨Z722,Z1881,(R u40 Z2871 40),Z3931⟩,⟨(R u18 Z971 18),Z2102,(R (R Z3201 u61 61) u64 64),Z4008⟩⟩,⟨⟨⟨Z288,Z4121,Z288,Z288⟩,(R u18 Z1303 18),Z2344,Z3639⟩,⟨Z542,(R u34 (R u1 Z1669 1) 34),Z2671,Z3850⟩,⟨Z786,(R u34 Z1911 34),Z2947,Z3950⟩,⟨Z1023,(R u98 Z2151 98),Z3327,(R Z4026 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4063 u93 93),Z88,Z88⟩,(R u82 Z1107 82),(R u108 Z2253 108),Z3462⟩,⟨⟨Z353,Z4141,Z353,Z353⟩,Z1406,Z2377,Z3721⟩,⟨Z622,Z1778,Z2736,Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3007,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,Z1187,(R u108 Z2273 108),Z3536⟩,⟨⟨(R u1 Z426 1),Z4158,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1470 u31 31) u61 61),Z2541,Z3765⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1829 98),Z2783,Z3917⟩,⟨(R u82 Z914 82),Z2064,(R u59 Z3080 59),Z3994⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4109,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1254,Z2330,Z3603⟩,⟨Z497,Z1545,Z2630,Z3814⟩,⟨(R (R Z748 u31 31) u47 47),Z1888,(R (R Z2908 u104 104) u119 119),Z3935⟩,⟨(R u18 Z982 18),(R Z2112 u97 97),Z3223,Z4012⟩⟩,⟨⟨⟨Z300,Z4125,Z300,Z300⟩,(R u82 Z1323 82),Z2357,Z3661⟩,⟨(R u91 Z554 91),(R u34 (R Z1729 u2 2) 34),Z2681,Z3856⟩,⟨Z791,(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨Z1038,(R u108 (R u98 Z2158 98) 108),Z3339,(R Z4030 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4051 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1059,(R u59 Z2184 59),Z3395⟩,⟨⟨Z315,Z4130,Z315,Z315⟩,(R u82 Z1334 82),Z2363,Z3680⟩,⟨(R Z590 u44 44),(R u98 Z1740 98),Z2693,Z3868⟩,⟨Z814,(R u98 Z1949 98),Z2977,Z3960⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4069 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),(R u108 Z2258 108),Z3488⟩,⟨⟨(R Z402 u104 104),Z4147,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1418 u27 27),Z2435,Z3739⟩,⟨Z632,Z1790,Z2753,Z3906⟩,⟨(R u18 Z890 18),(R u40 Z2017 40),Z3017,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4093,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1197,(R (R Z2300 u47 47) u61 61),Z3553⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1502,(R u98 (R u82 Z2577 82) 98),Z3793⟩,⟨Z695,Z1866,Z2794,(R Z3922 u87 87)⟩,⟨(R Z941 u27 27),Z2077,(R u108 Z3117 108),Z3999⟩⟩,⟨⟨⟨Z244,Z4114,Z244,Z244⟩,(R u91 Z1277 91),Z2336,Z3617⟩,⟨Z513,(R (R Z1628 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨Z779,(R Z1900 u97 97),(R u59 Z2916 59),(R Z3940 u79 79)⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),(R Z3229 u128 128),(R (R Z4018 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4056 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R u108 Z2198 108),Z3434⟩,⟨⟨Z319,Z4134,Z319,Z319⟩,(R u95 (R u91 Z1372 91) 95),Z2368,Z3688⟩,⟨(R u108 Z606 108),Z1751,Z2700,Z3877⟩,⟨(R (R Z824 u79 79) u96 96),(R u40 Z1959 40),Z2994,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4073 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1132,(R u108 Z2265 108),Z3495⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,(R u91 Z1429 91),Z2488,Z3758⟩,⟨Z638,(R Z1795 u97 97),Z2762,Z3910⟩,⟨(R u82 Z902 82),(R u40 Z2025 40),(R u63 (R u59 Z3029 59) 63),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4101,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1227,Z2320,Z3582⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1507,Z2594,Z3801⟩,⟨Z719,Z1875,Z2804,Z3928⟩,⟨(R u91 Z963 91),Z2094,(R (R Z3198 u61 61) u64 64),Z4005⟩⟩,⟨⟨⟨Z277,Z4118,Z277,Z277⟩,(R u18 Z1293 18),Z2341,Z3632⟩,⟨Z530,(R u34 (R u1 Z1663 1) 34),Z2664,Z3847⟩,⟨Z783,Z1905,(R u59 Z2928 59),(R Z3946 u96 96)⟩,⟨(R u82 Z1011 82),(R u34 Z2137 34),Z3321,(R Z4023 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4060 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R (R Z2222 u111 111) u123 123),Z3451⟩,⟨⟨Z333,Z4138,Z333,Z333⟩,(R u95 (R u91 Z1384 91) 95),Z2374,Z3706⟩,⟨Z618,Z1769,(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3001,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z139,(R Z4077 u96 96),Z139,Z139⟩,(R (R Z1155 u31 31) u55 55),(R u108 Z2269 108),Z3505⟩,⟨⟨(R u1 Z421 1),Z4155,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1446 u96 96),(R Z2537 u97 97),Z3762⟩,⟨(R (R Z665 u79 79) u93 93),(R u40 (R u34 Z1811 34) 40),Z2779,Z3914⟩,⟨(R u82 Z909 82),(R u40 Z2029 40),Z3071,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4106,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1233 u87 87) u96 96),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z472,Z1515,(R u59 Z2614 59),Z3808⟩,⟨Z723,Z1882,(R (R Z2881 u55 55) u64 64),Z3932⟩,⟨(R u18 Z972 18),Z2103,Z3220,Z4009⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,(R u18 Z1305 18),Z2345,Z3641⟩,⟨(R u91 Z546 91),(R u34 Z1714 34),Z2678,Z3852⟩,⟨Z787,(R u40 (R u34 Z1916 34) 40),Z2948,Z3951⟩,⟨Z1025,(R u98 Z2152 98),Z3328,(R Z4027 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4064 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1108 82),(R u108 Z2254 108),Z3463⟩,⟨⟨Z374,Z4142,Z374,Z374⟩,Z1407,Z2378,Z3724⟩,⟨Z624,Z1779,(R (R Z2747 u119 119) u125 125),(R Z3900 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2010 u111 111) u119 119),Z3010,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z175,Z4083,Z175,Z175⟩,Z1189,(R u108 Z2275 108),Z3538⟩,⟨⟨(R u65 Z434 65),Z4159,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3767⟩,⟨Z671,(R u108 (R u98 Z1839 98) 108),Z2787,Z3918⟩,⟨(R u82 (R Z916 u66 66) 82),Z2065,(R (R Z3097 u44 44) u64 64),Z3995⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4110,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1259 u27 27),Z2331,Z3613⟩,⟨Z498,Z1546,Z2636,Z3816⟩,⟨(R (R Z749 u31 31) u47 47),Z1892,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3936⟩,⟨(R u18 Z985 18),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨Z308,Z4126,Z308,Z308⟩,(R u82 Z1325 82),Z2358,Z3663⟩,⟨(R u91 Z558 91),(R u98 Z1735 98),Z2682,Z3857⟩,⟨Z793,(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨Z1043,(R u98 Z2160 98),Z3341,(R Z4031 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4053 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1070 u87 87) u93 93),(R u59 Z2186 59),Z3424⟩,⟨⟨Z316,Z4131,Z316,Z316⟩,Z1337,Z2364,Z3682⟩,⟨(R u108 Z595 108),(R u98 Z1742 98),Z2696,Z3873⟩,⟨Z816,(R u98 Z1950 98),Z2978,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4070 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),(R u108 Z2259 108),Z3489⟩,⟨⟨(R Z403 u104 104),Z4148,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u91 Z1423 91),(R u40 Z2450 40),Z3741⟩,⟨Z633,Z1791,Z2755,Z3907⟩,⟨(R u18 Z891 18),(R u40 Z2019 40),(R u63 (R u59 Z3019 59) 63),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z194,Z4095,Z194,Z194⟩,Z1200,(R (R Z2302 u47 47) u61 61),Z3555⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1503,(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨Z700,Z1868,Z2795,(R Z3924 u93 93)⟩,⟨(R u91 Z951 91),Z2088,(R (R Z3119 u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4115,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1286 u93 93),Z2337,Z3618⟩,⟨Z517,(R (R Z1629 u31 31) u64 64),Z2647,Z3830⟩,⟨Z780,(R Z1901 u97 97),Z2922,Z3942⟩,⟨(R u82 Z1008 82),(R u34 Z2125 34),Z3317,(R (R Z4019 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4057 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R u108 Z2200 108),Z3439⟩,⟨⟨Z320,Z4135,Z320,Z320⟩,(R u95 (R u91 Z1378 91) 95),Z2369,Z3694⟩,⟨(R u108 Z610 108),Z1753,Z2710,Z3879⟩,⟨(R (R Z826 u79 79) u96 96),(R u40 Z1962 40),Z2995,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4074 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1151 u31 31) u55 55),(R u108 Z2266 108),Z3496⟩,⟨⟨(R u1 Z411 1),Z4152,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1430 91),Z2499,Z3759⟩,⟨Z643,(R Z1796 u97 97),Z2768,Z3911⟩,⟨(R u82 Z903 82),(R u40 Z2026 40),(R u63 (R u59 Z3030 59) 63),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4103,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z455,Z1509,(R u59 Z2603 59),Z3803⟩,⟨Z720,Z1877,Z2805,Z3929⟩,⟨(R Z966 u87 87),Z2096,(R (R Z3199 u61 61) u64 64),Z4006⟩⟩,⟨⟨⟨Z282,Z4119,Z282,Z282⟩,(R u18 Z1297 18),Z2342,Z3633⟩,⟨(R Z536 u27 27),(R u34 (R u1 Z1666 1) 34),Z2665,Z3848⟩,⟨Z784,(R u40 (R u34 Z1906 34) 40),Z2932,Z3947⟩,⟨(R u82 Z1012 82),(R u108 (R u98 Z2145 98) 108),Z3323,(R Z4024 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4061 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),(R u108 Z2250 108),Z3452⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4139,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R (R u91 Z1391 91) u123 123),Z2375,Z3716⟩,⟨Z620,Z1770,(R (R Z2726 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2006 u104 104) u111 111),Z3003,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z146,(R Z4078 u96 96),Z146,Z146⟩,Z1182,(R u108 Z2270 108),Z3517⟩,⟨⟨(R u1 Z423 1),Z4156,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1455,(R Z2538 u97 97),Z3763⟩,⟨(R (R Z667 u79 79) u93 93),(R u108 (R u98 Z1827 98) 108),Z2781,Z3915⟩,⟨(R u82 Z910 82),(R u40 Z2031 40),(R u59 Z3073 59),Z3991⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4107,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z486,Z1516,Z2623,Z3809⟩,⟨Z735,Z1886,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3933⟩,⟨(R u18 Z974 18),Z2106,Z3221,Z4010⟩⟩,⟨⟨⟨Z293,Z4123,Z293,Z293⟩,(R u18 Z1308 18),Z2351,Z3649⟩,⟨Z547,(R u34 Z1715 34),Z2679,Z3854⟩,⟨Z789,(R u40 (R u34 Z1917 34) 40),Z2958,Z3952⟩,⟨Z1032,(R u108 (R u98 Z2154 98) 108),Z3335,(R Z4028 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4065 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),(R u108 Z2255 108),Z3464⟩,⟨⟨Z387,Z4144,Z387,Z387⟩,Z1411,Z2379,Z3733⟩,⟨Z628,Z1780,(R (R Z2748 u119 119) u125 125),(R Z3902 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z2013 40),Z3013,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,Z1190,Z2276,Z3540⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3771⟩,⟨Z681,(R u108 (R u98 Z1840 98) 108),Z2788,(R Z3919 u79 79)⟩,⟨Z917,Z2068,(R u108 Z3111 108),Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4111,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u91 Z1264 91),Z2332,Z3614⟩,⟨(R Z509 u66 66),(R (R Z1547 u93 93) u96 96),(R (R Z2641 u119 119) u123 123),Z3817⟩,⟨(R (R Z750 u31 31) u47 47),Z1893,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3937⟩,⟨(R u82 Z997 82),(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128),Z4014⟩⟩,⟨⟨⟨Z309,Z4127,Z309,Z309⟩,(R u82 Z1328 82),Z2359,Z3665⟩,⟨(R Z560 u79 79),(R u98 Z1736 98),Z2690,Z3860⟩,⟨Z794,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3957⟩,⟨Z1044,(R u98 Z2161 98),Z3378,(R Z4032 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4054 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1076,(R u59 Z2190 59),Z3427⟩,⟨⟨Z317,Z4132,Z317,Z317⟩,(R u95 (R u91 Z1368 91) 95),Z2365,Z3684⟩,⟨(R u108 Z598 108),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3874⟩,⟨Z818,(R Z1955 u104 104),Z2989,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4071 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),(R u108 Z2261 108),Z3491⟩,⟨⟨(R Z404 u104 104),Z4149,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u91 Z1424 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3745⟩,⟨Z634,Z1792,Z2756,Z3908⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 Z2020 40),(R u63 (R u59 Z3023 59) 63),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4097,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1202,Z2307,Z3560⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1504,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨Z711,Z1872,Z2799,(R Z3925 u96 96)⟩,⟨(R u91 Z952 91),Z2091,Z3177,Z4003⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4116,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1288,Z2338,Z3619⟩,⟨Z519,(R (R Z1630 u31 31) u64 64),Z2652,Z3831⟩,⟨Z781,(R Z1903 u97 97),(R u59 Z2926 59),(R Z3943 u87 87)⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),Z3318,(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),(R u108 Z2205 108),Z3445⟩,⟨⟨Z322,Z4136,Z322,Z322⟩,(R u95 (R u91 Z1379 91) 95),Z2370,Z3697⟩,⟨(R u108 Z611 108),Z1764,(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z1984 u47 47) u55 55),Z2997,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4075 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1153 u31 31) u55 55),(R u108 Z2267 108),Z3498⟩,⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1436,Z2512,Z3760⟩,⟨Z651,Z1799,Z2776,Z3912⟩,⟨(R u82 Z906 82),(R u40 Z2027 40),(R u63 (R u59 Z3035 59) 63),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4104,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1230 u87 87) u96 96),(R Z2324 u111 111),Z3591⟩,⟨Z460,Z1510,(R u59 Z2608 59),Z3805⟩,⟨Z721,Z1880,Z2859,Z3930⟩,⟨Z970,Z2100,(R (R Z3200 u61 61) u64 64),Z4007⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,(R u18 Z1299 18),Z2343,Z3635⟩,⟨(R u91 Z541 91),(R u34 (R u1 Z1668 1) 34),Z2670,Z3849⟩,⟨Z785,(R u34 Z1910 34),Z2946,Z3949⟩,⟨Z1021,(R u98 Z2148 98),Z3325,(R Z4025 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4062 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),(R u108 Z2252 108),Z3460⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4140,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,Z1394,Z2376,Z3719⟩,⟨Z621,Z1777,Z2732,Z3898⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3004,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z161,Z4079,Z161,Z161⟩,Z1184,(R u108 Z2271 108),Z3521⟩,⟨⟨(R u1 Z424 1),Z4157,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1469 u31 31) u61 61),(R Z2539 u97 97),Z3764⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1828 98),Z2782,Z3916⟩,⟨(R u82 Z912 82),(R u40 Z2033 40),(R u59 Z3075 59),Z3993⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4108,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1242,Z2329,Z3602⟩,⟨Z491,Z1525,Z2624,Z3813⟩,⟨(R (R Z747 u31 31) u47 47),Z1887,(R (R Z2907 u119 119) u128 128),Z3934⟩,⟨(R u18 Z981 18),Z2109,Z3222,Z4011⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1319 82),Z2356,Z3651⟩,⟨(R u91 Z548 91),(R u34 Z1716 34),Z2680,Z3855⟩,⟨Z790,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3954⟩,⟨Z1037,(R u108 (R u98 Z2157 98) 108),Z3337,(R Z4029 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4067 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),(R u108 Z2256 108),Z3465⟩,⟨⟨Z400,Z4145,Z400,Z400⟩,Z1412,Z2380,Z3735⟩,⟨Z630,Z1782,(R (R Z2750 u119 119) u125 125),(R Z3903 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 Z2014 40),Z3015,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,Z1191,(R (R Z2297 u47 47) u61 61),Z3542⟩,⟨⟨(R u65 Z441 65),Z4161,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1500,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z692,(R u98 Z1841 98),Z2789,Z3920⟩,⟨Z924,Z2070,Z3112,Z3997⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4112,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z1265 91),Z2333,Z3615⟩,⟨(R Z511 u66 66),(R (R Z1548 u93 93) u96 96),(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨Z777,Z1894,(R (R Z2911 u104 104) u128 128),Z3938⟩,⟨(R u82 Z999 82),(R Z2116 u97 97),(R (R Z3226 u125 125) u128 128),Z4015⟩⟩,⟨⟨⟨Z310,Z4128,Z310,Z310⟩,(R u82 Z1329 82),Z2361,Z3668⟩,⟨Z565,(R u98 Z1737 98),Z2691,Z3861⟩,⟨Z796,(R u98 Z1938 98),Z2965,Z3958⟩,⟨Z1046,(R u98 Z2163 98),Z3384,(R Z4033 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
