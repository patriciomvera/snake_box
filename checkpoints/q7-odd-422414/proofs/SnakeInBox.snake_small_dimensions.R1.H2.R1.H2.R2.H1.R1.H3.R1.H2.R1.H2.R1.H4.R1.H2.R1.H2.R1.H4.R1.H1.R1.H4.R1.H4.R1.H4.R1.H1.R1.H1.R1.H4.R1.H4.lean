import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155659) (lf 62126769446959) (lf 120960977551514) (lf 3457387)) (node (lf 1237015) (lf 12416639157) (lf 1925227) (lf 100066027552796)) (node (lf 88521357615255) (lf 5973286983) (lf 15638143161) (lf 15369420854)) (node (lf 7046766631) (lf 63228026216531) (lf 3211577) (lf 1876080))) (node (node (lf 1812062219) (lf 92487031301390908245950482) (lf 121510666338460) (lf 3211639)) (node (lf 118209782210711) (lf 103366643761306) (lf 68726792478765) (lf 100066161770526)) (node (lf 35736342732825) (lf 7181279307) (lf 3514795) (lf 133053390143546)) (node (lf 32438747488267) (lf 7852433429) (lf 3195205) (lf 32438747488267))) (node (node (lf 2080497675) (lf 4094074901) (lf 128658297356515) (lf 95667175669776)) (node (lf 32437673615371) (lf 103915929829532) (lf 64329148424243) (lf 12482723875)) (node (lf 352291) (lf 14832738507) (lf 3391773) (lf 15704342595)) (node (lf 4094009387) (lf 12617969311018801217558) (lf 3490127) (lf 4094009387))) (node (node (lf 7674638256168252850316) (lf 101717107957927) (lf 6912794663) (lf 95667712540696)) (node (lf 51131384569877) (lf 1679561) (lf 942183) (lf 119858445107246)) (node (lf 30239724216359) (lf 1712209) (lf 3309863) (lf 126458467762266)) (node (lf 26941189349391) (lf 14564384969) (lf 3375457) (lf 26941189349391)))) (node (node (node (lf 1368201) (lf 35737416572945) (lf 53332555817037) (lf 3342701)) (node (lf 47832447000599) (lf 12416622745) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 87971601760398) (lf 7047094345) (lf 1711436585663037500) (lf 133053121708086)) (node (lf 7046897705) (lf 120410953392339) (lf 3506491) (lf 1876092))) (node (node (lf 5033385995) (lf 133603213615283) (lf 53332555735073) (lf 3187075)) (node (lf 84626873552489231146975240) (lf 35738222026797) (lf 130307900154029) (lf 117658348077086)) (node (lf 53330676293661) (lf 99740291233316286277107722) (lf 3457297) (lf 14630469696)) (node (lf 90067113590792198824411146) (lf 14295916693) (lf 3342661) (lf 90067113590792198824411146))) (node (node (lf 96217938927759) (lf 12685058227) (lf 860261) (lf 9664225296)) (node (lf 50031738707979) (lf 1441187618913452080) (lf 134706483716307) (lf 14630469667)) (node (lf 434211) (lf 15906513101) (lf 3440927) (lf 119861129461846)) (node (lf 7315365933) (lf 118761685926038) (lf 3342675) (lf 7315365933))) (node (node (lf 1812127763) (lf 101167352135830) (lf 127008828350631) (lf 10201096216)) (node (lf 86322065875085) (lf 1876173) (lf 843831) (lf 126455514972206)) (node (lf 11745435815) (lf 7583965257) (lf 3244331) (lf 14630748250)) (node (lf 1360113478899384334) (lf 1794139) (lf 3514795) (lf 1360113478899384334)))) (node (node (node (lf 1630351) (lf 97318524493969) (lf 68725718605853) (lf 3457393)) (node (lf 10671562903) (lf 1414163272303001626) (lf 129758144512202) (lf 15369207836)) (node (lf 35736342749213) (lf 15638012103) (lf 3187075) (lf 117660227125306)) (node (lf 11342766217) (lf 119861130461395) (lf 3375425) (lf 15436054630))) (node (node (lf 9887797121271134789642) (lf 133053390684339) (lf 1585320401054597152) (lf 3416479)) (node (lf 7969714099905612644488) (lf 68723570860077) (lf 62129454063665) (lf 15369224222)) (node (lf 53330676293649) (lf 15705260235) (lf 3178773) (lf 15704342592)) (node (lf 129204361732267) (lf 14832803989) (lf 3162443) (lf 129204361732267))) (node (node (lf 82209907429036952849072140) (lf 1499191) (lf 1908965) (lf 15369109520)) (node (lf 120409073885339) (lf 581699) (lf 134156727763122) (lf 917539)) (node (lf 1417385) (lf 15906480269) (lf 3178789) (lf 126458199326806)) (node (lf 11611234445) (lf 53332287348821) (lf 3277145) (lf 11611234445))) (node (node (lf 5570256915) (lf 1515577) (lf 127558852591782) (lf 126454038577176)) (node (lf 8117414157133615939724) (lf 6912811079) (lf 2007257) (lf 11677958190)) (node (lf 15503532199) (lf 62128917192781) (lf 3408175) (lf 15704342624)) (node (lf 96768768688294) (lf 1558296054712647706) (lf 3309923) (lf 96768768688294)))) (node (node (node (lf 891803995751956616) (lf 63225878454323) (lf 105180088500219139439820828) (lf 3277173)) (node (lf 14429659287) (lf 103916399583387) (lf 129207784521898) (lf 133051376877596)) (node (lf 53328528793625) (lf 15638012041) (lf 3293443) (lf 15369453626)) (node (lf 15637881001) (lf 5704933397) (lf 3506497) (lf 16241279088))) (node (node (lf 112161729937549) (lf 7852171315) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 50029859676187) (lf 68723839311901) (lf 1657386792259289136) (lf 133051511095326)) (node (lf 88521223381137) (lf 6241787981) (lf 3424537) (lf 14362001475)) (node (lf 128654538801323) (lf 5973401623) (lf 3342667) (lf 128654538801323))) (node (node (lf 114910844690577) (lf 3691405351) (lf 7047274595) (lf 133050571571216)) (node (lf 119859250954395) (lf 598083) (lf 13724904574675183108148) (lf 102266258800686)) (node (lf 1876141) (lf 183623811153990) (lf 3309861) (lf 14362312790)) (node (lf 12684992653) (lf 53332287234073) (lf 3490139) (lf 12684992653))) (node (node (lf 10182981059645284720658) (lf 35737953542169) (lf 13282128667113555558440) (lf 10201563160)) (node (lf 17044242358287) (lf 14430052551) (lf 16443449529) (lf 117659958689846)) (node (lf 15503646887) (lf 14027391120) (lf 3162419) (lf 15435874405)) (node (lf 1450033) (lf 121510733373595) (lf 3309929) (lf 1450033))))) (node (node (node (node (lf 1161964990027153418) (lf 62125695688721) (lf 120410617757850) (lf 3506539)) (node (lf 17044108140563) (lf 101717107875993) (lf 59930564976683) (lf 102265050841116)) (node (lf 720663361889681550) (lf 7047028807) (lf 134155989614776) (lf 126456051843126)) (node (lf 3825606697) (lf 50033618214931) (lf 3359035) (lf 16241279077))) (node (node (lf 2885804043) (lf 92487031319405306755432466) (lf 121510666272924) (lf 3252619)) (node (lf 14429905047) (lf 102816283967642) (lf 68727060930637) (lf 102265185058846)) (node (lf 53328528777241) (lf 7181393995) (lf 3547567) (lf 12483264570)) (node (lf 58827831894059) (lf 14564368595) (lf 3227973) (lf 58827831894059))) (node (node (lf 3154370575) (lf 7852236853) (lf 133056343867619) (lf 100065222246416)) (node (lf 50029859659787) (lf 35738222010417) (lf 7718330451) (lf 524323)) (node (lf 417827) (lf 15906480331) (lf 3522845) (lf 917571)) (node (lf 4094042157) (lf 119311441748167) (lf 3539279) (lf 4094042157))) (node (node (lf 7674638256168252850312) (lf 101717107957911) (lf 128108608643271) (lf 100065759117336)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 942167) (lf 11677728814)) (node (lf 56628540203047) (lf 6510223437) (lf 3326247) (lf 128657491050586)) (node (lf 26941189316623) (lf 119311441666201) (lf 3408225) (lf 26941189316623)))) (node (node (node (lf 1630345) (lf 62126769446953) (lf 68725987057755) (lf 3285391)) (node (lf 47830836371475) (lf 1531963) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 87421510402190) (lf 7047159881) (lf 1711436585662906428) (lf 12214829110)) (node (lf 7046766601) (lf 133605092925651) (lf 3522875) (lf 128658296356966))) (node (node (lf 5033517067) (lf 133603213631667) (lf 1585320401323098192) (lf 3219847)) (node (lf 84628054144109948558278664) (lf 35738222026781) (lf 130307833233580) (lf 119857371365406)) (node (lf 35736342700049) (lf 129207314784459) (lf 3490065) (lf 786496)) (node (lf 90068884478223274941366282) (lf 14832836821) (lf 3162439) (lf 90068884478223274941366282))) (node (node (lf 11745353871) (lf 16443154611) (lf 893029) (lf 117657408552976)) (node (lf 85231410240267290920763402) (lf 1441187618913452064) (lf 133605898215603) (lf 786467)) (node (lf 368681) (lf 14027432077) (lf 3473695) (lf 14362083414)) (node (lf 7315234829) (lf 118761685827734) (lf 3359063) (lf 7315234829))) (node (node (lf 3422740499) (lf 828762948696850582) (lf 127558852821190) (lf 117657945423896)) (node (lf 121506572230805) (lf 125358554317000) (lf 712759) (lf 128654538260526)) (node (lf 127005338443943) (lf 7584096337) (lf 3309867) (lf 827488)) (node (lf 1360112928808026126) (lf 50033349713947) (lf 3539297) (lf 1360112928808026126)))) (node (node (node (lf 1368215) (lf 97318323159184) (lf 68725987057749) (lf 3482023)) (node (lf 100615985504407) (lf 1414163272302936090) (lf 129758144512170) (lf 126454307012636)) (node (lf 53328528793629) (lf 13490512009) (lf 3195139) (lf 119859250413626)) (node (lf 15637749927) (lf 133055538430163) (lf 3408193) (lf 15704391786))) (node (node (lf 95118293082253) (lf 1482805) (lf 12986944727638820388896) (lf 3473789)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 1657386792527921232) (lf 126454441230366)) (node (lf 88521357631641) (lf 1679437) (lf 3277077) (lf 917568)) (node (lf 129205167038635) (lf 1761367) (lf 3195211) (lf 129205167038635))) (node (node (lf 82209907429036952849072136) (lf 3825655859) (lf 1941733) (lf 126453501706256)) (node (lf 120409073901723) (lf 614467) (lf 133605831098546) (lf 16241279011)) (node (lf 1482921) (lf 8707854109071898132620) (lf 3195173) (lf 128657222615126)) (node (lf 15906218155) (lf 53332287348809) (lf 3359067) (lf 15906218155))) (node (node (lf 5570453523) (lf 35737953558581) (lf 127008761233574) (lf 128653061865496)) (node (lf 8117414155484147122316) (lf 6912925767) (lf 2007225) (lf 102266795671606)) (node (lf 12282355879) (lf 62128917192777) (lf 3457327) (lf 917600)) (node (lf 96768768688270) (lf 1558296054712582170) (lf 3342691) (lf 96768768688270)))) (node (node (node (lf 40133852274697) (lf 32439284424723) (lf 121510733455517) (lf 3309941)) (node (lf 118209782161559) (lf 102816351084699) (lf 1941613) (lf 10469998620)) (node (lf 35736342749201) (lf 8560262142083443769480) (lf 3326211) (lf 126456320278586)) (node (lf 1400875) (lf 7852466261) (lf 3522881) (lf 1015920))) (node (node (lf 1171471) (lf 4094107701) (lf 106994141352965631956762658) (lf 83572547584016)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 1990771) (lf 10604216350)) (node (lf 88521290514584) (lf 5436448781) (lf 3522841) (lf 14630469699)) (node (lf 128655344107691) (lf 5839151175) (lf 3359055) (lf 128655344107691))) (node (node (lf 6493974569610265067656) (lf 3691405335) (lf 7047274567) (lf 9664692240)) (node (lf 119859250970779) (lf 630857) (lf 16443662549) (lf 11677466670)) (node (lf 1876149) (lf 183623811153934) (lf 3326245) (lf 14630518874)) (node (lf 15906349229) (lf 12691760790363645214744) (lf 3539291) (lf 15906349229))) (node (node (lf 10182981059645553156114) (lf 35737953443865) (lf 15638257865) (lf 86871887822876)) (node (lf 1288047087694594070) (lf 15503794375) (lf 1908953) (lf 119858981978166)) (node (lf 1384489) (lf 1728595) (lf 3309875) (lf 15436914790)) (node (lf 35737416622125) (lf 120410684874907) (lf 3342697) (lf 35737416622125))))) (node (node (node (node (lf 1171593) (lf 35737416605713) (lf 1810525) (lf 3539307)) (node (lf 30238650343447) (lf 12416639145) (lf 1630362445917470794) (lf 10469507100)) (node (lf 87971601793174) (lf 4899528713) (lf 68726792364093) (lf 128655075131446)) (node (lf 3288670217) (lf 63228026183699) (lf 3391803) (lf 16242221170))) (node (node (lf 5033287691) (lf 102816619602099) (lf 121510263619740) (lf 3342711)) (node (lf 1253401) (lf 1548349) (lf 68727060930605) (lf 10603724830)) (node (lf 35736342732817) (lf 6107521035) (lf 3383707) (lf 548928)) (node (lf 58827026554891) (lf 14832804051) (lf 3260741) (lf 58827026554891))) (node (node (lf 10671497359) (lf 7852171285) (lf 133056612303075) (lf 102264245534736)) (node (lf 50031738740763) (lf 35738221944865) (lf 7718330419) (lf 548899)) (node (lf 811043) (lf 13758980237) (lf 3359007) (lf 16241279043)) (node (lf 3288702989) (lf 119311441748119) (lf 3162451) (lf 3288702989))) (node (node (lf 7674638256168252833928) (lf 101717107859607) (lf 128108608643239) (lf 102264782405656)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 942135) (lf 11677769774)) (node (lf 10847144912192706764834) (lf 7583965261) (lf 3162411) (lf 14630649946)) (node (lf 1360113478899417126) (lf 14564384921) (lf 3473761) (lf 1360113478899417126)))) (node (node (node (lf 1237135) (lf 62126769446929) (lf 53332555816989) (lf 3375473)) (node (lf 47832447049751) (lf 33539064422427) (lf 130307900334251) (lf 10469769244)) (node (lf 1318945) (lf 7047028745) (lf 1711436585126035516) (lf 12482773050)) (node (lf 11879653543) (lf 133605361361107) (lf 3326269) (lf 15435956326))) (node (node (lf 15944059559947) (lf 102266796671155) (lf 1585320401323098144) (lf 3375485)) (node (lf 84628054252200188107210772) (lf 68723839311931) (lf 130307430383788) (lf 10603986974)) (node (lf 53328528744465) (lf 14631403723) (lf 3522833) (lf 1876032)) (node (lf 90068884532266470469812234) (lf 16443449557) (lf 3211591) (lf 90068884532266470469812234))) (node (node (lf 1187857) (lf 12685090997) (lf 958565) (lf 119856431841296)) (node (lf 102815008792731) (lf 1441187618913386528) (lf 134156727894226) (lf 15435874339)) (node (lf 434217) (lf 15906611405) (lf 3490079) (lf 14362124374)) (node (lf 11879686315) (lf 118211594469526) (lf 3178841) (lf 11879686315))) (node (node (lf 5570224147) (lf 101167352037526) (lf 127558852821158) (lf 119856968712216)) (node (lf 121508719763613) (lf 1630279) (lf 1684408939645157430) (lf 11677859886)) (node (lf 12282306727) (lf 6510223377) (lf 3326251) (lf 1876064)) (node (lf 97318524510351) (lf 1558296054712647754) (lf 3162467) (lf 97318524510351)))) (node (node (node (lf 1630359) (lf 1466419) (lf 68725987057741) (lf 3506545)) (node (lf 118208171548823) (lf 1414162721943142426) (lf 129758144315562) (lf 128653330300956)) (node (lf 18144022437905) (lf 14564335817) (lf 3227907) (lf 12483035194)) (node (lf 12416589993) (lf 5973385299) (lf 3440961) (lf 133056611369066))) (node (node (lf 112710479126669) (lf 3825639475) (lf 1859683) (lf 3506557)) (node (lf 1269787) (lf 68723839311925) (lf 1657386792527921200) (lf 128653464518686)) (node (lf 88521357631633) (lf 6241755211) (lf 3326229) (lf 16241279040)) (node (lf 129205167055019) (lf 5973401683) (lf 3244363) (lf 129205167055019))) (node (node (lf 82209907429036952849055752) (lf 3825655847) (lf 2007269) (lf 128652524994576)) (node (lf 102265185861787) (lf 680003) (lf 2007157) (lf 1015843)) (node (lf 1876137) (lf 5436432399) (lf 3227941) (lf 14362214486)) (node (lf 12685025453) (lf 53332287348761) (lf 3391835) (lf 12685025453))) (node (node (lf 82814444134824463330082835) (lf 35737953558569) (lf 1908841) (lf 10201464856)) (node (lf 1302559) (lf 12027736550504451858498) (lf 16443580633) (lf 12214337590)) (node (lf 127005875364007) (lf 62128917192721) (lf 3506479) (lf 16241279072)) (node (lf 96768768655502) (lf 1558295504352788506) (lf 3178857) (lf 96768768655502)))) (node (node (node (lf 10268844169) (lf 63225878470707) (lf 121510733389981) (lf 3342709)) (node (lf 12282224791) (lf 103366643826858) (lf 68727060930667) (lf 10603487262)) (node (lf 53328528793617) (lf 1663051) (lf 3350935) (lf 128655343566906)) (node (lf 58827026571307) (lf 5973385237) (lf 3547567) (lf 16241361010))) (node (node (lf 2080514063) (lf 3825639445) (lf 106994141370980030466244642) (lf 85771570872336)) (node (lf 32437673615379) (lf 103916399665309) (lf 7852679267) (lf 11677319203)) (node (lf 88521156264080) (lf 7315628109) (lf 3244315) (lf 786499)) (node (lf 1417261) (lf 5839151127) (lf 3408207) (lf 1417261))) (node (node (lf 7674566190327676371080) (lf 3691307031) (lf 7047274535) (lf 85772107743256)) (node (lf 1286173) (lf 696393) (lf 16443662517) (lf 11677491246)) (node (lf 125356406571176) (lf 183623811121166) (lf 3162407) (lf 14630559834)) (node (lf 15906218125) (lf 14564384981) (lf 3244381) (lf 15906218125))) (node (node (lf 99516339658901) (lf 11511025036863824265240) (lf 15638257833) (lf 10469269532)) (node (lf 1288047087694594062) (lf 15503909063) (lf 1908921) (lf 12214599734)) (node (lf 3288670247) (lf 50033618231379) (lf 3359031) (lf 15705350250)) (node (lf 35737416622121) (lf 120960977617098) (lf 3359083) (lf 35737416622121))))) (node (node (node (node (lf 1237129) (lf 62126769446957) (lf 53332555817045) (lf 3244397)) (node (lf 47830836387863) (lf 12416639129) (lf 1630362445917470762) (lf 10469531676)) (node (lf 87971601793166) (lf 5973352521) (lf 1711436585663037532) (lf 12214730806)) (node (lf 7046832169) (lf 102158438002440724053245970) (lf 3473723) (lf 1015909))) (node (node (lf 2885902347) (lf 133602945179827) (lf 53332555800657) (lf 3449251)) (node (lf 48932092846103) (lf 35738222026805) (lf 110016824868412175078228012) (lf 10603749406)) (node (lf 53328528777233) (lf 7181262859) (lf 3195149) (lf 14362001472)) (node (lf 58827831861259) (lf 16443416787) (lf 3293509) (lf 58827831861259))) (node (node (lf 11745239183) (lf 12416622771) (lf 827491) (lf 9664200720)) (node (lf 50031738707987) (lf 35737953509409) (lf 7718199347) (lf 14362001443)) (node (lf 368675) (lf 14832771277) (lf 3408159) (lf 1015875)) (node (lf 7315267629) (lf 118761685926086) (lf 3277139) (lf 7315267629))) (node (node (lf 1812111379) (lf 101167352135846) (lf 128108608413863) (lf 10201071640)) (node (lf 121506840682651) (lf 1745101) (lf 843863) (lf 15369355310)) (node (lf 100617059377319) (lf 6510223433) (lf 3195179) (lf 133055537627226)) (node (lf 1360113478899417102) (lf 977398781112287384) (lf 3490145) (lf 1360113478899417102)))) (node (node (node (lf 1368207) (lf 97318524526737) (lf 68725718605909) (lf 3408241)) (node (lf 10256777044238889312274) (lf 1414163272303001642) (lf 129207851638955) (lf 10469810204)) (node (lf 18144022470681) (lf 14564270279) (lf 3162371) (lf 12482797626)) (node (lf 12416524455) (lf 133605361377491) (lf 3350935) (lf 133056342933606))) (node (node (lf 24740957921293) (lf 133053122248883) (lf 1585320401323032608) (lf 3391869)) (node (lf 84628054252200188107210760) (lf 68723570860085) (lf 62129722499121) (lf 10604027934)) (node (lf 53330676293657) (lf 15705145547) (lf 3424531) (lf 15435874368)) (node (lf 102816082665643) (lf 16443482325) (lf 3342663) (lf 102816082665643))) (node (node (lf 26940249612303) (lf 9002857885867424759956) (lf 1876195) (lf 9664462864)) (node (lf 120407194837147) (lf 1441187618644951072) (lf 134156727894194) (lf 15704342563)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 3522847) (lf 15369683030)) (node (lf 12684992683) (lf 1777753) (lf 3211609) (lf 12684992683))) (node (node (lf 3422773267) (lf 100617260679318) (lf 1044962122311188646) (lf 10201333784)) (node (lf 6936696433977169445004) (lf 5839069255) (lf 2007273) (lf 133052584837166)) (node (lf 127005875314855) (lf 7583965201) (lf 3359023) (lf 15435874400)) (node (lf 792729753094504590) (lf 12765561280206010400794) (lf 3195235) (lf 792729753094504590)))) (node (node (node (lf 1630375) (lf 32439284441139) (lf 68725987057693) (lf 3539313)) (node (lf 12282175639) (lf 103916399648939) (lf 1062978719843958954) (lf 10469900316)) (node (lf 35736342749209) (lf 15638143177) (lf 3260675) (lf 12483076154)) (node (lf 15637815465) (lf 7852433491) (lf 3473729) (lf 15704490090))) (node (node (lf 94568470151309) (lf 4094074931) (lf 63229100089443) (lf 3539325)) (node (lf 32437673631771) (lf 68723839311917) (lf 1657386792527724592) (lf 10604118046)) (node (lf 88521357598865) (lf 7315497035) (lf 3162391) (lf 1015872)) (node (lf 102266259734699) (lf 5973401671) (lf 3293515) (lf 102266259734699))) (node (node (lf 97317584773257) (lf 3825655831) (lf 1892455) (lf 9664593936)) (node (lf 119857371906203) (lf 811075) (lf 68727329415221) (lf 100067235512366)) (node (lf 1482925) (lf 5033746447) (lf 3260709) (lf 133055269191766)) (node (lf 15906250925) (lf 53332287332377) (lf 3473755) (lf 15906250925))) (node (node (lf 29138736029715) (lf 35737953558553) (lf 62129454243913) (lf 133051108442136)) (node (lf 18144022454287) (lf 127008023060679) (lf 16443580601) (lf 12214362166)) (node (lf 15503581351) (lf 14027423888) (lf 3522863) (lf 1015904)) (node (lf 96218677297294) (lf 121510733439131) (lf 3211625) (lf 96218677297294)))) (node (node (node (lf 5033271307) (lf 63225878437907) (lf 121510666338508) (lf 3162487)) (node (lf 14429708439) (lf 103366643826842) (lf 68726792478797) (lf 95668115193886)) (node (lf 53330676293663) (lf 6107537483) (lf 3482023) (lf 12483166266)) (node (lf 58827831877675) (lf 7852499029) (lf 3178821) (lf 58827831877675))) (node (node (lf 3154255887) (lf 7852204085) (lf 133606435250403) (lf 86871082516496)) (node (lf 50029859659795) (lf 103916399599773) (lf 7852679251) (lf 12214255651)) (node (lf 319523) (lf 14027432139) (lf 3375389) (lf 15435874371)) (node (lf 3288703019) (lf 5839052823) (lf 3457359) (lf 3288703019))) (node (node (lf 7674638247921714299016) (lf 11437233557518980268054) (lf 6913024071) (lf 86871619387416)) (node (lf 51129237069837) (lf 11953940565911115726914) (lf 1103514964915290292) (lf 117659421818926)) (node (lf 1368103) (lf 183623408467982) (lf 3211559) (lf 15369715802)) (node (lf 1433647) (lf 119311441764505) (lf 3318163) (lf 1433647))) (node (node (lf 116560313385109) (lf 101717107974297) (lf 1049465172316979368) (lf 95667980976156)) (node (lf 1288047087694561294) (lf 1646665) (lf 1777849) (lf 12214640694)) (node (lf 3825541159) (lf 63228026200147) (lf 3522871) (lf 917605)) (node (lf 35737416622097) (lf 120960977617050) (lf 3391851) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a3cfc38f078d 0x83436d47a18896 0x80432347a38406 0xd623d1c7a30c82) (w 0xc5417547a586d6 0x1e9e31c8544862b 0x1eae07d87a98b22 0x3ea3d6c6390b21)) (q (w 0x148c2cd47af818a 0xb3c29085988b37 0x31438a47b18a9a 0x1ed621f846a8f67) (w 0x15ba1f1c3e305d5 0x47c21847b78c72 0x1eee3d385e08f73 0x18e42c147bd81fe))) (q (q (w 0x15be3d6856e8b07 0x18323dfc27104d1 0x148c2a747c18c72 0x168c31186068a9f) (w 0x14aa253c2df094e 0x6d40fb452b8bd2 0x1f0e0cd82a08c0f 0x9b23e2c22b04d1)) (q (w 0x1edc30647c782e6 0x1f2e10082ce8f93 0x1f363b2840d0d2d 0x1f3e2b986130a95) (w 0x9a23e8c2ab0d2d 0x57c13747d38102 0xdd409684308fab 0x1f6604c83ca8faf)))) (q (q (q (w 0x47c3edc0c501f9 0x1f7e0d181e68fbb 0x1f8608f811b0c9d 0x15e23f1c17708e1) (w 0x53c11085510c52 0x1f96050810a8af3 0xe2c1e483ad0999 0x1f9e15682c8875b)) (q (w 0x3fa3f4c7cf01f9 0x8b23f5c119010a 0x160c2c847ed848e 0x177431185a28fdf) (w 0x11b220cc41905be 0x1ea407f45dd82ea 0x18c42f147f1859a 0x25408247f38c5e))) (q (q (w 0x1fde2f485e68feb 0x1fee21787f98b32 0x17022dfc6130b7d 0x1ff62ba85c18bd2) (w 0x10ba3ffc1e906ba 0x18c42c948018f76 0x18e42e948038c5e 0x1622403c5e1100b)) (q (w 0x18c42c248098a42 0x1762406c5471017 0x201431648099012 0x20462f1842e901f) (w 0x156c16f851d0b51 0xf7e1ef83e29027 0x15ca1f1c7f90599 0x165c0f485738a3e))))) (q (q (q (q (w 0x15f631c857c902b 0x172a40bc2150521 0x1f042a245cb8c72 0x12e429186168a8b) (w 0x1c9c27586f49033 0x1a8427586a89037 0x207e2918576903b 0x9ba410c4eb0e15)) (q (w 0x172c2f0482382ea 0x2096318862e8b97 0x154a2a6c5210a99 0x16060a785810c56) (w 0xb7a413c74f02b9 0x1e240ae48298b3e 0x53c28e855a8f13 0xb7c11e85a90a3b))) (q (q (w 0x156e22a84ce847b 0x1edc2f0482b889e 0x20be0da8494905b 0x20c639384e30e69) (w 0x1d2c419c4eb0df9 0x166429085e7085e 0x124a290c81b059a 0x20541664835887e)) (q (w 0x20e60ba81f4906f 0x178441dc6390b75 0x175241fc35d107b 0x16fc2a548418c62) (w 0x211607f835d1087 0x7da423c17508e1 0xaac34d484982ea 0xaac349484b855a)))) (q (q (q (w 0xaac390484d8e36 0xae4378484f8d32 0x1ec407f48518cfe 0x9f62c0827c90a7) (w 0x160634680b90eb5 0x21560f487cf01fd 0x215e27384e10ead 0x12e442cc51f0c21)) (q (w 0x1ddc208875a90b7 0x18e42fe485d8d1a 0x21860ff82ce90bf 0x17f2431c815059d) (w 0x4cc08248658f82 0x1eb42fe4867812a 0x91c126829e90d3 0x21b62c882ca90d7))) (q (q (w 0x21be16587ef0521 0x1544438c6290a1d 0x694439c14f0006 0x1143264875833a) (w 0x15bc166487781a6 0x143c001487983ce 0x17f4244450f8a22 0x17f6412860e8a23)) (q (w 0x6ea288c5250a21 0x18c42b841bb839a 0x1fbc14945858b0a 0x21f606983fe90f7) (w 0x110a291c5230b15 0x160c3164443889e 0x66c24d84928b17 0x1f042dd487f8a12)))))) (q (q (q (q (q (w 0x165a440c4b90f83 0x66c0fb451f8a3e 0x147e28f86109107 0x7ca308c6130c01) (w 0x7ca442c1cf03aa 0x8741484887831a 0x17fe31885fe843b 0x17123e4c7c903cd)) (q (w 0x16c22e2c59f0c52 0x7fc32b45b18c52 0x22260ef82010dda 0x100a445c49d0a19) (w 0x127425b488d871e 0x22461598684911f 0x4c449c0170799 0x225e1d582ea912b))) (q (q (w 0xbaa44cc1570425 0x1f2425b489b874a 0x15de40c8576913b 0x1496292862d0a19) (w 0xb7c00188710b3d 0x85c10d88729033 0x21c6115826e8437 0x53a44fc22b0545)) (q (w 0x148c14848139026 0x1b5c13b86609143 0x110622784409147 0x108a1f1c3e30859) (w 0x10c2210c42105ce 0x17a430a442386ea 0x229e1c783c8914b 0x13321efc3df0fb1)))) (q (q (q (w 0xe341ff87d9875e 0xf3418783c89153 0xd1c1a7805e9157 0x100c1a083fe915b) (w 0x22c604380fa915f 0x151a459c22b09a5 0xc9440c48b58c62 0x203414948b7863e)) (q (w 0x22ee19783fc9173 0x174a45ec2b90595 0x10aa292c3ed0a4a 0x22fe1b5835b107a) (w 0x10b2460c49d0909 0xab438548c38772 0x22d42ea48c58dea 0x3141f987af0bab))) (q (q (w 0xe0c1be8818916b 0x180430985d6918f 0x1806191848b07da 0x3f4464c7bb0861) (w 0x233605b80fa9197 0x233e17583890659 0x16032800500c1 0x7da468c40b07e5)) (q (w 0x201c2164887910e 0x4dc08448d387e2 0x229645285e691ab 0xf6a46bc22b099d) (w 0x18c42c982cb04f2 0x53c15a850d0c5e 0x177c31585590b9e 0x236616f85a70b42))))) (q (q (q (q (w 0x41a46dc36b096d 0xdac21748dd819e 0x23861c786e091bf 0x10c4471c83d06b1) (w 0x239e46480fa91cb 0x1b5a474c36b0965 0x139c36f48eb89d2 0x23be08c866091db)) (q (w 0xa0e0b6828304d9 0x11b22d4c5a905bd 0x136c26648f1802e 0x143247ac43f11e7) (w 0x1eec07d48f78b16 0x15fe2ce857e8f77 0x1b5c1ee80a30791 0x541e448f989d2))) (q (q (w 0x23e437448fb878e 0x1984143850291f3 0x1ba447c88ec91fb 0x23fe159829091f3) (w 0x240625988a50855 0x23e2481c29d0db1 0x18432048f591ea 0xec027810d03f2)) (q (w 0x18647586e8809f 0x1a7c08c80c511cd 0xf9404080a10cc2 0x1b641e383cd079e) (w 0x241e00a826c920b 0xdac1428905002e 0x89c115815d11da 0x1ba437686e700c2)))) (q (q (q (w 0x1e8c0c88064920b 0x13740ae828504ce 0x10bc25b810d03f2 0x178c30788eb06d6) (w 0x1354283862f0c62 0xd2424d890509a2 0x1ba437683510952 0x23d417586f10816)) (q (w 0x9a20c8c6e30dce 0x23ae13383498026 0xd0c0c883fd0dc1 0x1b9c47a82eb069a) (w 0x2416478846a8323 0x134c125815d08fa 0x12a40c8843f099a 0x64637388f505d6))) (q (q (w 0x1b6c15688f7051d 0x8ac24c86d90336 0x64424d82150996 0x23de403842e91eb) (w 0x2426062811f07e2 0x284217811f0d3d 0x18bc31883910bc6 0x1354279850704d2)) (q (w 0x242e36d840b07d2 0x240e15282ad1205 0xf3c097847511f9 0x183c215842f0966) (w 0x143431786310bc6 0x242c267848d1206 0x1841b588f50db6 0x126c17386f10816))))))) (q (q (q (q (q (q (w 0x23b2030c6ed0322 0x184246c2eb0716 0x1b8c37481910dce 0x1841a1848c80c3) (w 0x18637481910dce 0x23b2246c08d01f5 0x64403086e1071e 0x18a42cf40618dd2)) (q (w 0x9b22cfc2df0bda 0xbf423545ed832a 0x102c1b5890108ea 0x126c1c786e10de2) (w 0x23d6030843f0322 0x126247ec3a70721 0x242e29281d3063a 0x1b6417382ad095a))) (q (q (w 0x23f4267822b0722 0x1b9c1f4840b0db6 0x13ac36b837b0936 0x54137490d8dbe) (w 0x6dc0bc822b08e6 0xbac1a184a90932 0x1bc2487c43f071a 0x1b5c48786e1121a)) (q (w 0x1b9c47a86df09d6 0x1bb4030843f0322 0x61c1cd88d891eb 0x12dc283830b040e) (w 0x17a430a86350966 0x42246cc42f0bce 0x190404a890d808a 0x4bc098869f0cc2)))) (q (q (q (w 0x2364488c10d023e 0xbac199836b0db6 0x1af436e86df0716 0x64424d86e70dca) (w 0xab448548d98816 0x89c23e86d902ba 0x1b6c26785030456 0x1b5c330828711fa)) (q (w 0x23641d984eb07aa 0x126c37383e90816 0x18421f819106f6 0x13ac36b48d9879e) (w 0x1b9c1c7890f0dbe 0x1bc2030c0610322 0x1b8437688f511b2 0x11b2030c6e300c2))) (q (q (w 0x133a0c8c47d02de 0x10aa46cc4dd044e 0x168c16f48f586d6 0x18c42f188f48b47) (w 0x11d4482462f8c5e 0xa3c15686da91eb 0x23be477869e9217 0x9ae26884f904d5)) (q (w 0x1e940cd831d0929 0x18e42c485bb1216 0x10ac2f385e10bd2 0x854378836b0816) (w 0xbb443886d904d6 0x1b5c44a80a3079a 0xf3c374806109d2 0x1b6a135c6ed11f6))))) (q (q (q (q (w 0x28c1368271117a 0x1ba427486d7112a 0x23ec1f286610246 0x10ac2f385e90b32) (w 0x1bc447d836b079e 0xff4202841d0cfe 0xbac13586e10656 0x9ae37186ed0dce)) (q (w 0xa522ddc4f904d1 0x7402e45e7818a 0x1ba413588ec8c73 0x11fe0c9847e84d7) (w 0x242e26e822709a1 0xb7a487c0c507e5 0xcac1fe45a78b4e 0x245604f890c9227))) (q (q (w 0x245e1ad883d085d 0x10c22e2c5c505bd 0x17a42ec483f907e 0x9ae47c826a8bb3) (w 0x174e16587ad0ba5 0x99a2f4c32d0921 0x73c0db47ad82be 0x13bc4824297852e)) (q (w 0x9ae135843f099a 0xd7247cc03d01f9 0x9dc167491985da 0x137e22a84de9237) (w 0x12aa256c4530959 0x5040d544ab88a6 0xbd616882f48357 0x6b2194c2d30651)))) (q (q (q (w 0x112423c41ad8282 0x136622684d888f3 0x882111c1430445 0xb541c342218286) (w 0x6a60a081a8870f 0x10ea0b2c13f02c9 0x51421c443b828a 0x5160a2843c8873)) (q (w 0x15e2141c0970505 0x50443a443d8286 0x21d616988b68af3 0xa45bc2d5118d) (w 0x146c00145198a32 0x144e28980028a37 0xa28ac5150005 0x14bc03a40038a2e))) (q (q (w 0x145e2a8814e80eb 0x53a297c553029d 0x155c0a745518aaa 0x53e2ac814e8aa7) (w 0xb7a2aac5a105bd 0x188427642df8b4a 0x156631284ec8aaf 0x1502276c61f09d9)) (q (w 0x189c29c45418c62 0x1d631380748a73 0x14b2294c6130a51 0x167429d452d8b3a) (w 0x150e2ce85428a77 0x14da2cec6290b55 0x18a42ae45378c52 0x159631485648abb)))))) (q (q (q (q (q (w 0x17ba276c62909d9 0x18ac29345a18c56 0x159e31585668a4f 0x144a2d2c62b0b65) (w 0x18ac29745138c56 0x155631585548a5f 0x154228ac6230a29 0x188c2d145518c46)) (q (w 0xe30580028b47 0xb7a2a9c60b0aa5 0x177c2db42df8c16 0x14662ef85188b57) (w 0x14d22d3c5df0b4d 0x163c2b145358b1e 0x15b62c7856c8ac7 0x146a2c6c58f0b19))) (q (q (w 0xb5c21d451b8b1e 0x10e616b84388877 0x10ea0a2c2d70289 0x111c21c443b888e) (w 0x51622381448873 0x8b2222c44f0889 0x21042de458f82f2 0x16de05d88fe8b67)) (q (w 0x14222efc2630fd9 0xfd22c5c2910b16 0xc8c45a45ef8646 0xa7c0e781b88c17) (w 0xa3424446138546 0xb3428f84b6851b 0x188628c857a8c3f 0x1f62311c15f04d9)))) (q (q (q (w 0xe9c2694625874a 0x210c07e4627899e 0x41a315c35f0c53 0x17541fa4631816a) (w 0x1fb60cd89028fb3 0x22d607f808b0a35 0xb32463c2b70a39 0xfca47fc7a310a2)) (q (w 0x104405d850d101e 0xbbc40c49038566 0xab428f82cc9033 0x12cc21a88f4923b) (w 0x20ec2ff860d1182 0x134a48fc49d0b7a 0x5e41364921886a 0x10ec28d85f29247))) (q (q (w 0x249e152850c924b 0x3fa494c37b09a1 0xdbc25b492b8a9e 0x18a6314835a925b) (w 0xdbc314492f807a 0xdec4904931807a 0x11941334921842a 0x127419189029267)) (q (w 0x1efe10a87be926b 0x19fc15680d10db1 0xf3249bc8bd0596 0xe1443a493985fa) (w 0x24f62d983ec9277 0x149624e83230a49 0xfc249fc4e30dbd 0x138437449418baa))))) (q (q (q (q (w 0x251619183ec9287 0x251e07d87a90595 0x252625987c106b1 0x12b24a5c0fb0d3d) (w 0x2041e5494d83a6 0x1f4e10a87d2929f 0x204a4a8c5a70bf1 0x1422409c4a50946)) (q (w 0x12742594953904a 0x255e05a840092ab 0xc741fe4959863a 0x25761bd83c892b7) (w 0x257e167851f0971 0x258605c841107e1 0x5724b1c0110799 0x4a41f149658dce))) (q (q (w 0x17162e2838692cf 0x10aa4a2c37b1289 0xdec1f649698fee 0x124418e83ec92d7) (w 0x25b6135843f06f6 0x15541ac85ad05e9 0x25c609782ca92df 0xf1a4b9c8250a0d)) (q (w 0x1e941f682ed06f6 0x25de1bd83f092eb 0xbdc2354979816a 0x25f617085e892f7) (w 0xd6213fc27f04d1 0x25f44b6497f85ea 0x24924bec3e9087e 0xfb4242802100e2)))) (q (q (q (w 0x201442f835b07e6 0xc8c21585e11076 0xe1c16e897e924b 0xc28985c70b5a) (w 0xfcc1f6802100e2 0x178441d880506b6 0x10fc24845138856 0xce419a83589303)) (q (w 0xbac1c6826a8673 0x9419449838dce 0x23ba012c35d06b2 0x24e2477c09f0132) (w 0xe3c47d49858146 0x262628e85fa930f 0x10b24c1c32b1305 0x12b24c5c50b0fe6))) (q (q (w 0x126403081d305c2 0x11b24c6c43f1302 0x259a4c7c4730622 0xd042f449678556) (w 0xf2a4c8c43f1302 0x200407d499385fa 0x134405a8816932b 0x23fc36d499787fe)) (q (w 0x190433f86db024a 0x23fe25184b28c83 0x2044ae499986ca 0x266e115826692bb) (w 0x3ea4aec95d07e1 0x147430e49419282 0x267e13882ca933b 0x268620e841b05d5)))))))) (q (q (q (q (q (q (q (w 0x268e083800d0209 0x124424c834d1299 0x269627186ee929b 0x269e2a885690355) (w 0xf3c4d4c09f1325 0x26b627d84709357 0x28417e899302f2 0x26be34f84e50dae)) (q (w 0x250a4d8c09f0795 0x4124d7c6ef135e 0x5e423848ef91de 0x26944d786de9367) (w 0x1b7c477869e935f 0x16c441448ef821a 0xbe41e545b1804a 0x25464a88478936b))) (q (q (w 0xacc21787f30a19 0x91c11849b7882e 0x5e44dcc26f04da 0xf3c21849bb813a) (w 0x26fe1b586ec937b 0xbfc4db89a10cfd 0x15a419384790352 0x154446084870bf6)) (q (w 0x70c26b84bd0a3a 0x12dc283850d030e 0x1b94373849d0966 0x21642f0885f0d7a) (w 0x10bc2f188250bca 0xf841e545fb880a 0xec48c49c185ee 0xbaa48cc10b0796)))) (q (q (q (w 0x25ea4e1c3e107ba 0x28c4c9497b88f6 0x13944e3c6d7138b 0x228a4e4c6df0dde) (w 0xf0c49b847102f2 0x17ac1fe84010b36 0x270c1f287b90656 0x1b7c4e483cf09f6)) (q (w 0x1b6c1b5811f09c6 0x1b8c37786e70dda 0x228e37886e1135e 0x272620983d10855) (w 0x228e37788a31285 0xc561d583470629 0x1b7a4e5c11f0db5 0x1bbc27184e5138e))) (q (q (w 0xb340fc8004939b 0x1b6c09d864110a2 0xd3c20e86610232 0x1b7c2cd89c307ca) (w 0xc5421584e30bd6 0x1bbc37389cd079e 0x1bb41b5840501ea 0x228c37789430dc6)) (q (w 0xb2a002c6e1135e 0x61c4a84641855a 0x214625984b70616 0x228e1e5846704d9) (w 0x23924e7c2ad0599 0xf3c17683c312b6 0x12cc23a846b12b7 0x179427188590dbe))))) (q (q (q (q (w 0x27461b583cf0862 0x46433083e5127d 0x2734376849d13a2 0x1bc437584450dde) (w 0x1b8c37086ef1286 0x1bb249fc005135e 0x115c4df89cb0bf6 0x250c37886eb0dde)) (q (w 0x1b84002893f0dde 0xa72002c9af0dc6 0x15940d445fb845e 0x11d4235493f8a2e) (w 0xf244bc8918935f 0x257407d49798142 0x13944e386e892bb 0x1bbc4d286df09c2))) (q (q (w 0x20ec4028978934b 0xa4c40483f092f3 0x247648e84b8938f 0x24ea4e5c85f1181) (w 0x8ec03d493b86fe 0x2e407b80af0156 0x3de04080a10d3e 0x252e04080a11295)) (q (w 0x14cc414830501ed 0xc28783cd0a16 0xdec25f837f070a 0x23441f682ed0042) (w 0x2014412835906b6 0x17842f1853b1076 0x1b74372842b0bd6 0x138c36f840b0d7a)))) (q (q (q (w 0xf3c37784e50dae 0x3de28a85688007 0x141c14a84a50356 0x12fc1c284c707d6) (w 0xc9419186bd0dba 0x131e15683e286ff 0x23bc09a86db0f46 0x19fc34f80a1020a)) (q (w 0xfc405a80bb018a 0x1b7c27286d706fe 0x17ac29186ef09c6 0x178c41285e1100a) (w 0xf3c002840b0856 0x11a4248437f934a 0x252c24d826d079a 0xdec25f83eb0a0e))) (q (q (w 0x139436b84e30dbe 0x8944b243eb863a 0x28c136826902de 0x126c49344698366) (w 0x2d423484950542 0x4bc36c83eb07e2 0x13fc37686db06fe 0x178440285eb0a9e)) (q (w 0xf3c21585e3104a 0xc19186eb063a 0x102c27286d7137e 0x270c19983e50cc2) (w 0x1b9c37784e30dbe 0xfca001c005134a 0xc3784005900e 0xe37789430dc6)))))) (q (q (q (q (q (w 0x133a1bfc43f1209 0x20141f643eb8b76 0x10ac24885e1063a 0x1bb4134836b0996) (w 0x1b5c1e7840b09fe 0xf141bd806109d2 0x139c36f83e104d6 0xc27d837f0dd2)) (q (w 0x1b7c1f0826b11c2 0x13ec1bf86e909ce 0x13c21744698006 0x21642f1835b0972) (w 0x21041a2833f0b7e 0xdac18e85e90bae 0x1bb44c6806112da 0x102c1f4843f08f6))) (q (q (w 0xf1a027c4750de2 0x9a2135c26b0622 0x1b6425fc22b0146 0x25e434f895d018a) (w 0x17ac2f0854f100a 0x1b6c1b58911085e 0x11a400184fd0dda 0x13a436b86f10816)) (q (w 0x23b4001804f0dd2 0x13e001804f0dd2 0x28c152899f04d1 0x31436c822b053e) (w 0x25e434f895d016a 0x25f2299c8050006 0x1ba43da82f700c2 0x201429986d709d2)))) (q (q (q (w 0x17ac2f0859b0a9e 0x1860018911085e 0x1b7c273837f0dd1 0x1b6c1b580610a67) (w 0xc205804f0dda 0x9aa027c6f108d2 0x260c4c64061871e 0x1b7c27386e908f6)) (q (w 0x261c299406180c2 0x11a402786e100c2 0x13e00186e30de2 0x1861b5849d1201) (w 0x1af436e89bf0a25 0x1782135c0030976 0x18421584591396 0x4bc263446986d6))) (q (q (w 0x14ce15685d28a27 0xecc13584690dd9 0x102c1e786eb0646 0xdac24e892484d7) (w 0x1b7c27386ed0816 0x1af436e86f104d6 0x1bac37180030976 0xfb2135c3cf009e)) (q (w 0x20ec40287a50776 0x11a61b5842b0bc2 0x25d22ddc8a5085d 0x17842e9c83b100a) (w 0x1b6c1b58911085e 0x102c37583230dda 0x24f43d248e18de2 0x1bb423483b7076a))))) (q (q (q (q (w 0x1bc420588e10dbe 0x1b8c13586eb0646 0xb7423c426b809e 0x18642fb845709b2) (w 0x13342a9852f0882 0x61c26a82430386 0x209425b85070a1a 0x10ac2f285e310b2)) (q (w 0x12ec1b5849d00c2 0x11a604280fa8487 0x1af437282430dd9 0xc1c783cf0dd6) (w 0x18437648e18de2 0x1fb4286406188ea 0x178c42f8825090e 0x90c21584cb0bc2))) (q (q (w 0x1b6c21a836b093a 0x1bc403089050dda 0xc37586bd0dca 0x1b7c27386e9079e) (w 0x13c13586e111c2 0x2041e640618dc6 0xf3c4ad88e70fdb 0x4644df83ff016a)) (q (w 0xffc33080cf0d3e 0x10ea34fc38f07ca 0x2304177859f8b3e 0x248a177c49d1292) (w 0xf9e1f388e1812e 0xf9a476c7f70c05 0xf9e45d82e105ce 0x99a477c12f0861)))) (q (q (q (w 0x24141f384cb02f2 0x13ac36b84fb09fe 0x1a7c36f84e70dd2 0x18420284170cfe) (w 0x1b8c027826b0dc2 0x1432030c6f10006 0xc7415683fd080a 0x10d411588c10db2)) (q (w 0x13bc36d84cd09a2 0x2094306885f0006 0x12741b584b30c1e 0x23ba1f3c4750dda) (w 0xa1c33086db07aa 0x1a7e49984ce8cff 0x1434148840512ad 0x85411586d9055a))) (q (q (w 0x19fc27786db0d3e 0xbac19982ef063a 0x20944e483e7071a 0x183c291885f0fee) (w 0x12cc30b860d0c2a 0x11ec376836b093a 0x1b7437286e708ea 0xbbe37480030976)) (q (w 0x1b641f3c22b053d 0xb2c49b82a5055a 0x1b6c2f5812f0b36 0x9c4143867f0cc2) (w 0xbb44d946618006 0xff418e891f0f4a 0x214233fc36b0dd6 0x20ec42c87a50642))))))) (q (q (q (q (q (q (w 0x18b431983d1076e 0x19fc20285070486 0x1b5c35e86dd0dca 0x1b7c27386e909d6) (w 0x1354375849d06d6 0x90c26489048487 0x1ba41b586610a06 0x139c27586d705de)) (q (w 0x1bc400189870dbe 0x1b8403086ed0dd6 0xe371804f04d6 0x1342027c36b12a9) (w 0x1332030c4dd0452 0x8ac47542438722 0xbbe21f897a84d7 0x41a190c5c306b9))) (q (q (w 0x74c0db4661826a 0x1a7e13885028cff 0x100235ec8a5096d 0x82c28e46d99342) (w 0x23407f46e3840e 0x1b9e11a843c8dcb 0x186e2d3861b09b1 0x1362374c341112d)) (q (w 0xe2c47946eb933a 0x1bc61a0889a8ddb 0x214625988a50861 0x12e244dc3a30725) (w 0xdd421188ef914a 0x244640482929203 0x108a48fc21504cd 0x262a35ec3750d7a)))) (q (q (q (w 0x10c2491c417024e 0x216446d48ef91de 0x249e1b584b8924b 0xe2499c19b090d) (w 0x2ec1f84039868a 0x24de3fb88de868b 0x6d40fa81770881 0x250e04f810a927b)) (q (w 0x1c2a4a4c41711bd 0x255e217894b882e 0x1bf42cc87f706da 0x256e16681370c86) (w 0x7e410081f50dad 0x25961b5870692bb 0x25b615282a10de5 0x131a4bac40b0e15))) (q (q (w 0x102c1f144c78816 0x8f24bcc8c50e16 0x60c0e2833b073a 0x4220e2c0e501c6) (w 0x1a8433180450122 0x4c408f812f0c86 0x1254382423d821a 0x25b219dc49b093a)) (q (w 0x79a1cec2cd139e 0x166c40f839d0336 0x25b61018706873b 0x101420584010df5) (w 0x17ac1ad842f063a 0x43437a839d0b86 0x10c21cec6fd020a 0x17ac4bdc35d076e))))) (q (q (q (q (w 0x334340497d8b86 0x273c16686f30572 0x1bd411e897d0b36 0x25b438586fd073a) (w 0x1b5c32186fd06da 0xec006804b008a 0x260e1008706873b 0x263615c841707c5)) (q (w 0xf8a4cec1b50e09 0x1bd415c84171306 0xbd24c1c1350d02 0xc1428b859d08c2) (w 0xd740e0823b02fe 0xb3c0f381e900a6 0x207c296883b059a 0x10c42f585e10b36))) (q (q (w 0xdb437f86bf047a 0x190c1e786f512da 0x3402280110796 0xe7437c803b0dfa) (w 0xf3c176883e847b 0xa8a182c3c9079a 0x834383439d836a 0x8f402586d6933f)) (q (w 0x1bcc4e786f4847b 0xdec1f886fb01a6 0xf9409e49a5816a 0x166c40289a50792) (w 0x105c21785eb0bc2 0x8f4084810d0dfa 0x26963858681009a 0x1bec1c784e10e11)))) (q (q (q (w 0xf3c37e841711a6 0x5dc1bd83cb0e06 0x1b5c0fa8895002e 0x1c2c4d281f912da) (w 0x42408680b50d02 0x1fec4e749a5847a 0x26fe38589b38816 0x1bd437d86f3133e)) (q (w 0x269406780cd0dfa 0x269611e8109021a 0x7d2290c2b90a41 0x25b436b89cb8026) (w 0x10fc24c496d83f2 0x105c46e8680939b 0x231438586fb07c6 0x1bf409783d512f2))) (q (q (w 0x27c37c8101047a 0x1c2a462c0910cc6 0xf5420683e30572 0x1bec37e81210df2) (w 0x1bcc06680d30d02 0x244331809f118a 0x103437e48c58dea 0x8f44ae870692f3)) (q (w 0x2314009895d8dea 0xa4c0cd81f2918b 0x148c38382010dae 0x1bcc15581f9016a) (w 0x42437a81350d02 0x2746321823d118a 0x1c2c25784170a19 0x1bcc15586fd0e0e)))))) (q (q (q (q (q (w 0x42437a81350d02 0x18dc321823d118a 0x43437e895713a2 0x231408481350d02) (w 0x27442f58643047a 0xc8c1f949d181a6 0x6d4402870513a7 0x1b5c4ab81f30bc2)) (q (w 0x364383820106d6 0x7e437a810d016a 0x1bec09a868112f2 0x231408486fd13a2) (w 0x255a4e8c643047a 0xdec1b583f1100e 0xf5437c83c90e0e 0x4dc33180b5079e))) (q (q (w 0x1a044bc810d0dfa 0x8f44628109026a 0x267419d49d58c86 0x143419dc6d7093a) (w 0x1c1c38582b91306 0x201441283f3063a 0x275421685e10bc6 0x2d41f4897901b2)) (q (w 0x1bf437a81350d02 0x2314084810d0c86 0x25944ab4979847a 0xaac16685990fee) (w 0x25e437d80d30de6 0x1bd44e881350d02 0x42408686430dfa 0x10ba462c23d118a)))) (q (q (q (w 0x2694462495786da 0x7c25188b692f3 0x234428683f101ca 0x150c40288250572) (w 0x255c2f585e10bc6 0x1bca45bc6ff0d7e 0x22dc4d98681019a 0xf4c3858707041a)) (q (w 0x2d41b689790df2 0x10f245bc101118a 0xa4410282090472 0x1c2c15685130a16) (w 0x198c46983830702 0x1bfc06681330de6 0x17ac29188c5016a 0x22dc21685e3104a))) (q (q (w 0x143c2988078840b 0xe0c1be8923048a 0x39401680e311a6 0xae421685eb0a86) (w 0x1a0409e80a50e16 0x1afc37b86f9040a 0x22dc462804d016a 0xb41b689a4805b)) (q (w 0xb64ba8101118a 0x4f4155899f12b5 0x34c06786f30d02 0x2314026802d0df6) (w 0x1a044b386f2805b 0x4244b688dd01a6 0x53a026c23d118a 0x9e413d807b005e))))) (q (q (q (q (w 0x14c402a80af0156 0x21d428c850f0036 0xe0c1be836d064a 0x13437d88d307e6) (w 0x1784296853b100a 0x1afc37b842d0bd6 0x25b404080b50dfe 0x27c37c83d5118a)) (q (w 0xb408480910cc6 0xbe4ba801b847a 0x1bec46e894b0d01 0x8f4016801b005e) (w 0x1bd200dc6fd0dea 0x244331402d8256 0x6c0868109005a 0x1c0a00dc23d118a))) (q (q (w 0x12e423a847109ce 0x1bd410680150026 0x108c2f2885906ea 0x198c1ea8107021a) (w 0x42c04f86f90122 0xb6383823d0036 0x257437a84170a41 0x190c09a86810026)) (q (w 0x41c0868965005a 0x8f400d810b013e 0x223a00dc6fd0e16 0xbe166802d8a3e) (w 0x146a026c1c70a19 0xb2a02ac0bd0182 0x8fc2854079856a 0x145a055c2b50596)))) (q (q (q (w 0x273a102c1fb03fa 0x7da104c2ad10f6 0x8f60bb8473091e 0x91605f80c30a31) (w 0xc96217880707dd 0xdf615382790595 0xe060fd81fd029d 0x92615082490545)) (q (w 0x26ba1c1c36d0c85 0x11c0fa43ef886a 0x123e0da82a08847 0x1606280050855) (w 0x10f21d1c3a30721 0x6ec0fb451380e6 0x1fcc28441bb83ea 0xc8c24545218862))) (q (q (w 0x10b440383ec8a63 0x124c1a1832c8a87 0x20f641e835a90eb 0x17243dc70102b9) (w 0x137426748b78016 0x441e548c58452 0x3c0f849238212 0x2e407e494b83e6)) (q (w 0x9b427f83ca92af 0x9dc1f2866e92b7 0x259e00983ca92bb 0x7a24b6c81f03cd) (w 0x68c3e445778aee 0x226c1e547c9911e 0x1334125822c92eb 0xe3c269497989a6))))))))) (q (q (q (q (q (q (q (q (w 0x133412584d29307 0x704439499d871e 0x267411684d2933f 0xb44e7499d871e) (w 0x5d4136402d841a 0x26be097866c934b 0xa3a4aec95d0df9 0x19fc24849d18b0a)) (q (w 0xc5c238467f8932 0xbde17b82ea93ab 0x10ce44788a50865 0x145a4ebc2030c89) (w 0x80448d49d98aca 0x15be2b781e493b7 0x26e24eec1db0959 0x4423949df801e))) (q (q (w 0x27408549e1801e 0x279604e826c93c7 0xd0e24983430931 0x1e324f3c4e70e5d) (w 0x18fa4f4c75509ce 0x1bd24f5c03f0086 0x27be39789ed89d2 0x27c637e84e90edd)) (q (w 0x12e2179c2f306b9 0x13a43c649f386de 0xdac42849f58e0e 0x27de1b7864e90a3) (w 0x20f61b5883d0861 0x1a324fcc20110a5 0x47432349fb8572 0x1aca4fec72b0d4a)))) (q (q (q (w 0x1be24ffc6a909ce 0x1c0a500c4e709d2 0x2806500875109d6 0x1aac08288770211) (w 0x43433687d70232 0x1aec06681048faf 0x103433c869b0232 0x10c408687d70816)) (q (w 0x1a5a3ebc36b0856 0x21de38f86b7016e 0x214a501c4170859 0x13ac3a44a05810a) (w 0x13a43594a078df6 0x1c2a505c6a11413 0x283e3c88a0d89d2 0x170c508c36b06b5))) (q (q (w 0x12641fd832c9427 0xa8250ac29b0686 0x27761a1849313ba 0x277250bc0430d49) (w 0x285626784cd142a 0x57207bc0f70351 0x1c640ae4a198f0a 0x287606982a29437)) (q (w 0x287e048804b0211 0x572510c1af1295 0x1f041ad4a238d62 0x572512c323111e) (w 0x28a63968a27835e 0x9ba515c72d02b9 0x11c2516c173012e 0x11ca189c3190626))))) (q (q (q (q (w 0x10fc2364319887e 0x6540c781f0945f 0x28ce09b890c9463 0xcbe20188af065d) (w 0x28d60fb81b10375 0x22160d788850541 0x28de205840d0d35 0x10c22ddc5bb0971)) (q (w 0x13e42664a3986d6 0x17cc21d4a3b8792 0xc8c1ac4a3d8a3a 0x2906191835a947f) (w 0x25d644a801712e9 0x27c521c04b0215 0x9ba523c0d3148b 0x34c1504a4982e6))) (q (q (w 0x1a2c20b87689497 0x13544944a37946e 0x217651b885c9253 0x1ad2526c435090d) (w 0x5dc0fa4a4f893a 0x5a42114a5193c2 0x295602381ee94a7 0x272a0b4c21102d2)) (q (w 0x74c51149cb801a 0xddc170837894af 0x1ae427286a086ef 0x296627586a086f3) (w 0xffa52dc4e10d65 0x5341104a5d81a2 0x14642b0857b02ca 0x794147829300de)))) (q (q (q (w 0xb242c887b70b06 0x84149414d8346 0x8863db858303ce 0x68c164814d0b22) (w 0x8860d18220829b 0x1aaa164c1a3090d 0x11f423645198816 0xbac19583908ac3)) (q (w 0x297e3fe81e88af7 0xd0c4c0847d14ad 0xbec175857b120a 0x136c21f86b105fa) (w 0x11f4478457b89ba 0x8b2478c43f1446 0x119c27b801504da 0xd0c47881b3120a))) (q (q (w 0x137426d86b105d6 0x15ec17d843f09a6 0x133c1138a5889ef 0x13f4136457b887e) (w 0x2414267822d11e3 0x6cc50a4a57887e 0x11f42bd8a2314ae 0x1aa400b8015120a)) (q (w 0x13de21f84f705fa 0x15ee4628177036d 0x11cc0c981d31446 0x285627b87b5087e) (w 0x10fc23981570af5 0x259c47e457b89ee 0x11ec27a82eb0656 0x1ac42c784cf0c4e)))))) (q (q (q (q (q (w 0x288c0d98a151302 0x10fc23981930af6 0x11ca27ac4f70f6a 0x13d4269458f8b1e) (w 0x15ec51181b30b1e 0x1ed421f84730326 0x1bb440e44f589ee 0x13dc3da847b05d6)) (q (w 0x1ac421f84f50686 0x15ec115858e8af7 0x55c23d82eb0c4e 0x13dc3da86b1095a) (w 0x10fc27a83430926 0x13de191879689eb 0x15ee3b883d50ce5 0x163e33b83d50ee9))) (q (q (w 0x1ae247ec23104cd 0x288e3598a1589ea 0x64e0cb819303e9 0x2172234c10f08d1) (w 0x59252bc40507fe 0x60423c85f50aba 0x18fc09886ac94b3 0x66c24a47e18fc2)) (q (w 0x298e02180fe94c3 0x11fa1e2c3c50745 0x1f844fe447f88a2 0x27f60488a328fc3) (w 0x1712519c0a31491 0x113430d45c585aa 0x3de0a080f68c37 0x204a4c6c1291319)))) (q (q (q (w 0x344b148138896 0x29960b989b89493 0x9b2533c4e70e35 0x20944454a69801a) (w 0x12742434a6b8bc6 0x29be067872894db 0x2842538c1230d09 0x24c0824a73863a)) (q (w 0x6de0db849294eb 0x27924c4c98908f1 0x89c1334a7782e6 0x124c1a184ac94f3) (w 0x29f60d881f094f7 0x57253fc09b04d1 0x8940ae4a81889e 0x137e1d384de9507))) (q (q (w 0x93a49fc1c1127d 0x13321d3c3a9074e 0x29ac46f4a85871e 0x2a1e068840094d7) (w 0x17f644585fd111d 0xa8c15082bf1505 0x2a2e02381f69513 0x23aa546c22b0539)) (q (w 0x2a0c13448eb9506 0x225a547c01302da 0x225e1e483cd061e 0x1104548c2fd08e1) (w 0x2a5609788d29527 0x29a254bc7f71471 0x5cc0fb4a69801e 0x29ec0eb84929533))))) (q (q (q (q (w 0x2a7611282669537 0x142a54fc17504cd 0x1aa2494c3f11252 0x13d435a4aa189c6) (w 0x2844d24aa38d72 0xa041428a80954b 0x2aa624e8672954f 0x1c0a555c3bf01fd)) (q (w 0x2abe3848aad89c2 0x1c6a558c4e10ec1 0xc8c3ad4ab389c2 0x2ade230835c956b) (w 0x7c255cc4e10f15 0x13a43c74abb8336 0x19aa557caaf09ca 0x1d4255ec08d010a))) (q (q (w 0x13a43384abf89d2 0x2b0627487608ce3 0x1bf2561c4e50df5 0x21c3884ac589ca) (w 0x1be2563c6650d46 0x2af655e8663010e 0x572564ca410e09 0x20b40f34acb8eda)) (q (w 0x2b363bd815c905b 0x1ff60f387fd06b5 0xffa567c31d0911 0x225e1c788af112e) (w 0xc5e18883170f3d 0x223418b86e911f5 0x1ef218bc38f07fe 0xd7a568c8df0086)))) (q (q (q (w 0x13cc46b4ad38086 0x2b5e0d98a8c95ab 0x79256cc0430d59 0x22543034adb8336) (w 0xb3256ec38f1492 0x45c1654adf8402 0x2a6c4a54ae184ee 0x1474252850895c7)) (q (w 0x51426785f309aa 0x9c0d54ae5886a 0x12b20d5c28f0522 0x60423c435186a2) (w 0x10c42a44ad88ba 0x1394275875695cf 0x22243d1873295d3 0x1e5c3f3873095d7))) (q (q (w 0x2bbe24e82c895db 0x1d22578c91107e5 0xdac3aa4af38646 0x2bde20985a695eb) (w 0x2b8a463c2b5118d 0xab43888ae3836a 0x47c50f86a895f3 0x2bee097866b021a)) (q (w 0x4c435489fd0c95 0x3344d14afd823e 0x6cc14188ea95ff 0x12e2141c74f0926) (w 0xdc447f48eb95ea 0x2b3e0cd8ace91ff 0x1a2257ac6e30c39 0x47c09486a915fe))))))) (q (q (q (q (q (q (w 0x2c0e1678b01821a 0x1c42582c4b50a3e 0x23aa581c7e71606 0x21643aa874b08b2) (w 0x8c0d648eb8b2e 0x2bf657e866a960f 0x2c2e4e78b09825e 0x9ac37c4b0d8eb2)) (q (w 0x2c3438884e910ae 0x1d2c4758b0304e2 0x92475c7590e4e 0x12be284840b095e) (w 0x1b8c0d582390a16 0x17c42f985ab0ada 0x51422c845f11fe 0x20ec270882510b2))) (q (q (w 0x16442c985970b06 0x81c3a586c70e9a 0x1b7c571871115f2 0x1c9c3aa88eb0402) (w 0x2c363ac84350ea6 0x18b447f84af0155 0x161c2c188590b7e 0x1b8c11a823f0356)) (q (w 0x17c42f985ab0ada 0x138422c845f028a 0x2bec3888b0d0596 0x81c36f8af915c6) (w 0x1d343a988eb0402 0x1c9c3a584350d8e 0x222a0a2c7550eb2 0x164415689cf0852)))) (q (q (q (w 0x10a6306888f0c5a 0x16a2257c36b111d 0x13a2c3c4150826 0x13622d5c59710b2) (w 0x1424209823f15ea 0x183c3fb8825085e 0xb2c1b584b30c2a 0x2bec24e86c70e9a)) (q (w 0x23fe10086df0b56 0x1c4457acad504d5 0x116437c88ff055a 0x10dc3ab88eb09d2) (w 0x1c9c3a58435028a 0x29ea0a2c7550eb2 0xa3c21bc1bd0336 0x2c1c0f448eb8356))) (q (q (w 0x105457b4b0783ca 0x209c0d8849295ef 0x5ec587c49b161b 0x135426e8ae50a12) (w 0x1d5c2ab84cf042e 0x1d544758215098a 0x1d4c21a86c70e9a 0x10e42f9856d0b42)) (q (w 0x20942c88583028a 0x7d20bdc6df0b26 0xa3a10bc4730022 0x10d426284bd10fe) (w 0x164c41285910b06 0x66c0ab8a7a90ff 0x133c10a828f045a 0x57c56d849291d7))))) (q (q (q (q (w 0x13bc284846d0936 0x155c12888eb09aa 0x20940bd887f0eae 0x16442c987b70b06) (w 0x16843a98751086a 0x21fe38881450872 0x2c2a4e8c9d103c9 0x1d2c38882ad10fe)) (q (w 0x57c2b0882690ff 0x12942498b070366 0x1d4c3a884350936 0x51421c85f30ada) (w 0x2bda53dc7550516 0x19aa56dc4b706e6 0x9d413d86f911c2 0xb3415a82b70a3a))) (q (q (w 0x1b1c3a68b0304e2 0x8943d64ae59602 0x129453d8b070502 0x139425e86f90a12) (w 0x51421c85f30ada 0x2b8c36f87550516 0x14323d6c4350ea6 0x1d5c4628a7b15b6)) (q (w 0x1d5457186df0f5a 0x1d4c21a874d0e72 0x1eb60a284390be2 0x1be453d84fd1539) (w 0x57c0b08b0508da 0x1474583817f0302 0x2b8c15a82b70dbe 0x209442c87ad0eaa)))) (q (q (q (w 0x16442c985970f6e 0x1d2c43f828b15ca 0x1d4421a86c70e9a 0x10e42f9856d0ea6) (w 0x80436f4161828a 0x1d520c0c75515c6 0x584156817b0402 0x5d425d88fc82f7)) (q (w 0x9c413986f90aae 0x1b7c1198afb0596 0x1d2c3aa82010dc6 0x1eb63a886c70e9a) (w 0x60438882ad02f6 0x10e42f985a102c2 0x5860a284350ea6 0x26220bdc9cb1349))) (q (q (w 0x223c25a83730312 0x1274363874d1606 0x10e60b281e48303 0x104c25e83730b3d) (w 0x222c284888f082a 0x164c2cb882510b2 0x1ce457d887f859a 0x58424e81450e9a)) (q (w 0x12f4185859e94f7 0x142421884150826 0x20943fb84b11116 0x1ce42c985990b56) (w 0x167e24e81450e9a 0x8fe25e823f1479 0xdcc259830b0861 0x161c2aa87ac86e7)))))) (q (q (q (q (q (w 0x237c20a841306e6 0x18cc31a88590fee 0x167c165823f0a12 0x2bec53d82070416) (w 0x1b1c3a687390e96 0x5843aa849d028a 0x15622d5c711055a 0x131412c806f0a36)) (q (w 0x8840f2828f0526 0x1d2c21487b70b06 0xab40a286c70e72 0x1b7c0b081a30402) (w 0x8863aa87110b56 0x13162cb8859095d 0x235c37c45ab8e96 0x12f411f875704ea))) (q (q (w 0x10d4363874d09aa 0x2b3c150423f828a 0x102c3a480d10802 0x209411f8507080a) (w 0x604306860f10be 0xadc34485ab1606 0x12f615282b50572 0x12740a2874b14f6)) (q (w 0x16ae11081610eaa 0x2bdc2fc847911d1 0x21643fb88df06e6 0x8fc28486330c6a) (w 0x1d3439c859f0596 0x82c1038161093a 0x8842d5874b1602 0x99a11fc755028a)))) (q (q (q (w 0x5d42cfca8309fa 0x139437c81910bba 0x1b8c0d785f30876 0x7e411f82b51296) (w 0x1b1c3a7874d0b56 0x1d540a28751086a 0x127443f423f8442 0x1ce43a58b01097a)) (q (w 0x58424e81450e9a 0x8fc36f82010442 0x11ca0a2c7590eaa 0x10c3544161920e) (w 0x79421b8b068443 0x5160a28726847f 0x17740ba84fd02c1 0x99c0b3882682c3))) (q (q (w 0x85426784f309ba 0x10de0cd81b1051e 0x126425ec03b14e5 0x215c21b8a9b03e6) (w 0x160c41d81610ea2 0x2be438882cd0b22 0x1d2c57d875915c6 0x16ae26289ce886f)) (q (w 0x16ac3888af510ad 0x10dc3a981610ea2 0x1c9c3a5875915f6 0x126c0b58b0c82c3) (w 0x13bc26e850908da 0x2ba43a888eb09aa 0x164c2c1882509d2 0x2be438882cd0b22))))) (q (q (q (q (w 0x2bec3ac86f915c6 0x16ac3a544378e96 0x131416645ab8eb2 0x11d40bb846c898b) (w 0xad449f8275160a 0x2304243802b098a 0x77c0a286c70e9a 0xae388849d15f6)) (q (w 0x9d413982b71311 0x2c0c1668373096a 0x217c2cd87f70c1a 0x115c01586050c06) (w 0x127457d86c70e9a 0x10dc3a985ab157e 0x1be43a5875915f6 0x882015c72702c2))) (q (q (w 0x21e405a803b13c6 0x1d420b0c2ad0412 0x57c23a845d08da 0x21640f289270443) (w 0x66c2c885970f6e 0x215a21bc49b0926 0x79421c815f1336 0x204a307c2510f6e)) (q (w 0x178421683d907ae 0x9ec28b855d0c1e 0xad428282830cd6 0x10dc58182cd04e2) (w 0x124c0cd81610e22 0x1d3439c849b094a 0x1d2c58486df0d8e 0xa0e492859682c3)))) (q (q (q (w 0x2d406888d10e91 0x1d2c24c89dd063a 0x145c2ae860e8f5b 0x1eb40cd81e502fe) (w 0x1b1c3a687b7100a 0xe6c216460f84e2 0x53c57b85a70a0e 0x12d425b818906e2)) (q (w 0x1784306862d06e6 0xadc38886890c1e 0xb344e782b50572 0x2c240b082831606) (w 0x1b1c3a687390e96 0x58601587270dbe 0x79412a84371605 0x1d2c24d84930336))) (q (q (w 0x23ac38842838f6e 0x185c2cd82cd1602 0x241423a84ef096a 0x1d2c36f85830506) (w 0x1be4274875115d2 0xb3413b8afc8507 0x1be414185911606 0x6cc41342838e96)) (q (w 0x10de48287ad08fa 0x210421b44ef900a 0x145c2b2823f0ae2 0x1644581827504aa) (w 0x2ba43a888c509de 0xadc388868909d2 0xa0c15a82ad0572 0x1b7c363874d0e96)))))))) (q (q (q (q (q (q (q (w 0x1d4c0b086f90ea6 0x2bca0b0c02b0e4e 0xae4150868901a2 0x66c11fc4c5054a) (w 0x12740a288c1090e 0x1d2c58485ab0e22 0x215c0cd8a8c8507 0xadc110898903ca)) (q (w 0xdcc0c482a5056a 0x183458182cd096a 0x217c2cd881f0fee 0x1c4414186050c06) (w 0x1d343a58b090b56 0x1b7c393849d0d8e 0x8fa110c1610056 0x1c440cd823f9602))) (q (q (w 0x5144608aef090e 0xadc1664283893a 0x1c441398b010302 0x166c30684291606) (w 0x1d2c141860510be 0x58411086f909d2 0xae01586df0e4e 0x58628b855d0871)) (q (w 0x3ea015c02b0eb1 0x20405441818102 0x6240c5826f00f6 0xf6c10a8219043e) (w 0x14d42e781ab08f2 0x161c2aa856b0bf2 0xc2c20b841315ee 0x10c421784a3094a)))) (q (q (q (w 0x14e4156891d096e 0x1fdc2cb88590b2a 0x167a03dc9cf0b32 0x20bc42381d708fa) (w 0x28441ae831d05da 0x6d430381f10076 0x2bec1b5807b0e22 0x215c22181750e96)) (q (w 0x1d3c3a687390eae 0x1b7c3a9883b0b06 0x2a620985b080f7 0x10bc23b845b0946) (w 0x1ce44d9891d096e 0x21643a881ab8e9a 0x273c2cc87f70b2e 0x1d4c21f874b15f6))) (q (q (w 0x2a210cc74b06d6 0x11dc22d84a30816 0x1ce425c84b7085e 0x21643fb836b0e9a) (w 0xb34054c5970b32 0x1c440da8a8d054a 0x1d443a58afb0432 0x1d4c41d807b087e)) (q (w 0x10fc3a8407b8dbe 0x25fa10cc4e915d2 0x16d42ce81a10652 0x29642d1882903ca) (w 0x10bc251830b0826 0x26cc48e84b70862 0x20ec3db874d0e72 0x16643fb859710b2))))) (q (q (q (q (w 0xdac3a58b09139e 0x1d2c42b86f900f6 0x2c1a0d0c7530432 0xc2c57b8a590ad6) (w 0x12dc218842f094a 0x166442c87f70972 0xc0401242218b2e 0x10bc20584150b0e)) (q (w 0x16e43a687390862 0x15740b28b068507 0x6242a885170ad2 0xa0c2f288590972) (w 0xb3416782b5056e 0x1d3439c822115ca 0x2c2441d87b70d8e 0x6841b587110e96))) (q (q (w 0x1ec42b84430e96 0x1ee3a982190df2 0x165c42c883b0355 0xdac4e785990fee) (w 0x10fc3a58b090ea2 0x9aa0d0c75300f6 0x1c4405482cf04e2 0x1d443a58b090342)) (q (w 0x1be441d807b087e 0x1c9c3ac87530432 0x2bec3a5402b8056 0x51457786df0b56) (w 0x1d2a03dc7110eb2 0x1274243819b047e 0x1ec3ac81451182 0xae393885f0056)))) (q (q (q (w 0xdac25b8505085d 0x1d2c3ac8b09059a 0x18342f085910e4e 0xcf4253402b8056) (w 0x1374587850880f7 0x1be457488eb09aa 0x1d6410b816b02ea 0x20942c885830516)) (q (w 0x2a9c48f40a98b26 0x7c40cd81b1051e 0x2a410c86f902ea 0x2942054c5910b06) (w 0x68610086df03f2 0x68410c817b0df1 0x7e405482cb04e2 0x1b7c3a58afb0ea6))) (q (q (w 0x1c9c156802b0402 0x5cc21140a98eb2 0x6863a884e90df2 0x83432581f90152) (w 0x1c9c01582010dbe 0x7c40b986f88153 0x1c4457181b50432 0x80436f81f90152)) (q (w 0x2a63a987270056 0x252a0d5c1770845 0x164442f84870336 0x2bec24e82ad0596) (w 0x7e40a2874b0eb2 0x1c9c01582010dbe 0x136429041458152 0x12c430e82dd0616)))))) (q (q (q (q (q (w 0x9cc47f86e31312 0x1d6437c849d09ca 0x115c10b81750e96 0x81c0fc86c70e9a) (w 0x2a410086df0416 0x1c9c01582c70586 0x1b7c0fc81450342 0xac106864b0402)) (q (w 0x7e40d541458e4e 0x83432582010dbe 0x51422087270056 0x108a0a2c0a90902) (w 0x1be456a87c50026 0x6ac3a884e910ae 0x6840d584408343 0x80436f820d0c96))) (q (q (w 0x120401581f90e4e 0xae0a287110152 0xbd2054c40b085d 0x7d20a2c51b0b5e) (w 0x122a0d0ca6902e6 0x160c42f829312b2 0xae0158754842f 0x158210cc0c10a1d)) (q (w 0x8fe21f822182d6 0xa0e26986270721 0xb0e41288411251 0x2652054c3750151) (w 0x23e2163c0c50816 0xb3416ec5910f4e 0x24dc2cc4423841a 0x3f221bc2cb0853)))) (q (q (q (w 0x10341a244398f4e 0x129e05b8290868b 0xa42258c8a10bd5 0x23e2277c2cb04a6) (w 0x141621785eb0a9e 0x160c0f28259051d 0x9544e842598f6e 0x9642c887e704a6)) (q (w 0x2f410c4259855a 0x1486205850a8433 0x12dc25a830908f1 0x1aa229ac1c30392) (w 0x1f3c0f34551957a 0x102c06282c28ac3 0x243a2b4c0c5102e 0x75c24a456b8646))) (q (q (w 0x8042624595839a 0x68c14744c5855a 0xa3c03786e68b3f 0x102c46f45a38526) (w 0x1ebc3e982908b57 0xb342c887a70b06 0xf3c51c45af818a 0x173e02187da8b6b)) (q (w 0x173a289c2350a25 0x59c47e460f8f4e 0x189e22e81e88c3b 0x68c3ef85850525) (w 0x7fc01f81e68b0b 0x88e31082228c97 0x188615e82bf10f5 0x11c2363c7bd0861))))) (q (q (q (q (w 0x73c16046df85da 0xa37cc29f0546 0x57c0f1874d83ea 0x88a0f1c1f90076) (w 0x1eea037c14300de 0x88e469842d077a 0x88c1da83b91281 0x20ec555835c8447)) (q (w 0x1eb62f585e10a9e 0x10c41dc83b71089 0xe0c01e87ad8f5a 0x12521c1c4eb0c86) (w 0x221400144a98952 0x1f3e0da8a8a8f7b 0x12a23e9c4e30d31 0xdac32b48138366))) (q (q (w 0x11f4238482786da 0x21fe2758706908b 0x7ca450c4eb0cc5 0x23f60d788eb841e) (w 0x27e247fc0430d41 0x57c36f49078086 0x2af4044865e8dbf 0x21c53140898766)) (q (w 0x8440b381f4923f 0x24a60b8898e924b 0x21e249bc03f0cb1 0x236a49fc1ff007e) (w 0xdac39948db8402 0x256601f86469283 0x237a4e8c4e10edd 0x28f646d89f9914a)))) (q (q (q (w 0x29ce46f88a511d1 0x16ea53dc201142d 0xc8c4684a8b86d6 0x196c205864c9537) (w 0x146628c86ba953b 0x16443db825d03d1 0x1a5c15c879a957f 0x237c3fc87ca959f)) (q (w 0x190c274865295ab 0x2b96202842e95b7 0x10e62c880b50871 0xbca111c0c50445) (w 0xa42179c16314be 0x9c41364a5f846a 0x7a41678aef82be 0x2bd6156856895e7))) (q (q (w 0xa4a57cc4e90e35 0x16642c482cd03c2 0x2bf60b7899a95f7 0x2b3a580c2b500dd) (w 0x88a581c2cb0f96 0x95c57342238816 0x2afc4294b0584aa 0x50409f81ea957f)) (q (w 0x202c2c884ee9613 0x32a277c5470f4e 0x32e03885150a7a 0x18f228ac8210eb1) (w 0x110229ec1290262 0x13c35b482182f2 0x13945114b0b88ea 0x24ec1f84a2389d2))))))) (q (q (q (q (q (q (w 0x13ac344493b87e6 0x1d44271878e961b 0x1f4c344475190ae 0x1e5c20587628fa7) (w 0x2c3e274872e90af 0x179a588c1130d09 0x103434245e78346 0x2c5640785069627)) (q (w 0x2ab258bc1cd02b9 0x274c35a4aad89ca 0x2c6e05b80fc9633 0x2c76206880112ad) (w 0x2c7e38f81a30f25 0x2c8639187db0d75 0x2c2e35a8b0b0d75 0x1c7a591c0430d45))) (q (q (w 0x288c35049d793ae 0x25b42f5842c964b 0x66c24d889c92db 0x2c9e316888a913b) (w 0x2ca633a812f0e65 0x2cae08f81190ccd 0x2cb608f812f0cbd 0x1972338c6710cc5)) (q (w 0x19ea597c1190226 0x2cbe597865f0246 0x572598c78102b9 0x13843974b338ebe) (w 0x1946328815c966b 0x2cde4e681d31301 0x2ce63cd84170d2d 0x2cee33c83d50eb1)))) (q (q (q (w 0x1d263a484e70ec1 0x2cf63ac84e70f21 0x242a59fc03f0c99 0x48c34b43a38746) (w 0x2d44584b418cea 0x17562ea89d29163 0x3bc07883b100fd 0x3c6006887081df)) (q (w 0x1da21d8c89304d9 0x2d447348939642 0x20f6021883c9643 0x2d0e39181a30f2d) (w 0x1b1e021836b0d8d 0x1e645a2c4e10f19 0x2d2654b8602968f 0x207c41d8ab703d1))) (q (q (w 0x27cc55bc6170c1a 0xdd44474b4b8406 0x24061018900969b 0x2d3e0b7819708d9) (w 0x5723f4c7e903cd 0xf543aa4b518d22 0xdd434b4b538cea 0x222c3b24b558c7a)) (q (w 0x1a4c273868896af 0x19941ea871096b3 0x26de24e89b68e23 0x2d6e32e83d50d11) (w 0x2d7604e8a690211 0x24324f2c17913c9 0x138c0154b5f813a 0x2d8e050810896c3))))) (q (q (q (q (w 0xe3c5244b65808a 0xd460ee835096cf 0xc5a575c1df15d5 0x944044431788a2) (w 0x262622489888113 0x14d203dc44b00f5 0x50c10d45358296 0x2da621f84cc8437)) (q (w 0xd6a089c1131639 0x34c4ba4b1d86da 0x74c0ae49758142 0x2dae24e877083a7) (w 0x68c58f82030ca9 0x1f261b787c896db 0x10b25b7c17b0005 0x43c3464b718816))) (q (q (w 0x253e176894e821f 0x18725b9c19b0525 0x80c3e4461d82a6 0x2dd61c783fc8f93) (w 0x129a5bbc4110585 0x157c0b244a78566 0x50e0a1852f8a5e 0x50c223844b0591)) (q (w 0x7ac0e1823702fa 0x68c3ef85e70526 0x152c40585ff0ae6 0x10c2e780c50a8e) (w 0x5f62e786ac8287 0x8de5958b2d0d49 0x7aa164c12d0c8d 0x1992223c1e514f6)))) (q (q (q (w 0x16622afc70d025e 0x12446a45e7952e 0x66c152887891ab 0x2de6151829f14f7) (w 0x1f2a2b7c56f0599 0xb243334b7b8a3e 0x2c4658886a48593 0x19ea589cb130e51)) (q (w 0x2c465888129023e 0x2df6397811f0d65 0x2dfe39885ef0e51 0x1ffa5c0c5950425) (w 0x28fa3ffc45b08ba 0x4cc53a45b38b66 0x1cdc20b86849707 0x2e1e1d588fa970b))) (q (q (w 0x2e26098812f0c75 0x191a5c5c625083d 0x14f629e8685024e 0x1ac6358811f0e59) (w 0xa4257ac80b15e9 0x16642c482cb0f7e 0x7dc0ca8a268f7f 0x5c1e54b8d83ea)) (q (w 0x1f2c1008814971f 0x2e4610084b4902b 0x2aea5c9c49b0c3d 0x66c2884abb83f2) (w 0x22604485508a23 0x1f222a8c49d12e5 0x25446a47c9807e 0xb9c1c688ba91ab)))))) (q (q (q (q (q (w 0x195c095867492e7 0x2e5e10685fc972b 0x1e7a496c20d1259 0x2d414842f785ee) (w 0x1c1c48e86f29733 0x16cc4e94b9b8e16 0x1e5c4e987688b67 0x2be657c86f2973b)) (q (w 0x21b6149858310d9 0x1ff25abcb570ec5 0x2d5a5cfc3230346 0x20944208b9d07e2) (w 0x171c0c185529743 0x273c05581bf089a 0xb2c2858397070e 0x4400683ca8b8f))) (q (q (w 0x1cc449a87369747 0x24d639986850e52 0xfc2039c0730b8d 0x2e8c3f24ba5818a) (w 0x2b0656086fa974f 0x2ea638284e90f15 0x2eae3b8811f0e61 0x16ca5d6c11f0e51)) (q (w 0x27dc5cb45b3818a 0x1dcc3b8864f055a 0x4c43944b978e56 0x4c432a4baf8c9a) (w 0x243c407888a9763 0x1dc455a86ad055a 0x2ece39587730eb6 0x2045dac5d90f7d)))) (q (q (q (w 0x2eb65d686aa976f 0x274a5d5cbab0d69 0xacc5784bb9900a 0x2ef61918bbb8176) (w 0xab442089d30e51 0x15c63ef85850ae2 0x1cc409889fd0ca9 0x2d402580030ae2)) (q (w 0x25408481050076 0x4bc4f74571821a 0x26bc39445858ce2 0x1cc40978672935f) (w 0x1ccc1b58432977f 0x12843754433898e 0x60c368877f072e 0x190444585210a1a))) (q (q (w 0xa321cbc2ad0156 0xe5c399888b093a 0x274c19183ed0866 0x217c40285eb0b36) (w 0x10b42f188250bc2 0x1ca41568b56872f 0x131e4b486348867 0x18be3b2862f0865)) (q (w 0x171a48dc20d1235 0x2e94156829300da 0x1b3c39880c50f5e 0x201441283970d6a) (w 0x178c2cd854f0a46 0x171e21685eb0bc2 0x1adc1b584c71115 0x10aa263c2ad023e))))) (q (q (w 0xdac0024969900e 0xc8c26387330d4a 0x1631785c71756 0x7a2263c03f0ff9) (w 0x15ac35b45c78dbe 0xa344e9456b8eca 0xa3642f88050646 0x157c09889fd0c89)) (w 0x6df8e1a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(2,38884340833229220898926449596887121979),(13,12215115830),(18,100957481266341228285886534),(21,1753174),(22,309519165923712737481087778833),(23,309519165923712737481155018784),(28,111611974123661),(38,14020088496554242351149),(39,13577366650333239771233),(42,15089733922307694649371),(48,133604757168309),(55,34456821090472030252523530),(57,284378989985798848779419333305396402693296112412147744),(58,127242468005662085500534803),(60,11806479192865420779552),(61,307042076882487431396084695084),(68,7896026205551489114135),(84,106390084321065885076029457),(85,114859759342597481028821024),(101,205517995937372218446829543434),(119,56826155070416369027842188),(120,1094477526070509711),(123,19949416053143706691321866),(135,702614320642777113),(137,3579078221848289452046),(161,264949999373044715355489173535),(162,252565762575990229080561827850),(166,1271288134118283426971757827006145081196797986),(167,14905419600110310195234),(176,411078048925814595148352666896638757109794),(178,1324114369164148775),(180,96218677321873),(189,1040432681274704047),(190,86444025705968874176241696),(192,1288112508703596570),(200,127008761110697),(201,128104850071694),(208,101167352119471),(212,10994520702001000833034),(213,127005405601937),(214,10994736881380184383498),(219,8707921672960638042284),(221,1053944579131490446),(226,212523165492200682788326650029407069528578917757329434),(233,1067478468093370536),(241,3288653839),(258,117269494144196338226946082),(260,37781330205425513064038426),(267,1022604971449958754996294475818),(268,14351864159359312584731),(269,247607957310063223078939590666),(270,11585073225236054728730),(272,127008761045161),(273,37782510941182860168790047),(283,86871619936289),(286,8671010157771131052174),(287,1094503917570875561),(289,9003105606939157643476),(290,14942272563556993196059),(292,102816485294234),(300,37781330205429361757511722),(309,133603213639863),(318,247605237042488134778759692312),(319,824258249557745814),(321,1094498968896454834),(326,124825575853866127322488891),(331,103915862737067),(353,1032515441575152628765896966170),(355,309514329630138465305336471574),(356,684626314707599393),(366,1445673074652561425),(367,14794739153262386675778),(375,1094503917571203273),(377,31133049948863736691679246),(378,1468229559387750471),(379,601708682971479263127449272524),(386,64987511112390551940628494),(393,127007083249801),(394,125359158403281),(395,1094502817254269082),(396,1094503917571063974),(400,237499880882190),(402,240188176272891670371462545434),(404,12175328519691929477130),(407,128657559011482),(412,183624683593798),(413,500184299868538469886584078382),(417,129207784546474),(418,12765583798204147130397),(420,101167352135847),(424,1941645),(441,111234162421339913628229664),(443,1712272),(444,133053122068510),(446,11806208973589042167833),(447,133606435258599),(448,122105197422654854925770786),(449,6715263414508770820127),(451,12470512451469814947858),(459,2535583483127760627118912890691616),(462,1058448728716075162),(465,8966099523852983263413),(467,7859263338288086687922),(470,1094498968695120022),(472,968389380955103382),(482,119861331779735),(495,1026938926232289433),(497,29319845722916825407553568),(499,1094478076094898330),(501,8966135552647921811606),(503,127006881423459),(524,2028478672963555933725056765018140),(528,14832844956),(529,34154552751076428336021521),(532,1445717609303212064),(537,114856586921469712085499963),(539,34155733486830477711441952),(540,1445740694684819470),(541,194621209362531),(542,282280554095039643588122443794),(544,15705358563),(545,16242229475),(546,16242262243),(547,11142545051387255144486),(564,10551785325185745502233),(572,1621353597059530792),(575,128108541313191),(582,10551929453568162258970),(583,1058449279075868826),(595,11585118260681968443421),(596,1058458625931321514),(597,15906717868),(598,197919140020263),(599,13577366650333239713840),(600,1589803657770450970),(606,1504313885569458273),(607,1094492919501881527),(610,309519165923789298674753200160),(611,2951812344557387202577),(620,1675403390463148084),(623,134706416476340),(630,1751962934055714870),(631,86742825904327642453377050),(634,1094503917570736158),(635,128651182694475),(642,29319845686869884500394001),(647,1751936541212688394),(648,1860080661596823626),(649,282280555164973319511150526504),(650,14362787964),(651,14315123789751604543522),(652,981871586695684126),(653,1842008533760098314),(654,15089887040847405711394),(655,3023169),(656,14020088509750865256508),(657,3547451),(658,37783101309053563839332412),(659,3219725),(660,3481873),(661,3514641),(662,3547409),(663,252569993152190513141984321570),(664,1630361895557619754),(665,12802603372845937917984),(666,13578424996245335941165),(667,3186967),(668,3449113),(669,3547417),(670,85771571437601),(672,3416349),(673,29319845736440270149992480),(674,3023135),(678,3514655),(679,3547423),(680,15385147571206445949020),(681,14794739135668052885538),(682,14499591248083033849922),(683,1765473732937826358),(684,1837531326975754294),(685,133606032556210),(686,3186983),(687,837753100084658209),(688,1292559484488859662),(689,3350823),(690,3186987),(691,3219755),(692,8458542304514273450104985848602655),(693,104580126888711881933684795),(694,3350827),(695,19647258394225192691089440),(696,318540521261995316722881876552343303356449),(697,3481903),(699,34155991687194967395319822),(700,264949393987766175309473579026),(701,1053925882802675799),(702,3383607),(703,3547447),(704,981870487116439579),(705,3383611),(706,1035927980054683681),(707,123315045737123898500644930),(709,37783211994004011390222362),(710,3350845),(711,1089954680358510679),(714,129206173704365),(717,3547457),(718,3187015),(719,11585037196439035723823),(720,3219811),(721,52174511276858908223245567086349860904),(722,3219787),(723,14942313105852063088706),(724,15052993570294320398402),(725,12987070839973862924320),(727,3732416480631746550397719739105311),(728,55497419007053436558229601451265015874),(729,32342160285472444234817567),(730,1585386373430124576),(731,11585118278274758623261),(733,34155991763780352531103776),(735,3481935),(736,3514703),(738,282280555275775397087943393298),(739,91282459710525253729247246),(741,2892119),(743,10551947470166701637663),(745,1022603762376592208827599511626),(746,1292591923102179354),(748,3514715),(750,1044962122311065775),(751,102266997989527),(755,1445717609303179296),(756,1062978719844090060),(758,824256049930616982),(759,1558304301049856026),(765,8929070911221921120426),(766,37783101309053563100954672),(767,3416427),(768,3948044635120968810538),(771,1058448728514674830),(773,32342160285460896812359702),(775,15237420464888927748127),(776,3481963),(777,1053945129088696474),(781,35365286459720864111280180),(782,8929061902373466005673),(783,34156139261156903793066016),(784,6973711533059362496566),(785,101167351906343),(786,133605831188693),(787,11142306355109513519118),(788,2951812335760220307470),(789,2730433392477196206094),(791,579421829454849884117629861947),(792,87971601694747),(796,7674566194725924225164),(800,11806479192865622130720),(805,1360122824748253201),(808,810742502202146832),(816,716158662750642318),(824,126456052252696),(831,1058470170803519662),(847,134155989614649),(856,125904685375521),(862,34156139337730741036646417),(867,34155733468806181718056982),(876,8412701696994047139994),(879,837756948375355425),(881,123616834470152191827386402),(882,10551929453568162258958),(883,282280554205729115229634494482),(884,1026942225639629000),(885,289712427268365146958739079202),(886,133605831139541),(888,1026942225236975816),(892,842272098311438490),(904,7896044216647773003834),(932,126458468679770),(934,96768164479022),(936,16242229462),(964,98967590600828),(975,1094495120471548102),(976,13429788191944845393964),(977,95667176218673),(978,1504264404458881094),(979,3383583),(980,2629919),(981,1445673074652561430),(982,3579060207449847095310),(983,10551947470165694996502),(984,1292568830941724704),(985,837722313356206107),(986,1094503917638443206),(987,3383599),(988,12986944725439260139551),(989,1589788262728417302),(990,842268248410013742),(991,1059731987518848873676346228762),(992,3023183),(993,103366643630123),(994,1094477526137757846),(995,101167352111254),(996,4612194984013112664081),(997,11806425149669892284448),(998,981870488190722141),(999,1058448728514674833),(1000,702623118883528763),(1001,133055269535772),(1002,100617260548135),(1003,871575681013843624000693739608),(1004,1292583126337929242),(1005,10551947470165694996494),(1006,86441775180659589822799886),(1007,11142315338119512449038),(1008,10604380193),(1009,127558852591791),(1010,968374535870169230),(1011,11806479192865622130736),(1012,14508844018487257410519054),(1013,10551974489564368805902),(1014,118211594469399),(1015,2629947),(1016,19647258394216945615552526),(1017,3121505),(1018,968361891486449817),(1019,3514721),(1020,2892097),(1021,1445708812874547232),(1023,3874280170224311721998),(1024,1292586425543950368),(1025,3121473),(1026,3383643),(1027,2892123),(1028,2842939),(1029,3416379),(1030,2580767),(1031,3121499),(1032,1873550777474744352),(1033,1058458625931436205),(1034,34154552733070276633559054),(1035,1414228693312036890),(1036,2028456387322249135360833805762570),(1037,14362787904),(1038,117659959279646),(1039,3547439),(1040,128658095661223),(1041,1040432131183337622),(1042,3416445),(1043,9664471121),(1044,14315123807345938333762),(1045,16309330098),(1046,1589797059895312398),(1047,1062978718233223343),(1048,16242098240),(1049,12214599767),(1050,1094504467595583658),(1051,19647258394225192422604814),(1052,1040432131049119886),(1053,3383631),(1054,34155733468821026131673119),(1055,3579064711052024610830),(1056,3416411),(1057,2744607),(1058,127006881947814),(1059,1044962120432017583),(1060,1040432130981970062),(1061,85766269542459),(1062,8486340029205837258813),(1063,8929061886975671803965),(1064,4169450606599229603872),(1065,19647110820264355939139598),(1066,14508844000472858901004302),(1067,1053962166686457949),(1068,3481969),(1069,1914091971019407408),(1070,14631010397),(1071,3383659),(1072,11806208971939372072977),(1073,19647110820272602746191886),(1074,3023211),(1075,968361341596418201),(1076,2974017),(1077,102816753819802),(1078,19647258443769736394440730),(1079,19647258443769736931311642),(1080,1094477526070509718),(1081,247607957051759260403119570954),(1082,1058470171877400746),(1083,837756402579406875),(1084,19647258394225192691040270),(1085,819754099772031030),(1086,990912328639144095),(1087,12214730839),(1088,1508768004556062768),(1089,96218408665131),(1090,842269349196808334),(1091,96218677321870),(1092,79169199677487),(1093,14020088508102268911676),(1094,1094495120404332698),(1095,13577366650333239574576),(1096,702630265642000443),(1097,86446239720618523787264014),(1098,14430126247),(1099,8966144560948835467414),(1100,99517681959056),(1101,133055538471123),(1102,71635164107590728847581198),(1103,1094477526070542490),(1104,100065759387672),(1105,70428452361209932601024662),(1106,3023201),(1107,1094495120471548054),(1108,1094498968963555482),(1109,118211594494102),(1110,8154384215269987958920),(1111,120410617782426),(1112,10552235715935009497113),(1113,1094498968359362743),(1114,8296213655892576140887563882840074),(1115,7674741838959682371724),(1116,1292566082363932698),(1117,1053963273782313164),(1118,11806479192865420607517),(1119,4169401060405654667278),(1120,13356005721448725102666),(1121,12986944727638752886807),(1122,133605830910133),(1123,123617277192009961460531234),(1124,1292586425275514912),(1125,29319698112917294823981070),(1126,10551803340134145040406),(1127,8412683687543608795336),(1128,12765709902292852490266),(1129,29319845736440270149648410),(1130,968370137823649937),(1131,1099011914909311159),(1132,133605830877365),(1133,13577312604388260847663),(1134,986376289995956366),(1135,1585329197751697440),(1136,127005942538393),(1137,194069171617862),(1138,3579064711052293357600),(1139,29319698112917294823981078),(1140,1657386792527921249),(1141,788225053955334286),(1142,2974049),(1143,34155991763778153507848224),(1144,128105386918038),(1145,133605831123154),(1146,15503999081),(1147,1562802403186180128),(1148,1288047087694594065),(1149,14497276114),(1150,842269349196734606),(1151,819741997224288271),(1152,34155991763778151293124625),(1153,4612172457219889520669),(1154,15571149026),(1155,34154552733070276230897686),(1156,240188176272891670370858786847),(1157,133604757135541),(1158,87971601760401),(1159,12765561280205473407007),(1160,1562782060006162458),(1161,1058466873409683661),(1162,118208238706833),(1163,3579082725450802528270),(1164,100953275899622720009322576),(1165,96718234826095206831693841),(1166,309519165813032273038830600224),(1167,10551929449170115747865),(1168,133597307232307),(1169,972895727750733974),(1170,824254950418817166),(1171,1657386792259428400),(1172,127008761258153),(1173,1950076232918024206),(1174,1657386792527601681),(1175,2951812335760220307473),(1176,4169297444625050714129),(1177,1630397080600928354),(1178,1053962170041630779),(1179,1089950282311655439),(1180,127008023134358),(1181,856689267492560266759206354970),(1182,8375664079363223412878),(1183,2398346971401226027025),(1184,6510223424),(1185,118208171557006),(1186,1558361476728324187),(1187,19647258430245742634549270),(1188,12987070839973862440989),(1189,11812593834),(1190,129207784677578),(1191,118761684787223),(1192,259998239548057189669654773800),(1193,1878069771875745852),(1194,13577366650333239771216),(1195,10551947455322220896270),(1196,79169132552207),(1197,968382783818088598),(1198,8006855301971831169081),(1199,34155991687204313848217632),(1200,12765709898993713274909),(1201,118211594076303),(1202,100062068351030),(1203,118761685827751),(1204,1562802403186245712),(1205,1558361475721683018),(1206,240188176162058065397785296910),(1207,55497337877413813025728291033219399746),(1208,11806353092076122865689),(1209,1094503367077224661),(1210,73147945028910507017625755),(1211,1558361475721682970),(1212,1094498968359354550),(1213,106397794988025603334340622),(1214,15938423776683032313870),(1215,100957333674372041076719688),(1216,1094504467595583690),(1217,1094498968963571890),(1218,127008023134391),(1219,133605361385687),(1220,31738066224962816010682402),(1221,37783211944482009621430304),(1222,4612122915974116933661),(1223,127008761258150),(1224,8966180598543021744346),(1225,127008090284182),(1226,29319845686869884500394006),(1227,777500098112323837167787278395),(1228,1657393389933232205),(1229,1094477526137757862),(1230,8966135553749580988598),(1231,2028404386888390116774549011972106),(1232,1026942225773822109),(1233,10738720922),(1234,1040432681274695830),(1235,2150183021712667094620374800023562),(1236,127008090284191),(1237,127008022716505),(1238,127008157253798),(1239,981868288160776225),(1240,118761685827743),(1241,309514329630138468605683433504),(1242,118761685852310),(1243,309519165923789306921090285597),(1244,1089973376687325334),(1245,1089998115900416159),(1246,1585386372356243488),(1247,3691638735738239548982752413351968),(1248,127008023060630),(1249,125358889951436),(1250,127008090284215),(1251,27808651527886044909617178),(1252,12987070831177098764368),(1253,11812593815),(1254,1094503917571096746),(1255,11806479192865622065184),(1256,15435980896),(1257,1558304301117038618),(1258,1040450824424702118),(1259,837748699420827695),(1260,11031603344631304355874),(1261,96718234826095207838384153),(1262,1058470169796755610),(1263,1089973376687194255),(1264,15503999119),(1265,100615985512590),(1266,127005942538399),(1267,15435751488),(1268,15436791920),(1269,86871082655759),(1270,12214657088),(1271,15436529728),(1272,15436529760),(1273,1657386792259026961),(1274,15436529776),(1275,79172421288017),(1276,1661890391416995872),(1277,702630267789516861),(1278,10671562897),(1279,126458199785502),(1280,15436791990),(1281,12987070831177165439005),(1282,160949132097932079029763121166),(1283,119861130215514),(1284,126454440845342),(1285,126456052301854),(1286,12214829159),(1287,15436529788),(1288,1504264404458881038),(1289,1945617167941189646),(1290,1058472916629209118),(1291,86865713946639),(1292,1089970077414260850),(1293,837768498281513018),(1294,986391134678106271),(1295,96218006151321),(1296,102816149790893),(1297,129203219914782),(1298,37783101309053013345042446),(1299,8412557569709665771688),(1300,6899893027719043416128),(1301,98967590600768),(1302,100617260753049),(1303,1094503917638443174),(1304,101716571013289),(1305,118209782366383),(1306,837765749569536142),(1307,119857237205085),(1308,1585329197751664672),(1309,8966135551550222180502),(1310,34156139337732941200875552),(1311,1504261105521393734),(1312,1504261105521393678),(1313,96217939001494),(1314,118209245339802),(1315,986406528444915871),(1316,14430126223),(1317,986391685037899935),(1318,1630427866926506026),(1319,8633787863964255625246),(1320,127008761053359),(1321,96768768680081),(1322,792729753094504593),(1323,115459191160925),(1324,472934040799199271),(1325,126454441336862),(1326,990912328639144093),(1327,11584825526706659303450),(1328,129758144315435),(1329,1288055334098952214),(1330,1089973376687399062),(1331,126456320155706),(1332,12349530255),(1333,37783101309056312685330464),(1334,13356005721448725102634),(1335,716158662817300544),(1336,702614872478982169),(1337,4169450606599229636640),(1338,824246703410593945),(1339,101167352111263),(1340,1094475876803190950),(1341,57128054056024804384047118),(1342,1058442681200779430),(1343,968375087236792473),(1344,124806650757288),(1345,8412557571359201657000),(1346,1099011914909573335),(1347,990912328102273181),(1348,68915671624569631903293594),(1349,4169432588352093552672),(1350,1094478076094898346),(1351,8412557571909225906343),(1352,127558852731046),(1353,1053969871388991654),(1354,240188176272918693068134367257),(1355,1932106369059192864),(1356,100617059385486),(1357,12765709907790813421594),(1358,981863890114289680),(1359,1040432681274720431),(1360,117658348314654),(1361,1040418382992457758),(1362,8523364137141049614495),(1363,124806986391724),(1364,8633760842366491402264),(1365,10551929462364255281166),(1366,15436529779),(1367,16242229430),(1368,126458467868762),(1369,126456320385082),(1370,119853948862539),(1371,13614161041142954975246),(1372,128658296430698),(1373,96218407903275),(1374,963870386016215063),(1375,6510814431904284138174343830298638),(1376,126458468417626),(1377,119858982183002),(1378,12214755424),(1379,7896044219949998620695),(1380,100953939833753197487767566),(1381,98967590600800),(1382,1035926881885814886),(1383,85769423691837),(1384,34155733486820580227538966),(1385,1504242962169978911),(1386,34155733486830477442932768),(1387,8966176069101918019757),(1388,86867861430287),(1389,126456052187152),(1390,8966176086146227331247),(1391,11806425149670160719904),(1392,11806208974138932191257),(1393,129207784399023),(1394,1585388571379499040),(1395,1771099121151472033814),(1396,16242098231),(1397,9664077871),(1398,11806970107764993884208),(1399,100615380738087),(1400,27808651491857247890653210),(1401,6491118844266153468700924303376398),(1402,1032515439619671655611617468447),(1403,122408351372412926619615298),(1404,126456320933946),(1405,1059696320886729280101571313679),(1406,8966158054153451397289),(1407,102815075917981),(1408,2535583470735090244818513565016074),(1409,11806618804453869215776),(1410,2103176548773827706911),(1411,747805852612901954708832616486),(1412,166029410197518),(1413,13577857608666743316510),(1414,117658213605404),(1415,15435563063),(1416,86871888371745),(1417,981870487184056384),(1418,1562817797959811164),(1419,1026919682966642856),(1420,104580717184511244448808986),(1421,10551803340134145040398),(1422,1504255606821888014),(1423,1053944574902657067),(1424,46849454574777929994330134),(1425,837756396002205711),(1426,129204831371294),(1427,15200680128819680215100),(1428,83570400698401),(1429,83569393541151),(1430,711652310518341665),(1431,711654513232846881),(1432,98967590600816),(1433,981883686357368922),(1434,15435980864),(1435,1094503917571096749),(1436,85769423954013),(1437,963853891463290969),(1438,15436791932),(1439,981863889644150799),(1440,702645112270495777),(1441,1053944575707963435),(1442,15435980912),(1443,16242229360),(1444,1634868793652740128),(1445,34155991790795351010713614),(1446,111225787599529899735777297),(1447,1040455771018895529),(1448,810742502202245148),(1449,963853890657984601),(1450,702640713217220636),(1451,114856586921469712085499964),(1452,126458199769116),(1453,7895909108658951888924),(1454,101167351988383),(1455,100616052662417),(1456,1753203),(1457,968374535937319054),(1458,968374535937319057),(1459,133605361377423),(1460,1099011915513651410),(1461,1053911039865626720),(1462,70729023284802011896602667),(1463,1040432681274703918),(1464,12987070831177367224352),(1465,1414224295265525786),(1466,1094495670428688586),(1467,1032515441575152628214060523546),(1468,463043377573595008880301309966),(1469,13614206068893428342816),(1470,1035914782559707169),(1471,12766200861172085293082),(1472,1058456974986117264),(1473,824246153520562329),(1474,85768417288256),(1475,121510465020114),(1476,684626314707607585),(1477,1094498969097814220),(1478,68915671633582329186009230),(1479,118761685573782),(1480,13577312604388730609711),(1481,71633024136651145304473632),(1482,684626315714240545),(1483,8633724813568331448379),(1484,1414215499172503602),(1485,460568704576237018929451892768),(1486,12766200861174904094746),(1487,32342123342433154566053902),(1488,126039150752886889338339354),(1489,14497276047),(1490,12765561280206010277919),(1491,972895729294237850),(1492,128658296979562),(1494,981871586695659553),(1495,981863890114265121),(1496,8633724803123037872161),(1497,70730203939509411129294907),(1498,859185701154617269142688104474),(1499,859185698018648258062359674903),(1500,1860045476150861850),(1501,37782326473734976247775261),(1502,37782879880570133010530333),(1503,1053925882802741281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff657080850f55 0x107a5d5c8170585 0xfb25e0c2e105c6 0x68c2cf848b1242) (w 0x217c40285830646 0x2ec65d887709243 0x2ec409789fd0ce5 0x19bc095864e9763)) (q (w 0x148c2d1412b9712 0x2e2a5c4c59b0c82 0x26464c8843f069a 0xebc291881709a1) (w 0x143420f8637074a 0xebe202849b069a 0x16442c985831755 0x2e2e1388640902f))) (q (q (w 0x183e001860f0b21 0x1fbe14887ef0c81 0xa282c36d0a09 0x24445d24bab8086) (w 0x13a437d4911818a 0x20ec1768a3e9787 0x222c1bd862d078e 0x248a1e3c36b0a4a)) (q (w 0x178c46f492381ce 0x222c490862c978b 0x2f261858988978f 0xc941cd83670c35) (w 0x2ca2192c323072e 0xdec192810d143e 0x13543b9874309a2 0x222c10a8239093e)))) (q (q (q (w 0xc148850d0a16 0x20140d185230c5a 0xc8c4e98af10bb6 0x1cc14843258976) (w 0x178c2918ba10526 0x237c3f988df0bd6 0x1e4c3b88bb100e7 0x12ec40b83250d9e)) (q (w 0x17161b385c4864b 0x20143fb83ed085e 0x1baa5d8c5910b32 0x19044e780ab0306) (w 0xc8c1cb839b1762 0x1434285849f0942 0xe541b185c4893f 0x20143fb83ed085e))) (q (q (w 0xe5c24f862d0c6a 0x1fd459443958646 0x1b443bf8395021a 0x25e224fc3b30ee6) (w 0xf2446080a1086a 0x1494316837b10be 0x12ec191849f1116 0x12c330449f8516)) (q (w 0x80410680030caa 0x4bc2b886728943 0x1dc41b584a11366 0x2d4063849f0f26) (w 0x1caa192c3b3064a 0xc943998731078e 0x13c0c38bc8864b 0x1784306888f0856))))) (q (q (q (q (w 0x1cac24e828d06d6 0xac436187330e62 0xc940c3c2ad055e 0x1ac148428d88ae) (w 0x151c3d783950a46 0x31457a811f0bb6 0x1b443bf86b70ad6 0xecc1e387330976)) (q (w 0x47c40b80728563 0x1e4c39886b5018a 0xfba039c4bb0d9e 0x28fc242804f05da) (w 0x18cc41d885f10b2 0x222c24e836b0c5a 0xac4039404f8646 0x61c14682b19766))) (q (q (w 0xecc22b84211322 0xab44f7428d880a 0x127458a89d2872b 0x2844918ba6878f) (w 0x26cc106865287df 0x271a24fc10d026a 0xdac24f89a3016a 0x66c3b7878d0e5e)) (q (w 0xc9400d849509d2 0xd041a6837b080a 0xfbc47d83a5083e 0xfbc1ca828d0842) (w 0xac2192c421051a 0xa1c53f42b18766 0x17ac1058b88872b 0x81c1b588df1366)))) (q (q (q (w 0xdac1ca82371366 0x1adc35786ad1446 0x66c2658911164a 0xd341a084950922) (w 0x23ec1bd83a5083e 0xc9425d84050562 0x222c40789d28563 0x1bc45308910893f)) (q (w 0x127c03988fb06f6 0x1a9439580c5075e 0xecc158872d0e66 0x1ce1928bc1080a) (w 0x107c17883330c35 0x18942d983c70736 0x10142208731000a 0xdac39787250976))) (q (q (w 0x1a94062872b0e66 0xe5459588de8563 0x253440284cb0bc2 0x23ec1bd86f1174a) (w 0x1cac27486f50562 0x1cb439986a50e5e 0xc9403982ad055e 0x10141d9828d1782)) (q (w 0xa36405856880e7 0x21456842af8a8e 0x293c35b42b18232 0x237c4d48bac85e3) (w 0x264421986350fee 0x1cc3b284050eb6 0x81c53085a2864b 0x273c32084330416)))))) (q (q (q (q (q (w 0x13a42cd8523104a 0x1d7421785eb0bc6 0xe6e39482ad0eca 0x2ebc4d78ba30c71) (w 0xd341a7839b021a 0xe94378841f068e 0x1d7c25d840511f6 0xdac5e083250ec2)) (q (w 0x1ce03987650eb6 0xc9608f88f7121d 0xc8c19289a90d75 0x1ddc4c8836b0f2e) (w 0x1e6c39b8769080a 0x28cc001432580e6 0x1e441f78a0c8737 0xebc48486ba875f))) (q (q (w 0x1ddc47d836b06f6 0x1cdc3b484050842 0x1ce19280730f36 0x1dca002c0051765) (w 0x2f1c3b8432596d6 0x2c9c59443af8ee6 0x128625d83971242 0x1cc4100812f1365)) (q (w 0x12843c9867306d6 0x12860c383af875e 0x18c22b4c62f0eb5 0x1dc424f81350092) (w 0x2ca22b8c773172e 0x25c22e2c397009e 0x17ac2cd873104ee 0x1e4c339836b0856)))) (q (q (q (w 0x2a9400d85710b8a 0x61c250800309fe 0x26441f280050ad2 0x12ec20283b308ae) (w 0x61e0398421079e 0x8541f688090b3d 0x135426684cf06f6 0xc8c490862d0a16)) (q (w 0x12863958771055a 0x128415685710005 0x2d942c244a18e56 0x15c6086812b099f) (w 0x2ea42cfc4ff14ed 0xebc0018571072e 0xf3c25d8405055a 0xec5b143af87ca))) (q (q (w 0xe5c45f810d0b0a 0xebc39887330646 0x110421084bb0942 0x1cc1e783e5030e) (w 0xf3c2028569080a 0x10141d9800500e6 0x1603983cf0976 0x258c41b84cb0fa9)) (q (w 0x28405a810b0076 0x13a44e786fd102e 0xe5e156876f0402 0x13fc2748a770035) (w 0x42c022864e875f 0x66c05080b5127e 0x273c24b86fd102e 0xc100839709d2))))) (q (q (q (q (w 0xe5e156876f075e 0x4ac2748b650df9 0x1dbc3b98397021a 0xe5e20283e50e56) (w 0x298414782530b45 0x19042868183038e 0x11342cd8523104a 0xf8c4c585eb0bc6)) (q (w 0x15c41d7c2ad085a 0x125e1f283cf080a 0x2843f280e70211 0x1143d181e88943) (w 0x128401d835d08c2 0x1ccc1b5859f0006 0x178437a881f1076 0x101421684e90bd6))) (q (q (w 0x15a63978073079e 0x43409684cf0c8d 0xe5c24b86670ad2 0x141f284210976) (w 0x107c1a68341030e 0x1d92096c0730756 0x1bec2cf80030402 0x4bc15684e907c6)) (q (w 0x19b439487610eb6 0x61c1e78405025a 0xa096c07307ca 0x1dcc10083978342) (w 0x273c32081f904e2 0x45c3fe88170dfa 0x1ab433782ad018a 0xf94202875b0e56)))) (q (q (q (w 0xd041a683ae892f 0xec21d7c405079e 0x2041bd86f509fe 0x1cbc3d78ba509d2) (w 0x20141d787290d4a 0x10b42f585e10a9e 0x140968497046e 0x12ec202818707ca)) (q (w 0x1cc1d5841f079e 0x4b629385f6800b 0x1e4a0c3c36b0ec9 0xc8c46043ab8ad6) (w 0x5f60be875a875f 0x9dc0568399070d 0x146c38580810b92 0xec17687e5079a))) (q (q (w 0xdec3cd88bf0f4a 0x31406383ed0d76 0x2e7419180b50192 0x1b5425d83b30f2e) (w 0x17ac29d87690e8e 0x10b42f088051076 0xf3c1f28679025e 0x189c25c40c7880a)) (q (w 0x1284001803b0402 0x28d43c440c98b3e 0xdec0b9890b124a 0x2e9401d865b0006) (w 0x224c06288f90b9e 0x1e6c1b580c90d76 0x153c40f84210ed2 0x21642f088050bd6))))))) (q (q (q (q (q (q (w 0x1c2c097842d0bca 0xf9433c828b09d2 0x26443c883cf080a 0x1cc3bb8737018e) (w 0xbe41ef4005800a 0x113c228890480e7 0x3265df8770818f 0xbe605d82ab15e1)) (q (w 0x1cac34681110d59 0x28c4da41119622 0xf7e10a84b08733 0xb2609582c90e55) (w 0xa24bc7d10e65 0xdac59444b1908e 0x1332267c42d0856 0x149e2208ba9128a))) (q (q (w 0x1c1a2b4cb8f10e1 0x2b7a2b5c67504ee 0x13a434945719006 0x17161148a268b3f) (w 0x32a317c9cb1325 0xd6c1f689d30042 0x10bc2f0883b100a 0x1a7431f832306da)) (q (w 0xa7a010c6b50d4e 0x1952065c2a10b8a 0x141628280fd0baa 0x17160bc80a310e1) (w 0x1c5408f86df0d45 0x2841f545d58e1a 0x27b2318c3ef0456 0x27c45be8a0b023e)))) (q (q (q (w 0xfae1e283ea8c67 0x1e4a31cc0cd10cd 0xb14447469d86d6 0x217c3fb860d11be) (w 0x1832162c36b0c06 0x6a444780271772 0x10ec2f9856d0dc6 0xad416288c10912)) (q (w 0x13c24e836b056e 0x1c3438f87150646 0x1b0438e87170e46 0x2a020d4c1df08ae) (w 0x6bc27e847d049e 0xa7417e87e301d6 0x3ae26484cb053e 0x5740bb847d1525))) (q (q (w 0x113c07582bd057e 0x101425d81a911f6 0x6a617e87e281d7 0x3ae075856d89f6) (w 0x2112282c5050041 0x5dc23945f382d6 0x1407586af85fa 0xb142fe40eb8842)) (q (w 0xc1d7820106d6 0x1c8c386871f0e2a 0x21a43e546cf8e3a 0x1cac3b9895d075e) (w 0x1a7236fc7770ee2 0x1a761af835d0646 0x1f844f585050dbd 0x101405a80e700ba))))) (q (q (q (q (w 0xebc35b450581ba 0x298c378c6bb0d6a 0x17ac2f0854f10be 0x3bc08686df085a) (w 0x27c00380030a0a 0x171452483cd0102 0x270c18a834f05fa 0x18447d83cf07ca)) (q (w 0x3ac21a86cf089e 0xc5620280050842 0x1c143c982b10ce5 0x3f401086ac8563) (w 0x176c3f089eb0a9e 0x2d407383f100ba 0x1c14f80dd080a 0xc4d489931746))) (q (q (w 0x1dc4064842c800f 0x32619287768043 0x121406482370859 0x18442f080210646) (w 0x3341f885d7100a 0xf3c1f2829f016a 0x107c1a3834f000e 0xc541bd83a50996)) (q (w 0x108407584350d9e 0x2c62003c405000a 0x11c2010c9d30562 0x2a0423e82fd02e2) (w 0x1b3c00382bd057e 0x10840028405086a 0xf942e9400781d6 0x223c51e860d0abe)))) (q (q (q (w 0xc8c100836b093a 0x1c3438f87150006 0x222a073c71d0e46 0x27dc26342b18ae2) (w 0x1dc43b9864f0646 0xbf44b38472862b 0x8040218a04864b 0x1dcc4ae86ad0cde)) (q (w 0x298a242c72b0dfa 0x1adc33a84c7810a 0x45c24245058e0e 0x121639586ad0cde) (w 0x8dc21688070041 0xf3c05a80cd090a 0xec4b683148043 0xa84575810b0336))) (q (q (w 0xc560868135013e 0x10c568825d1591 0xdac0af846f1616 0x9743e1844684bb) (w 0x153c41d88590a0a 0x17ac2f085e5103e 0x43418a8485085a 0x1714001802101de)) (q (w 0x23141a7840505fa 0x22ca010c3e5079e 0x11ba077c22b07d6 0xbf40ae847d02e2) (w 0x23141928021057e 0x189420f82e901ce 0x1420280eb000e 0x2eb44fc40078842)))))) (q (q (q (q (q (w 0x32c23a80cd11d2 0xbf40bb85f308e2 0x10d449940218ebe 0x5ac110885f03e2) (w 0x17f4599862d03f2 0xa9415e82bf16ae 0xdac3b1849d0042 0x18e44d740218eca)) (q (w 0x843708a3d175a 0x1d8c3b2849d0eb6 0x1c3b487130e52 0x1e2108005080a) (w 0x2912010c0cd1285 0x13a437940eb819a 0x97602584a08443 0x217c3d2845f075d))) (q (q (w 0x47c46f85e11076 0x39c110825d0d46 0x1c7419184050e1a 0x1c6c38a87230e3e) (w 0x18b428882a081cf 0xc8c1e38507016a 0x17843eb4221893a 0x149c1e2880513e2)) (q (w 0x9761e78441099a 0x6fc46f82cd0e55 0x5740b480f70fc2 0xb54038819b004e) (w 0x217c3fb85250912 0x18d415282bf0b36 0x141c11086370c5a 0x127412e84d5078e)))) (q (q (q (w 0x283c0ef832313ea 0x110446283e51752 0x10bc22d8b7c80e3 0x16fc2f08a3f0966) (w 0x201424e836b10b2 0xc8c1f689f50bae 0xdec4f88ba902d3 0x3ac03888fb141e)) (q (w 0x1104312841f05d2 0x1084003800501ce 0x28f43974071880a 0x2ea42c284e9093a) (w 0x18e400d8a0f13ea 0x27d42a885e28443 0x23ec26a83cf085a 0x2ea40b4837b099a))) (q (q (w 0x27c41108633141e 0x101403880030882 0x1c002842101ce 0x5a61158a3280e3) (w 0x1c407780a30ad1 0x1104002842101ce 0x5a45e14071800e 0x1403887130ec2)) (q (w 0x18c45d640e7800e 0x1ca43ad8a3d1786 0x1d840028713080a 0x39c3708769093a) (w 0x110403887630eca 0x252a003c421000e 0xd04417407183f2 0xe945c340e7869a))))) (q (q (q (q (w 0x26440028af881df 0x27c0824169800e 0x33415080ed0443 0x43446f89f081db) (w 0x79c2ba87f70442 0x3b40cd80210076 0x33400184050402 0x20b2076c9f513de)) (q (w 0x9dc56a42218086 0x2d43f4425d825e 0x2c94021811f16f2 0x27bc4fa820113e2) (w 0x23ec2658ba30042 0x237a18ac19b0006 0x8045968b250442 0x3b44fa89ef090a))) (q (q (w 0xc202831507ca 0x39c24884950336 0xd041a6842102d2 0x1c4c880ef083e) (w 0x80459181e681cf 0xfbc265839b01db 0x5a6386819b11f6 0x23ba110c0a30f8d)) (q (w 0xc10081e508ba 0x5a41e784ff0442 0x237c1b585eb103e 0x1c3438a85d50e3e) (w 0x108400284050e36 0x12540cd849101ce 0x3bc20f8341069a 0x12fa002c0071322)))) (q (q (q (w 0x12440028813154e 0x3bc20f834d0682 0x214a002c0e7000e 0x1a82003c03d041a) (w 0x1c416740e78036 0x1a5c094877280e3 0x1bf408f86a081df 0x9c410a886e82d3)) (q (w 0x8860ba89a504de 0xa18ac00d1531 0x224350432583e6 0x10445dd4089957a) (w 0x1a4c159871a8683 0xf1e01e80fe878b 0x12e425b81c91311 0x80455f87ca87d7))) (q (q (w 0xfbe0218201160a 0xd7220fc2b90a15 0x264c5574447929e 0x2641288ae907ca) (w 0x26a4557445f95d2 0xf642d4446f84a2 0x231c19a848587ae 0xd6c570843111be)) (q (w 0x82c2df85910bc2 0x3fc429854b0f4e 0x128613b836b010a 0x237c46383390909) (w 0x16442f08ae10862 0x8cc0ae433986d6 0x86c390806f11fa 0x1e9c2be80fb04be)))))))) (q (q (q (q (q (q (q (w 0x78c0fa816b0672 0x1e140fc82070416 0x19641f78003155e 0xec0428277000e) (w 0x1cd411b84a10082 0x19dc3ba87990f3a 0x1e0c3a286d308be 0x1212003c25106f2)) (q (w 0x1e54417872100aa 0x12dc447849b066e 0xc7436987450f06 0x1fdc07d84310c2e) (w 0x16442cc859b0f4e 0x2c0412f421b859e 0x15fc570864101f6 0x1c2e1859b0a9e))) (q (q (w 0x2141ab821b03c6 0xfbc001827706d6 0x1cd411b84a10082 0x19dc3ba87990f3a) (w 0x1e0c3a286d308be 0x97a003c25106f2 0x3ec15a81e300de 0x15fc5708641059e)) (q (w 0x9dc042859b0a9e 0xf6420a896e80df 0x17ac21888df07ae 0x104003806f0b86) (w 0x1cd411b836b0942 0xde43ba87990f3a 0x94436987450f06 0x117c33b84eb09d2)))) (q (q (q (w 0x25fc18e8400800f 0x1a643b385ad019e 0x105c20a840b0aaa 0x237c1eb83d9080a) (w 0x1d143c185eb0862 0x117c33b84eb09d2 0x1962037c36b000e 0x1a6410680cd0cc2)) (q (w 0x190445e82cf0e42 0x1c22f867704ee 0x166c10dc73503c7 0x2372037c03b00de) (w 0x102c34c8767026a 0x1bc3ce425f882e 0x86c3ce406f8eea 0x1bc2e1859b0076))) (q (q (w 0x86e04f810880df 0x86c5238135109d 0x246c00186590092 0x1c57489db0596) (w 0x117c33b873504ee 0x2ba41e7846e8437 0x16643fb8431000e 0x1dd210dc7750436)) (q (w 0x101c03d433786d6 0x237c18183230396 0xd6c25b80510152 0x216429487f706ba) (w 0x165c2cc895f1076 0x9dc48d820d0b22 0x166c02481e28673 0x237c56a85eb0006))))) (q (q (q (q (w 0xce432c879d0816 0x9dc10d87670eea 0x117c33b87450e6a 0x1be0378007066e) (w 0x1bc39a812f0ee9 0x1be3cc845f0cee 0x78e13881f916dd 0x86e0fc820316dd)) (q (w 0xb3456f81e30595 0x5fc11d827c83c7 0x7a416682cf0392 0x21642b98591096a) (w 0x9f6100854b0f4e 0x5ea19bc20f0355 0xcdc50c82850422 0x3fa19bc06f0e12))) (q (q (w 0x1e9c41d8339888e 0xde6100873486af 0x10bc19e818b12a1 0x178425b84b900a6) (w 0x152c3d388590a52 0xf41ba811d01fe 0x1d143c186590436 0x1c2414387990eea)) (q (w 0x269208ec75100de 0x1c240218003012e 0x1cd20c5c75100de 0x1e7210dc775023e) (w 0x8445418721139e 0x5ec13381f9041e 0x1c2439a828702ea 0x9f222fc78500de)))) (q (q (q (w 0x1bbc1bc885514b2 0x3fc3d3859108be 0x86c3cc86d30f06 0x4740c5806f0e6a) (w 0xf541e984e70d72 0x1d441dc877507a2 0x1c242c782870766 0xcf425b411d80de)) (q (w 0xdc42f0860d085e 0x3f4034808e8317 0x62c3d3804301fe 0x17342e8853705be) (w 0x1d143c180a507b6 0x1bc39a811f023a 0x1ae2047c7750d72 0x231c3ce40a58086))) (q (q (w 0x1f2c56f85a904f6 0x1d143c185910316 0x62e3ba87350da6 0x165c256837110b5) (w 0x143c16785f51052 0x79c04180a7004e 0x29407f81e901fa 0x19dc0c587a70f6e)) (q (w 0x1b4c3a28783011e 0x1dd435c8735023e 0x296021835c811f 0x62e1b18409085d) (w 0x137a047c08f0f31 0x140c13483c90496 0x92e3fb87be8437 0x1c240bd80a30ea1)))))) (q (q (q (q (q (w 0x210c508427d80de 0x1c2413e87c685bf 0x1f1c384427d80de 0x1bc384809d00de) (w 0xdac48e879c867b 0x11d454187990e42 0xc5442385f3039a 0x1d440ba8267002a)) (q (w 0x1bc38487850146 0x1ae408f827d03f2 0x1f1c3ba8735067a 0xcda13ec06f0e12) (w 0x1bc384827d0502 0x8343cc43378ea2 0xec19b88530cb2 0x28c04e8a350d72))) (q (q (w 0x2864138826f0102 0x19dc09782850502 0x1bc384827d050e 0x146a19bc7350eea) (w 0x2174217433d8106 0xa04118833686e3 0x1bc384817304fa 0xa0450c81af0463)) (q (w 0x9f40378709050a 0xf6e0688a88866f 0x1d9c1ed89490d31 0x1c42cc87f70b56) (w 0x1e643ce83370462 0xa141438677025e 0x1dd43c2827d04e2 0x8c603787090e6a)))) (q (q (q (w 0x3fa13ec1950c39 0xde43cc43378ac2 0x1ae4049867688bf 0x1bc384811f025e) (w 0x1ae2237c7350eea 0x12860378709013a 0x128407a811d0d8d 0x8c4377808108de)) (q (w 0x12ce3ab87990eea 0x1dd41ec83d7011d 0x1e62047c2310dde 0x20411886ef0d8e) (w 0x11be23787750942 0x19dc237845f011d 0x1bc38484b30136 0x8c437784a101ea))) (q (q (w 0x9c0bf899e88bf 0x3f40f481e700d2 0x8ec2a7881f01fe 0x1a4013851a88df) (w 0x1edc53180fd03ce 0x170a250c0430f4e 0x29416782cd08de 0xf2c1ab82ed0b22)) (q (w 0x1cd436987450f06 0x4743ab83cf08be 0x1ae411886ef0086 0x68c4e787a0823b) (w 0x2c1c24e879c86af 0x8c437783790516 0x18241ab87210c46 0x145c28e82db0aca))))) (q (q (q (q (w 0x6240e4816107d6 0xb3425b82710476 0x166c40f8859059e 0x23bc21885eb0bca) (w 0x1bc38486d30f06 0xde422f87350eea 0x58611886ef0f32 0x5820c4c1891311)) (q (w 0x115c3cc877506d6 0xde44d5811c82c3 0xdac0b082310dde 0x27920e4c7990eea) (w 0x7243ab858f050e 0x1bc384836b023a 0x1bbc3cc83790eea 0xb3208ec1610462))) (q (q (w 0x5862cd82cf08de 0x20c056806701f5 0x166c40f8af280cf 0xc4423f826c8107) (w 0xa1c0e4c3cb0436 0x97c03d42db87ca 0x24dc35c848307ae 0x29446d84310076)) (q (w 0x1fdc43181e50f4a 0x6f43db883b10b2 0x165c2cc847708ba 0x2b544af8a190b22) (w 0x9c414082850f96 0x1d141e582ed0392 0x1e3c37783790e6a 0x19dc3cc877506d6)))) (q (q (q (w 0x117c08e875105b6 0x72603787090462 0x10c0b085eb0861 0x1d143c186b9011e) (w 0x1bbc1bc87350da6 0x19dc3cc877506d6 0x117c08e875105b6 0x23e03787090462)) (q (w 0x9b409a8975109d 0x24dc13887e50212 0x20c16782cd0076 0xf3c21885eb0b36) (w 0x1d441b5808f0392 0x1c243cc8379023a 0x1bbc39a877500de 0x1962037c45f0462))) (q (q (w 0x4c435c867713fa 0x1cd4037811f025e 0x6d4443406f8eea 0x476021862a811f) (w 0x2b7a0e4c36b107d 0x34c20042318572 0xb6e20583ec84bf 0x11ca188c7c106b9)) (q (w 0xa6c0fb435782ea 0x25d4136437984de 0xeba1f5c09f04d6 0x1f643ed445d91da) (w 0x16043fe445f818a 0x11be39586fd0cde 0x257a239c1170ff9 0x6d403844778402))))))) (q (q (q (q (q (q (w 0x11fe0d888ea80e3 0x11a2259c3bd01f5 0x1c400144bf8172 0x34058407190c2) (w 0x74032806301d2 0x2c61388ad480c7 0x3a63a984eb0e09 0x207c167825503c9)) (q (w 0xdd421744df8b36 0xfce20683f28a0b 0xa72283c20d1699 0x2db44eb41b98372) (w 0x16a2288c1e903d6 0x10c2292c3d107a6 0x2ec1f9452787aa 0x70c120887287e7))) (q (q (w 0xb3c03380ad030a 0x3541ff4067815e 0x28c40ea8b30815f 0x21220c2c24d03e2) (w 0x11145a381c393c2 0xa1459881af10e2 0x9060b982250f8e 0x1adc05a82dd00e1)) (q (w 0x6142478657172a 0x90430387cf0096 0xa1c1428b31035e 0x89439987c704e2) (w 0x1c60b9826f02e6 0x2cc2033c0670595 0xa72112c281050a 0x98c11281af030a)))) (q (q (q (w 0x616135807104ca 0x28c112c4e30ea9 0x1c60c2879900e2 0x7920c2cb2b0e55) (w 0x203425341e58402 0x98e270806e8483 0x237a132c51f11b5 0x99456f42dd8bd6)) (q (w 0x7e4100874c84cb 0x147e5088776891f 0x612294c36f1695 0x8dc33786ad022e) (w 0x8de100888e830b 0xac29bc4e300dd 0x1c9a2a8c22b0146 0x2d4c3b9456189c6))) (q (q (w 0x15a615c82b08acb 0xb322b8c1f70005 0x1cda2bec733159e 0x1ab22bfc79b0402) (w 0x210c56945818a32 0x27ec395458f94c6 0x1736358876c8b5b 0x174641389f70ee5)) (q (w 0x1d522e9c4b90af9 0x89c13f45d595aa 0x176e191862884ff 0x1e9c05c84b312c1) (w 0x13d417844b3900a 0x164c412850d0966 0x13d620885370b22 0x13d22fac0d707cd))))) (q (q (q (q (w 0x12cc35286b30572 0x1ada27ac4e70b22 0x17f61d9881d03c6 0x154c36881e30d7d) (w 0xe8422684d90c32 0x107c055850d0396 0x14fc31680e501c6 0x13ac2fe80b90966)) (q (w 0xb340c1841109c6 0x1baa226c8bd0572 0x2ac28681cb0742 0x18b407280e3083e) (w 0x1de405c84b30a7e 0x60c22686cd0d66 0x138c15c88bd059a 0x1c3205cc41109ce))) (q (q (w 0x66c18e88d70682 0x38e41a8981087e 0x1cc4072c49d0e65 0x142c24d84d501c6) (w 0x1c32071c4110a1a 0x38c15282b30bea 0x1a9439784b30c5a 0x37427a80b90dea)) (q (w 0xfa4273853709d6 0xe9406d80f28173 0x10fc5b482430752 0xdec50b845e81b7) (w 0xfd2071c31d0d4a 0x72e2ec80fb077a 0x85414a85890a9a 0x1c3406280e309a6)))) (q (q (q (w 0x38e0d881b30006 0xc740c888d902ba 0x20d44c0843f0336 0x14dc24d80e50e62) (w 0x1a9439684eb0dea 0x38a072c4e70e5e 0x2cdc18e86a50336 0x23640c8872d02ba)) (q (w 0x1cbc27586f5087e 0xa071c53709ce 0x1ed42ee82ed023a 0x136c06282eb08f6) (w 0x76c56b80db0e1a 0x38c249834303ba 0x23640ae8b37063a 0x14dc1d9843f0322))) (q (q (w 0x1cb427586f507d2 0x36e273872f0d4a 0x1814301854f0395 0x139c0a140e38912) (w 0xc8c071411d89d6 0x1bd439888490336 0x38e273872f09d6 0x2dfc19183bb06bd)) (q (w 0x151c2a588410b7e 0x1b6c071803b01fa 0x1cc41f480c5023a 0x28a415f8a8c81c7) (w 0x266c142828102ba 0xa0a08ec72d02ea 0xecc546819b149a 0x2bf20e5c5370456)))))) (q (q (q (q (q (w 0xaf451541db850a 0x22c433341b98372 0x9ac30282870a9e 0x6e415f83e70396) (w 0x1c34115811d03b6 0x39406d873101c6 0x1a1437a86a50e5e 0xfa4273853709d6)) (q (w 0x3ec35b40db8172 0x38e2cd854f0f96 0x10d4546819b0a61 0xfa411583b30506) (w 0x1eac3e540e58a6e 0x181407287930d6a 0x9c4438808101c6 0x6bc001826b02f2))) (q (q (w 0x2b5c1f38a8d016a 0x1be2071c537057e 0x36c1f480e301ae 0x38e29b822b02ae) (w 0xafc56b84410505 0x14dc11583b316b2 0x38e05c83e901c6 0xa072c40b05b9)) (q (w 0x3ec05a80cb15a2 0x14dc38380e50a9e 0xafc350815902a2 0x1bf420580b90d02) (w 0x58208ec4eb01c6 0x2ac28b800303fa 0x166c412850f0196 0x178c01480b501f2)))) (q (q (q (w 0x230c2a188d30bd6 0x47404583b9077a 0x14dc06d86fd0816 0x1a840de815902a2) (w 0xafc37f86bf0dee 0x2e427580e30d02 0x38e1b7835c8117 0x47625a83090311)) (q (w 0x215415a817f0a5d 0x164410087cb15be 0x7220a8c0ff0f4e 0x153c07f8aab0772) (w 0x1c1c27586fd01ca 0x18141d740e589d6 0x394350417f82c2 0xf432140e589d6))) (q (q (w 0x5ac0fa82110373 0x13ac1d98a010076 0x21a4536416b9756 0x7e41388707059e) (w 0xe440cd893d074e 0x10fc3828bab053a 0x8a44628061086a 0xec0b5887b0c42)) (q (w 0x1a843408a0101ca 0x14dc1f484eb0766 0x5ae115828281cb 0x5ac553826b0a6d) (w 0x5720e5c3b30a6e 0x3920edc18f10d6 0x2e41f4808b0396 0xe8c281408b81b6))))) (q (q (q (q (w 0x5bc2328a8109ba 0x5423840b9954e 0x574136847d01cb 0x2e4553871914f2) (w 0x77659181508397 0x212430b803b1255 0x5ec0fc81cd096a 0x90c0ee80028487)) (q (w 0x1c6c27586f308ea 0x1c5c36086a309ce 0x1c7c04080e5037a 0x582072c4e70e36) (w 0x80425a86171646 0x1274072826c83bb 0x1c7427586f30e3e 0x139c38d8537087e))) (q (q (w 0x19c011848681cb 0x153c29d885f01fe 0x10b42f585e10b36 0x1c3c360840b0e22) (w 0x127438a86650e2e 0x3941438ac704e2 0xfa427586f30396 0x10d429b843f0e3a)) (q (w 0x22c273871b0d46 0x22c38f83b301b6 0x1a8c591817e8047 0x80438b870f0d82) (w 0x14dc21f871d086a 0x1c7c00184e70e36 0x1bcc06d802302ea 0x22c273871b09d6)))) (q (q (q (w 0x17ac2d587148047 0x1b043518b2302c2 0xc10087170e1e 0x139c38d871f0bba) (w 0x1a8a033c4eb0de6 0x1c5c38786c103ba 0x5d44f08a3481cb 0x2b4c18e8b3682ff)) (q (w 0x12742e183bf0e3a 0x2c8c072816102a2 0x6f40bf80030402 0x19c23a847d1436) (w 0x1c5c011871f11b2 0x1c6c35186c10e1e 0x14dc275808b0de6 0x1dba011c0db09ce))) (q (q (w 0x139c35984e70446 0x19e27387490f22 0x1482045c2411199 0x20941488ba50982) (w 0x3142a3880b1082 0x9b206dc40b0fb6 0x5443840e58aa2 0x3c0784151802e)) (q (w 0x6f6540855a81e3 0x8ac44f81cf03b6 0x9bc1f3824d031e 0x252a0e5c22b04d2) (w 0x39413341db8532 0xbac4e1839881cb 0x5b414280e483bb 0x74e22981d282db))))))))) (q (q (q (q (q (q (q (q (w 0x2c7a0dec1bd02b9 0x139400342418402 0x90e2088bbc800f 0x269a039c2e100e5) (w 0x4e4031424d8282 0xa0e01f852880c7 0x1ca14ac1b503e5 0x102c027407385ca)) (q (w 0xa661f28986809f 0x1f2a048c0911485 0xb7c07f42dd8bce 0xb961c7893885bf) (w 0x1aca184c03f0cad 0xd0634987910116 0x1a243ac808b0d51 0x26da045c34109ce))) (q (q (w 0x19c533434186d6 0xe662ef84d08723 0x1c521d0c3d511c9 0x43c33743a38abe) (w 0xabc3ee410f965e 0x21437d42af855a 0x23f400143a58cda 0x196c4d9864c874f)) (q (w 0x17ba1d4c6450c8e 0x6342f643bb818a 0xc0d781f6877b 0x1da2208c03b13d6) (w 0x10c1d3441f89ee 0x104601d8411074f 0x11363cd841f0a3d 0x1dcc32789f7125d)))) (q (q (q (w 0x1d6c3b883230d5a 0x11960d1853088bf 0xea2243c2570c81 0x11ca1d4c64f104e) (w 0x20e40014493855a 0x1adc106863e8967 0x10c35b44b58d4a 0x124e249872a8983)) (q (w 0x212c34182b90e45 0x13d609a8b5e89b3 0x74e24881d30931 0x193a27bc2010005) (w 0x14f4346872b024a 0x147e1b5871e824b 0x1e32254c1b10951 0xd9c2c3452985e6))) (q (q (w 0x145a297c42d0862 0x60c28680ab038e 0x270a0e3c2cd0596 0x11044c3850d8656) (w 0x2d414882151306 0xe3c3bd8b7507fe 0x22bc4e189868a63 0x134410a8291016a)) (q (w 0x14c4202850b09aa 0x2094405877b071e 0x247418585868a63 0xdac25088df1472) (w 0x16643fb85910402 0x93229bc2ad15be 0xa441478027037e 0x10f4000824c804f))))) (q (q (q (q (w 0x71618381c48003 0x93604d82871145 0xaa147c03b074d 0x9dc394430789ce) (w 0x46c21143a78cda 0x1bd408d86428847 0x10f610084b68237 0x2a3229dc28711c1)) (q (w 0x10b20e8c1d903a2 0xb34165842f038a 0x1e9c2a085910bc2 0x120ecc2ab0a8e) (w 0x37c02842ab911a 0xdd429587f70a0a 0x14163fc81e281bf 0xe8e16787e70745))) (q (q (w 0x199a295c1a304b1 0x14f632e866f0252 0x1266248889d0931 0x11aa08dc11b0d41) (w 0x3141fa446b89f6 0x1ccc575888e8a7f 0x1e4415c86928a9b 0x156e27e80e48aa7)) (q (w 0x9b413781991505 0xd44248419988a2 0xe4401540398072 0x19043d487ae86a3) (w 0x124610088ee8723 0x136400181f91441 0x157e1658b03059e 0x3940bc82630d25)))) (q (q (q (w 0x98e07283490456 0x4340888b5f0249 0x16260b980028693 0x160c2c8834915be) (w 0x9a413682150522 0x1a0c34284d90d2e 0x3521a4c0b504c6 0xd261318349013a)) (q (w 0x4440978a750a79 0x29a44f145df821a 0x11d451745e78692 0x85448e87d30116) (w 0x99c0fc80810146 0x5cc0d081bb04da 0x29a41b585370006 0xd242ef85e70cf6))) (q (q (w 0x19f434782630d06 0x1a6c34b868d0d0e 0x116c349408b8d0a 0x247400181a1847a) (w 0x1e9429b803b05da 0x1014200831d1422 0x1a3c4d9842f0d16 0x1a5c34686870cfa)) (q (w 0x16643fb85911076 0x354342869b139e 0x1a341b580f50516 0xe3c015423d8d2e) (w 0x28dc52b84eb000e 0x35411e86951116 0x22c34086970d1a 0x209407a82ad0516)))))) (q (q (q (q (q (w 0x1a1434d89cf0b26 0x18f40d5859e800f 0x7e4100820d0006 0x1a0434b8007047b) (w 0x1a5a003c6850116 0x1a140458681047a 0x27cc17681a0847b 0x20ec34b868d0f4a)) (q (w 0x273c2cb88590b22 0xc7434a86850d36 0x2d6c17689b08343 0x1a3451c87a5079e) (w 0x18f44fe82638d2e 0x164441d831d0342 0x1a6c4e785990fee 0x1a620d0c04b0d0a))) (q (q (w 0x2d6c51b84e5130e 0x1fdc51c88df079e 0xd2634d89cf0b32 0x66c4438b8103e5) (w 0x2444fe80b50412 0x1a3434a81a10692 0x12c342869b0d2e 0x216434b868d095e)) (q (w 0x1a1434d89cf0b2e 0x264c21f846a8123 0x1a6434982fd013e 0x139427486950056) (w 0x24400184c509d6 0x1a34003867b047a 0x1a04342869b0d2e 0x27f429e40078116)))) (q (q (q (w 0x246088812f024a 0x1e342868d000e 0xe3c3cf88951359 0x26b447d41a185fa) (w 0x184a0f9c2fd112a 0x11ac3f187b50996 0x1274539420989f6 0xc6423a8695047b)) (q (w 0x35c104896708e2 0x1a6c34b868d0222 0x7cc0d0885d05fa 0x197405a8a948693) (w 0x26a41e783e50412 0x21740f9837b0692 0x1a4c17e81a10d16 0x1394274802b0d32))) (q (q (w 0x1a04342868d09d6 0x7ce1b586968343 0x22c00381a10d05 0x28dc1c78a56800f) (w 0x7e410083248117 0x4bc214855e8413 0xa04142865d16a2 0x1a1434b868d050e)) (q (w 0x2e321a4c00704e2 0x1a445a8818f0096 0xd240d044af800e 0x14de14081a08693) (w 0x10dc346453d800e 0x136400382710d2e 0x1a3404883490d0a 0x24434243498d0a))))) (q (q (q (q (w 0x27c58644378d1a 0x1145af81090d02 0x1a645ba802a8b3f 0x177e340821d09d6) (w 0x5e400b896716b1 0x167c08085df04de 0x16442c18291042a 0x197426c868312e2)) (q (w 0x9c434289fd04be 0x100405a800709fe 0xd24202868d146e 0x1e9c14780fc8203) (w 0xa140ae855f0b22 0x9c434286910502 0x19ec21b80b5000e 0x28dc200810101aa))) (q (q (w 0x6841a484050d1a 0x28dc200810101aa 0x3561a484050d1a 0xa4c0cd8b930929) (w 0x100405a84d90d06 0x2d541a48405146e 0x141c34a85910b06 0x834167859710b2)) (q (w 0x1a1421b800704e2 0x1a3406a863d0d36 0x23e433d41018d2e 0x16443d3810104be) (w 0x35431e820d059e 0x28dc20080b5086e 0x1a5c3468349080a 0x35600382710d0a)))) (q (q (q (w 0x23f45c6818f16a1 0xec02180030a7a 0x1a4449886290c7a 0x19ec18e80070d2e) (w 0x1a5c346836b01aa 0x42c2a881a08203 0x34c37c84bd01a6 0x20ec40288d10d16)) (q (w 0x1a6c34b868d0b22 0xa12fc0d5063a 0x97c581855f095e 0x40400382710d0a) (w 0x2212080c0070a6e 0x2d443584af0096 0x97e00384370202 0x1fdc0d0828704c5))) (q (q (w 0x1f2c2c885991076 0x1a1434b825f0006 0x35418e800704e2 0x104450841a1886e) (w 0x2d442af85911076 0x1a5c346828504c2 0x35418e82710d0a 0x40405a886b0df2)) (q (w 0x68433d8007086e 0x7cc045842e8343 0x13ac015822f0117 0x1be434685990fee) (w 0x10dc08080b510d6 0x6860d08681000e 0xc5a88a530c79 0x2c0c2af81f9041a))))))) (q (q (q (q (q (q (w 0x2d443581a1059e 0x1a1434b84370202 0x1a62080c00704e2 0x8741fc83fb132e) (w 0x1c27980b501b2 0x1a0c34284d901aa 0x22c01541a18202 0x16643fb868d09d6)) (q (w 0x1a1408084d90596 0x1a640d0800704e2 0xb2c2c8858309ca 0x9c4342810109b2) (w 0x1a340488681000e 0x28c4ad408b8d0a 0xbb45ad89670123 0x13fc34b87a51472))) (q (q (w 0x20ec09780d5063a 0x25c42cc87f70b22 0x1a3404582870cba 0x40426c800704e2) (w 0x54c44c40078d0a 0x5cc1bc810a8117 0x13c45b440d58096 0x68635780028203)) (q (w 0x80c25c84ad03d1 0x13ac04f802a83e7 0x8be15684ee843b 0x1ebc12d82570fdd) (w 0x239a12dc2ad045e 0x14c42f1425f810a 0xe2c47d4261878a 0x984215426387ba)))) (q (q (q (w 0x1e445ba8405083a 0x1dec1e789c30656 0x11044fa84e906d6 0x1bc145838f12f2) (w 0x944275802b09ca 0x1bc275802b130e 0x986274876f09ca 0x161409889fd0ca5)) (q (w 0x9443b7872f16fa 0x94c013428f89d2 0x2ac56f888b0416 0x27d415689b30596) (w 0x2b0420584e90ef2 0x2094397825104c2 0x17ac2f1859b0a46 0xdac205828f11be))) (q (q (w 0x2b044fa87910ede 0x9e128826109d2 0x2cfc232803f0ca9 0xa4405d865c84c3) (w 0xb2c12983a704ee 0x212c2f5859b0a46 0xa3e42e8935085a 0x13ac01583e5079e)) (q (w 0x9c272806f087e 0xde604f82e48693 0x14443ef825515d9 0x166c40f885f04c2) (w 0x2bac21885eb0bc2 0x243212ac28b0ba2 0x15b40018255026a 0x8741a48435079e))))) (q (q (q (q (w 0x1bc0138379087e 0x876275802b09ca 0xb3c3cd820d0cb5 0xb431d42558c82) (w 0x9dc33a86790ce6 0xf0c235425584aa 0x1abc01341018202 0x98610e84eb0056)) (q (w 0xa3c1a4c1351229 0x13ac01583e5079e 0x874013899d0202 0xac272806f0516) (w 0x1cc2147c25109d6 0x40412a87370a9a 0x17ac2f2859b10b2 0xc14785d10862))) (q (q (w 0x1394037821d04c2 0xac1f283cf004e 0xb4395421d89d6 0x1dc43b985d10c9e) (w 0x1a341a4821d0eee 0x1dcc3bb849d1206 0xde43ad8771156a 0x874272806f004e)) (q (w 0x40210ec4eb0056 0x13ac015821d087e 0x40601384e500de 0x9a10ec3990a05) (w 0x13ac01581011352 0x95602581ba8203 0x8c2130c7c113e5 0x101448b428f8b36)))) (q (q (q (w 0xde620183ff063a 0xc742f08ae507f9 0x2d407e86290f4e 0xa24127437986f2) (w 0xa1c134407d80fa 0xa261238822849f 0x22021ccc33d0909 0xdbc238835b08ea)) (q (w 0x83c18e86470022 0x1cb40ca8a830b2a 0x7c40fc86070076 0x3940da873302ea) (w 0xc5441143a782ea 0x20c218ac1b5074e 0x208c00a8a330632 0x75c41a43a782ea))) (q (q (w 0x29440cb8b171456 0x1cb4517843f044e 0x26e20ebc3a702ea 0x75c18a81750146) (w 0x75e36d81d71062 0x17740f684fd02f5 0x7b636d81d7088a 0x6ea08ac115078d)) (q (w 0x1b6c0eb817503da 0x6645a789ca83db 0x1cb40f681af1506 0x75c22285dd02ea) (w 0x5441141998db6 0x75c222819906ae 0x98407141998db6 0x75c22281c283db)))))) (q (q (q (q (q (w 0x25520ccc6db0332 0x11d439b8a6d10ca 0x29440088435108e 0x1b6c0ba81f10336) (w 0x70e39981d70e62 0x1e7c39387e11555 0x153c41d8a410e52 0x7b430b860d05da)) (q (w 0x1a9423a850113e6 0x7b6323873306de 0x20ec306888f0e6d 0x7b442382ed01c6) (w 0x12c0eb873103f2 0x1ccc1b786db0332 0x1ccc1b781c30c8e 0x211a071ca690c8e))) (q (q (w 0xef40cb81c3802a 0x7d442481cd0426 0x38e36d817501c6 0x21c404e803d0d49) (w 0x6640eb803b0376 0x1b6c0ba80e30c8e 0x89c1408a9e81c7 0x1b6c10782111456)) (q (w 0x38c0d580e30332 0x2ec34240e38db6 0x65e10a8a9e8177 0x66601e8447078d) (w 0x19aa0e6c31900dd 0x102441441ed89d6 0xed41f64261880e 0x7b218ac5bd1082)))) (q (q (q (w 0x4345af8663122a 0x4ae095866f165a 0x107420d89c305ed 0xa36146806e83db) (w 0x1c1c32b803f0a51 0xe9e4b1810a8633 0x122a1dac4d300dd 0xaa0d3c1a7064e)) (q (w 0x4ac333432789d6 0x3141568290877b 0xf1615e8a808787 0x1ba1eec83500dd) (w 0x89c037438f871e 0x8a6114806e844f 0x1ba1fcc4dd00dd 0x13440374403899a))) (q (q (w 0x104621f806e880f 0x1ba20dc4bb0889 0x1324037442b8996 0xe4e25d8392886f) (w 0x1ba1c5c38b00dd 0x8ac037438d871a 0x10fe26d806e8457 0x1ba1d6c3ad00dd)) (q (w 0x12ec2214445911a 0x111e459806e8887 0x1ba232c8a900dd 0x242c037446b90e2) (w 0x12be3da806e895b 0x1ba25ec62500dd 0xbbc03744c98dda 0x132e3cf806e85df))))) (q (q (q (q (w 0x1ba266c4bb1375 0x2674037426b84d6 0x134e25d89b889a3 0x277a26dc8c500dd) (w 0x28ec03744dd8976 0xdfe1bf806e89df 0x1ba279c98700dd 0x235c0374501950a)) (q (w 0x14a6546806e8a23 0x1ba298c99b00dd 0x25e4037406180c2 0x14f63e2806e8a6f) (w 0x1ba2a6cadd00dd 0x229c037455f95ae 0xc5e18b806e8b0b 0x1ba2cac89700dd))) (q (q (w 0xb0c037459f91b2 0x177e4e6806e8587 0x1d4211fc23f00dd 0x1403745e78976) (w 0x17162e2806e800b 0x1ba2f6c97300dd 0x32c03745ef96ea 0xbde17b806e8197)) (q (w 0x9f22fac89f00dd 0x12ec10d427d8976 0x17ee25d85fa8437 0x1ba2feca2f00dd) (w 0x2e403743e787ce 0x18265bb806e8173 0x1ba0dec1bd00dd 0x12ec44d41cb8396)))) (q (q (q (w 0xa6614c806e8c23 0x1ba078c0f100dd 0x54403746139056 0x1866479806e82a3) (w 0x1ba155c2ab00dd 0xabc03741d183a2 0xb96172806e855f 0x1ba25dc4bb14c9)) (q (w 0x98c037421d843a 0x5ae0b5806e84c7 0x1ba30ecb6700dd 0x9fc03741ed83da) (w 0x9fe4698ac080df 0x352310c4e11599 0x136c0de40d5813e 0x6417e8441155a))) (q (q (w 0xbaa00cc21300ae 0x1cc1a98aad075a 0xdc0d48a930662 0x8440c98377027a) (w 0xa6c255801902aa 0x7dc0fa8607035e 0x3ac210809f0212 0x291406980d50096)) (q (w 0x13a413f876e8033 0xf3c1bd801b021a 0x5dc00b8967112a 0x2d4075885d0032) (w 0x27c0848a4501a6 0xcba00cc04b01aa 0xf3c2814057871e 0x356090800680e7)))))))) (q (q (q (q (q (q (w 0x1a12075c52316e5 0x12da090c7310486 0x4bc095411d823a 0x6f65158acb0257) (w 0x1bca121c36b11c9 0x8c437a427f89ca 0x6ac321429b8006 0x1c2c4c681f9041a)) (q (w 0x1bf434083cf155a 0x1c1a197c6f50e0e 0x280c2f5859b0536 0x198c37e81230e16) (w 0xcbc34083cf07ca 0x28e4383412396c2 0x39e08c80e68537 0xcbe48f83d51191))) (q (q (w 0x5a637a89fd02d1 0x46e0b4801b0235 0x1bf20b4c215080d 0x39e08d866301ce) (w 0x46e3d3883b0331 0x2b8a0ccc9530b25 0x23fc0b043ad8822 0x2ec39444078402)) (q (w 0xc3e18789d48177 0xef406a8a710e55 0x22bc38089c281ab 0x238c21743bd871e) (w 0xbb437e80e712ca 0x101418e83bd0996 0xef61c783ff088a 0x1a8438587bb1405)))) (q (q (q (w 0xffc43e8681016a 0xf3404080e714ba 0x132c37e83cf071e 0x4ec02e442189a2) (w 0xec1e6800b0372 0x39c07d80fd0102 0x178406987a70d42 0x13cc14c83cf085a)) (q (w 0x3442128347069e 0xe3c07383bd016a 0x1bf425e840509a2 0x1bf44b288e48277) (w 0xc7417684f3079e 0x39c09d85ef0842 0xbf428684408277 0x4ec1c78701079a))) (q (q (w 0xa6a1a3c4f30bde 0x3ec3d386fd0bc2 0xd1c040809f0d42 0x2d407384f3079e) (w 0x5a214dc38f07fe 0xacc4c5829109aa 0x5a638580e70de6 0x6e436b87cf0881)) (q (w 0xbb40e488ff05fa 0x26543f686a101ce 0x5a406986a1112a 0x1ba434082ab016a) (w 0x101409d838f1342 0x28e42f5852306d6 0xf3c380829b0dfa 0x13cc38383e101ce))))) (q (q (q (q (w 0x138c4e1802a8277 0x171c1ae41698e02 0x245447f429b9076 0x11d4238815f03d2) (w 0x1b5c0fc805911de 0x28e42f5881f06d6 0x11d4238405981ce 0x16c37a80090922)) (q (w 0x39c01d88ff026a 0x80437a405b86d6 0x16c238815f03d2 0x17ac40f86d700b2) (w 0xbf41a580e71472 0x5a4091837709f6 0x1bf4271802b155a 0x11c202cc3cf0e0e))) (q (q (w 0x16e45b805d0012 0x724176800f08e1 0x1a82007c05b0076 0x3c09a86f5080e) (w 0x1afc37f803509f6 0x39c51c85eb0dee 0x4b40f9400f879e 0xc34252801f0062)) (q (w 0xfc0288053163a 0x190c48082030d7a 0x20ec42c8059001e 0x17842f2881f0a5a) (w 0xf3c1b58a390bd6 0x1bf409180dd01ce 0x1c2c36b81690666 0x2ab2007caad0e0e)))) (q (q (q (w 0x3e5b0800f0ada 0x1cda00fc19302b9 0x29bc018c4d91122 0x5e42364051855a) (w 0x1882029c44f08a2 0x113c27287010bba 0x56c0ac815508a2 0x56c116861280b3)) (q (w 0x17605184ba80b7 0x17340de88d50ca1 0x56c0aa8a2b0262 0x6da06ec76d02b2) (w 0x48e2298159089e 0x139c3a785010bd1 0x16402d85dd159a 0x554227815b0246))) (q (q (w 0x1144174815908aa 0x9c4039412388a6 0x166c3fb8641085a 0x37444586370c6a) (w 0x1d3c280875f0816 0x11542278acd09ce 0xab43c0876d08a2 0x56c0aa8a2b0f12)) (q (w 0x48c3be871902b2 0x177402d407380b2 0x1144227805900e6 0x1c045af865080b3) (w 0x14ac08681310b9a 0x1640018201098a 0x1c643c481230efa 0x5640ad81551456)))))) (q (q (q (w 0x86a02cc7810eda 0x16e04d828707ca 0x144427080530ef5 0x14e02c8455089e) (w 0x166205849d1479 0x1c0427480c70ef5 0x3143ec405380a6 0x136438640738f5e)) (q (w 0x2a7421740318062 0x1cc39140c78c9e 0x9c57c40dd8ed2 0x1c344db87368247) (w 0x1a1439587310e66 0x10c42e583c0825b 0x223c45280a882ab 0x2b6c507815986ea))) (q (q (w 0x27c44fa8ba91582 0x1bcc163870a82b7 0x1a8407386fd0df6 0x6de0f7800282d3) (w 0x23ea0dec3930009 0x6f20f7c0531386 0xbaa0dec2e7083a 0x14c46741f380a6)) (q (w 0x576029815c845b 0x2682155c0531385 0x14c37442b380a6 0xba60298a8285cf) (w 0x1652175c053151d 0x14c36c430d80a6 0x32e02980ca868f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,1425454),(2,121510666362994),(3,1277980),(7,119309226369078),(12,118210050777247),(13,12215115830),(15,8597209658031483486350),(16,968376734893449358),(17,5829734127279257632800),(18,100957481266341228285886534),(19,15435522103),(21,1753174),(22,309519165923712737481087778833),(23,309519165923712737481155018784),(24,12483526717),(28,1058470168789909645),(38,14020088496554242351149),(39,69820078277728850502443068),(40,56220917374822364020711483),(41,229),(42,15089733922307694649371),(43,1053962723757604978),(44,309519165923789312968807014432),(45,1044953323332116595),(46,968376186748395635),(48,115461271756914),(49,65289668897444495090720913),(51,69521278372114502424944672),(55,824258247879999602),(56,102816619552880),(57,27506087995559712257204246),(58,127242468005662085500534803),(60,11806479192865420779552),(61,307042076882487431396084695084),(62,9002857884217955819673),(65,1072111387911702669827462397966),(68,963870386419859479),(69,12148154512),(71,1058448728514699406),(72,118210789040294),(82,1504246260704862239),(84,106390084321065885076029457),(85,114859759342597481028821024),(87,8117553796211801309340),(88,55916988558237003441102880),(92,571996912733853104283539791986),(93,981870484969185307),(99,12987489691780497276944),(100,15704367200),(101,6936818041063652671602),(106,10470228001),(109,2535585955985303143781221217329166),(110,539798076754199746246133145622),(111,8701433523733667265032464413892622),(113,127005874454574),(114,102816686727334),(115,12214255649),(116,128657223237738),(117,1950152650922614810),(118,747772004608661836083826647082),(119,85769423691809),(120,102816619290738),(123,19949416053143706691321866),(128,87415134281760),(135,711654513232322591),(136,10604478497),(137,3579078221848289452046),(138,1288046537536094225),(141,124829560836968207312216081),(142,7464206541237453734074509424951330),(144,70727916394606789596241962),(145,126456320933943),(146,10470162465),(149,83569393803297),(150,8633913981794037268512),(157,986406528108871734),(161,264949999373044715355489173535),(162,252565762575990229080561827850),(166,1271288134118283426971757827006145081196797986),(167,14905419600110310195234),(168,109413957820530),(170,240186967199498103152342990870),(172,309519165923789312967666040849),(173,70730646931614497103020064),(174,12081004712),(176,71946493676246668789299004826024402958),(178,1324114369164148775),(180,65893320177534708943863830),(181,8338910223695779127410),(182,12550856873),(189,1040432681274704047),(190,86446239594483644998475808),(191,8523413677836462317741),(192,1288112508703596570),(194,10604445729),(195,119853277724753),(196,31738066224965565326655522),(197,1585320401255899168),(200,127008761110697),(201,128104850071694),(203,1040432681274695731),(204,1445724207648178236),(208,127008761372718),(211,1630361895557357579),(212,127558852731055),(213,127005405601937),(214,10994736881380184383498),(219,792727004046802990),(220,819734300642762767),(221,1053944579131490446),(222,995413729310515357),(225,1044962119425319063),(226,25942769225122153660669548427196984680334556897306),(227,64475265903537215234865257122017591328),(228,4169401058205423108110),(229,842273745968218226),(230,1058472919313989746),(232,842273747243212914),(233,1058470170803470504),(235,1058472918306521134),(236,390660774542806199975480254115423709274138),(237,851283145722814619),(238,1026938926769209527),(241,96722588789153246367678496),(242,11142342363015744405542),(246,69823878793458374996631666),(247,14430126284),(249,14228750536),(258,117269494144196338226946082),(260,765690009562390577),(267,1022604971449958754996294475818),(268,14351864159359312584731),(269,70125667499463421895819379),(270,73753035258635561605455986),(272,4685689757393953241241532473016346),(273,37782510941182860168790047),(274,14362239088),(275,100617462112370),(276,102816485367922),(277,102816619585650),(278,968389932053258440),(279,86745039536134485736423450),(280,96718677764131256539545629),(283,111225787599529898595065903),(286,37783101309060161311834144),(287,1058472917770510450),(288,8633913931764177690667),(289,4169401058205691854880),(290,14942272563556993196059),(292,102816485294234),(293,874040981626041832441477595162),(294,8597223188624259342489),(295,100617260572822),(298,1053944579131490463),(300,37781330205429361757511722),(301,309512515282083773737479692314),(302,34155733486830477375823897),(303,240186966941122062539573903385),(304,117269494288334069109948482),(305,14430150770),(306,34156139337718097458356256),(309,102816686727282),(318,6863013051470286495859),(319,102266796138554),(321,508963939410108433),(324,8523229028602338467990),(326,1032479775902164654429017956383),(327,130870832168244530724995101),(330,1058448728581857422),(331,103915862737067),(332,120410952900722),(333,1022629754909434637268208181262),(341,14564384972),(343,309519467786282299260091490318),(344,309519165923766780676683456544),(345,121510733349021),(353,1032495794575179479632694444058),(354,898782251622495135889449558077),(355,309514329630138465305336471574),(356,10201727009),(365,12765709902292852555850),(366,34155733468816078933450784),(367,34155733405747540530479118),(370,1040451924875460722),(371,121510599155912),(372,842273747646120104),(373,842274297670369447),(375,1058472920455127154),(376,1053929182612791326),(377,31133049948863736691679246),(378,1468229559387750471),(379,571997215002210520882378014834),(380,27808651491859996669722653),(386,64987511112390551940628494),(387,1753191),(388,79172353777679),(390,986406526230118514),(391,127008157278374),(392,202865264607246),(393,127007083249801),(394,12359732910584870133834),(395,1049459124130234482),(396,569507429509234136301787545647),(400,237499880882190),(402,96768432914478),(403,1753143),(404,12175328519691929477130),(407,29319661219437393809235993),(411,14508844018487257410486286),(412,827030392408698227363630276622),(413,500184299868538469886584078382),(414,123615100178952994213257226),(416,37783101309056310470508573),(417,129207784546474),(418,12765583798204147130397),(419,986399382491603098),(420,118208171581585),(424,8486484176285388226592),(427,1040455772025577647),(440,12987489698378708287520),(441,111234162421339913628229664),(443,1712272),(444,66196436693305051794628622),(446,11806208973589042167833),(447,129208187412594),(448,122105197422654854925770786),(449,6715263414508770820127),(451,12470512451469814947858),(453,118211795902578),(454,120410819158130),(455,120410953375858),(456,309512515282083774287235506198),(458,118209782366361),(459,101167352119342),(460,16617317561419301641822435184342130698),(461,118209782366254),(462,1058448728716075162),(464,29319661219452239766355993),(465,96720928442581621129281584),(466,8043600154838469697559),(467,968389379277144214),(468,8043618164836114104336),(469,104580717454763507384549435),(470,1058472918575865970),(471,13356005721448725102683),(472,968389380955103382),(474,124258908258418),(477,12765628834200420835359),(481,94905288935630121780789279),(482,8375673092609590755485),(483,1288047087694561297),(493,68916852234211894783967389),(494,1062978720179241074),(495,1589869078779486234),(497,29319845722916825407553568),(499,846779546565034098),(501,7932942225992777457819),(503,4169256924873861890079),(505,12765583798203610259485),(508,16443154546),(513,134155586912370),(520,129208120270962),(524,2028478672963555933725056765018140),(525,15705333875),(527,128657491198027),(529,4169256927621567168529),(532,1445717609303212064),(533,124808731189362),(537,114856586921469712085499963),(539,134705409843314),(540,1445740694684819470),(541,194621209362531),(542,13577312604387119996975),(543,16443416690),(544,15705358563),(545,15436898419),(546,986406529451376754),(547,1017928977057505394),(550,1504330933032943630),(558,13023964328121953173595),(559,70730203939519856489267226),(562,1017933926604423282),(564,10551785325185745502233),(565,842273746773524594),(567,539796869009287016404792639519),(569,2398346975798534291481),(571,34155991687204313848209440),(572,1621353597059530792),(575,1058442131310518414),(578,123314123386405014953541657),(579,96718677547955176427749399),(582,10551929453568162258970),(583,747675611052908593),(584,279805884528870633537433624608),(585,37782473903561930608689177),(587,85769423659067),(588,581900130225930512271197724686),(591,37783101309053563839152154),(592,1022662087549966119252370128927),(595,11585118260681968443421),(596,1058458625931337901),(597,15906717868),(598,115461003321458),(599,1058473471284658290),(600,1044962120432017454),(601,1040432131048849454),(602,86871082672158),(607,10551947467966604615705),(608,86868935172111),(610,309519165923789298674753200160),(611,10551785333982039891993),(612,124259244089458),(613,986407080079966322),(614,1040433780786192499),(615,1585350638228439128),(616,8338914727845095194738),(617,837770147146154099),(621,124257364779122),(622,837770146072354931),(623,130868618297737561342558240),(630,1751962934055714870),(631,8338896710697739272306),(633,120411020517490),(634,100615985537169),(635,95665095450673),(640,1099002568590942322),(642,106696226800973937059004448),(643,111225787599529899735916561),(647,1751936541212688394),(648,1099002566443196530),(649,282280555164973319511150526504),(650,14362787964),(651,14315123789751604543522),(652,981871586695684126),(653,1842008533760098314),(654,15089887040847405711394),(655,102261091606586),(656,14020088509750865256508),(657,3547451),(658,123314123386405015691821122),(659,12986944724889504055321),(660,846779546565165170),(661,37782879758955350617096239),(663,1010265462141132823407404531744),(664,842274297670320242),(665,12802603372845937917984),(666,13578424996245335941165),(667,1017928976990388338),(668,3449113),(669,15503646873),(670,842274297670189170),(671,12765556771658043711519),(672,3416349),(673,29319845736440270149992480),(674,3023135),(678,8670956121171934175346),(679,3547423),(680,102816619585687),(681,1035913683047817277),(682,14499591248083033849922),(683,1765473732937826358),(684,1837531326975754294),(685,128105655492774),(686,3186983),(687,8670816494190054449266),(688,14362239040),(689,3350823),(690,117657945636953),(691,3219755),(692,309519165923766780675810918429),(693,819738702581866553),(695,19647258394225192691089440),(696,93469629595694),(697,3481903),(699,34155991687194967395319822),(700,264949393987766175309473579026),(701,1053925882802675799),(702,1441237650182111264),(703,8321900591),(704,119857371389982),(705,3383611),(706,986407080079573106),(707,123315045737123898500644930),(708,12282290222),(709,37783211994004011390222362),(710,3350845),(711,2730433400723600564246),(717,3547457),(718,3187015),(719,124257096343666),(720,3219811),(721,52174511276858908223245567086349860904),(722,3219787),(723,14942313105852063088706),(724,15052993570294320398402),(725,12987070839973862924320),(726,85770296361021),(727,3732416480631746550397719739105311),(728,55497419007053436558229601451265015874),(729,32342160285472444234817567),(730,1585386373430124576),(731,11585118278274758623261),(733,34155991763780352531103776),(735,3481935),(736,3514703),(738,1040449723973427314),(743,10551947470166701637663),(744,1179729),(745,111232982023371780029546528),(746,529867656659856667282709536800),(748,3514715),(749,32342123342418310018056206),(750,1044962122311065775),(751,1058472919582457970),(755,15436791923),(758,1053963273782337650),(759,990912328974811250),(761,127006881996969),(762,842273747041992818),(765,6936818044912748806259),(766,1058473471284396146),(767,3416427),(768,3948044635120968810538),(771,1058448728514674830),(772,1032495794575179479080858001434),(773,32342160285460896812359702),(775,11843593371688433352735),(776,119861331779699),(780,124259109847154),(781,35365286459720864111280180),(782,120410952818802),(783,34156139261156903793066016),(787,11142306355109513519118),(788,2951812335760220307470),(791,1040450275608232111),(796,968376734893449369),(800,11806479192865622130720),(805,1360122824748253201),(824,126456052252696),(831,1058470170803519662),(846,12323478936883206602766),(847,134155989614649),(855,127008761372847),(867,34155733468806181718056982),(881,123616834470152191827386402),(882,10551929453568162258958),(883,282280554205729115229634494482),(888,13356496638546516074526),(964,98967590600828),(978,1504264404458881094),(979,3383583),(982,3579060207449847095310),(983,10551947470165694996502),(984,1292568830941724704),(985,837722313356206107),(987,3383599),(988,12986944725439260139551),(990,842268248410013742),(991,1059731987518848873676346228762),(995,101167352111254),(996,4612194984013112664081),(997,11806425149669892284448),(998,981870488190722141),(1005,10551947470165694996494),(1006,86441775180659589822799886),(1007,11142315338119512449038),(1008,10604380193),(1009,127558852591791),(1010,968374535870169230),(1013,10551974489564368805902),(1016,19647258394216945615552526),(1017,3121505),(1019,3514721),(1021,1445708812874547232),(1023,3874280170224311721998),(1024,1292586425543950368),(1026,3383643),(1027,2892123),(1029,3416379),(1030,2580767),(1032,1873550777474744352),(1034,34154552733070276633559054),(1036,2028456387322249135360833805762570),(1037,14362787904),(1038,117659959279646),(1039,3547439),(1040,128658095661223),(1041,1040432131183337622),(1042,3416445),(1044,14315123807345938333762),(1049,12214599767),(1051,19647258394225192422604814),(1053,3383631),(1054,34155733468821026131673119),(1055,3579064711052024610830),(1056,3416411),(1059,1044962120432017583),(1060,1040432130981970062),(1062,8486340029205837258813),(1064,4169450606599229603872),(1065,19647110820264355939139598),(1066,14508844000472858901004302),(1067,1053962166686457949),(1068,3481969),(1070,14631010397),(1071,3383659),(1078,19647258443769736394440730),(1082,1058470171877400746),(1083,837756402579406875),(1084,19647258394225192691040270),(1087,12214730839),(1089,96218408665131),(1090,842269349196808334),(1092,79169199677487),(1093,14020088508102268911676),(1095,13577366650333239574576),(1098,14430126247),(1104,100065759387672),(1106,3023201),(1109,118211594494102),(1110,8154384215269987958920),(1111,120410617782426),(1114,8296213655892576140887563882840074),(1116,1292566082363932698),(1117,1053963273782313164),(1120,13356005721448725102666),(1123,123617277192009961460531234),(1125,29319698112917294823981070),(1128,12765709902292852490266),(1129,29319845736440270149648410),(1133,13577312604388260847663),(1135,1585329197751697440),(1138,3579064711052293357600),(1139,29319698112917294823981078),(1142,2974049),(1144,128105386918038),(1146,15503999081),(1147,1562802403186180128),(1149,14497276114),(1150,842269349196734606),(1151,819741997224288271),(1155,34154552733070276230897686),(1161,1058466873409683661),(1162,118208238706833),(1164,100953275899622720009322576),(1166,309519165813032273038830600224),(1167,10551929449170115747865),(1170,824254950418817166),(1171,1657386792259428400),(1172,127008761258153),(1174,1657386792527601681),(1181,856689267492560266759206354970),(1182,8375664079363223412878),(1183,2398346971401226027025),(1184,6510223424),(1185,118208171557006),(1187,19647258430245742634549270),(1189,11812593834),(1190,129207784677578),(1194,13577366650333239771216),(1195,10551947455322220896270),(1196,79169132552207),(1197,968382783818088598),(1201,118211594076303),(1202,100062068351030),(1203,118761685827751),(1204,1562802403186245712),(1205,1558361475721683018),(1211,1558361475721682970),(1213,106397794988025603334340622),(1214,15938423776683032313870),(1218,127008023134391),(1220,31738066224962816010682402),(1223,127008761258150),(1225,127008090284182),(1226,29319845686869884500394006),(1228,1657393389933232205),(1233,10738720922),(1234,1040432681274695830),(1241,309514329630138468605683433504),(1246,1585386372356243488),(1247,3691638735738239548982752413351968),(1248,127008023060630),(1250,127008090284215),(1252,12987070831177098764368),(1255,11806479192865622065184),(1256,15435980896),(1257,1558304301117038618),(1260,11031603344631304355874),(1261,96718234826095207838384153),(1262,1058470169796755610),(1264,15503999119),(1265,100615985512590),(1266,127005942538399),(1267,15435751488),(1268,15436791920),(1271,15436529728),(1272,15436529760),(1274,15436529776),(1278,10671562897),(1279,126458199785502),(1280,15436791990),(1281,12987070831177165439005),(1283,119861130215514),(1284,126454440845342),(1285,126456052301854),(1287,15436529788),(1288,1504264404458881038),(1289,1945617167941189646),(1290,1058472916629209118),(1291,86865713946639),(1293,837768498281513018),(1294,986391134678106271),(1295,96218006151321),(1298,37783101309053013345042446),(1302,100617260753049),(1305,118209782366383),(1306,837765749569536142),(1307,119857237205085),(1308,1585329197751664672),(1310,34156139337732941200875552),(1311,1504261105521393734),(1312,1504261105521393678),(1317,986391685037899935),(1321,96768768680081),(1322,792729753094504593),(1324,472934040799199271),(1325,126454441336862),(1326,990912328639144093),(1327,11584825526706659303450),(1329,1288055334098952214),(1333,37783101309056312685330464),(1339,101167352111263),(1341,57128054056024804384047118),(1342,1058442681200779430),(1344,124806650757288),(1347,990912328102273181),(1349,4169432588352093552672),(1352,127558852731046),(1355,1932106369059192864),(1357,12765709907790813421594),(1359,1040432681274720431),(1360,117658348314654),(1361,1040418382992457758),(1364,8633760842366491402264),(1366,15436529779),(1368,126458467868762),(1369,126456320385082),(1370,119853948862539),(1371,13614161041142954975246),(1372,128658296430698),(1373,96218407903275),(1376,126458468417626),(1377,119858982183002),(1378,12214755424),(1381,98967590600800),(1383,85769423691837),(1384,34155733486820580227538966),(1385,1504242962169978911),(1386,34155733486830477442932768),(1388,86867861430287),(1391,11806425149670160719904),(1393,129207784399023),(1395,1771099121151472033814),(1397,9664077871),(1399,100615380738087),(1403,122408351372412926619615298),(1404,126456320933946),(1405,1059696320886729280101571313679),(1407,102815075917981),(1409,11806618804453869215776),(1410,2103176548773827706911),(1411,747805852612901954708832616486),(1412,166029410197518),(1415,15435563063),(1417,981870487184056384),(1419,1026919682966642856),(1421,10551803340134145040398),(1423,1053944574902657067),(1424,46849454574777929994330134),(1425,837756396002205711),(1428,83570400698401),(1432,98967590600816),(1434,15435980864),(1436,85769423954013),(1437,963853891463290969),(1438,15436791932),(1440,702645112270495777),(1441,1053944575707963435),(1442,15435980912),(1444,1634868793652740128),(1454,101167351988383),(1455,100616052662417),(1456,1753203),(1458,968374535937319057),(1464,12987070831177367224352),(1468,463043377573595008880301309966),(1469,13614206068893428342816),(1470,1035914782559707169),(1473,824246153520562329),(1474,85768417288256),(1477,11806749441829015871520),(1480,13577312604388730609711),(1484,1414215499172503602),(1485,460568704576237018929451892768),(1487,32342123342433154566053902),(1488,126039150752886889338339354),(1489,14497276047),(1492,128658296979562),(1493,11677196303),(1498,859185701154617269142688104474),(1499,859185698018648258062359674903),(1506,1873559573903409184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a17bc05305ed 0x14c58b434b80a6 0x77602981dc869f 0x7a0f6c05303d9) (w 0xe3c015401f80a6 0xe4e46382ca80a7 0x55c14082eb01c9 0xef6275873885d7)) (q (w 0xf0616a82d30a7d 0xb6e16a82d305b5 0x1cf21edc4e90e7d 0x101e39286a7023e) (w 0x101c57f89150249 0xad408e4407821a 0x183416682cf033a 0x181442f859b09be))) (q (q (w 0xb5c16988c1093a 0x13a43a182010d8a 0x1ce439284070e8e 0x5c40e6440789d6) (w 0xd0c0d9815d05fa 0x136c17784c903e6 0x1d0420884eb0e72 0x1b7420384e507b6)) (q (w 0x1c3c295874682e3 0x1d0c36e820102e2 0x7cc0cd834287b7 0x10443a384c904b2) (w 0x8041ed874105de 0x94409184e50e4a 0x5c438786dd0e86 0x16fc3d24171877a)))) (q (q (q (w 0xb443a382db0bae 0x134212cc74305a6 0x1e92177c411075a 0x1d0446086030b82) (w 0x96439d874705de 0x94416b82d305a2 0x13ac39c84e50e86 0x1cf40b884e90e7e)) (q (w 0xb5c460874682e3 0x1cf43d285bd0bfe 0x186212cc2d105a6 0x5e44c781f3071a) (w 0x6442cf81d30656 0x1cfc12c87410822 0x5c437b873909ce 0xe3c4c242598e86))) (q (q (w 0x19a4097824285df 0xb442798299079e 0x96439e872505a6 0x34c0e542598e86) (w 0xb6c20588f6877b 0xb6c205896887b7 0xdac09583a0880f 0x1c9416982d10e7a)) (q (w 0xf9a1d0c6690e86 0xf6a210c2a5016a 0x1cf43a3836b0256 0x96439d8725072a) (w 0x5c437b822b0e86 0x102c18a84068257 0x1cf43a387a506d6 0x96439d82d305a2))))) (q (q (q (q (w 0x4ae09587390e86 0x175c2df87a50e79 0x1cec16982d10782 0x1d0c095870f04b2) (w 0x4cc0498102862b 0x1a1c3f287390742 0x21041fa8345016a 0xb4439e87a50b7a)) (q (w 0x4ac38782d505a6 0x1a9c3a182590e76 0x40e0b886f7062a 0x210439e82db0e8d) (w 0x40c01d835f0b7a 0xb4c16882590e76 0x23941e78ba28207 0x43409a864906da))) (q (q (w 0xb4c16887e5020a 0x4ae0b886f70142 0x225400b86110795 0x40c06780cd09a6) (w 0x4ac0b886f70142 0x4ac27187388257 0x40a095c73d0206 0xf3c4e2425989c6)) (q (w 0xb4c168824305ab 0x1ce43a181710dee 0x4a4270873f04b2 0x1cf4392812b0d0e) (w 0x138439f412b8206 0x8b41ff42438206 0x8043a1422d8656 0x2b4c02185c30106)))) (q (q (q (w 0x1a9c08f82d305a2 0x1bdc39e87250256 0xb442c7425982e2 0x4ac353811f05a6) (w 0x964040873d0e4a 0x122c55d84b884b3 0x16f441d85ff0c1a 0xb443a187a506d6)) (q (w 0x5d439e82d705a6 0x120420d85dd08ea 0x1b740b886f70206 0x1d0a16bc24304b2) (w 0xb442e182db8f4a 0xb6a18ac73d05a6 0x249a168c2d305a2 0xb3c11987430312))) (q (q (w 0x7e41a782cd0552 0x181c0fa870f04fa 0xb64362803b1092 0x115c39286a7023e) (w 0xc542cd82d70e82 0x5d4168883b0c1a 0x1cf412c86dd0486 0x40c0b886f70256)) (q (w 0x5740fc8a7c8207 0x9c41238285059e 0x3fc0408823134a 0x4ac353811f0206) (w 0x1bdc0ba873d0e4a 0x90c12c86dd02e2 0x153c2cd82d70e82 0x5b40ae4103862a)))))) (q (q (q (q (q (w 0x177a0b8c2eb0257 0x30c07e424390ea 0x40c19e40c38082 0x7c15e80ca848f) (w 0xf14065401f8326 0x68c09087368327 0xa40a241218902 0x72446580690606)) (q (w 0xdac021883d0d8e 0xafc09540298206 0x2952095c529057a 0x1ec407e4145841e) (w 0xd1c19581f284b3 0x26140bc830f0712 0x34c4a1427d938a 0xb4e022810a85a3))) (q (q (w 0x23c442824902b9 0x4d45b2408f836a 0xb5e45c80fa826b 0x264c17e84fb095d) (w 0xb6e20588d285b3 0x2b3c3cd80cd0045 0x138c275870707ce 0xc5638f82a50eaa)) (q (w 0x206219ec5c312f5 0xbf40e643458206 0x1dca1afc2d90026 0x19d438384c10fd6) (w 0x45c07d43958d6e 0x23f400f8733016a 0x1a5c23883950006 0xbf408a84bf0cae)))) (q (q (q (w 0x1adc33a85c50e0e 0x102c4b588fa803f 0xbf4238877309f6 0x1e6c00f85471082) (w 0x26404f80130646 0x1e4c3b28081001a 0xf94594401f86be 0x1e6c1e7840b0a86)) (q (w 0x1e4c3b987650646 0xf341bd899306be 0x24200fc2fd003e 0x1c1c048c2fd02f2) (w 0x1e6a08ac4e5168a 0xe3c3b9876505b6 0xf3405a83cf06f6 0x54405181cb0796))) (q (q (w 0x45608a835f13ea 0x168a08bc2951755 0x148c16682cb0306 0x159426742db8b36) (w 0x2d0421643958ee6 0x1fec32043a18f9a 0x15941d043c18816 0x30c12343a18ee6)) (q (w 0x40c2bc43c581f6 0xf9e081851a87b7 0x169a1fac1031169 0x40c41444078206) (w 0x113e08185a8884b 0x143a228c1030aa9 0x40c30d44538206 0x11b608185b088ab))))) (q (q (q (q (w 0x91220cc1030831 0x40c02a42458206 0x3de08180f680ab 0x2bda0a6c1030299) (w 0x40c2c3448b8206 0x8660818218894b 0x58203dc10300f5 0x40c24241618206)) (q (w 0x128608184a0890b 0x71225dc1030a49 0x40c29741c58206 0x76608181d8897b) (w 0xe62130c10304c1 0x73c05c41038206 0x9c414f82a301ca 0xc5416182cb016a))) (q (q (w 0x1c1c115816b0e66 0xa2c3aa89e909d6 0x17ac2cd840b07d2 0x2e63cd8b710bc6) (w 0x11020e7c3e9003d 0x148208ac1cf022a 0xdec26a83f10842 0x73e20584470a22)) (q (w 0x73c18ac01f13e9 0x178440283e9022a 0x1e6c5b885e3104a 0x22bc0f740b98172) (w 0x3842164115871e 0x1e9c29c85e1015a 0x21423984690a92 0x9ba056c11f04ee)))) (q (q (q (w 0x19d2070c22b0146 0x34434b80ad0532 0x1dcc3998115016a 0x38438384f3079e) (w 0x1ada056c38f112a 0x2b630e80ad05a2 0x7e00f815113e9 0x2ca408f86390d6d)) (q (w 0x3863b9873301de 0x7e056801f0795 0x1d9400f83cf0171 0x7e0708773015a) (w 0x7c05180ad0629 0x2b61288122803f 0x14205cc0f5021d 0x46419740518516))) (q (q (w 0x19e033802a81c3 0x11ba06fc12701bd 0x5e426940b98172 0x1c2c016864281df) (w 0x1c1c38286f50de6 0x2ab42688a00821f 0x4661c783fe822b 0x1cda091c4e10f21)) (q (w 0x1aec093c777023e 0xdec04280dc839f 0xf3433c86bb039e 0xbf40bb83e504aa) (w 0x3763858a0f1326 0x9b40dd84ff1745 0x107c06e41cf82e6 0x283c17e83cd071e))))))) (q (q (q (q (q (q (w 0x4c0dd40dd839e 0x572006c0dd001a 0x9b40088285146a 0x28cc0b9895b044e) (w 0x341af8a0f0146 0x2adc3ff84b8801b 0x2de405a825881bb 0x1cdc11582710afe)) (q (w 0x21520e7c7230086 0x14c4040815f0afe 0x1c8c02181cf0a7a 0x3f401d8116839f) (w 0x73e0e78002822f 0x17c1b083710eed 0x7fc01f883680bf 0x240af805f0cb6))) (q (q (w 0x27414a846b0006 0x1cdc1158a1d01e2 0x45c35d40098256 0x16643d387f70012) (w 0x75405a82cb0b22 0x6cc2af85f5054a 0x73a004c1d10e6e 0x5cc235405f8516)) (q (w 0xa9405a89470102 0x1e240d7829d0bea 0x9ac1388281050a 0x17e02f87370456) (w 0x14440b584f90795 0x24235882102a2 0x9c414282810f12 0x17c35d809d077a)))) (q (q (q (w 0x4bc3bb400984d6 0x1cdc0e580930cf2 0x17e00481270d76 0x33434d81290eed) (w 0x2409386bb00be 0x139438540098e6e 0x60c0df86e680bf 0x49e2088536822f)) (q (w 0x47e386811f0d45 0xde2094c2150585 0x20043ed412f86d6 0xf944c941838816) (w 0x6220e7c099037f 0xb3c51c823b0616 0x7462c885e1059a 0xaea0f7c2891349))) (q (q (w 0x1214081858d0292 0x10920a4c40b0812 0xd6c17a831f0b3a 0x10bc2f0883b06ba) (w 0xb3c16582070292 0x30c3ed80ff014e 0xf641eb859b0a9e 0xbd2089c36b0226)) (q (w 0xd740c584250b3a 0xf5c08985c30bd6 0x12da089c36b07b2 0x170c30b8a3f00f6) (w 0x29c3d782ba80f7 0x153c16682cf04f2 0x3ea03dc07b0b36 0x11e405f84b90a8a))))) (q (q (q (q (w 0x51c0a5824707ce 0x16342fb82f500f6 0x98424284510b3a 0xf5c205840d0812) (w 0x44c020836b07b2 0x10bc403893a80f7 0x1dc03a8548814f 0x53c02687f080eb)) (q (w 0x1e9c2c880ab118e 0x13607f8547104a 0x1de39480c50e19 0xf320a3c3e51745) (w 0x1dba0a4c3cb0c22 0x4c639786530262 0x27c08681470211 0x43448a82c8828f))) (q (q (w 0x2df43b74147828e 0x47e08f87148297 0x6120c5c1470fc1 0x62e0a3818b003a) (w 0x7d40fb8195069d 0x13a414380e6832b 0x2cc4c9814b030a 0x4340c2818b0132)) (q (w 0x51c0c283e5028e 0x2ce45581f28133 0x51e143824d0435 0x6bc001418b8136) (w 0x7d62f98002835f 0x12f20fbc2a90599 0x16442f0837d0a3a 0x1fc43d381fb03fa)))) (q (q (q (w 0xab40438043123e 0x23e047800283ff 0x64e0c982bf0195 0x7fa126c3ad0005) (w 0x1b1c38f86d10efe 0x5fc0014087810e 0x95623a849083ff 0x190a144c7b30eb5)) (q (w 0x6544d2429582b2 0xb0e143817a8577 0x1a0438283410e0d 0x178419e42d18de6) (w 0xf1c01e87a70a9e 0x139c0a542f586da 0x13ac17a8642862b 0xee41df883e85eb))) (q (q (w 0x13ac0dc82f5063f 0x7ac12081e885eb 0xcbe11080028483 0x7be0ba81ef0575) (w 0xaee38a8a9b0e39 0x65a1a0c0810441 0x202c1c883c304e2 0xab41a087af0a8e)) (q (w 0xb640154197818a 0x2bea1a0c081011a 0x28c0f7435d8fee 0xdac0e884b886db) (w 0x1b8c25d855883a3 0x78c15482a703a2 0x1e9c20488590b22 0x1ebc4ca88e70a96)))))) (q (q (q (q (q (w 0xdac062825108ae 0xc01d81ee854f 0x115c19181430c52 0xa154c0c504a2) (w 0x10ac182437183de 0xec04081ee860b 0xd8c20a842e83df 0xdf624284bc86c7)) (q (w 0xe661b182790a3a 0x8b6159822d068d 0x96406f8599059d 0x74206fc03d041a) (w 0xc7450941d18c1a 0x2c8c100849902c2 0xdac360871701ea 0x16440fb81d084b3))) (q (q (w 0x49e1c6812683a3 0x109c25d84070099 0x3ea026c3b907a2 0x8040b041f7845e) (w 0x7621a3c0030086 0x21dc0578b1b080a 0xdac368877f0d2e 0x2be07a804306f2)) (q (w 0xeb609f81e50da1 0xbe2029c05306f1 0x1d7428b42f9881a 0xb2a1dec0c50432) (w 0x89c0ca41998332 0x28c0b98a3304da 0x80402180dc877f 0xf461df8002878f)))) (q (q (q (w 0xe1e1c383e70b91 0x13ca1f3c61d077d 0x103651c8407879e 0x8d4103820b0001) (w 0x16441e189cf15be 0xb5c2a387a71016 0x31415683910f5e 0x273c03581168003)) (q (w 0x16441e182930c82 0xab42a387a71016 0x11c001406b818a 0x8d6051830c822f) (w 0x5720ecc1d901f9 0x9a4136822702ce 0x207c58481608527 0x1dcc1568422883f))) (q (q (w 0x1c54144864f0eee 0x108e27289648843 0x1b8c1c2821f00e9 0x113c0818453078a) (w 0x29c03d840904c2 0xf6408983d70082 0x1ee0d8815c80eb 0xab40cb8bab01b5)) (q (w 0x61c1b5879b0e3e 0x65c30781e2814f 0x1d6c3bb8773055a 0x121433240db8e2a) (w 0x26640fc86e30586 0x40e36087170972 0x2624089c20b059d 0x115c081830b0312))))) (q (q (q (q (w 0x40e0f182b70d82 0x5ec0f8828100f5 0x12e44aa81f90e3a 0x1ee0ba847508fa) (w 0xbb41b6803b0391 0xd1c081807b108e 0x166c42c88250156 0x10bc2f585e50bc6)) (q (w 0x1c4c391871f0816 0x2eaa081c7170d82 0x1e6c0c4c183032e 0x7bc46541b18eca) (w 0x62c33c41c991ce 0x1b540e483cf00ea 0xecc22b81970f0e 0x1b540e84075818a))) (q (q (w 0x8042e789b30f4e 0x1d622b80750006 0x121402a81810441 0x1d74364818b0cda) (w 0xc0c2524181879e 0x80425080a5123a 0x10bc1b181810006 0x1e9c41d87f70f72)) (q (w 0xab40f185910b32 0x1d4364875d0ed2 0x29c5b081030362 0x20144bb407581b6) (w 0x20400785e10792 0xb1c272802b085e 0x29e06282230816 0x2b0a081c2730779)))) (q (q (q (w 0x108c13f805f014e 0xaba02fc075158a 0x1e6c0cb80030982 0x147c1b5807581ea) (w 0x11d42ee40a7830e 0x3b42088a8b0006 0xadc0d6871d0dc6 0x78c06183af0156)) (q (w 0x207c2a7885f104a 0x17842f1843b0b36 0x10bc2d085670bd6 0x102c01185570ab2) (w 0x1c5c36087230e3e 0x3b6128845701ea 0x19e43c383d904c1 0x26c16388e7132a))) (q (q (w 0x1e5a0c0c0c50102 0x60416c82a90312 0xecc128845709da 0x65c27b89b28303) (w 0xc7c0e48baa8313 0x604153802b0772 0x3140c487870daa 0x9203ac0ed00ea)) (q (w 0x1144180830b12aa 0x86407d40258b4a 0x155c1e983b9084a 0x10bc1b18413004a) (w 0x20ec42c87f70f72 0x16442cb85990f4e 0x1da43b282ad03c6 0x1d438986c90eba)))))))) (q (q (q (q (q (q (q (w 0x115c12880db014e 0x14cc468402580be 0x1f743d7835504ae 0x3141b5879b045e) (w 0x1d64b281870a3e 0x71a053c2750225 0x114c2fc814f0a6a 0x2ae05f80ab048a)) (q (w 0x2ac15d83411329 0x216441280c3014e 0x178c2cd854f100a 0x10bc2f585e10bca) (w 0x1c8c38f86f30816 0x2ae22b87170d82 0x127c01582d90e09 0x20415682230816))) (q (q (w 0x3d40b4870b0e0e 0x95c16340db818a 0x3400140ed8782 0x3b428a80ed07de) (w 0x2ac06d80ed0f36 0x1fcc21940ab80ea 0x40c32040db885e 0xdcc02a844e81db)) (q (w 0x40e076859710b2 0x40c2f5859b01d9 0x36c20a841303ee 0x127430f820b040e) (w 0x1d74364835f0ec6 0x36e38982ad0eca 0x36c04081bf0749 0x2ac3b48a070df6)))) (q (q (q (w 0x17e012805f00ea 0xa243bb825b0df9 0x9402f87150eb6 0xb1c040824a804b) (w 0x2d1402fc36b11be 0x31409182ad0816 0x9455880251566 0x17ac2a7833880eb)) (q (w 0xefa055c5e11076 0x237c05580db8076 0x12a414940ed8e3e 0xd6c07f831d0102) (w 0x3b415584ff01b6 0x17ac2f0854f1076 0x1c7c391840b11be 0x40e10080dc81db))) (q (q (w 0x44e38f80f51646 0x44c00180ed06a1 0x3b607a871b0a3e 0xdac3cd80db055d) (w 0x102c146881081b7 0x36e06d800d055a 0xdac10080dd03a1 0xabc2b98b090f36)) (q (w 0x173c021854b0f4e 0x2cf206dc0db0006 0x36c089c02b0446 0x36e03a802501da) (w 0x8f4217845908b9 0x147c38e87230816 0x182a076c71b0e3e 0x3d43c983ab176e))))) (q (q (q (q (w 0xab4205805f018a 0x17e07680c5001a 0x1a7423081430f15 0x152c2b985bf0482) (w 0x17c00185cf0086 0x3b408980ed04a2 0x17e03a802501b6 0x31623f892502b9)) (q (w 0x5cc1df801112b5 0x1c4c07a80670146 0x61c3b283c70006 0x9403a805f0ec2) (w 0x2b2c140829280bf 0xc01d847f124a 0x204035817d0fb6 0x13843bb84210002))) (q (q (w 0x94407a84810ee6 0x1dac012876f0e2a 0x144a000c05f0eb6 0x202c2d783c30416) (w 0x1cc2a38271033e 0x9443d7839105ae 0x1b41c34073855a 0x1efc06185d90776)) (q (w 0x103c039808100d6 0x9443bb82ad093e 0x1d6c1d9876b0d96 0x27443b98307156a) (w 0x1dbc14480010ee2 0x6012805f0e2a 0x17e00080251559 0xab4205828d1789)))) (q (q (q (w 0x2b0457c89f5141e 0x27c4000802500be 0x2a42000c0250002 0xb543dc402582f2) (w 0xc10081610bd6 0x1c7c360871700ba 0x1ae02e800280bf 0x147c07a805f1646)) (q (w 0x1ec176831080bf 0x185a036c5dd06ae 0x1ce100823702c2 0x286a02fc05f16c1) (w 0x9642cf800302fe 0x70a03ac4110322 0x10ac54f882309fa 0x6ea036c06d025e))) (q (q (w 0x1c8c0ba806d0076 0x1b638f851f00ea 0x1b40018b2300e5 0x17c03a871d0e46) (w 0x1c5c360871f0a3e 0x1a5a02fc00101ea 0x1ce43b806d83b2 0x141203ac94d0801)) (q (w 0x101415988df0062 0x1e1c20f861680f7 0x10c100891d0972 0x3b601d837881b7) (w 0x3d420282b300e5 0x1b2039c77f0da2 0x1b4407a88771672 0x28c077406d8efe)))))) (q (q (q (q (q (w 0xf8417b40ef96c2 0x23c2089c2e105c6 0x5e42fe81cd002a 0x10ac2e880ec802b) (w 0xd3c0bf820f1092 0x5ec54f822702ba 0x6ea076c47d09fa 0x5d407688470022)) (q (w 0x1ec03940ed802a 0x4e400e806480e7 0xd9c02680870cea 0xb6c2f5833d06c2) (w 0x7e40fe81fb006a 0xab449f88790cae 0x1dfc3cd8b1f00da 0xccc00180430da2))) (q (q (w 0x112420f897c803b 0x1961b5820101b6 0x1cc2f681f3003a 0x94407680030086) (w 0x3bc17780150056 0x211a00ec00100be 0x10b2036c47b05f6 0x17ac19e8363009a)) (q (w 0x21e40fe81fb05b6 0x1dfc3cd8b1f055a 0x2b42026c0430da2 0x10c026836b063e) (w 0xfd440685a2809b 0x18142c881a70596 0x7ec21d82db042e 0x122c43c85f103fa)))) (q (q (q (w 0x1e6c58f84a5055a 0x10c368877f0f26 0x10c032804d080a 0x7417f806d0006) (w 0xac22b8251002a 0x402f80ef05de 0x30419a8328803b 0x1f7c50885b911be)) (q (w 0x20ec25085eb01fa 0x74420f87a70f6e 0x17400180430402 0x13845a287790d9a) (w 0x400e8ab307d2 0x239a026c01d0bce 0x13bc1d8405f880e 0x314220805f0102))) (q (q (w 0xf43228235016a 0xe3c256812f0076 0x1c7c28f84e70056 0x1341f3405f8e36) (w 0x4c13340658002 0x11fc14082270526 0x2d42c5406d818a 0x100c1ff821509aa)) (q (w 0x12ec0aa4073876a 0x2f407c8055068a 0x202c52f40418082 0x251c25d85470dc6) (w 0x1efa02ac8e701f6 0x15404083b9152e 0x1054039837b0082 0x29ac30f84050826))))) (q (q (q (q (w 0x1b4220878b093a 0xf43298b3d055a 0x1de436687ad0076 0xac4f484e706d6) (w 0x13400e805f00ca 0x4bc38f403d8002 0x10c38d8307071e 0x17bc18e8ad280bf)) (q (w 0x7741e6841d05da 0x152c2df80af0146 0x98c11a80b501fa 0x17e02f8043071e) (w 0x10c3d6836b13d1 0xf4001805f0056 0x76000804d003a 0x1a343b889c10459))) (q (q (w 0x2c6c3ef8081016a 0x2b641008a6301fa 0x1e9c3db805d0006 0x1ddc15681e30b22) (w 0x1c5400080f50ee6 0x744e88b61003a 0x106411c84a6807b 0xe7c1b4836508aa)) (q (w 0x6ac11b8002809b 0x193c026888f03f2 0x21644458509125a 0x164c2cb8583104a) (w 0x32415681e30b22 0x543b887730eee 0x1363b5871507d2 0x2b6411a843915bd)))) (q (q (q (w 0x1ddc15683e70006 0xc1c3b9871501ea 0x7401e804d0ede 0x110c08a401d8002) (w 0x83408d81d0807b 0x7cc23d81a8809b 0x17ac05b80ea80bb 0xd3446f8681092a)) (q (w 0xb5a02fc405037a 0x20400980471106 0x17c20080b51326 0x23ec1c4805d0656) (w 0x134321870b055a 0x1afc007870712ca 0x4e20d84570de6 0xa441b830b14b1))) (q (q (w 0xecc02180db0402 0x4c3574047855a 0x1c1c4b280470006 0x437986bf0e16) (w 0x2d84272801d08ae 0x4e00e8001007a 0x199445780851641 0x13cc1e783e50556)) (q (w 0xf609d838f0a3e 0x19d445780b508e5 0xab427983e50556 0x239a023c38f0f36) (w 0x17ac05a859b090e 0xf3c1558a39115e 0xfbc001800d09e6 0x361c7804706d6))))))) (q (q (q (q (q (q (w 0x94c45785231731 0x14240cc82f70c6e 0x118c10e84d5087e 0xab41c785850996) (w 0x4ec006803c808f 0x36009801d0002 0xcfc02a80630111 0xffc1fe88bb016a)) (q (w 0x7e435f86ff01ea 0x166c5c58502807b 0x28e442885eb08ea 0x10dc02080550772) (w 0x104c20a803d06f6 0x1274535861f080a 0x1bfc20880e905a2 0x1c2c15683830d7e))) (q (q (w 0xac3d686f30e0e 0x123c5cd403d92ca 0x1c1c0bb85fd08ea 0xee447a8850809b) (w 0x1cc1bd804100aa 0x187c2028413082a 0x134074849d14d6 0x1c2c15686bf0dfe)) (q (w 0xc01d86f30e0e 0x259401587ad11fe 0x66c104404181ea 0x187c2f5820705b6) (w 0x3a41e7849d1472 0xec0208411007a 0x259437f802b0f5a 0x1bcc383870b055a)))) (q (q (q (w 0x4006802b09d6 0x2802006c013003a 0x2dc40c3403d8276 0x26419340418862) (w 0x280202ac0e7009b 0x2a43c8405d8132 0x1c8c054871e80bf 0x562031c7130c8a)) (q (w 0xfc31340658406 0x41a036c2830406 0x59c001407b8076 0x21e0da8002810b) (w 0xa054c1770005 0x12c00140af8fc6 0x2f60f880028097 0xa060c1750005))) (q (q (w 0x84400140498092 0x36e0ef8296818b 0x19fa075c93d0005 0x287c00140ed83be) (w 0x3d64a5800281df 0xa08aca2d0005 0x29dc001411b8c0e 0x4e62a680028247)) (q (w 0xa0a1c23f0005 0x6ac00140cb8196 0x5563178002829f 0xa0b0c1a90005) (w 0xe7400141678f8e 0x1c6038800282d3 0xa0b9c1db0005 0x2b8c001417594a6))))) (q (q (q (q (w 0x6600c800282ef 0xa0bdc1930005 0x6540014145828a 0xe1f3800282fb) (w 0x268a0bfc0990055 0x23dc4e94181821a 0x6260e2842e830f 0x1c3438a80130d45)) (q (w 0x3be09980ee8317 0x62a0c7c18f02b9 0x126c08e411f823e 0x1c3400687148327) (w 0x65e1f78772832b 0x1394275835f0055 0x11ec1bf4199815a 0x49c076832b03e6))) (q (q (w 0x5041d640ed8822 0x127415b811c824f 0x9440ca8af8823b 0x67e0678118832b) (w 0x101420b87130d06 0xe8a027ca6b009e 0x24b413b86170b36 0x3bc3228665041a)) (q (w 0x1a8c02780310692 0x1c342728715032a 0x1c7438f8723093a 0x2be4275802b0332) (w 0x67c389404f84a2 0x28f401884050816 0x1a8c275802b04ca 0x1c54391849d032a)))) (q (q (q (w 0x1c340cc871d09ca 0xd6a027c04f0e3e 0x24b401f836f0906 0x13402740ef8c96) (w 0x2d412f8666809f 0x13cc08c83cf07ca 0x102c0c3419583da 0x4b40ca872900ee)) (q (w 0x40440d86a51282 0x13c2728251015a 0x1cac39b81990e62 0x61c04c881a830f) (w 0x3435d418784a2 0x2b40068186832b 0xf3c5a488c0833f 0x17bc21a8047063a))) (q (q (w 0x29ac202858109a2 0xab40cf8aa305e2 0x61c2728199032a 0xac0278101015a) (w 0x1ada0cac25109d6 0x2b40808195001a 0x124a056c187009e 0xaac33788af016a)) (q (w 0x13441c7804707ca 0x40401386ad0002 0x3243bb88330056 0x13c2728251015a) (w 0x9e02681870332 0x11e3b185070c99 0x1c1c3218375021d 0x8ec08e404d804e)))))) (q (q (q (q (q (w 0x1a8400986fc809f 0x2cd2009c0270dea 0x2a82056c01303ae 0x4c080c01d00d6) (w 0x3401e40ad815a 0x1bd435086fd0002 0xc0154001804e 0x40eb872f09ce)) (q (w 0xec1e8400d815a 0x3403387290306 0x1a9439587371282 0x2b4000870d03ae) (w 0x285400189fe801b 0x7e413883968007 0xc35589b30782 0x1adc35686bb06d6))) (q (q (w 0x2b4000801d0d46 0x9f43424003801a 0xf3c46580b5016e 0x13842b0872f138a) (w 0x285c39b81830e52 0x4c352872b1282 0x92006c003023e 0x2a8448e86b308ea)) (q (w 0xdac10086bb09c2 0x3400e86b70d5a 0x36001811f0026 0x1ca4012c38f025d) (w 0x1eb401587370306 0x1a943958941142e 0x34001870d0e66 0x1aac3fb840c807b)))) (q (q (q (w 0x27fc4e789b30b32 0x28541b582010d76 0x7435186b70d5a 0xc0068001007a) (w 0x360718b348007 0xf603b85db0e51 0x127416a802910a1 0x158439787370053)) (q (w 0x3450b87ad09c2 0x1a9439587311282 0xc00986c30e66 0x19e0098101001b) (w 0x19c03bc4c50d75 0x7435b86ad0d6a 0xc009818b001a 0x1624277826c801b))) (q (q (w 0x16ca009c38f0146 0x1ca4205823d08b6 0x1cdc273802b0026 0x2504071872f0882) (w 0x1c34399872b0e62 0x340008003003a 0x28c19784408027 0xe3c08c8073016a)) (q (w 0x12cc4ff4067855a 0x16040fc811700ce 0x29ac30f863f080a 0x1aec17882ad005a) (w 0x1adc35686b506d6 0xc00986a30d4a 0xaa009c00d0002 0x285c3d6803d004a))))) (q (q (q (q (w 0x1ccc39587311282 0x340008003003a 0x1dc35a40018026 0x1a8c35286b70d5a) (w 0x600180130002 0x1c2c026834905a1 0x2001c001004e 0x1ac006c0270036)) (q (w 0x13d4323401396c2 0x1cba00ec12d0f92 0x13840068001099a 0x28e4426835c804b) (w 0x1edc1e780cf03d2 0x57c1e58149016a 0x134c00b87e503a2 0x28426e871b0d9a))) (q (q (w 0xc8200bc20109c2 0x10a456f402d8106 0x5a01ec85d0062 0x340098025099a) (w 0x20a009cb610002 0x28401d804515d6 0x13340098b44802f 0x1dba009c00d0002)) (q (w 0x9c37e84e1099a 0xf42009c0130002 0x258c1e840258096 0x12c1b8404d871e) (w 0x12c140817c80cf 0x34025c1230b12 0x167c0ae400d8002 0x1ae208814303fe)))) (q (q (q (w 0x1bea033c09d00cd 0x259409d8201137e 0x1ce01386f50de6 0x14413783df1471) (w 0x1cdc44a83cf016a 0xfa41c78585061a 0x16da028c70d0142 0x1a1405d80310252)) (q (w 0x148c036864709ea 0x237c2f585e3103e 0x14439487370816 0x1cc000870d0e5e) (w 0xf8a028c013001a 0x11044898031080a 0x13bc05983cf019e 0xe3c2c2830d0762))) (q (q (w 0x1d8203bc2630142 0x20c06e85eb00be 0x4d42e883a9007e 0x1441008077007a) (w 0x4c00080730142 0x279c0154051801a 0xedc236405f80a2 0x1fdc51c89c907a6)) (q (w 0x20ec13285990946 0x26cc0e882ad139e 0x1c6c3668779098a 0x8041b584e7167a) (w 0x34028802b00be 0x2bac4ac8b9e80a3 0xbbc394812109ea 0x250405082d90e62))))))))) (q (q (q (q (q (q (q (q (w 0x17e013870d0dea 0x4c028835f0005 0x18c4d980468007 0x170c2f58617089a) (w 0x4d41d4803f0106 0xbbc16c836b007a 0x17c10080030142 0x4c028800d0002)) (q (w 0x1cc400e87368007 0x340098001002a 0x9c37a870d00a2 0x3b437d401d9282) (w 0x1c2c26289b30e0a 0x4c01386f312ca 0x3400e820100a2 0x33c5c18664807b))) (q (q (w 0x102c01885270e26 0x185451e82650fee 0x5438e8237093a 0x742023c36b0e46) (w 0x170c41d881f024e 0x954257405f8402 0xc741ac82ed076e 0x10440c8859f03a6)) (q (w 0x2aa433c406386d6 0x33c018853b04ca 0xedc016803b0216 0x18c1b5820107aa) (w 0x115c000804700be 0xc015801d007a 0xc6009800d00a2 0x57c4e78b4303c9)))) (q (q (q (w 0x17ac136859b103e 0x1ce16e8a3904e2 0x17c03182010062 0xf422b8001008e) (w 0x144001802b003a 0x15ea018c013001a 0x2051cb3b098a 0xea2056c03d013a)) (q (w 0xec01f8109026e 0x8041db80a3005a 0x11c02f806306d6 0x7401e84570002) (w 0x3402880030056 0x1cc05680310026 0x11c02f8063015a 0xac00e8201007a))) (q (q (w 0x3402884570006 0x27a2001c0130002 0x1c1c009806b004a 0x7600080270006) (w 0xb61e082710245 0x1a5c05a8bb507e5 0x174402481350fca 0xc8c3cd82ad005a)) (q (w 0x27a4050804d0eca 0x1c1c000871f0e66 0x743c98013004e 0x1c1c00080670006) (w 0x2e7a00ec0270006 0x4d42e88aeb0612 0x2c7c19182f90d2e 0xbbc16c87650f26))))) (q (q (q (q (w 0x1ccc01387070142 0x22b4489402d8e3e 0x2cc0fc88890016 0xe3c03b83cd12c6) (w 0x4050801d0e66 0x98c01380030e0e 0x2bac4d9400b8026 0xc38f87330ba2)) (q (w 0x3643f24031803a 0x1d940188135008a 0x9c38380010f36 0x110427740318006) (w 0xc41c7800b0762 0xc38380130142 0xc4f48001004e 0xc24041897c8017))) (q (q (w 0x1c1c39985d115d6 0x2c016802b004e 0x40098003003a 0x2d424b886c805b) (w 0x279416984f504e2 0x1ccc0098015163e 0x9c00187070e3e 0xb4005801d0002)) (q (w 0x9c0018707013a 0xc1c3b740038002 0x1bf400080250006 0x2e00980270006) (w 0x9bc44a838f01b1 0x1f9405a8291042a 0x1b43278135008a 0x273c2c887b70b06)))) (q (q (q (w 0x438a8777055a 0x1dbc00980270dfa 0x1cac3b9800b0402 0x139c01580a10006) (w 0xc37e80010ede 0xab43bb400b804e 0x534577856e803b 0x543b881a3003a)) (q (w 0x4c22b86fd0d96 0x80400580270e2a 0xc3958773001a 0x400186fd013a) (w 0x1bc43554001804e 0x2e271817e8007 0x4006c31502fd 0x9c07381850a76))) (q (q (w 0x4345af40138002 0xb241438b5c803b 0x9c073810d003a 0xdf2000c0010026) (w 0x2d7c164401386c6 0x2642f3401d821a 0x9e1458000804b 0xb6000844302ed)) (q (w 0x401681391401 0x5cc0ea8170805b 0x5dc22185290bea 0xb60008087005a) (w 0x2018c2290001 0x6cc000403d857a 0x1160438000807f 0x2023c0d10001)))))) (q (q (q (q (q (w 0x334000404981a6 0x14614e8000809b 0x202fc2a10001 0xa8c0004063853e) (w 0x1ae115800080cf 0x2036c1af0001 0x111c0004073857e 0x20e235800080ef)) (q (w 0x2043c26b0001 0x277400040a381d6 0x2ce26d8000815b 0x205bc02701ed) (w 0x46c00040bb9496 0x33e3de8000819b 0x2068ca5d0001 0xcec00040d385d2))) (q (q (w 0x38e294800081b3 0x2c1a075c5310001 0x18400040ed804e 0x3de2af800080c3) (w 0x2010c0210001 0x18e400040cb8196 0x42654380008203 0x2087c5f50001)) (q (w 0x5a4000411b8bf6 0x47e1a58000823b 0x2090c3eb0001 0x9c011407180e2) (w 0x9e0b680008047 0x2072c0e50001 0x72c00041278aa2 0x3c607880008253)))) (q (q (q (w 0x2096c1510001 0x156c000413582ee 0x4e60b58000826f 0x20a1c2490001) (w 0xbac00040198032 0x5461268000829b 0x20b4c1710001 0x4ac000416b82f6)) (q (w 0x23e04780008257 0x2004c0090001 0x10140844001803e 0x3140ba401f863a) (w 0x140427884f2818b 0x2804556802d0882 0xa1404280e482db 0x5c60368168810b))) (q (q (w 0xe6c2f3417382da 0x37c329417582da 0x59c2c4814504e2 0x138439786b30d26) (w 0x1c40ba812701a6 0x5b40b98085023e 0x3c40db40d393a2 0x167c16081d50b12)) (q (w 0x5cc08f80d301c6 0x5b40168441010a 0x70405b400d801a 0x2d401d808e805b) (w 0x472047c0fb01fe 0x20405a80f9060a 0xdec44a80cc816f 0x2dc07e83f10076))))) (q (q (q (q (w 0x17842a78805011e 0xdac205842f0bd6 0x27d45008a0f1582 0x23e0068aad026a) (w 0x234424480bf0059 0x153c402885f0186 0x10bc53585eb0bc2 0xdac24e83230816)) (q (w 0x27d45d48a0f1582 0x1740068a0b011e 0x130c1f6402d93e2 0xb142f083af100a) (w 0xc8c2058a6b11be 0x2ae43b087910e5e 0x4d4006807109c2 0x944e8802d0886))) (q (q (w 0x17601d8208804b 0x1aac39480fd059a 0x178c2cd854f0c12 0xa9442e88df0bd6) (w 0x4ac0048007016a 0x1ac022811d01c6 0x2e845e2408f80e2 0x4ac05a82a510ba)) (q (w 0xdec0b8810f01c6 0x34047844100ee 0x1de016802500e2 0x151c166805d12ad) (w 0x2d415286090b26 0x38c0958009000e 0x1c40358045023a 0x11041cd813880bb)))) (q (q (q (w 0x1ab43ad872b00ba 0x94035800d00ee 0x4540c2400d805a 0xb4012806b001a) (w 0x3400c8a00801b 0xf4039815c804b 0x17600c85e6805b 0x38c0ae81d501e9)) (q (w 0x48c0b8828100ba 0x360068025010a 0xc942b8818d02b9 0x6e2012c143019e) (w 0x2d8202ec0fd091a 0x11420d800d0342 0x1aac0ac863e808b 0x1aec25a86ad0d6a))) (q (q (w 0x75408d40718d6e 0x440fa82130116 0x2a42b880bd022e 0x281a022c00d008a) (w 0x1bf2011c5150046 0x1744039c4eb05ea 0x31417e802b103a 0x34036815d03ea)) (q (w 0x7d40ea8a8080db 0x2a400889e1017a 0x34036805f004a 0x1c417a845e804b) (w 0x16442e9405f8ba2 0x1c62a587a710b2 0x11c038805d1039 0x13ec5d1802b00be))))))) (q (q (q (q (q (q (w 0x45c05785d108ea 0x3d42b881f90022 0x9405a806d0152 0x154006804502a2) (w 0x8e011802a804b 0x17642e8a8b0171 0x17455186010d55 0x73c02b847510ba)) (q (w 0xa940a8800102c2 0x2594017405d8196 0x145440d87070dfa 0x17401584eb01d2) (w 0xbe06582a502a2 0x13ec5d180730055 0x174400884b5015e 0xbc0fc80a3029e))) (q (q (w 0x54c0a1816b0336 0xdec0598435001a 0xbe022802500c2 0x153c42f80fb0005) (w 0xd8425c86170c1a 0x264c01a83530102 0x11d423d84fb03e6 0x40b0838b000a)) (q (w 0x340a781f90662 0x13ec04581548007 0x11c01181610006 0x2cc21a81570956) (w 0x1840a8802f016a 0xe022800d004a 0x1bf44b280d90c3d 0x206c27582b90e0e)))) (q (q (q (w 0xc6a01ac02b0a2a 0x11ec17d8313061e 0xddc01b835303e6 0xfdc01a81f9029e) (w 0x35c1c7838d07f6 0xbc0548003000e 0x940ab84ab00c2 0xe006804502a2)) (q (w 0x4440c2803d00f9 0x9401883f90006 0x4dc2584003808a 0x394140817d0022) (w 0xe00680030182 0x6401584eb0035 0xe001804b0006 0x2b7c0e089d901d9))) (q (q (w 0x3610080a703ca 0x660a083ad0d85 0x164423a87b70535 0x9610087cb08ee) (w 0x1a02017c3db03d5 0x105c18e84050212 0x17ac2e18a1111be 0x138c4c9802a806b)) (q (w 0xd42a78a630102 0x1bf43838003001e 0x259405585aa806f 0x1bec271802b0dfa) (w 0x1c2c0078707006e 0x1a84556800311fe 0x2445b0400f89ca 0x5bc0724037801e))))) (q (q (q (q (w 0xfec47d403d850a 0x2b41a182ab065a 0x5340b481d3007e 0x3c01b8443004e) (w 0x1caa013c0370bce 0x1cdc36187310052 0x86a014c3b308ae 0x20423a87f70b6a)) (q (w 0x7a442a85770aea 0x9413880e502be 0x96100804306d6 0x80441b804f1029) (w 0x2e441b4804594b2 0x1ddc20f8617087a 0x1b2c3b580c90ee2 0x9440148201004a))) (q (q (w 0x965b0804308ae 0x185c49383730089 0x3a014c41f0bd6 0x960138003004a) (w 0x1e443b7849d0051 0x2ae427086cd0ef2 0x2cd410082510086 0x9c001800f004a)) (q (w 0xf3c0a38674804b 0x1dcc3bf84bd090a 0x3cc29d807e804f 0x34401680330712) (w 0x2cc428584051672 0x9c28e823309ae 0x3fc07e8081016a 0x1dfc16585910f4e)))) (q (q (q (w 0x7ec575803d0da2 0x18dc001873303fa 0x1e6c3b985eb06c6 0x9c04d86748053) (w 0xd8c3bf84bd090a 0x14843b240278ee6 0x231c28e802909ae 0x1dfc2f58637004e)) (q (w 0x7ec3b9879b0da2 0xa6001873303fa 0x47c0cd816503d5 0x9143b2402d84a2) (w 0xe04102855d005a 0xb2c58180fd056a 0xa42cd881f0a9e 0x115c3cd86d10efe))) (q (q (w 0xc39981fd007a 0x26c23383ca8053 0x392016c3e500b6 0xa6014827102f2) (w 0x9ec072802d0ce9 0xb3416788c704e2 0x17ac01384a10b22 0x1dfc0018029083e)) (q (w 0x2d14399879b0da2 0x3c01284c1044a 0xdc52d400f8006 0x66c028400f801e) (w 0x49c3f88337054a 0xe641c940258102 0x178400981fb03fa 0x6940f540278b22)))))) (q (q (q (q (q (w 0xa62b1824702ca 0x8142ae8165005d 0x9e403c402d83fa 0x4c2f5859b005a) (w 0x298c03481fd0052 0x10c01387a701fa 0x1dfa014c0270f6e 0xb6224844b1722)) (q (w 0x522007c00b001d 0x139400d402f85fa 0x105c2b44033801e 0x4409b8470806f) (w 0xcc007817913c6 0x17ac4de89188023 0x2843f280170b86 0x2d14397876f06d6))) (q (q (w 0xc27080110bce 0x1d2a008c033001e 0x9c401785610baa 0x3c04e800313ca) (w 0x2c4090401789c6 0x179c5a2872f0ede 0x13442e84e1002e 0xc01980110092)) (q (w 0x2ea005c00b001e 0x2b7c0f382a50336 0x4a2007c59b103e 0x298c07e8081016a) (w 0xc021800b0006 0x199c4a080e08023 0x22448340178e56 0x214c3d38026805f)))) (q (q (q (w 0x1b443cd87070dca 0x13043b986750efe 0xbe044802b005e 0x8ec42c819307b9) (w 0x152c09f819b0382 0x298c57383370fe2 0x80422b800b0086 0xbc2b580338006)) (q (w 0xac50a8003002e 0x614005835f0112 0x19c42508012805f 0x16441008a0f13e2) (w 0x282c3e585990fee 0x1edc42c8019005a 0x27bc3e585910b2e 0x40c28003005e))) (q (q (w 0x259406e40138016 0x10c58289f10e06 0xc00580010402 0x197c13b86a0807b) (w 0xbc00989ef007a 0x4e0178a01030a 0x1ca200ac00b0029 0x1c9c000840d0b56)) (q (w 0x443d385e109ce 0x24352872b0e5e 0x61400980150016 0xf60058086805f) (w 0xb2c15280f702d1 0x1e9c2c8803d04e2 0x1ada01ec00b0022 0x11600183d505ba))))) (q (q (q (q (w 0x2b5416e84070b01 0xc02286a90002 0x116356865f0016 0x114025c271010d) (w 0x2c0c2802f007a 0x132c39440138026 0x10c452082ed079e 0x25040058003014a)) (q (w 0x1cc4395881b005f 0x152c2df8a170026 0x1a9426387a70bc2 0x61400186670dea) (w 0x259451286fa807b 0x1c1438586fd0276 0x2c000820107de 0x61400980030086))) (q (q (w 0x6741cc4045807a 0x214c19b85e104f6 0x1bf407f80290f4e 0x1afc37f88ff0cc6) (w 0x22428a80e909d6 0x4c22b80450056 0xa601e81850006 0xa601480451401)) (q (w 0xbc40008b7b11b5 0x1aec022c00b0006 0x9dc35681850026 0xa432f803d0d42) (w 0x3aa014c029103a 0x1f2c0f4827102be 0xf600580030402 0x4c395802f0e61)))) (q (q (q (w 0x152c2df80030086 0x61400887a70bc2 0xf4000402f8052 0x2c0018043005e) (w 0x1e9c2c8854b0ae6 0xbe01481850022 0xbc00180170e4d 0x940238128802f)) (q (w 0xe5402080271672 0x19d42b287730efe 0xbc58485e10012 0x1e9c2c88017007a) (w 0x10c008854b0ae6 0xc01481850016 0x2c02580448023 0x5e00580090d5a))) (q (q (w 0x1adc46d88a51471 0x5c35483d505e2 0x4432f86a50d5a 0x4c00181850012) (w 0xd7a008c00b0052 0x5e58780138016 0x223a012c04900ad 0x2164508848903c2)) (q (w 0x17842f2883b10be 0x9439483230b56 0x44a08737093a 0x1cc404c80030016) (w 0x1cac37a8011002e 0x3540268180802f 0x5e00b881a804f 0x2c4c1e788d30e51)))))))) (q (q (q (q (q (q (w 0x259c05a804906f6 0x3c409688950042 0x26405080830252 0x1cac00580170022) (w 0x12404e81288043 0x544f340298016 0x23b42674015802e 0x1ca421a840b075e)) (q (w 0x1cc400480290272 0x440058733002a 0x8439383d5002e 0xc3200ac6670e56) (w 0x29ea00bc049013e 0x42c03180670076 0xe407940218006 0xb4c01f80db027a))) (q (q (w 0x10ac018807f015a 0x26408283a70042 0x54000820104c6 0x4400b80050006) (w 0xa3c34040058016 0x283c46f825d0bd6 0x13442e89f10ce2 0x54001809f000a)) (q (w 0x5c00980010132 0x572002c00b0022 0xcac01f81f31252 0x1d405680b308ca) (w 0x2804009c00b0822 0x8600880050092 0xfc0ae847d06fd 0x104412184110166)))) (q (q (q (w 0x140108a01005f 0x1a7c56a40058016 0x7cc20282e7087e 0x44c08c8317115e) (w 0xc024838f088a 0x31a010c0990016 0x21643fb834901de 0x215c51b87b71076)) (q (w 0x2b542c885970b32 0xc61b580990f96 0x156424e88c704c9 0x1afc37f87050e16) (w 0xecc001827704f6 0xe600580010132 0x19e433980590cd9 0xc01080310072))) (q (q (w 0x115c00580010132 0x217402481188043 0xd242d682b1080a 0x20ec42c80ef0c9e) (w 0x276c2c885970f6e 0x19bc37e87710eee 0x404c80030042 0x4400a80050016)) (q (w 0xc413b86708043 0x8400d802513e2 0xc00a80110002 0x1c2a010c00b000a) (w 0x9dc42c8705111e 0xf5429382dd0bca 0x20cc450836b0402 0x14008802710fe))))) (q (q (q (q (w 0x840158003002a 0x140148010800b 0x1d6c2d686088043 0x164c56a80258d1a) (w 0x13413882cf10ba 0x4a41348201016a 0x1ac00180a10002 0x92013c00b0012)) (q (w 0x16643fb83a111be 0x9c442e8b030b26 0x4a413480b5009a 0x2c004806b0006) (w 0x540028021004e 0x14008809d0022 0x160028011003a 0x2611b88a50f71))) (q (q (w 0x2b42008c043025d 0xa640024015970a 0x54399401d8016 0x2b3c0c48a028043) (w 0xcc3cd857d1672 0xc0108b03005a 0x1dcc11887768043 0x178400c80210e56)) (q (w 0x150442c85730b22 0x12342a3854b0f4e 0x1e0038003011a 0x1c2c100841f0069) (w 0x1bd437e870711fe 0x2d402380070dfe 0xc0058a150026 0x2802003c01d0056)))) (q (q (q (w 0x93a003c007003a 0x2c0358005012e 0x2c3a003c0070043 0x2c000800307de) (w 0x1c0c4b28102804b 0x27c401286f511fe 0x282c001800b0002 0x1c005802e804b)) (q (w 0x1c0128a00800f 0xfbc00040078042 0x1a012c0030016 0x25c002402780aa) (w 0x9a4037818e8053 0x4ac01f80290106 0x9c002800b00d6 0x14a003c0070222))) (q (q (w 0x544a08a17011a 0x5639980030016 0x11c00581ed0231 0x1cac00a881b004f) (w 0x44001401593de 0xc9c005838f0002 0xb7a008c003032e 0x7e0218ad1003e)) (q (w 0x1a02008c0110029 0x560018037003e 0x541dc89650011 0xc38287070e16) (w 0x1bd4005813b0056 0x2600380110dfa 0x250450b80ab085d 0x8c001800507ca)))))) (q (q (w 0x1cac39487370816 0x9401140118012 0x1c2a008c0090022 0x1bec37a870700b2) (w 0x1bf400180070e0a 0x28f2004c0090022 0x207433d80270a32 0x1adc35d82f1006e)) (w 0x1ad435686a50006 0x1a8450480070012 0x154003c0210012 0x13)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429339760),(1,46),(2,152),(3,1294368),(4,1491102),(5,115),(6,3568530311641635819797157393001582385713922080),(7,8782825624177350876732100889018382),(9,129208120205466),(11,120410952949874),(12,20267261987),(13,12215115830),(14,1794263),(21,1753174),(23,129208120197234),(26,8762543221525465607149761039958030),(27,309519165923789298673947770909),(36,14698143899),(38,10671595675),(42,1490977),(50,309519165923789312967598931985),(53,12282388594),(61,87971601793039),(115,12214255649),(116,128657223237738),(128,118208171581593),(146,10470162465),(152,126453501706273),(165,126454441230369),(173,70730646931614497103020064),(191,704545),(231,15503909017),(295,100617260572822),(330,30242857880608927872891971993631850528),(370,1040451924875460722),(377,31133049948863736691679246),(396,569507429509234136301787545647),(403,1753143),(650,14362787964),(669,15503646873),(681,1035913683047817277),(717,3547457),(733,34155991763780352531103776),(744,1179729),(1037,14362787904),(1039,3547439),(1049,12214599767),(1070,14631010397),(1087,12214730839),(1271,15436529728),(1272,15436529760),(1278,10671562897),(1280,15436791990),(1283,119861130215514),(1397,9664077871),(1409,11806618804453869215776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x14273853b0295 0x1e004800702fe 0xb92004c0490025 0x46002800b012a) (w 0x1c0058009005d 0x13ac01a85148013 0x124083803b001e 0x3e00182010056)) (q (w 0x3a428a80370d01 0x20cc007813309d6 0x21fc001802b000a 0x24008802b1036) (w 0x27f4323400f800e 0x1ccc39b872900ca 0x14001872b0e62 0x73c0024011800e))) (q (q (w 0x564fe80048027 0x3a428a8295140d 0xac419801509d6 0x3c00882010026) (w 0x260018009000e 0x243838001064d 0x1a004c0550016 0x244f7400f802a)) (q (w 0x6c0b1800c8023 0xb3400c85530476 0x11242cd881f1606 0xc21785bb0bd6) (w 0x27c400280070202 0x14080801710ba 0x2bac0058481000e 0x440018009001e)))) (q (q (w 0x2400785d11402 0x418c802a801b 0x2bac00585d1001a 0x60018009001e) (w 0x24500801d02b5 0xc0078aeb0002 0xbcc026807a8003 0x4c457581250ba2)) (q (w 0x4340bf80e7001e 0x2400380030002 0x1ac049824e8003 0x1400580070002) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h59 h67 h95 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1191,(R (R Z2326 u111 111) u125 125),Z3806⟩,⟨Z512,(R u124 Z1424 124),Z2700,Z3944⟩,⟨Z751,(R u34 Z1801 34),(R u124 Z3117 124),Z4043⟩,⟨(R u18 Z974 18),Z2076,Z3582,(R Z4146 u120 120)⟩⟩,⟨⟨(R u1 Z205 1),Z1259,(R (R Z2378 u112 112) u126 126),Z3852⟩,⟨Z557,(R (R Z1497 u95 95) u125 125),Z2762,Z3964⟩,⟨Z789,(R u39 Z1855 39),Z3337,Z4062⟩,⟨Z1037,(R u34 Z2137 34),Z3633,Z1037⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1305 18),(R (R Z2537 u81 81) u97 97),Z3900⟩,⟨Z632,(R (R Z1552 u96 96) u126 126),Z2922,Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z3452,Z4093⟩,⟨(R u18 Z1081 18),(R Z2192 u47 47),Z3686,(R u18 Z1081 18)⟩⟩,⟨⟨Z403,Z1369,(R u59 Z2614 59),Z3922⟩,⟨Z690,(R u98 Z1735 98),(R u63 (R u59 Z3029 59) 63),Z4024⟩,⟨Z922,Z2011,Z3505,Z4127⟩,⟨Z1132,(R u124 Z2257 124),Z3758,Z1132⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1199,Z2331,Z3817⟩,⟨Z522,(R u124 Z1436 124),(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1811 34),(R (R Z3199 u61 61) u64 64),Z4047⟩,⟨(R u18 Z985 18),Z2091,Z3595,(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),Z1268,Z2450,Z3866⟩,⟨Z586,Z1502,Z2789,Z3970⟩,⟨Z793,Z1877,Z3395,(R Z4069 u96 96)⟩,⟨Z1044,(R u98 Z2152 98),Z3641,Z1044⟩⟩,⟨⟨Z334,(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z638,(R (R Z1628 u31 31) u64 64),Z2946,Z3997⟩,⟨(R u18 Z887 18),(R u98 Z1943 98),Z3463,Z4114⟩,⟨(R u18 Z1094 18),(R (R Z2219 u111 111) u123 123),Z3706,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),Z2636,Z3926⟩,⟨Z702,(R u98 Z1740 98),(R u63 (R u59 Z3036 59) 63),Z4028⟩,⟨(R u67 Z949 67),(R u39 Z2017 39),Z3521,(R Z4132 u126 126)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2276,Z3763,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1214,Z2339,Z3829⟩,⟨(R u67 Z543 67),(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨Z780,(R u98 Z1828 98),Z3318,Z4054⟩,⟨(R u82 Z999 82),(R (R Z2112 u73 73) u97 97),Z3614,(R Z4157 u126 126)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1286 u73 73) u81 81),(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨Z613,Z1509,Z2878,Z3974⟩,⟨Z797,(R (R (R Z1904 u69 69) u97 97) u103 103),Z3412,(R Z4074 u96 96)⟩,⟨Z1053,(R u98 Z2161 98),Z3661,Z1053⟩⟩,⟨⟨Z377,Z1341,(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3488,Z4118⟩,⟨(R u82 Z1108 82),Z2224,Z3729,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1394,(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨Z721,(R u39 Z1752 39),(R u128 (R u124 Z3109 124) 128),(R Z4033 u126 126)⟩,⟨(R u67 Z953 67),Z2025,Z3538,(R Z4136 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3773,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1242,Z2351,Z3847⟩,⟨(R u67 Z547 67),Z1481,(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨Z784,(R u98 Z1841 98),Z3325,Z4058⟩,⟨(R u82 Z1011 82),(R u34 Z2126 34),Z3618,(R Z4162 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1297 18),Z2511,Z3881⟩,⟨Z622,Z1516,(R (R Z2884 u55 55) u64 64),Z3978⟩,⟨Z814,(R u34 Z1916 34),Z3434,Z4081⟩,⟨(R (R Z1072 u69 69) u81 81),(R u59 Z2180 59),Z3670,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z399,(R u59 Z1356 59),(R u59 Z2596 59),Z3915⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 Z1714 34),(R Z2989 u60 60),Z4018⟩,⟨(R u82 Z912 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3495,(R Z4123 u126 126)⟩,⟨(R u82 Z1119 82),Z2241,Z3739,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z483 u2 2),Z1406,(R Z2671 u60 60),(R Z3939 u126 126)⟩,⟨Z735,(R u67 Z1781 67),(R u124 Z3113 124),Z4039⟩,⟨(R u67 Z963 67),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3553,Z4141⟩,⟨Z1182,Z2311,Z3799,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1192,(R (R Z2328 u111 111) u125 125),Z3808⟩,⟨Z513,Z1428,Z2710,Z3945⟩,⟨(R Z771 u95 95),(R u34 Z1802 34),(R u124 (R Z3121 u123 123) 124),Z4044⟩,⟨(R u18 Z981 18),Z2077,Z3589,Z4147⟩⟩,⟨⟨(R u1 Z206 1),Z1260,(R (R Z2379 u112 112) u126 126),Z3854⟩,⟨(R u67 Z558 67),(R (R Z1499 u95 95) u125 125),Z2767,Z3965⟩,⟨Z790,(R u39 Z1866 39),Z3339,(R Z4064 u126 126)⟩,⟨Z1038,(R u98 Z2145 98),Z3635,Z1038⟩⟩,⟨⟨(R u39 Z320 39),(R u18 Z1306 18),(R (R Z2538 u81 81) u97 97),Z3901⟩,⟨Z633,Z1617,(R u59 Z2926 59),(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z3458,(R Z4095 u120 120)⟩,⟨(R u18 Z1087 18),Z2198,Z3688,(R u18 Z1087 18)⟩⟩,⟨⟨Z404,Z1370,Z2623,Z3923⟩,⟨Z694,(R u98 Z1736 98),(R u63 (R u59 Z3030 59) 63),(R Z4025 u112 112)⟩,⟨Z935,(R u39 Z2013 39),Z3506,Z4128⟩,⟨Z1135,Z2258,Z3759,Z1135⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1200,Z2332,Z3823⟩,⟨Z525,Z1447,(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1813 34),(R (R Z3200 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨(R u18 Z986 18),Z2093,Z3596,Z4153⟩⟩,⟨⟨(R u1 Z213 1),Z1274,(R (R Z2456 u47 47) u64 64),Z3868⟩,⟨Z587,Z1503,(R (R Z2801 u120 120) u126 126),Z3971⟩,⟨Z794,Z1886,Z3397,(R (R Z4070 u96 96) u112 112)⟩,⟨Z1046,(R u98 Z2154 98),Z3642,Z1046⟩⟩,⟨⟨(R u67 Z343 67),(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨Z639,(R (R Z1629 u31 31) u64 64),Z2958,(R Z3999 u112 112)⟩,⟨(R u18 Z890 18),(R u98 Z1944 98),Z3464,(R Z4115 u112 112)⟩,⟨(R u18 Z1095 18),(R (R Z2221 u111 111) u123 123),Z3716,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1391 u123 123),(R (R Z2641 u119 119) u123 123),Z3929⟩,⟨Z704,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u59 Z3037 59) 63),Z4029⟩,⟨Z950,(R u39 Z2019 39),Z3524,(R Z4133 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2294,Z3764,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1234 u96 96) u120 120),Z2341,Z3830⟩,⟨Z544,(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3955⟩,⟨Z781,(R u98 Z1829 98),Z3319,Z4055⟩,⟨(R u82 Z1000 82),(R (R Z2115 u73 73) u97 97),Z3615,(R Z4158 u120 120)⟩⟩,⟨⟨Z287,Z1288,(R Z2461 u64 64),Z3877⟩,⟨Z616,Z1510,(R (R Z2880 u55 55) u64 64),Z3975⟩,⟨Z804,Z1905,Z3417,(R (R Z4075 u96 96) u120 120)⟩,⟨Z1058,Z2170,Z3663,Z1058⟩⟩,⟨⟨Z378,(R u59 Z1345 59),(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨Z660,(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨(R u82 Z907 82),Z1955,Z3489,Z4119⟩,⟨(R u82 Z1109 82),Z2228,Z3733,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1395,(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨Z722,(R u39 Z1763 39),(R u128 (R u124 Z3110 124) 128),Z4034⟩,⟨(R u67 Z960 67),Z2028,Z3540,(R (R Z4137 u112 112) u120 120)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3774,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z159,Z1247,Z2362,Z3848⟩,⟨Z548,Z1490,Z2753,(R Z3960 u126 126)⟩,⟨Z785,Z1850,Z3327,Z4059⟩,⟨Z1023,(R u34 Z2131 34),Z3619,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2512,Z3895⟩,⟨Z628,Z1525,Z2912,(R Z3980 u126 126)⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1918 34),Z3439,Z4083⟩,⟨(R (R Z1074 u69 69) u81 81),(R u59 Z2184 59),Z3680,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z400,(R u59 Z1357 59),(R u59 Z2602 59),(R Z3917 u126 126)⟩,⟨(R (R Z670 u69 69) u73 73),(R u34 Z1719 34),(R u124 Z2994 124),(R Z4019 u96 96)⟩,⟨(R u82 Z914 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3496,(R Z4124 u112 112)⟩,⟨(R u82 Z1120 82),(R Z2247 u60 60),Z3741,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z484 u2 2),Z1411,(R u124 Z2681 124),Z3940⟩,⟨(R (R Z747 u31 31) u47 47),(R u67 Z1782 67),(R u128 (R u124 Z3114 124) 128),Z4040⟩,⟨Z970,Z2064,Z3560,Z4142⟩,⟨Z1184,Z2320,Z3800,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1196,Z2329,Z3809⟩,⟨Z518,(R u124 Z1429 124),(R (R Z2721 u55 55) u61 61),(R Z3946 u96 96)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1803 34),Z3197,Z4045⟩,⟨(R u18 Z982 18),Z2083,Z3591,Z4148⟩⟩,⟨⟨(R u1 Z207 1),Z1262,(R (R Z2381 u112 112) u126 126),Z3857⟩,⟨Z565,Z1500,Z2768,(R Z3966 u96 96)⟩,⟨Z791,(R u39 Z1867 39),Z3341,(R Z4065 u96 96)⟩,⟨Z1039,(R u98 Z2148 98),Z3637,Z1039⟩⟩,⟨⟨(R u67 Z331 67),(R u18 Z1308 18),(R (R Z2539 u81 81) u97 97),Z3902⟩,⟨Z634,Z1620,(R u59 Z2927 59),Z3989⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z3460,Z4097⟩,⟨(R u18 Z1088 18),Z2200,Z3697,(R u18 Z1088 18)⟩⟩,⟨⟨Z405,Z1375,Z2624,Z3924⟩,⟨Z695,(R u98 Z1737 98),(R u63 (R u59 Z3031 59) 63),Z4026⟩,⟨(R Z941 u3 3),(R u39 Z2014 39),Z3517,(R Z4129 u120 120)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u124 Z2259 124),Z3761,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1202,Z2333,Z3826⟩,⟨Z531,Z1455,Z2733,(R Z3952 u112 112)⟩,⟨Z777,(R u34 Z1815 34),(R (R Z3201 u61 61) u64 64),(R Z4050 u96 96)⟩,⟨(R u82 Z997 82),Z2096,Z3604,(R Z4154 u120 120)⟩⟩,⟨⟨Z249,(R (R Z1282 u73 73) u81 81),(R (R Z2458 u47 47) u64 64),Z3873⟩,⟨Z588,Z1504,(R (R Z2805 u120 120) u126 126),(R Z3972 u112 112)⟩,⟨Z795,(R (R (R Z1900 u69 69) u97 97) u103 103),Z3399,(R Z4072 u96 96)⟩,⟨Z1048,(R u98 Z2157 98),Z3644,Z1048⟩⟩,⟨⟨Z353,(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨Z647,(R (R Z1630 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨(R u18 Z891 18),(R u98 Z1948 98),Z3465,Z4116⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3725,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3930⟩,⟨Z713,Z1746,(R (R u59 Z3042 59) u60 60),(R Z4030 u120 120)⟩,⟨(R u67 Z951 67),(R u39 Z2020 39),Z3525,(R Z4134 u112 112)⟩,⟨Z1158,(R (R Z2297 u47 47) u61 61),Z3765,Z1158⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1235,Z2343,Z3831⟩,⟨Z545,(R (R Z1473 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨Z782,(R u98 Z1836 98),Z3321,(R Z4056 u112 112)⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),Z3616,Z4159⟩⟩,⟨⟨Z288,(R u18 Z1290 18),Z2488,Z3878⟩,⟨Z618,Z1513,(R (R Z2881 u55 55) u64 64),Z3976⟩,⟨Z805,(R u34 Z1910 34),Z3420,(R Z4076 u96 96)⟩,⟨Z1064,(R u59 Z2173 59),Z3665,Z1064⟩⟩,⟨⟨Z379,(R u59 Z1350 59),(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 (R u1 Z1668 1) 34),Z2965,(R Z4015 u126 126)⟩,⟨(R u82 Z909 82),(R u39 Z1962 39),Z3491,(R Z4120 u120 120)⟩,⟨(R u82 Z1113 82),Z2230,Z3735,(R u82 Z1113 82)⟩⟩,⟨⟨Z429,Z1399,Z2647,(R Z3936 u120 120)⟩,⟨Z724,(R Z1770 u3 3),(R u124 Z3111 124),(R Z4035 u96 96)⟩,⟨Z961,Z2031,Z3542,(R Z4138 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3793,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1248,Z2364,Z3849⟩,⟨(R u67 Z555 67),(R (R Z1495 u95 95) u125 125),Z2755,Z3961⟩,⟨Z786,Z1852,Z3328,Z4060⟩,⟨Z1027,(R u34 Z2132 34),Z3620,(R Z4166 u126 126)⟩⟩,⟨⟨(R u39 Z309 39),(R u18 Z1302 18),Z2513,Z3896⟩,⟨Z630,Z1532,(R u59 Z2914 59),Z3981⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1922 34),Z3445,(R Z4085 u112 112)⟩,⟨Z1076,(R u59 Z2186 59),Z3682,Z1076⟩⟩,⟨⟨Z401,(R u59 Z1361 59),(R u59 Z2603 59),Z3918⟩,⟨Z671,(R u34 Z1720 34),(R u124 Z2995 124),Z4020⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3498,Z4125⟩,⟨(R u82 Z1121 82),(R u124 Z2252 124),Z3745,(R u82 Z1121 82)⟩⟩,⟨⟨Z497,(R Z1418 u60 60),(R u124 Z2682 124),Z3941⟩,⟨(R (R Z748 u31 31) u47 47),(R u67 Z1792 67),(R u128 (R u124 Z3115 124) 128),(R Z4041 u112 112)⟩,⟨(R u18 Z971 18),Z2065,Z3572,Z4144⟩,⟨Z1187,(R (R Z2323 u111 111) u125 125),Z3801,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1197,Z2330,Z3813⟩,⟨Z519,(R u124 Z1430 124),(R (R Z2722 u55 55) u61 61),Z3947⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1810 34),(R (R Z3198 u61 61) u64 64),(R Z4046 u120 120)⟩,⟨(R u18 Z983 18),Z2088,Z3594,(R Z4151 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2446,Z3861⟩,⟨Z575,Z1501,Z2778,Z3967⟩,⟨Z792,(R u39 Z1868 39),Z3373,(R Z4068 u96 96)⟩,⟨Z1043,(R u98 Z2151 98),Z3639,Z1043⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),(R Z3903 u96 96)⟩,⟨Z637,Z1623,(R u59 Z2928 59),Z3995⟩,⟨(R u18 Z886 18),(R u98 Z1942 98),Z3462,(R Z4101 u126 126)⟩,⟨(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z3703,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1389 u95 95) u123 123),Z2630,(R Z3925 u96 96)⟩,⟨Z701,(R u98 Z1739 98),(R u63 (R u59 Z3035 59) 63),Z4027⟩,⟨Z948,(R u39 Z2016 39),Z3519,Z4130⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2271 u112 112),Z3762,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1211,Z2335,Z3827⟩,⟨(R Z536 u3 3),(R (R Z1469 u31 31) u61 61),Z2745,Z3953⟩,⟨Z778,(R u98 Z1827 98),Z3317,Z4051⟩,⟨(R u82 Z998 82),Z2102,Z3613,Z4155⟩⟩,⟨⟨Z261,(R (R Z1285 u73 73) u81 81),(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨Z590,Z1507,Z2875,Z3973⟩,⟨Z796,(R (R (R Z1901 u69 69) u97 97) u103 103),Z3405,(R Z4073 u96 96)⟩,⟨Z1051,(R u98 Z2160 98),Z3651,Z1051⟩⟩,⟨⟨Z361,Z1337,(R u98 (R u82 Z2577 82) 98),(R Z3909 u112 112)⟩,⟨Z648,(R (R Z1631 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),Z3467,Z4117⟩,⟨(R u82 Z1107 82),Z2223,Z3726,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R Z2644 u123 123),(R Z3931 u112 112)⟩,⟨Z718,(R u39 Z1751 39),(R u128 (R u124 Z3108 124) 128),Z4031⟩,⟨Z952,(R u39 Z2021 39),Z3536,(R Z4135 u112 112)⟩,⟨(R Z1176 u95 95),(R Z2298 u47 47),Z3767,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1236,Z2345,Z3832⟩,⟨(R u67 Z546 67),Z1478,(R Z2751 u125 125),(R Z3957 u120 120)⟩,⟨Z783,(R u98 Z1839 98),Z3323,Z4057⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3617,(R Z4161 u126 126)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u18 Z1293 18),Z2499,Z3879⟩,⟨Z621,Z1515,(R (R Z2883 u55 55) u64 64),(R Z3977 u120 120)⟩,⟨Z808,(R u34 Z1911 34),Z3422,(R (R Z4078 u96 96) u126 126)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u59 Z2178 59),Z3668,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z396,(R u59 Z1351 59),Z2594,(R Z3914 u120 120)⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 (R u1 Z1669 1) 34),Z2972,Z4017⟩,⟨(R u82 Z910 82),(R u39 Z1971 39),Z3493,Z4121⟩,⟨(R u82 Z1115 82),Z2236,Z3738,(R u82 Z1115 82)⟩⟩,⟨⟨Z462,Z1400,Z2653,Z3937⟩,⟨Z726,Z1780,(R u124 Z3112 124),Z4036⟩,⟨(R u67 Z962 67),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3543,(R (R Z4140 u112 112) u126 126)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2309,Z3794,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z1254,(R (R Z2376 u112 112) u126 126),Z3850⟩,⟨(R u67 Z556 67),(R (R Z1496 u95 95) u125 125),Z2761,Z3963⟩,⟨Z787,(R u39 Z1854 39),Z3335,(R Z4061 u120 120)⟩,⟨Z1032,(R u34 Z2134 34),Z3632,Z1032⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1303 18),Z2525,Z3897⟩,⟨Z631,Z1534,(R u59 Z2915 59),Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z3451,Z4091⟩,⟨(R u18 Z1077 18),(R u59 Z2190 59),Z3684,(R u18 Z1077 18)⟩⟩,⟨⟨Z402,(R Z1362 u31 31),(R u59 Z2608 59),Z3919⟩,⟨Z680,(R u34 (R Z1729 u2 2) 34),(R Z3016 u126 126),Z4023⟩,⟨Z917,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3500,Z4126⟩,⟨Z1129,Z2253,Z3756,Z1129⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1423,(R Z2696 u120 120),Z3943⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,(R u128 (R u124 Z3116 124) 128),Z4042⟩,⟨(R u18 Z972 18),Z2070,Z3579,(R Z4145 u120 120)⟩,⟨Z1190,(R (R Z2325 u111 111) u125 125),Z3803,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
