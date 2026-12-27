import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2576199 : Store4 := (node (node (node (node (node (lf 155659) (lf 1876181) (lf 3440975) (lf 155659)) (node (lf 118207768879251) (lf 1540278906820018198) (lf 105563585773596) (lf 118207768879251)) (node (lf 127005338427527) (lf 1941733) (lf 12885917760) (lf 127005338427527)) (node (lf 4094074931) (lf 1693419988130136120) (lf 4094074931) (lf 4094074931))) (node (node (lf 10134610055) (lf 7047028807) (lf 3342691) (lf 10134610055)) (node (lf 1288047087694594062) (lf 123709622509781) (lf 131951999451166) (lf 1288047087694594062)) (node (lf 1400875) (lf 136905372803303) (lf 131955220676686) (lf 1400875)) (node (lf 12416639143) (lf 8389566525) (lf 12416639143) (lf 12416639143))) (node (node (lf 43433863553039) (lf 15906611405) (lf 83572547584016) (lf 43433863553039)) (node (lf 35736342700049) (lf 6241869907) (lf 1335420) (lf 35736342700049)) (node (lf 1433647) (lf 129758144315562) (lf 1015898) (lf 1433647)) (node (lf 68723839311925) (lf 3408159) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1812127763) (lf 50033618214931) (lf 86871619387416) (lf 1812127763)) (node (lf 10773348927599370633250) (lf 121510263619740) (lf 113262180548666) (lf 10773348927599370633250)) (node (lf 62126769446929) (lf 7852679219) (lf 62126769446929) (lf 62126769446929)) (node (lf 12953460897) (lf 3277107) (lf 12953460897) (lf 12953460897)))) (node (node (node (lf 1335431) (lf 118211393167559) (lf 3359063) (lf 1335431)) (node (lf 7896026205551422750854) (lf 118761685926086) (lf 126454307012636) (lf 7896026205551422750854)) (node (lf 3825541159) (lf 1612345848116297766) (lf 1597530) (lf 3825541159)) (node (lf 7852171285) (lf 136905574121656) (lf 7852171285) (lf 7852171285))) (node (node (lf 13355901063) (lf 15638012103) (lf 3309929) (lf 13355901063)) (node (lf 1318945) (lf 136904298930391) (lf 12215148598) (lf 1318945)) (node (lf 129205167055019) (lf 136904835915945) (lf 123159664394326) (lf 129205167055019)) (node (lf 35737953558553) (lf 3285391) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 43432789794823) (lf 1504245711217672206) (lf 100065222246416) (lf 43432789794823)) (node (lf 123705863938201) (lf 6107521051) (lf 11677958190) (lf 123705863938201)) (node (lf 1360112928808026126) (lf 132507057873101) (lf 15033401440) (lf 1360112928808026126)) (node (lf 1581239) (lf 3522847) (lf 1581239) (lf 1581239))) (node (node (lf 12013723795) (lf 963886882651390098) (lf 13087473688) (lf 12013723795)) (node (lf 1482921) (lf 15101296856) (lf 15369453626) (lf 1482921)) (node (lf 132503030800529) (lf 134156727763122) (lf 132503030800529) (lf 132503030800529)) (node (lf 1630403) (lf 3473719) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597579) (lf 118210990497927) (lf 3391835) (lf 1597579)) (node (lf 6789122479188201341064) (lf 1777753) (lf 100066161770526) (lf 6789122479188201341064)) (node (lf 11879653543) (lf 127558852821190) (lf 15705071722) (lf 11879653543)) (node (lf 16443220149) (lf 1024107) (lf 16443220149) (lf 16443220149))) (node (node (lf 2885902347) (lf 129206509478091) (lf 3309941) (lf 2885902347)) (node (lf 18144022437905) (lf 136904298930389) (lf 1597603) (lf 18144022437905)) (node (lf 8633913991695749628042) (lf 8855486620552901755048) (lf 15033172058) (lf 8633913991695749628042)) (node (lf 35737953542169) (lf 3449251) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 113809185431687) (lf 6510207053) (lf 117657408552976) (lf 113809185431687)) (node (lf 319523) (lf 68725987057749) (lf 117659958689846) (lf 319523)) (node (lf 96218744414351) (lf 1080994217999302828) (lf 1876092) (lf 96218744414351)) (node (lf 1532063) (lf 3326245) (lf 1532063) (lf 1532063))) (node (node (lf 17044108140563) (lf 14832804051) (lf 123155503644696) (lf 17044108140563)) (node (lf 1026919682631073954) (lf 106994141370980030466244642) (lf 113262583201856) (lf 1026919682631073954)) (node (lf 133602945179827) (lf 136905641320661) (lf 133602945179827) (lf 133602945179827)) (node (lf 11953940565911115726914) (lf 3375425) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 1006706695) (lf 127008023044231) (lf 3490145) (lf 1006706695)) (node (lf 85232590957988797898440714) (lf 66526963769429) (lf 117658348077086) (lf 85232590957988797898440714)) (node (lf 12416589993) (lf 66528037642343) (lf 13825163342) (lf 12416589993)) (node (lf 1396146674501828630) (lf 876635) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 11476885643) (lf 630859) (lf 3539321) (lf 11476885643)) (node (lf 53328528793617) (lf 123709622395033) (lf 1335386) (lf 53328528793617)) (node (lf 11879686315) (lf 130307900334283) (lf 15704342618) (lf 11879686315)) (node (lf 136901614280857) (lf 3424537) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 6420178585566483398790) (lf 7583948817) (lf 131951059927056) (lf 6420178585566483398790)) (node (lf 1368227) (lf 123709890863261) (lf 131953610063926) (lf 1368227)) (node (lf 35737416622121) (lf 132506990739632) (lf 15704490090) (lf 35737416622121)) (node (lf 1581121) (lf 3440943) (lf 1581121) (lf 1581121))) (node (node (lf 30238650327059) (lf 16443482325) (lf 136349643374616) (lf 30238650327059)) (node (lf 56628540203047) (lf 860261) (lf 12885729344) (lf 56628540203047)) (node (lf 133602945163411) (lf 2039929) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745097) (lf 3522881) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 9518817198302440800262) (lf 1026937276964864194) (lf 3457359) (lf 9518817198302440800262)) (node (lf 118207768879239) (lf 119311441748167) (lf 117658213859356) (lf 118207768879239)) (node (lf 127005875298439) (lf 2007269) (lf 13826023502) (lf 127005875298439)) (node (lf 7852171315) (lf 1693419987324829752) (lf 7852171315) (lf 7852171315))) (node (node (lf 11208351879) (lf 860233) (lf 3359079) (lf 11208351879)) (node (lf 1288047087694561294) (lf 136903762043093) (lf 136350046027806) (lf 1288047087694561294)) (node (lf 90068884532266470469812234) (lf 132506789404873) (lf 136353267253326) (lf 90068884532266470469812234)) (node (lf 828762948696850582) (lf 8389369917) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 25840603750411) (lf 15906480269) (lf 85771570872336) (lf 25840603750411)) (node (lf 53330676293657) (lf 6241869851) (lf 105564793733166) (lf 53330676293657)) (node (lf 1360113478899417126) (lf 1062978719843958954) (lf 126458870415456) (lf 1360113478899417126)) (node (lf 68723839311917) (lf 3440927) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 3422773267) (lf 102158438020455122562727954) (lf 10200834072) (lf 3422773267)) (node (lf 1417379) (lf 6510288929) (lf 117660227125306) (lf 1417379)) (node (lf 132504104607917) (lf 134706483716307) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115288670369) (lf 3309875) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 1597575) (lf 127007486189767) (lf 3424599) (lf 1597575)) (node (lf 84628054252200188107210772) (lf 118761685926038) (lf 136349911810076) (lf 84628054252200188107210772)) (node (lf 3825606697) (lf 1612345848116068390) (lf 15033983072) (lf 3825606697)) (node (lf 12416622771) (lf 136905573990584) (lf 12416622771) (lf 12416622771))) (node (node (lf 13356032135) (lf 15638143177) (lf 3342697) (lf 13356032135)) (node (lf 18144022470681) (lf 123709622509721) (lf 12483584058) (lf 18144022470681)) (node (lf 129204361715851) (lf 136905372803273) (lf 15369683030) (lf 129204361715851)) (node (lf 66524816023607) (lf 3293443) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 43433863536647) (lf 13893189830) (lf 102264245534736) (lf 43433863536647)) (node (lf 123705863938193) (lf 12765561280206010400794) (lf 105565330604086) (lf 123705863938193)) (node (lf 97318524510375) (lf 132507057873069) (lf 15435874405) (lf 97318524510375)) (node (lf 1581215) (lf 3178789) (lf 1581215) (lf 1581215))) (node (node (lf 14161207443) (lf 5973385299) (lf 113259898847256) (lf 14161207443)) (node (lf 1482925) (lf 15101296800) (lf 131953878499386) (lf 1482925)) (node (lf 7084346957107568115856) (lf 133605831098546) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1663171) (lf 3506487) (lf 1663171) (lf 1663171)))) (node (node (node (lf 1335443) (lf 127008023109831) (lf 3318163) (lf 1335443)) (node (lf 32437673631771) (lf 66526963769431) (lf 105563719991326) (lf 32437673631771)) (node (lf 12416524455) (lf 127558852821158) (lf 1015875) (lf 12416524455)) (node (lf 16443154581) (lf 1024091) (lf 16443154581) (lf 16443154581))) (node (node (lf 11476770955) (lf 129206375243915) (lf 3252619) (lf 11476770955)) (node (lf 35736342749209) (lf 123709622493337) (lf 13825064995) (lf 35736342749209)) (node (lf 3288703019) (lf 9150634525732254580904) (lf 827482) (lf 3288703019)) (node (lf 66524816023577) (lf 3482023) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 113810124955787) (lf 6510207049) (lf 9664413712) (lf 113810124955787)) (node (lf 352291) (lf 68725987057741) (lf 12214550582) (lf 352291)) (node (lf 11745419407) (lf 1974385) (lf 131956831289446) (lf 11745419407)) (node (lf 1499311) (lf 3162411) (lf 1499311) (lf 1499311))) (node (node (lf 30238650343447) (lf 16443416787) (lf 10201374744) (lf 30238650343447)) (node (lf 1368103) (lf 133606435250403) (lf 117660629778496) (lf 1368103)) (node (lf 133603213615283) (lf 136905641320629) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679555) (lf 3440961) (lf 1679555) (lf 1679555)))) (node (node (node (lf 2617434119) (lf 7896134315035445444742) (lf 3514795) (lf 2617434119)) (node (lf 8117414157133615939724) (lf 53332287332377) (lf 10603937822) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 66528037642313) (lf 123159127523406) (lf 15637815465)) (node (lf 1396146674501730326) (lf 745531) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 13624500363) (lf 14832738507) (lf 3187075) (lf 13624500363)) (node (lf 53330676293663) (lf 136904298930329) (lf 15033720928) (lf 53330676293663)) (node (lf 15906218155) (lf 130307900137643) (lf 16107044954) (lf 15906218155)) (node (lf 136901614182553) (lf 3522841) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 792713258540826760) (lf 7584096333) (lf 136349106503696) (lf 792713258540826760)) (node (lf 1400995) (lf 123160135106764) (lf 136351656640566) (lf 1400995)) (node (lf 35737416622097) (lf 16175169712) (lf 16107143280) (lf 35737416622097)) (node (lf 1441187618913452064) (lf 3457327) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 47832446984211) (lf 1761367) (lf 10201563160) (lf 47832446984211)) (node (lf 56628003266567) (lf 958565) (lf 126456722931776) (lf 56628003266567)) (node (lf 133603213598867) (lf 66527500640313) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876169) (lf 3547567) (lf 1876169) (lf 1876169))))) (node (node (node (node (lf 1138823) (lf 1630279) (lf 3539279) (lf 1138823)) (node (lf 118208171532435) (lf 119311441748119) (lf 10469720092) (lf 118208171532435)) (node (lf 6715398561535624495238) (lf 1892455) (lf 14362894422) (lf 6715398561535624495238)) (node (lf 4094107701) (lf 136905641238745) (lf 4094107701) (lf 4094107701))) (node (node (lf 13355835527) (lf 7047159881) (lf 3424615) (lf 13355835527)) (node (lf 1288046537603203086) (lf 119311441764505) (lf 10604216350) (lf 1288046537603203086)) (node (lf 129205167038635) (lf 132506789404841) (lf 13825441870) (lf 129205167038635)) (node (lf 1515577) (lf 3162371) (lf 1515577) (lf 1515577))) (node (node (lf 43433863536651) (lf 1695823) (lf 86871082516496) (lf 43433863536651)) (node (lf 123705863954589) (lf 6107586635) (lf 11677679662) (lf 123705863954589)) (node (lf 1360113478899417102) (lf 129207784521898) (lf 131956428636256) (lf 1360113478899417102)) (node (lf 68723839311901) (lf 3473695) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 5570256915) (lf 133605092925651) (lf 100065759117336) (lf 5570256915)) (node (lf 1482915) (lf 1585320401323098144) (lf 12482986042) (lf 1482915)) (node (lf 132503030833297) (lf 134156727894226) (lf 132503030833297) (lf 132503030833297)) (node (lf 680003) (lf 3359031) (lf 680003) (lf 680003)))) (node (node (node (lf 1204363) (lf 113812943986823) (lf 3490135) (lf 1204363)) (node (lf 84628054252200188107210760) (lf 118761685827734) (lf 10469998620) (lf 84628054252200188107210760)) (node (lf 3288670217) (lf 1612345298024710182) (lf 1876163) (lf 3288670217)) (node (lf 16443154611) (lf 136904768684216) (lf 16443154611) (lf 16443154611))) (node (node (lf 1138699) (lf 15638012041) (lf 3457393) (lf 1138699)) (node (lf 35736342749213) (lf 119311441666201) (lf 12885426211) (lf 35736342749213)) (node (lf 129205167022219) (lf 136905372803241) (lf 136353804124246) (lf 129205167022219)) (node (lf 31339772715033) (lf 3326211) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 43433863667727) (lf 13893189774) (lf 105562780467216) (lf 43433863667727)) (node (lf 123705863905425) (lf 1810525) (lf 13087719478) (lf 123705863905425)) (node (lf 11879702699) (lf 130307900154029) (lf 16107044965) (lf 11879702699)) (node (lf 1532087) (lf 3227941) (lf 1532087) (lf 1532087))) (node (node (lf 14161436819) (lf 7852499029) (lf 117657945423896) (lf 14161436819)) (node (lf 1876141) (lf 15101264032) (lf 12483264570) (lf 1876141)) (node (lf 1466419) (lf 2007157) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 3522871) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1597587) (lf 118211393151111) (lf 3375457) (lf 1597587)) (node (lf 50029859676187) (lf 53332287348761) (lf 13087522846) (lf 50029859676187)) (node (lf 11342766217) (lf 127008761233574) (lf 1597564) (lf 11342766217)) (node (lf 1499191) (lf 1024059) (lf 1499191) (lf 1499191))) (node (node (lf 11476787339) (lf 129206509461643) (lf 3424633) (lf 11476787339)) (node (lf 53328528793625) (lf 136903762026649) (lf 14362632278) (lf 53328528793625)) (node (lf 4094009387) (lf 9150666052578913616040) (lf 1876058) (lf 4094009387)) (node (lf 136901614297269) (lf 3514795) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 113811198697611) (lf 7584096335) (lf 123154966773776) (lf 113811198697611)) (node (lf 417827) (lf 68725987057693) (lf 123157516910646) (lf 417827)) (node (lf 1450033) (lf 1657386792527921200) (lf 136354877866086) (lf 1450033)) (node (lf 1499295) (lf 3244331) (lf 1499295) (lf 1499295))) (node (node (lf 47830836387863) (lf 14832836821) (lf 126454038577176) (lf 47830836387863)) (node (lf 30239724216359) (lf 8634112179769926238370) (lf 12885639232) (lf 30239724216359)) (node (lf 133602810945683) (lf 134706483601589) (lf 133602810945683) (lf 133602810945683)) (node (lf 1745091) (lf 3473729) (lf 1745091) (lf 1745091)))) (node (node (node (lf 11208302727) (lf 8486430125394151096454) (lf 3539297) (lf 11208302727)) (node (lf 8117414155484147122316) (lf 53332287234073) (lf 123155906297886) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 108807751456828358694338600) (lf 13825253454) (lf 15637881001)) (node (lf 1396146124410372118) (lf 8389566573) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 1171471) (lf 15906480331) (lf 3416479) (lf 1171471)) (node (lf 35736342732825) (lf 136903761928345) (lf 15436374118) (lf 35736342732825)) (node (lf 15906250925) (lf 129758144512202) (lf 16241279066) (lf 15906250925)) (node (lf 7084382990303170461848) (lf 3244315) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 792721505079361672) (lf 7584096273) (lf 9664692240) (lf 792721505079361672)) (node (lf 1466531) (lf 123160135106716) (lf 12214829110) (lf 1466531)) (node (lf 62126769446959) (lf 16175136944) (lf 16241361010) (lf 62126769446959)) (node (lf 1441187618913386528) (lf 3506479) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 30238650327047) (lf 1540279456911474710) (lf 86871887822876) (lf 30238650327047)) (node (lf 127005875314855) (lf 1876195) (lf 131954281152576) (lf 127005875314855)) (node (lf 6863008549520194945170) (lf 1693419988130267224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745101) (lf 3293509) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1204359) (lf 56630687948871) (lf 3293523) (lf 1204359)) (node (lf 6715326495144419672198) (lf 118211661586583) (lf 123155772080156) (lf 6715326495144419672198)) (node (lf 8486285992611741450374) (lf 1612345848116297798) (lf 737347) (lf 8486285992611741450374)) (node (lf 4094074901) (lf 136905574121688) (lf 4094074901) (lf 4094074901))) (node (node (lf 11208417415) (lf 14564270279) (lf 3539303) (lf 11208417415)) (node (lf 10805829775) (lf 123709622509769) (lf 12214255651) (lf 10805829775)) (node (lf 129204227498123) (lf 136904835915977) (lf 14362034262) (lf 129204227498123)) (node (lf 31339772813337) (lf 3227907) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 25840603750407) (lf 5302214727) (lf 95667175669776) (lf 25840603750407)) (node (lf 123705863954577) (lf 6107586587) (lf 131953073193006) (lf 123705863954577)) (node (lf 1360113478899384334) (lf 1941613) (lf 136354475212896) (lf 1360113478899384334)) (node (lf 1581243) (lf 3490079) (lf 1581243) (lf 1581243))) (node (node (lf 5570453523) (lf 133605092909203) (lf 105563317338136) (lf 5570453523)) (node (lf 1417385) (lf 123709890961569) (lf 123157785346106) (lf 1417385)) (node (lf 132504104607913) (lf 134156727894194) (lf 132504104607913) (lf 132504104607913)) (node (lf 811075) (lf 3424567) (lf 811075) (lf 811075)))) (node (node (node (lf 1335435) (lf 127008023060679) (lf 3539287) (lf 1335435)) (node (lf 101715631349911) (lf 118211594469526) (lf 10940039198) (lf 101715631349911)) (node (lf 7046897705) (lf 128108608643271) (lf 15436636262) (lf 7046897705)) (node (lf 16443187381) (lf 1024115) (lf 16443187381) (lf 16443187381))) (node (node (lf 1812062219) (lf 1663051) (lf 3482023) (lf 1812062219)) (node (lf 53328528793629) (lf 136903762043033) (lf 1597475) (lf 53328528793629)) (node (lf 6862972516324592599178) (lf 132506789159081) (lf 14362312790) (lf 6862972516324592599178)) (node (lf 66524279136281) (lf 3350935) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 113809185431691) (lf 13893157006) (lf 113259361976336) (lf 113809185431691)) (node (lf 1335331) (lf 68725987057755) (lf 113261912113206) (lf 1335331)) (node (lf 11745452199) (lf 132507057627309) (lf 1015909) (lf 11745452199)) (node (lf 1532079) (lf 3260709) (lf 1532079) (lf 1532079))) (node (node (lf 1237015) (lf 14564368595) (lf 10201284632) (lf 1237015)) (node (lf 1876149) (lf 1859683) (lf 13087801408) (lf 1876149)) (node (lf 92487031319405306755432466) (lf 112434676543674628493180980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1859779) (lf 3350935) (lf 1859779) (lf 1859779)))) (node (node (node (lf 873787397950750854) (lf 127007486173319) (lf 3440993) (lf 873787397950750854)) (node (lf 50031738740763) (lf 66526426882073) (lf 113260301500446) (lf 50031738740763)) (node (lf 15637749927) (lf 1908841) (lf 117661569302606) (lf 15637749927)) (node (lf 1396146674501828646) (lf 942171) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 13624270987) (lf 927853687049044106) (lf 3449251) (lf 13624270987)) (node (lf 35736342749201) (lf 136904298930377) (lf 737315) (lf 35736342749201)) (node (lf 4094042157) (lf 1925227) (lf 15435874394) (lf 4094042157)) (node (lf 136901614297257) (lf 3547567) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 113810124955783) (lf 6510206993) (lf 126453501706256) (lf 113810124955783)) (node (lf 811043) (lf 123709890928797) (lf 12214640694) (lf 811043)) (node (lf 35737416622125) (lf 16175169768) (lf 15436054630) (lf 35737416622125)) (node (lf 1433759) (lf 3359023) (lf 1433759) (lf 1433759))) (node (node (lf 47832447000599) (lf 16443449557) (lf 131951596797976) (lf 47832447000599)) (node (lf 56628003282983) (lf 827491) (lf 123158187999296) (lf 56628003282983)) (node (lf 133603213631667) (lf 1117027413064843444) (lf 133603213631667) (lf 133603213631667)) (node (lf 1679561) (lf 3506497) (lf 1679561) (lf 1679561)))) (node (node (node (lf 13355786375) (lf 8486466154191170060422) (lf 3309923) (lf 13355786375)) (node (lf 1288047087694594070) (lf 66526963769369) (lf 126454441230366) (lf 1288047087694594070)) (node (lf 15637749897) (lf 108807751488355205353373736) (lf 126457662455886) (lf 15637749897)) (node (lf 101717107957927) (lf 8389566557) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 25840603766799) (lf 13758980237) (lf 3383707) (lf 25840603766799)) (node (lf 53330676293661) (lf 9150593986187708924056) (lf 16107044899) (lf 53330676293661)) (node (lf 15906218125) (lf 129758144512170) (lf 16643981402) (lf 15906218125)) (node (lf 12550824107) (lf 3359007) (lf 12550824107) (lf 12550824107))) (node (node (lf 1812111379) (lf 1728595) (lf 85772107743256) (lf 1812111379)) (node (lf 1859747) (lf 123160135041180) (lf 13087752250) (lf 1859747)) (node (lf 62125695688721) (lf 1990771) (lf 16644014200) (lf 62125695688721)) (node (lf 1441187618644951072) (lf 3522863) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 47832447049751) (lf 1540279456911376406) (lf 102265050841116) (lf 47832447049751)) (node (lf 127004935774343) (lf 1908965) (lf 136352327729216) (lf 127004935774343)) (node (lf 3825639475) (lf 1693419988130267192) (lf 3825639475) (lf 3825639475)) (node (lf 1876173) (lf 3342661) (lf 1876173) (lf 1876173))))))
set_option maxRecDepth 65536 in
private def p2576199 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57e0af81610985 0x57c223815d0899 0x58621f83be82bf 0x10dc1ec43bf87e2) (w 0x932261c425088f 0xedc1fc4561806a 0x77c1da83f687f3 0x10dc21a4563878e)) (q (w 0x93a2b3c3f30acb 0xbcc18845698042 0xab615682028ad7 0x105a1ebc43f07ad) (w 0x105220bc435086e 0xf4126443582c2 0x15be21f84148adb 0xcd22b8c2130495))) (q (q (w 0x8c41264573822e 0xf261db83c88aeb 0xcf22bbc051049d 0x8c127457986c6) (w 0x15f60ae81de8af7 0x15fe1ed842f0789 0x2822c0c0830519 0x2dc22a4097812e)) (q (w 0x5ec00b45838176 0x6ac0cb458581ba 0x63e0c783768b0f 0x28a2c4c57f0141) (w 0x5f22c5c0b500e6 0xabc1c6458d8316 0x7741df80a28b1f 0x141425a8016877f)))) (q (q (q (w 0x106620d8418896b 0x10bc201459187ee 0xec61d883e68807 0x10be272839309d9) (w 0x12e628484b9002d 0x13b62608515002d 0x12ee25d850b002d 0x12ae26f84ab002d)) (q (w 0xf6a156c2a50559 0xfd40a383db8766 0xf9621f83e489bf 0xfc2285c5670701) (w 0x164e0cd851587ca 0xf1c0cd83b507d5 0x102e21b840a8b2b 0x10fc20445978786))) (q (q (w 0x10fe1d883c28813 0x12a626684a9002d 0xf1a1dbc3b707bd 0xea41f043b5876a) (w 0x3c21d4c3cf02de 0xf421e3c5510982 0x7721d7c0e1075e 0x7b414743cf8b22)) (q (w 0x4a41a043d183d2 0xf86179833e87bf 0x1042260c4df03b9 0x84c1274411887a) (w 0x166620183c4887b 0x1621f3c44707cd 0x166127824b006e 0x28a223c1e9043d))))) (q (q (q (q (w 0xc0c1b245638ac6 0x15fc051459b85fa 0x364083459d828e 0x44408b835c820f) (w 0x1686115835c8b3f 0x93a1d9c3b30859 0x56c0ef442d842e 0x169608c816a8b47)) (q (w 0x169e0f481eb0495 0x16a626980f90a6d 0x5222d5c029049d 0x10ec1d243e787ce) (w 0xe9607080030796 0xe022d6c31706fd 0x6ac23c45af853e 0x6bc2d745b18352))) (q (q (w 0x16ce07c830c8b5f 0xd601a80370689 0x6622dac25d0a41 0x82c12745b78a2a) (w 0x65e07c81968b73 0x57c263815b08b1 0x131e0d784fe82bf 0x10922ddc2090519)) (q (w 0x9d41014425886e 0xd6c08d83328b7b 0xa9c10145bf86ae 0xadc10142a78542) (w 0x17061388202856f 0xe1c1c5811d0661 0x171617783668b87 0xb9217ac2fd05e9)))) (q (q (q (w 0x7f416f43cf879e 0xab42c042dd85ba 0x9e613c836485bf 0x4761c3811d0715) (w 0xd841d4c3a901c1 0x165c13e41838306 0x1d404f4361813e 0x5de0bb836a8b03)) (q (w 0x28a2e3c2f306c9 0x76a2e4c199087e 0x142c0ed45cb838a 0xae415982028a17) (w 0xac615882b68567 0x28a15bc213051d 0x13222e6c27d0b2e 0xffc0f844c98726))) (q (q (w 0x173e015831287ff 0x1312206c41b0819 0x334176441b8992 0x10741fc85ca8993) (w 0xfb61fd83ec8b97 0xa614480290515 0x174612680250495 0xa6014821d0511)) (q (w 0x87e12585d1043d 0x27a2e9c2a905d1 0x90417445d580fe 0xff420984308baf) (w 0xc1a1b7c1f106de 0x44c1c643078632 0x86a089c3290626 0x10c618883130056)))))) (q (q (q (q (q (w 0x15ce18885730629 0x15ee10b857b0629 0x87a2ecc5610681 0x5c41b4421f8462) (w 0xff40f845db86e6 0xdac0c6837683e3 0xaa401443fd86ca 0x177e15a838a8bbb)) (q (w 0xb92150c2a10051 0xec11b45cb8b96 0x17622f0c33f067a 0x15bc21145d9846a) (w 0x15be14882ec8847 0xd5a2f1c2130511 0x6a40ef45e58642 0xbd606f82f48bcf))) (q (q (w 0x9a2082c0d90209 0x7a410d426983da 0x4be06d812e8437 0x87211bc1eb046d) (w 0x3740be421d83d2 0x63e181818e82fb 0x4c21bbc30306ed 0xbfc198413181b6)) (q (w 0xcd617f83348663 0xcca1a8c30106a1 0x3742c6433385fe 0x57e0ec815e8b1b) (w 0xc72091c0d30245 0xbe418f41d985f2 0x5be06a816e863b 0xbc20f2c1e504c5)))) (q (q (q (w 0xbec0c1426381ae 0xbc61d580028307 0xa17dc3ad0005 0xf2c0704003874e) (w 0x3861e680e0863f 0xeea1d3c4370771 0x10ec1e943ab87f6 0xe2198002875b)) (q (w 0x101a070c43301c1 0x104c17843b98826 0x7c620981f085e3 0x5a17dc3ef05f5) (w 0x39400b40d981b2 0x37e06f801681cb 0x5a067c0cf002d 0x37400b40db81b6))) (q (q (w 0x38e071801681bb 0x5a1ddc48f002d 0x240784017897a 0x3e00780f08013) (w 0x3c2009c01301e1 0x79c13140f18962 0x7bc17a41e785ee 0x37e0f780de84c7)) (q (w 0x3c2067c4af019d 0x12541dd40f18a1a 0x5e287801685eb 0xba20c1c0d50305) (w 0x107c0f342f78476 0x3ac081817c8777 0x9a410c812f062a 0xf2e03680dd037e))))) (q (q (q (q (w 0xf36007800901b9 0xf4e134806d06cd 0xf8a1f7c24106b5 0x9c413c43e385e2) (w 0xd9c139836a84f3 0x70e0e183ae84e7 0xbaa1fdc06b04d1 0xe0a203c2d90196)) (q (w 0x1712209c1df0ace 0x4ec1a8441f82da 0x1bc1464433868a 0x7c60f88428886f) (w 0xa32214c20f0621 0xbcc1fe443b841e 0x12be179833c891f 0xa22258c3af0855))) (q (q (w 0x164417244bd841e 0xc5411483128a1b 0x6460c883768acf 0xbcc257823b0bc1) (w 0x171610c828c8b23 0xc4c188802b0209 0x44c1c681a10057 0xd241ab41a18626)) (q (w 0x17a61a4833c8bc3 0xc422f5c32b0405 0xc9c21445ed864e 0xc4411384308853) (w 0xaf415a82028863 0xaf62e08028856b 0x5aa2f7c1b50715 0xdcc2f745f18272)))) (q (q (q (w 0x17ce089802a8bdf 0x27a0d0c2f30341 0xf4c1b245f580e6 0x17de179842887a7) (w 0x80a2fcc2310495 0x4ec09745fb8462 0x8542b4828c8bfb 0x17fe0b2835a8ad3)) (q (w 0x158611a85610689 0xb922f4c2310bd1 0x1fc0514417882e 0x9f4163809e8c03) (w 0x181601e824e8c07 0x9322dec23b0b79 0xdc41b24607846a 0xc840d0460984ca))) (q (q (w 0x87e0fb821e8343 0x178a2e0c23b0b81 0x182e109828d00d6 0x183619481bb0719) (w 0x93a2f6c20b0bd9 0x15a402c420d841a 0xbcc2b9460f8412 0x9c03580d88ae7)) (q (w 0x184e155828c8c23 0x136a16ac2d50b95 0xbcc1a245cb8366 0x55c0ac831e8c2b) (w 0xb6416b8202863f 0x9dc13783648c2f 0xd6a30cc2f304ef 0x9bc1fd461b8692))))))) (q (q (q (q (q (q (w 0xfee20382b284df 0x104e0ae83190825 0x10ce25782f30865 0xd9a30ec22b0405) (w 0x28230fc17306e6 0x8542bb4621812a 0x188e21283088aef 0x184614486110519)) (q (w 0x3722c9c59303bd 0x6340be462580d2 0x872313c36b06ca 0x876147828b044e) (w 0xe9222ac25908a9 0x6a42c94629826a 0xc5408b81048b27 0x17f419e462b8622))) (q (q (w 0x84c18a45fd868a 0x18be102830c8c5b 0xe92318c2130c55 0x179a07bc0fb01ee) (w 0x8a414640fb82ba 0x9418a45e78456 0x3e42a140238046 0x111e1148446804b)) (q (w 0xd5a2a1c2b305d9 0x18741c446338656 0x3be0be858d01de 0x39c08c835d06a1) (w 0x80c1158389037a 0x71c19f8301056a 0x7b407781bf0c3e 0x9dc1b3836500da)))) (q (q (q (w 0xcfc11e834481df 0x13ac1ca855a8233 0x18d61ca85248c3b 0x112e27082590895) (w 0x158431582830435 0x117231bc0050256 0x112c31a8259072a 0x7c02d85d10c3a)) (q (w 0x40418a8023029a 0x3ac09781ed01b6 0x18dc03681bf02fa 0x8f412183490662) (w 0x6fc0be80e903ee 0xcc200fc06d0232 0x5340a7835b062a 0x8cc1e9812f0506))) (q (q (w 0x3ac1c4801f067a 0x6fc0be858d01d2 0x1b407781f70232 0x7e13b836706ca) (w 0x3ae27b825509e1 0x106020804d0889 0x10424b803f089d 0x97412a844e8083)) (q (w 0x9601284d481df 0x3ac27e424384aa 0x124c05c844c81d7 0x95424e40b989ee) (w 0x1cc2b1425d892e 0xe261a5833e8663 0x8dc002821b0c55 0x8d42bd80dc8897))))) (q (q (q (q (w 0x80c30481cf0896 0xd1408c83890b86 0x62c1e6858d024a 0xe1c17f811d0716) (w 0xd940f6806d003e 0x974250444b86ce 0x1742c180b884bb 0x1fc2e440b98152)) (q (w 0x13f407784f68af7 0x3bc0af856281df 0xe4c24d40b98172 0x10405c80ef894a) (w 0xbb402e860f0836 0x179c0de806f011e 0x6940e881cf038e 0x112c0fc83d3045a))) (q (q (w 0xe2419f813f027a 0x62c1e6858d024a 0xe1c17f811d0716 0xd940f6806d003e) (w 0x134249401f86ce 0x24255404189e2 0x17600984e9001e 0x1b61b38273031d)) (q (w 0x86a047c4170701 0xbcc18a40b98ace 0x13ec10384f2823b 0x57e1798312827f) (w 0x14ea0c5c2570b69 0x179c199418f84aa 0x8b615382ec837b 0x116210ec2670439)))) (q (q (q (w 0x11542a2433384aa 0xccc22744178a36 0xb820c5c4170316 0xbb2199c1f703f2) (w 0x9e417444178152 0xc641aa444b84ee 0x1156167849a889f 0x89e11582270ad5)) (q (w 0x8ae10d800704d1 0x11661b38171003d 0x80a27ec1cf0be5 0x80a191c3490646) (w 0xa5c2384583864e 0xa542a3458d8526 0x11b22c6c58d08f2 0x16342968529053e))) (q (q (w 0x11ac14a85168a5b 0x16d6196835c8b1b 0x13722e4c0ab0be9 0x179e26985d18726) (w 0x150e17582d90a85 0x9ba2f9c04d099d 0x7ac2de426f850a 0x17060f685c08b7b)) (q (w 0xc8a1e6c0130799 0x2c16f43238602 0xff62cd83fc85bf 0x8da07bc0d101ed) (w 0x17d619e833f0076 0x1721e6c0f10799 0xddc1b3405d89d2 0x173c10d44e984e6)))))) (q (q (q (q (q (w 0x117210dc56b05e6 0x17d22e7c52504ae 0xbf40ff86098602 0xbfc18083588c1f) (w 0xc4c2b3833486b3 0x16f62de82ea8c3b 0x12bc01d8139025d 0x12c40ec463587c2)) (q (w 0xcfc08c835083b3 0x2e605c8314867f 0x37a258c2d9054d 0xbf4004800f0026) (w 0x36600980d88c6f 0x6d60da81b70c6d 0x36a0dbc0c505d9 0x133a31cc0130012))) (q (q (w 0x51a31dc51f01f2 0x130c184463d8986 0x25c04984848987 0x7c418e40938142) (w 0x7c61cd84b8812f 0x18fe03f807308d9 0x18fc232807509a1 0x18fe07c859c89a3)) (q (w 0x155626d80f90aa9 0x66a320c04d0491 0x1894145464380fe 0xc241b6841e8c4b) (w 0xec4212837f0b0e 0x4840a1441f8aca 0x19160ae81dc8b0f 0x1672323c04d0a35)))) (q (q (q (w 0xfc2b14649809a 0xbfc1c3464b82b6 0x340be42ff8606 0x11d4059849e8c9b) (w 0x7b40fa83fc893f 0x16dc07d464f83de 0x7040e145b78352 0xb4c16883fe8383)) (q (w 0xb461cd85268387 0xb4e1a482310681 0x114424183fb05d9 0x2ec05b80ad0a52) (w 0x11b4282852b0152 0x9cc13443fb8166 0xdb42d6445186d6 0xb4616884e288db))) (q (q (w 0xc72241c32b06b9 0x886184830d0442 0xd6c2d082410405 0x8860f382208613) (w 0xbac16c82b105d9 0x138e2688498863b 0xc72184c2750611 0x15fc0a240c5818a)) (q (w 0x2e617980b88a0b 0x4f609c813d0681 0xd6c1ae834f0bd5 0x14a606682ea869f) (w 0xe461c883930a71 0x14ae280839309e9 0x5ba1c7c38f0a79 0xb3c29f416f87c6))))) (q (q (q (q (w 0xef404c43e38abe 0x15fc0a440038006 0x18c0b740998146 0xb041b040d581aa) (w 0x276019809c82df 0xe3a160c34d0681 0x81c2d9434d8726 0xe3e0b485b486c3)) (q (w 0x1572160c1250581 0xd361a68541072e 0x11921cbc5f30921 0x119a1dec5b10b96) (w 0x1182263c5b1098e 0x9ee13d84d100ee 0x28a1c4c1250711 0x3c31c4539809a))) (q (q (w 0x7ac2fd453d81e2 0x6ac224455d867a 0x1154252445b88b6 0x168631e830a88ab) (w 0x1502033c0670305 0x7a41884183872a 0x1454321431183de 0x5be161816e872b)) (q (w 0xe5605d839503bd 0xe8e1d1839f0a15 0x10541e484090c05 0x5bc1724409883a) (w 0x6341e6416f8812 0x60e1cd81828813 0x6720e1c2530385 0x95427543e787ce)))) (q (q (q (w 0x142e1b9838a89d7 0xe642ac45158372 0x14ea1c8c3910a82 0x148a2acc55b0726) (w 0x1382291c4cf0356 0x2bc24044e189d6 0x46c09c853c815f 0xf34009845089d7)) (q (w 0x16c6082861c8b5b 0x10ba2dac3cd08a1 0xe4c229442f8306 0x17ae1c985368b97) (w 0x119a22ec5cb08b9 0x11822e5c0bb016a 0x5ba061c0bb0186 0x16d203ac075052a))) (q (q (w 0x12e20b7c0130c6e 0x14d4009800f0012 0x149402686208027 0x13c1274295891a) (w 0xafe0fe82be8b6b 0x3622f9c12d0689 0x36600780f10012 0x3c623f809509c9)) (q (w 0x46e07e811b0625 0x9ea23fc5890289 0x7cc10f427b832a 0x76617c81d8843f) (w 0xd3a2c4c0b70c95 0x7b41e540ed81da 0xc261ac8308869f 0xb52076c16501d9)))))))) (q (q (q (q (q (q (q (w 0x4ec29e4165817e 0xd66102843685ab 0xcfa1e5c4bd0405 0x6cc209433f81b6) (w 0x172c06184928827 0x10de0e6842e8187 0xe7e1d0839f079d 0x12aa027c04f0c0d)) (q (w 0x2bc24941f183e2 0x2fc05d847c815f 0x37427440af815e 0x41a05fc0df01ca) (w 0x4fc27840dd8b3e 0x37606e81a281cb 0x11aa083c27905b5 0x99c1b5413f8166))) (q (q (w 0x7a4144417982f2 0x57426f41a383da 0x14c30343cf8afa 0x184406f862c897b) (w 0x138a2cfc2130c16 0xaa40d1427b84f6 0x17ee2b4808689c7 0x38e06f80e3067d)) (q (w 0x189a19fc3210861 0x180e0f781ed002a 0x132a263c4c70995 0x124c02084fb0c7e) (w 0x126c05d84f48c0f 0x126c05684848c17 0x119c05584928c43 0x2cc22f40ab8902)))) (q (q (q (w 0x120605984ee88bf 0xbcc120827905c1 0xcb42f844ef8b22 0x17842df834106b6) (w 0x31c0ff85d70476 0xa413882ed05c2 0x72c0eb833309de 0x75e17e86088397)) (q (w 0xbf60fb81f905b5 0x41a2ebc60b0a61 0x41e2c882f30482 0x18da2dfc2410b7d) (w 0x59c0b181e30a16 0x58e12083ef067a 0xf2a0b3c5bf05b5 0xbbc18341e38b36))) (q (q (w 0xbfc2c18386860f 0x3121c3c2d705b2 0xbfc2e140c585fe 0x142e12a85488797) (w 0x117a2c1c0cb05d9 0x84416f445f815a 0x121c056849c8423 0xdaa057c0af09ee)) (q (w 0x121e145862700d2 0xc1a2cdc595013d 0x9c3154247848e 0xbcc1078567051a) (w 0x193c27182da860f 0x11f20f9c1f303ea 0x2ac22f8461017a 0x16fc15382bc8157))))) (q (q (q (q (w 0x9c415040bd8c1e 0x31c12c845c8543 0xd0c12382ca818f 0xf0c0908411084a) (w 0x13414a847f0782 0x57406380ef012a 0x12342af85010aae 0x97c1c985590a4a)) (q (w 0xb3405482e70052 0x10bc1ef841b017a 0xa8417082410476 0xccc16e839109de) (w 0x91e16e82ed018f 0xa44155841308f5 0x157c280855705da 0x106c05e83930ab2))) (q (q (w 0x90411d842f07be 0xe4427782a105c2 0x31e063833305ba 0xa5624680ad0a01) (w 0x74405582ab048d 0x31e16e842f018e 0x2b605681d10935 0xdfc06681b308dd)) (q (w 0x113c12c839d08a6 0xfcc1fa85650766 0x57418c80a90c8a 0xe742b7837c848f) (w 0xfd42b283b3089e 0x91c056864507e6 0x8ec1ef841b02ba 0x14ec17083190482)))) (q (q (q (w 0x13bc05e82a10a6e 0x121427a81c50722 0x14642a084e50a7e 0xb741998183018e) (w 0x2f60e3842e815b 0x2542e440ad815a 0x11e424584a309b6 0x11dc0d484d8818f)) (q (w 0x13404a847e848f 0xe4c292848d094a 0x13407c84c084b3 0x14dc24d84d3038a) (w 0x14642a0848509ea 0xe2c20d81b504b2 0xd8c0aa813d029a 0xd0419e83ef0242))) (q (q (w 0x17742e081cb02c6 0x2a4170824105fe 0xe4427782a105da 0xb7405682a90666) (w 0x115c07c8448829b 0x5342bc83ca82c7 0xa842e082e10482 0xbfc1c884ef0bba)) (q (w 0xccc16e80ad0552 0xd8c2148616815b 0xaa41c381e305fe 0xc520a6c2d705b2) (w 0x3ea0e5c2190202 0x9d401441e38a1a 0x8ec1ef425984e2 0x73c21742718482)))))) (q (q (q (q (q (w 0x3e4039864884eb 0x1374252847b02b6 0x117429285010aae 0x2a406480cb0726) (w 0x74418382ed0836 0x7342588617038e 0x9d4217839103ae 0x107a0ebc0ad05b2)) (q (w 0x9640b342758356 0xe440eb810705fa 0x1564285852482cf 0x75c0b382a18726) (w 0x7fc10082da82cf 0x16920b3c1d702ce 0x120c1c680cb0696 0x7fe19582ed0c66))) (q (q (w 0x161a062c2a90189 0x9041f7834102aa 0x3e426182018476 0xbbc1c9855709ba) (w 0x9041ab833d062e 0xb6c138841b0476 0x154c07c84d8854f 0x10bc15382a0857b)) (q (w 0x75c17e810704b2 0x9bc06e42a18722 0x5c42ed85ef000a 0xcb40da805d025e) (w 0xd5c19e8341027a 0xb6c120823b07de 0x59c0c1825903a6 0xa840eb810705fa)))) (q (q (q (w 0x60c27384e10722 0x17615081cd03ae 0x11bc22980730b11 0x6dc06480cb0936) (w 0x12c40e784c505da 0x60c2728535015a 0x17426984f50356 0xb6c2df818e81bb)) (q (w 0xbf428c853504b2 0x1742988391020e 0x71c02e853f01ba 0x37602e818309ca) (w 0x2a406480fb08dd 0x51c1eb83f1063a 0x14ec24d815d009a 0x13140ff80f9018a))) (q (q (w 0x53430b81cf0a6e 0x14d41c880ad0552 0x134c0c184e50a32 0x2b602e84f501ba) (w 0xf6417783170c45 0x904100833d06ae 0x3e412a853b0476 0x3162728271098a)) (q (w 0x14dc062825905b5 0x2b417e81070a62 0x134c0c185190722 0x17427281c700ba) (w 0x60c27281cd0306 0x165429c405d80ba 0x3161d383f2815b 0x37607c80730159))))) (q (q (q (q (w 0x124202ec1f300b9 0xf9a07dc4d104f6 0xdcc2d6410781f2 0x165c140413d87a6) (w 0xa6c14e83fe829b 0xbac18482ec82cf 0x6d628280a2831f 0x3162be80c50115)) (q (w 0xc400d81090c51 0x2840a3814500c2 0x6141e483b70146 0xc608781d88037) (w 0xfe40ef801b03b9 0x22c02f809e8037 0x3a419a405f80e2 0x62412d836e80c3))) (q (q (w 0xb9418d839f04da 0x159420c83830702 0x15f406283f307ee 0x190a038c15d0366) (w 0x292062c3c30762 0x179410f4109829a 0xc420a2c6330406 0xef426341898642)) (q (w 0x6de0e7841a8367 0x74e03980b30b25 0x13c20ebc5eb0aad 0x2cc2c041d98a46) (w 0xb440e8849883bb 0x71c16841f387f6 0xb920f9c1f309e6 0xe4c29341ff859e)))) (q (q (q (w 0x8ee0ae81d28403 0x150a100c2010a5d 0x61c1d240c98192 0x22c0868019026e) (w 0x28c04681df00be 0x188427a401983b6 0xbb415c85bc8117 0x436257834c811b)) (q (w 0x904155808d043e 0xe4429482ed0566 0x4de2e584f6811b 0x9fc140826b03c9) (w 0x5161a48144830f 0xcc20efc1f70421 0xfc2ce41e58352 0x87e0d4819a8423))) (q (q (w 0x56c01f84df0b45 0x1fc0a6860084b3 0x12740598136829b 0x1272061c0c308e2) (w 0x1664320413788aa 0xe4c28c425b8a72 0x169c281426d8a4a 0xc6111803084df)) (q (w 0x125a111c07704fd 0x7b40bb413f827e 0xb920bbc0db01be 0xc0416a42718526) (w 0xa6e0d1861084f7 0x792046c0cd0119 0x2dc12c40cd8166 0xa60d1802883cb))))))) (q (q (q (q (q (q (w 0x1d212cc3110861 0xa7c0384075816a 0x2d60fd81de80e3 0xe020efc189067d) (w 0x23a033c27d00ce 0xe64288408f8526 0x14e40db41fb8a12 0x18c4011843c853b)) (q (w 0xa86103825a853f 0xd5a153c3510be9 0x4641a4835b09d6 0x11bc03984d28567) (w 0xb2e326812e8573 0x24e04980f10141 0x286133817b06d5 0x2ba078c17f01a9))) (q (q (w 0x62a04dc0a90136 0x191c24e40af80b6 0x1284026852082f7 0x14c41c985488317) (w 0x3e42e885a8859b 0x9ec1a242cf83ae 0xb8c13f427b867a 0xac6158838c85a3)) (q (w 0x9ec16ac37308b1 0x70e0e182e485af 0x292116c4070459 0xf242058281058e) (w 0x167a163c4050802 0x15a42b8824f006e 0x4fe09f84f0806f 0xd1210ec0070439)))) (q (q (q (w 0x4a609481ef03d6 0x80a0a2c1fd0289 0xa9414542d98906 0xa6c2b342a584ca) (w 0xa6e179820f044e 0x7d413982770c49 0x73c31541f584ca 0x426164810884ef)) (q (w 0x80a164c07f05a1 0x1222113c619044e 0x16aa0e2c557038a 0x2cc25140218042) (w 0x8c42fe42d188f2 0x11bc1c9847a85b7 0xb86155841685bb 0x10741fc83a103b5))) (q (q (w 0xa8c132802885c7 0x21415b402983f2 0x15c02980df04ce 0xc3c2434053887a) (w 0x1a414740578512 0x1a61b28369061e 0xa2402b830f0141 0x8b202bc069070a)) (q (w 0x1cc29c40698196 0x81c149827e810b 0x8941bd8096845b 0x6bc0cd4097821e) (w 0x6be14b8222821f 0xda111c5910699 0x4741a640378426 0x190c0858146823b))))) (q (q (q (q (w 0xf6c1e183b101ea 0x1cc16e40f5878a 0x51e18184088217 0xd3204ac0950b35) (w 0x97c177822586d6 0x87610e834c851f 0x3bc14a83930115 0x111405984408117)) (q (w 0x30405b8460852b 0xdd42e340b7852a 0xf841a640c1891e 0xa8e17982d4852b) (w 0xade24a804d0a05 0xd320b8c1710699 0x5d41a6417382e6 0xb9e1b3834c82eb))) (q (q (w 0xd32176c3650699 0xbcc1a642fd86d2 0xbfe2c2834c85e7 0xd32132c2650699) (w 0xdc41a6426784ce 0xc0e1fe834c8603 0xd32183c48f0699 0x9e41a643098ad6)) (q (w 0x9ce139834c84f3 0xd32187c5f70699 0xf4c1a641a18342 0xc6e2b9834c8623) (w 0xd3200fc01f0699 0x187c1a643318866 0xcd6225834c8667 0xd32036c06d0699)))) (q (q (q (w 0x86c1a6433f89d2 0xd0e313834c8437 0xd321a8c6350699 0x18541a6435788a2) (w 0x5e60bc834c86c7 0xd3205fc0bf0699 0x9d41a6405d80ba 0xd96301834c84eb)) (q (w 0xd320b7c16f0699 0x57c1a6413d827a 0x5de0bb834c82bf 0xd321afc35f0699) (w 0x2841a642d585aa 0xb5e16b834c8143 0xd3214dc29b0699 0x14c1a64227844e))) (q (q (w 0x7d60fa834c80a7 0xd32152c2a50699 0x15c1a640298052 0x2e605c834c80af) (w 0xd321b3c5150699 0xa8c1a640c18182 0xd3622d844c8547 0xd5204ec0390139)) (q (w 0x7dc15f40318062 0xd5602e82e8857f 0x163428d43698552 0xdbe1f1854686d7) (w 0x136a1b8c1ab03b5 0x15941d8837f0336 0x14d41c9855086e7 0x1ac010808886eb)))))) (q (q (q (q (q (w 0xe4c2764089886e 0x1ac2bb85b50972 0x12aa1bdc089050e 0x15425c81cf0736) (w 0x20c1bd805900d6 0xa1c1278089050e 0x10dc03585fb0112 0xda02ac089050a)) (q (w 0x7440f8403783da 0x86010805500d6 0x15401084bd0721 0xdd403440218512) (w 0x166196858e80ab 0x80a034c3750565 0xdd4156406b86ea 0x2261ba82de8107))) (q (q (w 0x3a101c375060d 0xdd4004400f86ea 0xa161ba82b48013 0xf32144c3750635) (w 0xdd418e42ad86ea 0xad61ba855c8567 0x5ba16fc3750a79 0xdd409e416f86ea)) (q (w 0x3261ba80c8827b 0x362046c3750119 0xdd416c40d986ea 0xac61ba82b085b3) (w 0x89a0a2c3750289 0xdd4060422786ea 0x1de03b810e8183 0x178a087c1c103b5)))) (q (q (q (w 0xe4c2834037806e 0x17a411343078a26 0xc04035431b85e6 0xe341c5832b063b) (w 0xaa401b432b850a 0xcb6179829e8553 0x9ec08c842d046d 0x8941a1818d037e)) (q (w 0x14184811705da 0x40c1798023000e 0xbcc19a418d823a 0xe0406382b886eb) (w 0xf742b28373076a 0xdb4077814307b2 0xb9c0d981d10196 0x5540f0835102d6))) (q (q (w 0xd6c090834f0272 0xa4408c82eb0646 0xa6c2e2806b0512 0x9a421e861300ba) (w 0xc5c079818d06ea 0x8c0058309022e 0x14003802705e6 0x47408181010836)) (q (w 0xe1417b806a818f 0x7c19382d70602 0xc2408b82f3018e 0x31e08e81030016) (w 0x46421e822706a9 0x73c0a7815306ca 0x31c179862b023a 0x40e12782368203))))) (q (q (q (q (w 0x341a1837504d1 0x54c1b181190206 0x18ac08e81cf029e 0x10dc08080c705e6) (w 0x67c1588202818f 0xbcc08c806b0ace 0xd0c27e82028203 0x341ab82690202)) (q (w 0x82c114820f046e 0x464113836300d6 0x40606381e905e6 0x7a408c822705d1) (w 0xbcc0808279018e 0x40e141822a8203 0x7a4105823100d5 0x174c1c2821a8273))) (q (q (w 0xbcc08182ed0406 0x7dc081c2e9018e 0xbcc09c85f50446 0xcd408680c703d2) (w 0x5c4015413985e6 0x5f20a9c2f301d2 0x57c0a9827b01fa 0x90408140fd85e6)) (q (w 0x4e406381e900d6 0x34097410386ea 0x51c0158357039a 0xd7418881110296) (w 0x159c114820f0662 0xcec06382f303ee 0xdd408081390276 0x3bc07d8098825f)))) (q (q (q (w 0xaec17580a70152 0x41407483770226 0x54420d82db039a 0x85c120812101e6) (w 0x84c188806b0ac2 0x40c126803d05e6 0xcec06381e9025e 0x29e1ba81010272)) (q (w 0x51e074832906ed 0xc4c0a3813d0c39 0x17a410980a70622 0xdd4097806b0206) (w 0x7a408081390276 0x7fa053c2f3018e 0x77428b40c7886a 0xbc078410188d6))) (q (q (w 0x1754300819d0c86 0x3c618383c907da 0x124a081c32902bd 0x2dc233844d0162) (w 0x125424084688163 0x125430084cc816f 0x9241628108825f 0xb9a084c04d058e)) (q (w 0xe44179815f08da 0x6640cd816d01e6 0x10ea09cc3b10aca 0x4ee1e8806b044e) (w 0x10641be836f05c9 0x4f61ec83dd0aca 0x55402d815b08b9 0xb34295813d0286))))))))) (q (q (q (q (q (q (q (q (w 0x24408680a9047e 0xd240e3836d0326 0xafc14482e700da 0x49416f833302e6) (w 0xa6c0e5841b085e 0xc5c0118291000a 0x3fc00e80f30612 0x89c08c8121023a)) (q (w 0x29c17983d10b8a 0x7d410140058432 0x36179800d04ce 0x760be806101f9) (w 0x7419f80e90b61 0x7dc08c823d0256 0xbcc1a182650276 0x141e8800d01c6))) (q (q (w 0x4ec132828a803b 0x72011c3d1044e 0xd24071823d0be6 0x3401182f307a2) (w 0x47c057401d800a 0xcfc00780fd0236 0x16e1798035014e 0x1340a4857f0125)) (q (w 0x64c04d809d04da 0x187417380f30322 0x3bc02d80e902e2 0xd2400e81c903aa) (w 0x1584019805d0836 0x4ac093812d021a 0x3406d80390076 0x4840fe800507a2)))) (q (q (q (w 0x29c17980230232 0x44408a80ae801b 0xd4053800f0206 0xcf41a482d505e6) (w 0xcc1198127087a 0xbcc0118119006a 0x39c165401d801a 0x57c0ba814f020a)) (q (w 0x2840bc8057044a 0x3400e80db04ce 0x8c08c800507a2 0x99c145400d85e6) (w 0x8e04082af003b 0x1401382190239 0x9e07c8076800b 0xbea019c30705e1))) (q (q (w 0xc1c1ff4035860e 0xee18380f68073 0x352001c3070005 0xc1c00d4057860e) (w 0x16e18381668037 0x6202ec30700e1 0xc1c0e14019860e 0xbe4183809680c3)) (q (w 0x4841db814880db 0x98c1868341084e 0x2ec280407185de 0x18dc13d4077894a) (w 0x7a40a783148123 0x4c2049c0df01b6 0x37c04980978bfa 0x734049c0db03d6))))) (q (q (q (q (w 0x7a406f82768137 0x24e04d809301b6 0xf440d182ab010d 0x2760e882b68137) (w 0xa02057c1fb01b5 0xcc25c807b04c2 0xce06780450096 0x41c0528063030d)) (q (w 0x74417a807f0212 0x10341da83b90066 0x2740a44033840e 0x3e421383b7008b) (w 0xd8401983ba8097 0xcdc0e8809b096a 0x12a412280af0096 0x37c0f5809702ee))) (q (q (w 0x24c00b841b06be 0x112019c12101b6 0x3e4090803307ba 0x24c00b81770952) (w 0x37c04b82450836 0x4ba019c0db03d6 0x41a022c2070592 0xf44112806f02da)) (q (w 0x102c1da8045096a 0xadc0a483d907ba 0x3e40f680df05ea 0x12ec122841b0952) (w 0x5dc090803303a2 0x37c06d81eb012e 0x36c1378093002e 0x7c409481fa802f)))) (q (q (q (w 0x107200bc01701b6 0xbcc01540338036 0x2ac02a80b08057 0x12e03b8548808b) (w 0x156132830105f9 0x112031c2d109fd 0x20410e4045816e 0x76040801c80ef)) (q (w 0x2f42eb83930095 0x2f402282e10097 0x11621781d10096 0xd840ce816d051d) (w 0x8c418e404b81f2 0x7ac00b834480f7 0x3440a44015802a 0x314300401781a6))) (q (q (w 0x79c01a84208103 0x25e0d784668127 0xebc02dc05b00c1 0xfca04dc2510362) (w 0xa64030409d8272 0xe612882530072 0x160a030c07d0145 0x9d41f940a58522)) (q (w 0x2be2ba806a8157 0x2de04185bb00d5 0xd2c06c40c5854a 0x1a411385f50226) (w 0xc8415182f302be 0x12403040698312 0x186193806a8093 0x24a067c3010bbd)))))) (q (q (q (q (q (w 0x3e4317409381ae 0x66c0bf805681a7 0xbc07c8047033a 0x20c01080b6805f) (w 0x28a010c06b0412 0xf241f6809f005e 0x2c0088014805f 0xfb4013400b83de)) (q (w 0xcbc0354011881e 0x9e0aa818e802b 0x18aa02bc1410341 0x50414f409f8282) (w 0x3560a0832c816f 0x7ca015c1410055 0x39404b40d7808a 0x9e2878026812f))) (q (q (w 0x44a044c2150111 0xc206cc32904b2 0x1ec16b4031868e 0x14c05b407b803e) (w 0x36e157803680a7 0x1294127803d0199 0x36c029821308f6 0x82c0354053832a)) (q (w 0x37e18d805681b7 0x10ba02dc25100b5 0x49421740e582e6 0x3a617f842e81cf) (w 0x10ba07bc1830245 0x74421740fd836e 0x40e0df842e81ff 0x10ba082c333085d)))) (q (q (q (w 0x60c00141078582 0x4262f9842e8007 0xea2033c18300cd 0xe24217410d8306) (w 0x286050842e8223 0x10ba078c18301e1 0x60c0174113853a 0x14fc1c9855e805f)) (q (w 0x3c402481d8822b 0x12603f83ed0c86 0x13fa078c3010795 0x6ac0404097812e) (w 0x13740cb85568237 0x1660dd8058823f 0x43a025c04b0501 0x16c0ab81590136))) (q (q (w 0x43e1f884150137 0x8b2091c0f70291 0x48a092c5390b2e 0x55c18f803b075a) (w 0x6e1db80170036 0xee31d821f08d5 0x21a025c2070095 0x21e179800d0142)) (q (w 0xf2402483970145 0x3cc102827f081e 0xbcc07780b9013e 0x126100835f01fa) (w 0x13ea043c005010d 0x124c26584f101ba 0x21431d823a8173 0x2e605c846681bb))))) (q (q (q (q (w 0xf941cb804d0075 0x15f40ae83f10ac6 0x17c0b280028077 0xdac29280750202) (w 0x5841d384b308d6 0x10c023804d02f6 0x15f42b183f107e6 0xe07d820102ba)) (q (w 0x18042b18161021d 0x153425f855b09b2 0x62c2a2852108ee 0xe07d82010006) (w 0x6141d980310529 0xf140688121026a 0x14e432481b5077e 0x3f40ae8305009a))) (q (q (w 0x11ac0d484ce8063 0x17c018824680bf 0x3bc07e80eb0006 0xc6061808701f6) (w 0xde401881df00ad 0xc604382f301fa 0xe061800301d5 0x13fc08981390785)) (q (w 0x15e07784cb09e2 0x7e400483250435 0xbcc08883030182 0x12cc00c846a8013) (w 0xfe41e483ab0a3a 0x17342078043009a 0x15c004825f04fa 0x6cc29680490006)))) (q (q (q (w 0x3bc07e80c30062 0xe04380fb0402 0xa00cc09d0af9 0x90c1e74003814e) (w 0x3742674031809a 0xfc40b0803108d6 0xc05c825d0afa 0xc62ac80c301fa)) (q (w 0x15e07e82430c91 0xb7415c81a90ba1 0x156407e815d00ae 0x6a4248405780be) (w 0xc4075805708c2 0x16a018c0c30006 0x26420a8133075e 0x1cc07c81610c0e))) (q (q (w 0x2e42c581ad034e 0x119c280804109f6 0x13e427b84cb09e2 0x15e0618493095a) (w 0x11d42a5809b0aad 0x158c056802501f2 0x58420a83f1009a 0x26c26e40258a72)) (q (w 0x9426b84d508ca 0xf6c1f88415002e 0x158c29c83c502c2 0xe4c15c4017809a) (w 0x5c012c10b09ba 0x16bc110401781fa 0x7041d084210856 0x109c21c83f103b6))))))) (q (q (q (q (q (q (w 0x74c01783e502b2 0x147c29280730336 0x146c23584cf0c76 0xd7c00b851d0966) (w 0x3bc1a980fd066e 0x179c0d482dc802f 0x30c018801700b7 0x5e07e800300ae)) (q (w 0xf54086800101ed 0x4cc1d880e1033a 0x3e430383c30132 0x6b408581a7010a) (w 0x119c02084fb0172 0x12b427c84cb09e2 0x607e835f0926 0x58c0e280cb004d))) (q (q (w 0x179c05682bd01f2 0x158c0b083f103b6 0x13429c803b0b12 0x413680fd004a) (w 0x3bc19b8003002e 0xcdc001800100b6 0x13ec00880968003 0x29413f401188ce)) (q (w 0x81c0cd83eb081a 0x18c008849f01f2 0x4fc07d82b30366 0x35c04585e70162) (w 0x5c00080a9008a 0x621b80fd0006 0xe42001c07509e9 0x86a000c0ff0002)))) (q (q (q (w 0xa9c16f81f70652 0x46179810501ce 0x124c233800309ed 0x17426d40038402) (w 0x135c23284d909aa 0x135200bc35f01fa 0x9e23284d300ea 0x140403980c70145)) (q (w 0x119c26584f709ea 0xcc0ff40318926 0x11cc231846f0067 0x3f402980cd08e2) (w 0xa4421e803d0552 0xcc26e403b806e 0x129c26b84d309aa 0xaa421b80fd0076))) (q (q (w 0xdc148843d007a 0x4dc0f1849c8067 0x57401984610922 0x156401e82910062) (w 0x3f4154843d006e 0x2ba018c001086e 0x3340b6803d04e6 0x3f42ac815d0b6e)) (q (w 0xc013803385ba 0x3bc17980a70bda 0x10dc01880fb0402 0xe42001c3910002) (w 0x407e800301be 0x57416781d28007 0x10dc2f380fd05ba 0x3bc001852b0ab2))))) (q (q (q (q (w 0x186c02a82d8804f 0x15dc027815501d2 0x3f4167845d03a6 0x3f40d48589086e) (w 0x179c1c8810b05ba 0xc2958027086e 0x1ea018c0ef0002 0xd6c12681f90672)) (q (w 0xe3c0aa803d05b2 0xb3c22e81d30102 0x10dc07e858905ba 0xb740d48391028a) (w 0x10dc07d80ef0402 0x9c29580310bce 0xe00084370006 0x10dc07e80d50721))) (q (q (w 0x27c02885b8804f 0x5c019820b08ba 0x421b81b30b12 0x5e05382f301fa) (w 0x3a404f827301b5 0xab2018c43701fa 0xc2408e80e5022e 0xc4003821706ae)) (q (w 0x5c08885e9000f 0xe4400082f30ac2 0x10dc001802701f6 0x5e077852b0002) (w 0x28c17780d30c09 0xfac05f83b50142 0x66c0278577084e 0x75c167845d005e)))) (q (q (q (w 0x16241af843701fa 0x6cc2f3802781fa 0x10dc00180170a56 0xe4421b80250002) (w 0x102c14b8066804b 0x3d42aa81570aca 0x15ec04085630786 0x19404940318c02)) (q (w 0x93c10282810b66 0x11c021840f084e 0xc4017859b007a 0x10dc16e81d7059e) (w 0xcdc2f380fd06be 0x9407d8201002e 0x421b80030366 0x607783910a56))) (q (q (w 0x14ac00080b305b9 0x3f2000c0ff01de 0x2f400040038096 0x5e0fc80f08003) (w 0xe8c17282e3011d 0x97c00440258526 0x80407780490b9a 0x38c11982d68013)) (q (w 0x14050860d00d6 0xbcc00082af061e 0x464030802a8063 0xc407e801101b2) (w 0x46179801f0602 0x89412f814d0bcd 0x92c081803d040a 0x1ac11e8119049a)))))) (q (q (q (q (q (w 0x80400885ed056a 0xbcc00f83010062 0x954136401181de 0x168200fc2cd0ab2) (w 0x3f42b6859d06b2 0x57407e82cf03ae 0x8c42ac80fd0a56 0x163c18b80010042)) (q (w 0xd9c08380910376 0xabc00b80210462 0x3bc0088001003e 0xe3410684468057) (w 0x15d4142806b049e 0xe5401e81a5019e 0xb3c2ac815d0b3a 0x80403f80fd0002))) (q (q (w 0x3bc29582cd0bce 0x46008801f0056 0xbcc00280a101c5 0xae02780e2803f) (w 0x814136822f04b5 0x7c037809f0212 0x3f400680d5000a 0x6ac00c401f85e6)) (q (w 0x80403f80fd022a 0x44077852b003e 0x9c200cc5590bce 0xc64055401f8586) (w 0x6ac2be82cf03ae 0x179c29580fd022a 0x10dc00880190ab2 0x3f406f80688023)))) (q (q (q (w 0x3b412b845c8033 0x3b42e740318026 0x9b40188393078e 0x640148059059a) (w 0x4400082af06ce 0x8e4135806c8053 0x109c0a6827f0616 0x81c05682a1081e)) (q (w 0x75c136802f009a 0xa4100807f059e 0x6407e835306be 0x12e200cc5e70022) (w 0xb4c1a08089046a 0x400980e70696 0x22411a84ec8027 0x39c1a582d30682))) (q (q (w 0x8c0098393078e 0x4157836700b2 0x1172014c0110027 0x16240b7834b0bfe) (w 0xcac0d281bb0372 0xa4100814500fe 0x14ac00c800101fa 0x6607785e70022)) (q (w 0xfa4201864104d9 0xc940af80f3033a 0x894117800f02da 0x81414381090182) (w 0x284037809f017e 0x44407e800d000a 0x134004400585e6 0xb3408a826d0526))))) (q (q (q (q (w 0x80400c801101fa 0x44002820100fe 0x1a002c5e70032 0x1405b85e90ac2) (w 0x4407e82f30222 0xd7430d8014800b 0xc342118038800f 0x2fc0168093006a)) (q (w 0x1ac14680b5040a 0x415283370106 0x60408f400986be 0xfe41f6801b06e2) (w 0xb4049830d084e 0xa3405a8205017e 0xcdc07e808300d6 0xd7c00082a50356))) (q (q (w 0x5a4003400d8a9e 0x4056806f054a 0xb3c0d581e508ba 0x14cc004400781fa) (w 0x17840068393096e 0x1e403e8007037a 0x9b402680ad00de 0x1dc16682cf03ae)) (q (w 0x3f408a81ab0002 0x75c092826c800f 0x80403f82cd022a 0x3f429585e7000e) (w 0x1e00c80050022 0x8c401e820500e1 0xd242f485750bf2 0x6ac013806f018a)))) (q (q (q (w 0x75c08a800101fa 0x2607e82cf0bce 0x6400280110a56 0x7c2a04007800e) (w 0xbc2cd8025083a 0xd7c07e807f0356 0xb3c08a81d70bce 0x80429580fd059a)) (q (w 0x3bc00c8005000e 0x17640714005886e 0xba42b480210482 0xaec00b802306d2) (w 0x1172003c0a70002 0x80403f82110992 0xb3c2ac815d000e 0x29c07e80010576))) (q (q (w 0x360098368800f 0x103c29c843f0005 0x3f403f802f084e 0x56c108400386be) (w 0xc136808d08ba 0x1c006820100fe 0x29c0eb80fd059e 0x1429585e70002)) (q (w 0x415583548007 0x9b4026811a800f 0x1c10082cf022a 0xc00280a701fa) (w 0x1552003c5e70a56 0x362b1859d0356 0x58c1a680950885 0x56c006400f88a6)))))))) (q (q (w 0x2006c00f007e 0x15dc015400f803a 0x3e00082ab001e 0x45416781ab079d) (w 0x1564007845d007e 0x29c00480a701fa 0x14001852b000e 0x324046800c8013)) (q (w 0x3f4004820100fe 0x1405380030002 0x3bc2f380070a56 0x2ec1664003886e) (w 0x1607780030a56 0x22c00280c90001 0x2f407f83910006 0x40fd800b0003)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2576199 : (runProg 5 (evenMask 217) (s2576199,get4 s2576199 0) p2576199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h61 h95 h109 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576199 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u98 Z1742 98),Z3683,(R u1 Z12 1)⟩,⟨Z542,(R (R Z2196 u47 47) u59 59),Z3946,Z542⟩,⟨Z962,(R u98 (R u82 Z2586 82) 98),(R Z4078 u126 126),Z962⟩,⟨(R u18 Z1293 18),(R (R Z3094 u59 59) u64 64),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u34 Z1802 34),Z3774,(R u65 Z125 65)⟩,⟨(R (R Z748 u31 31) u47 47),Z2250,Z3977,(R (R Z748 u31 31) u47 47)⟩,⟨Z1023,Z2678,Z4110,Z1023⟩,⟨(R u95 Z1372 95),(R u61 Z3184 61),(R u95 Z1372 95),(R u95 Z1372 95)⟩⟩,⟨⟨Z310,(R u98 Z1948 98),Z3895,Z310⟩,⟨Z794,(R u61 Z2282 61),(R Z4016 u126 126),Z794⟩,⟨Z1129,(R (R Z2750 u119 119) u125 125),(R (R Z4132 u109 109) u126 126),Z1129⟩,⟨Z1513,Z3462,Z1513,Z1513⟩⟩,⟨⟨(R u1 Z417 1),Z2077,Z3919,(R u1 Z417 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2380 u109 109) u126 126),Z4053,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1202,(R u61 Z2919 61),Z1202,Z1202⟩,⟨(R u95 Z1640 95),Z3559,(R u95 Z1640 95),(R u95 Z1640 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1777,Z3716,(R u65 Z26 65)⟩,⟨Z564,(R (R Z2217 u111 111) u123 123),Z3955,Z564⟩,⟨(R u18 Z972 18),(R (R Z2616 u55 55) u59 59),(R Z4084 u109 109),(R u18 Z972 18)⟩,⟨(R u18 Z1308 18),(R (R Z3119 u123 123) u128 128),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1828 98),Z3799,(R u65 Z129 65)⟩,⟨Z777,Z2255,Z3984,Z777⟩,⟨Z1064,Z2682,Z4115,Z1064⟩,⟨Z1400,Z3324,Z1400,Z1400⟩⟩,⟨⟨Z318,(R (R Z1984 u47 47) u55 55),Z3901,Z318⟩,⟨Z816,(R u61 Z2296 61),(R Z4033 u126 126),Z816⟩,⟨(R (R Z1155 u31 31) u55 55),Z2782,(R Z4140 u126 126),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3467,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2112 u109 109),Z3927,(R u65 Z446 65)⟩,⟨(R u82 Z907 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z4058,(R u82 Z907 82)⟩,⟨Z1227,(R (R Z2961 u123 123) u125 125),Z1227,Z1227⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3577,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1781,Z3735,(R u65 Z30 65)⟩,⟨Z612,Z2223,Z3964,Z612⟩,⟨(R u82 Z997 82),(R (R Z2641 u119 119) u123 123),Z4094,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R u63 (R u61 Z3126 61) 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1881,Z3848,(R u1 Z211 1)⟩,⟨Z782,Z2261,Z3992,Z782⟩,⟨Z1075,Z2696,(R Z4124 u109 109),Z1075⟩,⟨Z1406,Z3333,Z1406,Z1406⟩⟩,⟨⟨Z333,(R u40 Z2013 40),Z3907,Z333⟩,⟨(R u18 (R u1 Z833 1) 18),Z2341,Z4039,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1167,(R Z2805 u126 126),(R Z4152 u126 126),Z1167⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3496,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩⟩,⟨⟨Z513,(R u98 Z2148 98),Z3931,Z513⟩,⟨(R u82 (R Z916 u66 66) 82),Z2513,Z4067,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1265,Z2994,Z1265,Z1265⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3614,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1792,Z3762,(R u1 Z89 1)⟩,⟨Z643,Z2235,Z3970,Z643⟩,⟨(R u82 Z1007 82),Z2652,(R Z4104 u109 109),(R u82 Z1007 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u61 Z3138 61) 63),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R u40 (R u34 Z1906 34) 40),Z3864,(R u65 Z237 65)⟩,⟨Z786,Z2267,(R Z3998 u109 109),Z786⟩,⟨(R u82 Z1103 82),Z2732,(R Z4128 u109 109),(R u82 Z1103 82)⟩,⟨Z1436,Z3434,Z1436,Z1436⟩⟩,⟨⟨Z347,(R u40 Z2021 40),Z3914,Z347⟩,⟨(R u82 (R u65 Z859 65) 82),Z2370,Z4046,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1187,(R (R Z2907 u119 119) u128 128),(R Z4161 u126 126),Z1187⟩,⟨Z1606,Z3539,Z1606,Z1606⟩⟩,⟨⟨Z524,(R u98 Z2160 98),Z3938,Z524⟩,⟨Z935,(R u34 (R u18 Z2557 18) 34),Z4071,Z935⟩,⟨Z1277,Z3071,Z1277,Z1277⟩,⟨(R u98 Z1736 98),Z3619,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R Z1745 u66 66) 98),Z3684,(R (R u1 Z18 1) u2 2)⟩,⟨Z547,Z2198,Z3950,Z547⟩,⟨Z963,(R u98 (R u82 Z2587 82) 98),Z4080,Z963⟩,⟨(R u18 Z1297 18),(R (R Z3096 u59 59) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u40 (R u34 Z1811 34) 40),Z3784,(R u65 Z126 65)⟩,⟨(R (R Z749 u31 31) u47 47),Z2252,Z3979,(R (R Z749 u31 31) u47 47)⟩,⟨Z1048,Z2679,Z4112,Z1048⟩,⟨(R Z1391 u123 123),(R u61 Z3187 61),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z314,(R u98 Z1950 98),Z3896,Z314⟩,⟨Z796,(R u61 Z2286 61),Z4019,Z796⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2751 u125 125),Z4135,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1515,Z3463,Z1515,Z1515⟩⟩,⟨⟨(R u1 Z423 1),Z2089,Z3920,(R u1 Z423 1)⟩,⟨(R u82 Z902 82),(R u40 Z2453 40),Z4054,(R u82 Z902 82)⟩,⟨Z1223,Z2946,Z1223,Z1223⟩,⟨Z1649,Z3560,Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1778,Z3719,(R u65 Z27 65)⟩,⟨Z588,(R (R Z2219 u111 111) u123 123),Z3959,Z588⟩,⟨(R u18 Z981 18),(R (R Z2619 u55 55) u59 59),Z4086,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1839 98),Z3800,(R u65 Z130 65)⟩,⟨Z778,Z2256,Z3986,Z778⟩,⟨Z1065,Z2690,Z4117,Z1065⟩,⟨Z1401,Z3325,Z1401,Z1401⟩⟩,⟨⟨Z319,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3902,Z319⟩,⟨Z818,(R Z2298 u47 47),Z4035,Z818⟩,⟨Z1156,Z2783,Z4141,Z1156⟩,⟨(R u127 (R u95 Z1589 95) 127),Z3488,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z2119 34),Z3928,(R u65 Z447 65)⟩,⟨(R u82 Z910 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4061,(R u82 Z910 82)⟩,⟨Z1229,(R (R Z2964 u123 123) u125 125),Z1229,Z1229⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3578,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1789,Z3756,(R u65 Z31 65)⟩,⟨Z621,Z2229,Z3966,Z621⟩,⟨(R u82 Z998 82),(R (R Z2642 u119 119) u123 123),(R Z4101 u126 126),(R u82 Z998 82)⟩,⟨(R u82 Z1334 82),(R u63 (R u61 Z3127 61) 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1888,Z3854,(R u65 Z226 65)⟩,⟨Z783,Z2262,Z3993,Z783⟩,⟨(R u18 Z1077 18),Z2697,(R Z4125 u109 109),(R u18 Z1077 18)⟩,⟨Z1413,Z3335,Z1413,Z1413⟩⟩,⟨⟨Z341,(R u40 Z2016 40),(R Z3908 u109 109),Z341⟩,⟨(R u18 (R u1 Z836 1) 18),Z2343,(R Z4040 u109 109),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u95 Z1172 95),Z2859,Z4154,(R u95 Z1172 95)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3517,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩⟩,⟨⟨Z518,(R u98 Z2151 98),Z3932,Z518⟩,⟨Z917,Z2525,Z4068,Z917⟩,⟨Z1268,Z2995,Z1268,Z1268⟩,⟨(R u98 Z1731 98),Z3616,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1794,Z3763,(R u1 Z102 1)⟩,⟨Z721,Z2236,(R Z3971 u109 109),Z721⟩,⟨(R u82 Z1009 82),Z2664,Z4105,(R u82 Z1009 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 (R u61 Z3140 61) 63),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1936 98),Z3866,(R u65 Z239 65)⟩,⟨Z787,Z2268,Z4000,Z787⟩,⟨(R u82 Z1109 82),Z2736,(R Z4129 u109 109),(R u82 Z1109 82)⟩,⟨Z1440,Z3439,Z1440,Z1440⟩⟩,⟨⟨(R Z402 u104 104),(R u40 Z2025 40),Z3916,(R Z402 u104 104)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2376 u109 109) u126 126),Z4048,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4164 u126 126),Z1190⟩,⟨(R (R Z1629 u31 31) u64 64),Z3540,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨Z528,Z2170,(R Z3939 u126 126),Z528⟩,⟨Z936,(R u34 (R u18 Z2561 18) 34),Z4073,Z936⟩,⟨Z1280,Z3091,Z1280,Z1280⟩,⟨(R u98 Z1737 98),Z3620,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1746,Z3688,(R u65 Z24 65)⟩,⟨Z551,Z2200,(R Z3951 u109 109),Z551⟩,⟨Z964,Z2594,Z4082,Z964⟩,⟨(R u18 Z1299 18),Z3111,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u34 Z1813 34),Z3787,(R u65 Z127 65)⟩,⟨(R (R Z750 u31 31) u47 47),Z2253,(R Z3980 u126 126),(R (R Z750 u31 31) u47 47)⟩,⟨Z1058,Z2680,(R Z4113 u126 126),Z1058⟩,⟨Z1394,Z3317,Z1394,Z1394⟩⟩,⟨⟨Z316,Z1958,Z3897,Z316⟩,⟨Z807,(R u61 Z2293 61),(R Z4024 u109 109),Z807⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2752 u119 119) u125 125),Z4137,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1516,Z3464,Z1516,Z1516⟩⟩,⟨⟨(R u1 Z424 1),Z2093,Z3923,(R u1 Z424 1)⟩,⟨(R u82 Z903 82),(R (R Z2458 u47 47) u64 64),(R Z4055 u109 109),(R u82 Z903 82)⟩,⟨Z1224,(R (R Z2959 u123 123) u125 125),Z1224,Z1224⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3572,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1779,Z3722,(R u65 Z28 65)⟩,⟨Z590,(R (R Z2221 u111 111) u123 123),(R Z3960 u126 126),Z590⟩,⟨(R u18 Z982 18),(R (R Z2620 u55 55) u59 59),Z4090,(R u18 Z982 18)⟩,⟨(R u82 Z1323 82),(R (R Z3122 u123 123) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z194,(R u98 Z1841 98),Z3829,Z194⟩,⟨Z780,Z2258,Z3987,Z780⟩,⟨Z1069,Z2691,Z4122,Z1069⟩,⟨Z1402,Z3327,Z1402,Z1402⟩⟩,⟨⟨Z320,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3903,Z320⟩,⟨Z821,Z2329,Z4037,Z821⟩,⟨(R u95 Z1157 95),Z2789,Z4145,(R u95 Z1157 95)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3491,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z2134 34),Z3929,(R u65 Z452 65)⟩,⟨(R u82 Z912 82),(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z4064 u126 126),(R u82 Z912 82)⟩,⟨Z1235,Z2965,Z1235,Z1235⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3579,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1790,Z3758,(R u65 Z32 65)⟩,⟨Z622,Z2230,Z3968,Z622⟩,⟨(R u82 Z999 82),(R (R Z2646 u119 119) u123 123),(R Z4102 u126 126),(R u82 Z999 82)⟩,⟨Z1341,(R u63 (R u61 Z3128 61) 63),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z232 65),Z1894,Z3860,(R u65 Z232 65)⟩,⟨Z784,Z2265,Z3996,Z784⟩,⟨(R u18 Z1081 18),Z2699,(R Z4126 u109 109),(R u18 Z1081 18)⟩,⟨Z1424,Z3337,Z1424,Z1424⟩⟩,⟨⟨Z342,(R u40 Z2019 40),Z3909,Z342⟩,⟨(R u18 (R u1 Z838 1) 18),Z2345,Z4041,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,(R (R Z2881 u55 55) u64 64),Z4156,Z1182⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3521,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩⟩,⟨⟨Z519,(R u98 Z2154 98),Z3934,Z519⟩,⟨Z922,Z2537,(R Z4069 u109 109),Z922⟩,⟨Z1271,Z3001,Z1271,Z1271⟩,⟨(R u98 Z1732 98),Z3617,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1795,Z3764,(R u65 Z117 65)⟩,⟨Z722,Z2241,Z3972,Z722⟩,⟨(R u82 Z1011 82),Z2671,Z4106,(R u82 Z1011 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u61 Z3182 61),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z300,(R u98 Z1937 98),Z3875,Z300⟩,⟨Z789,Z2269,Z4006,Z789⟩,⟨(R u82 Z1115 82),(R (R Z2747 u119 119) u125 125),(R Z4130 u109 109),(R u82 Z1115 82)⟩,⟨Z1441,Z3445,Z1441,Z1441⟩⟩,⟨⟨(R Z405 u104 104),(R u40 Z2031 40),(R Z3917 u126 126),(R Z405 u104 104)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2378 u109 109) u126 126),(R Z4049 u126 126),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4166 u126 126),Z1191⟩,⟨(R (R Z1630 u31 31) u64 64),Z3542,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z529,(R (R Z2193 u47 47) u59 59),Z3940,Z529⟩,⟨Z952,(R u98 (R u82 Z2577 82) 98),Z4075,Z952⟩,⟨Z1282,(R (R Z3092 u59 59) u64 64),Z1282,Z1282⟩,⟨(R u98 Z1739 98),Z3639,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1763,Z3704,(R u65 Z25 65)⟩,⟨Z559,Z2211,Z3952,Z559⟩,⟨Z966,(R (R Z2615 u55 55) u59 59),(R Z4083 u109 109),Z966⟩,⟨(R u18 Z1305 18),(R (R Z3118 u123 123) u128 128),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1827 98),Z3792,(R u65 Z128 65)⟩,⟨(R u95 Z758 95),Z2254,Z3983,(R u95 Z758 95)⟩,⟨Z1059,Z2681,(R Z4114 u109 109),Z1059⟩,⟨Z1397,Z3321,Z1397,Z1397⟩⟩,⟨⟨Z317,(R u40 Z1959 40),Z3900,Z317⟩,⟨Z812,(R u61 Z2295 61),Z4030,Z812⟩,⟨(R (R Z1154 u31 31) u55 55),Z2753,Z4139,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3465,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z2106,Z3925,(R u1 Z426 1)⟩,⟨(R u82 Z906 82),Z2474,Z4056,(R u82 Z906 82)⟩,⟨Z1226,(R (R Z2960 u123 123) u125 125),Z1226,Z1226⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3575,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1780,Z3724,(R u65 Z29 65)⟩,⟨Z597,(R (R Z2222 u111 111) u123 123),Z3962,Z597⟩,⟨(R u18 Z985 18),Z2623,Z4092,(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),(R u63 (R u61 Z3125 61) 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1852,Z3830,(R u1 Z205 1)⟩,⟨Z781,Z2259,Z3990,Z781⟩,⟨Z1070,Z2692,(R Z4123 u126 126),Z1070⟩,⟨Z1404,Z3328,Z1404,Z1404⟩⟩,⟨⟨Z330,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3906,Z330⟩,⟨Z830,Z2332,Z4038,Z830⟩,⟨(R u95 Z1166 95),Z2795,(R Z4151 u126 126),(R u95 Z1166 95)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z3493,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩⟩,⟨⟨Z512,(R u98 Z2145 98),(R Z3930 u109 109),Z512⟩,⟨(R u82 Z914 82),Z2488,Z4066,(R u82 Z914 82)⟩,⟨Z1260,Z2990,Z1260,Z1260⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3613,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1791,Z3760,(R (R u65 Z34 65) u66 66)⟩,⟨Z634,Z2233,Z3969,Z634⟩,⟨(R u82 Z1000 82),Z2647,Z4103,(R u82 Z1000 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u61 Z3136 61) 63),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1900 u109 109),Z3861,(R u65 Z233 65)⟩,⟨Z785,Z2266,(R Z3997 u109 109),Z785⟩,⟨(R u18 Z1087 18),Z2700,(R Z4127 u109 109),(R u18 Z1087 18)⟩,⟨Z1429,Z3339,Z1429,Z1429⟩⟩,⟨⟨Z344,(R u40 Z2020 40),Z3912,Z344⟩,⟨(R u18 (R u1 Z840 1) 18),Z2368,Z4042,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1184,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4157 u126 126),Z1184⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3536,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩⟩,⟨⟨Z522,(R u98 Z2157 98),Z3936,Z522⟩,⟨Z924,(R u34 (R u18 Z2551 18) 34),Z4070,Z924⟩,⟨Z1274,(R Z3017 u126 126),Z1274,Z1274⟩,⟨(R u98 Z1735 98),Z3618,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1796,Z3773,(R u65 Z118 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z2242,Z3975,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),Z2673,Z4108,(R u82 Z1012 82)⟩,⟨Z1369,(R u61 Z3183 61),Z1369,Z1369⟩⟩,⟨⟨Z308,(R u98 Z1938 98),Z3881,Z308⟩,⟨Z793,Z2275,Z4009,Z793⟩,⟨(R u82 Z1121 82),(R (R Z2748 u119 119) u125 125),(R Z4131 u109 109),(R u82 Z1121 82)⟩,⟨(R u95 Z1484 95),Z3460,(R u95 Z1484 95),(R u95 Z1484 95)⟩⟩,⟨⟨(R u1 Z411 1),Z2064,Z3918,(R u1 Z411 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2379 u109 109) u126 126),Z4052,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,Z2912,(R Z4167 u126 126),Z1192⟩,⟨(R (R Z1631 u31 31) u64 64),Z3543,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨Z531,(R (R Z2195 u47 47) u59 59),Z3945,Z531⟩,⟨Z953,(R u98 (R u82 Z2583 82) 98),Z4077,Z953⟩,⟨(R u18 Z1290 18),(R (R Z3093 u59 59) u64 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u98 Z1740 98),Z3641,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2576199 ok2576199)
