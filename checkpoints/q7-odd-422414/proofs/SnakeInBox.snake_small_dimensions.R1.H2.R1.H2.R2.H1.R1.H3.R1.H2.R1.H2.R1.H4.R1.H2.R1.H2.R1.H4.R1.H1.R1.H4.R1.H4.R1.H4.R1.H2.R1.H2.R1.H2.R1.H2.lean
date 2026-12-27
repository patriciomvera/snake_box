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
private def s2576199 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 1288047087694594070) (lf 1531963) (lf 1843297)) (node (node (lf 112710479093899) (lf 105563585773596) (lf 112710479093899) (lf 112710479093899)) (lf 1482925) (lf 614467) (lf 7181262891)) (node (node (lf 10403094675) (lf 113261375242286) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 761933) (lf 136904768684216)) (node (node (lf 101715094462601) (lf 15436636262) (lf 101715094462601) (lf 101715094462601)) (lf 3825639475) (lf 1540279456911474758) (lf 3162419))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (lf 35736342749201) (lf 35738222026797) (lf 8929260084949279064226)) (node (node (lf 25840603750407) (lf 102265185058846) (lf 25840603750407) (lf 25840603750407)) (lf 127005338427527) (lf 1876181) (lf 15906726061)) (node (node (lf 117108525703317) (lf 117659958689846) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 113813011087502) (lf 134156258083004)) (node (node (lf 17044376608787) (lf 133054732320846) (lf 17044376608787) (lf 17044376608787)) (lf 12685058197) (lf 66526963769431) (lf 3506497))) (node (node (node (lf 9740205152083657170950) (lf 9664413712) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123705863954585) (lf 12953559197) (lf 128108608413863)) (node (node (lf 113811198697607) (lf 11678277678) (lf 113811198697607) (lf 113811198697607)) (lf 15637749927) (lf 127007486173319) (lf 7718199347)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446953) (lf 1728595) (lf 3211535)) (node (node (lf 837756402579759250) (lf 16107044954) (lf 837756402579759250) (lf 837756402579759250)) (lf 12282290327) (lf 136904298930389) (lf 3539279))) (node (node (node (lf 5033517067) (lf 13087473688) (lf 5033517067) (lf 5033517067)) (lf 319523) (lf 35738222010417) (lf 132506789404873)) (node (node (lf 6493974569610265067656) (lf 15033720928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 129205167055019) (lf 14564270217) (lf 16443662517)) (node (node (lf 118209782145159) (lf 126456722931776) (lf 118209782145159) (lf 118209782145159)) (lf 8855234388183685070992) (lf 7852499029) (lf 3178789)) (node (node (lf 103914654638221) (lf 16242221170) (lf 103914654638221) (lf 103914654638221)) (lf 136901614297269) (lf 12765561280206010400794) (lf 3490145)))) (node (node (node (node (lf 9518817198302440800262) (lf 3482023) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10805829783) (lf 3959840811) (lf 1585320401323098144)) (node (node (lf 918820095555379338) (lf 10469720092) (lf 918820095555379338) (lf 918820095555379338)) (lf 1368103) (lf 1663171) (lf 129207851638955)) (node (node (lf 12013723795) (lf 11677769774) (lf 12013723795) (lf 12013723795)) (lf 15906349229) (lf 15906480331) (lf 942139)) (node (node (lf 101715094446217) (lf 16107724912) (lf 101715094446217) (lf 101715094446217)) (lf 4094107701) (lf 119311441748167) (lf 3359031))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (lf 35736342732825) (lf 11658630518499585720364) (lf 958565)) (node (node (lf 81605370651179753903570950) (lf 113260301500446) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8486285992611741450374) (lf 56630687948871) (lf 1974385)) (node (node (lf 1237015) (lf 15369420854) (lf 1237015) (lf 1237015)) (lf 11745419407) (lf 6510207053) (lf 3227907)) (node (node (lf 50031738724379) (lf 14362124374) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 66526963769429) (lf 3227973))) (node (node (node (lf 110511187370119) (lf 128652524994576) (lf 110511187370119) (lf 110511187370119)) (lf 123705863938201) (lf 1581243) (lf 127008761233574)) (node (node (lf 7600842271574581174406) (lf 12483584058) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12416524425) (lf 8486466154191170060422) (lf 133605898215603)) (node (node (lf 100615582834835) (lf 128655343566906) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 133605092925651) (lf 3375385)) (node (node (lf 1286173) (lf 15369764960) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 123709622395033) (lf 3359063))) (node (node (node (lf 13624254603) (lf 123155503644696) (lf 13624254603) (lf 13624254603)) (lf 1368227) (lf 1441187618644951072) (lf 128108608430249)) (node (node (lf 792721505079378056) (lf 15704809578) (lf 792721505079378056) (lf 792721505079378056)) (lf 8633859947400709554314) (lf 50033081294923) (lf 2039929)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 32439284424723) (lf 14832804051) (lf 3309861)) (node (node (lf 121506572181645) (lf 131956831289446) (lf 121506572181645) (lf 121506572181645)) (lf 136901614297241) (lf 53332555816989) (lf 3228003)))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 1597575) (lf 1597575)) (lf 1318945) (lf 12685107371) (lf 123709823844512)) (node (node (lf 25839664226315) (lf 128653330300956) (lf 25839664226315) (lf 25839664226315)) (lf 56628003266567) (lf 11953940565911115726914) (lf 1062978719843958954)) (node (node (lf 14161436819) (lf 131953073193006) (lf 14161436819) (lf 14161436819)) (lf 26941189316623) (lf 15906480269) (lf 16443613405)) (node (node (lf 119309428007049) (lf 16644595832) (lf 119309428007049) (lf 119309428007049)) (lf 7852171285) (lf 118761685926086) (lf 3522871))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (lf 53330676293661) (lf 12685107381) (lf 2007269)) (node (node (lf 87420906365063) (lf 10604027934) (lf 87420906365063) (lf 87420906365063)) (lf 3288670247) (lf 118211393167559) (lf 16175169768)) (node (node (lf 47830836387863) (lf 133053121708086) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688749) (lf 5302198289) (lf 3326211)) (node (node (lf 50029859659787) (lf 131955757547606) (lf 50029859659787) (lf 50029859659787)) (lf 1396146674501730326) (lf 136903762043093) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 106113677861009) (lf 1532087) (lf 62129454243881)) (node (node (lf 82208726765350394861289480) (lf 1597475) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1400875) (lf 729161) (lf 133605831098546)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 963886882651390098) (lf 3244315)) (node (node (lf 85837127663781805736280076) (lf 133055940280416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524279136297) (lf 8265118743802991411352) (lf 3539287))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 434221) (lf 12953526449) (lf 136904835670185)) (node (node (lf 3422724115) (lf 16241680498) (lf 3422724115) (lf 3422724115)) (lf 3288703019) (lf 129206509478091) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210772) (lf 14362894422) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 102816485367955) (lf 16443449557) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 133056611369066) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288604825) (lf 15101305045) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (lf 53328528793629) (lf 12550824107) (lf 1859683)) (node (node (lf 43433863553039) (lf 10603487262) (lf 43433863553039) (lf 43433863553039)) (lf 100616656707719) (lf 1745097) (lf 16175177963)) (node (node (lf 10182981059645553156114) (lf 105565330604086) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1360113478899384334) (lf 5302181903) (lf 16376496348)) (node (node (lf 7969822186296669536392) (lf 15369617486) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154611) (lf 118211594469526) (lf 3375425))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 53330676293649) (lf 106115557138589) (lf 1612345848116297766)) (node (node (lf 113811198713999) (lf 131951999451166) (lf 113811198713999) (lf 113811198713999)) (lf 7046897705) (lf 118210990497927) (lf 132506990739632)) (node (node (lf 47830836371475) (lf 13087752250) (lf 47830836371475) (lf 47830836371475)) (lf 62126769446959) (lf 7584096333) (lf 3514795)) (node (node (lf 87421711769739) (lf 827482) (lf 87421711769739) (lf 87421711769739)) (lf 101717107957911) (lf 123709622509721) (lf 3359055))) (node (node (node (lf 2885787659) (lf 100065759117336) (lf 2885787659) (lf 2885787659)) (lf 7084274890716363292816) (lf 1499295) (lf 108807456308923179341512744)) (node (node (lf 88520417992841) (lf 14362632278) (lf 88520417992841) (lf 88520417992841)) (lf 90068884532266470469812234) (lf 14564270279) (lf 16712114419)) (node (node (lf 118208171532435) (lf 12885639232) (lf 118208171532435) (lf 118208171532435)) (lf 132503030800529) (lf 7852433491) (lf 3440927)) (node (node (lf 121506572230805) (lf 15705350250) (lf 121506572230805) (lf 121506572230805)) (lf 35737953443865) (lf 6241869851) (lf 3244381))) (node (node (node (lf 15944059559947) (lf 10940022812) (lf 15944059559947) (lf 15944059559947)) (lf 1482915) (lf 106115557105825) (lf 9150666052578913616040)) (node (node (lf 5570224147) (lf 102266258800686) (lf 5570224147) (lf 5570224147)) (lf 3288702989) (lf 927853687049044106) (lf 136905641107641)) (node (node (lf 101715094462613) (lf 15033983072) (lf 101715094462613) (lf 101715094462613)) (lf 133603213598867) (lf 16443416725) (lf 3440943)) (node (node (lf 8117414157133615890572) (lf 136355683172466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150449853405433594024) (lf 15101304989) (lf 3211625))))) (node (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (lf 1288047087694594062) (lf 4094124083) (lf 6510321753)) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 1876141) (lf 680003) (lf 130307900334283)) (node (node (lf 12013707411) (lf 117659421818926) (lf 12013707411) (lf 12013707411)) (lf 12685025453) (lf 893005) (lf 1121530463204868280)) (node (node (lf 119307280507017) (lf 15704342595) (lf 119307280507017) (lf 119307280507017)) (lf 4094074931) (lf 1540279456911474710) (lf 3277107))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 53328528793617) (lf 35738222026781) (lf 8929278099347788546210)) (node (node (lf 43432789794823) (lf 105563719991326) (lf 43432789794823) (lf 43432789794823)) (lf 127005875298439) (lf 1026937276964864194) (lf 16175177933)) (node (node (lf 954862087250813074) (lf 12214550582) (lf 954862087250813074) (lf 954862087250813074)) (lf 11879702671) (lf 13893189774) (lf 3162371)) (node (node (lf 17044376608779) (lf 136353267253326) (lf 17044376608779) (lf 17044376608779)) (lf 16443220149) (lf 53332287348761) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 123154966773776) (lf 84122371432583) (lf 84122371432583)) (lf 123705863954577) (lf 12685058205) (lf 127558852821190)) (node (node (lf 113811198828687) (lf 12214255651) (lf 113811198828687) (lf 113811198828687)) (lf 12416589993) (lf 127008023044231) (lf 134706483716307)) (node (node (lf 47832446984199) (lf 12483076154) (lf 47832446984199) (lf 47832446984199)) (lf 62126769446929) (lf 50033618231379) (lf 3457297)) (node (node (lf 837756402579759242) (lf 16241279066) (lf 837756402579759242) (lf 837756402579759242)) (lf 828762948696850582) (lf 123709622493337) (lf 3244369))) (node (node (node (lf 9597722763) (lf 113259898847256) (lf 9597722763) (lf 9597722763)) (lf 352291) (lf 1441187618913452080) (lf 132506789404841)) (node (node (lf 720655664502898824) (lf 1876131) (lf 720655664502898824) (lf 720655664502898824)) (lf 129204361715851) (lf 15638012041) (lf 16712114389)) (node (node (lf 6715326495144419672198) (lf 128655746220096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855301943827497320592) (lf 6241820693) (lf 3195173)) (node (node (lf 121506840682637) (lf 16643981413) (lf 121506840682637) (lf 121506840682637)) (lf 136902151184567) (lf 1810525) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (lf 10805829775) (lf 3959840795) (lf 123709890961569)) (node (node (lf 918828891648401546) (lf 123155772080156) (lf 918828891648401546) (lf 918828891648401546)) (lf 30239724216359) (lf 1728707) (lf 129758144512202)) (node (node (lf 14161207443) (lf 15369355310) (lf 14161207443) (lf 14161207443)) (lf 15906218125) (lf 13758980237) (lf 876635)) (node (node (lf 119307280490633) (lf 16241279043) (lf 119307280490633) (lf 119307280490633)) (lf 3825639445) (lf 119311441748119) (lf 3424567))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (lf 53328528777241) (lf 11658617006051033448476) (lf 1876195)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (lf 8486322021408760414342) (lf 98530627489893313900199942) (lf 7584161841)) (node (node (lf 17044108140563) (lf 126456051843126) (lf 17044108140563) (lf 17044108140563)) (lf 792729753094504590) (lf 7583948877) (lf 3260675)) (node (node (lf 32437673615379) (lf 15369683030) (lf 32437673615379) (lf 32437673615379)) (lf 31339772698647) (lf 66526963769417) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 106113677893777) (lf 1581239) (lf 1908841)) (node (node (lf 7600842271574514024582) (lf 12885426211) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15637881001) (lf 1646665) (lf 134156727894226)) (node (node (lf 118207768879251) (lf 131953878499386) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 118211795902611) (lf 3424537)) (node (node (lf 51131384569877) (lf 126458870415456) (lf 51131384569877) (lf 51131384569877)) (lf 35737953558569) (lf 136904298930329) (lf 3424599))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 1400995) (lf 12953559225) (lf 136905372803273)) (node (node (lf 792721505079361672) (lf 16107044899) (lf 792721505079361672) (lf 792721505079361672)) (lf 8633913990596238000266) (lf 58829979639883) (lf 1693419988130267224)) (node (node (lf 48929945346069) (lf 13825065027) (lf 48929945346069) (lf 48929945346069)) (lf 63225610002451) (lf 16443416787) (lf 3326245)) (node (node (lf 121508719730837) (lf 133056342933606) (lf 121508719730837) (lf 121508719730837)) (lf 106115288703129) (lf 51133398229021) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (lf 18144022470681) (lf 12685107355) (lf 15101296800)) (node (node (lf 25839664226311) (lf 131951865233436) (lf 25839664226311) (lf 25839664226311)) (lf 88858040197222780681601030) (lf 1646787) (lf 129207784521898)) (node (node (lf 7748434236364146507923) (lf 133052584837166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 25841409253391) (lf 1062970472097464460) (lf 16443613373)) (node (node (lf 6789122479188201341064) (lf 117661569302606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622771) (lf 972895731106496662) (lf 3244349))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 35736342700049) (lf 103916399599773) (lf 1892455)) (node (node (lf 96216999387271) (lf 15369224222) (lf 96216999387271) (lf 96216999387271)) (lf 3825541159) (lf 127007486189767) (lf 132506990739632)) (node (node (lf 47830433718279) (lf 136351656640566) (lf 47830433718279) (lf 47830433718279)) (lf 35737416622121) (lf 7584096335) (lf 3350935)) (node (node (lf 50031738740763) (lf 133055269191766) (lf 50031738740763) (lf 50031738740763)) (lf 1396146124410372118) (lf 119311441764505) (lf 3293511))) (node (node (node (lf 900812294115631238) (lf 86871619387416) (lf 900812294115631238) (lf 900812294115631238)) (lf 123705863905425) (lf 1532079) (lf 66527500755017)) (node (node (lf 79724190736521) (lf 1597603) (lf 79724190736521) (lf 79724190736521)) (lf 32438747504683) (lf 860233) (lf 2007157)) (node (node (lf 100615582834823) (lf 13087801408) (lf 100615582834823) (lf 100615582834823)) (lf 132503030833297) (lf 1089987672217763986) (lf 3391773)) (node (node (lf 121506840682651) (lf 136354475212896) (lf 121506840682651) (lf 121506840682651)) (lf 66524279136281) (lf 9150562459341049888920) (lf 3359067))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 10773348927599370633250) (lf 12953460897) (lf 9150666052579048063144)) (node (node (lf 5570207763) (lf 16643981347) (lf 5570207763) (lf 5570207763)) (lf 4094009387) (lf 113813212455051) (lf 13872496542763149099064)) (node (node (lf 84628054252200188107210760) (lf 737347) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133603213615283) (lf 14564368533) (lf 3244331)) (node (node (lf 8117414157133615939732) (lf 136355146301546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 123709890928797) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 18144022437905) (lf 846779546229620890) (lf 106994141370980030466244642)) (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (lf 127005875314855) (lf 1876169) (lf 132507057873101)) (node (node (lf 86321931657363) (lf 12214362166) (lf 86321931657363) (lf 86321931657363)) (lf 1360112928808026126) (lf 1504245711217672206) (lf 16376496316)) (node (node (lf 7969822190145161576584) (lf 126457662455886) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685090997) (lf 1777753) (lf 3408193))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 88521357631633) (lf 12953559221) (lf 1612345848116068390)) (node (node (lf 113810124955787) (lf 133051511095326) (lf 113810124955787) (lf 113810124955787)) (lf 11879653543) (lf 127007083520135) (lf 1990771)) (node (node (lf 47832446984211) (lf 113262180548666) (lf 47832446984211) (lf 47832446984211)) (lf 62125695688721) (lf 7584096329) (lf 3547567)) (node (node (lf 102814874558611) (lf 1876058) (lf 102814874558611) (lf 102814874558611)) (lf 12416639143) (lf 136903762043081) (lf 3440975))) (node (node (node (lf 1812062219) (lf 102264782405656) (lf 1812062219) (lf 1812062219)) (lf 8265006124671624773784) (lf 1433759) (lf 108807751456828358694338600)) (node (node (lf 97316511015049) (lf 737315) (lf 97316511015049) (lf 97316511015049)) (lf 102815948431499) (lf 15638012103) (lf 136905641320661)) (node (node (lf 118209782145171) (lf 123158187999296) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607889) (lf 5704933397) (lf 3473695)) (node (node (lf 103914386186381) (lf 16107044965) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023593) (lf 6107586635) (lf 3318163))) (node (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (lf 1417385) (lf 869298094524989600) (lf 1925227)) (node (node (lf 3422773267) (lf 105564793733166) (lf 3422773267) (lf 3422773267)) (lf 7315365933) (lf 8634004080183119200394) (lf 136905574121688)) (node (node (lf 119307280507029) (lf 827459) (lf 119307280507029) (lf 119307280507029)) (lf 6863008549520194945170) (lf 9003002018649834406036) (lf 3457327)) (node (lf 1302559) (lf 9150449853405433594008) (lf 14832803997) (lf 3228009))))) (node (node (node (node (node (lf 548875) (lf 3441009) (lf 548875) (lf 548875)) (lf 1288047087694561294) (lf 4094124075) (lf 6510321697)) (node (node (lf 112710479126669) (lf 113260167282716) (lf 112710479126669) (lf 112710479126669)) (lf 1876149) (lf 811075) (lf 130307900334251)) (node (node (lf 14161191059) (lf 11677679662) (lf 14161191059) (lf 14161191059)) (lf 11879686285) (lf 630797) (lf 942187)) (node (node (lf 101715631349909) (lf 15705071722) (lf 101715631349909) (lf 101715631349909)) (lf 3557187605) (lf 1540279456911376406) (lf 3309875))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (lf 53330676293663) (lf 35738221977629) (lf 827491)) (node (node (lf 43433863536647) (lf 10603749406) (lf 43433863536647) (lf 43433863536647)) (lf 6715398561535624495238) (lf 1630279) (lf 16175177901)) (node (node (lf 954862087519248530) (lf 123157516910646) (lf 954862087519248530) (lf 954862087519248530)) (lf 11745452199) (lf 13893157006) (lf 3187075)) (node (node (lf 32437673631771) (lf 14362034262) (lf 32437673631771) (lf 32437673631771)) (lf 16443154581) (lf 66526426882121) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 15369109520) (lf 92918464454791) (lf 92918464454791)) (lf 88521223381137) (lf 12684992669) (lf 127558852821158)) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879653513) (lf 7896134315035445444742) (lf 134706483716275)) (node (node (lf 84023517546404981246148614) (lf 15369453626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030849709) (lf 50033618214931) (lf 3293461)) (node (node (lf 837755303000948874) (lf 16643981402) (lf 837755303000948874) (lf 837755303000948874)) (lf 1515577) (lf 136903762026649) (lf 3293523))) (node (node (node (lf 10403029131) (lf 117657945423896) (lf 10403029131) (lf 10403029131)) (lf 417827) (lf 1441187618913452064) (lf 136904835915977)) (node (node (lf 792713258540826760) (lf 15436374118) (lf 792713258540826760) (lf 792713258540826760)) (lf 129205167022219) (lf 1044953874296258696) (lf 16712114357)) (node (node (lf 7896026202252887867526) (lf 131954281152576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8855301943827497287824) (lf 7852433429) (lf 3227941)) (node (node (lf 121508719763613) (lf 16644874360) (lf 121508719763613) (lf 121508719763613)) (lf 101717107875993) (lf 53332555817045) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (lf 10671546511) (lf 3959775259) (lf 15101296856)) (node (node (lf 918828892453707914) (lf 15369207836) (lf 918828892453707914) (lf 918828892453707914)) (lf 56628540153895) (lf 1859779) (lf 129758144512170)) (node (node (lf 12013756563) (lf 126455514972206) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488486540) (lf 15906611405) (lf 876603)) (node (node (lf 119309428007061) (lf 16241942642) (lf 119309428007061) (lf 119309428007061)) (lf 7852204085) (lf 119311441649815) (lf 3473719))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (lf 35736342732817) (lf 12953559227) (lf 1908965)) (node (node (lf 96216999387275) (lf 10603937822) (lf 96216999387275) (lf 96216999387275)) (lf 8486322024707295297670) (lf 98531217785703672605851654) (lf 1657386792527921200)) (node (node (lf 17044108140551) (lf 128655075131446) (lf 17044108140551) (lf 17044108140551)) (lf 1450033) (lf 6510207049) (lf 3285391)) (node (node (lf 50029859659795) (lf 126458199326806) (lf 50029859659795) (lf 50029859659795)) (lf 1396146674501828646) (lf 66526963769369) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 133050571571216) (lf 110511187435657) (lf 110511187435657)) (lf 123705863938193) (lf 1581231) (lf 66528037642343)) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (lf 15637749897) (lf 598087) (lf 134156727894194)) (node (node (lf 87421443301511) (lf 133053390143546) (lf 87421443301511) (lf 87421443301511)) (lf 132503030849681) (lf 133604958691475) (lf 3490073)) (node (node (lf 85837127537679366701088780) (lf 128657893703776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35737953558553) (lf 136903761928345) (lf 3473751))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 1466531) (lf 12953559217) (lf 136905372803241)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (lf 8633913991695749628042) (lf 50033081278475) (lf 1693419988130267192)) (node (node (lf 48930482233367) (lf 13826023502) (lf 48930482233367) (lf 48930482233367)) (lf 92487031319405306755432466) (lf 14295916693) (lf 3211559)) (node (node (lf 121508719730829) (lf 136354877866086) (lf 121508719730829) (lf 121508719730829)) (lf 136902151184565) (lf 53332555767837) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (lf 18144022470673) (lf 103916399648939) (lf 15101264032)) (node (node (lf 25840603766799) (lf 133051376877596) (lf 25840603766799) (lf 25840603766799)) (lf 88859811084653856798556166) (lf 1679555) (lf 1941613)) (node (node (lf 29139004497941) (lf 136351119769646) (lf 29139004497941) (lf 29139004497941)) (lf 1360113478899417126) (lf 1695823) (lf 16443482301)) (node (node (lf 7969714099905612644488) (lf 13825163342) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058227) (lf 118761685926038) (lf 3277117))) (node (node (node (lf 13355835527) (lf 102264245534736) (lf 13355835527) (lf 13355835527)) (lf 53328528744465) (lf 12685107373) (lf 57731273252903)) (node (node (lf 113809185431687) (lf 126454441230366) (lf 113809185431687) (lf 113809185431687)) (lf 3825606697) (lf 113812943986823) (lf 16175169712)) (node (node (lf 47832447000599) (lf 105565599039546) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688745) (lf 6510206993) (lf 3449251)) (node (node (lf 85232590957988797898440714) (lf 136353804124246) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12416639155) (lf 123709622509769) (lf 3342663))) (node (node (node (lf 900812294652502150) (lf 10939990040) (lf 900812294652502150) (lf 900812294652502150)) (lf 123708011454617) (lf 1532063) (lf 66528037642313)) (node (node (lf 88520417992845) (lf 13825761358) (lf 88520417992845) (lf 88520417992845)) (lf 32438747488267) (lf 598025) (lf 66528306159701)) (node (node (lf 118207768879239) (lf 113262583201856) (lf 118207768879239) (lf 118207768879239)) (lf 106114751733905) (lf 1744981) (lf 3359007)) (node (node (lf 86322065875085) (lf 15436914790) (lf 86322065875085) (lf 86322065875085)) (lf 35737953542169) (lf 9150593986187708924056) (lf 3391835))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 1384611) (lf 106115557171377) (lf 8855486620552901755048)) (node (node (lf 1812127763) (lf 16644333688) (lf 1812127763) (lf 1812127763)) (lf 7315234859) (lf 129206375243915) (lf 136905641238745)) (node (node (lf 88520954929301) (lf 1597530) (lf 88520954929301) (lf 88520954929301)) (lf 133603213631667) (lf 16443482325) (lf 3309867)) (node (node (lf 8117414157133615939724) (lf 133057014022256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614182553) (lf 15101305037) (lf 3506535)))) (node (node (node (node (lf 873787397950750854) (lf 3506553) (lf 873787397950750854) (lf 873787397950750854)) (lf 35736342749209) (lf 1548349) (lf 133606435250403)) (node (node (lf 43432789794827) (lf 95668115193886) (lf 43432789794827) (lf 43432789794827)) (lf 127004935774343) (lf 1745101) (lf 132507057873069)) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 113813078204559) (lf 16376365244)) (node (node (lf 7969822190145161560200) (lf 128656685744206) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622741) (lf 53332287348821) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 113259361976336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863954589) (lf 106115557073053) (lf 1612345298024710182)) (node (node (lf 113811198697611) (lf 136350046027806) (lf 113811198697611) (lf 113811198697611)) (lf 12416524455) (lf 127008023109831) (lf 7852679267)) (node (node (lf 30238650327047) (lf 117660227125306) (lf 30238650327047) (lf 30238650327047)) (lf 62126769446957) (lf 7584096273) (lf 3178761)) (node (node (lf 102814874558603) (lf 15435874394) (lf 102814874558603) (lf 102814874558603)) (lf 12282388647) (lf 119311441666201) (lf 3457359))) (node (node (node (lf 2885804043) (lf 105563317338136) (lf 2885804043) (lf 2885804043)) (lf 8265006124671624773776) (lf 864793395251757214) (lf 108807751488355205353373736)) (node (node (lf 97317584773263) (lf 1335386) (lf 97317584773263) (lf 97317584773263)) (lf 129205167038635) (lf 13490512009) (lf 136905641320629)) (node (node (lf 118208171532423) (lf 12885729344) (lf 118208171532423) (lf 118208171532423)) (lf 7084346957107568115856) (lf 7852466261) (lf 3490079)) (node (node (lf 121506572230797) (lf 16108003440) (lf 121506572230797) (lf 121506572230797)) (lf 66524816023577) (lf 6107586587) (lf 3375457))) (node (node (node (lf 112709673787531) (lf 100066027552796) (lf 112709673787531) (lf 112709673787531)) (lf 1482921) (lf 1597507) (lf 7315742819)) (node (node (lf 5570453523) (lf 11677491246) (lf 5570453523) (lf 5570453523)) (lf 11879686315) (lf 1053954476615417994) (lf 136905574121656)) (node (node (lf 101715631349911) (lf 1876163) (lf 101715631349911) (lf 101715631349911)) (lf 8929043885775664726162) (lf 1761367) (lf 3506479)) (node (lf 18144022421519) (lf 9150449853405433495704) (lf 14832738461) (lf 3342697))))) (node (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (lf 1288046537603203086) (lf 4094124059) (lf 6510288929)) (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 1026919682631073954) (lf 1630403) (lf 130307900137643)) (node (node (lf 10403111059) (lf 123156980039726) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 14832738507) (lf 942171)) (node (node (lf 119307817394325) (lf 16107044931) (lf 119307817394325) (lf 119307817394325)) (lf 7852171315) (lf 1540278906820018198) (lf 3326259))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 18143888220177) (lf 35738221912093) (lf 860261)) (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (lf 8486322024707362447522) (lf 56630687899719) (lf 8855504637150434525356)) (node (node (lf 954862087519273109) (lf 12214640694) (lf 954862087519273109) (lf 954862087519273109)) (lf 11745452175) (lf 113813011087502) (lf 3195139)) (node (node (lf 50029859676187) (lf 123159664394326) (lf 50029859676187) (lf 50029859676187)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3178821))) (node (node (node (lf 92919001325703) (lf 126453501706256) (lf 92919001325703) (lf 92919001325703)) (lf 106113677893785) (lf 7084401006900703232156) (lf 127558852591782)) (node (node (lf 7600842271574581174410) (lf 12482723875) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15637815465) (lf 8486430125394151096454) (lf 134706483585203)) (node (node (lf 87421443301523) (lf 126456320278586) (lf 87421443301523) (lf 87421443301523)) (lf 97318524493969) (lf 102158438020455122562727954) (lf 3211543)) (node (node (lf 837756402512576650) (lf 15033213024) (lf 837756402512576650) (lf 837756402512576650)) (lf 35737953558581) (lf 136904298930377) (lf 3342675))) (node (node (node (lf 11476770955) (lf 10201284632) (lf 11476770955) (lf 11476770955)) (lf 811043) (lf 1441187618913386528) (lf 136904835915945)) (node (node (lf 792721505079378060) (lf 15704342563) (lf 792721505079378060) (lf 792721505079378060)) (lf 6862972516324592599178) (lf 1663051) (lf 9150688575524852891828)) (node (node (lf 7896026205551422750854) (lf 133053792796736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466419) (lf 14564368595) (lf 3260709)) (node (node (lf 103914386137229) (lf 128658296356966) (lf 103914386137229) (lf 103914386137229)) (lf 136901614297257) (lf 53332555817037) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (lf 720663361889681550) (lf 12685107379) (lf 123709823844512)) (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 56628540203047) (lf 696393) (lf 129758144315562)) (node (node (lf 14161240211) (lf 128654538260526) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 14832738445) (lf 745531)) (node (node (lf 119309428072601) (lf 16643981379) (lf 119309428072601) (lf 119309428072601)) (lf 7852236853) (lf 118211661586583) (lf 3506487))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (lf 53328528777233) (lf 103916399665309) (lf 1941733)) (node (node (lf 113809185431691) (lf 123155906297886) (lf 113809185431691) (lf 113809185431691)) (lf 1384489) (lf 98531217821732469624815622) (lf 132507057856689)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622125) (lf 7583948873) (lf 3293443)) (node (node (lf 32437673615371) (lf 128657222615126) (lf 32437673615371) (lf 32437673615371)) (lf 1396146674501828630) (lf 123709622509781) (lf 3162439))) (node (node (node (lf 110512261177481) (lf 136349106503696) (lf 110512261177481) (lf 110512261177481)) (lf 123708011454621) (lf 1581215) (lf 62129454243913)) (node (node (lf 2214731791) (lf 548899) (lf 2214731791) (lf 2214731791)) (lf 8560118009301034123400) (lf 7047028807) (lf 134156727763122)) (node (node (lf 100615985504407) (lf 136351925076026) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 133605092909203) (lf 3522841)) (node (node (lf 85837127663781805736280084) (lf 131956428636256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023607) (lf 9150593986187843240136) (lf 3490135))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 1859747) (lf 12953559201) (lf 132506789159081)) (node (node (lf 1812111379) (lf 16241279011) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 99740291233316286277107722) (lf 1693419988130136120)) (node (node (lf 84626873552489231146975240) (lf 14362001475) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 133602945179827) (lf 14832836821) (lf 3326247)) (node (node (lf 6936696433977169445004) (lf 131957099724906) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614280857) (lf 12839352759550854397980) (lf 3359079)))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (lf 35736342749213) (lf 103916399648923) (lf 123709823844512)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 127005338443943) (lf 1679561) (lf 13429720636300764741676)) (node (node (lf 10182981059645284720658) (lf 102266795671606) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1360113478899417102) (lf 5302214727) (lf 15906611389)) (node (node (lf 7969822190145161576596) (lf 123159127523406) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170901) (lf 118761685827734) (lf 3350935))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 53330676293657) (lf 12685107357) (lf 1612345848116297798)) (node (node (lf 113810124972175) (lf 128653464518686) (lf 113810124972175) (lf 113810124972175)) (lf 7046832169) (lf 127008023060679) (lf 16175136944)) (node (node (lf 30238650327059) (lf 12482797626) (lf 30238650327059) (lf 30238650327059)) (lf 35737416622097) (lf 7583948817) (lf 3482023)) (node (node (lf 87421711769747) (lf 15033172058) (lf 87421711769747) (lf 87421711769747)) (lf 101717107957927) (lf 136904298930391) (lf 3342667))) (node (node (node (lf 1138699) (lf 95667712540696) (lf 1138699) (lf 1138699)) (lf 123708011454609) (lf 1499311) (lf 66528037642281)) (node (node (lf 97316511015053) (lf 14362001443) (lf 97316511015053) (lf 97316511015053)) (lf 58827831894059) (lf 7047159881) (lf 13724904574675183108148)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607913) (lf 5973385299) (lf 3408159)) (node (node (lf 103914386186389) (lf 15704342629) (lf 103914386186389) (lf 103914386186389)) (lf 66524816023605) (lf 6241869907) (lf 3539291))) (node (node (node (lf 7453250302387237781643) (lf 86871887822876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417379) (lf 106115557171361) (lf 9150634525732254580904)) (node (node (lf 3422740499) (lf 100067235512366) (lf 3422740499) (lf 3422740499)) (lf 4094042157) (lf 129206509461643) (lf 136905641238713)) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (lf 133602945163411) (lf 14832803989) (lf 3359023)) (node (node (lf 8117414155484147122316) (lf 136355548954736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084382990303170461848) (lf 123709890863261) (lf 3539303)))) (node (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 53328528793625) (lf 35738222026805) (lf 8634112179769926238370)) (node (node (lf 43433863536651) (lf 100066161770526) (lf 43433863536651) (lf 43433863536651)) (lf 127005875364007) (lf 1876173) (lf 15906726093)) (node (node (lf 99516339658901) (lf 113261912113206) (lf 99516339658901) (lf 99516339658901)) (lf 97318524510351) (lf 13893189830) (lf 15839494332)) (node (node (lf 1269787) (lf 131955220676686) (lf 1269787) (lf 1269787)) (lf 16443187381) (lf 66526426882133) (lf 3473729))) (node (node (node (lf 9740205152083120300038) (lf 117657408552976) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 88521357598865) (lf 12953559213) (lf 128108608643271)) (node (node (lf 113810124955783) (lf 11677319203) (lf 113810124955783) (lf 113810124955783)) (lf 11342766217) (lf 118211393151111) (lf 7852679219)) (node (node (lf 47830836371463) (lf 12482986042) (lf 47830836371463) (lf 47830836371463)) (lf 35737416572945) (lf 12396644405983100600336) (lf 3293449)) (node (node (lf 711654513434574986) (lf 15704342618) (lf 711654513434574986) (lf 711654513434574986)) (lf 12282388631) (lf 136903762043033) (lf 3490127))) (node (node (node (lf 2885902347) (lf 10201096216) (lf 2885902347) (lf 2885902347)) (lf 1335331) (lf 1581121) (lf 136905372803303)) (node (node (lf 97316510998665) (lf 15033172003) (lf 97316510998665) (lf 97316510998665)) (lf 129204227498123) (lf 15638143177) (lf 16443662549)) (node (node (lf 118209782210711) (lf 15369502784) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497320616) (lf 5973385237) (lf 3522847)) (node (node (lf 121508719730843) (lf 16241279077) (lf 121508719730843) (lf 121508719730843)) (lf 101717107974297) (lf 6107521051) (lf 3440993))) (node (node (node (lf 95118293049483) (lf 102265050841116) (lf 95118293049483) (lf 95118293049483)) (lf 1876137) (lf 581699) (lf 7315742763)) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 1679437) (lf 136905573990584)) (node (node (lf 119307817394327) (lf 15435874371) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 48934106587159) (lf 3522863)) (node (lf 17044242358287) (lf 9150449853405299277976) (lf 1008927826794610844) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27ee19d834311f5 0x27ec4188339106d 0x274c29989a293f7 0x16424ffc9f713fb) (w 0x25418b4a01894a 0x281641387ee9407 0x1e643aac8270ea9 0x1de2504c201140f)) (q (w 0x28363f88a0b9036 0x274a507c06d0a45 0x21b2508c9cb0c9a 0x28563268a138b5a) (w 0x21c250bc8270f31 0x28664fb89cf0b5a 0x31250dc1b30401 0x2e42914a1d80da))) (q (q (w 0x1e8e39d87a2943f 0x206c3ac4a2188d2 0x284c4e54a238fe2 0x1ce43d04a1393da) (w 0x2062512c75d08d2 0x28a63ce8a279036 0x28b62348a2b8dda 0x201640c881b1009)) (q (w 0x190a517c0310a49 0x16f42514a318c3a 0x28d641387769467 0x28de1028755102d) (w 0x28e640c881b0fbd 0x1f7251dc64d0dd5 0x209c40b4a3d8eaa 0x29060478522947f)))) (q (q (q (w 0x290e39a88190ddd 0x18dc522ca05102d 0x20b2523c64d1476 0x1da2524c8b90a7a) (w 0x292e13987ab0fb6 0x1cdc3f94a4d8922 0x1dde50b8776949f 0x1a2a51fca3f0f11)) (q (w 0x147a528c489091a 0x12f428f4a53894a 0x295e160867894ab 0x149252cc8271005) (w 0x13cc2514a5b80de 0x297e035852294bb 0x128c530c4f10a45 0x1d7e39d875e94c7))) (q (q (w 0x1ffa532c0b50a49 0x1a5e34b8765102a 0x14923ffc28f0629 0xce42344a678066) (w 0x27042f4889294d3 0x1dec404875a94d7 0x29be252852494db 0x29ba538c0b70a49)) (q (w 0x5542cb4a73811e 0x1c2c386893e94eb 0x29e60d9820294ef 0x29ee11282211085) (w 0x29f613683790039 0x29fe4d284bd1379 0xeb23c0c8210f01 0x195c3564a81879e))))) (q (q (q (q (w 0x29643f74335866a 0x296653682028caf 0x2a0e10f812f0409 0x1c6a542c39306f5) (w 0x1ac2543c2ff0602 0x1a643474a898d32 0x2a3640a87a89517 0x1b3a547c5bf0e01)) (q (w 0x1a643454a918db2 0x119c50382049527 0x2a5e2e48614952b 0x2a6622084371269) (w 0x1bea54dc5cb0c29 0x113444e4a9d8cd6 0x236400e4a9f889e 0x16f40ca4aa192e2))) (q (q (w 0xf940c94aa382a2 0x1f863f187e0954b 0x20243de4aa78f42 0x1efe3f187be8f7b) (w 0x1cd43c54aa98efa 0x1f4a555c3b10e6b 0x237400e47d3904e 0x6ec0de88dd92ea)) (q (w 0x233400e4aad927e 0x25e400e48cd92a6 0x232400e48e191c2 0x17d430948c99272) (w 0x18542e485c30946 0x17d42f884a2955f 0x28ce2d98a329563 0x2ace4ba89bb155d)))) (q (q (q (w 0xc643bdc7370ef5 0x111c38d4ab58f3e 0xa0c142862f0c62 0x70c00981c0956f) (w 0x128c471801c8383 0x1e2641387888387 0x1bba471ca3f0761 0x1e243cc4ab99452)) (q (w 0x1e3a55ec3b11577 0x1d741d88abf8e72 0x18bc31887189583 0x1f2e40d87ca9587) (w 0x2b1e2c28ac58eb2 0x205c564c8270f91 0x2b3639a87589597 0x2b3e3ae8abf0765))) (q (q (w 0x72568c7790631 0x1dfa462c91d118a 0xf3c4da473b8e76 0x24ca3bfc9571242) (w 0x2b4e49289210b42 0x1f2256ac7390eb9 0xf3c4e947c9942e 0x1df250bc92512b6)) (q (w 0x1ce63ae83190e72 0x1d9c1b6872d0f05 0x26ac46c82868e5b 0x2b5e3d3849091b3) (w 0x2b6631786310e35 0x1cce13987330ed5 0xe2e248838b1495 0x1b323b5c6d90dfd)))))) (q (q (q (q (q (w 0x119a525c62b0c62 0x122c2cc4adb954e 0xb843474add890e 0x1a5e34b827295bf) (w 0x1a32570c6d90d99 0x2ad42334ae38c3a 0x1ee641387b895cb 0x14923eac8250fa9)) (q (w 0x12c42924ae7897a 0x2bae36c86fa95d3 0x1ad2576c7bd0eb5 0x293c3e64aef8d46) (w 0x1e2e505878a95e3 0xe842bb81eb0249 0x147c03780c48743 0x121c2644a0b8a4a))) (q (q (w 0x2bd6563820495e7 0x29dc4a4870f137d 0x227457a890295ef 0x121c246864895f3) (w 0x2bf6326863a95f7 0x7257fca250409 0x72580c8c111fe 0x81246ac96d11aa)) (q (w 0x1652581c31914da 0xaa2582c5b30a96 0xb0435b42a984d2 0x18c437e4b078576) (w 0x137c35b4b098c5a 0x2c3639b88069617 0x5c039868f0c45 0x240c2d08914961f)))) (q (q (q (w 0xbfc184868e9623 0x2c5626085249627 0xfea58bc64b0d6d 0x11a21fdc3fd04fa) (w 0x12fc29243fd866e 0x12fc06085249633 0x9ec14083f89637 0xa9e15e82a6963b)) (q (w 0x2c7e243848b0b25 0x147a590c53d1081 0x26f2591c4870912 0x2c9e4918b25851e) (w 0x26c2594c2cb09c9 0xe42924b2b8a7a 0x1e2e3c5831a965b 0x1d84597c8210e45))) (q (q (w 0x1bb2598c2730012 0x1b543774b338c96 0x228405b88348dab 0x16b43774b359276) (w 0x2ce619686b4966f 0x2cee18b877708cd 0x1c8e39287230011 0x1bc2392c3d31555)) (q (w 0x21d2555c3b1147e 0x23ea59ec3cd079e 0x1bba59fc8f7079e 0xf4c59b4b4187a6) (w 0x2d0e147863c966f 0x1886137862b0c41 0x1a4a5a2c7370f19 0x11a25a3c06d00de))))) (q (q (q (q (w 0x14f44cf4b49879e 0x2d3632686f09697 0x1e7a5a7c6990d19 0x1cde23488070e6e) (w 0x201e369841d0e39 0x22e25a8c6990e31 0xf3c4514b538a7a 0x2d5e258851e96ab)) (q (w 0x11945accabb075d 0x28cc0a5859296b7 0xe8c38c45938036 0x2d143f94b5d8e3e) (w 0x2d16369871a8fe7 0x1c7a5afc4b30a49 0x19843584b618d2a 0x2d9619686b696c7))) (q (q (w 0x1bba5b3c5750e3d 0x30c5804b698da6 0x10b438e4b6b817e 0x137426d82ce96db) (w 0x244419b884a96df 0x2dce187833916e3 0x25525b8c9fb16e1 0x2b244014b758a3e)) (q (w 0x2de61e9896896ef 0x165425885af0945 0x12c42cb4b7b8b32 0x18325bfc5b516fb) (w 0x2e0625185670ad2 0x1fc25c1cb7f16f6 0x12f429347f19036 0x238e47186ec970b)))) (q (q (q (w 0x2e1e01b803b0b31 0x148a5c4c56f0945 0x14dc41b40c38186 0x2e3626c85949717) (w 0x19da5c5cb8b12c9 0x2e3e35886b5058e 0x128a5c8c5710945 0x111a5c9c5af0b6a)) (q (w 0x12fc2cc4b958606 0x2e6611e8612972f 0x128a5cdc5c70945 0x9ec1ff4b9d89b2) (w 0x2e7e347896287ff 0x128a5d0ca450c71 0x169c3774ba38ad2 0xd9413d8362974b))) (q (q (w 0xd965c9860c86c7 0xec25d3c7891005 0xfda5d4c63b0fe6 0xb2c33a4bab8726) (w 0x14825d6c6fb0dfe 0x121c28f4baf8062 0x218442a801c9763 0x2ece39a83ae90ab)) (q (w 0x12440048b2f0f4d 0x1fc21e81ee8f4f 0x9d613a801c965f 0x18525dac6190d99) (w 0x2ede24b849d0ba6 0x215a5dcc5710e31 0x187a5ddc8f7079a 0x13c251461f8c56))))))) (q (q (q (q (q (q (w 0x2b6c304404f84fe 0x2ef629b891095b7 0x1b2a53aca3314e9 0x168c3044bbf8aea) (w 0x19c42dd86fa9783 0x15a425185511787 0x1bec16586fe978b 0x2e365c68598978f)) (q (w 0x20ca5e4cabb08d1 0x1cb41394bcb812a 0x2f361c386bf0e5b 0x1c6a5e7c50f01c9) (w 0x2b142c14bd18822 0x28f43044bd38402 0x8025eac201147b 0xdd43684bd78262))) (q (q (w 0x2f6e12b861297b3 0x8125eec61d0d95 0xa1a5efc3af159a 0x2f1c38c839b0612) (w 0x2ae42324be18dfe 0x192c36986ea97c7 0x2f9e32f86b697cb 0x14fc2488a8d0f85)) (q (w 0x15142a187a68a7f 0x17242e184a28f87 0x1bc41968b16951b 0x2e6a58bc3dd08d2) (w 0x6941004b9b8b82 0x20a410a885097d3 0x39c015805497d7 0x12f42cc405581d6)))) (q (q (q (w 0x14940198a0a97db 0x297e0398a5e97df 0x2fc6278869f0d15 0x1b325f9c53d1061) (w 0x14cc4834bf586ea 0x2afe55f87ce97ef 0x804566cacd075d 0x2fee34e828697f3)) (q (w 0x1bfc5e38bad0726 0x2ffe34c891097fb 0x30062c18ac50409 0x802601c5331221) (w 0x30160a08ac7958e 0x1fd431b864d17fd 0xa6c3318644980f 0x302e15d82a89813))) (q (q (w 0x21ea606c70f11f1 0x30462f48c0f886e 0x1242609c5e30e3a 0x10c0c947ad8f5a) (w 0x305e3068906982b 0x23ea60cc4511819 0x2ec2914c1b87ba 0x1b3c1ba8c0c983b)) (q (w 0x2f1c5fd8bac983f 0x308654286fe97f7 0x424610837317f5 0x1b6c2d886cf0b2a) (w 0x18dc52286f097f7 0x308648689110c9a 0x3082611ca9f11f5 0x16642528c258d32))))) (q (q (q (q (w 0x2ec2934c2787a6 0x4242c6801d02c6 0x166c2d98857184e 0x1b3c47b88ff1182) (w 0x149e36f86cb0c32 0x1a646108449167d 0x309e2c884a5181a 0x181c291808f0409)) (q (w 0x243460387e30eba 0x16b442b8151113a 0x16542528129184e 0x1b2c30c85270b22) (w 0x242c5fd89150dbe 0x149e4828c191182 0x2f7a3aec255155d 0x84412a808f167e))) (q (q (w 0x22740b186150a46 0x7460e812911ee 0x241c5c98b7b0212 0x1b7c36783670a4e) (w 0x230460c8bfb122a 0x241424e88ff1216 0x149c264851e8a4f 0x14cc5ff452791fe)) (q (w 0x16445c9890717f7 0x306624e88ff1216 0x2fec48385c117f9 0x242c46086db0d9e) (w 0x1f3e3f187ce97fb 0x301e0a08585180e 0x309260ec2e514f9 0x18646038a9f167e)))) (q (q (q (w 0x12a447b86df0d96 0x307a603c90d1202 0x2ff448a8c070dbe 0x23fc2638c191206) (w 0x301e48285271202 0x20c460fc2530c29 0x215c5ff859b0a6e 0x241c48a8c070b4e)) (q (w 0x30644818bfd17f6 0x149c48088ff098e 0x2fee36f86ca8a4f 0x115444e4bfd8d06) (w 0x149e5fe852697ff 0x1e42603c5331201 0xe42ca47918f4a 0xd428f4c198b22))) (q (q (w 0x12fc5d74c258a46 0x2fdc4804b97972e 0x24446128c06975f 0x149e29389070d32) (w 0x1c74613c40f1819 0x149c47f890b1562 0x2ff448286df0d9e 0x2ff64858bac8a4f)) (q (w 0xeca614c59b0c19 0x18745fd4c2b8f22 0x1642293c527185b 0x2272617cc19098e) (w 0x1322618c831016e 0x2fca264c51f184a 0x30945f9c01d015e 0x30ce47f88c10a46)))))) (q (q (q (q (q (w 0x128a61ac44b11f5 0x23fc2938c378d3e 0x307417345279216 0x16dc5d64c3980da) (w 0x30f62db860c9877 0x2fca61fcb3f0dd9 0x148c61284c90a9e 0x301c29388ff1182)) (q (w 0x2fce34c8911120e 0x149c2b5856717f9 0x30841c686d697fb 0x2044252861b148e) (w 0x2d43ed85250fd6 0x14e424888310f56 0x22fc47e853b0a7a 0x74488890d1212))) (q (q (w 0x2c44299890109ee 0x23044888bfd122a 0x15342aa867b0d76 0x23fc28484a30a92) (w 0x2fcc34c85271216 0x5041004bf3920e 0x310629b883097fb 0x23fc5c04c4384a6)) (q (w 0x311634f8b819216 0x20425f9c52717e6 0x124436b87ab0fb6 0x31263268636988f) (w 0x199c32282bd0e01 0x313617386929897 0x1912627c3b50d99 0x1c72628c6670536)))) (q (q (q (w 0x128c2b3856917c2 0x23fc293869f0db2 0x12425f0c8c11216 0x242c61b47a98f52) (w 0x13dc2624c5391fe 0x190c322803b003a 0x9ec18086790d26 0xdbc26082a498ab)) (q (w 0x19e414386430c8a 0x30ce619891098af 0x190c322803b0989 0xa74260864898b3) (w 0x315c61984f7003a 0x15ac3668911180e 0x314c2a6854918aa 0x2fcc30e8be10a4e))) (q (q (w 0x2f86460890b11fe 0x1922619cc390a45 0x149a52bc64314ae 0x2f865f08907188a) (w 0x1a4a61cc65f0df5 0x187400e84f71866 0x130453386489867 0x3132533c61d1866)) (q (w 0xa943244c3389f2 0xdcc619800b098a 0x3164331828706de 0x23045334c338c3a) (w 0x1b34619869d11fe 0x128c2a685490ad6 0x23045f0869d0d36 0x187429388ff1216))))) (q (q (q (q (w 0x95442b452797e6 0x299e47b8b3f07a6 0x1a3a5f0c6d90e31 0x30ce2788bf3941e) (w 0x1b645e88a8705cd 0x13c434788c11866 0x88c11c8c229867 0x30ce2938c32988b)) (q (w 0x128c6198c071221 0x30ea619c90b11fe 0x242c61989070db2 0x30ee27884c89867) (w 0x20c2626cc0711fe 0x30ec2514c53988a 0x315e22a88f898ab 0x141c2fa84c9175d))) (q (q (w 0xb0433a4baf97c2 0x3136626891098b7 0x242c47f8baf0945 0x2ebe29389111866) (w 0x30ce2c2813110ad 0x124262eca530c6d 0x112461f44918f56 0x307436784510da6)) (q (w 0x209c40b8c0d11fe 0x1a2c30c8c5d0fde 0x149c2788b970d1e 0x245448588ff0946) (w 0x24543268907180e 0x1eae4868911175e 0x148c208806305cd 0x13c43478b130a26)))) (q (q (q (w 0xf7411484648fdf 0x10dc216887b11f6 0x206c3ce870f11f2 0x16e437588571032) (w 0x10743f78c2f0b36 0x2ac438c871f0da6 0x128c29388c10f56 0x2454326890b11fe)) (q (w 0x1eae4868911175e 0x186436884150d19 0x1c3c47c8c29148e 0x1c6438f84a90da6) (w 0x241c62a8ab11202 0x24143d58903189a 0x23fc251890d0a4e 0x24445d789151216))) (q (q (w 0x87c11b8c228f57 0x89411c8c308fdf 0x1ac433682869033 0x1c6c28383951626) (w 0x2e3c36c8be10d9e 0x23fc25185271182 0x23e23d5c7ab1216 0x209e0d981a7181e)) (q (w 0x23da5cbc2fd0d69 0x1c6a5d7c8f908a2 0x2e5c3474c07984e 0x303e3258636972f) (w 0x1eaa611c141075d 0x4842bd47ab8dbe 0x1b3c2938c06984f 0x13e23d5c9050f56)))))))) (q (q (q (q (q (q (q (w 0x301e346868b00ea 0x30c64868c491221 0x1c625f9c4f717e5 0x313636f8c3f8be2) (w 0x185262ac14111ed 0x1aca62ec6130ade 0x2ac438c4c5f8c96 0x105417f82e698c3)) (q (w 0x319625e859098c7 0x1c7a616cc2d0f55 0x242c61684a30a0e 0x1a2c03a8c6311fe) (w 0x1eac571861d0da2 0x1ac23d5c8c10a4e 0x25c10148c18cbe 0x319e1e68468985b))) (q (q (w 0x1eaa634c3e30dfd 0x12343104b819702 0x187e137861e8c43 0xab2152c2690549) (w 0x122c2a842ad84d2 0x1b9e31886e68aa3 0x1312311c26f0c45 0x9b41be44c5890e)) (q (w 0x154e245855286fb 0xbaa173c26b05cd 0x9ac17442eb84d6 0x13e624484f885d3) (w 0x131a155c2690555 0x9b41bd44c7890e 0xbb613582ec86f7 0x1a9a27ec48909f9)))) (q (q (q (w 0x122427d46a78c5e 0x19ce316867289f7 0x19e233ac62d0ce9 0x18b433b46798c5a) (w 0x2a161368a848cef 0x2daa5b8c45f16e1 0x9a41534b6b8176 0x318e1368c62854f)) (q (w 0x1b5a32cc6270cb1 0x11fc25746d78c52 0x13be24084ee895f 0x196a16cc26305b1) (w 0x189c32e465b8c4e 0xdb6132836c8cbb 0x151a149c2610525 0x98414a45478906))) (q (q (w 0x12b623f84ac852b 0x186a255c47f0955 0x52c582461b84ce 0x2f363148bcc960b) (w 0x2dea587c26f161d 0x120c3e14b7b95ba 0x2e0e56e8b828f87 0x225e2c27f1789)) (q (w 0x1cc4004472f8e5e 0x1c9e39380088e63 0x22394c7290011 0x1d8413940098e56) (w 0x1d863b182728e57 0x9ca3b1c76504e5 0x1da413947658ece 0x1d4e412875284e7))))) (q (q (q (q (w 0x1d0a3a5c81b0e95 0x1f8c3a647439012 0x1d3e3d2874e8e9b 0x1eba3b3c8210fcd) (w 0x20843b847699042 0x1c9e41187268ee3 0x1fa23b0c8230ec1 0x20543fd47a5902a)) (q (w 0x1ca640a87288f5f 0x1ea23b1c8150ec5 0x200400447a9902a 0x1d9640087648013) (w 0x1d1239fc7db0e7d 0x1f6c3d947458fb6 0x1f163ed87c48f67 0x1242397c7db0e5d))) (q (q (w 0x1e5c3b744918fb6 0x1e1e3cb87868edf 0x72398c7970e61 0x9e400e426984d2) (w 0x9be137801c84f3 0x7212fc25f0039 0x9b400e426b84d6 0x9de13b801c84db)) (q (w 0x723cbc89b0039 0x23c400e47db91ca 0x1f9e476801c8fc7 0x723f4c8790039) (w 0x23a400e47fb91ea 0x76417801c9003 0xa1a007c00f050d 0x641434015802a)))) (q (q (q (w 0xa1e46982868033 0x186e31284850c35 0x188a404c48d0c3d 0x123413746238c56) (w 0x97e468825e84df 0x1e5a143c97d050d 0x26043ed4797914e 0x1f8e4c687e28fb7)) (q (w 0x1fa23f3c9890fcd 0x26443fd47e99106 0x20064c288008ff7 0x2f3200ec83b0039) (w 0x1c4587481584ca 0x206e2458bc480e3 0x149c48588ff18c1 0x208e208871e9043))) (q (q (w 0x1a34283870f11f2 0x149c41086c30d16 0x1242410c7ab1702 0x2412412c5a50b3e) (w 0x1b458048219042 0x1fac30d482f8a46 0xa04151837a90f3 0x154426182e70c92)) (q (w 0x226e088826d0832 0x234600a800f04d9 0x2412469c5f70c25 0x243a472c90f0e16) (w 0x2dac29248e98e16 0x154408886cc91db 0x23d628686b491e3 0x119a4bec6a3171d)))))) (q (q (q (q (q (w 0x116444e49818f46 0x2e063978784961f 0x2f163778acb0b05 0x2ff25e6c70d11f1) (w 0x15a45df4c6b834e 0x1b342b586d0977f 0x146c57682028ad7 0x31b6101889c95db)) (q (w 0x147c637c06f09f9 0x20844724c718a4a 0x1c7418486a69043 0x310261fcc3f18e7) (w 0x95c6204c758486 0x17dc12686129883 0x31e603682e898ef 0x11a463dca290de1))) (q (q (w 0x1ac4196864b18fb 0x3c5804c7f8d6a 0x1b3a640c0150032 0x712641c3670a82) (w 0x2f943584c85801a 0x2ed61b38bb497cb 0x3152643c42d0e3d 0x2f8a62aca9f0896)) (q (w 0x112c47b4c89883a 0x32360988bd29917 0x2412647c7a308c9 0x2084648c9130e0e) (w 0x2f1609a8bc49927 0x242c1f683f31901 0x310662088fa992b 0x1bc0058af30a49)))) (q (q (q (w 0x326626484fd192f 0x1ad264dca0708c9 0x10dc38e4c9d8d3a 0x2f161e98bc4993f) (w 0x328623288070ddd 0x2b243d18ca3902e 0x1fe432c4ca58fa2 0x86c5eb46598ec2)) (q (w 0x31ce63987188ff3 0xe8c38f4ca78dc6 0x32ae1d186e69953 0x1662656c4a50b31) (w 0x81c44e4caf806a 0x32ac38f4cb188aa 0x141c3454cab8e32 0x242c30e8b8e9967))) (q (q (w 0x242c6404cb58a4e 0x32de1188ada9903 0xc0c640843b11f6 0x1ad443d8663065a) (w 0x1c6c2fe841d0d62 0x1c7a65cc6a30e32 0x3202608c5e31822 0x1ac45a886630dc2)) (q (w 0x1a3428382dd171e 0x242c47f8c070d16 0x5442ca4cbb8a4e 0x17ec2fe84a2997b) (w 0x209c43d871f197f 0x209e48588ff034e 0x330635a83030e3d 0x309e36f8549184d))))) (q (q (q (q (w 0x18225dcc56f1771 0x2ee46554cc38fde 0x331e11b8856998b 0x154a664c23708c9) (w 0x332e2cb85910216 0x333625b86610c85 0x190a667c1290b29 0x125c6034cd1896e)) (q (w 0x335630e8ccc99a7 0x165a66bc4db0d61 0x12dc2cb4cd982a2 0x3376196846899b7) (w 0x1a2a66fc35b0d6d 0xe3436b4ce18c3a 0x1524365438d8de2 0xe343754ce38dbe))) (q (q (w 0x339637086cc871b 0x17ba645cc8b11f5 0x522f7c7a90fb2 0x142c07147a98872) (w 0x1ff639987fc8fb3 0x1822587cb0f167d 0x339e2328aa7954e 0x1642647cc8f0fc9)) (q (w 0x1eac25b8a3109be 0x22741128c7e99d3 0x114422a88fb167e 0x1912675c6990892) (w 0x2cfa676c64909b6 0x1d41744cef88a2 0x108c65b4cf18602 0x33d619680e899e7)))) (q (q (q (w 0x32ea67bc09d0f4d 0x334c65d4cb5996a 0x23fc34c8b510d86 0x24546758c029977) (w 0x243c38788f91622 0x301a675c9050e16 0x33e630e8ce10a0e 0xdf267dc4c30b2d)) (q (w 0x12e42514cfd872a 0x2a246014cff94ea 0x340e66b85909a03 0x340c682c4df1511) (w 0x1c4466b4d038d32 0x1eac6818c029a0f 0x1b32684c913121e 0x34363708d0b86e6))) (q (q (w 0x301c33486a11902 0x23fc30e84b71462 0x32ec6014d0f892e 0x23e467585151a12) (w 0x243c38389130e1e 0x1c6a65dc9050e16 0x301c21b8d098d86 0x125c24c8d030bfe)) (q (w 0x300c47f8699196a 0x1c3c47c86010a2a 0x1c1c489870b121e 0x300e65d8ceb120a) (w 0x32d60aa814b1601 0x30ca65dcd09180d 0x1542619c59b0b92 0x322a675c4f90026))))))) (q (q (q (q (q (q (w 0x23ea645c3d307ba 0x16d43064d098892 0x344e68286149a23 0x188260bcc03182d) (w 0x2a246038d158cc2 0x344c4744c078d32 0x241c6488821120a 0x4cc1494d179806)) (q (w 0x18ec3b78341026a 0x28143f684690b0a 0x205c30d87a31592 0xf743788c21103e) (w 0x2444486864d0452 0x28c448684a91a12 0x136426f890310ae 0x18542cd85b50b92))) (q (q (w 0x1c3c38588f9121e 0x17e443d86bb122a 0x32444108613120a 0x4ce68b8c03120e) (w 0x1b2c36683790aa1 0xa4e67c861d0e22 0x66c0ce80ff0249 0x308621a8c808edf)) (q (w 0x2392403c80708c9 0x3244410860d1a0a 0x241a68bcc03120e 0x310e0998c031886) (w 0x306a62bc70f18ad 0x205c41886f104ae 0x30cc57c8ac9012e 0x4c4108864d0952)))) (q (q (q (w 0x24442cd8c75113a 0x240c48a81331a2e 0x305c2e488570b6a 0x300c4838c911042) (w 0x243451888e495f3 0x305c26c84df15f2 0x300c4838c911042 0x305e34c8c7e95f3)) (q (w 0x11a260dcc571209 0x11443cc832d14ce 0x30b434c87550d6a 0x310c47d88311222) (w 0x84448a825504a6 0x23e4385890f0266 0x306c44e81a70e1e 0x2be448285f910f6))) (q (q (w 0x2432619cc03120e 0x1f2c2c284a90526 0x169c0988bd70eb2 0x23fc2be8c3310ae) (w 0x208424c89150a2a 0x243c09982111922 0x69c38788f90e16 0x17e443d8c1b113a)) (q (w 0x300c4838af9120a 0x1ad421a835c8527 0x2a24681866f1976 0x20c45de84970d32) (w 0x208447f825504a6 0x10c46104bbd8a2a 0x2a24681866f1976 0x30ce24b88ff0d32))))) (q (q (q (q (w 0xbdc621c7331025 0xa341c1855d0dae 0x1bb4378846508d2 0x289c3cc83b1075e) (w 0x8043ac87550e6a 0x2cc262bc3dd025e 0xd04095812d013a 0x80410182f7084a)) (q (w 0x1e8c3af846508d2 0x178428b8c3098eb 0x1b3c36685410c32 0x1fdc40f86ed0da6) (w 0x23dc1ba8c750fae 0x23f448483dd18ae 0x178c10886bb117e 0x21ec0d38bbd10ae))) (q (q (w 0x193460d889d0bf2 0x24340998c331222 0x243c14989031a1e 0x1c3c47c88210e16) (w 0x300c4838af9120a 0x310448a85151922 0xa4c4818c331222 0x1c2c387890f11f2)) (q (w 0x32444108133120a 0x4ce28a8c03120e 0x2302149c15d19f5 0x12e42cb45178d32) (w 0x2ef601d82a495f3 0x190a601c6a30e31 0x1ac25dec645177a 0x1a6c3454c1b8d36)))) (q (q (q (w 0x30ce2948cf69863 0x16c62dd85b10945 0x3342620c6650c85 0x17142514c578cca) (w 0x2e8c6174c758b9a 0x33de1cd8c8099a3 0x343e3508b130e3d 0x1c7a68bc4410e3d)) (q (w 0x1c7268cc6a1086a 0xa5268dc6e50862 0xb0c35b4d1d8eda 0x1ac434e8c811a3f) (w 0x348e325863a9a43 0x1c7a692c3e10dfd 0x34a63508d27888a 0x1c02695c3e70e01))) (q (q (w 0x1a6433686b30586 0x34be025819a9a5b 0x23ea698c64b1511 0xbf41ae4cc7998e) (w 0x34d624c8c929a67 0x1a8464986711901 0x110c2228c809927 0x209e413889c9a6f)) (q (w 0x178c2f48d2910f5 0x349636e8d249a53 0x14d435a83531061 0x34ee6258bbc9a73) (w 0x19942938cf917c1 0xc2438e4d3d91fe 0x10fc11888fa9a7f 0xe6c69b8c8110f6)))))) (q (q (q (q (q (w 0x350609782009a6f 0x350e36e83730d9d 0x23ec23284511775 0x1e8c38788f9085a) (w 0x21ec11586090fca 0x24142f185fd083a 0x1a7c42b8be10e36 0x242c47f85b10b7e)) (q (w 0x4cc36c859b120e 0x293c31b4bbb9922 0x160436687cd0c32 0x159c2a884a90222) (w 0x34f43d5890d0a82 0x166c28a864b09be 0x241c68089030db2 0x23a45dd8c910266))) (q (q (w 0xebc64185829777 0x11943cc87891592 0x2eee5dd89049907 0x320464a83ef198d) (w 0x2ffe1128bfe992b 0x1bec38086dd1a41 0x1c6c21b85fe998f 0x1c6a680c6d917c2)) (q (w 0xe6c6104d218d4a 0x1c6c69c8cf69843 0x2fdc48888e50d32 0x1b6437f8bc7120e) (w 0x2eee0998c911776 0x1864478c8f10d95 0x315a5fbc4a90c6e 0x1d9c3954c578c3a)))) (q (q (q (w 0x165c005816299ef 0x11540878551037e 0xfbc36786850836 0x324c69283930d9a) (w 0x1c3c47c8c210e36 0x136c5e386ff1a6a 0x1bec30689050bf2 0x324441085c70db2)) (q (w 0x24144748bbb0266 0x2eee278851e8267 0x1322649c2c70ce9 0xb9a69cc51f09b2) (w 0x2dac6364d3d8822 0x13c42514c6d811e 0x351e18082e69a8b 0x28be25f8a2f0b2d))) (q (q (w 0x352624c86e31759 0x352e05a80af1601 0x1c6a661c5a31985 0x325469b8d4d8d42) (w 0x329e65384a2992b 0x81a69bc2051139 0x11243af88f90366 0x23ec44e87d118aa)) (q (w 0x23c40c80b70b02 0x353e28f8523094a 0x23c094820d1a6d 0x128c34f8caa841b) (w 0x12642588cca9957 0x13dc50786929a6f 0x354e259851e9aa3 0x16b42cb8cb510ad))))) (q (q (q (q (w 0x13c46184cb58b36 0x35445178b009863 0x314e6a78c529aab 0xcc40c8c350549) (w 0x192432185250582 0x28e651c8608986b 0x1cca6a7c4990bfd 0x8126abc33d0682)) (q (w 0x2ffc6844d598282 0x342625887aa97ff 0x2c043d5854d0945 0x242c47f84c10966) (w 0x357601982a49ab7 0x149c25184f119c1 0x242c47f8c5719c6 0x153c40d4d5f8c3a))) (q (q (w 0x1a3c64086cf09e2 0x2f442188435081e 0x206e36c8be10e36 0x165c5e8c20d0a49) (w 0x206c29385bb0962 0x115447d889d044a 0x241438788f90892 0x80240dc1331202)) (q (w 0x8946b0c5830bba 0x23ec47b889d0282 0x23e4224845108aa 0x240c4828d638e1e) (w 0x1f743af8ac91036 0x2f1c64a481b8fca 0x13c46294c958dfe 0x1eac25189050a82)))) (q (q (q (w 0x16fc2e685c51206 0x18243f78857192a 0x240448588ff1036 0x245447286d90266) (w 0x81240dc9071922 0x23e2629c58514e6 0x2e2264ac70d17fe 0x137c6aa4d658a0e)) (q (w 0x33a45188a570a9e 0x33a625e890b0c3a 0x324440d86e911ca 0x358a6aac1331202) (w 0x1f943ee875f1592 0x13c43454d639206 0x30d42598d5b0a4e 0x18746b186091aa2))) (q (q (w 0x241447481331202 0x30d664889071aaa 0x1bc447c844919dd 0x33be3ef8a270e1e) (w 0x33bc3048bff1819 0x2414488890d0c9a 0x33be386890e981b 0x241c40d8c351819)) (q (w 0x303626d851e9037 0x2c0461ac4f70a45 0x56c2ca4d559a96 0x35544184d638a9e) (w 0x16426b3c53d145e 0x153c6b34d099a12 0x12d46aa4d679a12 0x2f826b4cd4b0a4a))))))))) (q (q (q (q (q (q (q (q (w 0x2f7429388f10ad2 0x1b64332861d1abe 0x1a0c6858c809ad7 0x1c3c47c8d010d42) (w 0x125c26d851f120a 0x242c6b58d49175a 0x1bec5e381331202 0x206c2cd8c910db2)) (q (w 0x298a685c8e5122a 0x242c47f8d691a96 0x4cc6b3890094c7 0x18e401484aa9acf) (w 0x2c446b388e48053 0x206c2cd8d0b0dd2 0x206e64889071222 0x197c52a85090d61))) (q (q (w 0x359e59c8ada9a17 0x149c3478a2f105d 0x1652417cd090a9e 0x125c61d4d698a9e) (w 0x19ac27b882e9877 0x153c5178cc71602 0x2b6c47d482f9a12 0x1c6c196841d08da)) (q (w 0x215c35187ef0d6a 0x242c47f85bf0b62 0x187c4784cc78b36 0x23fc24e8cb91876) (w 0x34145dc84a29973 0x28843f24d098d32 0x1fbc66188fb1ad7 0xcb442b83c508e2)))) (q (q (q (w 0x19ac58585cd0dfa 0x330e68f86fc8fdf 0xe5430f8c810cbe 0x1c7436786cb0d4a) (w 0x128c2b785671772 0x242c47f8cb91a12 0x1fbc36c8cc70b36 0x240436c8cc71206)) (q (w 0x20bc47247ef8266 0x23960998901105f 0x13f45a885690f55 0x32e426484a3192e) (w 0x239436c890b11fe 0x1b6437d866b1872 0x132609989010fde 0x1a9435a83030e35))) (q (q (w 0x215c1f78c8111cb 0x132441789030b46 0x1b643f786ff178e 0x206c6488907122a) (w 0x1922264c1331202 0x14923f7cb010066 0x20be25e8a5518de 0x2c0624b849d0b9d)) (q (w 0x11a439382b11a39 0x2cfc02b81431502 0x23fc2288a7d11ee 0x23ec1b388bf11fa) (w 0x325e2588c7098df 0x1fbc2924cc7892e 0x35442518d5b0a9a 0x242c47f861d1862))))) (q (q (q (q (w 0x1b3a3f7cb8f0f56 0x31546294d5b8da6 0x5045d74a9f953e 0x80c10289050366) (w 0x209a5d7c525011e 0x24145b58c6d0d46 0x16642a4854f0946 0x18243f2875f041a)) (q (w 0x149428f806f196a 0x4cc480890b11fe 0x187c67184a2904f 0x12f45c785270d46) (w 0x240448588ff104e 0x1fba293c6e90266 0x32e23f7c90b0d32 0x4cc48086a317ca))) (q (q (w 0x1c72413c6e91622 0x33cc20e887b0bf6 0x31bc19688f908ce 0x18fc31984c10d6e) (w 0x3e436586cf0c3e 0x12942c085850a82 0x209c25186df18e2 0x23fc54f88fb0fde)) (q (w 0x240c09989011216 0x1f943c8875f0f46 0x1f7c51387dd1592 0x1ba42938b110c12) (w 0x23e43f78cee81f3 0x240437480f917fe 0x342463840f98266 0x1f943af820d0b2e)))) (q (q (q (w 0x147c0378cb50c12 0x242c47f84b10a4a 0x4cc48080f9092e 0x305c5d78b0e841b) (w 0x149e47d81331202 0x31c23f7c4511799 0x2b2454f84970a4e 0x18243f2875f0fba)) (q (w 0x240c3748b1101f2 0x149e0998901041a 0xcb423487ef167d 0x136c54486b7121e) (w 0x2b2454f88fb0a4e 0x1f943ee87a30ebe 0x8344818b110c12 0x4cc48080f90dd2))) (q (q (w 0x149e34c86b4841b 0x23ec63887ef86b6 0x206624b85251032 0x136c5448c95121d) (w 0x83462288311032 0x240440d84c901f2 0x3e664889070266 0x2042106c5071745)) (q (w 0x130432344c98922 0x159c2a948198546 0x165c0858c649037 0xaec3234827897a) (w 0x35546a58b18921f 0x1a3427b82e6953f 0x1a646948c110d16 0x3e43018906961f)))))) (q (q (q (q (q (w 0x190c26f8a569623 0x199c1fa8700967f 0x2ebe2598c4096d7 0x33a25e6cb070c89) (w 0x5045e94be59abe 0x114422a88f7113a 0x175c2ec870f11f2 0x2c3c5f2890317ff)) (q (w 0x3e409989010c3a 0x2f966488907120a 0x1eac2588bd11719 0x2c3c3618b508f57) (w 0x2a7c418853d1222 0x1d7c2f187ab0a9e 0x24544888a3b103e 0x304436986d90d32))) (q (q (w 0x2ffc47c89031826 0x241c09989010e1e 0x2f944868c9101f2 0x1eae48288e9120a) (w 0x1eaa014c0290c6d 0x1aac23447ab9622 0x1aae51387990de2 0x1eaa418c4b50a49)) (q (w 0x3e648380f90c0a 0x1642302ca3319b1 0x282a3d5c4b10a9e 0x1eac47684b1145e) (w 0x12c42c848ed8962 0x2c3e5588caa920f 0x31c2588c4d918e1 0x2f4624b84d91a0a)))) (q (q (q (w 0x215c2e38c8b1229 0x32c25f2c8210b92 0x23dc09a85830bba 0x2b2438788f908a2) (w 0x1bc440f88170ebe 0x28c4486864d17ca 0x24042928c71011e 0x244424b89050266)) (q (w 0x245426c84df0b36 0x215c2e385b51206 0x3e464888210b92 0x1eac54f88ec90af) (w 0x147c341871a91db 0x2f1c47884db1842 0x23b436c86ff0df6 0x3b43c0836c921b))) (q (q (w 0xd042128a630e56 0x11a423282f713f6 0x1d5439a8799075e 0x227463581410eb2) (w 0x2424224845511f6 0x299c47c8d35117e 0x114447b890d122a 0x23b4481870f11f2)) (q (w 0x324441086bb120a 0x21ec30a82111222 0x34d442b860d0bf2 0x23a407c81331202) (w 0x34245884857920a 0x1b1420d487b892e 0x23e438d868d037e 0x1c3c18182fd001a))))) (q (q (q (q (w 0x11cc105835d1416 0x147c29280dd09ee 0x1a6433784db0d6a 0x17e430a89051512) (w 0x208442b887b0c1a 0x240447f890b1922 0x23c245fc0f90266 0x12cc66b861f0e22)) (q (w 0x183445f8c710962 0x208424b885710f6 0x4cc4808d351922 0x3e607c88ff1216) (w 0x2ac2099c6e50dfd 0x187e30a86130b8e 0x1c6a410c12f17bd 0x143435848578dc2))) (q (q (w 0x1bd438c487b8946 0x18e245fc6a30d62 0x187452b48e98c32 0x23e650b86ec91db) (w 0x23ee01b810b04d1 0xb6247fc4bf0b2d 0x24b2482c72b0ee2 0x14cc48f49098e16)) (q (w 0x14142af838a9217 0x7440e782b505f2 0x6de0db88c485f3 0x20ca1c5c5b90b2d) (w 0x243648f85058a6e 0x245649785331249 0x24ca52bc533125d 0x18743494a6387ba)))) (q (q (q (w 0x242e485892e94cf 0x339a0dbc1b9036d 0xc5a54fc5ad07ba 0x6bc3984be58eee) (w 0xccc3954bff8356 0x6c43974c11865e 0x17cc2514c13835a 0x305e30685f38bee)) (q (w 0x3086197833304e5 0x231250fc4f1143d 0x3c4948019002a 0x15c42b386ca9883) (w 0x1542629c61d188b 0x184c4924c558ace 0x31be221871c98db 0x191257ac13115e9))) (q (q (w 0x310c36b4c8b852e 0x1326264838c9887 0x2a32620c9291881 0x6ec0f94c9198ee) (w 0x193463e4c95886e 0x291431d4c7d8672 0x4040fc4a458de2 0x138c02a4cab83ea)) (q (w 0x1c7a02ac0eb059a 0xaaa658c303060e 0x137c25142ab8582 0xdcc36e86cc996b) (w 0x336618186b49973 0x1b5a673c1a70405 0x1ad2674c3871022 0x8bc43b4cef8696))))))) (q (q (q (q (q (q (w 0x297c06285229a53 0x12fc05a85209a6b 0x299625f8a649a97 0x2d4e4168b53115d) (w 0x165a6aac39906f9 0x2aaa6afc59111f6 0x190c324864b0512 0x1fce3f9863c9adb)) (q (w 0x11a26b7c3450d69 0x206c2cb4abd957a 0x35c6084826c9037 0x1b44365839906f5) (w 0x35d626c84c69ae7 0x1bb26bbc5990b2a 0x14dc4214d79944e 0x35f61798b309af7))) (q (q (w 0xa9255ec3cd1579 0x35fe32186490582 0x119a6c0c23710cd 0x2c526c1c423045a) (w 0x351c3454d85817e 0x137c3234d478d26 0x362625e86489b0f 0x362e24384890a41)) (q (w 0x35fa6c6c4b70945 0x14342ff4d8f897a 0x27926c8c71d0e36 0x1dc43954d939612) (w 0x319e19c8c669b2b 0xc526cbc5890a49 0x189459847778eee 0x29fc3234625890a)))) (q (q (q (w 0x137c26d85969b33 0x1e643c483ac9b37 0x367e04c83189b3b 0x2f1c1cd847707ed) (w 0xd46ba44778dfe 0x19226bac5990b2a 0x5926d0c033006a 0x272a0b2c00b0026)) (q (w 0x15c437e4da3851e 0x2ef469d82bd1b4b 0x234c5464da78c8a 0x361e2598d8691a7) (w 0x2bca6d4c4b31561 0x2a3430a4af389b2 0x36b633586b09b57 0x106434686a111a1))) (q (q (w 0x1bec54283930c5a 0x23c26d7c6ff178e 0x1064346862f0b62 0x1b64365848b0d9a) (w 0xa1465a86fc9b63 0x36bc6d8837b150a 0x1b3436581110916 0x10541bd4cb58db2)) (q (w 0x1c6c28383950d22 0x1c6a348c69f0e32 0x18b446886a1086a 0x2f1c37d8a850726) (w 0x311465a4daf8dfe 0x122c08886911b5e 0x1a4636c86cd0d96 0x32d634685090d25))))) (q (q (q (q (w 0x36be49d85371069 0x256c6d8c53312a9 0x264053882c9b67 0x22a404a883c9b6b) (w 0x14cc4b24db79b6a 0x368e6d189249b73 0x160a6ddc33915fd 0x2140754dbd8282)) (q (w 0x36ce6d989649b7f 0x256c4518223106d 0x22a429988ae9b83 0x371648a891e9b87) (w 0x22e26e3c12f15fd 0x29ec6e04dc39b86 0x2f7a6e4c21101d6 0x14cc4544dcb8282))) (q (q (w 0x29c4514dcd9172 0x3c3f14dcf92aa 0x23226e8c9e1002a 0x374e4a28015001e) (w 0x374a6eac5371295 0x14cc49d4dd38032 0x3c00a87969baf 0x376645980191166)) (q (w 0x376e38d85750dcd 0x3c00a80191199 0x28e43774ddd92be 0x378629a88369bbf) (w 0x19226f1cced0989 0x12a44ab4de58c3a 0x18743224de792c2 0x37866f089549bd3)))) (q (q (q (w 0x34626f5c53d12c9 0x376e21a86a11bb6 0x15426f6ca050c71 0x2d9c3734def8ad2) (w 0x37c6024819496cf 0x35ba69fcd3f0e31 0x1a843464d6f8d4a 0x2d2e29a8b4a9be7)) (q (w 0x26546fac5331381 0x27142d688669bef 0x37ee29b893a9bf3 0x21fa6fecdaf1295) (w 0x1aca6ffc9410bd2 0x2e4c30a4e018d32 0x38162a78d769c07 0x212a703cdb112c9))) (q (q (w 0xfcc0074e098a66 0x152c2514e0b87da 0x383637b86b88a97 0x1c6a707c6b7125d) (w 0x12a448f4e118db2 0x13b427487c29c27 0x385628686a689db 0x273a6f5cdeb106d)) (q (w 0x385e4cb8d7b9af6 0x38664c98535107d 0x386e4e085371329 0x2d2e5a58e091079) (w 0xafc0744e099c2e 0x1c6c70a871c9c3b 0x165460c81629c2b 0x2cc05687969c3f)))))) (q (q (q (q (q (w 0x1bfc26f8c5a815b 0x84430a4c5b8dfa 0x388e16186b29c43 0x389605780b50f2d) (w 0x389e45988a71561 0x38a66228bbf0c19 0xce4715c64d0d59 0x2f363378bcc9c5b)) (q (w 0x38be1a983591bb1 0x652718c6c50c41 0x95c30a4e33809a 0x22ec38388ac9c6b) (w 0xaf415d847a9c6f 0x38ee2b584a29c73 0x32a634c8ca916a1 0x38f637284310e35))) (q (q (w 0x38fe456870b116d 0x347a720ce3d0d32 0x19b46614e438cda 0x1a6438288b69987) (w 0x330c36c86b11176 0x22fc5cd4cc38cda 0x39046618dd89c8b 0x390638788ac9987)) (q (w 0x2282723c6990e35 0x330e6618e419c82 0x131a724c32d1441 0x154e2a98ccb001a) (w 0x1a42665c5b118a9 0x28c2627c61d189e 0x3382725c4df09b2 0x2282726c4f10d3e)))) (q (q (q (w 0x13dc3498c1d0e1e 0x229c2a688ad0f2e 0x128c5fd861d0ad6 0x229c26084b31c9a) (w 0x1c7a5fdc61d1166 0x229c720841519f2 0x154260ec68717f6 0x1e5a726c4c5001a)) (q (w 0x3932727c4c30a9e 0x1b442b58e4f19a6 0x229c3438075183a 0xc6260ecbfb0c3a) (w 0x36d44fd851b1552 0x1a41bd80e50892 0x13e42738013168e 0xaec14d8297113a))) (q (q (w 0x1a6435088b91bb2 0x33ac36586d10732 0x12dc26e8ced0512 0x2fec45484a50932) (w 0x187460e8cb50d1a 0x2c67184c4913b 0x32d444e84a309f2 0x187445988a7183a)) (q (w 0x1874671489d97f6 0x338445988a7186e 0x14ac2644aa9913a 0x160456488170a5e) (w 0x15b40cc88530b4e 0x19e436582cb0a82 0x314c34c86df1172 0xbc01c8c370aaa))))) (q (q (q (q (w 0x22ac62c84c50c96 0x229445988a71552 0x129430e86bb1162 0x338445e8bfb1152) (w 0x1adc45c44c5913a 0x22c6072882d0a6e 0x2ef4554c36f19c9 0x19c45882bb1bb2)) (q (w 0xc044548b4705c6 0x136c44e869319c2 0x13146768bfb09ba 0x169c5e248b18c3a) (w 0x23ec082819910a6 0x351c1bc86d10a82 0xaf414d8297113e 0xc0445386e11bb2))) (q (q (w 0x1b4c30e869319c2 0x22ac458879711e2 0x12dc25d84dd19da 0x2274262849909b2) (w 0x1a4214bc61d117a 0x2b8a25dc6cd06de 0x31446ec86a1150e 0x1b6434886cd06de)) (q (w 0x128a14bc2970c3a 0x3762262c69b0cc2 0xb8c16f8d7f1552 0x187432482c10016) (w 0xb9a16fc2971462 0x4441b987970542 0xa0437086cb0d9a 0xb7c14b861d0c92)))) (q (q (q (w 0x376416e8e4085bf 0x187432482c105be 0x390216fc2971462 0x376437086cd06e6) (w 0x28c432482c10d42 0x187416f868d052e 0xb7e1e08596852f 0xb8e65f84450e41)) (q (w 0xf064a785a710b5 0x227649985a710b1 0x22c62d085a710d1 0x22c443a85a313a5) (w 0x269c2d688649163 0x264a458c8b1136a 0x30ba47dc8630b46 0x18e25e2c59109b6))) (q (q (w 0x168c4e84bfb949e 0x14d44544c1d90e6 0x194288808a986f 0x31460f981f90e3e) (w 0x31661ab83511bb1 0x1ada14bc2971175 0x84c6a04cd38cda 0x5400c880099d7)) (q (w 0xfcc1f689d91c16 0x36d62998e0e9a83 0x376622884591141 0x22ba705c4dd00a5) (w 0x29ee53d882d0472 0x248a707c69f0e3d 0x1124727c9170e1e 0x184c2fb8daa9ca3)))))))) (q (q (q (q (q (q (q (w 0x394e08f819c9b57 0x245a72ac0a7123d 0x394a72bc4490e1e 0x231272ccc7507de) (w 0x184a72dc147029a 0x12742e84e5d8486 0x12343114e5f892e 0x39462258e508c47)) (q (w 0x359253dca7b1b81 0x122c1064d658912 0x370605b8e24841b 0x23420a7c14f1cb5) (w 0x1afc67448d18032 0x1c631580708d7f 0x1892613c5b3184d 0x122c665462584ce))) (q (q (w 0x33a61408dda9997 0x29d2262c62f0989 0x12846a44a758022 0x35260fd8dc88943) (w 0xb8a62dcb0918b5 0xa1472c42e38506 0x301e2498c069b93 0x31e063800b0191)) (q (w 0x1a2c346807509f1 0x234614388d08193 0x34da613c5fb184d 0x125c6034ddb8b76) (w 0x2a7e11b8a9e980f 0x1a9a65dc48b1975 0x25146e946a78602 0x32be0188cae9ba7)))) (q (q (q (w 0xaaa642c00b1909 0x18ea155c03b0c82 0x18bc06446418952 0x3966315849f1c4b) (w 0x396e316862f0d65 0x19e2730c0750a45 0xb9a731c64519da 0x3996346868b00ea)) (q (w 0x338403a82fd05cd 0x11d438d4e6795c6 0x196e3fe865a9cd3 0x1bf23e1c4a70f85) (w 0x19344fc43a38746 0x111c38e47fd93d6 0x5400c87fa9cd7 0x19223fdc9e5001e))) (q (q (w 0x13ac5cf4de39bc6 0x28e43784b9f89ce 0x39b635286b49473 0x232737c107037d) (w 0x2d9c6904e718a22 0x14dc4d04e738d4a 0x641374e75909a 0x39de315800f002a)) (q (w 0x1e5273cc01904d1 0x227449047958eca 0x303660686749cf7 0x148a5d8cbb11a71) (w 0x1934376431f863e 0x68c0d087309a73 0x2d9e5b3871a9cfb 0x166456e84d91711))))) (q (q (q (q (w 0x14ac3d64e7f8b2a 0x1b8c2b786fe9d03 0x3a1619d882c9d07 0x1ada743c64d0c71) (w 0x12a44544e898cc6 0x169c09a8aaa9d17 0xfcc37e4e8d87a6 0x3a461f68e769d1f)) (q (w 0x39da747c6fd1d1e 0x2e72749c3e107ce 0x34ee32f8d3b1b4e 0x18526d3c3f70dfd) (w 0x3c4004e95847a 0x3a5e4ec8019002a 0x3a6600c800f04d5 0x6400a800f11a9))) (q (q (w 0xa3c48f48d59332 0xd5c6694e9b9336 0x3a76736828699a7 0x1b8c74e8aef0945) (w 0x1c344644e9d8dca 0x4400b801b130a 0x1a643518e830946 0x19ac74e871b0e3a)) (q (w 0x1ba42248d930d6e 0x1abc37e4e9d99a6 0x283418c4e9f8e36 0x283650686389d43) (w 0x29e4751c1a51111 0x3a7c74e4a798406 0x2d3c3828e969d3f 0x540078dd104d6)))) (q (q (q (w 0x1b9473b82870032 0x334c74f86310db2 0x3202669ce9d06a2 0x1c246e94c81889a) (w 0x23445708dd1085a 0x1ba46c980191cee 0x364e669843b087e 0x3a76316862f0d61)) (q (w 0x19b437e87130d71 0x1ae66c9835719a6 0x3a8a669c6d90df9 0x1c443064d938366) (w 0x3a8e38788dc9d3f 0x3a5c38684491ba5 0xfcc1f686990d4a 0x2d3c6a04ea58d72))) (q (q (w 0x3a9e5708dd10e0a 0xa1c73b826d04d6 0x3aa635c83ed07e6 0x100454282e71d4d) (w 0xfb41f98e7707c6 0x1c6a753c30f0d72 0x3a9c4a28eab885a 0xfb4754800f0c62)) (q (w 0x3a9e75286b907e6 0x1c146a08e691c01 0x3aac5428ae11ba2 0x3a9c00a86310c5a) (w 0xfcc73b83e31d4a 0x1aca1f1c6b907da 0xf8c00c862d08ea 0x1ae41f683f31d4a)))))) (q (q (q (q (q (w 0xf8c00c86310e36 0x1ae41f983ed1d4a 0x1ae41f983ed1902 0x445d18c1887c7) (w 0x2e8e1a886b488eb 0x306638487051291 0x32060a0812f10c9 0xd4435c8e0d0e35)) (q (w 0xf8e75283e3087e 0x238235cc28f1751 0x2ea600a8019001e 0x3506117822b1051) (w 0x7e40f980650115 0x6a40d988769c1b 0x39a60d3887e8353 0x320442c81311241))) (q (q (w 0x86c10f88429d4b 0x3aa600a801c9d4f 0x37425d4c9c91751 0xa3c5814dd18032) (w 0x1ce639c8ce69d57 0x3ab6499828f13d9 0x12a4757c0a70a35 0x3ace0a083b09d63)) (q (w 0x1cde19c87371c59 0x1af637686bd0c71 0x2a0431c86d31769 0x289c39a87f10dda) (w 0x37ce16e8df2976b 0x119a75ac4a915d9 0x8742324eb78672 0x5541354eb9879a)))) (q (q (q (w 0xf840b14ebb8296 0x3af6009800b07de 0x2c0a75fc0a7132d 0x1a545714ec1814e) (w 0x36ee10b8dba9d87 0x3b1619b809515fd 0x1bea3c3c7871025 0x2592763c6310c5a)) (q (w 0xd7a4fdcb7313f6 0xfd446a4b738586 0x2d646334ec987de 0x4242ca4b59879a) (w 0x3b362b885d29d97 0xffa767c241152d 0x25410143ff8502 0x3b4e04a88aa9da3))) (q (q (w 0x204a76ac7a31991 0x3b5e36b8d579aae 0xc5418c805d05b1 0xf441e487329db3) (w 0x3b760dd8aa09db7 0x39da76fcced0945 0x1a242914ee187ca 0x3b9638789a49dc7)) (q (w 0x11a2773c0b51629 0x36846f14ee98efe 0x3bb634385229dd7 0x184a777c21108cd) (w 0x13c43474ef18492 0x184a77ac69b1de7 0x324430a4eef9dde 0x3bde41f88871923))))) (q (q (q (q (w 0x269a54dc2111535 0x89411082171dee 0x21944b889ab0422 0x335c5c74ef7843a) (w 0x1b442b585509df3 0x3bf633086b69df7 0x2cca77fc13d0e45 0x19bc35b4b338da6)) (q (w 0x3b96772893c9e03 0x1ad2781ca8d0c21 0x102c1004f058e2e 0x100c5d94f078eaa) (w 0x128a5d9c2010eb2 0x17e47784f099c1e 0x3c1e78383ae9de3 0x2f8a785c253155d))) (q (q (w 0x31d43804f0d9852 0xe541cc871c9e1f 0x3c4e33586b69e23 0x1c7278ac5710e39) (w 0x30c469d4f178db2 0x197269dc61d1462 0x133e31c863d099e 0x2c2c32ec50d0945)) (q (w 0x290418d4f198d6a 0x3bfe09b8efe9e37 0x3c762fb8b9b0c29 0x184a6cfc28f1b3d) (w 0x1a8c2514f1d9e3a 0x3c8630e86909e3f 0x2a02791c9af1366 0x2e9e1478e2d174e)))) (q (q (q (w 0xc62792c37b0d99 0x26c3974f27865a 0x1b7c38e4f298142 0x187436f8ede9e57) (w 0x3cb675288aa9dbf 0x184a78cc56f1e31 0x29b418b4f2f8bf2 0x378e30e8de29e63)) (q (w 0x1a3a799c34d0d69 0x236279ac2fd060e 0x1c6a79bc35906a6 0x11a279cc39f0736) (w 0x137c6494f3b96ca 0x32fa649c76b19a6 0x1dac6698f1709be 0x3cfe1638a889e7b))) (q (q (w 0x2a227a0c61d1551 0x1a7c76f4f438cc6 0x1bc42ae86d69dbf 0x1c3449e4f458dda) (w 0xc0c2934f47935e 0x323e1e28c8e9e93 0x38527a5c32d0a4d 0x19bc2514f4d8dca)) (q (w 0x3d466038ab09e9f 0x394a7a9c2530c25 0x26418b4f5587be 0x3d661e7887c9eaf) (w 0x2d225c0cb8106d9 0x1d440da4b49866e 0x29b418d41b58e52 0x161a7adc2050ea3))))))) (q (q (q (q (q (q (w 0x6d2241c47f0906 0x3ec5c04f5d81f6 0xcfc234426584ca 0x2ff25c0c3cb067f) (w 0x2b6a566c141159a 0x1e542154f5f8b36 0x1e562eb8bd28857 0x27d27b0c0951529)) (q (w 0x14cc4f74f638a66 0x3d9e2548b429ecb 0x3d827b4c6c90d21 0x138c0294f61866e) (w 0x268429a884c9ed7 0x3dbe0d38bd49edb 0x2d6a7b8c0a11825 0x17427b9c3cd026a))) (q (q (w 0x1bfc37e856f09be 0x3dde04284a29eeb 0x216272ace55113d 0x2172531cb3d14c6) (w 0x214a59ecb3d16f2 0x2de62be8ea5026a 0x4c47bcc0a70409 0x34ee32f8d3a9ef7)) (q (w 0x3a6614380151d31 0x3df637283ef0dfd 0x3bca7bfc6d911e1 0xce44fa4ef38d3e) (w 0x31ac2f48a3c9f03 0x1c1c38589f0947b 0x1a2c2448d449f07 0x3e1e1a98e6c9f0b)))) (q (q (q (w 0x3e2621a84311751 0x23427c5ceff15ad 0x3dba7c6c35306b2 0x1c2c4e64f6f8bd2) (w 0x267438289a09f1f 0x37464f08dd09f23 0x26764ca870b1339 0x3e4e19b80991675)) (q (w 0x20ca7cac66d0d61 0xcdc7cbc84f079e 0x27da7ccc46708ca 0x168463f4f9b8a66) (w 0x255404c88369f3b 0x224c0d389c09f3f 0xbcc159842a9f43 0xbcc2154fa38712))) (q (q (w 0x25cc38589829f4b 0x3ea63af8ce69f4f 0x18ea7d5c5271381 0x3f440a4ea19d42) (w 0x18a431386ea9f5b 0x3ec615d86b29f5f 0x3ece4d281411245 0x3ed624684870c85)) (q (w 0x1e5255dcabb1d65 0x21407147958bb2 0x2aec2344fb798ea 0xb1c0744fb9844a) (w 0xf1c1e58fa49f77 0x1d7c5648d609f7b 0x18226b0c7e50fba 0x3d723cacd610f2a))))) (q (q (q (q (w 0x38a6b0c0a10136 0x17a444a4f5d8106 0x26fc38289c29f7f 0x6f476e4f839f06) (w 0x3f060ea80e29dbb 0x38a7e1c08303e9 0x6fa7e2c07b015e 0x3aa27e3c00b001a)) (q (w 0x2342754c00f0032 0x340e34fc98732 0x6cc48b4fcb8016 0x3f3e2448d469f9b) (w 0x3f0a7e8c08503e1 0x47c0c94fc3888a 0x47c22181f29fa7 0x3f5e26684ae9fab))) (q (q (w 0xcb419c852713ed 0xf961f28d2e9fb3 0x123400884871afd 0x5163a381449a5f) (w 0x1d1e35084451c21 0x3a2266ec79919b9 0xd647804fdb86b2 0x6f40dd88e09e03)) (q (w 0x3f7e34f868e9fbb 0x2a523c5c78b0765 0x8e44154fe18252 0x14cc4a54fe38462) (w 0x3f9e30c863c9fcb 0x3fa638d850d0e39 0x1bc2320c28f0c81 0x6527f5c3cf0b42)))) (q (q (q (w 0x27027f6c56f0aee 0x23627f7c9ef0e16 0x3d6444b442f885e 0x247c1e789a29eb3) (w 0x31041e787fa9fe3 0x3fd67f2893a9fe7 0x2f8c3698b5115ed 0xfd433386fc9fef)) (q (w 0x11142218dd29ff3 0x3c00c87e69ff7 0x8c44424ffd802a 0x236c4b98a4c9fff) (w 0x261c52650019372 0x39b2526c8eb13b6 0x192c47450038606 0x123400b8fce91d3))) (q (q (w 0x401629989a09f9f 0x35fa803c30701c1 0xafc0cd5009894a 0x403654c8880a017) (w 0x3e16251869f1f09 0x192c3268a8912c9 0x404621a88d0a01f 0x1f0e2c187c30b09)) (q (w 0x22021c6c6530719 0xbf474c50138432 0x21fa80bc2c7202b 0x1c344f850198432) (w 0x26ba60ccc19129a 0x39da80dc9b30e0a 0x20aa80ec43f0876 0x271280fc2190446)))))) (q (q (q (q (q (w 0x26f2810c9f30e16 0x22e2811c9e70e16 0x1d7c18c82031d0a 0x234477d4e858e76) (w 0x407c694882ca04b 0x24ec05388a09a53 0x409e10a888aa03f 0x1c7251ec2191479)) (q (w 0x8dc4b250299eea 0x1c3c4a6502b90e2 0x87c42e502d8e0e 0x1c244e1502f844a) (w 0x214a818d02d127e 0x216a819c225046e 0x21ca81ac8670e1e 0x1e5281bc8670e0e))) (q (q (w 0x40923cac1310b46 0x2372812c0191cee 0x40e600c8015001e 0x40ee10f821910a1) (w 0x40ec429822b10ed 0x3ff64ee8ffca077 0x268a81ec4a913d1 0x40e281fc8630b5a)) (q (w 0x16b44a750399376 0x4ce1f08132a083 0x20aa754c8451d51 0x35066a08851046a) (w 0x410e533830119c1 0x339a820d04110b5 0x8d44295045814e 0x87c41450478446)))) (q (q (q (w 0x2352823d047105a 0x21027fecffd0a66 0x224a824c9950132 0x11ea825c8710456) (w 0x2b82125c24b069e 0x19c42e8504d91a2 0x3116669876b188a 0x399257ac4a915e9)) (q (w 0x29c57a504f8d32 0x92e21e824a95eb 0x1ad2828c66d059d 0x414e4178a550a12) (w 0x1ea282ac0af0a49 0x18b432147a9887a 0x415e17286928c87 0x54143800f1cf1))) (q (q (w 0x407c0d98994850f 0x39e61028201014e 0x26526a6c43f1a99 0x175282cc93b0e1e) (w 0x17562ca859909b2 0x24fa62dc6d918b5 0x1ea423d4dff9bfe 0x69c49f505b848e)) (q (w 0x266a82fc87f20bb 0x286c44450618a66 0x296418b506397d2 0x21c42d189b094b3) (w 0x419e6fd894aa0cb 0x41a642780991345 0x27ea738c30b1ce1 0xea45bc49fb861e))))) (q (q (q (q (w 0x3fee21b8ffa96f3 0x30fa61dc4951875 0x189c32d4c3f8be2 0x39ce1408e728cb7) (w 0x3b7a648c2451921 0x8847b04edf8c62 0x3b161108ec49ec3 0x132244dc48b1135)) (q (w 0x1b7c61f44c99f5e 0x3c6672d8f18987f 0x206a7b7c2191edd 0x270240dccaf006a) (w 0xc0474c506b9c56 0x3a2e74588b4a0db 0x41be437870d10b5 0x41c641a870f1081))) (q (q (w 0x41c4833870f1c35 0x419e24586ca9c37 0x317630a8c5d0ba5 0x339a839c21b1055) (w 0x2fac4295075842a 0x2fac109907297d7 0x18545888c5ca0e7 0x42c3684b11976e)) (q (w 0x120e241896e976f 0x31764d785a710dd 0x41de71588051475 0x24f649e85a11281) (w 0x41e64d685a710d9 0x34a44219027115d 0x253c51c89409a53 0x409e109888a9473)))) (q (q (q (w 0x212283dc537108d 0xc7c347507d8a6e 0x21cc1098894863f 0x41ae83589c4a0ff) (w 0x42064a3870f1379 0x39dc31788d10d99 0x20b2841cd4d0e36 0x41cc5f58877044e)) (q (w 0x2fae384894a844f 0x27dc4d885a1139d 0x421649e894ea0e7 0x421e4a0870d1399) (w 0x3aa844c4a51891 0xf7463e508b8106 0x40bc81988a2a11b 0x39403d825aa11f))) (q (q (w 0xafc154509181d2 0x8d611a8836a127 0x425649a823710b5 0x4a40ab85851dc9) (w 0x42660578c34a12f 0x426e4d087071329 0x40d23bbc77708cd 0x427e63e909d87ba)) (q (w 0x428649a870f12b1 0x428e838909915ed 0x114429e853320b2 0x8d611a885ca14b) (w 0x429e228844b2141 0xc62751cea31191 0x1f94139873b1e52 0x21fc3048adb084e)))))))))) (q (q (q (q (q (q (w 0x24dc4a186011bfe 0x9140c950a9918e 0xb4c80050ab8236 0x108c67987770bda) (w 0x42ac854870f1112 0x5241e182892126 0x40d475180ed06ee 0x3e4720903120e2)) (q (w 0xf6c1eb85390a76 0x31f429e83c507ba 0xb4e07c84590672 0x3b948188d631d45) (w 0x4204169859b0b42 0xb4e85390a508a2 0xb4c11284591c81 0x228a169c451214e))) (q (q (w 0x1c3c4e045eda026 0x358e2288cf39296 0x12c00a42d385a6 0x12a461a9058a003) (w 0x2b241028585011e 0x2bdc3f287dd0ebe 0x15243675013a102 0x429612281eea127)) (q (w 0x21da169c45705a5 0x17b62f68231044a 0x429e4aa82251151 0x42a64b082251169) (w 0x42b646682250f2d 0x38a857c2252141 0x11444a750b1809a 0xb4e16989c50e1e)))) (q (q (q (w 0x253c859c70f1389 0x283e03a8a0ea16b 0xcfa85bc04b01c9 0xe3456b433f87b6) (w 0x4fc09c8723101a 0x3ebc49b88c71bb2 0x3ebe1eb8c20871b 0x331c4bec97d0945)) (q (w 0x42ee04780e2a173 0x413c5a782ff1ce5 0x127c2848b8ea17b 0x42fe638851f092e) (w 0x1baa860c4512059 0x18243ef8a271a62 0x1c6c38f86d30bc6 0x3eba698caf70d32))) (q (q (w 0x4fc09c84650e5e 0x2b6c3f290130f46 0x26027d7c0570c12 0xe34397881f1842) (w 0x2f4c1eb813f0272 0x17942ec85e71fee 0x10747d785e30bae 0x420438380571a62)) (q (w 0x376446389371286 0xe3622b80f90e1e 0x192c1e18c0b1c01 0x289c37786eb078a) (w 0x1b4c2f186090fbe 0x260634c871b0e3e 0xf0c8278f391dc1 0x26042938c0b0606))))) (q (q (q (q (w 0xe3475183770292 0x42847728795206a 0x376422b86990896 0xe3638782d315ee) (w 0x2bdc34c8d672141 0x302c2934981883a 0x302e0ab8bd38786 0xf7482790351c62)) (q (w 0x2d447fb8445078a 0x10744c085e31bfe 0x4284300838d1a62 0x2bdc22b870f0896) (w 0x3be42cb438d85a6 0x4214820815782ae 0x251434c838d0b36 0x1c3c860845115ee))) (q (q (w 0x40c21c6c2d30c02 0x4e45984c2188a2 0x8041ed80a10136 0x1e8c3af846914b2) (w 0x182435a87e5065a 0x108420f871f0bc6 0x25cc20e8405080e 0x3fda210c8db1372)) (q (w 0x2a7e1ee8a9f0bc6 0xb4c57b86991acd 0x1d643e590969acf 0x428c82c8e790952) (w 0x3b9472081291ec2 0x2d3c17f904e9bff 0x5246ff8ea29cf3 0xf1473c8e3117a6)))) (q (q (q (w 0x178c5a8871f1fee 0x108454f90351ace 0x26f422589591dca 0x115c07c8699127e) (w 0xb4c57b84591c82 0x38c41e28c0a8843 0x2a7c5a88ff7206a 0x260420e8e790bc6)) (q (w 0x112c4ac84211a62 0x10861698af708ae 0x16846fc81571dc9 0x2bdc34c84210b36) (w 0xb4c1c689bb08a2 0x136426e819882af 0x10866f38954871b 0x2a7e337804f09c9))) (q (q (w 0x1f925e9c70712cd 0x43c3684c0b9c92 0x114457b4d31821a 0x8e411b88289acf) (w 0x2f4e5e989589bff 0x2a22718d0af1c81 0x38c2724c97d1b36 0x55c225845908a2)) (q (w 0x2204117883682af 0x8944af4ee19fc6 0x34fc7354ef99166 0x2d865b08e2a9a7f) (w 0x218a735c24f1e5d 0x3440d4faf843a 0x125c34f8c609037 0x3fde36f90929fc7)))))) (q (q (q (q (w 0x296e2588a5b0a3d 0x404e1bb854f0da1 0x2dfc00d854b16f5 0x15b62b681948a97) (w 0x2dee24584870b21 0x2ad2849c2e106b9 0x2cfa84bca690672 0x2ec61a46438c86)) (q (w 0x357c1378d88967f 0x1ab2851c4bd104e 0x14dc42050af8672 0x430e2848cc4a183) (w 0x3cb2862c5b5161d 0x13dc8514b7996f2 0x1cda796ca2f14aa 0xb415250c78d2a))) (q (q (w 0x191c2728b070642 0x20ba190c6610d6e 0x2ac2864ca550a0e 0x17d464b50cb8962) (w 0x283c17350cd9562 0x43460be876aa19f 0x24ba869ca2f02c5 0xa3c540490d921a)) (q (w 0x435e2d38862a1ab 0x435649790d513d1 0x3b926b4c1591ad1 0x9d473150d988aa) (w 0x9bc6c2826984d2 0x8246cd50db9b0a 0x437e2d38c7ea1bb 0x38c07483050119)))) (q (q (q (w 0x244686a8910a1c3 0x1bfc5e38bab0d99 0x9fc1fb8b08a1c7 0x1a0c28f4b09850a) (w 0xb1c17e9092a1cb 0x424e35a868d0d62 0x128a873c2410c21 0x35ca4eec9dd1312)) (q (w 0x43a6246848b0036 0x6540cd839d0249 0x43b634c80c8a1d7 0x43be42d822910fd) (w 0x20a2878cb3d1231 0xc42cb50f38a6e 0x85c41550f5806a 0x3a9c45750f78442))) (q (w 0x265a753d04710d2 0x8944b15047a14e 0x8944ac50a7939a 0x255411c883ca1f3) (w 0x83d932e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(20,886463599420017561080559157320),(39,7822338328240803946633),(42,8596975459854200217740),(56,1090000867430719627),(86,6457072074813548388382),(97,113813010899103),(99,927837191354318991),(100,1062978719843991756),(124,1425454),(153,136903694672053),(162,118477903405421912725274630),(167,716156463526002742),(171,9150620989088540336225),(178,963870386017198219),(212,711654509138894875),(218,1825580289944514897476308764278790),(219,6715331001493094449206),(224,102265185861787),(225,64080595611984007657504902),(262,1026942225236975816),(275,711654513233231905),(282,7084234350619175419937),(293,869295894763380881),(303,80273610948643),(306,282270278373146871828672757766),(308,614090803558139176332473483398),(309,873792345753075846),(310,873796743799586950),(311,124804368777350),(313,14905419600110310195234),(314,873791246241448070),(315,873793445264703622),(316,873797843311214726),(323,1026919682631073959),(329,1040450275608092807),(330,10847144907794660253702),(331,1058472916629209118),(338,819750800968704134),(339,1035929631336022183),(340,1035923583082487942),(341,128106460790951),(342,1035927981531652230),(361,9150666050926625734753),(364,10994736881380184383498),(367,972895730301067431),(369,9003074067446503940253),(371,837765199746654346),(372,1053937981860438154),(373,1053944578930204810),(374,1053944579064422538),(380,25942769225122153478127861994331950864809295323162),(399,8707921662516351344815),(400,8892371093802672767158),(410,13577348635934796931113),(415,11806461178465904492561),(433,1080969475564880016),(434,8412728728488423030978),(438,11289920815357093109778),(445,837769598330101906),(446,1089971177462849682),(453,1013428126947156118),(454,7416487435122425118868),(464,121508719665298),(465,1121523863249158325),(480,9150422813659485626426),(497,16712081601),(498,65288746528717261354746001),(509,1116998273120780440),(510,11806208971939372072977),(511,1116998273120706712),(528,8486466157489234174016),(533,247606446115881701997610811420),(535,64684505060910222651138134),(570,68916926151810173283926151),(571,75264635255000071962632344),(577,188030850195478),(584,14942313105852063088706),(592,1121528264047395029),(597,12027664488512367419398),(598,12027736546106405347334),(599,12027736550504451858438),(605,9187577560622870315189),(610,72846525446946367144100034),(611,1035941177416278150),(612,7626485626920758319577906935300162),(615,891425031574052344718489354278),(630,2028466291749516073564784185065478),(631,12175328519691929477130),(636,113263389532298),(637,1053955576194228362),(638,128656552321162),(642,819734304602578998),(651,136905372819687),(659,16175161520),(671,247617025176151133020431597584),(675,12470512453668838203410),(677,68917073721254765286047891),(680,117661972979858),(681,599232500218713724553526886600),(693,133605831123122),(694,65289853522512868277403784),(713,68916704763853643288092819),(728,9187505488733838868674),(746,74961665925842512922214550),(758,864778000343506977),(759,247616118703174372530829410332),(761,8412728729037172129949),(770,68916704736828746720600217),(781,194621209395299),(783,1121521666641903776),(784,16242229475),(785,16242262243),(786,29922832695026112912244742),(800,108202698242195238399959087),(801,9150666051479267909830),(811,3023207),(812,2271889873848535090615370251567138),(813,297137347494716228791800496162),(814,8744783633163631526082),(825,1117024664621465768),(826,1080992019110232232),(827,1117020816129196200),(828,1117024664621220008),(840,1121529913650462902),(843,269902968788123804504984715298),(851,1080994218401956011),(853,1042470036902331519248535846944),(860,31435871654542306642878486),(862,931039112868091513011654033446),(863,222109201236019),(874,13872496542212319518776),(875,1675403390463148084),(883,1117027414004367540),(913,14351864145614343323654),(914,15532703475857474396182),(915,14499438098204019736582),(916,14647012050793696149510),(917,14315123789751604543522),(918,2312442300355490579888528234397714),(919,14942159955973048975366),(920,15089733908562725388294),(921,15089887040847405711394),(922,3449143),(923,299615645646426766220542205984),(924,225319595993939682890541670414),(925,3547439),(927,3318025),(929,3481873),(930,3318037),(931,1121529913650028701),(933,3449113),(934,3514649),(935,3547417),(936,1292558934397468686),(937,3416349),(938,3383583),(942,1026944423119298713),(943,3547423),(944,14499591230488700059682),(945,14647165183078376472610),(946,14794739135668052885538),(947,3187043),(948,3187015),(949,136905506881720),(951,534854176828936409132123234440),(952,3186987),(955,19647258394225192691089440),(957,3481903),(959,9150548936445525671993),(960,3186995),(963,3055923),(964,3383607),(965,16624574905800796888285198),(968,3547447),(970,3579078225696647274521),(971,711649014735487006),(977,3547457),(978,3252579),(979,2028448957264014187361744988487686),(980,8412584596254762442891),(981,8966090515553747280019),(982,15052993570294320398402),(983,3252585),(985,3318087),(988,3383631),(990,3481935),(991,3514703),(993,465523393786755840861655188370248951742470),(994,3318099),(996,2810177),(997,3449175),(999,3514711),(1001,3383643),(1002,3416411),(1004,7564079388915934544008),(1005,1035908187906162790),(1008,3514721),(1009,1089951383434608754),(1011,1080944184179867760),(1012,702641815480746012),(1015,132506923311249),(1016,3449191),(1017,1400676115538296870),(1020,10551929440373620023313),(1021,1116991675178483832),(1022,9150675058121249792105),(1023,11142297321521979711530),(1024,1053922586415644778),(1026,3088753),(1027,11806907063417927303200),(1028,15705358563),(1034,4316799350066922192914),(1036,1044962121035997319),(1037,1089989317391147143),(1040,16926990841650492131713038),(1041,129757137559723),(1042,122408203798455938494070850),(1043,1040450275608486035),(1047,1053969320827805900),(1048,113812943519879),(1054,8265069192107898028065),(1066,684627416971264024),(1067,133606502006965),(1084,222109000089699),(1085,72846340947973834312057026),(1101,571996610281023758743960379530),(1102,9150404799260976144438),(1112,1117015867252736089),(1119,1121528813132128461),(1120,136905372827879),(1122,819735405792378934),(1124,837749804301860922),(1126,864771402066083904),(1128,1026919683100868776),(1129,68917073730254814762475673),(1130,927840490828922958),(1132,963869287847886934),(1134,80273610948698),(1136,1008886590141939808),(1137,36574286156372784414244886),(1138,16376537261),(1140,1612416774937829414),(1142,614091710584585833374241325254),(1144,1099011914909532372),(1146,132505983885488),(1148,7626800096939443895885715120914528),(1149,7896134288640320413774),(1151,972895730904776839),(1154,2150183023526277184971203076702218),(1155,972895731106570441),(1156,128655075008566),(1157,1080977172481187894),(1158,1080977172481572918),(1159,1044962120431968425),(1160,6288141257870824840332470433357874),(1162,1080987068085690422),(1182,8265105217604838694970),(1214,74962293182703809685160130),(1216,596745134348601777427153879072),(1230,15705161806),(1262,1080980472493310064),(1277,1080969473349263407),(1278,1117015866715603057),(1279,1117024664017289336),(1280,118761685925959),(1281,11142049619144025038865),(1282,3383655),(1283,2629919),(1284,1445673074652561430),(1285,7637843854910089724038),(1286,1364647868610920486),(1287,13892935819),(1288,9150621011627119288416),(1289,9150621011629736509529),(1290,69518842983037269615321177),(1291,9150593972441799458873),(1292,9150666047626010296409),(1293,10551947470165694996502),(1294,6420237140058287759494),(1295,1058459725644292241),(1296,1950094376537817120),(1297,2941215),(1298,1292568830941724704),(1299,3449209),(1300,3088705),(1301,1445722008624889912),(1302,36574286156377732283760672),(1303,118761685901447),(1304,1094503917638443206),(1305,8412692696941886718105),(1306,3383599),(1307,1697874653785276430),(1308,5030592235062102064729209459638304),(1309,13872496542763753201752),(1310,29319808829440772280672285),(1311,3088695),(1312,13893189647),(1313,1896081971361808440),(1314,36573843430029008950460454),(1315,36574286196931022469922886),(1316,1080950781651984414),(1317,16309330098),(1318,594245071879327059109264850984),(1319,3481959),(1320,15839617219),(1321,13893189703),(1322,127008023109834),(1323,1080963972637253686),(1324,14508844018487257410519054),(1325,118211393167499),(1326,68916594069877852527411339),(1327,13892804747),(1328,129206509478030),(1329,1116992773347090489),(1330,118211392708743),(1331,1094503917571096746),(1332,11806425149669892284448),(1333,1080949679992873053),(1334,2482463),(1335,13892698183),(1336,113812742332561),(1337,13892116495),(1338,8412683683694915035271),(1339,1523819),(1340,10552240204141474078734),(1341,1008911880251637793),(1342,8965991420966902775942),(1343,932354531118497878),(1344,11437526296992653131814),(1345,10551974489564368805902),(1346,837771247731761298),(1347,16375980203),(1348,16175161576),(1349,132506923385002),(1350,8412728726838417309849),(1351,1121523864993988761),(1352,136905506832562),(1353,132506923581642),(1354,19647258394216945615552526),(1355,123708548317337),(1356,103914385440826),(1357,136904298405921),(1358,1121530463808848073),(1359,4888595568657619472939853511205009),(1360,963850593868234838),(1361,64987179116067311202762888),(1362,55314591967526261657600136),(1363,1445708812874612768),(1364,133605830877365),(1365,36573843362457421347078166),(1366,707150362641645626),(1367,1026944423119028377),(1368,1026944424931295426),(1369,123705796796506),(1370,1445681871819423758),(1371,125906967806108),(1372,1445722008624758840),(1373,11843201539279130247199),(1374,19647073926779507122053142),(1375,2810167),(1376,1292563883072208918),(1377,1876188),(1378,2810143),(1379,26599578080260235488083990),(1380,3383639),(1381,3088727),(1382,26296202859679909463449626),(1383,1292563332980850710),(1384,1891538234929102862),(1385,9150593984536427307062),(1386,3514655),(1387,14315123807345938333762),(1388,1876156),(1389,29319845722916825407553568),(1390,14430003350),(1391,1062978718233223343),(1392,136905506963634),(1393,1094504467595583658),(1394,19647258394225192422604814),(1395,127008023109774),(1396,118211393167502),(1397,136905507012824),(1398,23879015370781403396653070),(1399,16174915760),(1400,2941271),(1401,1035947225669755014),(1402,255042247670909137507758366745),(1403,1917114),(1404,972895730502123655),(1405,15503745190),(1406,13208413754460270542886),(1407,19647110820264355939139598),(1408,1117015867454570701),(1409,14508844000472858901004302),(1410,118211795427475),(1411,16174620839),(1412,1121522214183026840),(1413,132505715417264),(1414,3481969),(1415,614091408168631960482851913922),(1416,74962034905761082697318552),(1417,129206173802669),(1418,127007485706375),(1419,931027632500050764523907579929),(1420,118211392684167),(1421,118211392954503),(1422,1116998273120780461),(1423,118761685803158),(1424,79172421296218),(1425,1695939),(1426,1035877396009836583),(1427,1035927975893524519),(1428,7969898772231695442056),(1429,1080981564823355409),(1430,113809588076679),(1431,58337054090517623562469515),(1432,2028404384168011861222355525255174),(1433,1693488165703065656),(1434,6862832853051513225232),(1435,13872496542762679066649),(1436,16175169585),(1437,19647258394225192691040270),(1438,1116998270905163831),(1439,129206509101195),(1440,13872496542762075086873),(1441,13208332681418425950255),(1442,15839232117),(1443,129207784038539),(1444,96718529974000387191210001),(1445,131955220938849),(1446,13872496541113814548536),(1447,132506923581610),(1448,134156593750236),(1449,1080987066475610142),(1450,7084261359569871495198),(1451,118211393175753),(1452,279794095952431733781381193750),(1453,19647258430258388293386262),(1454,15839494325),(1455,127007486189710),(1456,111229292818681574258958384),(1457,132506990731465),(1458,16175136817),(1459,1117025764334076084),(1460,1693488158186602552),(1461,1121523315305160857),(1462,134155184119995),(1463,7416487435123968778406),(1464,1080959577744744497),(1465,8855301948225745174700),(1466,909835989265530944),(1467,3023191),(1468,7896026205551489114135),(1469,14497276099),(1470,972895730905194646),(1471,1013428127551529110),(1472,11806208971389213605905),(1473,8412728725739107090582),(1474,1040449725315760270),(1475,118211594215559),(1476,8412710712439907877058),(1477,1080969473349509184),(1478,118211594494102),(1479,9150670557827942875336),(1480,9039931536143424225474),(1481,8412728726839155589314),(1482,7084401006900703273116),(1483,1085497268340605101),(1484,123709823377565),(1485,9187505493132019597506),(1486,8412692695292619317442),(1487,71333707672649395509747776),(1488,1697914241036337190),(1489,132506990420141),(1490,13872496542762007986201),(1491,299615645646426766220475121711),(1492,1008905284121591904),(1493,7084382990303103352984),(1494,75264635363109006095352008),(1495,1121523315976560841),(1496,1035947225669820618),(1497,151046518514938761147261861910),(1498,8539496118570289373311757392994342),(1499,1094498966211584147),(1500,15839469781),(1501,129206509478086),(1502,8560329705972183711912),(1503,133605831188693),(1504,12986944727638752886809),(1505,1121530462063894697),(1506,70428415467721786926940354),(1507,136905573990569),(1508,1400655221998616608),(1509,6715263390866586460175),(1510,1085494518957547689),(1511,8154384215269987958920),(1512,132505715466441),(1513,16241918016),(1514,29319845722898681519357974),(1515,10551929440923711389721),(1516,1094498968359362743),(1517,123709823656081),(1518,1099011915513651410),(1519,16926990841650492131688462),(1520,136905507045596),(1521,36574286084320138514333728),(1522,1445681871819456526),(1523,136905372786864),(1524,10551803340134145040406),(1525,131953878524016),(1526,1040449725517127830),(1527,7637843854910693818512),(1528,129207784562893),(1529,129758144356491),(1530,1099011914909311159),(1531,7261706826296608980219839304622159),(1532,16926990841650492131721238),(1533,1914087023150120998),(1534,10551929453568162258970),(1535,123615100291544634567647238),(1536,26599578134303431016497166),(1537,134156593627341),(1538,26599578080272879938953242),(1539,1090003616747077833),(1540,1085494518957400233),(1541,1589867979603378208),(1542,8855486620551492485288),(1543,1612416766616289350),(1544,117269494144196338226946082),(1545,122407096840658888262115334),(1546,55616491349509745386070151),(1547,8412728726288393060509),(1548,16242262202),(1549,132506923630797),(1550,8929233021562488823895),(1551,123709554892945),(1552,1982647),(1553,11437373169657520209951),(1554,13893189767),(1555,1094492921246490777),(1556,15101296729),(1557,1950088878576943126),(1558,10551893412126692425745),(1559,69521204589670402503540930),(1560,1085496717980852429),(1561,136129065361742300486356083748802127847430),(1562,129206508961931),(1563,927828391166722065),(1564,1121530463808970968),(1565,1058472370632253645),(1566,136904298954967),(1567,8966198612391372693708),(1568,819754099772031030),(1569,289712427268365146958739079202),(1570,616567590146598210915469172888),(1571,289712427268365160154757873716),(1572,13208413754460270772294),(1573,1121523315976634537),(1574,133606502310101),(1575,9187577560622870356153),(1576,66497856829283426775498896),(1577,1094503917571219669),(1578,119311374639250),(1579,9187573052624927908041),(1580,8892199937224012447774),(1581,9187573055373639614631),(1582,8634040080387332194393),(1583,132506990280809),(1584,9003074082841747325122),(1585,851278747542053002),(1586,1040450275608510671),(1587,96718234826095207838384153),(1588,1121530462130938039),(1589,86441553801710807428620317),(1590,990891984317841462),(1591,134155184021661),(1592,128656753656006),(1593,1099010266179010764),(1594,9187505488733100589209),(1595,123708816728209),(1596,1053937981860438159),(1597,1445722007819452472),(1598,299615645461891771489036132384),(1599,72846488039968136470396960),(1600,963853886832238615),(1601,40546382714877364928629657437309501462),(1602,102265051635847),(1603,129757137608891),(1604,57126209611323005865492512),(1605,1044962122311000233),(1606,26599578134303431016529945),(1607,1589872377649922080),(1608,8412728714190879137937),(1609,9187573055373639614641),(1610,8117409653533988520083),(1611,1053960524197888201),(1612,70730646913613846516662466),(1613,1292568831210225696),(1614,132506923172013),(1615,134155184070813),(1616,931027631725287513428106608672),(1617,1020159314553834893220843552800),(1618,103673506144330821719752736),(1619,616566683747399422821327765698),(1620,132506923532469),(1621,8117414157133615882380),(1622,118211594076231),(1623,118211594018951),(1624,14765400237),(1625,1062978719844114637),(1626,129207784546474),(1627,29319845722916825407553565),(1628,1121529913046163637),(1629,73450951463253438006657212),(1630,972895731106177177),(1631,1026942224498704541),(1632,132506990641325),(1633,1121528809910419486),(1634,1117025764334338265),(1635,128657290551497),(1636,11806353092076122865689),(1637,9187505488733570433170),(1638,1085494518957662409),(1639,118761685925911),(1640,4665518776298919826448509499408578),(1641,136905507012792),(1642,8966203116541158547657),(1643,132506990485703),(1644,132506990387373),(1645,1040450275608436886),(1646,1855580357618237472),(1647,132506721984657),(1648,1094504467595583690),(1649,133605831139541),(1650,133605830860978),(1651,10551947455322220896270),(1652,1117025764266959021),(1653,10551785325185745502233),(1654,127008761258150),(1655,132506990420143),(1656,1067481768171782315),(1657,16107651184),(1658,720655664502865969),(1659,13097638680886774136866),(1660,73450951463264434129584322),(1661,1040450275608019079),(1662,1089975025887764626),(1663,68916704772860842274398343),(1664,75264598451603160558043323),(1665,1085496717242679497),(1666,132506923507913),(1667,1103514414689624263),(1668,8892389114799325806786),(1669,9187564043225576104141),(1670,133605830910133),(1671,129207381868717),(1672,123709823836361),(1673,1085496717913694368),(1674,1090003616613032137),(1675,129757137608861),(1676,129207381745837),(1677,136903963140277),(1678,14462706746241732370438),(1679,132506721919145),(1680,134156593365165),(1681,1612416766616059942),(1682,1121529912375042229),(1683,129757137445021),(1684,1008893188419747873),(1685,1121523865061089449),(1686,1121528814138753193),(1687,127006680727726),(1688,133605830647955),(1689,7084346957107501006992),(1690,62569364433376045434011782),(1691,1089989871509561545),(1692,13872496542763753201720),(1693,41377150591097325750922362480007495854),(1694,851275998628765834),(1695,9003002005453882687644),(1696,702645114417979425),(1697,1121529911972421813),(1698,71032804572534009650282690),(1699,8670987639222433071242),(1700,67706930240854047609593887),(1701,968387732895309959),(1702,134156190752941),(1703,1008927826257715356),(1704,129207784562827),(1705,127007486197961),(1706,1103514961828012178),(1707,112736502093620529255030818),(1708,10551929453568162258958),(1709,133604757094517),(1710,819750800968704143),(1711,7969961822627082592394),(1712,14955153735230604675867090717352615951),(1713,16107626608),(1714,1026942225639629000),(1715,1917111),(1716,1094493471136538771),(1717,1589806406348177440),(1718,571996609764109550677930729494),(1719,16174669997),(1720,873796744135131270),(1721,8966135548799832473746),(1722,8486470663288824971407),(1723,8486470663288824971398),(1724,1896081971361939512),(1725,1080987065535692879),(1726,16616688737389691836617105506075492358),(1727,8523413684433464967302),(1728,684600475714592801),(1729,11806208973588706598929),(1730,127007485845639),(1731,1040450824827379878),(1732,1040455773166624934),(1733,13893132430),(1734,69823878766432928203858114),(1735,69823804979453883109982342),(1736,1099001468609331356),(1737,85765866643483),(1738,11031603344631304355874),(1739,977399330801049742),(1740,70126220865746935122444374),(1741,128107534688406),(1742,1445686270402904102),(1743,91277699765998297211592721),(1744,127008760782983),(1745,8486511180284925698087),(1746,1121523865128444088),(1747,616567892008974100318041473176),(1748,69823878811473872481214658),(1749,8412728714191080497305),(1750,136905372827849),(1751,927843787484307514),(1752,927847083938684992),(1753,1080987069697228864),(1754,8560109002096946831414),(1755,927828394320977935),(1756,1080969470195392576),(1757,279794095989311702333623812110),(1758,12617969311018801094687),(1759,7563957791726800871560),(1760,932325396946477086),(1761,1080987069696950302),(1762,1080987069697146934),(1763,160949132097932079029763121166),(1764,616555801939071663091001532552),(1765,26296202859679909463449614),(1766,1080977170870575134),(1767,7600923336362504347663),(1768,1089970077414260850),(1769,837768498281513018),(1770,1080966170452377617),(1771,927843785403801658),(1772,12281397278),(1773,1121529362552316105),(1774,864790096045736000),(1775,36574286124867380446691360),(1776,927847086019059776),(1777,73450914551752541345202310),(1778,1094503917571063974),(1779,8486466149785069477952),(1780,1094503917638443174),(1781,1080969473349656640),(1782,1860043827621675046),(1783,121510397894802),(1784,65289410570967669760229511),(1785,129207784399021),(1786,131947905630287),(1787,131955220553818),(1788,1116976276981891161),(1789,927843785403482129),(1790,1080977172750008378),(1791,684626314707607585),(1792,132506923630768),(1793,8412728725738905682080),(1794,73450730012249808406995078),(1795,1080977173152276544),(1796,131956429406352),(1797,896308694488260742),(1798,544755279439118145865691332752),(1799,129207381893308),(1800,136905507045564),(1801,7600878270131204579382),(1802,1099010266178748588),(1803,1080987069696835680),(1804,963883579619418198),(1805,131955221282960),(1806,6494015114102747308174),(1807,65289927304997658451706002),(1808,15101263905),(1809,1085497268139139241),(1810,1058471821681737932),(1811,1013431425616298014),(1812,133605831221461),(1813,13577348635934797389872),(1814,111225640025577860217970735),(1815,8892141388778314014750),(1816,864793393640513569),(1817,65289410570967669760229521),(1818,123709555220625),(1819,16241639454),(1820,869298093518282912),(1821,73450656274812013314064562),(1822,136905036882101),(1823,15704768542),(1824,12483543070),(1825,136905372410025),(1826,75264524628598618993664194),(1827,134156593750204),(1828,5030634339837428250003716873666710),(1829,1094503917571219657),(1830,7896161342680993431751),(1831,12483739702),(1832,1581110),(1833,65288783476248604570755208),(1834,7600878300365559554063),(1835,106115086639158),(1836,15772459214),(1837,16175112368),(1838,123709823377553),(1839,1008925627905581208),(1840,113810930253963),(1841,9150666051479267508390),(1842,8707921672960638042284),(1843,73450951463264431780536494),(1844,6862891406993494630427),(1845,15101075613),(1846,16174678189),(1847,711654513434615946),(1848,130302598029450),(1849,1117025764669620397),(1850,1089984369185931377),(1851,124806650757288),(1852,8892389113697934983342),(1853,9150548930945954291766),(1854,123615100178952994481725446),(1855,8412710711340798935190),(1856,123314603015258981706301506),(1857,136904030462136),(1858,8782877617357913024862267493269518),(1859,13208413754460270772262),(1860,132506654736553),(1861,8486430102296889712670),(1862,4464580488031405129753),(1863,9187577554575019221164),(1864,9187500971938058436776),(1865,1121521114201645228),(1866,123709554942109),(1867,1053941280395296874),(1868,1026919682631098536),(1869,8486430115490425069607),(1870,1974501),(1871,134706081046744),(1872,31435871654537908059422734),(1873,102264380407942),(1874,963870386016215063),(1875,1008893188151312417),(1876,810742502202146832),(1877,255032272593907155633241767950),(1878,9150620988537844391975),(1879,12322780866295170981919),(1880,100949106358957323512569887),(1881,11437373169657520111647),(1882,255041945144283802426570653710),(1883,11806425149670160719904),(1884,11806208974138932191257),(1885,7932973744041330139274),(1886,9187311814154826997899),(1887,8265069139324829949967),(1888,23878056036510077672480790),(1889,1094503917570834541),(1890,2398328957001978265617),(1891,16711983320),(1892,9187406391946964574286),(1893,972895731106341011),(1894,9150688561780017922200),(1895,123708548309145),(1896,10551749296938616569873),(1897,7895918079570966880271),(1898,15975317252734481530905),(1899,2373324208112046637570627813646370),(1900,747805852612901954708832616486),(1901,123617129618052973334986786),(1902,7896048723000072126550),(1903,74055672636498179599646886),(1904,864776900026572833),(1905,1058470720894754958),(1906,14362820694),(1907,127007485730951),(1908,6490985156112635803088851235635232),(1909,8523413693231168536719),(1910,1067482318196007054),(1911,11806929638040913018928),(1912,15100780697),(1913,129206509478058),(1914,1085496716705767594),(1915,963817603619627039),(1916,1031429878388105249),(1917,1094498968627724434),(1918,132506654941360),(1919,117570471175457090184601610),(1920,132504641413265),(1921,68917073743771113484451993),(1922,132505983754416),(1923,1022632166377712273343293677590),(1924,71032804608565555246940348),(1925,1026944423118971025),(1926,557139513063134447441856102432),(1927,75264192587193745604542617),(1928,14765433011),(1929,136905372541104),(1930,120960843423932),(1931,136905506914492),(1932,1085489020795371696),(1933,11142765776697263734822),(1934,9187505493130475733149),(1935,8892398121998244970690),(1936,1121529913650503862),(1937,75264155630643103404998742),(1938,73753441132027985081565330),(1939,1360184397399375886),(1940,122406174417886809864421391),(1941,133605428469948),(1942,8671010164919097745602),(1943,15100805277),(1944,1292559484488859662),(1945,132506990272657),(1946,129206173704365),(1947,8892294512816187121750),(1948,15839207605),(1949,11807001702232020680736),(1950,75264598415557869253886109),(1951,132506923180201),(1952,1094503917570941109),(1953,132506923622569),(1954,113652751966364216383176756),(1955,128657223270486),(1956,132506923278509),(1957,16175161393),(1958,9187559541273404022956),(1959,72846377841457033391915177),(1960,599235825465752493527372775618),(1961,123709823328401),(1962,65288746582760457151651976),(1963,11142189231282564972561),(1964,9150404801458388541468),(1965,14206428078128464511811598),(1966,6383294111765278867592),(1967,65587804796810836253736992),(1968,2398346971400487747601),(1969,1090003058870198351),(1970,1080992560543703119),(1971,108202661326189092844003375),(1972,9187573052623585460403),(1973,1049431081818857606),(1974,1089984369185931361),(1975,3579078226246335963158),(1976,1002758937318736161087940681743),(1977,26296534923593984359268377),(1978,75264635291046463315312792),(1979,68916594038347704447410317),(1980,10551893420373096783894),(1981,86441406191725022686732313),(1982,136903694655641),(1983,1121529913046384852),(1984,8929305058262517162031),(1985,1982698),(1986,71032804635587153480974530),(1987,16174653585),(1988,1008910232930549856),(1989,16617053857906804222961999335368351754),(1990,8892357563211104788625),(1991,128657893621851),(1992,133056612122702),(1993,23878683284360327426474001),(1994,136905372827817),(1995,9150404794861318774800),(1996,792356585258722879859044245536),(1997,1117024657037074511),(1998,596758430023459518457370312736),(1999,7600923328665922953231),(2000,1080949679992332315),(2001,247606446115904219445924741148),(2002,247606446115881701447854997532),(2003,1916995),(2004,15975290212992829071374),(2005,129204428341338),(2006,4316911943906366947368),(2007,7600743148397011410975),(2008,1085497268139008167),(2009,963870381855465495),(2010,15571148995),(2011,41376846295519754980759256396637257864),(2012,240186664156269352916145717279),(2013,8596943934656338837640),(2014,2028401911008532970001525452849180),(2015,8928926755895965884507),(2016,48362825760364177378099336),(2017,8117346603139205382289),(2018,7637672708777528352904),(2019,86871888846983),(2020,1103507265045233832),(2021,102265185853575),(2022,6863008500583537827867),(2023,129205704016046),(2024,66498483964537087903039633),(2025,55617266144289887205113992),(2026,8117382631936224346265),(2027,1468229559387742214),(2028,9150643472447429812271),(2029,132506654679185),(2030,8264983604474263158880),(2031,129206375235754),(2032,45639348037424201655902222),(2033,9003069579242119995586),(2034,1080966171660509242),(2035,1612413468081176614),(2036,16376242364),(2037,113643491624268673533354039),(2038,8154420235271450837128),(2039,16108044400),(2040,9150512902143969075257),(2041,74960116241692341310070841),(2042,1080977172749623354),(2043,133605092925618),(2044,1121530463137374361),(2045,103915124400186),(2046,8855364995871413698657),(2047,7600761173241754034209),(2048,68915413320603656676008073),(2049,16174784685),(2050,1089984367172657249),(2051,71635238106271946609098888),(2052,8523413675636834746439),(2053,65288783422209257534333078),(2054,864795036599402524),(2055,8670834472299445149760),(2056,8412566580757546819752),(2057,1094498968694874259),(2058,1026919682966642856),(2059,1049464069583937707),(2060,6862891410292029530143),(2061,133056612188246),(2062,124807523311784),(2063,7600896314764337471503),(2064,16644915320),(2065,15705358438),(2066,8966144558197707735208),(2067,8264843959342521901081),(2068,75264635291042613279785112),(2069,8855301930079440609313),(2070,16241868891),(2071,864774697848676383),(2072,1982650),(2073,711652310518341665),(2074,12483493912),(2075,16241590296),(2076,98967590600794),(2077,711654513232846881),(2078,8855473044873370263623),(2079,9150512885652569923662),(2080,9150422813660022513722),(2081,1094503917571096749),(2082,86441553765677612363145245),(2083,8265069192108837552161),(2084,927820694115704847),(2085,8855139800492855271457),(2086,75264598415575460902961320),(2087,8892389113697733558444),(2088,75264524430413293931511944),(2089,8892384612848831684784),(2090,113812742217867),(2091,1058470170803527819),(2092,13825949774),(2093,564558995374124356240726499467),(2094,837701418608730139),(2095,837755296490446875),(2096,1035941171577012321),(2097,10552240204141474078742),(2098,8855401009271242760281),(2099,134156727894211),(2100,9150512881256066572303),(2101,111230326070529735120338992),(2102,1067478468093370536),(2103,128655343943704),(2104,12483428368),(2105,9150666047630171045977),(2106,10551947454772330766350),(2107,36574286196933771584536624),(2108,8486466127797655748697),(2109,1035907086716551247),(2110,1053921485226065999),(2111,8928926776787827171359),(2112,15436562534),(2113,73753441172564230421250216),(2114,9150593984536695742522),(2115,128657894359136),(2116,13208765039629923311714),(2117,6494033124652764766344),(2118,299615645461891771488432029721),(2119,864778000075071521),(2120,4543735173391625679787588941078664),(2121,72846488553454368816849040),(2122,7084387477404552478753),(2123,34154552733070276633559054),(2124,129206508986507),(2125,16242032718),(2126,837753101695328313),(2127,3772904556625328925880093459734560),(2128,12886425664),(2129,69823436044572409723961478),(2130,56825306493165181198278796),(2131,8634085138372831223839),(2132,8486367051903113371681),(2133,55616380669045303061651592),(2134,58034269170230913495998497),(2135,13577312604388730609711),(2136,7416311777693990502540),(2137,16643981371),(2138,16644522104),(2139,6494015106405159256204),(2140,5030634339535196795100059580096706),(2141,720655664368648207),(2142,74962330125735402235445422),(2143,9150670556728431075526),(2144,79172421238863),(2145,9150675052630604619979),(2146,5030636815717433020278272664699074),(2147,586820152796741659992583954464),(2148,1053969321230524623),(2149,68917073748280761298510018),(2150,70730573176184844899180738),(2151,932347389125427371),(2152,9187573042174869315735),(2153,534855084371860353594118299794),(2154,6288141257870824601636739226157103),(2155,7600743172038122463310),(2156,14362599510),(2157,614090803558053607940425924746),(2158,1049456924167512223),(2159,596758430023414470365864525849),(2160,61661120461090940959932552),(2161,616567893005251421378190950552),(2162,1067482319538479302),(2163,1013430876934234265),(2164,133603750527158),(2165,534854175943384603354314457224),(2166,1085496717980844236),(2167,6862891440529069260833),(2168,9150449851754151936057),(2169,684626315781464088),(2170,118761685377159),(2171,702640711069343775),(2172,864744460809150495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576199,get4 s2576199 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576199 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43ee420823912b1 0x22da87cd0f91159 0x85c44450a7a14e 0x84c45150fd915a) (w 0x214287fc88110ba 0x36044ac4851843a 0x40ae299902a9b03 0x35b2880c5331281)) (q (w 0x8744a94d6d87a6 0x3ae40978a08a207 0x38963158e24a20b 0xb5e42082d71f25) (w 0x37fc43482331085 0x3e4e87c89b69bff 0x441e1ac83532071 0x23d2884c50d171d))) (q (q (w 0x34aa885c5071e6a 0x37dc4db4d2b8cda 0x443e7cd89d2a21b 0x2eb2888c54f06f5) (w 0x18fc3654bad9d8e 0xfb488851138df6 0x31a437f86cb0d9a 0x4446889859098d3)) (q (w 0x26da428c21710a1 0xb9c34751139bea 0x445e29989d2a22b 0xc8288cc32d1e31) (w 0x198425b864705be 0x447625c8a74a237 0x2ef288fc40115ed 0x18b6315827f0c5a)))) (q (q (q (w 0x44862ff849712f9 0x256c4458217115d 0x3a7465f45ed8bda 0x4243685123a236) (w 0x802892c5951ae6 0x52c0ca51279582 0x1ec46e51298236 0x344c86e8a88a257)) (q (w 0x44b64098f44a1bb 0x18742868ce30bfd 0x90c838512f99f2 0x43744e085370c2a) (w 0x26ec55889950802 0x248c1e79126a263 0x165c14482df0252 0x271430e84b719da))) (q (q (w 0x1d546169070a267 0x119481a8799183e 0x44d620083cf220a 0xcb409480a71529) (w 0x115c2938d9b01f2 0x307c81a51379512 0x73c378907102d6 0x1d4c5138c2d20c6)) (q (w 0x1e643cd879d0eaa 0x364c211840108ca 0x307c29b907082d7 0x19340b583dd206a) (w 0x44d449191371382 0x22b46c99133137a 0x17e444484232262 0x27144ac89b71562))))) (q (q (q (q (w 0x178c38789bb132a 0x353a0b5d11f0802 0x25f46fa4d4f892e 0x17fc24f870f132a) (w 0x44bc6a78c2f0ad2 0x44c60b58601223e 0xa1431586311e49 0x3aa792c459197e)) (q (w 0x66c0f48b1d16e6 0x13422c8aa308b6 0x37e44c04aa382a2 0x340c66b8cbb0c0a) (w 0x41646fa849b0d32 0x178c6b48f250e1e 0x17f40b5911f0802 0x1c3c4dd4981a262))) (q (q (w 0x2a5404b9070a267 0x10742218129220e 0x335c65d832d0b2e 0x265434c8d030a4e) (w 0x26544ac88ad1bea 0x10048998cbf0e1e 0x5ac89889810bfa 0x58457c416ba23e)) (q (w 0x2be634c8b8e9303 0x17fa898c34d0a4d 0x2ac461791090ad2 0x1c3c30a89b6a267) (w 0x222289ac16b0422 0x1c3c89bc9590462 0x8d289cd13502d6 0xb141ac819d1bfe)))) (q (q (q (w 0x7ac2228e770586 0x340c2938cbb0886 0x1a640648e250946 0x17ec2fe86010422) (w 0x3be46b48f24a277 0xce42314d69997e 0x37361128dcc9e4b 0x360487d8aa321f1)) (q (w 0x44e489d8d690e1e 0x84488f8401226a 0xee4871416b82d6 0x202430f90d10d9a) (w 0x1dac55886651b36 0xee636c86fb1d8e 0x2fa2551c6d9189d 0x22b4211c4231936))) (q (q (w 0x82438789591112 0x366c30f81290422 0x1b6437d8ec71562 0x111a5f4c76b078a) (w 0x3644106839b1626 0x1b642008be91a9e 0x2fa62b4876b1d8e 0x8d66ff823512b5)) (q (w 0x37da627c70f136d 0x36066278d698e1e 0x2fa42fc8cbf0cd6 0x1dac88f8aa3178a) (w 0x5ac36c86fb1d8e 0x344c239852682d7 0x33e42fa8e252266 0x39648994be98d32)))))) (q (q (q (q (q (w 0x1a6467c8be91a9e 0x185412b8e1a97d3 0xdc6bf42578802 0x187425b8ced0b2e) (w 0x447c5f482569c37 0x447c5f48d8102d6 0x340c251425782d6 0x32ee34c8e251976)) (q (w 0x17ec22085f91b02 0x447c0b582570bfa 0x3606097912684af 0x18fc25185690b21) (w 0x3844404850d0cca 0xfb473b901d1a9a 0x3b1c37d8bc718d2 0x5ac12b86d90ed6))) (q (q (w 0x16d4558416b8802 0xfb67ff895484af 0x31a66a7912f2211 0x95a7ffc70b13b1) (w 0x115c4914ab7956e 0x44ce5318468a1f7 0x44d668485fd18d1 0x95c4db911f1bea)) (q (w 0x5ac38789bb132a 0x182481583eca273 0x8ac88c8adaa057 0x26dc2f1859b1112) (w 0x1b642b78d91083a 0x44e42df88670b6e 0x37d289ec95902d6 0xf3487d513f87c6)))) (q (q (q (w 0xce43d180f91992 0x40ac56d89c10fca 0x10742cd8959227a 0x16fc43388890456) (w 0x15bc6c8870f136e 0x44e42db85e30db2 0x26544db913f02d6 0x5ac89c85b70e1e)) (q (w 0x17f47128cbe8457 0x44e42dd911f0456 0xefc56e416b82d6 0x123424590e90da2) (w 0x21da0b5c40102d6 0x43fc42888530452 0x44245c98cd08457 0x16e430a48519cb2))) (q (q (w 0x39660d38cea99a3 0x21d444b88bd1266 0x43fe0d38a58a1f7 0x20ca89cc28f15c9) (w 0x387a89ec847051e 0x15a473f4e1f9d96 0x1da42574ecb8946 0x146c608812d0a5a)) (q (w 0x1d7c3dc91331ef2 0x18243f287dd0f46 0x230c05388590b5a 0x4a4656412d924e) (w 0x32b60dd826e9823 0x319a89fc2e90835 0x247c4318237154e 0x2a9e4cb8955133e))))) (q (q (q (q (w 0x191a656c1bd1959 0x4bc4145141857a 0x92478e51439066 0x15a42b78c2ea28b) (w 0x2ed61e78bb4a28f 0x45264f4828f125d 0x2f1c6d3514b8672 0x369e2b485751a86)) (q (w 0x449a8a6c5751759 0x33b42cb82890252 0x20d28a7c61d096e 0xd340948a95012e) (w 0x149c724841d065a 0x228449d89451976 0x1ccc8964e4988b6 0x109c2128a27051a))) (q (q (w 0x4414146c759224e 0x85c1e78ceb025e 0x216c60f8dfca25b 0x39244a5864d225a) (w 0x69c10b914f128e 0x231c35d845b1142 0x253c1e78943127e 0x453e86e845c9c93)) (q (w 0x11a46fe8c1f21dd 0x193419c8bb50f3a 0x251c147914f1296 0xf3c72480f91c36) (w 0x24d443f8917129e 0x3943aa8cdc9c93 0x43d40d38ceb1ce2 0x9644508e111d7a)))) (q (q (q (w 0x82423b83f702c6 0x153c10890d110b6 0x366c2718bc50c3e 0x1dac5e186fb078a) (w 0x24d472486d918ae 0x17c42fa8917127e 0x21fc4a282571562 0x315e0b58af70bf2)) (q (w 0x24ec41a8be91ba9 0x35347484be982d6 0x1b64348876b1786 0x2bdc62b8e3517d2) (w 0x25142fc8ab104ae 0xf3476a4be982d6 0x216c3f2841d18af 0x15bc2df86091b22))) (q (q (w 0x21fc11885e30b36 0xf8c7f24cdd9282 0x39266348fe49bab 0x5ac4a0893b128a) (w 0x39c48a385fe9ce3 0x2bdc5f48d4f225e 0x24ec66a8fe49ce3 0x33560b58945197e)) (q (w 0xcb4302904115b5 0x149c66b913b083a 0x24d42f186991976 0x251465f85fb0bfa) (w 0x5ac49d8fe502d6 0x11741a48ffa8c0b 0x24ec7f28cbb0a4e 0x252c84a909e9d23))))))) (q (q (q (q (q (q (w 0x3e42cd91351466 0x253c748845b0c0a 0x17f44a285fb126a 0x2bdc7388cd5128e) (w 0x18160b58be91282 0x39268a38e490bfd 0x3f9270dce4b1c35 0x250457b893b1976)) (q (w 0x5ac2fd85fd17d2 0x18163028e710882 0x384479c8f49088d 0x33743b58bad0d32) (w 0x337649a86d91a9e 0x16c437d866b1fc9 0x251466e85fd197e 0x3c8436c8941122e))) (q (q (w 0x33746ea894099bb 0x24ec5f48af70c0a 0x95c88d460582d6 0x26ea316c62d1562) (w 0x1c2c4f34be99ffe 0x2d24385884899bb 0x2ad45a44dd58f3a 0x69c6c04e71866e)) (q (w 0x1c2c44888b710de 0xe2a6c0ccdd051e 0xd9c09486cd1a0e 0xa3c39a8a810762) (w 0x360460f8cdd1baa 0x844404845301f2 0x3de2683c3cf0c2a 0x39c44204ac19582)))) (q (q (q (w 0x2b040978867183e 0x22b44de80a7051e 0x114c07c83cf1a0e 0x258a683c6150422) (w 0x37564ac8d818e16 0x11546ea8d072041 0x2fa412b8ab1133a 0x18b630284530c5a)) (q (w 0x18b4484c9091245 0x22446dd89ee8c5b 0x22246dd89c09a0f 0xf3c0538d070e16) (w 0x3e422a8dd51c7e 0x12dc2cb812908a6 0x2fa455882572042 0x2424302862d133a))) (q (q (w 0x36ee12186149a0f 0x44b44378c1f20f9 0x279c4f781a70c9a 0x239c4eb8891116e) (w 0x40846c086bb0e16 0x25c1a18afe93df 0x312433e8e2a9ce3 0x1e7c28c8a05161a)) (q (w 0xf3c8998aff0f32 0x20546bc87588a33 0x19f60978821040a 0x5bc6bcc74b0f39) (w 0xfc212811508ca 0x28c391873d0e56 0x146419e83410cfa 0x44b40d081a31ce2))))) (q (q (q (q (w 0x236c4dc8867025e 0x27143268217079e 0xfc60f90c0807f 0x256445689bd1382) (w 0x11544f78889137e 0x3e9c302816b0d76 0x132c12b899d0c5a 0x24246838be91562)) (q (w 0x4562298900807f 0x27405181370e61 0x16ac67382010f5a 0x27343aa81a70b52) (w 0x1e6447389d7116e 0x31fc19684690e16 0xf3c27f850d11ea 0x4f409b8c32813b))) (q (q (w 0x1d541008ce70a5a 0x3a5a0b7c1a70f32 0x119420e8d211d12 0x14d44248f8d02de) (w 0x239c4eb88b7139a 0x15d47fb83730e16 0x115404e85ff0aaa 0x224204ec3cf1f4e)) (q (w 0x3604810809d0e16 0x181422a85ed17d2 0x210204ec99d007e 0x3d141bf8535220e) (w 0x12443ce8811144e 0x192c2d585a908d2 0x23d43588c7f065a 0x26e44b984ff0a1a)))) (q (q (q (w 0x1e2466783ae82df 0xd9c4e283cf0f32 0x34847449038867b 0x11a4232832d083a) (w 0x3fdc2b78373067a 0x5bc2ff85690aea 0x27144ac89b7079e 0x11542f6899d013a)) (q (w 0x27601f86050d76 0x3d920b7c4550c09 0xcf68898f8f0e16 0xfc04e8491933a) (w 0x16a43d3409d9212 0x1824052809f01ee 0xc6454083b10ca6 0x28d43c48bb50fc2))) (q (q (w 0x11a43cc879d0f42 0x258a28cc3cf051e 0x4482316c8910462 0x2744048ce317d2) (w 0x11542f6409d807e 0xfc04e84908ca7 0x114c70d84a2807f 0x33e467185f50c5e)) (q (w 0x276302861d225e 0x10d4544866f1ced 0x214465d80c90862 0x12462f885f50d32) (w 0x29a433ecbb50f39 0x266c326891f1d36 0x267c12b8e210e7b 0x26644aa89a31fe2)))))) (q (q (q (q (q (w 0x193433e84689023 0x279419c8ff3051e 0xa1413f828313aa 0x17c42fa8ab113ba) (w 0x27a46cf884a850b 0x21463268bb48cfb 0xa3c42890690631 0x1e7451a867d20f6)) (q (w 0x2cf45b884690f32 0x16d407c8ecf1b76 0x307c5b8867c9203 0x4bc3ad88710ef6) (w 0xa3c0538ac119ce 0x224c4f488b9079e 0x22d233ec0f913ee 0x2142447c88f208a))) (q (q (w 0x1e743aa888f051e 0x223e1e78a690f32 0x22f475680a70e71 0x19f419c888f112e) (w 0x19f62da80f91202 0xa3c53488510f39 0x27144de89c1079e 0x3e440882850cfa)) (q (w 0x274302849108a6 0x4bc5604285807e 0x2cf442e88a30cfb 0xa3c5c58c1f1b76) (w 0xa144af896104ae 0x124422980f91022 0xa1601f809d0c0a 0x44ca282cdbb0a09)))) (q (q (q (w 0x1d543cc890d183e 0x141444f80a719ce 0x246449782570672 0xa14491892910fa) (w 0x124422980f91022 0xa1601f809d0c0a 0x124643b822d1059 0x17d471282570c29)) (q (w 0xa1601f82850422 0x268c7f8873d133d 0x10942d48a4c8a0b 0x1f7c23286090a5a) (w 0x43d45e747398f3a 0x1cf62cb84c7005e 0x1cf42cd88150ddd 0x43541d8812901ee))) (q (q (w 0xcbc39c8a270e6a 0x146419689fb0666 0x27a44e783cf051e 0x276c47589871126) (w 0x141427f85e313ee 0x14661478bb489ff 0x29a44e58a110f3a 0x445c39cc3cf0a66)) (q (w 0x14146a7816b09fe 0x127c6348505122a 0x451c22985ff01f2 0x353c01f809d0c0a) (w 0xfb44cb44ff850a 0x224c11889ce87db 0x181432984fe8e7b 0x31a46dc44ff850a))))) (q (q (q (q (w 0x257c6a791470bfe 0x27427f895b12aa 0x26da01fc285007e 0x29c71f42859f1e) (w 0x11a43cc8a350632 0xcb477e44ff879e 0x1984323828909fe 0x267422a9021096e)) (q (w 0x267419e845301f2 0x10dc56c8cbf0bf2 0x4b219ec605007e 0x3104891837f0b7a) (w 0x3bf41ac889f0d4a 0x32fc2be845516c6 0x24cc319843715b2 0x114c07c85351066))) (q (q (w 0x295c2f185f9124a 0x247c492892d09d6 0x18142fc833d1246 0x366c35b412d807e) (w 0x13fc560832d0252 0x3e445b89e7051e 0x3aa19ec3cf08a6 0x1342a7911d2256)) (q (w 0x210473f8867048a 0xcb419b8129025e 0x22b414784ff1582 0x115419e870b137a) (w 0x2b6465f85fd079e 0x408422980f9086e 0x1814096803f133a 0x4562828114867b)))) (q (q (q (w 0xa147cd87391fdd 0xcf408a845301f2 0x4b401f86050bf2 0x1fcc86a41159212) (w 0x106c3f583670c36 0x15c17281bd0e5e 0x44742cb87e7094a 0x39fc438854f0b7a)) (q (w 0x4a4097813d026e 0x27a445c828f1582 0xf3c39c88eb130e 0x443c48a867b0d76) (w 0x3e470d850508aa 0x17f408a8cbb08a6 0x2b6465f85f90bf6 0x45601f8605086e))) (q (q (w 0x4b614282251c7d 0xcf64e982251179 0x13fe4928225113d 0x45430284550259) (w 0x2b42096c03f0bf2 0xa3c19c80a710a2 0x37344e589cf115e 0x32ec22980f91c36)) (q (w 0x411c19e84ff025a 0x2b6465f811508aa 0x181421b85fb0bfa 0x36e208ac03f0bf2) (w 0x10dc2fd85fd1976 0x36042fc895b12aa 0xfc08a89590c0a 0x456147867c807f)))))))) (q (q (q (q (q (q (q (w 0x4b6437870b10cd 0xfe3028449007d 0xee2282cad915f1 0xb0c64943b98b6e) (w 0x19f65a58d7a8ca7 0x369a39cc4530c09 0x388c66947f38ade 0x202457088d10cda)) (q (w 0x3ac33e48119182 0x166c5b982c9154e 0x1b643338bc719a6 0x3e2233ec25b01f2) (w 0x214621a84311ffa 0x19f4404840f15c1 0x143c0b7881110a2 0x17fc38b8431086a))) (q (q (w 0x178c58487f31b22 0xfc1dc86d90c0a 0x40446c8467d8e72 0x1814404914715c2) (w 0x1ce66a7803f0db2 0x10d43f9ce772099 0x1ce488885691b22 0x3b1c3b58bc707de)) (q (w 0x18141dc867d0b7e 0x106a1dcc03f0db2 0x38440b186851f8e 0x187c86884770412) (w 0x2f146cd854f1ed2 0x18142db8ab10df6 0x1a44315809d0db2 0x36e2104c03f0772)))) (q (q (q (w 0x27ec70b8d4115b6 0x2b9233ec59b154e 0x256c4e5828f1bfe 0x19f239cc9fb124a) (w 0x3ea4451467d80aa 0x2b6c3f289591102 0x27ec6db87392056 0x19f466982c901d6)) (q (w 0x17b412d8f950ca6 0x2f1c2cd85bf02de 0x10c421a850f1cee 0x36442ff841d0e2e) (w 0x3e41048d4f228e 0x1b6430285e308a6 0xfc1dc8691013a 0x7ba04ec6050892))) (q (q (w 0x5e40be826d037a 0x438c1bc8d9b223a 0x3854404830b15c2 0x1bec332866b1e7a) (w 0x1b6421b8ad90b62 0x77402a8e0882df 0xfbc5b9841b03a6 0x1a1473b845306e6)) (q (w 0x2f0c0b786910d42 0x1bec33585f91e7a 0x32fc36c85fd0b62 0x3404224843715b2) (w 0x2742fe85fb0bf2 0x37f201fc605007e 0x114401f40559b76 0x10747f0409d95ee))))) (q (q (q (q (w 0x37646cd901f0422 0x43746898cbb065a 0x115c07c85271512 0x307c1ee885a82df) (w 0x1d543cc8dfd08d2 0x407c10b81a70406 0x252c19c80551142 0x17c455b8ab102de)) (q (w 0x24d449f89450bea 0x115c07c887f129e 0x1560b5803f013a 0x25046a7912f1c91) (w 0x24ec4a2809d00aa 0x193451c405582d6 0x216c84a894b07ba 0x260488e859b226a))) (q (q (w 0x250466a8157128e 0x1542fe85f9197e 0x251404e803f0bc6 0x11440b5894f126a) (w 0x1a646774055807e 0xfc2258054813b 0x5ac385893e80ab 0x2bfa0b7c16b1292)) (q (w 0x57c19c88a1203e 0x366c877894b0252 0x1bec1e283e90cd6 0x1b6455b8ab10ed6) (w 0x2cea0afc935128a 0x1a3c196901f05a2 0x5f628388f508b2 0x252c5d683391ebd)))) (q (q (q (w 0x17fc20e871702fa 0x44bc11891471b22 0x21fc0af89411a9e 0x5ac49a86d90bc6) (w 0xfc0b7845701f2 0x34946e9415f80aa 0x1d1c65f85b11786 0x57c4a286d90bfa)) (q (w 0x15401f816b02de 0xfe01f84510896 0x1224385868b1309 0x1b2c3888055891a) (w 0xfc246848b12ea 0x57e87b8490807f 0xfc61791470aa5 0x23c144832a82d7))) (q (q (w 0x11a410283b1065a 0x5be3d1875f0f22 0x29c0bec45701f1 0x82622788ba83a7) (w 0x128c185c48d20cd 0x2b0c5f086d90d46 0x124661587f68773 0x154e7528b79113d)) (q (w 0x2a12302c45504b1 0xa3c3c543b5876a 0x1b6454e83b88cfb 0x1b7416190248773) (w 0x19ac18386fb0e02 0x1ce67638f131b5a 0x1b3a34ec69d172d 0x1b6c2b486ff1756)))))) (q (q (q (q (q (w 0x204656285868f17 0x1ce2428c4a90b0d 0x23c43158ab11736 0x1b6418585f10bea) (w 0x1bec3358ab08e73 0xc2c39c85b71d8e 0x372c45447398db2 0x24aa43bc993123e)) (q (w 0x223e4d688b51b96 0x39a247ac8f50945 0x26b2480c2011436 0x243645589211d56) (w 0x8124c0ced3107d 0x25410249cd812e 0x2776018881a93ab 0x3e24f3d0f52145))) (q (q (w 0x1ec0f849ef88b6 0x28e650382029437 0x23fa0d2c1a51b06 0x114449848ff82c2) (w 0x295e6cd8674949b 0x254542cf310409 0x144428681f8953b 0x5fe2e884a302fe)) (q (w 0x158e2b180ef0f4d 0x1e9e5348d7902e1 0x17c01382b31af9 0x80c18c831701ea) (w 0xe243af873b040a 0x9c02f8730956f 0x80c18c831701ea 0x29c3aa8a351ef2)))) (q (q (q (w 0x2b463718c38958b 0x2be6460830717cd 0x119a15cc2b90cb5 0x196e3d18469156e) (w 0x4ac0b880ef0401 0x4ae29389f481df 0x22ec55bc4552061 0x3faa5a5c2251613)) (q (w 0x42c465f4b798c96 0x253438789c29717 0x25365a589670892 0x8444a6861313a1) (w 0x2e5e0d882649697 0x25344e882111e5d 0x2eac83f82089757 0x2eae2e48e348413))) (q (q (w 0x22545d582151099 0x22ec5a585f91562 0x26344f08209089e 0x2132104c94d13a2) (w 0x22542e4822d183e 0x26344f085f91562 0x8244b3894d13a2 0x2f0e1e789309757)) (q (w 0x62e0f8818b01d5 0x2eac5a54bc5810a 0x8a42fc88949697 0x8244b38b4b10e6) (w 0x2744309894d13a2 0x1ff2104c211129a 0x14e44d084c91dce 0x14f442685330a76))))) (q (q (q (q (w 0x27e44c58759144e 0x15c464f90309697 0x2f3e22a88ba9757 0x106a615cd091ec5) (w 0x1c7434386e70732 0x17942f04c33998a 0x1d5c5a587d50a86 0x67c0dd82030fc6)) (q (w 0x27d40478c751866 0x1e54684852510e6 0x8244e18f8309f2 0x40c421b84e70b36) (w 0x128c26c8ab71176 0x383c4c689e11756 0x26cc81884371f06 0x39144fc454393a2))) (q (q (w 0x1e6473a89f5162e 0x27343ac8755144e 0x166c4c689e11342 0x3e0a3eac131109a) (w 0x201c5d24b1789e2 0x1d643aa8a270f32 0x17744e1480787ba 0x201c65287f90b06)) (q (w 0x2c5c5cd89f907ba 0x259c43981310faa 0x9341278249109a 0x26344d985430c26) (w 0x2adc45d859b0412 0x16dc861454393c2 0x1f564c689e11726 0x14944d08c2b09f5)))) (q (q (q (w 0x27441048205011e 0x142425184d90faa 0x328227dc98d13c2 0x1d643aa8a270f32) (w 0x201e3cc8ca28ff3 0x115c5858f811225 0x2c5e1048469065a 0x1c742f784372059)) (q (w 0x182436985010ac2 0x1e8451387e10dde 0x4bc4988b170f3a 0x277c1ee87f909f6) (w 0x166c0e482091316 0x1f544e88ab71176 0x2eac25184cb13f2 0x33142848a3310e6))) (q (q (w 0x13ee2a1898d13c2 0x5cc010805b0ac5 0x1d3c541820102e2 0x377c40f85010ebe) (w 0x1b4c1e9812f0dde 0x1104225871d1262 0x132c43984fb12ce 0x331428484a31466)) (q (w 0x277c4c689e113f2 0x166c10488ef1316 0x274455b88bb1756 0x40c227dc5430faa) (w 0x16c4284871f086e 0x150c4c689e109f6 0x150e224896689f7 0x42344f58a552009))))))) (q (q (q (q (q (q (w 0x28cc684887313ea 0x150c2cd898d13c2 0x2e4c2d889d113f2 0x114c489898d13c2) (w 0x3ef454245439c1e 0x5040538aff152a 0x114428f89311342 0x26cc22489670672)) (q (w 0x342426c89f50a86 0x114c4898e0f0946 0x23bc4ef898d13c2 0x119a2a1c4010412) (w 0x1e6418c84691f46 0x29643ad87550ef6 0x17be19c80a70406 0x22ec21b85431f05))) (q (q (w 0x2eac27d81c9156e 0x355438e44fba062 0x10dc172841b08a2 0x150e0099031037a) (w 0x311a27dc4fb1f06 0x19542b083910a72 0x1f8437886ef0c12 0x1e9c3ce87a1144e)) (q (w 0x43121c8c3dd14d2 0x19564c689e10b6e 0x19523eac45505cd 0x397473a46558b5e) (w 0x1b5c3c3836c962f 0x1e9c1c280f30f0f 0x24c409a8f730b06 0x3294818870f08a2)))) (q (q (q (w 0x82420e83dd17c6 0x1c744d989f910e6 0x166c5c985c10b86 0x34244fa85710aaa) (w 0x270c4c689e1093a 0x13ec7df40f38ade 0x10741c2c59b15b6 0x15c42b783390e3a)) (q (w 0x31ca2e0c94d1386 0x1aa42e089d101e6 0x3ce2b8856f093a 0x3cc4fa8b511f05) (w 0x3c0a079c5710ade 0x16744d945c184a6 0x14f405b884c8b3b 0x4aa2e1c5331342))) (q (q (w 0x1e9e7c1832d0672 0x30742d08b6b13f1 0x18044c68f2d1366 0x11545f7494d8b36) (w 0x12cc33280830c8e 0x346437184a30bfe 0x2d2e35084350e36 0x166c2d08f2d1365)) (q (w 0x2d2c6744bab931a 0x13e44c689e10c02 0x1a4285868d0c42 0x1a8481882dd0d1e) (w 0x3542924b4b9f06 0x2ac430f80890966 0x274438f8b670bf2 0x1a3431084531696))))) (q (q (q (q (w 0xc34034850b09f2 0xb7421a86a10d1e 0x40c44c689e10502 0x170c45d40899f06) (w 0x270c10485250f2a 0xaf46d284a281ab 0xc363338645175e 0x4d42c287c91991)) (q (w 0x259c3238931094a 0x3a3c1e282bd07ce 0x166c333830d0dfa 0x31d44398b9b13a2) (w 0x26344f085b11366 0x1f9462b89308b87 0x17a4489860908ae 0x259c44a80f3046e))) (q (q (w 0x170c6e8843b0886 0x1c7468789c3083a 0x274443985710ade 0x166c5cd8c750946) (w 0x147a2e1c98d13c2 0x3ce437e87c98c7e 0x30c3ea4b4b8dca 0x26cc51e88bb167e)) (q (w 0x32fc4e18a55112a 0x125c4c689e10b36 0xce456d40c39de6 0x225448982310bd2) (w 0x321c21b8adf12ce 0x136428f47d5883a 0x1f5438f45c38b86 0x1f5406185c28fab)))) (q (q (q (w 0x24c42cd868f05ba 0x1d6439a8eb28187 0x2b7e34f85c28fab 0x37444fa86671511) (w 0x1a3c71e80c305ba 0x352061d03115be 0x274428b89f509b2 0x26cc63a88731736)) (q (w 0x3564c689e10b62 0xc346e88d1b2061 0x128c5dc86a10d06 0x26342e180d51aca) (w 0x308406140d593c2 0x30e4e180d509e2 0x104423781e1088d 0x383c30985131a1e))) (q (q (w 0x2d2c06189d11562 0x13c434f8ef30d16 0x26344f080d5092e 0x1a7c2d88bb08187) (w 0x18844c689e10d16 0x166c30440c38186 0x78619d8a0281ab 0xa241478ced13d5)) (q (w 0x24c44b38339062a 0x1cec186c4510892 0xb8448982d10fca 0x149405a884c8a27) (w 0x145e25a89d10a7a 0x34dc49881991901 0x23c54284510252 0x149479c83a509c6)))))) (q (q (q (q (q (w 0x1c6c1968b671512 0x1ad46d68d0919ae 0x8244c689e10d32 0x26cc56a8d588b87) (w 0x8241868d370efa 0x244c21b85c313ea 0x12c42ce8ad6861b 0x26c05085250e46)) (q (w 0x3b4498830d011e 0x182413584510a72 0x27d4289851701aa 0x23bc4c589df0b86) (w 0x27442fe82d10bc6 0x278465f84cb0bf2 0x244c1728437131a 0x354a186c20905c2))) (q (q (w 0x32fc18686210d12 0x160a186c98d13c2 0x1612289c5411592 0x86c42e451794de) (w 0x170e5d8860c8b3b 0x25f2408c811040d 0x125c24e8c1b0cc6 0x2b7e7a78a889407)) (q (w 0x2d2e0d981a72019 0x13e260dccc31179 0x4142ca4c2b8a0e 0x2f1c17f8e989867) (w 0x398262bc6ff0736 0x31c2634c2e918f2 0x3a62650cb231b52 0x30ea651c3f507de)))) (q (q (q (w 0x32ee6d684a31182 0x1adc351866b1931 0x2c8c29386b517ce 0x181621b860497cf) (w 0x1ad466b80dd0a49 0x330e32f8fb49933 0x3dea531ca6321e1 0x69c5764cc5843a)) (q (w 0x332622980f895db 0x1bea66acb7b12e1 0x29444c24cef8c96 0x341e22d835c9a03) (w 0x18343888b631561 0x5c00d801c9a4b 0x349e3528d269a6f 0x2bac6258d2d0c45))) (q (q (w 0x2be446a4c4b8cda 0x350661c86e51896 0x3c3518baf0385 0x230473b8019002a) (w 0x18c43728d4115f2 0x2b4432f8fb51896 0x1c146e841c39872 0x390c3728e970e0b)) (q (w 0x1ac438086fb0d4a 0x1c12568caeb1512 0x234474b870595c2 0x3a7435286991cee) (w 0x200257ccad10cda 0x234474c8b4f0e0a 0x39dc00c8015001e 0x1c16568866d1d3a))))) (q (q (q (q (w 0x38443108b4f1f05 0x1c1480186b505fa 0x141c612470595f2 0x3af4737913e95f3) (w 0x114c5f38e7f08aa 0x1a643578d910ad2 0x38f465f8ab10d46 0x2b443358e9d1a36)) (q (w 0x1bfc1cd83930502 0x30625d7c7050dca 0x1bfc79c8baf0d32 0x36425d7c7050dca) (w 0x3c5c3c58cbf1562 0x1bfc1cd83e1175e 0x19b438286e51efa 0x70c74e8ad10cd6))) (q (q (w 0x240449f47059646 0x5ac47d478ba0c6 0x11943d087e10c12 0x10742f18ab1132e) (w 0x22141148d210e32 0xf141f482e310c6 0x25b437d86ff0cd6 0x4cc46a86a51332)) (q (w 0x114449d41339a56 0x4cc36c89a10e12 0x442c17f871e8267 0x2552171c6a5169e) (w 0x4ce0e187050266 0x444690843506f5 0x1b2c3668f7d1d92 0x4cc3b586d921c6)))) (q (q (q (w 0x1a4484d43e98e0a 0x39dc21a905891f7 0x34b43b58e111e72 0x4cc34c88fb0c42) (w 0x3e42099c1c30e0a 0x1c14099880907d2 0x87455e41c38386 0x1b042c343e9825e)) (q (w 0x26c77f820091f7 0x8748824901842e 0x2af67f889549333 0x4c62d381310b05) (w 0x2212568c21d17ad 0x1dfc64d4885842e 0x255c10b8cd319ce 0x114c7724baf883a))) (q (q (w 0x22ac4c0820297af 0x3066224895697cf 0x144402685f30b81 0x22aa288c0e701d2) (w 0x170677b8ee508aa 0x255c61cc4491dc9 0x2dcc0ce45c18b82 0x326e16180e89897)) (q (w 0x2a92695c03101c5 0x3ba2552c04702a6 0x3a4042832d18ea 0x18242f181f918a2) (w 0x6742cd88d3134e 0x9ec20989ab12e2 0x1e6476e8031008e 0x4a410087550fba))))))))) (q (q (q (q (q (q (q (q (w 0x17040cf90d91156 0x34b6772844912ae 0x26d44d683431c55 0x19bc33886691362) (w 0x1a544ab883f09ca 0x112476e804701c6 0xc4209871f03aa 0x1d6c5868edd0072)) (q (w 0x67c45581290402 0x35060bd81d90b82 0x142407185211c31 0x269c6a084a30e3e) (w 0x7540ec817b0c22 0x26ac4b88d2d0242 0xe401880470826 0x148686c8ee51dba))) (q (q (w 0x34b617b83830855 0x255c2328469075e 0x1e6429083c507e2 0x8043ac87550e6a) (w 0x170446b89a90252 0x100486c88ab0392 0xabc7728921033e 0x32fc78a85ce8a43)) (q (w 0x2f9c6644d4189b2 0x7540ca4d538b82 0x354c64880e11a82 0x25c4101808f007a) (w 0x67c45585c11356 0x3b7402390d90826 0xfd415e82c31dca 0xff45eb80f89a83)))) (q (q (q (w 0x20fa6bcc9570b82 0x6540ea8d7901d6 0x10ac1c786ef0b36 0x1e64232846905ee) (w 0x35043ac8755144e 0xf1416183f5136a 0x7242e088d71352 0x3b7402382af0802)) (q (w 0x3b9422489570a42 0x26c479b80ea9a83 0x35ee4c98d798a66 0x25c464880b5134e) (w 0x1a8c5954d7d9356 0x25c42e58c75134e 0x1dfc3774b2b9356 0x20fc595cb2b136a))) (q (q (w 0x80c3ac8a271afa 0x67c45585c1011e 0x66c2cd81d504fa 0x76438f871d0da6) (w 0x11c2908d410326 0x436420984491dba 0x205c5954d7d9dca 0x1d546a94b2b8b36)) (q (w 0x66c0cf883f1656 0x76438e86d30e3e 0x11c2908d410326 0x112486c84131dba) (w 0x7546be80e31dca 0x11c2908d410326 0x2362023cee51dba 0x148608f81d5200e))))) (q (q (q (q (w 0x1be637c839f07f1 0x75446c830701d5 0x1dfc5214b2b823e 0x8042e68759136a) (w 0x2cac0c9812902fe 0x25c436985710df2 0x166c0cf85c11356 0xcb43bf8a2082ff)) (q (w 0x18240758c750fca 0x1c742f181dd0bfa 0x17044d5897102fe 0x255c4d38edd0086) (w 0x436420988ab0b36 0x25c46488ee5008e 0x14840ca417f9356 0x80c100808f0252))) (q (q (w 0x652521c19f0b82 0x3a40ea8b2b8062 0xcb46a0c04301d6 0x67401885209aa7) (w 0x354c23483c50336 0x5fc52187550f32 0x11c86c88ab0b82 0x255c7728edd0086)) (q (w 0x1d5485d820282ff 0x66c1e284690f32 0x67c2e081d51a56 0x11a2290cedd0086) (w 0x6541e281291412 0x67c2e08521033a 0x1c6a290cedd0086 0x77438f4a438df2)))) (q (q (q (w 0x10c209803101c6 0x7760bf8ee51dba 0x7740c981d90e3d 0x104c45585211486) (w 0x3b74021804721b2 0x14860bf89571dca 0x3b7402181d501d5 0x290c0c94d2b865a)) (q (w 0x34ac76e804303ba 0x104c023817f0a42 0x14841968d411dca 0x3b942248ee51dba) (w 0x5fe01880e8808f 0x29a20eec1e901d5 0x10cc21744138f32 0x26ac4b88c90885f))) (q (q (w 0x148612280468867 0x1d543cc8d2d08c9 0x4a41028bdf15fe 0x26a40ce8195078a) (w 0x100449085c111ae 0x11244ab82af0392 0xabe04788ab1dca 0x66c03d82c301d5)) (q (w 0x46c4b8816704ea 0x290e122804b055e 0x3ac695c4e51eed 0xd40cd82c30596) (w 0xabc0908a430062 0x12c12289ab12e2 0x158456287ac855f 0x1dfc23486ef0f32)))))) (q (q (q (q (q (w 0x3cdc5e28c75136a 0x14cc29485e31362 0x1f9440f86090a5a 0x235c4d489710cb6) (w 0x9142e089ab12de 0x255c13e8433134e 0x166c2908ee50892 0x64c09085ce8a53)) (q (w 0x1adc296c2cb09be 0x41422b0c04b048a 0xce44d8856107ea 0x240c4c98529065a) (w 0x2cc05a80310066 0x11244ab804b0866 0x28da2b0c08f1dca 0x192c29686f10252))) (q (q (w 0x31d44da877f0d6e 0x17044d589711b7e 0x11240258433048a 0xabc2cd808f1dca) (w 0x1d54355452d9156 0x178c64a46ab8eb2 0xce432d87e50c12 0x235c4d484531206)) (q (w 0x9d408d85c112de 0x269c122897100c6 0x3b9422489570866 0xabc2b0859b011e) (w 0x3ac29689b11156 0x7c2296c04b048a 0x3f142f182750236 0x14a43f289930c12)))) (q (q (q (w 0xd1c06b89030cb6 0x166c2b0852d065a 0x26a44b8808f055e 0x9142e0896f11ae) (w 0x255c0258433134e 0x22ac2908ee50892 0x9d408d8c9483e3 0x1dfc63e89ad1dce)) (q (w 0x1ec0428c75136a 0x14cc2f180e31326 0x17044d589710c12 0x12c21989a7048a) (w 0x7c4772844912ae 0x1dfa157c3471206 0x1f943d18a691f6e 0x17044d58971055e))) (q (q (w 0x11244ab804b048a 0xd1c48181f11dca 0xe469580e2855f 0x66c090811b02ce) (w 0xb0c16382af033a 0x12c12289ab12e2 0x12c12280e903e2 0x3cdc07442af83e2)) (q (w 0x9f412282af1362 0x672157c1f10096 0x7c402582451936 0x13921a3c2af0b36) (w 0x9d425185298072 0xb1c03d80850336 0x46c07480e30586 0xabc2cd83470242))))) (q (q (q (q (w 0x9144d5897103e2 0x128a0f8d0d90096 0xb6c03b85072162 0x7d4090811b1542) (w 0x26ac4b8808303de 0x11c77281f1085e 0x302c07442af848a 0xd1e2f1859b0c12)) (q (w 0x1d5410087070369 0x2bfc3cc809b0142 0x1b3c4d98cf508d2 0x394c094810b073e) (w 0x37243bf8347032a 0x17044b788d712e2 0x22ac4d381c90802 0x7cc287890321b2))) (q (q (w 0xdc4224895701da 0x47c0f7807b1542 0x914219804711b2 0xabc77281f1085e) (w 0x60408940ed97ae 0x128c2ba8569074e 0x2a841b880ed009a 0x7cc0f7850f00f6)) (q (w 0x25c415788d9023e 0x3b940f8842f1356 0x2bfa076c245008e 0x14941968993014e) (w 0xf141f5895701d2 0x240c86c88ab0b82 0x20c46c80390252 0x11c0f780ed0086)))) (q (q (q (w 0x7c4217824517ae 0x1dfc1a341b59dca 0x6d4729844912ae 0x143c04188d91b92) (w 0x17044b881f303de 0x3b940f8842f134e 0x10c1228433008e 0x3d7446c41b581da)) (q (w 0x7c40da82af823e 0x6d60768043048a 0x255a157c245055d 0xf1446c83eb068e) (w 0x7bc0c981950106 0x10c0da82af03e6 0x10bc4d385c101da 0x10cc0238ee503e2))) (q (q (w 0xac42154047848a 0x11941d880ed85ee 0x37244ab877f08d2 0x34c46c844906fe) (w 0x7cc0f7850f0106 0x1d5408d87350f32 0x81476e81670eb2 0x26a44b881290062)) (q (w 0x100449085c111ae 0x436445582450392 0x23c77281f1085e 0xadc21541b5808e) (w 0x11a423286f105ee 0x1f943ef87a3144e 0xf144da89570c12 0xdfc6e483eb0b36))))))) (q (q (q (q (q (q (w 0x34c46c81950326 0x7bc2f1850f0106 0x235c4d4897103e6 0x9140e484010b82) (w 0x7c42178433134e 0x34e0da80471dca 0x6d602180b51af5 0x26c406d804d11e9)) (q (w 0x2bc4c985331af2 0x20c0fa81b51542 0x48408d811f11b2 0x10bc023852101a6) (w 0x91421989a703e2 0x11e77289ab12e2 0xe8a069c5770249 0x18fc37d41b58736))) (q (q (w 0x9f4140835e83e3 0x29a40538be4855f 0x3f5c28d42f78672 0x3de434087b5027a) (w 0xce405382f7158a 0xfa21a3c7b90eaa 0x9c41b643718672 0x28d43c48ed9075a)) (q (w 0xdfe19c8a690f32 0x3e2a1d1cc750ed5 0x16ac2d491270a06 0x26d43bf8c7d0e6e) (w 0x26cc4d78a610746 0x221c0d387070e16 0x255c1b88865008e 0x25c446b89a91872)))) (q (q (q (w 0xa3c4d585c112de 0x26c4c0808f1242 0x436445580a71326 0x2aba1d3c9a51206) (w 0x1e141bf442f8482 0x11544c044338eea 0x26d43bf8c7c8a43 0x94c30a859b0b96)) (q (w 0x1154455837110ca 0x269c22489570a42 0xa3c2e08ee5074e 0x3bfa1d3c9031242) (w 0x22ac48682030346 0x24842e0896f11ae 0x221c213872b08aa 0x1df44328ad5008e))) (q (q (w 0x2b941e683cb078e 0x255c19c90970632 0x170446b89a91dca 0x240c490828f0c66) (w 0xe9c77284490a43 0x9cc1e390968a5b 0x255c5728b81084e 0x1e642e088d71352)) (q (w 0x112419d8319146a 0x235c77281a30e5e 0x2b545f380f512de 0x4f414783190efa) (w 0x20fc19d83a7121a 0x170431989030a5a 0x269a2b0c8ab1242 0x425c3bf853d228a))))) (q (q (q (q (w 0x1584443844912ae 0x25c4772890d0aa6 0xcec31989ab0b82 0x2484147852d107e) (w 0x3b9422a83a71206 0xf341d188648677 0x26ac49089710efe 0x339c44343a392ae)) (q (w 0x154c3aa8047074f 0x1dfc5348aff0f32 0x269438589af1e42 0x22ac19d89ad0b82) (w 0x30e44ab833921b2 0x140c56b452d9206 0x1bc4356855509a2 0x1914676864b0946))) (q (q (w 0x1dd43c2837f0512 0x80448081371e52 0x289c3cc8755034e 0x29a43cf8b0d0f3a) (w 0x38ea1bfc3390e16 0x2d64144836719da 0x11c432855306e2 0x29844da837f110e)) (q (w 0x1c2c4d7861d1e42 0x25bc4b888d71352 0x26b420089ab1242 0x23c35d8ee50676) (w 0x22ac29680a71326 0x30e44ab890321b2 0x18fc47845558b82 0x1b64669849d0a4a)))) (q (q (q (w 0x26942aa877f0746 0x14b404780a71326 0x22ac19d89ad1206 0x26921d1cc3921b2) (w 0xe8c296c9b30e0e 0x154c1e68afe8747 0x22ac49085c110ca 0xb4476186ac8aab)) (q (w 0x28d432281e10c96 0x2d2484b87990512 0x187479089b50efe 0x24844d2870b135e) (w 0x202c41f833b135a 0x26a41d189810cb6 0x235c4b790d91156 0x240c2e089570672))) (q (q (w 0x18320f0c52d1872 0x26ac4b88aaf031e 0x17e41d389a4831f 0x155429e89a7031e) (w 0x1d5419c88ab1302 0x7841e28a690f32 0x115441f85c11206 0x39644d2418f9dca)) (q (w 0xfec30f824d110e 0x26ac490897110ca 0x307a19dc8ab08be 0x3c2c19d43a38b92) (w 0x1e643aa89ab12e2 0x240c0f083c514d2 0xcee86c818f0b82 0x3ca4383870b0865)))))) (q (q (q (q (q (w 0x14841d88137134a 0x24844b788d7051e 0x1e2422f8ee50802 0x7841e28a690f32) (w 0x26d21d3c5c11206 0x18747908a6106fe 0x14cc4d7808f1326 0x1c1c3858ce71366)) (q (w 0x25bc4b888d71352 0x1d5420089ab1242 0x7841e28a690f32 0xe9c4d685c11206) (w 0x3b9486c88ab134e 0x63c02388870676 0x1c2c7914047934a 0x11c1fd89a50e0e))) (q (q (w 0x436445583a7135a 0x30640f0845f031e 0xe0c39640479dca 0x7861408f4c831f) (w 0x11e7728453008d 0x1c0a19dc2b70cb1 0x15bc2e8437f98ea 0xfee1248daa874f)) (q (w 0x10c421a8f4311b1 0x28b2219c6990e36 0x1dfc290c32d0c96 0x14b635a86b1136a) (w 0x255c21986d31182 0x3b9431085c10892 0x11c4d886230d32 0x1ad429086b08867)))) (q (q (q (w 0x2364372852c8a43 0x1c6c36989570b82 0x10c402389b10d32 0xb1c2248ee511b2) (w 0x2d3c2938a8905ba 0x3b9421980471362 0x1c4c2904433a036 0x15562e085208a5b)) (q (w 0xf143bf866d19a5 0x30e421980471362 0x26d43bf85548ac3 0x1a946908e110da6) (w 0x10cc02389b1086a 0x16ae7728c3912ae 0x1a644d7870b1349 0x26d43bf85550c47))) (q (q (w 0x11c4d886d30db2 0x155661c89570866 0x19662b4810f0aa1 0x26c42aa86230e35) (w 0x2c2c78f4555808e 0x1b3c16185670d66 0x1b643368cd315d6 0x26045d789a48c47)) (q (w 0x26c468f86b71e6e 0x11544558433008e 0x10dc44384531206 0x16ac772843111b2) (w 0x26b2336cc390aaa 0x19b432586630a32 0x11943ce8623136a 0x10c420788d90ac2))))) (q (q (q (q (w 0x240c2d58555083a 0x25c461c895708a6 0x26c44d589210b82 0x11e7728433008e) (w 0x10ce3cc86191bd9 0x3b641e582631b29 0x146614784690ffe 0x15564998b4d1255)) (q (w 0x3592297c52f1d01 0x1586291852509b2 0x16ae0dd81bd0fcd 0x2562336ca0908c9) (w 0xf3c49a4681a1fa 0x6cc4a546fb929e 0xf3c534477f9382 0x1e16498896713f2))) (q (q (w 0xc523d6d02f12b5 0x3424099483f8672 0x27ac3fe80288267 0x16844f8861b1756) (w 0x16a456b87690ece 0x14e426889df1316 0xa64fc85331342 0x283c180868705d5)) (q (w 0x155c2a342eb8656 0x32ea195c5850b0e 0x308449845478d36 0x26cc55b88bb0282) (w 0x23c1028b088aaf 0x155c2c284a50a4a 0x166c10487551592 0x2eac30445579366)))) (q (q (q (w 0xbf429345a98412 0x191a3b3cb4f209e 0xbfc3464769854a 0x2b9c4d942ff8e3e) (w 0x149415582ea8ffb 0x2e435b86b50a46 0x1ff2155c457069a 0x26347a842eb8282)) (q (w 0x1a6468b434d93c2 0x29642038b3a8ffb 0x221e51c846690cb 0x29c4328405081a) (w 0x230601486089157 0x413a46bc0630119 0xce445548d9863a 0x23d66aa841a9157))) (q (q (w 0x188405784b31415 0x268427b90570a46 0x1c6c34c89f50a66 0x17e420d89d11aaa) (w 0x3e0c2a182e5197e 0x6f42298ab708a2 0x2c4c689e1086e 0x6622a1d0310026)) (q (w 0x91471949038092 0x248679f8526921b 0x40e24b3c4972239 0x3db24b8cdd10e0e) (w 0x2f0c29049818e0e 0x1c6c4fc86d308a2 0xd4c6e884311c7a 0x40c44c089210a4e)))))))) (q (q (q (q (q (w 0x26067c186990e0e 0x26044c9c44917a5 0x426c3838f632062 0x26866338a4c9303) (w 0x17840e6855b022e 0xb64001806100b2 0x1cac13987710e8a 0x11a421282f30566)) (q (w 0x1f5c3a9879908ce 0x196c18c87570eaa 0x19ec818840119ce 0x277c4c588ef1f06) (w 0x225410b81a70f4e 0xfa452641178e0e 0xc4c4268f0b206e 0x27844c69031012a))) (q (q (w 0x29b408b41cd8f4e 0x178c4fa81cd19ce 0x1c1c2fc8895042e 0x2a2468a8b4e822f) (w 0x7364f0898d1562 0x1ffc0478b5f13d5 0xc4c102455b862e 0x2adc71b812f06e2)) (q (w 0x28d43aa87a70ab6 0x27d44988c670f32 0x2f3a189cf831512 0xf346e3455b814e) (w 0x21cc1d18e74934f 0x156c55b8e37134e 0x3e0c8188c0713ea 0x1c1c104909b0f4e)))) (q (q (q (w 0x1d5472c8e368ab7 0x40dc6338799156e 0x2c3c45f85cb13ea 0x13ec07988950946) (w 0x3e0c2ad8ab10c1a 0x1c1c104898d13c2 0x128c20e8e0e8ab7 0x3e0c3d380f308ce)) (q (w 0x2e4245fc98d13c2 0x26a66438b6d0d3e 0x248445d8b1713e9 0x1d544b89037198a) (w 0x2c3c3cc8d1b0b96 0x26a45e980f3117e 0x346430686551366 0x27847c190311562))) (q (q (w 0x1956104909b131a 0x114449883130ab5 0x137c10489c32062 0x244a2adc5c9206e) (w 0x40c42ad88bb88a6 0x22fe87f88948ab7 0x45c489c09514b1 0x2c3c27880c29353)) (q (w 0x156c07986550946 0x30e4c689e11f06 0x2962079c4492061 0x268208bc1a7022e) (w 0x34cc293455b8412 0xc4a0e6c1cd1242 0x149481b84db08a2 0x29c426909b1e16))))) (q (q (w 0x69c08b89a9011e 0x1e9c10489c32062 0x22544f0898d1562 0x2c24061860d0bf2) (w 0x32640e6411797a6 0x183430a8ab1069a 0x2f4c08b86990186 0xc3c4c689e11f06)) (q (w 0x40c445d90310892 0x45e1e68a4c8187 0x7361e78bc91501 0x3742189c4532061) (w 0x3e0c8188d191242 0xf147878872869b 0x27842348c670f0a 0x1956498845f131a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(20,886440030457885987999069249625),(31,133605495595214),(35,14362787926),(39,7822338328240803946633),(42,15839289435),(56,1090000867430719627),(68,133052719538290),(78,132506923311279),(86,6457072074813548388382),(97,16242188402),(99,927837191354318991),(100,1062978719843991756),(105,995394484165582994),(106,1585386372356341792),(118,247606446115881704746322771996),(119,708186330525489717430808944659),(121,1982657),(124,1425454),(138,255039526444008785631066185753),(139,8929066367482266591257),(149,1090000314252017776),(150,15704719384),(152,12618117929806504124441),(153,616566986015747805829276368974),(162,118477903405421912725274630),(167,716156463526002742),(171,9150620989088540336225),(175,711654512695713825),(178,963870386017198219),(181,69521389061617488005497026),(183,8782716688776668839248514517295126),(190,1499182),(191,6493974572909001244807),(197,4462667431979057076604786407776396),(199,2312442301262406305528384630046738),(210,160950038533970314825782403086),(212,711654509138894875),(218,136904768463029),(219,6715331001493094449206),(224,102265185861787),(225,1121528812863488078),(230,36572404367797585294180384),(233,100610615795727),(238,66799645508284469707153544),(240,1121528264315601077),(248,9187577554025263595719),(260,16241279009),(262,1026942225236975816),(275,711654513233231905),(277,864778000343957537),(282,1008911879848984609),(293,869295894763380881),(299,8412728729038313152706),(303,80273610948643),(306,282270278373146871828672757766),(308,614090803558139176332473483398),(309,873792345753075846),(310,873796743799586950),(311,124804368777350),(313,14905419600110310195234),(314,873791246241448070),(315,873793445264703622),(316,873797843311214726),(322,15705309280),(323,1026919682631073959),(326,14412967397604026600971711826637241687059987329807450839924758),(329,1040450275608092807),(330,10847144907794660253702),(331,1058472916629209118),(338,819750800968704134),(339,1035929631336022183),(340,1035923583082487942),(341,1085481322133446801),(342,1035927981531652230),(343,1080969475833340078),(348,297137347494716231541116469282),(361,9150666050926625734753),(363,2920931929297993432087000225538080),(364,10994736881380184383498),(367,972895730301067431),(369,1085496717980836013),(371,837765199746654346),(372,1053937981860438154),(373,599232802117798418224710410263),(374,1053944579064422538),(379,279798327561762288056119066655),(380,25942769225122153478127861994331950864809295323162),(383,1062978719844106413),(389,16376553667),(390,4908925022702957699346364155969567),(393,1982639),(399,8707921662516351344815),(400,8892371093802672767158),(405,846853145309220564801958363154),(410,13577348635934796931113),(413,2271889873848535090615370587144226),(414,9150593953745940783137),(415,11806461178465904492561),(419,309053613271985774591433702950505797581122511250391071),(422,1090003615740231794),(433,1080969475564880016),(434,8412728728488423030978),(438,11289920815357093109778),(440,34154552728566677006180377),(445,837769598330101906),(446,1089971177462849682),(447,616567892599432052358900023449),(450,40213609539906943537625701810360942624),(453,1013428126947156118),(454,7416487435122425118868),(456,1349350272047792569611518550783156927389179926),(464,121508719665298),(465,123708548259985),(467,8265136759850902552728),(474,102266997989522),(476,9187573055922724602068),(480,9150422813659485626426),(497,16712081601),(498,65288746528717261354746001),(500,2398324453952576544793),(502,8265069192108703334433),(509,1026944423119003801),(510,11806208971939372072977),(511,1116998273120706712),(521,15200626059232449781792),(528,8486466157489234174016),(529,19647221536757595215470614),(533,247606446115881701997610811420),(535,1026944423119020185),(537,1445780281935847462),(570,68916926151810173283926151),(571,75264635255000071962632344),(577,188030850195478),(584,1616822506151526422),(592,1121528264047395029),(597,12027664488512367419398),(598,12027736546106405347334),(599,12027736550504451858438),(605,9187577560622870315189),(610,72846525446946367144100034),(611,1035941177416278150),(612,7626485626920758319577906935300162),(615,891425031574052344718489354278),(630,2028466291749516073564784185065478),(631,12175328519691929477130),(636,113263389532298),(637,1089992070666625138),(638,128656552321162),(639,8264961087019841667105),(642,9150670557278186832060),(648,39383004321649422390278953561750642830),(649,1860102650487037974),(651,12618505269611430862870),(652,29233400303439875901493617949847202666942040473632),(656,72846488039983529633185824),(659,16175161520),(660,8560262138231797121159),(662,606663464003882375301506203680),(663,15053052125886106165314),(671,247617025176151133020431597584),(673,133051444191346),(675,5050916749441006070399324900663490),(677,68917073721254765286047891),(680,117661972979858),(681,963870386419859479),(682,931005871429744064899861381174),(683,15238100595305287901298),(685,792354772054325817052171198489),(688,1026942225639661710),(689,16617236399593237087901235419493253126),(693,133605831123122),(694,65289853522512868277403784),(713,68916704763853643288092819),(718,7084234306634415071249),(724,7140007414497317343715652426014812),(725,8855279414832968810608),(728,9187505488733838868674),(736,14362001441),(737,8486515704783194153162),(746,74961665925842512922214550),(758,1008911880251736097),(759,153824246800682805358604214570015801966618),(761,8412728729037172129949),(770,7084401007449183813776),(781,194621209395299),(783,1121521666641903776),(784,16242229475),(785,75264598474123356509978793),(786,29922832695026112912244742),(790,8633941003393546592289),(800,108202698242195238399959087),(801,9150666051479267909830),(809,9187573055373639557289),(810,435601643511697889531821970241086401404960),(811,3023207),(812,121510397894811),(813,71946493676246668789299004826024402958),(814,8744783633163631526082),(822,19647258430245742634549270),(825,1117024664621465768),(826,1080992019110232232),(827,1117020816129196200),(828,1117024664621220008),(830,31131869222130632009891854),(832,864778000343449633),(840,1121529913650462902),(843,269902968788123804504984715298),(846,132506923385005),(851,1080994218401956011),(853,86744892178370621763682336),(860,31435871654542306642878486),(862,931039112868091513011654033446),(863,222109201236019),(874,13872496542212319518776),(875,1675403390463148084),(883,1117027414004367540),(892,9039881982802352586920),(893,9150449853946866901047),(898,9187564034978701901902),(913,14351864145614343323654),(914,15532703475857474396182),(915,14499438098204019736582),(916,14647012050793696149510),(917,14315123789751604543522),(918,2312442300355490579888528234397714),(919,14942159955973048975366),(920,15089733908562725388294),(921,15089887040847405711394),(922,3449143),(923,299615645646426766220542205984),(924,1121529914053107933),(925,3547439),(926,8855446047466539458593),(927,3318025),(929,3481873),(930,3318037),(931,1121529913650028701),(933,3449113),(934,3514649),(935,3547417),(936,1292558934397468686),(937,3416349),(938,3383583),(942,1026944423119298713),(943,3547423),(944,14499591230488700059682),(945,14647165183078376472610),(946,14794739135668052885538),(947,1085496717980680366),(948,70126220825223339401609350),(949,136905506881720),(951,534854176828936409132123234440),(952,3186987),(955,19647258394225192691089440),(957,3481903),(959,1080966172666748955),(960,3186995),(962,6490985164575116540406651842584608),(963,35365286459710967164330002),(964,3383607),(965,10552375365456609140758),(968,3547447),(970,3579078225696647274521),(971,711649014735487006),(977,3547457),(978,3252579),(979,1089933786348920879),(980,8412584596254762442891),(981,8966090515553747280019),(982,8265006119717513207839),(983,3252585),(985,3318087),(988,3383631),(990,3481935),(991,3514703),(993,465523393786755840861655188370248951742470),(994,3318099),(996,1049465722005741770),(997,3449175),(999,3514711),(1001,3383643),(1002,10588822942266880737311),(1004,7564079388915934544008),(1005,1035908187906162790),(1008,3514721),(1009,1089951383434608754),(1011,1080944184179867760),(1012,702641815480746012),(1015,132506923311249),(1016,3449191),(1017,9187573048773214306472),(1020,86748544669726013273866272),(1021,1116991675178483832),(1022,1085496717578084509),(1023,11142297321521979711530),(1024,1053922586415644778),(1026,3088753),(1027,124527476532683174983434272),(1028,15705358563),(1032,26297162157915291007500302),(1034,4316799350066922192914),(1036,1044962121035997319),(1037,1089989317391147143),(1040,16926990841650492131713038),(1041,129757137559723),(1042,122408203798455938494070850),(1043,1040450275608486035),(1047,1053969320827805900),(1048,113812943519879),(1054,8265069192107898028065),(1055,11142342363015744405542),(1064,12618036865013211848726),(1066,684627416971264024),(1067,133606502006965),(1074,160950038534037874867708354574),(1083,4340945741489597362302450498011150),(1084,222109000089699),(1085,72846340947973834312057026),(1090,7600761162795520892959),(1091,19647258394216945615585294),(1095,4665484102188652763256395961466894),(1101,571996610281023758743960379530),(1102,9150404799260976144438),(1109,34155069282443334821085215),(1112,1117015867252736089),(1117,133053457252398),(1119,40212311210669708606488358185901219854),(1120,59490092833646874404436510639330656288),(1122,819735405792378934),(1124,837749804301860922),(1126,864771402066083904),(1128,1026919683100868776),(1129,68917073730254814762475673),(1130,927840490828922958),(1131,918828892453724301),(1132,72846451619411833512100011),(1134,80273610948698),(1136,1008886590141939808),(1137,36574286156372784414244886),(1138,16376537261),(1140,1612416774937829414),(1142,614091710584585833374241325254),(1144,1099011914909532372),(1146,606663766198741064677718179986),(1148,7626800096939443895885715120914528),(1149,12618090908207934758934),(1151,972895730905047175),(1152,529526884168629542562048714466003387629583),(1153,65289410679054060817121415),(1154,2150183023526277184971203076702218),(1155,972895731106570441),(1156,15704965174),(1157,1080977172481187894),(1158,65289410557456870878118033),(1159,1044962120431968425),(1160,6288141257870824840332470433357874),(1161,14508844018487257410519057),(1162,1080987068085690422),(1168,16175161513),(1182,8265105217604838694970),(1190,599234011929354512608252403801),(1203,1026938926030594183),(1208,133052987965608),(1214,74962293182703809685160130),(1216,1089984366031626272),(1225,16241877056),(1228,2398346975798534291481),(1230,15705161806),(1235,19647073926776208520060942),(1254,10551893412126692392977),(1258,10551749296938616537105),(1262,133055336538247),(1267,69823436044572409724002442),(1271,1302574),(1277,1080969473349263407),(1278,1117015866715603057),(1279,1117024664017289336),(1280,118761685925959),(1281,74962293205221807352201385),(1282,3383655),(1283,2629919),(1285,7637843854910089724038),(1286,1364647868610920486),(1287,13892935819),(1288,9150621011627119288416),(1289,9150621011629736509529),(1290,69518842983037269615321177),(1291,9150593972441799458873),(1292,9150666047626010296409),(1293,66496823744058005491163275),(1294,6420237140058287759494),(1295,1058459725644292241),(1296,1950094376537817120),(1297,2941215),(1298,1292568830941724704),(1299,3449209),(1300,3088705),(1301,1445722008624889912),(1303,118761685901447),(1304,1094503917638443206),(1305,8412692696941886718105),(1306,3383599),(1308,1445673074652561422),(1309,13872496542763753201752),(1310,29319808829440772280672285),(1311,3088695),(1312,13893189647),(1314,36573843430029008950460454),(1315,36574286196931022469922886),(1316,1080950781651984414),(1317,16309330098),(1319,3481959),(1320,15839617219),(1321,13893189703),(1322,127008023109834),(1323,8855486620552029077654),(1324,14508844018487257410519054),(1325,118211393167499),(1326,68916594069877852527411339),(1327,13892804747),(1328,129206509478030),(1329,1116998272919207993),(1330,118211392708743),(1331,1094503917571096746),(1332,11806425149669892284448),(1333,1080949679992873053),(1334,2482463),(1335,13892698183),(1336,113812742332561),(1337,13892116495),(1338,8412683683694915035271),(1339,1523819),(1340,10552240204141474078734),(1341,1008911880251637793),(1342,8965991420966902775942),(1343,932354531118497878),(1344,11437526296992653131814),(1345,10551974489564368805902),(1346,14508844018487257410486286),(1347,16375980203),(1348,16175161576),(1349,132506923385002),(1350,8412728726838417309849),(1351,1121523864993988761),(1352,136905506832562),(1353,132506923581642),(1354,19647258394216945615552526),(1355,123708548317337),(1356,103914385440826),(1357,136904298405921),(1358,14508844018487257410486289),(1359,4888595568657619472939853511205009),(1360,963850593868234838),(1361,1121529913650503865),(1362,6752269527285920596103),(1363,39881383643388025501506792008601681967),(1364,133605830877365),(1365,36573843362457421347078166),(1366,707150362641645626),(1367,1026944423119028377),(1368,1026944424931295426),(1369,123705796796506),(1370,1445681871819423758),(1371,1982623),(1372,1445722008624758840),(1373,11843201539279130247199),(1374,9150512907648506642489),(1375,2810167),(1376,195611453197918226425913270294),(1377,1876188),(1378,8377647825138995449960361045000223),(1379,26599578080260235488083990),(1380,3383639),(1381,3088727),(1382,26296202859679909463449626),(1383,1292563332980850710),(1384,10551929459065653248025),(1385,9150593984536427307062),(1386,3514655),(1387,14315123807345938333762),(1388,1876156),(1389,29319845722916825407553568),(1390,14430003350),(1391,72846451628433328230121641),(1392,136905506963634),(1393,1094504467595583658),(1394,19647258394225192422604814),(1395,127008023109774),(1396,118211393167502),(1397,136905507012824),(1398,225328966165309991435037286414),(1399,16174915760),(1400,2941271),(1401,1035947225669755014),(1402,255042247670909137507758366745),(1403,1917114),(1404,121509928083591),(1405,15503745190),(1406,13208413754460270542886),(1407,19647110820264355939139598),(1408,1117015867454570701),(1409,14508844000472858901004302),(1410,118211795427475),(1411,16174620839),(1412,16241279006),(1413,132505715417264),(1414,3481969),(1415,614091408168631960482851913922),(1416,74962034905761082697318552),(1417,129206173802669),(1418,127007485706375),(1420,118211392684167),(1421,118211392954503),(1422,1116998273120780461),(1423,118761685803158),(1424,79172421296218),(1425,1695939),(1426,1035877396009836583),(1427,1035927975893524519),(1428,7969898772231695442056),(1429,65287897906425678936473735),(1430,113809588076679),(1431,58337054090517623562469515),(1432,2028404384168011861222355525255174),(1433,1693488165703065656),(1434,6862832853051513225232),(1435,13872496542762679066649),(1436,16175169585),(1437,19647258394225192691040270),(1438,1116998270905163831),(1439,129206509101195),(1440,13872496542762075086873),(1441,13208332681418425950255),(1442,15839232117),(1443,129207784038539),(1444,96718529974000387191210001),(1445,7084400954666115129371),(1446,13872496541113814548536),(1447,132506923581610),(1448,134156593750236),(1449,1080987066475610142),(1450,7084261359569871495198),(1451,118211393175753),(1452,279794095952431733781381193750),(1453,19647258430258388293386262),(1454,15839494325),(1455,127007486189710),(1456,111229292818681574258958384),(1457,132506990731465),(1458,16175136817),(1459,1117025764334076084),(1460,1693488158186602552),(1461,1121523315305160857),(1462,134155184119995),(1463,7416487435123968778406),(1464,1080959577744744497),(1465,8855301948225745174700),(1466,909835989265530944),(1467,3023191),(1468,113647623771502378138214455),(1469,14497276099),(1470,972895730905194646),(1471,1013428127551529110),(1472,11806208971389213605905),(1473,8412728725739107090582),(1474,1040449725315760270),(1475,118211594215559),(1476,8412710712439907877058),(1477,4624936617768750911303844604526732),(1478,118211594494102),(1479,9150670557827942875336),(1481,8412728726839155589314),(1482,7084401006900703273116),(1483,2312420019852856447709170228224006),(1484,123709823377565),(1485,9187505493132019597506),(1486,8412692695292619317442),(1487,71333707672649395509747776),(1488,1697914241036337190),(1489,132506990420141),(1490,13872496542762007986201),(1491,299615645646426766220475121711),(1492,1008905284121591904),(1493,599234011929354486219973337177),(1494,9187577558973267247304),(1496,1035947225669820618),(1497,151046518514938761147261861910),(1498,1042418959786412277015595376678),(1499,1094498966211584147),(1500,15839469781),(1501,129206509478086),(1502,8560329705972183711912),(1503,133605831188693),(1504,12986944727638752886809),(1507,136905573990569),(1509,6715263390866586460175),(1510,1085494518957547689),(1512,132505715466441),(1513,16241918016),(1514,29319845722898681519357974),(1516,1094498968359362743),(1517,123709823656081),(1518,1099011915513651410),(1519,16926990841650492131688462),(1520,136905507045596),(1521,36574286084320138514333728),(1524,1917157),(1525,131953878524016),(1526,1040449725517127830),(1527,7637843854910693818512),(1528,129207784562893),(1529,129758144356491),(1530,1099011914909311159),(1531,7261706826296608980219839304622159),(1532,16926990841650492131721238),(1533,1914087023150120998),(1534,10551929453568162258970),(1535,123615100291544634567647238),(1536,26599578134303431016497166),(1537,134156593627341),(1538,26599578080272879938953242),(1539,1090003616747077833),(1540,1085494518957400233),(1542,8855486620551492485288),(1543,1612416766616289350),(1544,118211593429015),(1545,122407096840658888262115334),(1546,55616491349509745386070151),(1547,8412728726288393060509),(1549,1085462078800461854),(1550,8929233021562488823895),(1552,1982647),(1553,11437373169657520209951),(1554,13893189767),(1555,1094492921246490777),(1556,15101296729),(1557,121509860958346),(1558,10551893412126692425745),(1559,69521204589670402503540930),(1560,1085496717980852429),(1561,972895727079563411),(1562,129206508961931),(1563,927828391166722065),(1565,1058472370632253645),(1566,136904298954967),(1567,8966198612391372693708),(1568,819754099772031030),(1569,289712427268365146958739079202),(1570,616567590146598210915469172888),(1571,289712427268365160154757873716),(1572,13208413754460270772294),(1573,39881221349444341421271402074963345544),(1574,133606502310101),(1575,15033172027),(1576,66497856829283426775498896),(1577,1094503917571219669),(1578,119311374639250),(1579,9187577552375257735339),(1580,8892199937224012447774),(1581,9187573055373639614631),(1582,8634040080387332194393),(1583,132506990280809),(1584,9003074082841747325122),(1585,851278747542053002),(1586,1040450275608510671),(1587,96718234826095207838384153),(1588,1053956123936522411),(1589,86441553801710807428620317),(1590,990891984317841462),(1591,134155184021661),(1592,128656753656006),(1593,1099010266179010764),(1594,9187505488733100589209),(1595,123708816728209),(1596,1053937981860438159),(1597,1445722007819452472),(1598,299615645461891771489036132384),(1599,72846488039968136470396960),(1600,963853886832238615),(1601,40546382714877364928629657437309501462),(1602,102265051635847),(1604,57126209611323005865492512),(1605,1044962122311000233),(1606,26599578134303431016529945),(1607,1589872377649922080),(1608,8412728714190879137937),(1609,9187573055373639614641),(1610,8117409653533988520083),(1611,1053960524197888201),(1612,8892393606853006991505),(1614,132506923172013),(1615,134155184070813),(1616,70730683870162285464510668),(1617,9187505471138766872729),(1618,103673506144330821719752736),(1619,616566683747399422821327765698),(1620,132506923532469),(1621,8117414157133615882380),(1622,1022419930287661190),(1623,118211594018951),(1624,14765400237),(1625,1062978719844114637),(1626,129207784546474),(1627,29319845722916825407553565),(1628,1121529913046163637),(1630,972895731106177177),(1631,1026942224498704541),(1632,132506990641325),(1633,136905372786883),(1635,128657290551497),(1636,1531950),(1637,9187505488733570433170),(1638,1085494518957662409),(1639,118761685925911),(1640,123709487841433),(1641,136905507012792),(1642,14497112150),(1643,132506990485703),(1644,132506990387373),(1645,1040450275608436886),(1646,128658296324187),(1647,132506721984657),(1648,1094504467595583690),(1649,133605831139541),(1650,133605830860978),(1651,10551947455322220896270),(1652,1117025764266959021),(1653,10551785325185745502233),(1654,127008761258150),(1655,136905573990505),(1656,1067481768171782315),(1657,16107651184),(1659,13097638680886774136866),(1660,73450951463264434129584322),(1661,1040450275608019079),(1662,1089975025887764626),(1663,68916704772860842274398343),(1664,15839289450),(1665,1085496717242679497),(1666,132506923507913),(1667,7084346956007787978896),(1668,8892389114799325806786),(1669,9187564043225576104141),(1670,133605830910133),(1671,129207381868717),(1672,123709823836361),(1673,1085496717913694368),(1676,129207381745837),(1677,136903963140277),(1678,14462706746241732370438),(1681,1612416766616059942),(1682,74055598822496438304047298),(1683,132505916514461),(1684,1008893188419747873),(1687,127006680727726),(1688,133605830647955),(1689,7084346957107501006992),(1690,62569364433376045434011782),(1691,107212048482320),(1692,13872496542763753201720),(1693,41377150591097325750922362480007495854),(1694,851275998628765834),(1695,9003002005453882687644),(1696,534843295611012576391082418311),(1697,1121529911972421813),(1698,71032804572534009650282690),(1699,8670987639222433071242),(1700,67706930240854047609593887),(1701,968387732895309959),(1702,134156190752941),(1703,123160135016604),(1704,129207784562827),(1706,1103514961828012178),(1707,112736502093620529255030818),(1708,10551929453568162258958),(1709,133604757094517),(1710,819750800968704143),(1711,7969961822627082592394),(1712,14955153735230604675867090717352615951),(1713,16107626608),(1714,1026942225639629000),(1715,1917111),(1716,131955220553787),(1717,1589806406348177440),(1718,571996609764109550677863374870),(1719,16174669997),(1720,873796744135131270),(1721,8966135548799832473746),(1722,8486470663288824971407),(1723,8486470663288824971398),(1727,8523413684433464967302),(1730,127007485845639),(1731,1040450824827379878),(1732,1040455773166624934),(1733,13893132430),(1734,69823878766432928203858114),(1735,69823804979453883109982342),(1736,1099001468609331356),(1737,85765866643483),(1738,11031603344631304355874),(1739,977399330801049742),(1740,70126220865746935122444374),(1741,128107534688406),(1742,1445686270402904102),(1744,127008760782983),(1745,8486511180284925698087),(1751,927843787484307514),(1752,927847083938684992),(1753,1080987069697228864),(1754,8560109002096946831414),(1755,927828394320977935),(1758,12617969311018801094687),(1759,7563957791726800871560),(1760,932325396946477086),(1761,1080987069696950302),(1762,1080987069697146934),(1765,26296202859679909463449614),(1767,7600923336362504347663),(1768,1089970077414260850),(1769,837768498281513018),(1770,15705047104),(1771,927843785403801658),(1772,12281397278),(1773,1121529362552316105),(1774,864790096045736000),(1775,36574286124867380446691360),(1776,927847086019059776),(1777,73450914551752541345202310),(1778,1094503917571063974),(1779,8486466149785069477952),(1780,1094503917638443174),(1781,1080969473349656640),(1783,121510397894802),(1784,65289410570967669760229511),(1785,129207784399021),(1786,131947905630287),(1787,131955220553818),(1788,1116976276981891161),(1789,927843785403482129),(1791,1008889889078911009),(1792,132506923630768),(1793,8412728725738905682080),(1794,73450730012249808406995078),(1795,1080977173152276544),(1796,131956429406352),(1797,896308694488260742),(1798,544755279439118145865691332752),(1799,129207381893308),(1800,136905507045564),(1801,7600878270131204579382),(1802,1099010266178748588),(1806,6494015114102747308174),(1807,65289927304997659861041304),(1808,15101263905),(1811,1013431425616298014),(1812,133605831221461),(1813,13577348635934797389872),(1814,111225640025577860217970735),(1815,8892141388778314014750),(1816,864793393640513569),(1818,123709555220625),(1819,16241639454),(1820,869298093518282912),(1822,136905036882101),(1823,15704768542),(1824,12483543070),(1825,136905372410025),(1827,134156593750204),(1829,1094503917571219657),(1830,7896161342680993431751),(1831,12483739702),(1832,1581110),(1833,65288783476248604570755208),(1834,7600878300365559554063),(1835,106115086639158),(1837,16175112368),(1838,123709823377553),(1839,1008925627905581208),(1841,9150666051479267508390),(1842,8707921672960638042284),(1843,73450951463264431780536494),(1845,15101075613),(1846,16174678189),(1849,1117025764669620397),(1851,124806650757288),(1852,8892389113697934983342),(1853,9150548930945954291766),(1854,123615100178952994481725446),(1857,136904030462136),(1858,8782877617357913024862267493269518),(1859,13208413754460270772262),(1860,132506654736553),(1861,8486430102296889712670),(1862,4464580488031405129753),(1865,1121521114201645228),(1866,123709554942109),(1868,1026919682631098536),(1869,8486430115490425069607),(1870,1974501),(1871,134706081046744),(1872,31435871654537908059422734),(1873,102264380407942),(1875,1008893188151312417),(1876,810742502202146832),(1878,9150620988537844391975),(1879,12322780866295170981919),(1880,100949106358957323512569887),(1881,11437373169657520111647),(1882,255041945144283802426570653710),(1883,11806425149670160719904),(1884,11806208974138932191257),(1885,7932973744041330139274),(1887,8265069139324829949967),(1888,23878056036510077672480790),(1890,2398328957001978265617),(1891,16711983320),(1893,68916926147300526074118294),(1894,9150688561780017922200),(1895,123708548309145),(1896,10551749296938616569873),(1899,2373324208112046637570627813646370),(1900,747805852612901954708832616486),(1901,123617129618052973334986786),(1903,74055672636498179599646886),(1904,864776900026572833),(1905,1058470720894754958),(1906,14362820694),(1907,127007485730951),(1909,8523413693231168536719),(1910,1067482318196007054),(1911,11806929638040913018928),(1912,15100780697),(1913,129206509478058),(1914,1085496716705767594),(1916,1031429878388105249),(1917,1094498968627724434),(1918,132506654941360),(1920,132504641413265),(1922,132505983754416),(1923,1022632166377712273343293677590),(1924,71032804608565555246940348),(1925,1026944423118971025),(1926,557139513063134447441856102432),(1928,14765433011),(1931,136905506914492),(1932,1085489020795371696),(1933,11142765776697263734822),(1934,9187505493130475733149),(1936,1121529913650503862),(1938,11806425149670160793647),(1939,1360184397399375886),(1940,122406174417886809864421391),(1941,133605428469948),(1942,8671010164919097745602),(1943,15100805277),(1945,132506990272657),(1946,129206173704365),(1948,15839207605),(1949,11807001702232020680736),(1950,75264598415557869253886109),(1952,1094503917570941109),(1954,113652751966364216383176756),(1955,128657223270486),(1957,16175161393),(1961,123709823328401),(1962,65288746582760457151651976),(1963,11142189231282564972561),(1964,9150404801458388541468),(1965,14206428078128464511811598),(1966,6383294111765278867592),(1968,2398346971400487747601),(1971,108202661326189092844003375),(1973,1049431081818857606),(1975,3579078226246335963158),(1976,1002758937318736161087940681743),(1977,26296534923593984359268377),(1978,75264635291046463315312792),(1980,10551893420373096783894),(1982,136903694655641),(1983,1121529913046384852),(1985,1982698),(1986,71032804635587153480974530),(1987,16174653585),(1993,1008911880251195425),(1994,136905372827817),(1995,9150404794861318774800),(1996,792356585258722879859044245536),(1998,596758430023459518457370312736),(1999,7600923328665922953231),(2000,1080949679992332315),(2002,247606446115881701447854997532),(2003,1916995),(2005,129204428341338),(2006,4316911943906366947368),(2007,7600743148397011410975),(2008,1085497268139008167),(2009,963870381855465495),(2012,240186664156269352916145717279),(2013,8596943934656338837640),(2014,2028401911008532970001525452849180),(2016,48362825760364177378099336),(2017,8117346603139205382289),(2019,86871888846983),(2020,1103507265045233832),(2021,102265185853575),(2022,6863008500583537827867),(2023,129205704016046),(2024,66498483964537087903039633),(2025,55617266144289887205113992),(2026,8117382631936224346265),(2028,9150643472447429812271),(2029,132506654679185),(2030,8264983604474263158880),(2031,129206375235754),(2033,9003069579242119995586),(2034,1080966171660509242),(2035,1612413468081176614),(2036,16376242364),(2037,113643491624268673533354039),(2038,8154420235271450837128),(2039,16108044400),(2041,74960116241692341310070841),(2042,1080977172749623354),(2043,133605092925618),(2044,1121530463137374361),(2048,68915413320603656676008073),(2049,16174784685),(2052,8523413675636834746439),(2053,65288783422209257534333078),(2055,8670834472299445149760),(2057,1094498968694874259),(2058,1026919682966642856),(2059,1049464069583937707),(2060,6862891410292029530143),(2062,124807523311784),(2063,7600896314764337471503),(2064,16644915320),(2065,15705358438),(2066,8966144558197707735208),(2067,8264843959342521901081),(2068,75264635291042613279785112),(2072,1982650),(2073,711652310518341665),(2074,12483493912),(2075,16241590296),(2076,98967590600794),(2077,711654513232846881),(2078,8855473044873370263623),(2079,9150512885652569923662),(2080,9150422813660022513722),(2081,1094503917571096749),(2083,8265069192108837552161),(2084,927820694115704847),(2085,8855139800492855271457),(2087,8892389113697733558444),(2089,8892384612848831684784),(2090,113812742217867),(2091,1058470170803527819),(2092,13825949774),(2093,564558995374124356240726499467),(2094,837701418608730139),(2095,837755296490446875),(2096,1035941171577012321),(2097,10552240204141474078742),(2098,8855401009271242760281),(2100,9150512881256066572303),(2101,111230326070529735120338992),(2102,1067478468093370536),(2103,128655343943704),(2104,12483428368),(2105,9150666047630171045977),(2106,10551947454772330766350),(2107,36574286196933771584536624),(2108,8486466127797655748697),(2112,15436562534),(2113,73753441172564230421250216),(2114,9150593984536695742522),(2115,128657894359136),(2116,13208765039629923311714),(2117,6494033124652764766344),(2118,299615645461891771488432029721),(2119,864778000075071521),(2120,4543735173391625679787588941078664),(2121,72846488553454368816849040),(2122,7084387477404552478753),(2123,34154552733070276633559054),(2124,129206508986507),(2125,16242032718),(2126,837753101695328313),(2128,12886425664),(2129,69823436044572409723961478),(2130,56825306493165181198278796),(2131,8634085138376321482785),(2132,8486367051903113371681),(2133,55616380669045303061651592),(2134,58034269170230913495998497),(2135,13577312604388730609711),(2137,16643981371),(2138,16644522104),(2139,6494015106405159256204),(2140,5030634339535196795100059580096706),(2142,74962330125735402235445422),(2143,9150670556728431075526),(2147,586820152796741659992583954464),(2148,1053969321230524623),(2149,68917073748280761298510018),(2150,70730573176184844899180738),(2151,932347389125427371),(2152,9187573042174869315735),(2153,534855084371860353594118299794),(2155,7600743172038122463310),(2157,614090803558053607940425924746),(2159,596758430023414470365864525849),(2160,61661120461090940959932552),(2162,1067482319538479302),(2163,1013430876934234265),(2164,133603750527158),(2165,534854175943384603354314457224),(2166,1085496717980844236),(2169,684626315781464088),(2170,118761685377159),(2172,864777996384026657),(2173,708176662587380121594640662619),(2174,711654509071835169),(2176,1008908578696323130),(2177,878307482668359705),(2179,1085466478122246234),(2180,74962293182703810289180872),(2181,1085496717645291693),(2182,131956429406298),(2186,71335294236807155785498762),(2188,1085489020795371569),(2191,1916987),(2194,73450582442805770187129014),(2195,16926990787607296603275286),(2196,65289927079803932852248712),(2200,132506923163793),(2201,96723215973969593341706272),(2203,864776896872398881),(2204,255035295351214087569393582094),(2206,8486322008206566809616),(2208,1044962120432033961),(2209,6715299469140554866704),(2212,8855473083357954695207),(2213,72544035498842526474166311),(2214,75264487744115471537578184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576199 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac395865113d5 0x339c100808f1202 0x192c32a87990eaa 0x69c4ef898b11de) (w 0x194621384251262 0x80404782eb13d5 0x1cec3af865b0a32 0x1944356880b0f46)) (q (w 0x19ec2008425084e 0x1e9c4ef898b11de 0x270c1128981034e 0x114449880c313a2) (w 0x1a644fa86952062 0x157c56b42eb9f06 0x1d4c67381cf1202 0x2b6c3cc879b0eaa))) (q (q (w 0x14e429d82eb1d6e 0x23bc7c1869913ea 0x8943d389df1316 0x69c06189d10bd2) (w 0x40c422889311386 0x18844a68ada839f 0x2d74346841d1ba2 0x40c468c81cf0e3e)) (q (w 0x17a44c08ef30f4e 0x274458489c3044a 0x3e0c18980f90186 0x149425f89b2839f) (w 0x8042f0808f0afe 0x139c3aa87d30406 0x9140cd42eb984a 0xe401789b3183a)))) (q (q (q (w 0x254292884d097e 0xacc18c4039811e 0xbcc3ad842b0ef6 0xe2401c8a590406) (w 0xbac3cc8469078a 0x277c47790310802 0x8944c088950f4e 0x2b1c06189d11386)) (q (w 0x14940cf8141094a 0x28bc05a841b1366 0x260421b87e31aaa 0x30c4e889c3044a) (w 0x114449888950a86 0x1e5481b4039a062 0x165464a89b3048a 0x106c6b881110206))) (q (q (w 0x213401c800d0376 0x1c7434c89f50a7a 0x10dc4c68f830e3e 0x3e427d85432062) (w 0x2c2411289c30626 0x73c44a80c313a2 0x13425a84e48073 0x128c6e887e30ce2)) (q (w 0x48408f811b0dce 0x312a159c98d13c2 0x7e43f18d4101be 0x9141598c9503e6) (w 0x28439142b3886e 0x1d2c10180ef0136 0x156c3cc879d0eaa 0x2b5c1599037022e))))) (q (q (q (q (w 0x150c27d909b109a 0x27d4299853d0a76 0x1c7c38e869f0d32 0x262c4778f831a32) (w 0xc4c07c845f13be 0x30c4e88b09044a 0x180c08bd031086e 0x270c2ec85e70bca)) (q (w 0x73c44a80c313a2 0x30746ed89b285d7 0x213437182b30946 0x1a644fa853d0052) (w 0x281468c871f0e3a 0xe1456d85430f32 0x260401c8ef308ce 0x73c44a843705d6))) (q (q (w 0x27847c1867b2062 0x1e9c22f89c3131a 0x2c24112831301f2 0x2dba01cc0c313a2) (w 0x128c3b782ad01ba 0x1b8c61285230a3e 0x1c7434f86870566 0x1074651804b0e3e)) (q (w 0xa3c1b8877710e6 0x3744498894d13d6 0x26344f08d1b08a2 0xb4407c87a708be) (w 0x40c401c82dd05ca 0x8941898f8313ea 0x166c06189d11612 0x29941698784839f)))) (q (q (q (w 0x2eac3fb89b30f46 0x73c4fc80290b42 0x213407c845f0cf6 0x14cc84d8f830a7a) (w 0x2c24112831313ea 0x3bb2014c0c313a2 0x107432d871f011e 0x8943048adb0fca)) (q (w 0x17a408b8894839f 0xa40e785d90bca 0x27d429c85332136 0x277c4c588ef1f06) (w 0xc4c07c87a71386 0xe406189d11612 0x3e0c654834c8053 0xa681889930052))) (q (q (w 0x3cc5e987a71175 0xc3445f4039a062 0x148c04780b71c6e 0x14cc84d853d109a) (w 0x40c434c868713ea 0x30c4e889c31f06 0xb4407c80390052 0x141c5208a58822f)) (q (w 0xc3444a85ff034e 0x270c7c190311302 0x3e401c80c313a2 0xa438d857505a2) (w 0x45e08b81cf9612 0x2f4a159d03108a6 0x104415942d381e6 0x155c3ee42b3a062)))))) (q (q (q (q (q (w 0x26344f085b101aa 0x19a427242eb8bc6 0x128c02786210966 0x2f1c38885750d1a) (w 0x27444c689e105d6 0x3e0c77980290186 0x28143f088c0809f 0x1e12175c7990f42)) (q (w 0xd36175830d88a2 0x14cc426909b009e 0x2244fa8dd10a7a 0x30c4e8867b0a4e) (w 0xa422980f90bc6 0x117c15990311f06 0xc3671e830c8113 0x21cc3888c750dfd))) (q (q (w 0x156c1868785078a 0xe44c689e108d2 0xa4229845101f2 0x14cc84d8ef32062) (w 0x30c4e8845f0112 0x1ab2159c2b31f06 0x38f406a869519de 0xbac58687e10dca)) (q (w 0x19ec159879f0f42 0x178c06189d11f06 0x40c404480390052 0x40c44c98f830256) (w 0x10c44908e988113 0x1a644f09031039e 0xf3c6b540d59f06 0x11444fc89310b52)))) (q (q (q (w 0x40c44c085150e0a 0x178c06189d11386 0x1884169845f0072 0x1a3c2838d09169e) (w 0x27844c680290d32 0x4ca06ac0d51f06 0x39cc885884d0a6a 0x40c406a843506a6)) (q (w 0x27444c689e11f06 0x117c04480290186 0x3b9c3b440d585a6 0x1a3431086650966) (w 0x141c251898108a2 0x1a8438d868f0aea 0x9ec21a82dd19d2 0x26344f08f832062))) (q (q (w 0xa406189d11386 0xb4c22f80d506c6 0x13c4c0412b8112 0xd8c06189d11386) (w 0x354095835f022e 0x13e169808908be 0x1c5456d859b0e05 0x30c4e8804f083a)) (q (w 0x2dcc01c80290bc6 0x354095835f058e 0xd3404482d308be 0x40c407c80d513ea) (w 0x30c4e88f830cf6 0xb4c22f80290bc6 0xa6104903108a6 0x40c4218843512e1))))) (q (q (q (q (w 0xaf41db82a48073 0x191c310404f8066 0x1bdc615851d0d1a 0x1a8438f871b0d1e) (w 0xe44b883f905ba 0x2260798f832062 0x26f2061c21d1041 0x43e45d38dcb1b32)) (q (w 0x27145b389b70d2a 0x30c81b83f51e16 0x103c71b80c50196 0x25d44dd903108aa) (w 0x3cc5e9808f01f2 0x3449183c506ce 0xb0c1658e011382 0x13c1be80130112))) (q (q (w 0x1c1c7c183930626 0x2fb44de404f8052 0x425c5ef828f1f66 0x2acc4db40899246) (w 0x22406ac21121f2 0x38dc06580c3206e 0x2f4c047831301f2 0xa4383892301e6)) (q (w 0x45e59089b68113 0x13a095ce011381 0x2b92027d03108a2 0x45a0e7ca950756) (w 0x364208bc2450492 0x45c788856f0c16 0x269c81b81930332 0x1c1c491804f011e)))) (q (q (q (w 0x355467e8e370052 0xc4610837d072e 0x3cc5e983390056 0x30a015c31301f2) (w 0x13845c440c3879a 0x269208bc193032e 0x191c6e5838d1d96 0x2d1c4e28621079e)) (q (w 0x202c356864b0dfa 0xac32d88dd054a 0x25d44dd81170422 0x13c46d89731372) (w 0x248c71b80c3206e 0xe5c13e808f06ce 0x1c1c72389c10672 0x3e40798bd30052))) (q (q (w 0x1a541be8f110626 0x33f46aa871b0d3e 0x1a02015cf831842 0xf3c5ef821103de) (w 0x1ac03186ff138a 0xc40b388dd1466 0x1c6c34f802b0252 0x13c4ba89bb1f06)) (q (w 0x248c71b80c3206e 0x2f4c1b380290e0e 0x355467e808f01e6 0xae610837d072e) (w 0x3660cc80d9032d 0x27044e283cf0111 0x3bcc06c8d0918ea 0x42408180c50196))))))) (q (q (q (q (q (q (w 0xac00680130222 0x3e0c71b80c3206e 0x23c18989751376 0x13c1b380f317a6) (w 0xa43838c211246 0x13e09a8b588057 0x106481884550055 0x206c7d9402ba062)) (q (w 0x106c172826b08a2 0x2964542819f0252 0xa438389751f06 0xac047831301f2) (w 0x210478589b68113 0x88487c90370207 0x25d44dd8109843a 0x3cc5e980290e0e))) (q (q (w 0x22481842099c6e 0x2bfc7de8a948113 0x2ab4018881b1f66 0x23c46d89b90392) (w 0x106c03581bf1246 0x226228808905a2 0xa438390310802 0x2f4c19c8e370056)) (q (w 0x82418980f901e6 0x146c29584ee8567 0x134c52a84af2136 0x26f446e86ad00de) (w 0x504147881b05ea 0x1dd44918fb305b2 0x1cbc3da87b708a2 0x80c07a805f1cfa)))) (q (q (q (w 0x1e6409480270eaa 0x2a545728b3b1112 0xacc20e84371d6e 0x82432d87c11016) (w 0x19ec81884010672 0x236c4b989b91f06 0xc4c07c80290e0e 0x38dc0798bd3011e)) (q (w 0x3e0c4908038804f 0x149c196808880bf 0x2f4c818840100be 0x270471b802b01e6) (w 0x3e0c0148707004e 0x6ec0f740278412 0x11441e7892280bf 0xe9402f90fd0a42))) (q (q (w 0x38f472389c50da6 0x35c88380dd0072 0x40c434c86b506b2 0x3cc5e980290e0e) (w 0x9c0068013018a 0x3bca02fcf830626 0x209c18b8a3305a2 0xa3c3cc89bd146a)) (q (w 0x2bfc84b8a691f66 0x32c4ba89bb1f06 0x40dc013800d0026 0xce471b8923134e) (w 0xa4383805f1382 0x2f4c047831301f2 0x16fc06c408981e6 0x30ca07ac1291f66))))) (q (q (q (q (w 0x4a47d980f50b7e 0x41c63a80d881eb 0xb4420d8ef30202 0x73c20e80f5150a) (w 0xf141e79037138a 0x11444918089134e 0x25d44dd8f832062 0x31471b802b011e)) (q (w 0x9c00680130196 0x1c1c02f89c10672 0x3e40798bd30052 0x26ec71b81090626) (w 0x2f4c014870712ea 0x9e818845501e6 0x2f52015c9211f05 0x1ae202fc21f1bf2))) (q (q (w 0xf3c29040898c9a 0x441c71e89c501b3 0x43e42fc89b681eb 0x3b8c32241018d02) (w 0x1ffc05389bd2136 0xa43838f83062e 0x38dc013831301f2 0x383a084c2d1156e)) (q (w 0x166c63a86090bc6 0x27147858701136e 0x11a463383cf206e 0x1c1c4ba89bb1f06) (w 0x2f4c18980f90052 0x1e643be87e101e6 0x3cbc4db4209946a 0xace108868121f2)))) (q (q (q (w 0x1bf43718b9d0e01 0x1cdc32289bc85a7 0x2d9c1e786950d06 0x148c29282d3138a) (w 0x426c4ba89bb1de6 0x3e47c1853305d7 0x4241578bd3004e 0x2dcc55b82b30412)) (q (w 0xa438389c106c6 0xc4c1af82c70576 0xbaa186c32d01e6 0x3c2c81b89a7014e) (w 0x824084830d136e 0x2dcc1af82c70576 0x3e44ba89bb1f06 0xcb45e98e37004e))) (q (q (w 0x1c1c4e08ab70566 0x3cc1b182af0052 0x1c447a41098626 0x128c5af8c2b0026) (w 0x1a342ba85070c42 0x1a846588f350e36 0x3e0c818810905ba 0x248c01389751376)) (q (w 0x128a038c0290e0e 0x2484603835d2216 0x1c1c4ba89bb1f06 0x42607983130052) (w 0x424c292863f0c41 0x1b4c07a81091512 0x1a6438f8e470aea 0x3e0c81882b300e2)))))) (q (q (q (q (q (w 0x3cc5e98ab7004e 0x1c601487071246 0x271436083cf075d 0x29fc16981410b0e) (w 0x1294757909b14c2 0x139c31086330c8e 0x26ec7c1868f0d1a 0x3e4014870712ea)) (q (w 0x2adc71b80270626 0x13ba07ac0f317a6 0x14ac17b87b700c2 0x426c030cac51d5e) (w 0x191c34184a50a46 0x41ac1e789bd0c8a 0x1a5438986fd138a 0x104401589c101ea))) (q (q (w 0x236c4b98f830cf6 0x38dc013831301f2 0xe415d82c70586 0x1e6456487b90f12) (w 0x43f4233879f161a 0xa43839031086e 0x2f4c20e832d156e 0x1c1c491807101e6)) (q (w 0x254581402b8052 0x12c7d9884100e3 0x3d61fa82cf151e 0xb3c110804b1081) (w 0xdfa084c3f501ea 0xfbc71e86e50d3e 0xb3e292909a8413 0x2752169c3cd0761)))) (q (q (q (w 0x43e408142dd8442 0xbae4ba89bb0442 0xcdc04a8ab507f9 0x192c326812a861b) (w 0x9c29982ce8257 0xb3e01382ce869b 0x269c4208f0b206d 0x26ec16780a70a6e)) (q (w 0xce455b8e3712ea 0xc4c07c80f317a6 0x1c1c1a689b71246 0x144438f42cf8052) (w 0x10dc81b884106fb 0x1a0410e82210202 0x25d44dd90310422 0x2f4c55b8e37004e))) (q (q (w 0xd344db802b01e6 0x3eac16780290e0e 0xac01487071f06 0xac2938f82859f) (w 0x1b8c1fa8702869b 0x192c4e28c750946 0x426c31d8afd1de6 0x1e6405382d1140a)) (q (w 0x43f475b8ae50eee 0x40c420e84370072 0x12944ba89bb1f06 0xdc481b8339059e) (w 0x38dc18980f9051e 0x2f4c1a689c1156e 0xa4383892301e6 0x2d9c1e790c68073))))) (q (q (q (q (w 0x1714250437f938a 0x26ec06a837f1f0a 0x26f431089c112ea 0x1fdc69140d584fa) (w 0xec32d837f0212 0x426c26380a705d6 0x26e47c1827d01aa 0x129401588db12e6)) (q (w 0xdc481b8339059e 0x38dc18980f9051e 0x2f4c1a689c1156e 0x26f401c892301e6) (w 0x40e201cc0290e0e 0xbac51040d59be6 0x12941e78afd0fee 0xdc481b8339059e))) (q (q (w 0x38dc18980f9051e 0x2f4c1a689c1156e 0xa4383892301e6 0xfd43388a8e8213) (w 0x16fc7be80d50072 0x40dc3108f832062 0xc4c07c828f06e2 0xd344e08ab71c6e)) (q (w 0x271449180f317a6 0xa438389bd0212 0xab407a80d485d7 0x40c426d84b50412) (w 0xac4ba89bb1f06 0xdc481b8621059e 0x3b0484d8109138a 0x26f414782eb1f66)))) (q (q (q (w 0xd344e083391246 0x3cc5e980290e0e 0x2adc71b831301f2 0x19d410480d481eb) (w 0x26ec7c190310072 0xdc481b862112ea 0x38dc18980f9051e 0x2f4c1a689c1156e)) (q (w 0x4244e2892301e6 0xe60148707137a 0x84411080e91081 0x1c1c01c84dd01ea) (w 0x2adc71b80270052 0xb3c01580f317a6 0x1e643dc80608073 0x308a030c33908d2))) (q (q (w 0x12f453f8fb311f6 0x1e2456480612136 0x3e0c33d84690f32 0x2adc71b88db12e6) (w 0xce416784a51246 0xa4383834d1382 0xc4c07c80f317a6 0x26da030c0390c66)) (q (w 0x10dc81b884106fa 0x87411090f90202 0x26ec81882110d02 0x2adc71b802712ea) (w 0x1c1c01580f317a6 0x3c2c420402b8052 0x14cc29b810281eb 0xd344e089751376)))))))) (q (q (q (q (q (q (q (w 0xac03083cd206e 0x1c1c49180f317a6 0x18fc06a41038052 0x3567be8b6b0e02) (w 0x426c06a8a6118e9 0xf3c81b89c50206 0xac03083c5079a 0x40c449182cf0072)) (q (w 0x1c1c4ba89bb1f06 0x3cc5e980270052 0x1af2013d03108a2 0x3aa014c7f7103e) (w 0x8743d6402b84a2 0xe68478869115e 0x273a030c5390f85 0x6f450d40d5a0ca))) (q (q (w 0x3ce10885ed14f6 0x2722081c0a71169 0x2c8c4b641099df2 0xb3e0538cc88413) (w 0x262215cc4d30571 0x4d42c242eb9986 0x2ac21a6c5a30627 0x3a7430a861317a2)) (q (w 0x153c0ad859886fb 0x3ebc454437f897a 0x9bc2458bd8870b 0x28ac534438d84d6) (w 0xeae1a48e88874b 0x28ea1dbc25b01d5 0x367453444af8b42 0x10d416d841a89df)))) (q (q (q (w 0x38b433f87fe85b7 0x168430444fb8672 0x196a28cc5e30a23 0x25489c452b814e) (w 0x16c43824537866e 0x10c12d45438a2a 0x20c2072c0e701ca 0x114c67840e7816a)) (q (w 0x31742c145578836 0x1a04336455b935e 0x41b22afc8ad12b2 0x1c344b1457f8c5e) (w 0x415450545a9926a 0x20d438688488b8b 0x182e3528cc08c07 0x18be1aa83f108f5))) (q (q (w 0x22044518215106d 0x1c2c316415f82be 0x1c2c853462da26e 0x180422a90f90c77) (w 0x3c2c424463f95ee 0x22dc10e822110de 0x26144ec8af708aa 0x194631f828512c6)) (q (w 0x194438584550565 0xace57b844915ee 0x17b2328c44915ed 0x1b2a32ac22b1536) (w 0xf8c0e146698db2 0x946128862e8387 0x357a317c49d187d 0x127c7f1467196f6))))) (q (q (q (q (w 0x181622486048cff 0xc32340c21d134d 0x3a745c7430d8442 0x1af65bd8c2e8d0f) (w 0x4422360cb7b1e59 0x9fc56f46e3892e 0x1b9e24f8a028dcb 0xcea0d2c2170349)) (q (w 0xf8c099433b8c4e 0x14de11085368267 0x34ea2e2c00b0b89 0x87c3ca46f79986) (w 0x1c1e24c8a9e8e07 0x1c7a389c5cb21a1 0x9145c547158d46 0x1da63188d248e6f))) (q (q (w 0x17a0b5cb7b02d5 0x22ac2f7405f82d2 0xe462d683908bdf 0x19fa0abc6e902ad) (w 0x126c4b3467f892a 0x127e24f86e28edf 0x1b9a371cec718ad 0x9fc31146e7892a)) (q (w 0x25419b88868c47 0x160c7d686ee8f0b 0xfc41f5800e8f2b 0x15046ad8ba48f37) (w 0x15f47c1855b10de 0x3fc0b3455b93e6 0x1e9e19b8a9c81ff 0x1e1a3d6c4b50945)))) (q (q (q (w 0xebc1c3856501e2 0x4d41e98b4102e2 0x1f443c8874f0b4e 0x20223c3cac9102e) (w 0x32942c147b58cce 0x1f4e22a8af68f6f 0x26123f1c5a11bbd 0xa1240dc9750e16)) (q (w 0x10c473b48279bbe 0x1a9c20d484d886a 0x1c7470886590a1a 0x2f1c404865f109a) (w 0x3e0c57086d915d6 0x4084437caf70afa 0x1f4c71f48738b36 0x1c742868e10910f))) (q (q (w 0x199442684a3112b 0xa9245bc6d90cce 0xba431186470016 0x114c54386a709b2) (w 0x1964286841b0946 0x15f46b3871d1c22 0x21bc2b388b70db2 0x122c5708a4b1012)) (q (w 0x3752353cf8315ee 0x160c3e887a308ca 0x107442683f50aa6 0x22dc66983c50d4e) (w 0x21bc52588090ace 0x1504439902115c2 0xacc6b38f830916 0x2bdc32887d30afa)))))) (q (q (q (q (q (w 0x1a9c54890208d4f 0x2d5444f46a79f06 0x135c1c1833a90df 0x1e6437686ef08ca) (w 0x9841978339144e 0x2bfc6e587590eaa 0x5040538f791582 0x21460a0885090e7)) (q (w 0x1c7245dcf791991 0x18d425648bf909a 0x12b407e8586895b 0x16c0128264895b) (w 0x2ff47598c23084a 0x1d7c3c884651ab2 0x425646358f46 0x204c3c08f4506da))) (q (q (w 0x9cc399872b0f66 0x11a41588383084e 0x1e647598c2308ca 0x5043ac87550e6a) (w 0xac43ca44ad879e 0x11a42d284270f67 0x207c3cc84ad08ca 0x2b3489387550fa2)) (q (w 0xf3c0d38c6b0c6a 0xe0c07648c18282 0x1e6423280ed88d2 0x2b348938bfd0eaa) (w 0x39b463448ef8282 0x11a4534832d1fde 0x3c2c14248f581f2 0x289c3f0855b0a22)))) (q (q (q (w 0x1e643ce87a11592 0x276437482b311ea 0x3e47628849130a 0xf3c3e98e3f0282) (w 0x19446ea8d671212 0x176420d84530d4e 0x224421b88ef033e 0x3e0c35d899d1182)) (q (w 0xf3c57b84010566 0x19446ea8d671212 0x239c3e98e3f0d4e 0x156e385898313ae) (w 0xa2c197881510e5 0x2b0457f8dcb051e 0x6b422980f9014e 0x2bdc20082b311de))) (q (q (w 0x1a9c3288dd5079e 0x24243e98e3f0282 0x1c2c4eb88e71ace 0x15142f048c18ab6) (w 0x20941b685eb09d2 0x1d9413987950f06 0x11a421284270562 0x1f5c40f879908ca)) (q (w 0x2b3489387550fa2 0x23040d38c6b0c6a 0x239c4eb89830ab6 0xacc7c186bb0e16) (w 0x37541e78af70802 0x38fc0a086a70ca2 0x13a66b389090fa6 0x161c25488730529))))) (q (q (q (q (w 0x1b5c1b6800101fa 0x204c3c1876d0b3e 0x1ccc3b287610f2a 0x1d543cc84690562) (w 0x449c5fe8425084e 0x236c0a0855f159a 0x207c3e881c91372 0x3f61e789730c6a)) (q (w 0x1e643aa89cd01e9 0xa14396842508ca 0x1e545d285a110ce 0x236c4dd8141102a) (w 0x207c3e889751372 0x10041e789730c6a 0x2cc207acf830d76 0x2f7c5ad80a3084a))) (q (q (w 0x236c0a083cf01ea 0x332207ac9b912e6 0x37542adcaf70666 0x28c6ac45e18ca2) (w 0x2d6c3cc82650eaa 0x504138842708ca 0xb3c57f45eb8346 0x3d23ebc3cf0282)) (q (w 0x68c2f587d70bc2 0x3e0c35d80fd0342 0xf3c57b84010566 0x19446ea8d671212) (w 0x25cc3e98e3f0d4e 0x3ec40a40f589d2 0x2bfc6e58873065e 0x29c560828f0516)))) (q (q (q (w 0x3d4477845301f2 0xf3c57b84010566 0x50435386511baa 0x359c48487d31c7e) (w 0x3d627489b911b6 0x1e246ac8d611845 0x3e447a87990eaa 0x10dc0cf841b08a6)) (q (w 0x1004159888911de 0x19446ea83cf15ee 0x24243e98e3f0d4e 0x26e44b988db1ace) (w 0x3f607a899d09d2 0x39f43e38a6f0655 0x267446d81410142 0x25cc31a87d101ea))) (q (q (w 0x242435383cf09d2 0x10043288dd51ace 0x3e0c35d82b315ee 0x1f4c71f80fd0342) (w 0x68657b8cc9011e 0x169423284270f29 0x1d5425685e10f32 0x6846ac8aff1b96)) (q (w 0x3d44dc88db0282 0x3f431a881f0fa2 0x1a9c1e784e912e6 0x19446ea8d671212) (w 0x2bdc20087d31c7e 0x6867c186bb0566 0x1e642d287b308d1 0x2ff42138755095a))))))) (q (q (q (q (q (q (w 0x6842af8acd224e 0x72431a87d1103e 0x25cc4dc80f501fa 0x38fc0a084e911b6) (w 0x1a9c4848dd5079e 0x1f4c3288af70802 0xacc7c186bb1ace 0xcec5348cc881eb)) (q (w 0x1b5c57b8633091e 0x1ccc36688131012 0x1bc437782b70da6 0x11a47c186bb102e) (w 0x114c57b40fd8566 0xeb418880f90343 0x68e7c186bb0e5a 0x80410181370ab6))) (q (q (w 0x109c07e87550f12 0xacc2328469084a 0x123e167899c81fb 0x202457b84ad95ce) (w 0x1bbc04786d30d9a 0x1e743aa8a270406 0x11c15980fd0f32 0x3f67c18d6701ea)) (q (w 0x3f44eb870b1371 0x3f66b3911f1212 0x1db453480010529 0x109c3b0833b0e5a) (w 0x189c26b82b7084a 0x1bb41d7846508d2 0x1d5451387350f32 0x610091270eb2)))) (q (q (q (w 0x1b4c4048633199e 0xacc35d86cf0da2 0x24247c180f5008e 0x166c57b84011ace) (w 0x23c256429581fa 0x11c57b82b30406 0xeb2256cd6701ea 0x1cb43b08a691a3a)) (q (w 0x189c26b82b70676 0x43768137027a 0x1194213842508d2 0x2a0409b836c8003) (w 0x1e043b282b1224e 0x157436b880d101e 0x109421380010c52 0x1cd43cc846508d2))) (q (q (w 0x12b43ac8755144e 0xacc7c186bb0c66 0x2bdc2008d671212 0xa3c664400181fa) (w 0x193435b8fee81fb 0x1bb419682b18c96 0xacc3cc881708d2 0x202436686d32046)) (q (w 0x18e215bcf830002 0x26c0d186250c4e 0x109c66483110666 0x10046b38909084a) (w 0xac437641a395ee 0x68c232879d144e 0x1b4c81182b3065a 0x68e7c188090d9a))))) (q (q (q (q (w 0x19347f790b9091d 0x11a43ce8a270dda 0x1e2450282030346 0x4dc09e82b70eaa) (w 0x1ba45258ff70566 0xa54245890915ee 0x202436686d32046 0x359c07a80470002)) (q (w 0x3f489341a39f06 0x242400090230346 0x66b382b315ee 0x4473870b11b5) (w 0x359c1e789088003 0x68e299899c81fb 0x221a14ac4551c7d 0x2222000c0fd0002))) (q (q (w 0x1652158c8910e16 0x7dc0918175030e 0x1b45c2803f03ea 0x5d6137807500ce) (w 0xfc65f8d8718c9 0x9ec18082a50e3e 0x106c0ba801305d2 0x1b443708809195a)) (q (w 0x11c5258ff70d9e 0x10dc2298d6701ea 0x1c720bacaf71f06 0x20243618b85007e) (w 0xade291803e830f 0x2124188c3371225 0x7d40fb8123048a 0x19c0c38ce5056e)))) (q (q (q (w 0x106c63c82d100ea 0x153c40081bd05b6 0xacc22980f902ea 0x359c07a80471fee) (w 0x261457b84371f06 0x12e438388488247 0x166c00784a307fa 0x1fe469386a30f32)) (q (w 0x17bc1018fef0eaa 0x26144eb88e7014e 0x10dc38e86e10e3e 0x61e7c18af70562) (w 0x21245a480951471 0x3e40c3899d14ca 0x292c7fb82b308a6 0x3f47c180f5008e))) (q (q (w 0x48c57b8d671212 0x1f4c71f82b10e16 0x13f428f41878002 0x61c01f85fd097e) (w 0x11c38581230016 0x38fc6b38f8301ea 0x48e00082b10fa6 0xa14096812f00bd)) (q (w 0x178c65f85f90ede 0x3b41d7405f92ea 0x1d643aa87350f32 0x4bc4cc8201224e) (w 0x61e0478b1881db 0x165c2cd87f90406 0x3e0c52584bf00be 0x4b40aa82b10dd2)))))) (q (q (q (q (q (w 0x48c46d89b901da 0x1f4c71f8af70802 0xacc07e80011212 0x17e6b380f5008e) (w 0x33fa0fbc2cf0405 0x3e42f78fef15de 0x1e64234832d0342 0x17c4ce81f70eaa)) (q (w 0x3d40238a4b1fee 0x3b409689751f06 0x100409188db1372 0x24243e98e3f15ee) (w 0xacc07e80011ace 0x914188884080bf 0x19c03682b703ea 0x153c16888dd00ea))) (q (q (w 0x2ab40ba80f90836 0x3b4096805f08a6 0x48c46d89b912ea 0x38fc20082b1086e) (w 0x43e98af71212 0x3d402382b301fa 0x2db2000cf831ace 0x11246ea405f8da6)) (q (w 0x4076caf700cf 0x2bdc8a0884c8003 0x17f46c841239012 0x16c42db81231e2e) (w 0x22dc5758cd30b12 0x1b64548848d1012 0x457b902115c2 0x3d40238a4b1fee)))) (q (q (q (w 0x3852000cf831ace 0x2a1c01f850d0a86 0x1b6478b8e11091a 0x3d40238a4b15c2) (w 0x112420d8f831ace 0x48e57b8001033e 0xfc2ab8c791709 0x1c7438d8a871012)) (q (w 0x359c07a80470d9a 0x67c229841b1f06 0x209a0bacaf70002 0x31940fbc59b04ae) (w 0x1b4c24688090d86 0xb3e7c1803f0bc6 0xb6e6c78da115cd 0x9aa0fbc5e303ed))) (q (q (w 0x153c0fb8a0f145e 0xfc16786d10916 0x3d40238a4b0566 0x3f420d8f831ace) (w 0x11246ea81232042 0x1b4c57b8001033e 0x1e6479d41f782ea 0x408c147831b146a)) (q (w 0x1642167c0a70566 0xb3c5e684b70d86 0x3e0c6b380f5008e 0x1a0409642cf8cde) (w 0xb3c5858a33065a 0xbdc7f786a30946 0x5c291899d014e 0xc042bf8c7905d2))))) (q (q (q (q (w 0x1b840fb871f0aae 0x48c81080fd02ea 0xb4407c8dd51c7e 0x106c229844908aa) (w 0x11c5258ff70566 0x40cf8f8301ea 0x48e6b3890915ee 0x166c6c786c318c9)) (q (w 0x3f427d86ef2046 0x3e0c36986d92042 0x359c48480f5008e 0x1e745138799146a) (w 0x375475b879f161a 0x107407c8af7085a 0x17120bac2b30246 0x5d43668809097a))) (q (q (w 0x3e0c6b380f5008e 0x38fc0d389bf0016 0x48c21b82b108aa 0x25f20bac00115ee) (w 0x188c2e284bd0962 0x5c7fb81751fde 0x3d40238a4b002a 0x10d42188f831ace)) (q (w 0x5d657b84550246 0x202436686d30a59 0x375407e8f830566 0x3f657b8123085a) (w 0x1ac432386a31b19 0x408407e8663160e 0x11c5258ff70c46 0x3f66b38f8301ea)))) (q (q (q (w 0x2b943cc828f068d 0x3fbc19c8eb7039e 0x5d44ce80a701fa 0x69c46d8973137e) (w 0x5c00a84551c7e 0x3e0c07a8a4b0566 0x10746b389090002 0x10dc1588431086a)) (q (w 0x2bdc091842d1baa 0x73c1a3417581f2 0x3adc3cc8339014e 0x408445b8cd2839f) (w 0x2bdc7c183c5079e 0x22dc8a08cd283ef 0x425c0478ae6859f 0x279c29242e98512))) (q (q (w 0x191c32586f10b36 0x7dc167902105d2 0x73c4ce8a7f05b6 0x11c5258ff72046) (w 0x359c4848f8301ea 0x25d44df897311b6 0x115471f81a72072 0x421b82b102ea)) (q (w 0x1e745138431086a 0x2bdc2168dd51d6e 0xacc091841d01f2 0x2024570902082eb) (w 0x2c340ba863309f6 0x3adc3cc879f146a 0x359c48482b31f06 0x3e42168dd5083a))))))))) (q (q (q (q (q (q (q (q (w 0x115471f81a7137e 0x2bdc09184370562 0x3f47f741758002 0x69c4ba903902ea) (w 0x10d400084551c7e 0x48c21b82b10862 0x657b845315ee 0x417207ec29b1dbd)) (q (w 0xb5c4ac41239b26 0x25020bac9bf132a 0x409c43441cfa12a 0x405c35841f7a076) (w 0xace65a869b0d6a 0xb3e433812f1245 0x71c0e0806503f1 0x198c7d8864485af))) (q (q (w 0x17e02f8dd485d3 0x24ea17bc0e306c5 0x6ce45489950366 0xc0653c905f0405) (w 0xc462a783790da1 0x99219dc06b038d 0xc2446843478702 0xd8e5708f1717c2)) (q (w 0x273c4e98a1111f1 0xcf619e8968885b 0x245a247c86f1179 0xf3c4fb44ad8df6) (w 0x22f226bc92f12ca 0x43b2274c8b51a72 0xc245f042b38566 0x52c85543099e2e)))) (q (q (q (w 0x13f6519912889f7 0x4232296cebf115d 0x267c43189a3207e 0x29c4cf45579336) (w 0x52c089455b9172 0x16963708c6e8abf 0x160216bc2d703e5 0x362481145c58952)) (q (w 0x16422f0c289051e 0x17ae2be8cd52196 0x205c403805f1681 0x41ba890907a6) (w 0xa5202fcaf7004e 0x17c3c483af025e 0xf4c2cd83670422 0xdd448485b9025a))) (q (q (w 0x408457b80270002 0x184c40d82570b6e 0xfa02fc81b04ae 0x2fa4013881b219a) (w 0x17e5f4805f0c1a 0xa561478cdd164d 0x11943cc8789075a 0xee407c9021079e)) (q (w 0x375420e862d08a6 0x1c7464f8c73199a 0x1b1c36484a316da 0x24241b3881b0a92) (w 0x2bdc013800106ea 0xee602f828517d2 0x4b465e88bb1c7d 0x1e2456a8817166e))))) (q (q (q (q (w 0x26741ba89090f1e 0x202436586d30962 0x136c5759021096e 0x42ca81290b22) (w 0x17c142802715ee 0x24241e780668bdf 0x2bdc013800106ea 0x205c30386ee80cf)) (q (w 0x19c1d787890bde 0x2bac36590210da6 0xd9c25b84db1012 0x17c14283751212) (w 0xee42c885950252 0x19e0138af70002 0x128c36f840f0e39 0x2bdc000881b00ce))) (q (q (w 0x2033cbe9004e 0x408a1dccaf7081e 0xecc3c68a4f15fa 0x1af422980f90bc2) (w 0x4a41ba890906ce 0x42c884a50b2a 0x68a2f7c02715ee 0x1a8c7f785ef14aa)) (q (w 0x408436386c50a12 0xee478b871d0e3e 0x9c0008067092e 0x3192033c05f050a) (w 0xfa0d1c8090d92 0xee60138067145e 0x2fa440d8cc70945 0x19c01f81a319c6)))) (q (q (q (w 0x2102284c0270002 0x2b5418c8ce7066e 0x17be3c6878f0ef6 0xeb409483c5032d) (w 0x30c09685ef0766 0x2ec0578e3f04ba 0x148c15880d3011e 0x9b428485070bfa)) (q (w 0x11246ea863f0772 0xdcc1bc83671036 0x2bdc00083751212 0x9c01f805f050a) (w 0x68603381a101f2 0x68c0d085e11991 0xdd44848067007e 0x19e57b80270002))) (q (q (w 0x20243628fe9105d 0x103c22980f90bc2 0x9c00083751212 0x1a8c7f741a195ee) (w 0x30c09685331466 0x38fc38f80f9014e 0x206c22a840f08a6 0x41ba890906ce)) (q (w 0xa145f48af7004e 0x267401f806700be 0x11246ea81a10347 0x24220d0caf7004e) (w 0x9c0008375052a 0x16fc096425d95ee 0x13bc1e783cd2042 0x24241b38dd50c7e)))))) (q (q (q (q (q (w 0x2bdc013800106ea 0x684033805f050a 0xf3c3c48806852b 0x68c6ea43b99502) (w 0x68e0138af70892 0xd9c1dc8f172041 0x9c00083751212 0x1b644be437595ee)) (q (w 0x359465f8a551b22 0x68c5e883750ade 0x114c07c82951fde 0x166c5f4881b081e) (w 0x18fc6ea81a100ce 0x402f82850892 0x1a4a033c02715ee 0x1a1a0d0c68b0afe))) (q (q (w 0x2afc2c341a39a22 0x116453d42958766 0xee681e899e86eb 0x142649581411169) (w 0x1f943d1911908d1 0x41bc7a382371782 0x17342dd85a9210e 0x1ce457583c51a12)) (q (w 0x178c0138cd307c6 0x19ac24d84970926 0x15fe2b7887a8927 0x359477a831f219d) (w 0x1a641f1862b0a86 0xfc78c8e470606 0x2d3a2d4c6d90616 0x3c6418185a911b2)))) (q (q (q (w 0x70c36c8e470616 0x124c01f8af70a2a 0xed454845a9804e 0x1a3c615820d0026) (w 0x70c3b586e30a2a 0x1b6472386991d8e 0xb9c0098c54876b 0x1a3c1ca831d0d9e)) (q (w 0x18ac65f8d65172a 0x15bc78c8f7f0606 0x2bdc34c8e47076a 0x1b6418583e30926) (w 0x251218ec5a9004e 0x41c21cac9bb0e1e 0x1824108822f01d6 0x143c31c87f50fc2))) (q (q (w 0xed6251864b059a 0xfcc2cd856f19a6 0x420430c828f0ca6 0x393c07c8e77175a) (w 0x113421d8f210d22 0x2bdc18e85e30896 0x32fc4448ab1136e 0x9c36c830b072a)) (q (w 0x19d47a08f208927 0x111a2d4c27d036a 0xc2c1ca8cbf0926 0xc7457b85a90db2) (w 0x35945894493804e 0x124c5438ae3175a 0xe5457b831d0e1e 0x124e38b80270db2))))) (q (q (q (q (w 0x166c6698c8f0c11 0x42845d686750462 0x9ec5438d4d15c6 0x178657b80270db2) (w 0x420430c828f0769 0x334c6498e830b36 0x3c843488e4f01f2 0x112c22683f3178e)) (q (w 0x25042f084471ba6 0x1c5c2d4849310fe 0x2bdc18e85e3083a 0xc2c1ca8ab1197e) (w 0x12821dac0270db2 0x36442b7856917ba 0xe5465f8ab1076a 0x1b64185831d15ee))) (q (q (w 0xe4c73b43b5804e 0x161a249c6691522 0x12a409a863715e2 0x303401f90591dca) (w 0x393c81a86190d06 0xc741f083ef0d22 0xed433290810c96 0x2bdc35084930a82)) (q (w 0xc765e387f3004e 0x1a845cd8aeb0ed6 0x1b641858af71a9e 0xed424d8497004e) (w 0x1fca1f0c0271c22 0x126c2e68f7d07ea 0x3cf418e8aea87eb 0x1b6418583b50936)))) (q (q (q (w 0x38441f08af70d42 0x5bc850431d804e 0x116c2268e410072 0x1f345278f6701f2) (w 0x4d425485850fa2 0x3a4c28f8e4f20b2 0x23c430c86830d0a 0x166c26c85bb1dca)) (q (w 0x42041fa9035063a 0x2bdc1e28aa30d42 0x38441f085f91e7a 0x126401386d90616) (w 0x320a0b7c3b50936 0x428407581351bfe 0x7940f690351c9e 0xf9c1f982c3088e))) (q (q (w 0x107401386d90fe6 0x79638b8f39078a 0x3b940f284450bfd 0x17342e385bb09c2) (w 0x126c24c84970b36 0x210a0f2c16f076a 0x3b84445895b045a 0x1e2c0a08ee483db)) (q (w 0x9043898e410716 0x353c01384771c9e 0x2fdc77242418422 0xc76013803f20b2) (w 0x116404783011c81 0x2814120831d0a4a 0x84423287990eaa 0x353c85090810c3e))))))) (q (q (q (q (q (q (w 0x136c3f98445087e 0x2bac5e3864b0cca 0xc2c1e28f3903ca 0x126c24c80270db2) (w 0x5bc38b841d076a 0x79626f876a82df 0x9c1da816f19a6 0x906303858482df)) (q (w 0x12ea180c56f2299 0x87c57a431d8dba 0x10c11f8194876b 0xc7618e81a0847f) (w 0xa3c1f0c4910c71 0x40d48408e4f026a 0x43454843f586ce 0x313c0e7443f821e))) (q (q (w 0x73e8509035046e 0xd9c3cc85131521 0x4d40e78f7308ca 0xf9c81a8e4f2142) (w 0x3c5c20e83c507e6 0x3b945cd8c750b36 0x2bdc34f8bc70b62 0x9c36c830b17c2)) (q (w 0x2d6a1f3c16f1586 0x113485081cf079a 0xfd472780f9026a 0x192c7728f17083a) (w 0x2a441b386190cce 0x137c2518567206a 0x2e6c1f38c4519a6 0x1a7c5e38c750b62)))) (q (q (q (w 0x1b641858be115ee 0xfce0b78ac3004e 0x390457a8bb120b1 0x115c22c81cf01f2) (w 0x40d484083f30896 0x334c62286670d06 0x16c45cd8ee507ce 0x2b0c5e3859b18ea)) (q (w 0x2bdc34f86d90616 0xf9e0b7802717c2 0xe6c0da81e50b51 0x2bdc34c83e70fe6) (w 0xc245f08f171586 0x14220b7c02702de 0x160c2c08dbd1c26 0x268a0dac5811d16))) (q (q (w 0x796299899b1c56 0x3a8a1f3c16f2169 0xfce00a800f0032 0xfd671586571891) (w 0x128a17cc4d105f1 0x380a23bccbf0e2a 0x50435c449198ee 0x39ec2aa44938952)) (q (w 0x126e70880268933 0x25d225dc303060e 0x1c3c44444d18e1e 0x144e76288408a13) (w 0x17ac361868d192d 0x2ac4013803f0e36 0xc0c183828316f6 0x160665885f505fa))))) (q (q (q (q (w 0xf14850852107cd 0xc4069841b1206 0x964505800d1f8e 0x14945a7820b0d8a) (w 0x1ac434384db217e 0x185410482110ed2 0x1c6c36985f90a2a 0x1144320891881a7)) (q (w 0x1c3c3dd89350fe2 0x3e7c2108b9f0a36 0x25644ab896112aa 0x27b406c892a8417) (w 0x264576848e8b53 0x2665318f971d9e 0x148475690691d41 0x11c2d484a90132))) (q (q (w 0x266358864b0d0e 0x251c80f81a71d69 0x11446ec84591dca 0xf3c49640998132) (w 0x25244f984510a42 0x84427384eb0d1e 0x14842288f5889d7 0x13ac04c889710fe)) (q (w 0x84407c871b0da6 0x69445640998e1e 0x219c2288ecf127e 0x14841e783dd1246) (w 0x271444488412092 0x41642288abc834b 0x69404c89a30a42 0x1ac4343864b0416)))) (q (q (q (w 0x3e438d86d30bf2 0xef46bf40998422 0x122c2438afb0da2 0x2643b4848d0022) (w 0xa04069871b0c2a 0xc1c196834506a6 0x12ec65882fd0606 0xe740ca40998b02)) (q (w 0x6a443f40d38336 0x257c55841a5834e 0x220c55841a992a6 0x24fa105c5f9111a) (w 0x3a20d2cd93034a 0x1994558430791ae 0x12ee36c8bc6873b 0x3232275c3670001))) (q (q (w 0x254a2c0d0350b4e 0x21d22d4c883042e 0x1b922ddc9691d72 0x211a2e3c699189a) (w 0x248a2e6c84f0c9a 0x12ec3f945e19f9a 0x22e410b88928bd7 0x161c2ee82068bdf)) (q (w 0x1f043dd875f0f96 0xbde18282f68c3f 0xc1645e85a710a5 0x2954292806f2145) (w 0x12c46a24623945e 0x1b0429285230942 0x25520e1c5150386 0xbe43044385870a)))))) (q (q (q (q (q (w 0x1e643ee846708ca 0xbe63ab87550ea6 0x21d44278f0b13a5 0x2644114822d0462) (w 0x3470244a193ca 0x123424486928c4b 0xdcc000462785c2 0x1a8417f46299f06)) (q (w 0x127624e854685ff 0x12ec763839b0fe5 0x16522a3cf170ed6 0x33b2316c5490b66) (w 0x187425b8e4b0ce2 0x18fe2fd8f2a8c6b 0x158a320c4531afd 0x554466464789aa))) (q (q (w 0x18645a146578296 0x34cc06e86148ccf 0x1ad419385b71f2a 0x257c5498685171e) (w 0x19c65458a550a46 0x1a2c3f886671231 0xc5c173877908a2 0xb4435a832d05fa)) (q (w 0x17cc5cc466781f2 0x149c490835c8ceb 0x16843b589688d03 0xf143e58dbd0b36) (w 0x29ec6ac8dcb0eb2 0x23c05f80b51146 0x115485046b78c02 0xa5435b84208d7b)))) (q (q (q (w 0x17745a5841b06ce 0x114448c8141033e 0xc16c429592ae 0xbc4395872d0ee2) (w 0xec418c8381056a 0x1d6c39a877b0766 0xa5435bc2070eb2 0x19ec35d808f05a2)) (q (w 0x50438788cb12ba 0xa3c4ab86bd1146 0x37944b084511232 0x2e5a14ac033006a) (w 0x2b541d882070702 0x19f43bc877d0e6a 0x2c0a360c28f0636 0xb6479782f10422))) (q (q (w 0x6c460988810eea 0x1b1e4658951034e 0x1b0414a895b0d6e 0x114448c8141051e) (w 0x1aec04790a10e1e 0x232c4a8895d0cf6 0x256435e88a3003e 0xd46f2896112ae)) (q (w 0x204214ac0f90066 0x14c427686b78bbe 0x24640a0861f0a36 0x20dc4aa842108ae) (w 0x255c14a80b30182 0x7c465895d011e 0x228c01980351bca 0x428214ac9590d7a))))) (q (q (q (q (w 0x1b1c10344ed88a6 0x1e3c3878ad50d82 0xa3c59e812f0762 0x14c642e895912a2) (w 0x14c448c84512141 0x1aec04784ed01f2 0x228c4b0801f0cf6 0x165c2db838b0d7a)) (q (w 0xd46f282950062 0x3046f0401f8066 0x30600f895b0166 0x25640d384371101) (w 0x1b062938db28a63 0x30435e80c701ae 0x37436040d7803e 0x220429880d703ea))) (q (q (w 0x2564451819f034e 0x30435e80c7003e 0x149a063c295007e 0x381c06bc77b1e4e) (w 0x228c04782030eb6 0xa3c00f895b0d7a 0x37944b084511232 0x30407c8033006a)) (q (w 0x141470340c1818e 0x1dbc2df895b086e 0x165c06085ed0072 0xd46f2801f0062) (w 0x428414a86bd0066 0x2eec68489648183 0x20dc4a9895f0a7a 0x7c4ad80c1016a)))) (q (q (q (w 0xd401882950b2e 0x306228816e803f 0x238a063c1410481 0xa3c4b48a63201e) (w 0x428422980f90db2 0x56c36786d31232 0x254c09486571ae2 0x7c466854f12c2)) (q (w 0xc6c1688fde8483 0x18f425187f70e76 0x1b3c30c828f0af2 0xc4448c80f90226) (w 0x4284228845314fa 0x35d425284b10a3a 0x23342a782410b32 0x7c4a9895f011e))) (q (q (w 0x2a2c4fd424192c2 0xa56037806d015e 0x25a461e83010cb9 0x27ec5ba84a507ea) (w 0x254c4af867112ca 0x3e434a851512c2 0x12c45ba430189da 0x37aa180c5150602)) (q (w 0x1864180895b0d32 0x28740378b470d1e 0x1be276801f018a 0x258477a869b0ccd) (w 0x16542b884a3094a 0x254c4af810d0d9e 0x43c08385990962 0x10fc4b44301919a)))))))) (q (w 0x14741808965148e 0x1864369859b094a 0x34c436785950b32 0x904086810f020e) (w 0x23c03780af119a 0x1be4b084ed003e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,8966176071297988091968),(19,242),(20,130568453148416927244681254),(21,7121235930108675588232),(28,1008911880251703329),(31,133605495595214),(35,14362787926),(39,279800745413397015364444094489),(42,15839289435),(47,15705317591),(48,3813581253694423748267124231403134580783398918),(51,1917143),(55,4929207435026987701891943890018368),(56,14508844000472858901004305),(68,299615645461810701747874029590),(76,73451135885660926667792557),(78,132506923311279),(86,6457072074813548388382),(96,2039991),(97,2398324455051618361358),(99,103366736637252748269854751),(100,1062978719843991756),(105,7969808679346279465096),(106,8855446079355061403737),(107,15680817959359085854734),(108,72846488039983529633177632),(114,4543735173391625697801987450568839),(115,113812943544455),(118,1916992),(119,708186330525489717430808944659),(121,554663635604321152065554440225),(122,15704932439),(124,1425454),(126,606664070238193087280307429545),(127,7896026205551422775430),(128,995401081369083937),(129,8486213898727913283599),(132,1031447472856350753),(138,255039526444008785631066185753),(139,4624936620792319960538468557439124),(145,837755294678491163),(149,8670762414705407221850),(150,15704719384),(152,12618117929806504124441),(153,75264524660125464578768974),(162,118477903405421912725274630),(167,716156463526002742),(171,1035928528602734689),(175,864778000343892001),(178,963870386017198219),(181,8486497688185728516296),(183,2039994),(186,4746593936584428865029299748855840),(190,1499182),(191,6493974572909001244807),(195,118211392626703),(197,4462667431979057076604786407776396),(199,2312442301262406305528384630046738),(208,1058470170803470504),(209,74962293209726507833589975),(210,837756402578743323),(212,1013431425616576576),(217,927843788423544859),(218,846820507706706249576388157522),(219,6715331001493094449206),(224,102265185861787),(225,616565172368709929706238525582),(230,36572404367797585294180384),(231,1008911882130751521),(233,100610615795727),(238,66799645508284469707153544),(240,1121528264315601077),(242,911198830801286066893874798640),(246,1008911880117420065),(248,9187577554025263595719),(251,8264852999535111446559),(260,1597518),(261,123709890822172),(262,1026942225236975816),(275,711654513233231905),(277,864778000343957537),(282,1008911879848984609),(287,65287861012938631364616327),(293,869295894763380881),(296,869298093518168209),(299,8412728729038313152706),(302,128658295873575),(303,80273610948643),(306,282270278373146871828672757766),(308,614090803558139176332473483398),(309,873792345753075846),(310,873796743799586950),(311,124804368777350),(313,14905419600110310195234),(314,873791246241448070),(315,873793445264703622),(316,873797843311214726),(322,15705309280),(323,1026919682631073959),(326,14412967397604026600971711826637241687059987329807450839924758),(329,1040450275608092807),(330,71032029719175732633411631),(331,1058472916629209118),(338,819750800968704134),(339,1035929631336022183),(340,1035923583082487942),(341,1085481322133446801),(342,1035927981531652230),(343,1080969475833340078),(344,15704752156),(345,8892389114799929802932),(347,1094496219915960462),(348,36271648864092855810228258),(359,819738701105192983),(361,11437274089914821189654),(363,544750443661998666759114227858),(364,10994736881380184383498),(365,8523413693780991590574),(366,10551830369978246414353),(367,972895730301067431),(369,1085496717980836013),(371,837765199746654346),(372,1085497268072366249),(373,136904701403248),(374,1053944579064422538),(379,594269253827255157698803646600),(380,390660774542806199975480258619023336644634),(383,129207784669357),(386,9150296712869919252510),(387,505132735110898818910633697416),(388,136905506914477),(389,16376553667),(390,2398328957002448101393),(392,1094498968694907027),(393,12617969311017995788313),(398,9187573052624592257192),(399,8707921662516351344815),(400,8892371093802672767158),(405,846853145309220564801958363154),(410,13577348635934796931113),(413,837756402512576655),(414,9150593972440189042721),(415,11806461178465904492561),(419,282270278373169389826809610246),(422,12618009843414642122777),(433,75264598415575463587381416),(434,8412728728488423030978),(438,11289920815357093109778),(440,34154552728566677006180377),(442,1008911881929359393),(445,837769598330101906),(446,1085491219147538592),(447,8966158069548157690003),(450,7600923336368410181665),(453,1013428126947156118),(454,73449143448125039587704966),(456,164715609380834053906844411840907626881046),(458,1876154),(462,75264229494205888125968578),(464,121508719665298),(465,123708548259985),(466,299616552525263421529146122272),(467,8265136759850902552728),(469,132506654728361),(474,255044967790932804961032200217),(475,4543735173391625697805835942592648),(476,8855473096552094556231),(480,9150422813659485626426),(496,31435871780642546117820438),(497,16712081601),(498,65288746528717261354746001),(499,1523832),(500,2398324453952576544793),(502,8265069192108703334433),(505,1026922981702860968),(506,36574175493948582075613232),(509,1026944423119003801),(510,11806208971939372072977),(511,1116998273120706712),(521,15200626059232449781792),(528,8486466157489234174016),(529,19647221536757595215470614),(533,247606446115881701997610811420),(534,7626800101776549316084055187292256),(535,1026944423119020185),(537,1445780281935847462),(543,136905506381971),(570,68916926151810173283926151),(571,72846193301952104517566621),(577,188030850195478),(583,9150449851754554531870),(584,68917073721247615507734673),(585,257522661221303457866307723295),(588,7626800098753644282063944331755574),(589,16712040636),(590,616566986015747811327707029698),(591,1117025214175879373),(592,1116958682647896093),(597,12027664488512367419398),(598,9150449853955188408377),(599,113643491678320666228826199),(605,136905506881705),(610,72846525446946367144100034),(611,1035941177416278150),(612,7626485626920758319577906935300162),(615,891425031574052344718489354278),(616,1597499),(619,9150666030035837517881),(628,931005871429635980159749652510),(629,1916979),(631,279794095989347741577211330592),(636,113263389532298),(637,64986551913254707258335368),(638,4624921765511848427887129443590280),(639,8264961087019841667105),(642,9150670557278186832060),(644,10469466140),(648,12987052816778924843040),(649,43524650212824683267743766),(651,12618505269611430862870),(652,12987503189936136970272),(656,72846488039983529633185824),(659,16175161520),(660,8560262138231797121159),(661,71946493708433412669367604883407241247),(662,8265069173412978876431),(663,15053052125886106165314),(667,31132238202052500856758289),(671,247617025176151133020431597584),(673,616566985757434843652125376704),(675,1121529912643748012),(677,68917073721254765286047891),(680,117661972979858),(681,963870386419859479),(682,931005871429744064899861381174),(683,41210936217151951820151936521968410656),(685,8855364983772758269967),(687,64987511238522682488291475),(688,1026942225639661710),(689,16617236399593237087901235419493253126),(693,133605831123122),(694,65289853522512868277403784),(703,72846340947973834647601346),(704,460559638259810742258530246682),(713,68916704763853643288092819),(718,7084234306634415071249),(722,133605428207773),(724,878307490922766367),(725,8855279414832968810608),(728,9187505488733838868674),(733,792356585627693820366824071199),(736,14362001441),(737,8486515704783194153162),(738,12618036865563303231567),(739,73451135930701871549268137),(742,9150620967646654177296),(746,74961665925842512922214550),(752,837769589873172507),(757,9187573048775630291116),(758,1008911880251736097),(759,8855148809891133005857),(761,8412728729037172129949),(769,128655343878160),(770,851283144715993232),(773,16175038637),(781,194621209395299),(783,101250895091998261088796686),(784,16242229475),(785,8523368657784718016706),(786,8966153565948462940307),(787,129205704024239),(788,15705006261),(790,1094492921246458006),(791,1094506666551681237),(794,8966176092743297212554),(797,8634085138376321359905),(799,133604958503069),(800,8523413684433800577158),(801,9150666051479267909830),(803,16617236399591422518548664261655207942),(808,1917121),(809,9187573055373639557289),(810,1121501870935998497),(812,121510397894811),(813,71946493676246668789299004826024402958),(820,136905506963666),(822,19647258430245742634549270),(825,1117024664621465768),(826,8412728717491897098397),(827,1117020816129196200),(828,1117024664621220008),(830,31131869222130632009891854),(831,134156191015117),(832,8892389095005230563472),(835,1117025214578606280),(840,1121529913650462902),(843,269902968788123804504984715298),(846,132506923385005),(851,128654806810711),(853,86744892178370621763682336),(859,225331384312119664761597247502),(860,31435871654542306642878486),(863,222109201236019),(874,13872496542212319518776),(883,1117025214511292585),(891,5050921703014810272329389951074478),(892,9039881982802352586920),(897,436899197472727065),(898,9187564034978701901902),(906,132505916776636),(913,14351864145614343323654),(914,15532703475857474396182),(915,14499438098204019736582),(916,14647012050793696149510),(917,14315123789751604543522),(918,2312442300355490579888528234397714),(919,14942159955973048975366),(920,15089733908562725388294),(922,3449143),(923,564567458223710963479077830796),(924,1121529914053107933),(925,3547439),(926,8855446047466539458593),(927,3318025),(929,3481873),(930,3318037),(931,1121529913650028701),(933,3449113),(934,3514649),(935,3547417),(936,1292558934397468686),(937,3416349),(938,3383583),(942,1026944423119298713),(943,3547423),(945,14647165183078376472610),(947,1085496717980680366),(949,136905506881720),(951,118210990121095),(952,3186987),(955,19647258394225192691089440),(957,3481903),(959,1080966172666748955),(960,3186995),(962,19647258389713345988214801),(963,849263441162063704976221536281),(964,3383607),(968,3547447),(971,711649014735487006),(973,8412584594056007590023),(977,3547457),(978,3252579),(979,19646778751849431402987537),(980,8412584596254762442891),(981,8966090515553747280019),(982,68916594069878402216116359),(983,3252585),(986,1121524965713928361),(987,4462429720892452689616495507144726),(988,3383631),(990,3481935),(991,3514703),(993,465523393786755840861655188370248951742470),(994,3318099),(996,1049465722005741770),(997,3449175),(999,3514711),(1002,10588822942266880737311),(1004,7564079388915934544008),(1005,1035908187906162790),(1008,3514721),(1009,36574286124867380379582496),(1011,1080944184179867760),(1012,702641815480746012),(1015,132506923311249),(1016,3449191),(1017,9187573048773214306472),(1020,86748544669726013273866272),(1021,1116991675178483832),(1022,1085496717578084509),(1023,11142297321521979711530),(1026,3088753),(1027,124527476532683174983434272),(1028,15705358563),(1036,1044962121035997319),(1037,1917123),(1040,16926990841650492131713038),(1041,129757137559723),(1048,113812943519879),(1054,8265069192107898028065),(1055,11142342363015744405542),(1062,124807254859944),(1064,103366957998188231465033759),(1066,684627416971264024),(1067,133606502006965),(1074,160950038534037874867708354574),(1083,4340945741489597362302450498011150),(1084,222109000089699),(1090,7600761162795520892959),(1095,4665484102188652763256395961466894),(1098,1121530463942975676),(1101,571996610281023758743960379530),(1102,9150404799260976144438),(1109,34155069282443334821085215),(1112,1117015867252736089),(1117,10552379826725038841878),(1119,1099003118413635752),(1122,819735405792378934),(1124,837749804301860922),(1128,1026919683100868776),(1129,68917073730254814762475673),(1130,927840490828922958),(1134,80273610948698),(1136,1008886590141939808),(1137,36574286156372784414244886),(1138,16376537261),(1140,1612416774937829414),(1142,614091710584585833374241325254),(1144,1099011914909532372),(1151,972895730905047175),(1154,2150183023526277184971203076702218),(1155,972895731106570441),(1156,15704965174),(1157,1080977172481187894),(1158,65289410557456870878118033),(1159,1044962120431968425),(1160,6288141257870824840332470433357874),(1162,1080987068085690422),(1168,16175161513),(1182,8265105217604838694970),(1214,74962293182703809685160130),(1228,2398346975798534291481),(1230,15705161806),(1262,133055336538247),(1271,1302574),(1277,1080969473349263407),(1278,1117015866715603057),(1279,1117024664017289336),(1280,118761685925959),(1282,3383655),(1283,2629919),(1285,7637843854910089724038),(1286,1364647868610920486),(1287,13892935819),(1288,9150621011627119288416),(1289,9150621011629736509529),(1290,69518842983037269615321177),(1291,9150593972441799458873),(1292,9150666047626010296409),(1295,1058459725644292241),(1297,2941215),(1298,1292568830941724704),(1299,3449209),(1300,3088705),(1303,118761685901447),(1304,1094503917638443206),(1305,8412692696941886718105),(1306,3383599),(1310,29319808829440772280672285),(1311,3088695),(1312,13893189647),(1314,36573843430029008950460454),(1316,1080950781651984414),(1317,16309330098),(1319,3481959),(1320,15839617219),(1321,13893189703),(1323,8855486620552029077654),(1324,14508844018487257410519054),(1325,118211393167499),(1326,68916594069877852527411339),(1327,13892804747),(1328,129206509478030),(1329,1116998272919207993),(1330,118211392708743),(1331,1094503917571096746),(1332,11806425149669892284448),(1333,1080949679992873053),(1334,2482463),(1335,13892698183),(1336,113812742332561),(1337,13892116495),(1338,8412683683694915035271),(1339,1523819),(1341,1008911880251637793),(1342,8965991420966902775942),(1344,11437526296992653131814),(1345,10551974489564368805902),(1346,14508844018487257410486286),(1347,16375980203),(1348,16175161576),(1350,8412728726838417309849),(1352,136905506832562),(1353,132506923581642),(1354,19647258394216945615552526),(1355,123708548317337),(1356,103914385440826),(1360,963850593868234838),(1362,6752269527285920596103),(1363,39881383643388025501506792008601681967),(1364,133605830877365),(1365,36573843362457421347078166),(1367,1026944423119028377),(1368,1026944424931295426),(1372,1445722008624758840),(1373,11843201539279130247199),(1374,9150512907648506642489),(1375,2810167),(1376,195611453197918226425913270294),(1379,26599578080260235488083990),(1380,3383639),(1381,3088727),(1382,26296202859679909463449626),(1383,1292563332980850710),(1384,10551929459065653248025),(1385,9150593984536427307062),(1386,3514655),(1387,14315123807345938333762),(1388,1876156),(1389,29319845722916825407553568),(1390,14430003350),(1392,136905506963634),(1393,1094504467595583658),(1394,19647258394225192422604814),(1395,127008023109774),(1396,118211393167502),(1397,136905507012824),(1399,16174915760),(1400,2941271),(1401,1035947225669755014),(1403,1917114),(1404,121509928083591),(1405,15503745190),(1406,13208413754460270542886),(1407,19647110820264355939139598),(1408,1117015867454570701),(1409,14508844000472858901004302),(1410,118211795427475),(1413,132505715417264),(1414,3481969),(1415,614091408168631960482851913922),(1416,74962034905761082697318552),(1418,127007485706375),(1420,118211392684167),(1421,118211392954503),(1422,1116998273120780461),(1423,118761685803158),(1425,1695939),(1426,1035877396009836583),(1427,1035927975893524519),(1428,7969898772231695442056),(1429,65287897906425678936473735),(1430,113809588076679),(1431,58337054090517623562469515),(1433,1693488165703065656),(1434,6862832853051513225232),(1435,13872496542762679066649),(1436,16175169585),(1438,1116998270905163831),(1439,129206509101195),(1441,13208332681418425950255),(1442,15839232117),(1443,129207784038539),(1446,13872496541113814548536),(1447,132506923581610),(1448,134156593750236),(1449,1080987066475610142),(1451,118211393175753),(1453,19647258430258388293386262),(1454,15839494325),(1455,127007486189710),(1456,111229292818681574258958384),(1457,132506990731465),(1458,16175136817),(1460,1693488158186602552),(1464,1080959577744744497),(1467,3023191),(1468,113647623771502378138214455),(1469,14497276099),(1470,972895730905194646),(1471,1013428127551529110),(1472,11806208971389213605905),(1473,8412728725739107090582),(1475,118211594215559),(1478,118211594494102),(1481,8412728726839155589314),(1485,9187505493132019597506),(1488,1697914241036337190),(1489,132506990420141),(1492,1008905284121591904),(1496,1035947225669820618),(1497,151046518514938761147261861910),(1498,1042418959786412277015595376678),(1499,1094498966211584147),(1500,15839469781),(1501,129206509478086),(1502,8560329705972183711912),(1503,133605831188693),(1509,6715263390866586460175),(1512,132505715466441),(1517,123709823656081),(1518,1099011915513651410),(1519,16926990841650492131688462),(1520,136905507045596),(1521,36574286084320138514333728),(1525,131953878524016),(1527,7637843854910693818512),(1528,129207784562893),(1529,129758144356491),(1530,1099011914909311159),(1532,16926990841650492131721238),(1533,1914087023150120998),(1534,10551929453568162258970),(1535,123615100291544634567647238),(1536,26599578134303431016497166),(1537,134156593627341),(1538,26599578080272879938953242),(1540,1085494518957400233),(1543,1612416766616289350),(1544,118211593429015),(1546,55616491349509745386070151),(1547,8412728726288393060509),(1549,1085462078800461854),(1553,11437373169657520209951),(1554,13893189767),(1555,1094492921246490777),(1556,15101296729),(1557,121509860958346),(1558,10551893412126692425745),(1560,1085496717980852429),(1562,129206508961931),(1563,927828391166722065),(1565,1058472370632253645),(1566,136904298954967),(1568,819754099772031030),(1569,289712427268365146958739079202),(1570,616567590146598210915469172888),(1571,289712427268365160154757873716),(1572,13208413754460270772294),(1574,133606502310101),(1575,15033172027),(1576,66497856829283426775498896),(1577,1094503917571219669),(1578,119311374639250),(1580,8892199937224012447774),(1581,9187573055373639614631),(1583,132506990280809),(1584,9003074082841747325122),(1585,851278747542053002),(1586,1040450275608510671),(1590,990891984317841462),(1592,128656753656006),(1594,9187505488733100589209),(1597,1445722007819452472),(1598,299615645461891771489036132384),(1599,72846488039968136470396960),(1600,963853886832238615),(1602,102265051635847),(1604,57126209611323005865492512),(1605,1044962122311000233),(1608,8412728714190879137937),(1612,8892393606853006991505),(1614,132506923172013),(1615,134155184070813),(1616,70730683870162285464510668),(1619,616566683747399422821327765698),(1620,132506923532469),(1621,8117414157133615882380),(1622,1022419930287661190),(1623,118211594018951),(1624,14765400237),(1625,1062978719844114637),(1626,129207784546474),(1627,29319845722916825407553565),(1628,1121529913046163637),(1631,1026942224498704541),(1632,132506990641325),(1633,136905372786883),(1636,1531950),(1637,9187505488733570433170),(1640,123709487841433),(1641,136905507012792),(1643,132506990485703),(1644,132506990387373),(1645,1040450275608436886),(1647,132506721984657),(1648,1094504467595583690),(1649,133605831139541),(1650,133605830860978),(1651,10551947455322220896270),(1653,10551785325185745502233),(1654,127008761258150),(1657,16107651184),(1659,13097638680886774136866),(1660,73450951463264434129584322),(1661,1040450275608019079),(1664,15839289450),(1665,1085496717242679497),(1666,132506923507913),(1667,7084346956007787978896),(1668,8892389114799325806786),(1669,9187564043225576104141),(1670,133605830910133),(1671,129207381868717),(1673,1085496717913694368),(1683,132505916514461),(1684,1008893188419747873),(1687,127006680727726),(1690,62569364433376045434011782),(1691,107212048482320),(1692,13872496542763753201720),(1694,851275998628765834),(1695,9003002005453882687644),(1697,1121529911972421813),(1699,8670987639222433071242),(1700,67706930240854047609593887),(1701,968387732895309959),(1703,123160135016604),(1704,129207784562827),(1707,112736502093620529255030818),(1708,10551929453568162258958),(1710,819750800968704143),(1713,16107626608),(1714,1026942225639629000),(1715,1917111),(1716,131955220553787),(1718,571996609764109550677863374870),(1719,16174669997),(1720,873796744135131270),(1721,8966135548799832473746),(1723,8486470663288824971398),(1727,8523413684433464967302),(1730,127007485845639),(1731,1040450824827379878),(1732,1040455773166624934),(1733,13893132430),(1734,69823878766432928203858114),(1736,1099001468609331356),(1738,11031603344631304355874),(1739,977399330801049742),(1741,128107534688406),(1744,127008760782983),(1745,8486511180284925698087),(1751,927843787484307514),(1752,927847083938684992),(1753,1080987069697228864),(1754,8560109002096946831414),(1755,927828394320977935),(1758,12617969311018801094687),(1759,7563957791726800871560),(1760,932325396946477086),(1761,1080987069696950302),(1762,1080987069697146934),(1767,7600923336362504347663),(1769,837768498281513018),(1770,15705047104),(1771,927843785403801658),(1774,864790096045736000),(1775,36574286124867380446691360),(1777,73450914551752541345202310),(1778,1094503917571063974),(1779,8486466149785069477952),(1780,1094503917638443174),(1783,121510397894802),(1784,65289410570967669760229511),(1785,129207784399021),(1786,131947905630287),(1787,131955220553818),(1788,1116976276981891161),(1789,927843785403482129),(1793,8412728725738905682080),(1795,1080977173152276544),(1796,131956429406352),(1797,896308694488260742),(1798,544755279439118145865691332752),(1799,129207381893308),(1806,6494015114102747308174),(1807,65289927304997659861041304),(1808,15101263905),(1811,1013431425616298014),(1812,133605831221461),(1813,13577348635934797389872),(1814,111225640025577860217970735),(1815,8892141388778314014750),(1816,864793393640513569),(1818,123709555220625),(1820,869298093518282912),(1823,15704768542),(1824,12483543070),(1825,136905372410025),(1827,134156593750204),(1829,1094503917571219657),(1830,7896161342680993431751),(1831,12483739702),(1832,1581110),(1833,65288783476248604570755208),(1834,7600878300365559554063),(1835,106115086639158),(1837,16175112368),(1838,123709823377553),(1839,1008925627905581208),(1841,9150666051479267508390),(1842,8707921672960638042284),(1843,73450951463264431780536494),(1845,15101075613),(1846,16174678189),(1851,124806650757288),(1852,8892389113697934983342),(1853,9150548930945954291766),(1858,8782877617357913024862267493269518),(1859,13208413754460270772262),(1861,8486430102296889712670),(1862,4464580488031405129753),(1866,123709554942109),(1869,8486430115490425069607),(1871,134706081046744),(1872,31435871654537908059422734),(1873,102264380407942),(1875,1008893188151312417),(1876,810742502202146832),(1878,9150620988537844391975),(1879,12322780866295170981919),(1880,100949106358957323512569887),(1881,11437373169657520111647),(1883,11806425149670160719904),(1884,11806208974138932191257),(1885,7932973744041330139274),(1888,23878056036510077672480790),(1890,2398328957001978265617),(1894,9150688561780017922200),(1895,123708548309145),(1896,10551749296938616569873),(1899,2373324208112046637570627813646370),(1900,747805852612901954708832616486),(1901,123617129618052973334986786),(1903,74055672636498179599646886),(1906,14362820694),(1907,127007485730951),(1909,8523413693231168536719),(1911,11806929638040913018928),(1912,15100780697),(1913,129206509478058),(1914,1085496716705767594),(1916,1031429878388105249),(1917,1094498968627724434),(1918,132506654941360),(1920,132504641413265),(1922,132505983754416),(1923,1022632166377712273343293677590),(1924,71032804608565555246940348),(1925,1026944423118971025),(1926,557139513063134447441856102432),(1928,14765433011),(1931,136905506914492),(1932,1085489020795371696),(1933,11142765776697263734822),(1934,9187505493130475733149),(1936,1121529913650503862),(1938,11806425149670160793647),(1940,122406174417886809864421391),(1943,15100805277),(1945,132506990272657),(1948,15839207605),(1952,1094503917570941109),(1954,113652751966364216383176756),(1957,16175161393),(1961,123709823328401),(1962,65288746582760457151651976),(1963,11142189231282564972561),(1964,9150404801458388541468),(1965,14206428078128464511811598),(1966,6383294111765278867592),(1968,2398346971400487747601),(1971,108202661326189092844003375),(1973,1049431081818857606),(1975,3579078226246335963158),(1976,1002758937318736161087940681743),(1978,75264635291046463315312792),(1980,10551893420373096783894),(1982,136903694655641),(1985,1982698),(1986,71032804635587153480974530),(1987,16174653585),(1993,1008911880251195425),(1995,9150404794861318774800),(1996,792356585258722879859044245536),(1998,596758430023459518457370312736),(2000,1080949679992332315),(2002,247606446115881701447854997532),(2003,1916995),(2009,963870381855465495),(2012,240186664156269352916145717279),(2013,8596943934656338837640),(2016,48362825760364177378099336),(2017,8117346603139205382289),(2020,1103507265045233832),(2021,102265185853575),(2023,129205704016046),(2024,66498483964537087903039633),(2025,55617266144289887205113992),(2026,8117382631936224346265),(2028,9150643472447429812271),(2029,132506654679185),(2030,8264983604474263158880),(2034,1080966171660509242),(2035,1612413468081176614),(2037,113643491624268673533354039),(2038,8154420235271450837128),(2039,16108044400),(2041,74960116241692341310070841),(2042,1080977172749623354),(2043,133605092925618),(2044,1121530463137374361),(2048,68915413320603656676008073),(2049,16174784685),(2052,8523413675636834746439),(2053,65288783422209257534333078),(2055,8670834472299445149760),(2057,1094498968694874259),(2058,1026919682966642856),(2060,6862891410292029530143),(2062,124807523311784),(2063,7600896314764337471503),(2064,16644915320),(2066,8966144558197707735208),(2068,75264635291042613279785112),(2073,711652310518341665),(2074,12483493912),(2076,98967590600794),(2077,711654513232846881),(2080,9150422813660022513722),(2081,1094503917571096749),(2083,8265069192108837552161),(2085,8855139800492855271457),(2087,8892389113697733558444),(2089,8892384612848831684784),(2090,113812742217867),(2091,1058470170803527819),(2092,13825949774),(2093,564558995374124356240726499467),(2096,1035941171577012321),(2097,10552240204141474078742),(2104,12483428368),(2105,9150666047630171045977),(2106,10551947454772330766350),(2107,36574286196933771584536624),(2108,8486466127797655748697),(2112,15436562534),(2113,73753441172564230421250216),(2114,9150593984536695742522),(2115,128657894359136),(2116,13208765039629923311714),(2117,6494033124652764766344),(2120,4543735173391625679787588941078664),(2123,34154552733070276633559054),(2124,129206508986507),(2126,837753101695328313),(2128,12886425664),(2130,56825306493165181198278796),(2131,8634085138376321482785),(2132,8486367051903113371681),(2133,55616380669045303061651592),(2134,58034269170230913495998497),(2135,13577312604388730609711),(2137,16643981371),(2139,6494015106405159256204),(2142,74962330125735402235445422),(2143,9150670556728431075526),(2148,1053969321230524623),(2153,534855084371860353594118299794),(2155,7600743172038122463310),(2157,614090803558053607940425924746),(2159,596758430023414470365864525849),(2160,61661120461090940959932552),(2162,1067482319538479302),(2163,1013430876934234265),(2164,133603750527158),(2165,534854175943384603354314457224),(2166,1085496717980844236),(2169,684626315781464088),(2170,118761685377159),(2173,708176662587380121594640662619),(2176,1008908578696323130),(2177,878307482668359705),(2181,1085496717645291693),(2182,131956429406298),(2186,71335294236807155785498762),(2194,73450582442805770187129014),(2195,16926990787607296603275286),(2200,132506923163793),(2201,96723215973969593341706272),(2206,8486322008206566809616),(2209,6715299469140554866704),(2212,8855473083357954695207),(2213,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576199 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43b2086c3090a8d 0x3daa120c6991966 0x88445c4301859a 0x1672276c9651096) (w 0x257c4a9883707f6 0x20ec42283fa8a63 0x14c410e82211052 0x31c45f78de48a63)) (q (w 0x14c453d45478966 0x392c251453182be 0x25432d457198a6 0x25445c4579866e) (w 0xc4596459d9096 0xbdc13f835e8caf 0x94e12980e91e16 0xf458085730f59))) (q (q (w 0x9fc15d8aa507ca 0x54c07482f706be 0x4405a804304a6 0x1b6444a42538896) (w 0xbde2788d4684ff 0xd7e22584590071 0x12fc53a87d91a95 0x11640848043016a)) (q (w 0xdd22b9c2110896 0xf7c7e943758896 0x48425a85ce87bf 0xa6455283e5007a) (w 0x4241ef8f5d001e 0x10c2b984590bda 0x112c1088375016a 0x196a01ec1530182)))) (q (q (q (w 0x101c1318943126e 0x80c39d8adb062e 0x54e30487e50ebe 0xa6620684050f09) (w 0x219445e437590ca 0x1df43f08511129e 0xa6445e43e5862e 0x228214cc84f129e)) (q (w 0x168456d8153080a 0x180a0a9c3e50532 0xa6619683370a4e 0x22bc42183751281) (w 0xf962788d6686eb 0x101634c80c10d0d 0x2b8c20280e70d01 0x9c005844b05ce))) (q (q (w 0x15ce228869908ae 0x1b7c5438ae30809 0x1a6401380110946 0x11441ca8c2507ca) (w 0x178c0a944058ae6 0x264658822106ea 0x149c8388299011e 0x15cc20280e71062)) (q (w 0xf9468488ff1dca 0x428472080f9184a 0x11642288457072a 0x9c06080110896) (w 0x12427240999ace 0x2abc01e40e7896a 0x25020a9c0110422 0x20648404299989e))))) (q (q (q (q (w 0x264679864b0c9a 0xf41af437587ce 0x8740a99034807b 0x29a20a9c44b2142) (w 0xd7e1ee85a718f6 0xb2c0cc827d0249 0x151c07380490ce6 0x3c2c30685f11562)) (q (w 0x40d45578a8d0492 0x3e4720815306be 0x2e0c22b8ee508b2 0x33cc0608011001a) (w 0x112c85083e70132 0xf9432b802706ea 0x15dc0cc40e7984a 0xf0c1b78d3f1aca))) (q (q (w 0x94c63e8245078a 0x1b7c060844b01f2 0x5f2060ca6508ae 0x128c060903506be) (w 0x12d401d802f0b42 0x299429290811dca 0x14f483880b51dce 0xf94073803d0532)) (q (w 0x9c0088657184a 0x42841f3809919e6 0xbe22883750896 0x18c40138bf50729) (w 0x40d2017c02f0c56 0x1de40cc87cb0262 0xa241dd883f09c6 0x12cc6768cf31462)))) (q (q (q (w 0x15c42a081050a4e 0xf943688ee50946 0x6c821861d06fe 0xf9c1bb80011496) (w 0x1164720844b2142 0x844557403d88a2 0xf141ff864d074a 0x39b414c83c319e6)) (q (w 0xf484081570552 0xbf454386d30dbe 0x115c07c82e704f6 0xddc52583e72142) (w 0x5bc017844b0036 0x3a8c01382d108a2 0x170a01ec451005e 0x128c0ab8299171a))) (q (q (w 0xbc36f87110d86 0x18741f38a4b0036 0xddc00084510d3e 0x55c2e182988133) (w 0x30622883e7005e 0x17e481a822b06bd 0x31407c82990746 0x116422b81570a46)) (q (w 0x153c2518ee50182 0x193404c86cf0a9a 0x1a3c34f869919e6 0x42841f38a4b0036) (w 0x430e90810896 0xbc01e8ea306ee 0x2abc115409988a2 0xe8c2c040c18422)))))) (q (q (q (q (q (w 0x1c6c20e878520e2 0x3161f385410d86 0xa2474287f70c79 0xf0c04a84a519ae) (w 0x3c2c0c290711416 0x44c3708127155e 0x3b9406080c50d9e 0x17e42a581c1034a)) (q (w 0x3e414c8ab1189a 0x116422b81571c82 0xf9c525801b005e 0x420430c844b2142) (w 0x11441bb80010c3a 0xddc000868307ca 0x2a3484e8be28183 0x184c30682110b36))) (q (q (w 0x1c6414c841d0da6 0x1a0c06081570e3e 0x6c30e809907ca 0x3a8c1bb80011496) (w 0x112c85083e7005e 0x41dc840409988a2 0x3061f3859b0ae2 0x183414c80fd02ad)) (q (w 0x115c07c83390182 0x1a543508cf30032 0x2aa45a786d30e22 0x264366868d196a) (w 0x292c00083e72142 0x3a8c00d844b06ee 0x9c0178451007a 0xf46a88d66807b)))) (q (q (q (w 0x33cc52983f48133 0xa5434786950d32 0x13dc1f38c3500da 0x115c07c806da102) (w 0x187430c803d0896 0x11446b380270132 0x1ab45bb8586807b 0x3e436583390a82)) (q (w 0x129476f864b1dca 0x2bec6f48d8908ae 0x3d041f9829b1bca 0x428401e81290c3a) (w 0x1a5401383950896 0x359c34c8cf30d42 0xd7c772409988a2 0x3a8c81a815b043a))) (q (q (w 0x41c459190991e16 0x38b4405875f05ba 0x115c22c80f91c82 0x42040ab864d0532) (w 0x1a5434c8cf30132 0xf9c01e8129005e 0x11441ca844b2142 0x8741af40999ace)) (q (w 0x3bec30c806c8183 0x30481a81491d46 0xefc22590a11dca 0x390422b80f9007a) (w 0x9c6b3802f08b2 0x11441f390810c9a 0x8741ee90de80db 0x3b94036903519e6))))) (q (q (q (q (w 0x2fcc751815b0292 0xf401784591c82 0x114422590a107ce 0x2eda036cd670132) (w 0x338427b8ea31ae2 0x264528806d0c3a 0x114401780271ace 0x85c446402f807a)) (q (w 0x1b62dc8e20807b 0xf64af803d1165 0x1da04cce210bd9 0x297c279807d141e) (w 0xb2c731407d815e 0xb3433c40af8c8a 0x95c30940c189c6 0x2ac10740c58c2a))) (q (q (w 0x1c3c4a740e78372 0x35fc2c78d7281fb 0x43247258d64820b 0xfc25e851f0c46) (w 0x1ad418f82e68227 0x3bd4278869b0d3a 0x39e11d80e6824b 0x274a093c1f10b21)) (q (w 0x4c649288691d1a 0x12420a4c4a91dc9 0x8547684153849a 0x5f60978f7882b7) (w 0x61621a86a50e3d 0x62a020c04101a1 0x140c34b40d1848a 0x6661e983b08317)))) (q (q (q (w 0x145a0dcc5a70625 0x243a0e0c7590f96 0x1a8c34341f1858e 0xc9c69e423b892e) (w 0x1c7c687868f17e6 0x13c42918ab10d3e 0x21ac4308b930b6a 0x40d2129c06710c6)) (q (w 0x1b4c33f425788a6 0x1c7a14ac81f0dd6 0xa543d18eef083a 0x1a7c12b80f90672) (w 0x21ac4308b930b36 0xfc2db88750c9a 0x95e42e82530a2a 0xfc12b8bdb21e5))) (q (q (w 0x95e43682530a2a 0x95c430886b161d 0x95e2db85af0b6a 0x21c424f869b0345) (w 0x21845c985b704ae 0x33e401341a390d6 0xa56430850d04af 0x84442e8a6317c5)) (q (w 0xb9c3098457089a 0x107417f84f50822 0x1874369868b15c6 0x2c3c33f869f0e3e) (w 0x68c14a85af0b36 0x16dc43a82530a2a 0x16d443588611726 0x296c42a41a380ce))))))) (q (q (q (q (q (q (w 0x12f431142538f56 0xfc5178252852b 0x2184435860d1562 0x2baa0d1c0270346) (w 0x1842129c10d073a 0x2ee42e9429b8bf2 0x9a154c6991a0a 0x11540e742dd9bca)) (q (w 0xc4e22f88692066 0x29c213fc27f004d 0x9a18fc4a30962 0x25c4d143278d22) (w 0x1934098435f909e 0x274c6d189cb139e 0x3acc15a83188263 0x1dec3ac87350516))) (q (q (w 0x1f2c3e142b58eb6 0x4bc0d1436f8ef2 0xdde3188fc886eb 0x9a1bfc1a7224d) (w 0x136c85f439d8da2 0x18641ce43a38cee 0x113c44f43bb8a82 0xf76536815a877f)) (q (w 0xf963b187930851 0x2f821ffca91004d 0xdd46404405807e 0x453e8f8286eb) (w 0x9a214c013001a 0x17d465044918c4a 0x19e4165819c893f 0x22144aa44b58182)))) (q (q (q (w 0x13d630a85ec89e7 0x17240af8e271ea5 0x26611585ed0132 0xf404c85a91e15) (w 0xf62f6822b02be 0x20a204cc31310b9 0x214a0afc82d043a 0x57e0af82330442)) (q (w 0x25b2189cae3004d 0x391a28bc8a7014e 0xdcc01345478da6 0x152e36e802686e7) (w 0x9a2b9c6e1004d 0x1b2c01345818d9a 0x16de36780268b53 0x9a2e1c61d004d))) (q (q (w 0x1b1401345cf94fa 0x180e36480268be3 0x9a30ec6c3004d 0x1b7c01346238db2) (w 0x15262a480268c4b 0x9a2a6c54d004d 0x1b6c013454f8a9e 0xde61bc80268c57)) (q (w 0x9a310c6bb0c41 0x3134013464597c2 0x18be31780268cbb 0x9a333cce3004d) (w 0x309c01346719462 0x1a065df80268cef 0x9a2b5c56b004d 0x23c4013468b99c2))))) (q (q (q (q (w 0x1a5e47680268d23 0x9a34ec7ab004d 0x38a401346a39972 0x1b0672580268d7b) (w 0x9a361cae1004d 0x334c01346c599ca 0x1b266a180268d8f 0x9a365cd73004d)) (q (w 0x3c5c01346cd9a1a 0x1b463b580268d9f 0x9a36bce67004d 0x2aa401346d99e82) (w 0x1b7679080268db7 0x9a36fc6f7004d 0x3b7c01346e194ce 0x1b965ee80268dc7))) (q (q (w 0x9a375cc45004d 0x404c01346f798b6 0x1c1e7fb80268df7 0x2772389c6bb2179) (w 0x420c01347338d76 0xfe01f80268ec3 0x9a3b2d125004d 0x2ed401347478e8e)) (q (w 0x1dae87480268ed3 0x9a329c653004d 0x19a4013476da04a 0xc2e18580268cd3) (w 0x9a3c5caeb004d 0x37a401347398e72 0xe361c680268f27 0x9a35dc6bb004d)))) (q (q (q (w 0xadc01347959496 0xc261848026856f 0x9a21fc43f004d 0x17ac01347ab8fe6) (w 0x171e2e380268bd7 0x9a2d2c5a5004d 0x12ec013436386c6 0xc4618880268977)) (q (w 0x9a18ec31d004d 0x18fc01341138226 0x18d631a80268c7f 0x9a2b8c571004d) (w 0x414013401f803e 0x4360868026820b 0x9a316c62d004d 0x378c013406f80de))) (q (q (w 0x94e12980268f5b 0x9a3d9c857004d 0x3e5c41b4027880a 0x393c1e783e6880b) (w 0x151e20e85468f77 0x1f0e4db85a11389 0x1f1e65581c703e9 0xdd23e9cacf040d)) (q (w 0xae4356425584aa 0x227c22789188573 0x1f6678588328faf 0x247449485c90ce9) (w 0x87c11b87d68b93 0x8a410987d68ceb 0x19d449285f910fa 0x1f64492467590b2)))))) (q (q (q (q (q (w 0x24a4118822d0faf 0x8543eb47d9923a 0xefc48e89290432 0x19d410ac7d91232) (w 0x38c03d814e877f 0x11547274675841e 0x13fc72889188faf 0x21f42fc87d709ff)) (q (w 0x3c2c27f43bf877e 0x1be227fc91d1252 0x8fc0c9871d0586 0x6dc0ea81db029e) (w 0x3a4071867500f6 0xb2c6da41d5889e 0x3f548558c410586 0x53c0db88c51f86))) (q (q (w 0x2dc05580b1123e 0x24a4785892503aa 0x3f5462040ab923a 0x10c02581b71f86) (w 0xefc10884ff0156 0x2ac10a887c8157 0x8dc72e89248157 0x21641df844f1232)) (q (w 0x87c636414f8156 0x2ac42c814f113e 0x185a055c3bf0422 0x88c42c892511a6) (w 0x2474494889f0436 0x2ac41983bf0422 0x8e4636414f889e 0xefc108814f1232)))) (q (q (q (w 0x31b20a7c0ab1066 0x20cc0a7887d045e 0x2ae10883bf0156 0x3cba0a7c39b07f1) (w 0x17743db41b7849a 0x246453187f915a2 0x1c3c48b85f90892 0x24cc055889f0aa6)) (q (w 0x1f5c73d804710b2 0x181470741d59246 0x24a45c9861300be 0x393c2fc860d123a) (w 0x245a0eac1b703aa 0x327a0edc70f08a6 0x1e7451385f916d2 0x298c47b83fd1c9e))) (q (q (w 0x248c72b81db1232 0x20cc2cd89330156 0x3c7474a85c9036e 0x76e48e8929047a) (w 0x75210ac03f0c19 0x75648e892907f6 0xf547d2422f82de 0x3b143d38f6107b2)) (q (w 0x23dc2fc8c3d0aa6 0x230c49381d508a6 0x76c44f81c90156 0x6dc419822f0802) (w 0x92442c824f1232 0x2ac414241d59e5e 0x1ad41a28bbd0cc2 0x76e12082e90c62))))) (q (q (q (q (w 0x4424386410ed5 0x2d3c24f8284847b 0x8f435a81db202a 0x76e17485730c62) (w 0x93e6ea80d92041 0x2d8c5a78cbf03da 0x1ad41a98351202a 0xba42b986310da6)) (q (w 0x76e0ed86010c46 0xba44688cc1047a 0x7b61ce86310ae6 0xc2424d83031e09) (w 0x2af429a8404847b 0x285c29042cb8fc6 0x225a165c2cb12b6 0x41c2174c9690942))) (q (q (w 0xe6e85082990472 0xefe736845506a2 0x29ea1eac6a51745 0xefe7c383d5077e) (w 0x82c008822d1a6d 0x6a62fa84a30352 0xac46ea82290259 0xd4c0d48d13152e)) (q (w 0xf541df85f90d6a 0xa0c38f871b0c4a 0x1a9466c82110d4a 0x15602a89748353) (w 0x24d443f82311281 0x220c11488608417 0x1a9424d422992a6 0xf3c3f1422d888a)))) (q (q (q (w 0x19c1428dd5008e 0x17e42f181a90752 0x111438d86d30e3e 0xefe11690210d4a) (w 0x32b44aa801f1061 0x256c41b841b0a6a 0x10aa1ecc0d92142 0x2e04234870f078e)) (q (w 0x18e43fb87a31f32 0x213c75686b10c96 0x23cc4b489c513da 0x18642f883d913c6) (w 0x11dc07c8b4f0626 0xcb41a98345202a 0xefc33d85271a02 0xa0c13d82810752))) (q (q (w 0x8b40e481a905de 0x1b4c38f85f90c7e 0x2e8c35284450e36 0x28f4450422d8d4a) (w 0x21fc49f8941127a 0x11921dfc3a9008e 0xf661e786ed1452 0x10040ba82cb01f9)) (q (w 0x1f240ed40fd81f2 0xd141a981a901fa 0x141c88585e307aa 0x1a1c08980470d62) (w 0x12541418d4f0936 0x1c7c38d85750bfe 0x8b43528e6d0606 0x317c1ec40fd8752)))))))) (q (q (q (q (q (q (q (w 0x61438f894f0606 0x93a089c1a90d4a 0x5d61ea81a90d4a 0x17fc31290031c8d) (w 0x8b408981752216 0x442c6ea411381fa 0x1c7c38d85750bfe 0x1a940898935086a)) (q (w 0x8f407e83d5045a 0x1b4c47240fd8d4a 0x1ce418440fd81fa 0x42843dd85208227) (w 0xf540d483a907ce 0xc0c38d86d30802 0x3c320bac6a51cda 0x253c25689350da6))) (q (q (w 0x44c35281850e32 0x400c5a28520830b 0x1a944a784ad126a 0x18645d086ec83b7) (w 0xa3c6ea8df3201e 0x1b4c06c823d92c2 0x3e40ed84350e36 0x6145588b631ade)) (q (w 0xa0c35281a902ea 0xf541d480fd0226 0x1c2c03c82d88597 0x1d4c3bd81d10636) (w 0x2540ad87570eb6 0x20dc2478771034e 0xf247858ecf0e56 0xa3c1658b3d07a2)))) (q (q (q (w 0x232c4ac888112c2 0x8b417780d912ba 0x1b4c6b780f90bc6 0x2d8c0ed84350e36) (w 0x5d414181851562 0x6a41ea80fd0226 0x123a03cc6a50752 0x3c2c76784050a6e)) (q (w 0x2a2206cc3a9167a 0x40845028df311d2 0x3ab406c84650f32 0x76c03c896913da) (w 0x2ac45b18d6f01f2 0x61408986a50506 0x6a41ea80fd02ea 0x1e635280550752))) (q (q (w 0x428202ac6a500a9 0x3e43698969047a 0x1545588b631ade 0x126c141871f0e36) (w 0xf543528079083a 0x11a42198b4e81b3 0x405432589ed1d5a 0x32745448521065a)) (q (w 0x1a94141827b0502 0x1b4c0d480d9049e 0x2ac45b18d6f01f2 0xa0c38f871b00aa) (w 0x1a9403c841d0936 0xf7206cc3d50752 0x27147568319034e 0xea41e784611eb2))))) (q (q (q (q (w 0xf441f240fd812a 0x232c4ac89690e1e 0x101424780fd12ba 0xe2459e8f0b1d9e) (w 0x2d8c6b780f901b2 0xa0c1d480551562 0x126c1ea822d05de 0x1a9403c841d0e3e)) (q (w 0xf540d4824e80ab 0x15d42ff910b0da6 0x8b438f80550e36 0x1a9403c841d0936) (w 0x3dc1c3872c80ab 0x25e203cc3ad0762 0x3660088017215a 0x13f207ec4430f65))) (q (q (w 0x1a6431d41138036 0x422a07ec10101fa 0x3c0400c410186a6 0x32fc02680fd0202) (w 0x84453d81090072 0x32c07440fd8036 0x337c33784e30746 0x396c29384771dfa)) (q (w 0x6c006835b089a 0x42622083e30026 0x45c1f583f10031 0x41c56c815b8036) (w 0x3a9c045811b03de 0x3f422081a90212 0x4c10885fb0bfa 0x22cc10c888c81fb)))) (q (q (q (w 0x13401541099392 0x21fa0bac35b0946 0x61644484490e1e 0xefa0e8c35b15dd) (w 0x76e0a584490e1e 0x4744db89d302b6 0x7dc0c281750432 0x74404681090036)) (q (w 0x6a400982111a52 0x17b422580ab07c6 0x76c456418581fa 0x40ec0ba811d02b6) (w 0x2340c28c1b115e 0x2ac0d4810903a2 0x3f42f68d290896 0x3f6108801b0026))) (q (q (w 0x4763cd80430339 0x56e1f583f10029 0x11ec0ce843b2001 0x15dc08e879702b6) (w 0x134183411d8ade 0x40ec08e84a302ea 0x42407e88a7115e 0x84469481d106b6)) (q (w 0x67208ec5ed0352 0x3c643598015059a 0x11ec38b83a10876 0x1fa20c2c01702b6) (w 0x3fb20edc8e10432 0x44021817502fe 0x7dc0c2808d03b6 0xd6c0e881a9023a)))))) (q (q (q (q (q (w 0x8442f68d290212 0x149c57b410981fa 0x88c00e411d86b6 0xd5c23d401d91c2) (w 0x47c00e879b001e 0x71c08e808b03de 0x11042fe80fd0422 0x22e0d481090892)) (q (w 0x45c0b38a5b007d 0x128c1ab8015023e 0x2c00b815b030a 0x17ec07e82110116) (w 0x112c0d481090bfa 0x3a9c224811c8117 0x3752045c08b023b 0x37520bac2250a4e))) (q (q (w 0x20bfc2251a0a 0x7461cf83931c8e 0x110c08f817f033a 0x8940ba83591bba) (w 0x29ec01c804d0202 0x23820bac2110212 0x7a403d819502aa 0x5547ee833a82ff)) (q (w 0x110c08f80d303de 0x352439b83591752 0xe4026810102fe 0x128c53d81750422) (w 0x17ec2fe80fd01b2 0x14a20bfc08b0212 0x394c79c81670d5e 0xd645d48f5501a6)))) (q (q (q (w 0x424026810101fa 0xc447041db8422 0x3a40f4807b032a 0x8440bf81db1a92) (w 0x29ec0ba8039009a 0x17f407e80d90946 0x5fe04581090bf6 0x5d40bf8d050509)) (q (w 0x3f404580d90946 0x22e08485fd0bf6 0x17f42518d051c7d 0x22c08485fb114e) (w 0x2b459580ca82eb 0x3a40f4807b1b82 0x74472940ad81d6 0x5d40568e2f0886))) (q (q (w 0x84453d8039009a 0x22c45384a301fa 0x2b608485fb0bfa 0x13740b38a0b007d) (w 0xfac72981170092 0xd2c1ad8c59023e 0x12622588a70946 0x61423d879b0f2d)) (q (w 0x20b45e88c36822f 0x6a408b835b0092 0x128c0568441023a 0x84404588a7115e) (w 0x4242fe85fb01fa 0x3be42208ad88093 0x12608480491392 0xa92045c4491c81))))) (q (q (q (q (w 0x36346bf40ad9c72 0x2b207ec00b002e 0x40ec45740ad8896 0x222410c89b68213) (w 0x7e00f8dd4822f 0xce43cf8b0d0d59 0xf3c232411d9d6e 0x1bb41d8893282eb)) (q (w 0x2b620bfca270e6a 0x6161ca8795081e 0x147a0e8d0ad11c1 0x76e0c28a5b14ba) (w 0x2592116c61514f5 0x195c0b3423d844a 0x19ca127c02f0216 0x1342728b4f0f56))) (q (q (w 0x9bc13b82790946 0x2eec0b1826b04ea 0x122c532829520aa 0x163c2c5802f0216) (w 0x9de0c2824f0a92 0x2374229870f1191 0x9dc505810b017a 0x1494127858f02aa)) (q (w 0x42c869824f0b1e 0x2f6127858b005e 0x216a13bc01d0f2d 0x219a141c8a1043e) (w 0x1492165c8ad043e 0x19c12742cd8b1e 0x93e22c80bd817a 0x11a14ac48b0529)))) (q (q (q (w 0x4a4252858f0b0e 0x3c441bd43078a82 0x1f3c18343458002 0x42c22a8ea28697) (w 0x5921c9c657017a 0xe4c05d824f059a 0x11541a240bb817a 0x2ec0a88def167e)) (q (w 0x93c05e810b0726 0x164205ec9070177 0x19dc784410b8176 0x1d944048441197e) (w 0x2f463280170892 0x2c0b381630176 0x76a0b2c1850896 0x5c0b2858d0b66))) (q (q (w 0x112c005816302ce 0x1ac04080e282cb 0x28cc2dc82471c12 0x38220edc185002e) (w 0xd54015424f8b72 0x10f400a824f0057 0x2040ed81ef0872 0x5c0bd81831466)) (q (w 0x2c0b1824702ce 0x60e0c281650896 0x12c7048185182d 0x5940c1801700a2) (w 0x146225800b02c6 0xd820edc1850f51 0x7bc03f807b089a 0x604028905b03b6))))))) (q (q (q (q (q (q (w 0x112c0058163048e 0x2cbc0ad4051830a 0x58c1238051033a 0x6140c1844b0016) (w 0x93e01f81f480a3 0x382203fc24700fe 0x94401f82cd8c22 0x91c0b3807f002a)) (q (w 0x14408f818302ca 0x614225800b02c6 0x60c12382cc80ff 0x7ac005816302ca) (w 0xac03f844b00a2 0x5dc03f81db03ce 0x112c005816300a2 0x67402582cc8057))) (q (q (w 0x77c0ed81d702b6 0x1460c28247087a 0xb140ce81d90599 0x91c1f8825108f6) (w 0x5e401f82d680ff 0x91c30a8e0882b7 0x2c0b181650306 0x6140a941778896)) (q (w 0x60423880e082a7 0x13465f82d681c3 0x92c00a80e3023e 0x91c00b817701c2) (w 0x14403f806500d6 0x5940c1802b037a 0x614225800b02c6 0xd5c220847a8057)))) (q (q (q (w 0x7e2028c24707e2 0x394c5198081007e 0x47c00b800b0602 0x2040fc406b830a) (w 0x14c7298a330afe 0x61408f80170016 0x125c01f8e0c80a7 0x5408f806b00a6)) (q (w 0x91c82d835b06a2 0x56a029c18503b6 0x1440ed80530892 0x58c12381650056) (w 0xae225800b02ce 0x2aba028c1850945 0x6145584053830a 0x1fe0c28a3280d7))) (q (q (w 0x164a040c1851705 0x61453a40e1830a 0x5960c28b9282b7 0x2a320b3c1851735) (w 0x61400c4177830a 0x560c280148033 0x3182007c185001d 0x6142d84181830a)) (q (w 0x7660c28ca68307 0x31d20edc1851a11 0x61434b41df830a 0xb360c28cbe83d7) (w 0x1d72180c18511a1 0x6146654345830a 0xe4e0c28d6486b7 0x11d2106c1850419))))) (q (q (q (q (w 0x61436f4395830a 0xe8e0c28c90873f 0x25f21eac1851e39 0x61470143d9830a) (w 0xf960c285f287bb 0xfea1fcc1850ed9 0x6142b043fb830a 0x10ee0c28f0a8867)) (q (w 0x4052217c185085d 0x614099443d830a 0x11c60c28f848267 0x150a143c185050d) (w 0x6143d54475830a 0x12560c285ea88ef 0x15fa1b1c18506c5 0x6141f944a1830a))) (q (q (w 0x12760c2849c87e7 0xaca0e1c1850385 0x6142b842b3830a 0x3160c280c48947) (w 0xc7a129c18504a5 0x61424f431f830a 0xd960c28364893f 0x3f2089c1850225)) (q (w 0x4d40cc40fd830a 0x85c0a08422826b 0x5c43238172830b 0x162457941998a02) (w 0x108e228891a842f 0x138e4b781410905 0x229214ac29518c9 0x13f675784e588aa)))) (q (q (q (w 0xa5227fc70b12e5 0x25ca280cd0b0306 0x114c290c9370e1e 0xf3c7a584688a53) (w 0x170c61884a28a87 0x170c02a904e8ac3 0x100429484ff1306 0x15d62b082948ae3)) (q (w 0x15d42e186cd0565 0x260c2b8893708fa 0x33b4028457789fe 0x3acc1b382890ad6) (w 0x30c44c783cf1846 0x11242e1839f12a2 0x1e443de8eaf12d6 0x50424187d10f9a))) (q (q (w 0x15c449b857712de 0x120423f852911fa 0x13fc4c183a908fa 0x24da1cfc52109ca) (w 0x3d2c18a44838e1e 0x15de49b84090ae3 0x13922bfc4fd12d5 0x84430a8977044a)) (q (w 0x4cc0ed898f0a86 0x1e8c23e85151dea 0x1cec2bb844912a2 0x18f43fb8791075a) (w 0x23f4147847f090a 0x15fc1cf897f0a52 0x15dc3fa87bf0902 0x1fdc39d8791075a)))))) (q (q (q (q (q (w 0x11fc242828f0c7a 0xe7c4bf852911fa 0x15dc16885708aef 0xa3c31e87f70e76) (w 0x121423f852911fa 0x1ffa2b8c39f12fe 0x18f43fb873b1e96 0x25fc242847f051e)) (q (w 0x114c47e4577873e 0x120427e45778aee 0xa3c31e87f50f7e 0x25fc23f848511fa) (w 0x18ac028439f873e 0x1c0437f866b09fb 0xf344c7885f03be 0x11f42248951079e))) (q (q (w 0xb444b58ef5078a 0x114c2b8839f0aee 0x2d0a1cfcfa70a42 0x13922b8c48508fe) (w 0xce418c83b103fa 0x7f61e7839f130e 0x195411283d512ed 0x8444a8847d114a)) (q (w 0x138c14a896a87ab 0x1ee4240847f1d5e 0x28142b8897f1592 0x1b72271c4e50903) (w 0x139627f89830752 0xf1c1e582f31209 0x1ffc1ea846908ce 0x15c43fb87a30e76)))) (q (q (q (w 0x25ec22a84e512fe 0xce42008005119e 0x13fc1cf898712a2 0x7f453443d591fa) (w 0x1fdc3d1873b0f22 0x121423f828f1892 0x11fe1e7839f130e 0xe3c35688050dd9)) (q (w 0xa2c3c9872b0c96 0x261c467897b0512 0xaec70e428b873e 0x192c41c8793177a) (w 0x23c58686ad019e 0xea40fe83190f1a 0x170c1cf89870672 0x25fc18986950422))) (q (q (w 0x63a0fec8fd08fe 0x1cd440183ad066a 0xa2c0fe8779146a 0xc4c16c86950ee2) (w 0x233c4bd82d105e6 0xce42008007000a 0x25fc1e7839f130e 0x1647e898308fe)) (q (w 0x2ef442f82bd2015 0x192c2cd816d0f26 0x160436986ed0dde 0xec41d6812906ce) (w 0x289c10885c30752 0x6044bb40078e6a 0x1bc434a86070da6 0x33b432586ad0dda))))) (q (q (q (q (w 0x200c00382890f26 0x11f43bc8a35144e 0x6062e1839f130e 0x66c1d7816d10bd) (w 0x1b942c0830706ce 0x1bb437886d30b36 0xea451387350f96 0x20e20b6c2110b86)) (q (w 0x30416380cf01d2 0xa2404787931cc6 0x140c08315062e 0xf3c1cf89870672) (w 0x263c23f897f0b86 0x16108898311fa 0x2bc32580c102d9 0x1c14482dd0f26))) (q (q (w 0xce400284630f3a 0x170c1e7839f130e 0x23f44c7847f12fe 0x436c61540059306) (w 0x105439088a505ca 0x1204189868b0222 0x166c34a86e50b02 0x1bb437886ad0da6)) (q (w 0x263c1cf898708fa 0x128c27140078b86 0xa2441f82d1196a 0x2c34003864b0f26) (w 0x1e743cf8a35144e 0x170c00284690f32 0x263c1e7847f12fe 0x254419c847d07aa)))) (q (q (q (w 0x13fc4c1839f130e 0xb72002c6bb11fa 0x11240024007853a 0x170c16d40058a42) (w 0x108c2948004819f 0x5b624f860c800b 0x1b645a7843d0a4d 0x60a0c0c5c31812)) (q (w 0x63e311810d1806 0x164b980050905 0x68465a8b1509f1 0xe7436583990832) (w 0x2c33882c10b52 0xa8c2e18da1001a 0x170c35e41fd85ba 0x1bbc87d82ce8517))) (q (q (w 0x1df4513817f15aa 0x1b4c14b83150ef2 0x16045318455049a 0xcb423986d706ba) (w 0x1ad4168889b05fa 0x166c65a8613098a 0x18d467d805103d6 0x1544573838b007e)) (q (w 0x192c14481fd0516 0x368400886710582 0x2c00680370b86 0xb7415182a101f2) (w 0xb7415185c3064e 0x7f6654828682ff 0x32d457384a30429 0x114c19283290ed6))))))))) (q (q (q (q (q (q (q (q (w 0x5fc2e18d7f05ba 0xa8e29284f88543 0x4c365828b0aa1 0xca43708cb50546) (w 0x35fc16e8453064a 0x5fe150817f0b86 0xb742e183bd0739 0x170c1de856a8517)) (q (w 0x1542150c17f05ba 0x128c14582a105be 0x5fc16e85c3196a 0x682145c013002e) (w 0x170c14580750db6 0x5fc16e86710582 0x351c01784f88343 0x170c33c849708a2))) (q (q (w 0x5fc14f86710582 0x18320d0c1a105ba 0x16041ce86f5041a 0x170c332831d077a) (w 0x6040d0420d8582 0x5fc33882dd041a 0x12dc74f869082ff 0x32d4251831300a2)) (q (w 0x6060bf84870b86 0x121c65a84a30c19 0x170c0c0868102fe 0x1c4401f86908303) (w 0x1420d0c60d0d02 0x170c0d084b30d7a 0x5fc243869f0946 0x18342c48e4c8343)))) (q (q (q (w 0x19740648257092e 0x170c0bf84870342 0x12cc2788050841b 0x2f8c850428b890e) (w 0x16ea14fc20506be 0x1d5451387990de6 0xa5c1ba829f0eb2 0x3bc41268a630c96)) (q (w 0x115c645845b045e 0x318c2cd8211088e 0xddc20e841108de 0x2d74309839d0da6) (w 0x1c7c322860d05fe 0x32412b820d0cfe 0x197434580750516 0x5fc24385c30342))) (q (q (w 0x6c410140c98302 0x60601f818e82ff 0x2b020c7ca250405 0x3ae20d0c21d079a) (w 0x83610e817d140e 0x4382081c1031d35 0x142117c15b04b6 0x93634f86850cce)) (q (w 0x12442cb84b904d5 0xec437781290b36 0x262449784d700f2 0x289c39a88eb13b6) (w 0x9c7ec831b0ef2 0x1aec22f82d10ab6 0x2d5c19783332292 0x153c13540798d16))))) (q (q (q (q (w 0x1fc75d876f0b2a 0x12c42484257892e 0xfa2145c54f0b32 0xa2c0ac88b900f2) (w 0x24bc8a4844912ca 0xc4422886890d0a 0x18d417080f90802 0xb944c4825710e2)) (q (w 0x684224896480f3 0x22e4438899f0517 0x24bc8a48525053f 0x4a40b0815d0062) (w 0x95c31a82e101f2 0xb9403c826b0972 0x61c7ad40319312 0x22e4097821f053e))) (q (q (w 0x273c12b887105a2 0x12e4018859702ca 0x262424b807904d6 0xb8407c9149125e) (w 0x2c62018c2e50c6a 0x11540184079817e 0xfc411403188a2 0x2fe4c48031049a)) (q (w 0x58621b82cd0e3d 0x286430e8ebb0b29 0x18946ef84710b36 0x27dc4c482e50da6) (w 0x1ac39e871b139e 0x126c26b871f0bc6 0x5842248965005e 0x2fc2088989049a)))) (q (q (q (w 0x15bc2ea40318062 0x16c1a340bf8b2a 0x2ff46ac83b31d66 0x586002875f0f22) (w 0x217441b821b1145 0x440c430415f82be 0x6c06c4187914e 0x229c6ac891c81b3)) (q (w 0x1bac3da86c6849b 0x179c2f28c4684af 0x176c35b429f800a 0xa86053861f0a36) (w 0x1602119c23307f9 0x42e187931666 0xebc1d883670512 0x336a151c735144e))) (q (q (w 0xaee56e80510946 0x393c0f6853319e5 0x1bec372829920b2 0x1a2c278854f0622) (w 0x199c15d80c90d3e 0x7f20f6c0670b86 0x7ac16e866305c6 0x7b413584c30ce2)) (q (w 0x1d42788507004e 0x125c34f8cb50d16 0x170c56e86670576 0x165203ac067004f) (w 0x3dc410041ed8a92 0x18220fec005040a 0x90465442bb8bb2 0x187464f42418566)))))) (q (q (q (q (q (w 0x13e40b2822f0d26 0xfc005844908aa 0x32d430e8718845f 0xc34425822f0d3e) (w 0xc401f86f709ae 0x2c6435d8075054e 0x2e1c01d80330b2e 0x358c4c48037005a)) (q (w 0x3e422a88b90512 0xb6224896508a6 0x170c338858f0739 0xa9416086bb004e) (w 0x358c229802d055a 0x156c17c8ce6805b 0x10ec4e78a6b2132 0x26643c288711096))) (q (q (w 0x10dc01e88931f42 0x114c20d80f9083a 0x27044c489db11d6 0x11244b284551172) (w 0x10940ba403b800a 0x1ebc3b1861b099e 0xcbc16c87730f4a 0x1e6418c831b0666)) (q (w 0x1d6c3aa87f10ef6 0x1672117cce70eb2 0x4524117855b2132 0x114c37080f913d2) (w 0x16ac0398893007a 0x112445c89650076 0x2704018805708aa 0x276c475854f0fce)))) (q (q (q (w 0x100433d8d63125e 0x212c84c855a80e7 0x3e48a4830d045e 0x16ac449803d08a6) (w 0x112401d84d712ca 0xb9445c89c107fe 0x276c475805708aa 0x100433d8d63125e)) (q (w 0x322201dc9e900e6 0x166c0b2841b0072 0x2e3434e81070296 0x259422a8ef300a2) (w 0xffc22489f709ae 0x358c4c480310e0e 0xec3f385b70da6 0x1aec039839d0b86))) (q (q (w 0x3e48a4828a820f 0x52c45c845310e2 0x267c248812902b2 0x170c01d87e7020e) (w 0x24bc35d8073073a 0xcb4072403b9ac6 0x10ec347850b15ca 0x27a48a485371096)) (q (w 0x834438855b1312 0x267c45c892f12ca 0x187465780270d3e 0x32d421b8719007a) (w 0x18b4028803f0d3e 0x83443881550ede 0x112420e88b912ca 0x3e4018841b08aa))))) (q (q (q (q (w 0x358c497898908a6 0xb72039c99f0076 0x4bc0d040e58986 0x3e40ad914910e2) (w 0x6fc21b84531c1e 0x2c6b1892f1172 0x11244b2803b001a 0xb401d80e508aa)) (q (w 0x41e01f8073133e 0x11540df84371c1d 0x1c1c08384b900a2 0x340058989007e) (w 0x22e2039c0730076 0x452443883e900f2 0x3bcc07c8b7102b6 0x39458d84bf14ca))) (q (q (w 0x358c497802d0076 0x212a016c44912ca 0x1e243cc823314ca 0x56c43883cd075a) (w 0x3e406791491de6 0x25944978b1b097e 0x1b4201dc3670892 0xeb41e284d70306)) (q (w 0x129431e87f70f22 0x186407c91490a3e 0x415c4f48ef308a6 0xec13684f70dc2) (w 0x1124016836706f2 0xc46b1892f1312 0x3abc45c402d9fde 0x186482b84e708aa)))) (q (q (q (w 0x114c07c91490c7a 0xebc3c687bd149e 0x358c4978d770252 0x26241368367133e) (w 0x1aec016807306f2 0x156a01dc9e91fde 0x1e343de851b08aa 0x114c27380f91222)) (q (w 0x135c01d860320ae 0x267c6b1844912ca 0xde44c4826d06ce 0x27dc2528fef00e6) (w 0xfc26384d9021a 0x3f201dc6bb005a 0xc4c2e1869f0cce 0x42dc438407988a6))) (q (q (w 0xc64061884b065a 0x115445c855b061a 0x1a4488878d0ef6 0x415c00a89f709ae) (w 0x24bc6f98327168e 0x1e407c914912ca 0x5ec07940699ac6 0x156c0b18bdf0b72)) (q (w 0x24bc09484551172 0xf1436384d681e7 0x293c31c864b01e6 0x164409483b30f1a) (w 0x1a430c86031aee 0xd9c49780f92292 0x9b403c89e906e6 0x358c03983791312))))))) (q (q (q (q (q (q (w 0xec01f84530892 0xde44c4826d00f2 0x1aec018802d00e6 0x142018cd631fde) (w 0x5543b7862d1c1e 0x3e42ad80c310e2 0xd9c6b1892f1312 0x11244b288b900e6)) (q (w 0xb40188453007e 0x103c22a8fef0d76 0x3fbc35d802d00e6 0x1d401b80e4805b) (w 0xde25e86428063 0x9a01dca3f0ddd 0x412c304406982b2 0x1ce4e780d514d6))) (q (q (w 0x1bbc3048387053d 0x1d542668a270fba 0x2ff46028acd0eb2 0x259426b822500f3) (w 0x3564fb892f13b6 0x18241c384d3053d 0x289c3ee86ef0de2 0x8045fc87590eaa)) (q (w 0xb60168cf281cb 0x1ca2079c54f0abd 0x1400440fd800a 0x41e002872e8013) (w 0x2b5a0acc0050e61 0x14391417b800a 0x6fe00287268343 0x1322106c00517fd)))) (q (q (q (w 0x14794422f800a 0x99600282648467 0x158a145c0050cb5 0x141c8429f800a) (w 0xa9e002853e854b 0x14aa156c0050a5d 0x142bc42b3800a 0x1600281988583)) (q (w 0x1f740b881cb0c11 0x33ac3ac87550e96 0x8941e6812f1332 0x72e2528fe68333) (w 0x7da155c4530555 0x72409141f783f6 0x6960fd81a48247 0x422015c0130055))) (q (q (w 0xf8c23a410983ee 0xb1e2d183b483ef 0x1b541b581a102f5 0x10cc01f417b875e) (w 0xb6e19b8f568343 0x49634d8bf30249 0x8744e783a310e1 0x26242f784ed044a)) (q (w 0xa7a16fc9651172 0x182426a80210bce 0x1d343f0817302e2 0xebc5fc805b0f1e) (w 0xa7e097821f1042 0x182401081b10009 0x1f840b982011506 0x4bc10f874d15aa))))) (q (q (q (q (w 0x4643a286be800b 0x87c0b880f10aca 0x5ec1324021870e 0x6c401285e709a6) (w 0x1f941008a830c12 0x843a4874f0eaa 0x2cdc37883b1070e 0xa7c002881d0f1e)) (q (w 0x162d6821f025e 0x863c584bb14ad 0x1b2a012c4b30641 0x8f445c40f18b86) (w 0x24d411288a08233 0x20c22281f882e3 0x121c192864882e7 0xbb20bdc26f04d6))) (q (q (w 0x9bc0bd823d9a8e 0x11440bdc26b0912 0x121c1378640853f 0x5ee14f817b04d6) (w 0x2b745bd85b902c5 0xb8622a8516853f 0x161a171c81b04d5 0x41c46e813b0a8a)) (q (w 0x29612f809f014a 0x19f410380fb0655 0x11543cb81410542 0x1f3c56a87c5014a) (w 0xb8418d40a58952 0xa3c3fb873b01f7 0x3d9c0528878820f 0x19ec22a829f1542)))) (q (q (q (w 0x231428a82e3020e 0x9bc244823d071a 0x5ec3ed80f90d76 0x3ea052c2d104d6) (w 0xa3c16880a50efa 0x5ec3ed838d118a 0x9bc11e851501f2 0x932052c26b0912)) (q (w 0x19f2063c4a9018e 0x2b741ce812906ce 0x1f2c56a80c71542 0x145c18d87790efa) (w 0xa3c245826f0f2e 0x238428a80f9118a 0xe3416880a508aa 0x9bc1358489047a))) (q (q (w 0x9ac104817b0fb6 0x3a8c313881a814b 0x12052c0a504d6 0x6fc0a240c79ede) (w 0x55402180d281f7 0x5160908050820f 0x22a0bdd0191141 0x40d2104c44f043e)) (q (w 0x21a2104c2090892 0x86c41d421f8346 0x11244a0421b914e 0x936104823d989e) (w 0x54c008801b053d 0x936227844b049a 0x31212fc5c31779 0x87c10982111106)))))) (q (q (q (q (q (w 0x113c12681090412 0x16d47138bda818b 0x93408480c51c6a 0x17dc1ee40c5889e) (w 0x82410f821b0422 0x113c0628ea7044e 0x8260df87b08213 0x31475381090c25)) (q (w 0x3344062c211089e 0x11243b541098422 0xac13a42138896 0x79c068421b82aa) (w 0x64c0eb819b0742 0x12c1f884fb0436 0x314109835504a2 0x62407440d18422))) (q (q (w 0x620ebc47b05ae 0x32a0b9c11b02e6 0x21403d80510962 0x43d419d859703ea) (w 0x75c090818d02f2 0x11ec1f5817305ae 0x16520b9c441089a 0x4294075810f0322)) (q (w 0x52c08d80190106 0xb5c48682cc82f3 0x1fc0c88dbe831b 0x7740b9418d831a) (w 0xfac0bc818d0312 0xac751417388f6 0xfac0bc817302aa 0x844062821308f6)))) (q (q (q (w 0x5ce224844101a2 0x32aa0bcc1551829 0x65c06d80df0342 0x36e08f814b09f6) (w 0x7bc0fc8a5f007d 0x5e406d827900f6 0x11241f983eb023e 0x34410880c50426)) (q (w 0x3462208173069e 0x36e875856d0b29 0x42422482190531 0x21fc387811681bf) (w 0x37c06881090892 0x42411e408b8116 0xd840248c5081a3 0x11ec08f828104fa))) (q (q (w 0x4240458d290872 0x37e10880c507d6 0x5c00d801d114d 0x113406f401d8022) (w 0x52c015827681bf 0x4240458d29018a 0x5ce2248fca8057 0xfc40c982c508f5)) (q (w 0x44c70580e08313 0x43c0c48019010e 0x1940b9802b04ee 0x31410881f303f2) (w 0x37c084808b1a52 0x4240458d290882 0x16f40aa8df08033 0x16f426e859680cb))))) (q (q (q (q (w 0x7469480c5059a 0xac00c81090116 0xe4c2268d34810f 0x1fc28781ef0b7a) (w 0x34a400c801d032a 0xac043819308d6 0x84406281090116 0x165a015c019007e)) (q (w 0x55425f8af900fe 0x31400c802b007e 0x66084808b003a 0x316475482231751) (w 0x9da00ec35706a2 0x11ec1f8800f002a 0x34a410884410352 0x6408d80df003a))) (q (q (w 0x4240458d29018a 0x5604580d11492 0x54111844920e1 0x56227808b01a2) (w 0x11541c580198736 0x760ae80b1006a 0x5aa00cc4550031 0x1dbc2dc90e70526)) (q (w 0x8fc7e080da8057 0x64021820f001a 0x57400e8b190056 0x21464240358422) (w 0x4401a807f01c6 0x64021820f08aa 0x57400e8b190056 0x9fc0c140198422)))) (q (q (q (w 0x2c0a981c4803b 0x83c0e78011001a 0x5410880b108aa 0xfa015c01902ba) (w 0x441ee861315f2 0x5400c802b046a 0xc0c00740198422 0xae07581f50586)) (q (w 0x14400784b91651 0xd600880850106 0x84402190f501c5 0x6400a8211045a) (w 0x21e30a80388107 0x6400a82110106 0x5410880868107 0x7a403240878032))) (q (q (w 0x196008860f07ca 0x66c0ca81210069 0x19453d8043020e 0x844041808702aa) (w 0x84427a8019002a 0x272a01ac019002a 0x53c0fc4065a152 0x3c08f83df02f2)) (q (w 0x16fc0aa810106b2 0x214108804301d6 0x29ec2f6801100fe 0x5400c80350b72) (w 0x421c38681708107 0xb9c3018cb5214e 0x1f1c01583030786 0x340058451038e)))))))) (q (q (q (q (q (q (w 0x2cc07582af0066 0x17b4042821101c6 0x1da43bc402b94f6 0x1934147801f0632) (w 0x1d4032401f811e 0xb7c01580ab003e 0x32bc399803f0106 0xcb42df833d02aa)) (q (w 0x2d405980f901d6 0x214108804301c6 0x29ec2f6801100fe 0x6401a85b9002a) (w 0x8ac0a9815e803f 0x5400f80390057 0xa6200cc0190022 0x4644e7401f9c62))) (q (q (w 0xd62a485908067 0x2dfa021c62b0b6d 0x61c0154083817a 0x2160a584908057) (w 0x17d42fc822907b9 0x73c00a82110c26 0x298418f4087802a 0x1424105408b816e)) (q (w 0x22c0428ea301ce 0x428414c82310736 0x18b403a8add00ce 0x21c0a88019002a) (w 0x2c7c02940758d76 0x8440a880750b72 0xa6c01e4053810e 0x16e402980150422)))) (q (q (q (w 0x54029801f010e 0x426403d824e80a7 0x1d60298211037a 0x173c0dd811b01e5) (w 0xe4029801903a2 0x6600a80d90bda 0x6453d843700e9 0x19c02980150bda)) (q (w 0x1d625880508033 0x54015806d0031 0x5602984550032 0x166200cc69f0c89) (w 0x303a015c5971b2e 0x169c85940538c32 0xecc1b383ba80db 0x3c1a03dc28f1ece))) (q (q (w 0x21640f88170f22 0x1a4a043c5c30481 0x22e00d8489014a 0x22244e283cf0309) (w 0xefc4a740a59246 0x110c72340b1922e 0x1f546ac40b38ae6 0x186c0ac87ec817b)) (q (w 0x3460438af6818b 0x32457b40d98a2a 0x5040138ee481b7 0x1ac30640df8252) (w 0x38e63f887481c3 0x39e69385a51ced 0x3ce69385a51ba5 0x24e414a856115ed))))) (q (q (q (q (w 0x2f44012410181a2 0xeac0794025859a 0x5da083c939004a 0x107424f82590e2a) (w 0x19b4064837d02da 0x50408381a5077e 0x117448b84ad0556 0x253c0808ee5005e)) (q (w 0x1aec0fd8939126a 0x414a068c70f01a2 0x12f42b085250646 0xbc4ca4101852a) (w 0x40e2083c0d101b2 0x29401285a50756 0x15422e81011dca 0x3644ca897503f6))) (q (q (w 0x41c4918959127e 0xfec279402581a2 0x7ec1c2896d208e 0x32421d8b10814b) (w 0x29435d801f1646 0x9410880150a62 0x4212012c1fb01b2 0x33ca052c59b052a)) (q (w 0x1c3c88040d1804a 0x94886905901a2 0xa52068c6bb01b6 0xbc0684037806e) (w 0x3943ef82ba81b3 0x250405280df0546 0x250c4a78917095a 0x1aec06480d901a2)))) (q (q (q (w 0x5d2052caf70e1e 0xa8c100879d080e 0xdc77287c30d56 0x24fc06485c301be) (w 0x2bdc4e283cf1382 0x34406c80a51246 0x9685086bb004a 0x1aec0fd80c9003d)) (q (w 0x12d2012caf7004a 0x170c3c98ced028a 0x1f417b40378946 0x115c45580f880fb) (w 0x346151879c814b 0x3664a785111281 0x23aa06fc13d0409 0xdea072c261107e))) (q (q (w 0x202080c57b072e 0x62a040c52309e2 0xf6c2308e2b05f6 0x92414d410787ae) (w 0x289c61486f08213 0x43e32684650f3a 0x39a08cc6e70b8d 0x39e120803f1242)) (q (w 0xd241f9414595ee 0x52e22e80550a4e 0x7ec0a2802f122e 0x24ea0a2caf70166) (w 0x150c2e28917005e 0x1f943ee87a31592 0x51477290850a22 0x42041f38af70c02)))))) (q (q (q (q (w 0x4640794145804a 0x2bdc0a289410bf2 0xbc6eb40f39272 0x16f434e8ea2828b) (w 0xfc1668a652132 0x3f44089414f95ee 0x299484c88c90236 0xfcc02585331276)) (q (w 0x9140a78fd51f86 0x1429e885b20e2 0x67c0a28917095a 0x250c49c812315ee) (w 0x1774079877f118e 0xf9c0d2893f0bb2 0xbc6de89168097 0x14cc3ee893b1592))) (q (q (w 0x12c77290850a22 0x3cc3bf83e70c02 0x69449f85d90bba 0x44e0178dfa8097) (w 0x1e7c20e8b0d16c1 0x44c2568469021e 0x24e40a988350686 0x17e4012908107ce)) (q (w 0x3ac415987c08227 0x115c49d80f90672 0x46e4638943005e 0x1edc2cd81090781) (w 0x46c48b84ad0282 0x25042fc81131dca 0x177c079877f0096 0x69449f85d90bba)))) (w 0x12e012908107ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917106),(2,164713282907300581937537245383196120678425),(3,1058472919314014343),(4,1805962143481282566),(7,98967590600839),(10,1761313),(12,136904970043597),(14,1121515618656862396),(15,1008911882130800673),(16,9187559539076260094102),(18,1117019714067316767),(19,1058472920454709362),(20,130568453148416927244681254),(21,968387732626915470),(22,16107888752),(23,1695927),(24,1058472920454586482),(25,8855446067260836151329),(26,118761685950662),(27,41210936229538909918276611917837738137),(28,1008911880251703329),(29,1400686012351053880),(30,105563720744993),(31,14832820430),(32,370271081194294296269087961412092477669382),(33,136903493566642),(35,14362787926),(36,1085490670330953761),(37,614076294787371679834068738075),(39,279800745413397015364444094489),(40,116561924391106),(41,1612416774937829446),(42,16174653495),(47,15705317591),(48,3813581253694423748267124231403134580783398918),(50,8486511185786645037089),(51,1917143),(52,8671010164365583343730),(53,123709890822338),(54,1116941641694273561),(55,581901339631788872761827516480),(56,14508844000472858901004305),(57,106394327572166722704310384),(58,7933054828629255053506),(60,1349350269887736214376939605601358411091664922),(61,7261870192064704909931283600498710),(62,71032730763038616022532241),(63,977399330331181209),(64,8670983142771040370830),(65,1013428677844263113),(66,113943435466711315293397014),(67,132506923622606),(68,299615645461810701747874029590),(69,1058470170333364358),(76,1008911879848075288),(78,132506923311279),(82,55312525567350051751329823),(85,12214255649),(86,7121289984850552684678),(87,9150666051479267647654),(88,614085967227491268728290771002),(89,132506923212957),(93,14161666199),(94,26296202859673312393682958),(95,74961665952865759953879190),(96,136355549880457),(97,2398324455051618361358),(98,34458297014635613919461382),(99,1349331213576606441509311971199831818195116054),(100,129208120254578),(103,8671010164368804855982),(104,11843850093359666749462),(105,7969808679346279465096),(106,2765619107595204950145381918234197714673066010),(107,15680817959359085854734),(108,871584749322702885673759096864),(109,127008694026354),(111,10551785325735635435527),(112,123709555278018),(113,5030634340136781382245453803028504),(114,11142914320168420458531),(115,1085496717242646685),(118,1916992),(119,708186330525489717430808944659),(120,8671010161618616500370),(122,15704932439),(124,1425454),(125,212942008510136900825406062598),(126,1787947744971800582),(127,7896026205551422775430),(128,4949452702198146668787649176035474),(129,569514684466311547505743290383),(130,4685796232327918672648607372558470),(131,61146942257474661218891827075759939618),(133,972895730905170071),(134,16711909592),(135,4564086891013086884118777821593632),(137,337597496884145896495631155982002077040671),(138,255039526444008785631066185753),(139,1008892084478025759),(140,9150670557277851238569),(142,34156139369243294849949728),(146,1085496716705767610),(147,75264635322574959376261330),(149,8670762414705407221850),(150,15704719384),(152,5030631862445970836595770831593519),(153,9187564045423861055566),(154,11437526309087280939033),(164,963872581751529543),(165,596758130411843145868189614135),(167,66801084507460549838315665),(171,1035928528602734689),(172,1841990940500246534),(173,968386083359498375),(175,864778000075456545),(176,71946777681972486200700469567958466566),(178,1013429227600052418),(179,1121520016837673154),(182,1053969321498968271),(183,2039994),(186,11806461178467179749408),(189,6862900449929494741025),(190,86441110935733452277014553),(191,10551947455322220773387),(192,1121528812796494018),(193,1121515618656944322),(199,19647110820264355939172366),(204,240186966387719739778397323289),(209,123709487775768),(210,102265050619931),(217,927843788423544859),(218,846820507706706249576388157522),(219,15100780689),(220,12618117929805699014681),(223,1769933346462318598),(224,10589363421503380185110),(225,75264303213621040519856270),(229,1612413474523897894),(230,36572404367797585294180384),(233,100610615795727),(234,123707273224246),(236,75264487762129319485833410),(237,1085496717376848066),(239,1121515617918664857),(240,1121528264315601077),(242,911198830801286066893874798640),(245,9150666053678626570438),(246,118761685950614),(248,127006882013353),(251,9187564034428946186434),(254,1002817873374779577945752330262),(260,1472695771055865862),(262,15089702383366206349318),(266,123709555400910),(267,1035947225468428422),(279,930967483754975380807849967688),(281,14942074387581001416719),(285,136355616964813),(288,132506923581646),(293,869295894763380881),(296,869298093518168209),(297,1121523315909525698),(298,8301904116411758010391),(299,75264266356161138820194456),(302,128658295873575),(303,8671014676762847461544),(306,34456525915544701768908806),(308,614090803558139176332473483398),(310,873796743799586950),(311,124804368777350),(313,14905419600110310195234),(314,873791246241448070),(319,16711786684),(321,6862900447730471485473),(322,15705309280),(323,98967590600871),(325,8782530966035846037480816169443342),(326,14412967397604026600971711826637241687059987329807450839924758),(330,127008090284239),(331,1058472916629209118),(332,15033909344),(336,27506272485524495810158614),(337,15533198908101577072662),(338,20106885910746344471045829746059583510),(339,30226687643573136355033104),(340,9150670557277314531480),(342,1837530777085706319),(344,15704752156),(346,86743637538542289527496718),(347,121510464929934),(348,61146921975065661993044060364001869858),(352,1072086299564918101250582765585),(355,31133418915283602346598425),(357,711652310518546465),(358,121509458231453),(359,819738701105192983),(361,11437274089914821189654),(364,10994736881380184383498),(365,11142189240628413808657),(366,129208120033446),(372,1116998271174115361),(373,136904701403248),(384,98968060395688),(386,9150296712869919252510),(388,16711909549),(389,1999043),(392,124259243876499),(393,129758144553130),(403,136904970092726),(414,9150593972440189042721),(415,11806461178465904492561),(418,123708078825625),(421,1932160251974828183),(422,12618009843414642122777),(429,1121515618388508818),(433,1121520566794617000),(434,1013430876867494082),(438,11289920815357093109778),(439,412439344547089440561368749610893110755334),(440,34154552728566677006180377),(441,12550840499),(442,1013393482733314071),(444,12550824083),(445,837769598330101906),(446,1085491219147538592),(447,225322014140726817328243908630),(458,8154433776310325674119),(461,1008911882130685985),(462,15168323762),(465,1013416579323601041),(466,299616552525263421529146122272),(467,8265136759850902552728),(475,4543735173391625697805835942592648),(476,8855473096552094556231),(480,9150422813659485626426),(492,9150670554528199803074),(496,31435871780642546117820438),(499,1523832),(500,2398324453952576544793),(502,8265069192108703334433),(505,102266662387880),(506,36574175493948582075613232),(508,117659825176744),(509,123708078530713),(510,11806208971939372072977),(511,16711827634),(514,9150449851753615007760),(521,15200626059232449781792),(528,8486466157489234174016),(532,128655881101459),(533,247606446115881701997610811420),(534,7626800101776549316084055187292256),(535,123708078547097),(537,121510599188622),(541,123708078497937),(543,16711377043),(568,8670987644721400709314),(571,136901278662824),(583,9150449851754554531870),(585,257522661221303457866307723295),(586,136903694647468),(588,7626800098753644282063944331755574),(589,16712040636),(590,75264524660117768198791362),(591,1053969321499009231),(592,8892375600152152965314),(593,1058472920589369538),(597,12027664488512367419398),(598,9150449853955188408377),(599,113643491678320666228826199),(605,16711876777),(616,1597499),(619,9150666030035837517881),(628,931005871429635980159749652510),(629,1916979),(631,279794095989347741577211330592),(636,113263389532298),(638,1121531011081502914),(640,9187564043225576104130),(642,9150670557278186832060),(648,12987052816778924843040),(649,43524650212824683267743766),(652,12987503189936136970272),(659,16175161520),(662,8265069173412978876431),(673,96722957958226299228446752),(675,132506922688573),(676,14430150867),(677,16712114357),(678,14295916691),(679,14430134419),(680,117661972979858),(681,963870386419859479),(682,931005871429744064899861381174),(683,41210936217151951820151936521968410656),(685,8855364983772758269967),(693,15168348338),(697,2007221),(698,8892389116448459055298),(704,16376414386),(731,16376283314),(736,14362001441),(737,15772475619),(742,9150620967646654177296),(743,873801144060690566),(752,837769589873172507),(760,16443531443),(769,15235440819),(773,16175038637),(781,194621209395299),(782,16443531475),(784,15436898419),(785,2040053),(786,2007253),(788,15705006261),(790,118211795427478),(791,131957100650709),(799,14295728285),(808,1917121),(809,1121528264047075497),(811,13892771975),(812,121510397894811),(814,15839535317),(819,15168364757),(820,16711958738),(822,19647258430245742634549270),(830,31131869222130632009891854),(831,134156191015117),(832,15168413909),(835,1117025214578606280),(840,134155586945236),(849,136904365793461),(851,128654806810711),(860,31435871654542306642878486),(861,115),(863,222109201236019),(864,129208120189129),(865,16711958706),(866,15168086194),(867,16712007864),(868,136903292051637),(870,15168135349),(871,16711909564),(872,16711876792),(878,136904970133686),(881,9039972078437487100070),(882,134156191064274),(897,436899197472727065),(898,9187564034978701901902),(899,14430150834),(905,74962293205220706565341299),(914,15532703475857474396182),(917,14315123789751604543522),(918,2312442300355490579888528234397714),(922,3449143),(924,136905372737757),(925,3547439),(927,3318025),(929,3481873),(931,136904969658525),(933,3449113),(936,1292558934397468686),(938,3383583),(943,3547423),(944,9003069559998183276712),(947,1085496717980680366),(948,127243907094936548807204902),(949,13087752374),(952,3186987),(955,19647258394225192691089440),(957,3481903),(960,3186995),(962,19647258389713345988214801),(963,849263441162063704976221536281),(964,3383607),(965,16712007896),(968,3547447),(969,129208187412646),(977,3547457),(982,8671010163818981802118),(985,15839232181),(989,102266795728953),(993,1117015858930720855),(997,3449175),(1001,16624574865262352122691598),(1008,3514721),(1015,132506923311249),(1016,3449191),(1021,1116991675178483832),(1022,1085496717578084509),(1023,11142297321521979711530),(1027,124527476532683174983434272),(1028,15705358563),(1037,1917123),(1054,8265069192107898028065),(1055,11142342363015744405542),(1062,124807254859944),(1064,103366957998188231465033759),(1074,160950038534037874867708354574),(1083,4340945741489597362302450498011150),(1095,4665484102188652763256395961466894),(1102,9150404799260976144438),(1112,1117015867252736089),(1117,10552379826725038841878),(1119,1099003118413635752),(1130,927840490828922958),(1137,36574286156372784414244886),(1156,15704965174),(1157,1080977172481187894),(1162,1080987068085690422),(1168,16175161513),(1182,8265105217604838694970),(1228,2398346975798534291481),(1230,15705161806),(1271,1302574),(1277,1080969473349263407),(1278,1117015866715603057),(1279,1117024664017289336),(1280,118761685925959),(1282,3383655),(1286,1364647868610920486),(1288,9150621011627119288416),(1289,9150621011629736509529),(1290,69518842983037269615321177),(1295,1058459725644292241),(1297,2941215),(1299,3449209),(1306,3383599),(1312,13893189647),(1314,36573843430029008950460454),(1324,14508844018487257410519054),(1328,129206509478030),(1329,1116998272919207993),(1330,118211392708743),(1332,11806425149669892284448),(1335,13892698183),(1337,13892116495),(1339,1523819),(1341,1008911880251637793),(1344,11437526296992653131814),(1345,10551974489564368805902),(1346,14508844018487257410486286),(1348,16175161576),(1353,132506923581642),(1354,19647258394216945615552526),(1356,103914385440826),(1363,39881383643388025501506792008601681967),(1365,36573843362457421347078166),(1372,1445722008624758840),(1373,11843201539279130247199),(1374,9150512907648506642489),(1375,2810167),(1376,195611453197918226425913270294),(1379,26599578080260235488083990),(1380,3383639),(1381,3088727),(1382,26296202859679909463449626),(1385,9150593984536427307062),(1386,3514655),(1389,29319845722916825407553568),(1390,14430003350),(1396,118211393167502),(1400,2941271),(1403,1917114),(1406,13208413754460270542886),(1407,19647110820264355939139598),(1408,1117015867454570701),(1409,14508844000472858901004302),(1410,118211795427475),(1413,132505715417264),(1414,3481969),(1422,1116998273120780461),(1426,1035877396009836583),(1427,1035927975893524519),(1434,6862832853051513225232),(1436,16175169585),(1439,129206509101195),(1441,13208332681418425950255),(1446,13872496541113814548536),(1448,134156593750236),(1449,1080987066475610142),(1453,19647258430258388293386262),(1455,127007486189710),(1458,16175136817),(1468,113647623771502378138214455),(1470,972895730905194646),(1471,1013428127551529110),(1492,1008905284121591904),(1496,1035947225669820618),(1497,151046518514938761147261861910),(1501,129206509478086),(1502,8560329705972183711912),(1509,6715263390866586460175),(1512,132505715466441),(1519,16926990841650492131688462),(1525,131953878524016),(1528,129207784562893),(1533,1914087023150120998),(1534,10551929453568162258970),(1536,26599578134303431016497166),(1537,134156593627341),(1538,26599578080272879938953242),(1544,118211593429015),(1553,11437373169657520209951),(1557,121509860958346),(1558,10551893412126692425745),(1565,1058472370632253645),(1569,289712427268365146958739079202),(1578,119311374639250),(1592,128656753656006),(1598,299615645461891771489036132384),(1599,72846488039968136470396960),(1612,8892393606853006991505),(1615,134155184070813),(1620,132506923532469),(1622,1022419930287661190),(1626,129207784546474),(1627,29319845722916825407553565),(1633,136905372786883),(1636,1531950),(1640,123709487841433),(1647,132506721984657),(1651,10551947455322220896270),(1653,10551785325185745502233),(1654,127008761258150),(1657,16107651184),(1659,13097638680886774136866),(1665,1085496717242679497),(1666,132506923507913),(1667,7084346956007787978896),(1673,1085496717913694368),(1687,127006680727726),(1692,13872496542763753201720),(1699,8670987639222433071242),(1703,123160135016604),(1704,129207784562827),(1707,112736502093620529255030818),(1708,10551929453568162258958),(1710,819750800968704143),(1713,16107626608),(1716,131955220553787),(1718,571996609764109550677863374870),(1727,8523413684433464967302),(1730,127007485845639),(1731,1040450824827379878),(1733,13893132430),(1736,1099001468609331356),(1738,11031603344631304355874),(1741,128107534688406),(1744,127008760782983),(1745,8486511180284925698087),(1751,927843787484307514),(1752,927847083938684992),(1753,1080987069697228864),(1755,927828394320977935),(1758,12617969311018801094687),(1761,1080987069696950302),(1762,1080987069697146934),(1767,7600923336362504347663),(1779,8486466149785069477952),(1783,121510397894802),(1785,129207784399021),(1786,131947905630287),(1787,131955220553818),(1788,1116976276981891161),(1795,1080977173152276544),(1807,65289927304997659861041304),(1813,13577348635934797389872),(1814,111225640025577860217970735),(1823,15704768542),(1824,12483543070),(1825,136905372410025),(1831,12483739702),(1834,7600878300365559554063),(1839,1008925627905581208),(1841,9150666051479267508390),(1842,8707921672960638042284),(1845,15101075613),(1851,124806650757288),(1852,8892389113697934983342),(1859,13208413754460270772262),(1861,8486430102296889712670),(1862,4464580488031405129753),(1869,8486430115490425069607),(1872,31435871654537908059422734),(1873,102264380407942),(1878,9150620988537844391975),(1880,100949106358957323512569887),(1881,11437373169657520111647),(1883,11806425149670160719904),(1888,23878056036510077672480790),(1890,2398328957001978265617),(1894,9150688561780017922200),(1896,10551749296938616569873),(1899,2373324208112046637570627813646370),(1900,747805852612901954708832616486),(1901,123617129618052973334986786),(1906,14362820694),(1909,8523413693231168536719),(1913,129206509478058),(1914,1085496716705767594),(1933,11142765776697263734822),(1938,11806425149670160793647),(1945,132506990272657),(1954,113652751966364216383176756),(1957,16175161393),(1965,14206428078128464511811598),(1971,108202661326189092844003375),(1978,75264635291046463315312792),(1980,10551893420373096783894),(1982,136903694655641),(1993,1008911880251195425),(1996,792356585258722879859044245536),(1998,596758430023459518457370312736),(2000,1080949679992332315),(2009,963870381855465495),(2012,240186664156269352916145717279),(2013,8596943934656338837640),(2023,129205704016046),(2029,132506654679185),(2034,1080966171660509242),(2037,113643491624268673533354039),(2039,16108044400),(2041,74960116241692341310070841),(2042,1080977172749623354),(2044,1121530463137374361),(2052,8523413675636834746439),(2062,124807523311784),(2063,7600896314764337471503),(2064,16644915320),(2068,75264635291042613279785112),(2074,12483493912),(2080,9150422813660022513722),(2092,13825949774),(2096,1035941171577012321),(2097,10552240204141474078742),(2104,12483428368),(2105,9150666047630171045977),(2106,10551947454772330766350),(2108,8486466127797655748697),(2112,15436562534),(2114,9150593984536695742522),(2116,13208765039629923311714),(2120,4543735173391625679787588941078664),(2123,34154552733070276633559054),(2124,129206508986507),(2128,12886425664),(2131,8634085138376321482785),(2135,13577312604388730609711),(2143,9150670556728431075526),(2155,7600743172038122463310),(2162,1067482319538479302),(2173,708176662587380121594640662619),(2186,71335294236807155785498762),(2200,132506923163793),(2201,96723215973969593341706272),(2206,8486322008206566809616),(2209,6715299469140554866704),(2212,8855473083357954695207),(2213,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576199 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e57b802f01cd 0x2cc073814b0bc1 0x39e0d28af703f6 0x7ec01780a50365) (w 0x3ce38780e71382 0x166c30d90890b2d 0x289c10686f10fda 0x1e74094813d140a)) (q (w 0x1eec0ba8b5b0f32 0x270432680f30bc2 0xf9c53b86bb01ce 0x101c20580252102) (w 0x2192073c70f11b6 0x6cc07c80a71e96 0x10340fd802f08ae 0x1eec5ad40f395ee))) (q (q (w 0x2702084c5e11f66 0xbc07981b3014a 0x102c20380e70212 0x12e0fd804b0e1e) (w 0x39e2073c7dd0a21 0x1a645a8871f0c3a 0x13e41a9911481e7 0x14d411d86b520e2)) (q (w 0x1a6401781570016 0xfc0a4410995ee 0x3414325860d0c6e 0x250432e83d91512) (w 0x80c3ac87f10212 0x115c30c80f9203e 0x24e40fd86990482 0x24ec57b8947129e)))) (q (q (q (w 0x41c2334109805e 0x63c3aa880b0f32 0x407c19c82030516 0x4244a5845701f2) (w 0x231c4a181fb005e 0x42653b8947129e 0x24ec09280750055 0x11747998835185a)) (q (w 0x23c772885b0c5a 0x80c5fe8129025e 0x150c3cc87550402 0x245c49c81fb0d32) (w 0x3b94842807880eb 0x1c7c34f836480f3 0x2bdc01f810f083a 0x36bc21d83c0821f))) (q (q (w 0x3b940a084a9158e 0x24ec7fa8941021e 0x245c4a3894f1272 0x1208dc94b0212) (w 0x250c42d90410332 0x9ba002c94f118e 0x199c58283952132 0x2bdc0a785ff1a9e)) (q (w 0x142091c07f0c02 0x2c14080414595d2 0x5142a486250e0e 0x287c05c807f0246) (w 0x1da43ce40b995ee 0xa3c091ca690203 0x14f483880b901f2 0x1403c80b98c9a))))) (q (q (q (q (w 0x253c4a189390c02 0x33aa002c917127e 0x216c1ba8999051a 0x38203cc8c71286) (w 0x1e40a4c5b90106 0x245c49c811310fe 0x46c00289410c9a 0x253c57b80751296)) (q (w 0x12c4a38109095a 0x11a2002c0250d76 0x1e641c18f451aae 0x1d643aa866d144e) (w 0x3b945fe8acd0282 0x1d44a5864d000a 0x2bdc0848917095a 0x250c463894f128e))) (q (q (w 0x1602586bb004a 0x3cc03acd030d0d 0x12c41ec40798d32 0x4264048667217e) (w 0x1e2089ca6100a1 0x1a1a03cc03f08ae 0x2a24292811b89b6 0x53e047814b8d32)) (q (w 0x12c40ed81ed00a1 0x362c084802b024a 0x1a6408d8a888213 0x1e40528d628237) (w 0x1e6017905915ee 0x14e12080531511 0x1fc402980a519e5 0x12a457b82030eb2)))) (q (q (q (w 0x74c840802f20b2 0xbc82c80791dca 0x107c76b8cf2805f 0x5d42a186ed0aba) (w 0x289c3cc812b0de2 0x63c3ac8755065a 0x236c1f38af70406 0x3012029c70f1372)) (q (w 0x40d4772806d0952 0x35a414c843b021e 0x3e4838913119e6 0x2bdc82c80a7012e) (w 0x14c387897507ce 0x42040178e4f0f76 0x1aec0258005004a 0x4a40848fb280db))) (q (q (w 0x150c3cc87550402 0x25e04286f080f3 0x25d405c82cf1bf2 0x19343dd8e4f0e1e) (w 0x2ecc33640a587ce 0x2dfc2dc80e08173 0x25d484080a50532 0x1eec05c82cf0252)) (q (w 0x3ecc017870f1c9e 0x1b403c8cf30172 0x393c3dd8053011e 0xf9c840870f005e) (w 0x1aec012800515ee 0x1a6403a40058096 0x5642cf82ac805f 0x14e31681128097)))))) (q (q (q (q (q (w 0x1b605989210ff5 0x14a03ac9211ced 0x2df402840538962 0x296316807980fe) (w 0x4282029c0530055 0x7ec00f4005800a 0x10ec42d401f800a 0xe8c2688939106a)) (q (w 0xf400f9071206a 0x1410e822103f6 0xfbc37e4005a142 0xd04234401f8a96) (w 0x28c06f40b98796 0x640c1810c8147 0x386064865081bf 0x21c6fa41098d76))) (q (q (w 0x1c3c4db89950ca2 0x19440438fe4821f 0x42408789411276 0x43e14e82868213) (w 0x142089c44b1c9d 0x23c2208b5f0c7e 0x44c0a08d5920c6 0x194408485c317e2)) (q (w 0x3684804858482a7 0x54c3ac81c10f96 0x168432885c3089a 0x1c3c4ba81090896) (w 0x26da089c1130282 0x1c3c4e2811301c2 0x3c2089cee50d76 0x2b400681538aa2)))) (q (q (q (w 0x11343b3863f006e 0x194412385c317e2 0x1c0c05890351532 0x4240fd845f0c02) (w 0x24fc49c8ee50896 0x3844a040378226 0xde35d8113006e 0x1dac2ba86c103d5)) (q (w 0x12f414a844b0ca2 0xde0b78109006e 0x128a056d0d71345 0x330c28040b19602) (w 0x2d428e8d7e81c3 0x42640288d4716be 0x1f631f807d1a5e 0x1f4c10384090ea1))) (q (q (w 0x3046ae80e8816b 0xfe412f8e63069e 0x1a44838857304a2 0x110431f82230596) (w 0x5bc3878299022e 0x7ec22586510b86 0x113401b80150422 0x19442e187668213)) (q (w 0x1f2084c44d0212 0x20d4225845f1532 0x7ec4a0817b0446 0x42457b85c3006e) (w 0x1d9c08489411fea 0xde2268af70b86 0xde01b86bb01b5 0x51203ec2670189))))) (q (q (q (q (w 0x36e04780c594c2 0x2c9c3268a0d0635 0x1f48408cf307ce 0x2fea084c13d03fe) (w 0xecc050878d00fa 0xf9c593867d0c9a 0x424089d08119e6 0x6bc0d5840b081a)) (q (w 0x42638787090cf6 0x18e418d82d500f9 0x1d643ad87f10ef6 0x37dc06d81178406) (w 0xb3c593864d0c5a 0x4204679829907ce 0x4dc09e8ee515ba 0x1c2433d81290282))) (q (q (w 0x113407c81090e1e 0x51622580370ca2 0x1f20aac5331d35 0x18e4050809b06d2) (w 0x2c9c32680b50766 0x1fc48408cf307ce 0x51410087590e6a 0x194433d844b0212)) (q (w 0x1c2401b844d01f2 0x4262258e4f0e1e 0xdc226811301f1 0x17040a086510cf6) (w 0x1c2422580ab002a 0x6ac0d781090e1e 0x26f2089c40d0816 0x2bc457e4145806e)))) (q (q (q (w 0x1f0c29284a50b0a 0x29c82c8cf307ce 0x51414780b5011e 0x2ac00a85c10282) (w 0x3e4089816f0896 0x426084870f089a 0xba089c11b0b2d 0x46e0ed81130176)) (q (w 0x5160d2803f0ff9 0x44e0b781db0225 0xfca0abc1251f66 0x1a6405986b506ae) (w 0x112c72781a500aa 0x45c236812a82b3 0x4dc34c80a70e3e 0x416401f8b27027a))) (q (q (w 0x112c8408e4f07ce 0x1c24386870f006e 0x45e387844b1f66 0x45a089c1250225) (w 0xdc225812902ae 0x29c05a41178e1e 0x1c3c7279059164e 0x45c01b844b02af)) (q (w 0x11340ac80f91f9e 0x16420aec1090ca2 0x2ec3b381db0396 0x3e40899081164e) (w 0x7020b5c1251f9e 0x2c9c3e180b5011e 0x5740b58ee51c9e 0x45c10087590fe2))))))) (q (q (q (q (q (q (w 0x113407c8fcf02b2 0x1c3c0b780370896 0x41c205ac1090ca2 0xa6405a82230fde) (w 0x12aa05ac1090ca2 0x50409e81370412 0xec41c082648213 0x16c14780a10766)) (q (w 0x1fdc39d8f1a80b7 0x2fc416886190c72 0x24e403c84f11de6 0x5bc4a7894b0c9a) (w 0x251c22680f9051e 0x4bc42d862d006e 0x2d448b81411dca 0x25047fa81290896))) (q (q (w 0x42c03c4117816a 0x1e602884b100fe 0x216c82083d3018d 0x31e4a788c71286) (w 0x42e5f8866700f1 0x1e44100805b0409 0x175c06c413d8ebe 0x42c77290850b06)) (q (w 0x1f943fb86390c32 0x24fc063813d0fa2 0x5bc4a089390d76 0x31e4a380f9051e) (w 0x19344a081171fea 0x11340b7894f1296 0x2d44a3844b122e 0x92a06cc651006e)))) (q (q (q (w 0x15cc47183f3078a 0x2ec40ce41178da6 0x1d84341811f07d6 0x13408b86910e36) (w 0x18fc1288c3b00a2 0x113407c828f0882 0x251c4a5864d1272 0xa0c108894f006e)) (q (w 0x542e0814102de 0x88c41a844b122e 0x7ec4a080d902f6 0x2d44a08ff5016a) (w 0x44c772404d8ca2 0x245c49c81290282 0xdc02680b50896 0x20d45b2807081b3))) (q (q (w 0x364063864b19be 0x251c22680f9051e 0x2d42258917006e 0x2743894071809a) (w 0x1d6a04ec16f0c42 0xa3c80f820301ae 0x3b940a2844d01f2 0xdc4a381fb0282)) (q (w 0x1c4026844b122e 0xc1b640c7816a 0x1dc43c083b305b2 0xf443ac872b0e6a) (w 0x3de47ad82f10792 0xa3c80f8ec11582 0x31c04e844d01f2 0x250c0fd80711276))))) (q (q (q (q (w 0x245c01b8947118e 0x2d40b7894f0896 0x20d2001c67b009a 0x250400182230fde) (w 0xe328804d016a 0xdd412a8cd11dc9 0x112c48b80030282 0x1d64392885a809b)) (q (w 0x1fac49f81fd068a 0x4f43fb86390c36 0x1aec22680f9051e 0x231c49c867b0006) (w 0x253c326844b122e 0x252c026894702de 0x954668404d806e 0x112c7278fb3059e))) (q (q (w 0xf4c04b40718006 0x20c035871c812f 0x1b4c30a8ee508de 0x21469c859b0b4e) (w 0xd1481a83d3012e 0x112c72780710006 0x1934026870f12ea 0x33cc01b908107ce)) (q (w 0x39ac0d2815680d7 0xdc225844d01f2 0x1ac38780710006 0x5c045404d809a) (w 0x1eca035c48d0022 0xdf429383f308f2 0x393c34c80550232 0x5bc02680030896)))) (q (q (q (w 0x40743d983f280e3 0x1a6402a82410232 0xc22580711c9e 0x2a4a038c16f009a) (w 0x134038848d0912 0x3a341a29034809b 0x193422680f9051e 0xdc8408cf307ce)) (q (w 0x2ac00a85c10006 0x1a1a038c44b009a 0x1c4042c6991a26 0x1341088003006e) (w 0x6c751400382de 0x2bdc0018011002e 0x2a40df87408007 0x166c14a8a128023))) (q (q (w 0xe0018e40802f 0x3a3200dc37b0b01 0x9bc13440378c9a 0x1c6187835c809b) (w 0x2ef2045c30f0195 0xc3c6bf4097861e 0x2a61878e64813b 0x41205ac30f0ecd)) (q (w 0xc3c06740c7861e 0x33e18780f28197 0x40d206bc0150b81 0xa06cccf3006e) (w 0x13f437f4003889e 0x1472040f38cca 0xc6d940f98006 0x44e4f780f8820b)))))) (q (q (q (q (q (w 0xea425681231269 0xa3c4a7864d0006 0x47e5378a44822f 0x5411c893d166a) (w 0x1934089828f022e 0x252c4a78935095a 0x141d48941128e 0x4282002c5150006)) (q (w 0x19343b441238006 0x1e741d48b272102 0x1c3c67983cf14d2 0x5160898123000a) (w 0xe6c32680b7023d 0xea40018b272102 0x16843878cf3079e 0x44c0a2829901ae))) (q (q (w 0xf9c091800501f2 0x1ffc20484ee800b 0x28d419c828f022e 0x418408bca690f32) (w 0xf3c6798113000a 0x273a08fc005020a 0xf3c08f89cb022e 0x45e0898005020a)) (q (w 0x3c9408fc4031501 0x12a43d187911276 0xa3c7f58a45103e 0x33cc2d083cf0c9a) (w 0x45c06b81052102 0x12a0a2c0050226 0x291409d8143013e 0xce425486b91d42)))) (q (q (q (w 0x273c6d189971422 0x51446f89c71396 0x45c06b8105079e 0x27fc08980050752) (w 0x49408d4005800a 0x3e7414c404b80d6 0x1a641d4804b008e 0x12e0028123079e)) (q (w 0x2d0c0678c110761 0x1864840803f051e 0x27e0898005016a 0x3e744e58f67132d) (w 0x2814025809f008e 0x150c1e787990f12 0x2d430c86990752 0xf9c09180050226))) (q (q (w 0xe6c05b814a8097 0x1402580f90006 0x2cc1ac88d4813f 0x1bba05bc3ed107a) (w 0x1e8c40b84630a8e 0x2dc7b387f7140a 0xf3c06b8055065a 0xc2d090810a4e)) (q (w 0x2de05a861901ae 0x1e8c3c8811f08c5 0x3d9c29387f7065a 0x25044e58da3132e) (w 0xea41e7809f016e 0x1408980b50c32 0x27e091804b01ae 0x12c04f806d05d1))))) (q (q (q (q (w 0x16001800500aa 0x3a1a025c3fb0079 0x17407b894b00fa 0xc641d884090046) (w 0x28d414787ff039a 0x11a43cc8a050f12 0x1e8c0144023879e 0xa65f5864d14d2)) (q (w 0xa4011833919e5 0x48c1e7867b051e 0x341a011c1132102 0x1ad41ec8d130486) (w 0x1a6403581190cba 0x14001802300aa 0x10bc06c402381f2 0x44c06b9081051e))) (q (q (w 0x1dac00280f90046 0x84400280850752 0x1252002c3e70046 0x37a011c7471efa) (w 0x17f400c4029807e 0x56a011c02303be 0x5bc002406d897e 0x216c2c78d6c800b)) (q (w 0x4a40a880f12082 0xa5c1d4802700d2 0x1aec2e18003004a 0xa5a042c94f000a) (w 0x14001802513de 0x44413a409f8d76 0x1b942c08d85167e 0x24ec32586d3012e)))) (q (q (q (w 0x289c2998feb0dde 0x2143ce8047210a 0x12b44a5894114d2 0xc0128297126a) (w 0x27c05a83a90ed6 0x21600286bb0b86 0xc40138069018d 0x129404e40698b86)) (q (w 0x2de094814d0b0a 0x13bc20184090eed 0x2de43c940c78672 0x31c3ce8289144e) (w 0xf3c679829914d2 0x11c2e180b50246 0x9414b809f00d2 0xea400286bb0006))) (q (q (w 0x1406483e7010a 0xafc04b40698d76 0x2162e180c10f26 0x34c58e82bd050d) (w 0x2afc1d840978336 0xa2404b8129016e 0x2b2c05b40c18752 0x2bc325819b1fd6)) (q (w 0x168404c80c10f26 0x35c10885c3046e 0x2de1e783a9010a 0x3c404e834b0f1d) (w 0x4a40a3814d0762 0x9414b8289012e 0x21403482110006 0x1aec04f85c3016a)))))))) (q (q (q (q (q (q (q (w 0x6a060c3a9000a 0x66c05481470dc6 0x398c057827d04f6 0xc01282970182) (w 0x21403482110ed6 0x1aec04f85c3016a 0xa6200dc3a9000a 0xc0128297016e)) (q (w 0x2c404f85c3016a 0x143b58069002a 0x2a609186bb0752 0x6740a3812102a5) (w 0x26400d83c50336 0x2a44e982e9046e 0x9414b80b10246 0x54108876b0006))) (q (q (w 0x170c05a808500d2 0xea400286bb013e 0xe35d80050192 0x160ef80f30e01) (w 0xae2001c16f0005 0xc57b401b8d2a 0xbac07081808007 0x10cc0e140258d52)) (q (w 0x1534021406981be 0xe0018e4e8087 0x43204cc6831761 0x160204fcc551bde) (w 0x2a6185826f04da 0x2be28a849d0265 0x3a205ac0dd00e1 0x5bc07c40b789c2)))) (q (q (q (w 0x19a2001c00308b2 0x100400140c1813e 0x33e2248002818f 0xa069c3730005) (w 0xb9400140d98862 0x37e2e7800281bb 0xa070c4170005 0x10dc00140e98836)) (q (w 0x3ce06382d881e3 0xa07cc0c706d9 0x3324001410588a2 0x44e22a80028223) (w 0xa08bc4190005 0x1044001411b881e 0x4861bc8002823f 0xa091c4350005))) (q (q (w 0x31c76c41258d46 0x51636480028267 0x10aa0a3c6cd0005 0x32b4001414b818e) (w 0x5464268002829b 0x1cb20a9cdf30005 0x31c3c34157818e 0x56e314800282b3)) (q (w 0xa0aec8bf0005 0x327c001416b8622 0x5c6214800282df 0xa0b0c0c702c1) (w 0x31c02d40039176 0x31e063813c80b7 0x22f44f688511345 0x11c0da8ad30b42))))) (q (q (q (q (w 0xf3c5668046827b 0x242471f806706ce 0x5ce810800101da 0x30603381710181) (w 0x2af20b8c1590371 0x1e4475981610146 0x6dc0af40a38282 0x58624c892e82bf)) (q (w 0x28020bacabb08c9 0xf3c05e41778b36 0x5ee87d89c482f3 0x20fc18b87ff0205) (w 0x202c08341038672 0xbcc6ca81328303 0x1ee03d85868267 0x2e441f81331d6d))) (q (q (w 0x39446540b98672 0x3d2c57f40e584c6 0x60e3ba80f28267 0xea0c2c68501d1) (w 0xee09a85a707a6 0x4d61eb842508c9 0x11a20c3c0d903c1 0xb4c43141899572)) (q (w 0x2dc2e8418b9d36 0x48c0a884950ca6 0x2de3118d9101b2 0x2dc07881850e35) (w 0x2a406f808b0086 0xc9c36e80290222 0x18c07540438c46 0xfdc32982c92122)))) (q (q (q (w 0x5141ff811b2052 0xa40218013013e 0x21da009c6230dba 0x1dc0478bdf122a) (w 0x1a14074836701be 0x1c6c0f183c50d06 0x96c078816f2052 0x154c1938dc30c46)) (q (w 0x4e00980290072 0x2a541e2841d2051 0x188c6db89fb15fe 0x10e08880391b86) (w 0x29a407083c52051 0x1f7404f807307fe 0x53410087550f32 0x188c009819f087e))) (q (q (w 0x10c19381111b86 0xa42a980391b66 0x249416388588027 0x2a9c0538bdf111e) (w 0xfdc2f184bb0b36 0x188c814871d078a 0x11c2a981111b86 0xffc1b381450072)) (q (w 0x397c04683b680c7 0x54424a8653008a 0x514031812301e2 0x154c6d98043064e) (w 0x4c00586dd0052 0xa4009800d013e 0x1a1432c80e88017 0xfdc38d80d3028a)))))) (q (q (q (q (q (w 0x1b4425d810d02a2 0x76a009c3270c46 0xa4009800b1cbe 0x19fc0b3400b820a) (w 0xa4009800b0087 0x272005c623020a 0xa608885c3096e 0x2c34022c1e50859)) (q (w 0x29a43ce879f144e 0x1440148db30672 0x1b4c31286950d3e 0x298c088871d0e3e) (w 0x5ac0b14063805a 0x2842013c5c3004e 0x1ce19c811d03ca 0x10b41d28a150311))) (q (q (w 0x1cc34a87190da6 0x1ce20e80f102f6 0x1d5419c803f00c6 0x2c343ce8a270f32) (w 0x9c6d98a690f3e 0x2c53186bb005a 0x112013c1110072 0x1c7438f86d30d2a)) (q (w 0x1e643aa833900e6 0x1e7c586879d144e 0xe45318db314d2 0x9c018803f0222) (w 0x9e35d802d0016 0x1d7c0518e550409 0xa2425285850fa2 0x170c14b87ad013a)))) (q (q (q (w 0x11602386bb0222 0x156c49791490179 0x4c42ab85331172 0x18e01c8a631b66) (w 0x205c7bc86f11345 0x16143e88ac90ebe 0x1e4c16e864b094a 0x51c0a9800f053a)) (q (w 0x18c2e18297008a 0x9c02385531162 0x2c53186bb0222 0x182c03a400f8072) (w 0x9e120803f1952 0x255442e82c712c1 0x4ca022c8a312b6 0x5641a64063814e))) (q (q (w 0x22bc44f8e8b117a 0x31fc4d1407390a6 0x21c022807300c6 0x9c02385531162) (w 0x44401c800f0d32 0x3e0058a630d76 0x2582022c6bb0191 0x228c48c8955022a)) (q (w 0x5f474d837080e7 0x155433f86d309d2 0x1d54022859b02ca 0x29a43ce8a270f32) (w 0xfc3068111002a 0x11400a81a300e6 0x4440058a63001e 0x9040a8871e80eb))))) (q (q (q (q (w 0x1d401686990232 0xfe007800b007e 0x2bfa039c07310b9 0x22740538ac12296) (w 0x62a03ac305015a 0x2bfc3c48e55014e 0x1de53483390f32 0x27dc497914902f1)) (q (w 0x22f203bc0770ab6 0x1dc45c88b518fa 0x1ce531807300ea 0x96203ac15f0079) (w 0x1ecc2fc8e7706a6 0x54435a86150c1a 0x1a6408c82410552 0x11c2a9807500e6))) (q (q (w 0x4440078045007e 0xc4a005c1050016 0xbcc1c48b0d0036 0x2a543ad826105a2) (w 0x29c7bc8ec1150a 0x3e08883390c66 0x25a400182a30eb1 0x1aec14b891912aa)) (q (w 0x27dc151892e8007 0x3de457f87590672 0x29a200dc111014e 0x267c48f89a301a2) (w 0xa5c08880030036 0x1c0c4ac40038d76 0x3dd40ae83628037 0x30a01fc62304ae)))) (q (q (q (w 0x3b2022c0a709d6 0x11409640738016 0x1cc4ce89090222 0x4140058e3f0016) (w 0x59c086400b8226 0x11631187391806 0x272c4e98a110ed1 0x1ce08889251b46)) (q (w 0x4a03bc92102a1 0x13a021c6230086 0x3d47f7812d06ce 0x25a42d68b4c809f) (w 0x31c40f806914c6 0x24644b0895b025e 0x32c451885d00de 0x2c08886bb020a))) (q (q (w 0x16245dd835a80d3 0x32c05d854f0042 0x387a010c111020a 0x841ff811b003a) (w 0x34e400b401d820a 0x12c487240178dde 0x3bcc2ff80510e32 0x5c3698d91023e)) (q (w 0x86383810502f6 0xc5c38f808f056d 0x3a416886850d12 0x22e088802101e2) (w 0x23c43a8a831265 0x2ec01584e9002e 0x16041ce84b10da6 0x41408880cb08e2))))))) (q (q (q (q (q (q (w 0x450c10040178e0e 0x5345328b531da2 0x5c010808b033e 0x740888105005a) (w 0x2fc32b8162802f 0x4142f886030e3a 0x173485740218242 0x37c34a8a650a7a)) (q (w 0x45c0108d510d1a 0x28d43aa80170236 0x1e740398a270f32 0x44cc3cf8b0d0196) (w 0xb419c8105003a 0x298c01680690222 0x5e0058105003a 0x2ec40f81770de1))) (q (q (w 0x204063864d0112 0x24644b08969025e 0x44406588a300de 0x142010c6bb020a) (w 0xb4477981650106 0x444062808f062e 0x1c1c2d78e1e8057 0x1e6451a802b0a92)) (q (w 0x68c010833914d2 0xb400e8a63002e 0x5e00581050222 0x228c42e801b12b5) (w 0x7608280470037 0xf146008a691171 0x1e8c29286c7011e 0x17443e8821709be)))) (q (q (q (w 0x27c2b38583001a 0x154c02381110a82 0x126a006c59b020a 0x341ff811b0132) (w 0x41436e83270026 0x3600b801d0016 0x12cc676810f0139 0x1b142b5815308e2)) (q (w 0x4e08281110b86 0x18241d885d71649 0x289c3f0858302c2 0x1e743d087891592) (w 0x3a32010c0470f32 0x27a48a487030256 0x22e4497887113ee 0x848998a69065a))) (q (q (w 0x22c42a980470262 0xc0426080068043 0x51c6a8815301be 0x82003c5c30026) (w 0x44400e800d14c6 0x5c0058007020a 0x25a41478036801b 0x217448c896512c2)) (q (w 0x3bc11986be8027 0x21b42c1855915fe 0xa3c83c8189116a 0x5841d783b11d5a) (w 0x2b24513874b01ca 0x1e743aa8a350f12 0x154c19c8a690f32 0x860238a630026))))) (q (q (q (q (w 0x45240b88a7302f1 0x22e4497887113ee 0x3402180130042 0x4140888017008e) (w 0x3600580070d76 0x7dc24d811f1de9 0x2ec6cd40178d32 0x1a643438a89005e)) (q (w 0xfa200bc007002e 0x31fc19689331d5a 0x22f2015c6990a4e 0xbe34c88af1f3a) (w 0x6c017802b01c5 0x298c02386991162 0x32642fc82588057 0xac1be860d0d0e))) (q (q (w 0x1a6400b80af0552 0x4140888007001a 0xae033800d8016 0x76201bc11b04fd) (w 0x12ec6c38e5f074e 0x41401f83f7057a 0x1a9a021c1870016 0x10c1298167006e)) (q (w 0x41401580470dd2 0xa944994037801a 0x249c42c892f124a 0x6c02786bb0222) (w 0x340888553008e 0x6e082802b006e 0x174c24b84b318e1 0xdc00d862f02da)))) (q (q (q (w 0x6e015800d0016 0x1b0c3348121013d 0xac00d800d1012 0x15641c78c42806f) (w 0xec19783331b7a 0xfa40ba85a702b2 0x276c47589f72292 0x8445c892f10e2)) (q (w 0x6c01b8a630026 0x41401580470222 0x46c1ff40138d76 0x174425085670d9e) (w 0x1c14022865f17a2 0x2c00985150056 0x76015801c8037 0xc043818fdb1081))) (q (q (w 0x3d40ad812d050a 0x860888ec500aa 0x216449187031249 0x7471f81050042) (w 0x4c2a98047001a 0x414015801b14c6 0x14940f880b4803b 0x16da010c4b31616)) (q (w 0x3b342b3871d0236 0x5b430580210ba6 0x6c00e837d093e 0x2c015800d0222) (w 0x390c1fb401b8026 0x4140228125007e 0x6c40480130056 0x5c4810401d801a)))))) (q (q (q (q (q (w 0x129448486bb025a 0x4c00d801d217e 0x414006802b008e 0x1d401c400b8016) (w 0x2e06781130016 0x12540a886a10935 0x360058f7d0976 0x14b44e783391605)) (q (w 0x4e457895b1b46 0x27a46ac8a231685 0x6e45c855b0772 0x186c17883c719ed) (w 0xad47ad8ec11582 0x276c00d81411ab2 0x156c475899f2292 0x44435d88b912ca))) (q (q (w 0x1fdc39a807a8037 0x356406387590fa2 0x373c4aa89610842 0x760a086bb0222) (w 0x863cc83c70171 0x1e24015c05b17f9 0x50435d81110eaa 0xce456d8012806f)) (q (w 0x44400d801d0282 0x126c20e8dc5008e 0x6434f8dc30bc6 0x166c2df81df1876) (w 0x19ec0058327001a 0x2b5401540138dba 0x4443bc877d0e6a 0x36c200cc1410d76)))) (q (q (q (w 0x764ad8965000e 0x13402880dd1969 0xc40b586670052 0x3a014c6bb0b86) (w 0x5040018abd079e 0x11c00386bb052e 0x1c00e8dc50052 0x504001400f8026)) (q (w 0x11c007892f09ae 0xa5c00980070052 0x4a402940038d76 0x186431c87f7018e) (w 0x2c703810b00de 0x1aec4b0828f0c9a 0x175c288400f8222 0x31c3e887e51b7a))) (q (q (w 0x7602381410b42 0x25a44b08959001e 0x44435d891912b6 0x268a007c0130006) (w 0xec2014cead1d82 0x1e6405387891d36 0xa41e78a6915fe 0xd403c40298672)) (q (w 0x18f453084a500fe 0x31c58187f7011e 0x2c08889ed1d5a 0x1c1c03c402b8d76) (w 0x1e241d7836714c2 0x29a457f8799011e 0x42c30c802b079e 0x44419c800b0052))))) (q (q (q (q (w 0xc60aa90968057 0xc404d82330305 0x39408181e505ea 0x1e7c51a8073161a) (w 0xf3c53487990f3a 0xc6088833913fa 0x1494084808f02fd 0x18f431c84a50c9e)) (q (w 0x1de43be87f115aa 0x23cc75689c50ffe 0xc5a01ac51513da 0x29a43cc8a351482) (w 0x13c41688035079e 0x42c05286191de6 0xac09481370062 0xc009867b0016))) (q (q (w 0xae088800f0672 0x3ee401b80190041 0x23cc75689d31606 0x44419c89e313da) (w 0x176428840198282 0x1f845fe89cb137a 0x1e643d08755006e 0x641e78a6915fe)) (q (w 0x19ec01580470282 0x3c19c80130006 0x60454a40198222 0x8619c828b15fe) (w 0x189458290990151 0xae005806d00f2 0x1f4018c2fb07e9 0x6b413984a515b6)))) (q (q (q (w 0x8040fe85250bb2 0x31f40e083db07ae 0x2984015804715a6 0x23c0508bcb0136) (w 0xce433d86bb0042 0x249449388c30222 0xa4407d40219266 0x1fdc0d881ad0c72)) (q (w 0x5a4088828b14b2 0x3bcc16880db0016 0x42c31680a50c32 0x249c461800b0afa) (w 0x8ba015c1291256 0x1f9440f85110bca 0x9cc2528030806b 0x26c119852500fa))) (q (q (w 0x1e8c1458eb7011e 0xf5c29d8539006a 0x4e409f8c7d07b6 0x84015804715a6) (w 0x24ac499864d1216 0x230c49389251246 0x1aec00783390032 0x4c00181110cf6)) (q (w 0xa3c3268100801f 0x123c45a88bd14d2 0x4c00788a3113e 0x39a007c1110006) (w 0x35405e85d9006e 0x135c4f49149008e 0x27dc83989c1139e 0x1aec45c802d125e))))))))) (q (q (q (q (q (q (w 0x4c001800f0222 0x1dc24d4003820a 0x21a007c699064e 0x5041504013800e) (w 0x255401380471bce 0xc00989591232 0x5c00e40198222 0x25a44b089590032)) (q (w 0x1aec088891912b6 0x66001800f0026 0x268c0a084a90541 0x44449989ed138a) (w 0x4c0078027008e 0x18c7ce8996803b 0x8634c8141079e 0x1f4475885db0279))) (q (q (w 0x11c7a5828b0f82 0x249c461800f004e 0x395448f892b124a 0x7401089230222) (w 0x4c0888027008e 0x2ce40a78b02803b 0x1a644998ead0282 0x3acc7ce8da28043)) (q (w 0xf3c2a187990f12 0xbbc0a5402b8d32 0x2b6c1ed83d71fe6 0x1c7c2f18c7f1242) (w 0x1a6443e80b301e2 0xb649388c3001e 0x10742828d4f0e3d 0xb40e485e9196e)))) (q (q (q (w 0x248c49280130d32 0x2ce4007801715a6 0x5c02380210056 0x1a640888019003a) (w 0x4e001800f0026 0xbc0238017004d 0x3c00988a3091e 0xc9a001c1050006)) (q (w 0x3600585cb001a 0x1c435a400f8006 0x10ec08886990232 0xa400d40138016) (w 0x4a00bc1410222 0x149c4fd401380aa 0x1d6c3bd8319065a 0xfec04a888119ce))) (q (q (w 0x2c088843b106e 0x24644b08959051e 0xc35d80c90222 0x2c2dc82148033) (w 0x11c00980168037 0x1aec064867b0036 0x4e00c800f0006 0x1c7c34780571855)) (q (w 0x24bc3b8869901e6 0xcfc16881070e56 0x107421382db07fa 0x10ec7cc81351066) (w 0x1d54586877b0f32 0x247c43e8ce70eb6 0x24cc0ea892b1caa 0x4c46189271246))))) (q (q (q (q (w 0x32433d800b0222 0x6400780030d76 0x5e0a4800a8027 0x2bfc58183cf1d59) (w 0x10141bf882a8037 0x6a00ec841227a 0x50400e8095066e 0x10ec1fd8017008e)) (q (w 0x1aec064800b0222 0xc00780190026 0x132c02c80408027 0x1dc4282829101e6) (w 0x1cac49783190e7e 0x41c3a1877b04e6 0x1074213842507b6 0x63c52c880b0eb6))) (q (q (w 0xcdc16090750f0a 0x5a421d88331796 0x249c461867b0016 0x69c088892b1266) (w 0x4c49181d510fa 0x1aec00780c90032 0x9c4079400f8006 0x3f43c1877301f2)) (q (w 0x24c04880f70012 0x1e2418c87ff0762 0xff40e68799146a 0xcdc006848f117a) (w 0x19ec005843b105a 0xa3c45188990006 0x227c35d8297116a 0xe0828111001e)))) (q (q (q (w 0x381a004c0230015 0x364ad8007010e 0x55c3af81ad040d 0x186c31c83e10fee) (w 0xf241e88edb0fda 0x8bc2ac8dbc801f 0x1de451387cb095e 0xcc418c853b0a72)) (q (w 0x193455586bb001e 0x5042d08111051e 0x18e45788dbc801f 0x1fb4119861b0a8a) (w 0xf4435d8edb04e6 0x4441478aab0792 0x2b2403040138282 0x1ffa00bc1411006))) (q (q (w 0x38ac17a850306de 0x26c0098331002e 0x504326800f0142 0x1c7a007c1110b42) (w 0x3e4a009c6990092 0x256c0068065001e 0x35c33d88cb12ba 0x4c0198009067a)) (q (w 0x36001803d01e2 0x170c3c98eeb1f75 0x25c07f819c801f 0x2ea4007829d057a) (w 0x2c40428153028e 0x2c08885c3000e 0x2453d80150422 0xc01e80f10026)))))) (q (q (q (q (w 0x38b428182a6800f 0x129c3c6859f161a 0x1ae41d88aab0926 0x1c0328da31422) (w 0x3411283cf138e 0x2ac53d80cd0282 0xcc004833d01ae 0xc01e80f10026)) (q (w 0x17400840078222 0x12a439d83190ffe 0x291440f81430276 0xa3c3268feb1556) (w 0x22d424783390b42 0x22644518297115e 0xcf40098033000e 0xf408880f10012))) (q (q (w 0x2ac53d80cd0d76 0x2a003c00301ae 0x414003800987f6 0x3b2001c003007a) (w 0x2b343c48fa10826 0xffc02383671846 0x1443408569024e 0x1e2c1e28665059a)) (q (w 0x126c28681df000a 0x3fe423b83090246 0x44400581870c46 0x3fe41fc40058006) (w 0x7c311802500aa 0x16002800b0cbe 0xc00288090181 0x38fa002c0031212)))) (q (q (q (w 0x3b2002c0050006 0x146440340078006 0x16843c787890fc2 0xf3c02383671846) (w 0x40840338001050a 0x24240028003000e 0x4140018e3f0006 0x429c3858f928003)) (q (w 0x94a000c0010006 0x144a002c00b0b96 0x11c1e78141034e 0x40840b989090562) (w 0xc088800700be 0x4002800b0876 0x7404a8178800b 0x30402381412042))) (q (q (w 0x1c02f825d1212 0x10ec00480051012 0x4001800b0222 0x2001c0031c7e) (w 0x414001800b0096 0x1ac000c0cf0226 0x11036 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h40 h59 h61 h95 h109 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2576199 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z747 u31 31) u47 47),Z1447,Z2435⟩,⟨⟨Z282,Z3946,Z282,Z282⟩,(R u82 Z910 82),(R u34 (R u1 Z1666 1) 34),(R u61 Z2720 61)⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1109 82),(R u40 (R u34 Z1916 34) 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z599,Z4092,Z599,Z599⟩,(R u18 Z1290 18),(R (R Z2191 u47 47) u59 59),Z3553⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,Z785,Z1502,Z2538⟩,⟨⟨Z317,Z3965,Z317,Z317⟩,Z962,(R u98 Z1742 98),(R u126 Z2788 126)⟩,⟨⟨Z498,Z4039,Z498,Z498⟩,(R u95 Z1160 95),(R (R Z2006 u104 104) u111 111),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z619,Z4111,Z619,Z619⟩,(R u82 Z1331 82),Z2229,Z3618⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3908 u109 109),(R Z165 u2 2),(R Z165 u2 2)⟩,Z810,(R u126 Z1542 126),Z2630⟩,⟨⟨Z345,Z3982,Z345,Z345⟩,(R u82 Z1000 82),Z1791,(R u61 Z2931 61)⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,Z1200,Z2064,Z3384⟩,⟨⟨(R Z667 u109 109),(R Z4129 u109 109),(R Z667 u109 109),(R Z667 u109 109)⟩,(R u95 Z1384 95),Z2261,Z3688⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3927,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 (R u1 Z833 1) 18),Z1617,Z2679⟩,⟨⟨Z400,Z4000,Z400,Z400⟩,Z1064,(R u98 Z1840 98),(R u126 Z2998 126)⟩,⟨⟨Z558,Z4073,Z558,Z558⟩,Z1231,(R u34 Z2134 34),Z3488⟩,⟨⟨Z711,Z4148,Z711,Z711⟩,Z1424,(R Z2298 u47 47),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3830,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u95 Z756 95),(R u61 Z1465 61),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R Z295 u66 66),(R Z3951 u109 109),(R Z295 u66 66),(R Z295 u66 66)⟩,Z917,(R u98 (R u65 Z1692 65) 98),Z2745⟩,⟨⟨(R u65 Z446 65),Z4026,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1120 82),(R u98 Z1937 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z605,Z4096,Z605,Z605⟩,(R u18 Z1299 18),Z2198,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R u1 Z104 1),(R u1 Z104 1)⟩,Z789,(R Z1522 u62 62),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z322,Z3969,Z322,Z322⟩,Z966,Z1763,Z2859⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,(R u95 Z1172 95),(R u40 Z2013 40),Z3321⟩,⟨⟨Z628,Z4116,Z628,Z628⟩,Z1341,Z2235,Z3635⟩⟩,⟨⟨⟨Z176,Z3913,Z176,Z176⟩,Z816,(R u127 (R u95 Z1583 95) 127),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z351,Z3986,Z351,Z351⟩,(R u82 Z1010 82),Z1796,Z2958⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1215,Z2093,Z3432⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,Z1398,Z2267,Z3716⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3931,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1631 u31 31) u64 64),Z2683⟩,⟨⟨(R Z404 u104 104),Z4008,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1072,Z1854,Z3071⟩,⟨⟨Z565,Z4077,Z565,Z565⟩,Z1247,(R u98 Z2148 98),Z3495⟩,⟨⟨Z715,Z4154,Z715,Z715⟩,Z1430,Z2333,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R u65 Z27 65),(R u65 Z27 65)⟩,Z777,(R u95 Z1475 95),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z303,Z3956,Z303,Z303⟩,Z936,(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z452 65),Z4030,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1135,(R u98 Z1950 98),(R u126 Z3220 126)⟩,⟨⟨Z611,Z4100,Z611,Z611⟩,(R u18 Z1308 18),(R (R Z2217 u111 111) u123 123),Z3579⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,Z793,(R u126 Z1533 126),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,(R u18 Z971 18),Z1777,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,Z1186,(R u40 Z2018 40),Z3327⟩,⟨⟨Z633,Z4120,Z633,Z633⟩,(R (R Z1366 u31 31) u59 59),Z2252,Z3644⟩⟩,⟨⟨⟨Z187,Z3918,Z187,Z187⟩,Z820,(R u127 (R u95 Z1592 95) 127),Z2654⟩,⟨⟨Z374,Z3990,Z374,Z374⟩,Z1023,(R u40 (R u34 Z1810 34) 40),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z545,Z4065,Z545,Z545⟩,Z1223,(R Z2112 u109 109),Z3445⟩,⟨⟨Z695,Z4138,Z695,Z695⟩,Z1403,Z2271,Z3724⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z894 18),(R u95 Z1637 95),Z2693⟩,⟨⟨(R u1 Z414 1),Z4012,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1077 18),Z1881,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z588,Z4082,Z588,Z588⟩,Z1267,(R u98 Z2157 98),Z3517⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,Z1437,(R u126 Z2367 126),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,Z781,(R u95 Z1484 95),Z2488⟩,⟨⟨Z310,Z3961,Z310,Z310⟩,Z951,(R u98 Z1736 98),(R u126 Z2781 126)⟩,⟨⟨(R Z484 u2 2),Z4035,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1154 u31 31) u55 55),(R u40 Z1965 40),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z615,Z4107,Z615,Z615⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,Z797,Z1538,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z336,Z3977,Z336,Z336⟩,(R u18 Z985 18),Z1781,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z525,Z4052,Z525,Z525⟩,Z1191,(R u40 Z2025 40),Z3337⟩,⟨⟨Z646,(R Z4125 u109 109),Z646,Z646⟩,Z1370,Z2256,Z3680⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3923,(R u1 Z200 1),(R u1 Z200 1)⟩,Z824,(R u127 (R u95 Z1598 95) 127),Z2670⟩,⟨⟨Z384,Z3996,Z384,Z384⟩,Z1048,(R u98 Z1827 98),(R u126 Z2992 126)⟩,⟨⟨Z551,(R Z4069 u109 109),Z551,Z551⟩,Z1227,(R u34 Z2125 34),Z3463⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,Z1411,(R u61 Z2286 61),Z3745⟩⟩,⟨⟨⟨Z249,Z3942,Z249,Z249⟩,(R u82 Z903 82),Z1646,Z2699⟩,⟨⟨(R u1 Z421 1),Z4018,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1088 18),(R Z1900 u109 109),Z3113⟩,⟨⟨Z594,Z4086,Z594,Z594⟩,Z1280,(R u98 Z2163 98),Z3539⟩,⟨⟨Z723,Z4165,Z723,Z723⟩,Z1442,(R u126 Z2371 126),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z748 u31 31) u47 47),(R u61 Z1454 61),(R u40 Z2446 40)⟩,⟨⟨Z287,Z3948,Z287,Z287⟩,(R u82 Z912 82),(R u34 (R u1 Z1668 1) 34),Z2732⟩,⟨⟨(R u65 Z440 65),Z4023,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1113 82),(R u40 (R u34 Z1917 34) 40),(R Z3123 u128 128)⟩,⟨⟨Z600,Z4093,Z600,Z600⟩,(R u18 Z1293 18),(R (R Z2193 u47 47) u59 59),Z3559⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,Z786,Z1503,Z2539⟩,⟨⟨Z318,Z3966,Z318,Z318⟩,Z963,(R u98 (R Z1745 u66 66) 98),(R u126 Z2793 126)⟩,⟨⟨(R Z509 u66 66),(R Z4040 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u95 Z1163 95),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3317⟩,⟨⟨Z620,Z4112,Z620,Z620⟩,(R u82 Z1332 82),Z2230,Z3619⟩⟩,⟨⟨⟨Z172,Z3909,Z172,Z172⟩,Z812,(R u126 Z1545 126),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z346,Z3983,Z346,Z346⟩,(R u82 Z1007 82),Z1792,Z2946⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,Z1202,Z2065,Z3395⟩,⟨⟨(R Z668 u109 109),(R Z4130 u109 109),(R Z668 u109 109),(R Z668 u109 109)⟩,(R Z1391 u123 123),Z2262,Z3691⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3928,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1628 u31 31) u64 64),Z2680⟩,⟨⟨(R Z401 u104 104),Z4004,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1065,(R u98 Z1841 98),(R u126 Z3003 126)⟩,⟨⟨Z559,Z4074,Z559,Z559⟩,Z1232,(R u34 Z2135 34),Z3489⟩,⟨⟨Z712,Z4149,Z712,Z712⟩,Z1427,Z2329,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u95 Z758 95),(R u61 Z1466 61),Z2474⟩,⟨⟨(R Z296 u66 66),Z3952,(R Z296 u66 66),(R Z296 u66 66)⟩,Z922,(R u98 (R u65 Z1694 65) 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4027,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1121 82),(R u98 Z1938 98),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z606,Z4097,Z606,Z606⟩,(R u18 Z1302 18),Z2200,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3896,(R u65 Z115 65),(R u65 Z115 65)⟩,Z790,(R Z1525 u62 62),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z328,Z3970,Z328,Z328⟩,Z967,Z1768,(R u40 Z2878 40)⟩,⟨⟨Z513,Z4044,Z513,Z513⟩,(R Z1178 u119 119),(R u40 Z2014 40),Z3323⟩,⟨⟨Z630,Z4117,Z630,Z630⟩,Z1349,Z2240,Z3639⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,Z817,(R u127 (R u95 Z1586 95) 127),Z2647⟩,⟨⟨Z352,Z3987,Z352,Z352⟩,(R u82 Z1011 82),Z1799,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z542,Z4061,Z542,Z542⟩,Z1217,Z2094,Z3434⟩,⟨⟨Z690,Z4135,Z690,Z690⟩,Z1399,Z2268,Z3719⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R u65 Z862 65) 82),(R u95 Z1633 95),Z2690⟩,⟨⟨(R Z405 u104 104),Z4009,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1074,Z1866,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z569,Z4079,Z569,Z569⟩,Z1251,(R u98 Z2151 98),Z3496⟩,⟨⟨Z716,Z4155,Z716,Z716⟩,Z1432,Z2338,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,Z778,(R u95 Z1476 95),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨⟨Z306,Z3957,Z306,Z306⟩,Z938,(R u98 Z1730 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z455,Z4031,Z455,Z455⟩,Z1141,(R Z1955 u104 104),(R u126 Z3221 126)⟩,⟨⟨Z612,Z4103,Z612,Z612⟩,(R u82 Z1316 82),(R Z2218 u111 111),Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,Z794,Z1534,Z2594⟩,⟨⟨Z332,Z3974,Z332,Z332⟩,(R u18 Z972 18),Z1778,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,Z1187,(R u40 Z2019 40),Z3328⟩,⟨⟨Z634,Z4121,Z634,Z634⟩,(R (R Z1367 u31 31) u59 59),Z2253,Z3649⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3919,(R Z190 u66 66),(R Z190 u66 66)⟩,Z821,(R u127 (R u95 Z1594 95) 127),Z2655⟩,⟨⟨Z380,Z3992,Z380,Z380⟩,Z1025,(R u40 (R u34 Z1811 34) 40),Z2965⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,Z1224,(R Z2115 u109 109),Z3452⟩,⟨⟨Z701,Z4139,Z701,Z701⟩,Z1404,Z2273,Z3733⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 (R Z900 u2 2) 18),(R u95 Z1640 95),Z2695⟩,⟨⟨(R u1 Z415 1),Z4013,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1081 18),Z1882,(R Z3097 u64 64)⟩,⟨⟨Z590,(R Z4083 u109 109),Z590,Z590⟩,Z1268,(R u98 Z2158 98),Z3521⟩,⟨⟨Z720,Z4160,Z720,Z720⟩,Z1438,Z2368,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z782,(R Z1498 u125 125),Z2513⟩,⟨⟨Z314,Z3962,Z314,Z314⟩,Z952,(R u98 Z1737 98),Z2782⟩,⟨⟨Z486,Z4036,Z486,Z486⟩,(R (R Z1155 u31 31) u55 55),(R (R Z1984 u47 47) u55 55),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z616,Z4108,Z616,Z616⟩,(R u82 Z1325 82),Z2223,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,Z805,(R u126 Z1539 126),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z341,Z3978,Z341,Z341⟩,(R u82 Z997 82),Z1782,Z2912⟩,⟨⟨Z528,Z4053,Z528,Z528⟩,Z1192,(R u40 Z2028 40),Z3339⟩,⟨⟨Z650,(R Z4126 u109 109),Z650,Z650⟩,(R u95 Z1372 95),Z2257,Z3683⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3924,(R u1 Z205 1),(R u1 Z205 1)⟩,Z826,(R u127 (R u95 Z1599 95) 127),Z2671⟩,⟨⟨Z385,(R Z3997 u109 109),Z385,Z385⟩,Z1057,(R u98 Z1828 98),Z2994⟩,⟨⟨Z554,Z4070,Z554,Z554⟩,Z1228,(R u34 Z2126 34),Z3464⟩,⟨⟨Z705,Z4145,Z705,Z705⟩,Z1412,(R u61 Z2293 61),Z3756⟩⟩,⟨⟨⟨Z275,Z3943,Z275,Z275⟩,(R u82 Z906 82),(R Z1658 u128 128),Z2700⟩,⟨⟨(R u1 Z423 1),Z4019,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1094 18),Z1901,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z595,Z4087,Z595,Z595⟩,Z1282,Z2166,Z3540⟩,⟨Z724,Z1443,(R u126 Z2374 126),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z749 u31 31) u47 47),(R u61 Z1456 61),(R u40 Z2450 40)⟩,⟨⟨Z288,Z3949,Z288,Z288⟩,(R u82 Z914 82),(R u34 (R u1 Z1669 1) 34),Z2733⟩,⟨⟨(R u65 Z441 65),(R Z4024 u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1114 82),(R u40 (R u34 Z1918 34) 40),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z603,Z4094,Z603,Z603⟩,(R u18 Z1296 18),(R (R Z2195 u47 47) u59 59),Z3560⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,Z787,Z1512,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z319,Z3967,Z319,Z319⟩,Z964,Z1746,(R u126 Z2794 126)⟩,⟨⟨(R Z510 u66 66),Z4041,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u95 Z1166 95),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3318⟩,⟨⟨Z621,(R Z4114 u109 109),Z621,Z621⟩,(R u82 Z1334 82),Z2231,Z3620⟩⟩,⟨⟨⟨Z173,Z3911,Z173,Z173⟩,Z814,(R u126 Z1546 126),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z347,Z3984,Z347,Z347⟩,(R u82 Z1008 82),Z1794,Z2947⟩,⟨⟨Z536,Z4058,Z536,Z536⟩,Z1212,Z2077,Z3418⟩,⟨⟨(R Z669 u109 109),(R Z4131 u109 109),(R Z669 u109 109),(R Z669 u109 109)⟩,Z1394,Z2265,Z3704⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3929,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1629 u31 31) u64 64),Z2681⟩,⟨⟨(R Z402 u104 104),Z4006,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1069,(R Z1850 u104 104),(R u126 Z3004 126)⟩,⟨⟨Z562,Z4075,Z562,Z562⟩,Z1233,(R u34 Z2137 34),Z3491⟩,⟨⟨Z713,Z4150,Z713,Z713⟩,Z1428,Z2330,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z767 95),(R u61 Z1467 61),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩,⟨⟨(R Z298 u66 66),Z3954,(R Z298 u66 66),(R Z298 u66 66)⟩,Z926,(R u98 (R u65 Z1695 65) 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4028,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1126,(R u98 Z1948 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z607,Z4098,Z607,Z607⟩,(R u18 Z1303 18),Z2205,Z3577⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3897,(R u65 Z117 65),(R u65 Z117 65)⟩,Z791,(R u126 Z1530 126),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z329,(R Z3971 u109 109),Z329,Z329⟩,Z969,Z1769,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z517,Z4045,Z517,Z517⟩,Z1182,(R u40 Z2016 40),Z3324⟩,⟨⟨Z631,Z4118,Z631,Z631⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3641⟩⟩,⟨⟨⟨Z185,Z3915,Z185,Z185⟩,Z818,(R u127 (R u95 Z1588 95) 127),Z2652⟩,⟨⟨Z353,Z3988,Z353,Z353⟩,(R u82 Z1012 82),(R u40 (R u34 Z1800 34) 40),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,Z1218,Z2100,Z3437⟩,⟨⟨Z693,Z4136,Z693,Z693⟩,Z1400,Z2269,Z3721⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R u65 Z864 65) 82),(R u95 Z1634 95),Z2691⟩,⟨⟨Z406,Z4010,Z406,Z406⟩,Z1075,Z1867,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z572,Z4080,Z572,Z572⟩,Z1260,(R u98 Z2152 98),Z3500⟩,⟨⟨Z717,Z4156,Z717,Z717⟩,Z1433,Z2342,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,Z779,Z1478,(R (R (R Z2486 u104 104) u111 111) u128 128)⟩,⟨⟨Z308,Z3958,Z308,Z308⟩,Z940,(R u98 Z1731 98),Z2753⟩,⟨⟨Z471,Z4032,Z471,Z471⟩,(R (R Z1151 u31 31) u55 55),Z1958,(R u126 Z3222 126)⟩,⟨⟨Z613,(R Z4104 u109 109),Z613,Z613⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,Z795,(R u126 Z1535 126),Z2604⟩,⟨⟨Z333,Z3975,Z333,Z333⟩,(R u18 Z981 18),Z1779,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z522,Z4050,Z522,Z522⟩,Z1189,(R u40 Z2020 40),Z3333⟩,⟨⟨Z643,Z4122,Z643,Z643⟩,(R u95 Z1368 95),Z2254,Z3651⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3921,(R Z191 u66 66),(R Z191 u66 66)⟩,Z822,(R u127 (R u95 Z1595 95) 127),Z2664⟩,⟨⟨Z381,Z3994,Z381,Z381⟩,Z1037,(R u40 (R u34 Z1812 34) 40),Z2968⟩,⟨⟨Z547,Z4067,Z547,Z547⟩,Z1225,Z2117,Z3460⟩,⟨⟨Z702,Z4142,Z702,Z702⟩,Z1406,Z2275,Z3735⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z901 82),Z1643,Z2696⟩,⟨⟨(R u1 Z417 1),Z4014,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1083 18),Z1888,Z3111⟩,⟨⟨Z592,(R Z4084 u109 109),Z592,Z592⟩,Z1274,(R u98 Z2160 98),Z3524⟩,⟨⟨Z721,Z4162,Z721,Z721⟩,Z1440,(R u126 Z2369 126),Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3863,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z783,Z1500,Z2525⟩,⟨⟨Z315,Z3963,Z315,Z315⟩,Z953,(R u98 Z1739 98),Z2783⟩,⟨⟨Z489,Z4037,Z489,Z489⟩,(R u95 Z1157 95),Z1997,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z617,Z4109,Z617,Z617⟩,(R u82 Z1328 82),Z2224,Z3616⟩⟩,⟨⟨⟨Z139,Z3906,Z139,Z139⟩,Z807,Z1540,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z342,Z3979,Z342,Z342⟩,(R u82 Z998 82),Z1789,(R u61 Z2917 61)⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,Z1197,(R u40 Z2031 40),Z3351⟩,⟨⟨Z652,(R Z4127 u109 109),Z652,Z652⟩,(R u95 Z1378 95),Z2258,Z3684⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3925,(R u1 Z206 1),(R u1 Z206 1)⟩,Z827,(R u95 Z1600 95),Z2673⟩,⟨⟨Z387,(R Z3998 u109 109),Z387,Z387⟩,Z1058,(R u98 Z1829 98),Z2995⟩,⟨⟨Z556,Z4071,Z556,Z556⟩,Z1229,(R u34 Z2131 34),Z3465⟩,⟨⟨Z706,Z4146,Z706,Z706⟩,Z1413,(R u61 Z2295 61),Z3758⟩⟩,⟨⟨⟨Z277,Z3944,Z277,Z277⟩,(R u82 Z907 82),Z1659,(R u61 Z2705 61)⟩,⟨⟨(R u1 Z426 1),Z4020,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1103 82),(R Z1903 u109 109),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z597,Z4090,Z597,Z597⟩,Z1285,Z2170,Z3542⟩,⟨Z729,Z1445,(R u126 Z2375 126),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z750 u31 31) u47 47),(R u61 Z1457 61),(R u40 Z2453 40)⟩,⟨⟨Z293,Z3950,Z293,Z293⟩,(R u82 (R Z916 u66 66) 82),(R u98 (R u65 Z1689 65) 98),Z2736⟩,⟨⟨(R u65 Z443 65),Z4025,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1115 82),(R u98 Z1936 98),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z604,Z4095,Z604,Z604⟩,(R u18 Z1297 18),(R (R Z2196 u47 47) u59 59),Z3561⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,Z788,Z1514,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z320,Z3968,Z320,Z320⟩,Z965,Z1754,Z2802⟩,⟨⟨(R Z511 u66 66),Z4042,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u95 Z1169 95),(R (R Z2010 u111 111) u119 119),Z3319⟩,⟨⟨Z622,Z4115,Z622,Z622⟩,Z1337,Z2233,Z3632⟩⟩,⟨⟨⟨Z175,Z3912,Z175,Z175⟩,Z815,Z1547,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z350,Z3985,Z350,Z350⟩,(R u82 Z1009 82),Z1795,Z2948⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,Z1214,Z2089,Z3424⟩,⟨⟨(R Z670 u109 109),Z4133,(R Z670 u109 109),(R Z670 u109 109)⟩,Z1395,Z2266,Z3706⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3930 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1630 u31 31) u64 64),Z2682⟩,⟨⟨(R Z403 u104 104),Z4007,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1070,Z1852,Z3015⟩,⟨⟨Z564,Z4076,Z564,Z564⟩,Z1235,(R u98 Z2145 98),Z3493⟩,⟨⟨Z714,Z4153,Z714,Z714⟩,Z1429,Z2331,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z772 u111 111),(R u95 Z1474 95),(R (R Z2483 u104 104) u111 111)⟩,⟨⟨Z300,Z3955,Z300,Z300⟩,Z935,(R u34 Z1720 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4029,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1129,(R u98 Z1949 98),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z610,Z4099,Z610,Z610⟩,(R u18 Z1306 18),Z2211,Z3578⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3899,(R u65 Z118 65),(R u65 Z118 65)⟩,Z792,Z1532,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z330,Z3972,Z330,Z330⟩,Z970,Z1770,Z2898⟩,⟨⟨Z518,Z4046,Z518,Z518⟩,Z1184,(R u40 Z2017 40),Z3325⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,(R (R Z1364 u31 31) u59 59),Z2250,Z3642⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,Z819,(R u127 (R u95 Z1589 95) 127),Z2653⟩,⟨⟨(R u40 Z362 40),Z3989,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1021,(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,Z1222,Z2106,Z3439⟩,⟨⟨Z694,Z4137,Z694,Z694⟩,Z1401,Z2270,Z3722⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 (R u65 Z866 65) 82),(R u95 Z1635 95),Z2692⟩,⟨⟨(R u1 Z411 1),Z4011,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,Z1877,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z586,Z4081,Z586,Z586⟩,Z1265,(R u98 Z2154 98),Z3506⟩,⟨⟨Z718,Z4158,Z718,Z718⟩,Z1436,(R Z2354 u62 62),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,Z780,Z1479,(R (R Z2487 u104 104) u128 128)⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,Z950,(R u98 Z1735 98),(R Z2778 u62 62)⟩,⟨⟨(R Z483 u2 2),Z4034,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1153 u31 31) u55 55),(R u40 Z1959 40),(R u126 Z3223 126)⟩,⟨⟨Z614,Z4105,Z614,Z614⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,Z796,(R u126 Z1536 126),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z335,Z3976,Z335,Z335⟩,(R u18 Z983 18),Z1780,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z524,Z4051,Z524,Z524⟩,Z1190,(R u40 Z2021 40),Z3335⟩,⟨⟨Z645,(R Z4124 u109 109),Z645,Z645⟩,Z1369,Z2255,Z3670⟩⟩,⟨⟨⟨Z194,Z3922,Z194,Z194⟩,Z823,(R u127 (R u95 Z1597 95) 127),Z2665⟩,⟨⟨Z382,Z3995,Z382,Z382⟩,Z1038,(R u34 Z1813 34),(R Z2990 u62 62)⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,Z1226,(R u34 Z2119 34),Z3462⟩,⟨⟨Z703,Z4143,Z703,Z703⟩,Z1407,(R u61 Z2282 61),Z3741⟩⟩,⟨⟨⟨Z244,Z3940,Z244,Z244⟩,(R u82 Z902 82),Z1644,Z2697⟩,⟨⟨(R u1 Z420 1),Z4017,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1087 18),Z1894,Z3112⟩,⟨⟨Z593,Z4085,Z593,Z593⟩,Z1277,(R u98 Z2161 98),Z3536⟩,⟨⟨Z722,Z4163,Z722,Z722⟩,Z1441,Z2370,Z3792⟩⟩⟩,⟨⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z784,Z1501,Z2537⟩,⟨⟨Z316,Z3964,Z316,Z316⟩,Z961,(R u98 Z1740 98),(R u126 Z2787 126)⟩,⟨⟨Z497,Z4038,Z497,Z497⟩,Z1158,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z618,Z4110,Z618,Z618⟩,(R u82 Z1329 82),Z2226,Z3617⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3907,(R Z164 u2 2),(R Z164 u2 2)⟩,Z808,(R u126 Z1541 126),Z2623⟩,⟨⟨Z344,Z3981,Z344,Z344⟩,(R u82 Z999 82),Z1790,(R u61 Z2919 61)⟩,⟨⟨Z530,(R Z4055 u109 109),Z530,Z530⟩,Z1199,(R u40 Z2033 40),Z3357⟩,⟨⟨(R Z666 u109 109),(R Z4128 u109 109),(R Z666 u109 109),(R Z666 u109 109)⟩,(R u95 Z1379 95),Z2259,Z3686⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3926,(R u1 Z211 1),(R u1 Z211 1)⟩,Z830,Z1606,Z2678⟩,⟨⟨Z391,Z3999,Z391,Z391⟩,Z1059,(R u98 Z1839 98),(R u126 Z2997 126)⟩,⟨⟨Z557,Z4072,Z557,Z557⟩,Z1230,(R u34 Z2132 34),Z3467⟩,⟨⟨Z707,Z4147,Z707,Z707⟩,Z1423,(R u61 Z2296 61),Z3760⟩⟩,⟨⟨⟨Z281,Z3945,Z281,Z281⟩,(R u82 Z909 82),(R u34 (R u1 Z1663 1) 34),(R u61 Z2709 61)⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1107 82),Z1905,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z598,Z4091,Z598,Z598⟩,Z1288,Z2174,Z3543⟩,⟨Z735,Z1446,(R Z2377 u109 109),Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
