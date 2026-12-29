import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 123708011454617) (lf 133056342933606) (lf 123708011454617) (lf 123708011454617)) (lf 1441187618913452064) (lf 133606435250403)) (node (node (lf 5301854215) (lf 10201096216) (lf 5301854215) (lf 5301854215)) (lf 102815948431499) (lf 1663051) (lf 132507057873101)) (node (node (lf 118207768879251) (lf 15436374118) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 8855446076609906966728) (lf 136905641107641)) (node (node (lf 837755303000948874) (lf 131954281152576) (lf 837755303000948874) (lf 837755303000948874)) (lf 136901614297241) (lf 119311441764505) (lf 3178789))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (lf 1482915) (lf 696393) (lf 1612345848116068390)) (node (node (lf 936845490254913672) (lf 102265050841116) (lf 936845490254913672) (lf 936845490254913672)) (lf 12684992683) (lf 100344827939109294114947084) (lf 1657386792259289136)) (node (node (lf 7896026205551422750854) (lf 11677679662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094074931) (lf 5973385299) (lf 745531)) (node (node (lf 121508719730829) (lf 13825163342) (lf 121508719730829) (lf 121508719730829)) (lf 3959840795) (lf 9150593986187843240088) (lf 3162419))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (lf 127005338443943) (lf 118211393167559) (lf 108807456308923179341512744)) (node (node (lf 14161207443) (lf 102265185058846) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 114363102478534) (lf 134706483716275)) (node (node (lf 119307817394325) (lf 123157516910646) (lf 119307817394325) (lf 119307817394325)) (lf 16443154581) (lf 16443482325) (lf 139104060407996)) (node (node (lf 35736342749213) (lf 133055269191766) (lf 35736342749213) (lf 35736342749213)) (lf 35738221912093) (lf 53332555767837) (lf 3522881))) (node (node (node (lf 112709673787531) (lf 9664413712) (lf 112709673787531) (lf 112709673787531)) (lf 11879653543) (lf 5973352521) (lf 1925227)) (node (node (lf 1237015) (lf 11678277678) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 123709085573325) (lf 139104664576181)) (node (node (lf 50029725442067) (lf 15369453626) (lf 50029725442067) (lf 50029725442067)) (lf 1515577) (lf 118761685926038) (lf 3211529)) (node (node (lf 53330676293657) (lf 131956428636256) (lf 53330676293657) (lf 53330676293657)) (lf 139100905906333) (lf 53332555800657) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 133056611369066) (lf 319523) (lf 319523)) (lf 12953559217) (lf 827491)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 129204361715851) (lf 129206509478091) (lf 139104396091597)) (node (node (lf 100615582834823) (lf 16107462768) (lf 100615582834823) (lf 100615582834823)) (lf 92487031319405306755432466) (lf 1728595) (lf 136905573990584)) (node (node (lf 85837127663781805736280084) (lf 13825065027) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288604825) (lf 136903762043081) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 1745097) (lf 128108608413863)) (node (node (lf 3422724115) (lf 10469720092) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 13758980237) (lf 132506789224625)) (node (node (lf 48932092846103) (lf 126455514972206) (lf 48932092846103) (lf 48932092846103)) (lf 7852204085) (lf 7852466261) (lf 8389566525)) (node (node (lf 8117414157133615939724) (lf 128656685744206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399648939) (lf 6241869907) (lf 3359031))) (node (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (lf 127005875364007) (lf 118210990497927) (lf 132506789404841)) (node (node (lf 7748434236364146507923) (lf 117658348077086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 13893189830) (lf 134156727894194)) (node (node (lf 6789122479188201341064) (lf 128655075131446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674501828630) (lf 1761367) (lf 3187075)) (node (node (lf 53328528793625) (lf 827482) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472891) (lf 139103322218709) (lf 3293509))) (node (node (node (lf 112710479126669) (lf 128652524994576) (lf 112710479126669) (lf 112710479126669)) (lf 12416589993) (lf 7047028745) (lf 130307900334283)) (node (node (lf 47830836387863) (lf 12483584058) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 132505178595529) (lf 139104664330421)) (node (node (lf 32437673615379) (lf 133053390143546) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558553) (lf 1777753) (lf 3375385)) (node (node (lf 123705863954585) (lf 15436914790) (lf 123705863954585) (lf 123705863954585)) (lf 1581239) (lf 1585320401323098144) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 136355548954736) (lf 1368227) (lf 1368227)) (lf 106115557171377) (lf 1876195)) (node (node (lf 114908697043081) (lf 131951596797976) (lf 114908697043081) (lf 114908697043081)) (lf 8633913990596238000266) (lf 128656686547147) (lf 8855504637150434525356)) (node (node (lf 118209782145171) (lf 16644333688) (lf 118209782145171) (lf 118209782145171)) (lf 133602810945683) (lf 102158438020455122562727954) (lf 1024107)) (node (node (lf 121506572230805) (lf 827459) (lf 121506572230805) (lf 121506572230805)) (lf 9150449853405433594024) (lf 123709622493337) (lf 3162411))) (node (node (node (lf 9740205152083120300038) (lf 3309941) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1368103) (lf 1876181) (lf 127558852591782)) (node (node (lf 5570256915) (lf 131951865233436) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486540) (lf 15906611405) (lf 132506722107568)) (node (node (lf 84122774184073) (lf 136351119769646) (lf 84122774184073) (lf 84122774184073)) (lf 12685058227) (lf 7852433429) (lf 68727329235005)) (node (node (lf 2214846487) (lf 138552290541646) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 6107586587) (lf 3522871))) (node (node (node (lf 11476770955) (lf 10939924496) (lf 11476770955) (lf 11476770955)) (lf 8486285992611741450374) (lf 127007486173319) (lf 136905372803273)) (node (node (lf 10182981059645553156114) (lf 15369224222) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62125695688721) (lf 62127843434569) (lf 68727597867123)) (node (node (lf 7969822190145161576584) (lf 138550679928886) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107957927) (lf 1540279456911376406) (lf 3285391)) (node (node (lf 18143888220177) (lf 16107044954) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021037) (lf 139103322218653) (lf 3162443))) (node (node (node (lf 3154255879) (lf 138548129792016) (lf 3154255879) (lf 3154255879)) (lf 15637881001) (lf 13490512009) (lf 129758144512202)) (node (node (lf 47830836371475) (lf 13825761358) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607913) (lf 132505178595473) (lf 2039929)) (node (node (lf 50031738740763) (lf 113262583201856) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023605) (lf 53332287348761) (lf 3244315)) (node (node (lf 88521223381137) (lf 16108003440) (lf 88521223381137) (lf 88521223381137)) (lf 1532079) (lf 123709622460577) (lf 3318163)))) (node (node (node (node (lf 188423) (lf 3244397) (lf 188423) (lf 188423)) (node (lf 434221) (lf 138555109113976) (lf 434221) (lf 434221)) (lf 581699) (lf 1892455)) (node (node (lf 792721505079361672) (lf 86871887822876) (lf 792721505079361672) (lf 792721505079361672)) (lf 4094042157) (lf 7315497035) (lf 62129454063665)) (node (node (lf 6715326495144419672198) (lf 105564793733166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6863008549520194945170) (lf 133605092909203) (lf 942171)) (node (node (lf 121508719763613) (lf 16241279043) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 136904298930329) (lf 3440943))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (lf 56628540137479) (lf 56630687948871) (lf 62129454243913)) (node (node (lf 12013707411) (lf 10603487262) (lf 12013707411) (lf 12013707411)) (lf 1360113478899417126) (lf 1695823) (lf 7852679219)) (node (node (lf 119307817394327) (lf 12214362166) (lf 119307817394327) (lf 119307817394327)) (lf 12416622741) (lf 14295916693) (lf 139104127525053)) (node (node (lf 87971601793174) (lf 15369683030) (lf 87971601793174) (lf 87971601793174)) (lf 35738222026781) (lf 53332555817037) (lf 3408193))) (node (node (node (lf 13624500363) (lf 105562780467216) (lf 13624500363) (lf 13624500363)) (lf 3288670247) (lf 1035945575462789254) (lf 9150666052579048063144)) (node (node (lf 117108525703317) (lf 133051511095326) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446929) (lf 62128917192781) (lf 139104933028083)) (node (node (lf 17044376608779) (lf 117660227125306) (lf 17044376608779) (lf 17044376608779)) (lf 12282388631) (lf 119311441649815) (lf 3449251)) (node (node (lf 53328528777233) (lf 15033213024) (lf 53328528777233) (lf 53328528777233)) (lf 106115557073053) (lf 1135030266232471708) (lf 3440975))) (node (node (node (lf 3154370571) (lf 95667712540696) (lf 3154370571) (lf 3154370571)) (lf 32438747504683) (lf 15638143177) (lf 129207784521898)) (node (node (lf 47832447049751) (lf 1335386) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497320616) (lf 132506252353737) (lf 1693419988130136120)) (node (node (lf 102814874558603) (lf 12885729344) (lf 102814874558603) (lf 102814874558603)) (lf 136901614297269) (lf 66526963769417) (lf 3440927)) (node (node (lf 123705863938193) (lf 16644874360) (lf 123705863938193) (lf 123705863938193)) (lf 1433759) (lf 123709823778976) (lf 3490145))))) (node (node (node (node (node (lf 548875) (lf 3309923) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 136354877866086) (lf 123708011454609) (lf 123708011454609)) (lf 1441187618913386528) (lf 1053968771944571042)) (node (node (lf 5301985287) (lf 113259898847256) (lf 5301985287) (lf 5301985287)) (lf 129205167038635) (lf 50033081294923) (lf 132507057873069)) (node (node (lf 87421443301511) (lf 15704342563) (lf 87421443301511) (lf 87421443301511)) (lf 32439284424723) (lf 8265082710607389065360) (lf 136904835801273)) (node (node (lf 837756402512576650) (lf 133053792796736) (lf 837756402512576650) (lf 837756402512576650)) (lf 106115288703129) (lf 123709622509769) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (lf 1417385) (lf 696397) (lf 1612345298024710182)) (node (node (lf 7674638256168252833928) (lf 105563585773596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218155) (lf 14027432139) (lf 132507057856721)) (node (node (lf 1253401) (lf 123156980039726) (lf 1253401) (lf 1253401)) (lf 3557187605) (lf 6241820755) (lf 2072701)) (node (node (lf 6936696433977169445004) (lf 123159127523406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107379) (lf 9150562459341049888920) (lf 3277107))) (node (node (node (lf 900812294115631238) (lf 3187075) (lf 900812294115631238) (lf 900812294115631238)) (lf 100616656707719) (lf 127007486189767) (lf 108807751456828358694338600)) (node (node (lf 12013756563) (lf 105563719991326) (lf 12013756563) (lf 12013756563)) (lf 96768768688294) (lf 114363102478534) (lf 134706483585203)) (node (node (lf 101715094446217) (lf 12214640694) (lf 101715094446217) (lf 101715094446217)) (lf 9002857885867424759956) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 53328528793629) (lf 136353804124246) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311901) (lf 68725987057741) (lf 3547567))) (node (node (node (lf 95118293049483) (lf 123154966773776) (lf 95118293049483) (lf 95118293049483)) (lf 12416524455) (lf 7047094345) (lf 7315742819)) (node (node (lf 17044108140563) (lf 12214255651) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849705) (lf 132505178595533) (lf 134706483601589)) (node (node (lf 32437539397643) (lf 126456320278586) (lf 32437539397643) (lf 32437539397643)) (lf 35737953558581) (lf 972895731106496662) (lf 3211535)) (node (node (lf 53330676293649) (lf 133055940280416) (lf 53330676293649) (lf 53330676293649)) (lf 7084401006900703232156) (lf 53332555800609) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 136355146301546) (lf 352291) (lf 352291)) (lf 12953559201) (lf 860261)) (node (node (lf 5436088337) (lf 15369175064) (lf 5436088337) (lf 5436088337)) (lf 129205167022219) (lf 113813212455051) (lf 139104396091565)) (node (node (lf 118207768879239) (lf 16241279011) (lf 118207768879239) (lf 118207768879239)) (lf 133602945179827) (lf 50033618231379) (lf 136904768684216)) (node (node (lf 121506840682651) (lf 14362001475) (lf 121506840682651) (lf 121506840682651)) (lf 136902151184553) (lf 119311441666201) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (lf 1876141) (lf 1876169) (lf 127558852821190)) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (lf 12684992653) (lf 14832771277) (lf 132506990739664)) (node (node (lf 84628054252200188107210772) (lf 128654538260526) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852236853) (lf 5973385237) (lf 8389500989)) (node (node (lf 8117414155484147122316) (lf 131955220676686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399648923) (lf 6241869899) (lf 3424567))) (node (node (node (lf 352267) (lf 83572547584016) (lf 352267) (lf 352267)) (lf 127005338427527) (lf 127007083520135) (lf 136904835915977)) (node (node (lf 1220629) (lf 10603937822) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 1712209) (lf 134156727763122)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674501730326) (lf 48934106587159) (lf 3195139)) (node (node (lf 35736342749201) (lf 1876058) (lf 35736342749201) (lf 35736342749201)) (lf 103916399665309) (lf 123709890928797) (lf 3342661))) (node (node (node (lf 918828891648401546) (lf 131951059927056) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653513) (lf 14027399367) (lf 130307900334251)) (node (node (lf 47830433718279) (lf 12885426211) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607917) (lf 114912858284177) (lf 9298276040563618513076)) (node (node (lf 50029859659795) (lf 136351925076026) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023607) (lf 53332287348821) (lf 3424537)) (node (node (lf 106113677910161) (lf 15704342629) (lf 106113677910161) (lf 106113677910161)) (lf 1581231) (lf 1585320401323032608) (lf 3539287)))) (node (node (node (node (lf 89070240874630) (lf 3309929) (lf 89070240874630) (lf 89070240874630)) (node (lf 1400995) (lf 138554572243056) (lf 1400995) (lf 1400995)) (lf 106115557171361) (lf 1908965)) (node (node (lf 114910844559501) (lf 133051108442136) (lf 114910844559501) (lf 114910844559501)) (lf 1417261) (lf 113263389532298) (lf 9298226494919463764140)) (node (node (lf 118208171532423) (lf 16912769148) (lf 118208171532423) (lf 118208171532423)) (lf 133603213631667) (lf 133605092925651) (lf 1024091)) (node (node (lf 121506572230797) (lf 15435874371) (lf 121506572230797) (lf 121506572230797)) (lf 9150449853405433594008) (lf 136903762026649) (lf 3244331))) (node (node (node (lf 84122371432583) (lf 3342709) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 125358554317000) (lf 127008761233574)) (node (node (lf 5570453523) (lf 133051376877596) (lf 5570453523) (lf 5570453523)) (lf 1433647) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 101715094462613) (lf 138550143057966) (lf 101715094462613) (lf 101715094462613)) (lf 12148170901) (lf 14564368595) (lf 139104664527069)) (node (node (lf 2080595991) (lf 14362034262) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 12765561280206010400794) (lf 3277117))) (node (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (lf 8486322021408760414342) (lf 127008023044231) (lf 136905372803241)) (node (node (lf 86321931657363) (lf 126454441230366) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446957) (lf 62128917192783) (lf 66528306159701)) (node (node (lf 7969822190145161560200) (lf 105565599039546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107957911) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 35736342732825) (lf 16241279066) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021021) (lf 139103053717661) (lf 3244363))) (node (node (node (lf 3154370577) (lf 85772107743256) (lf 3154370577) (lf 3154370577)) (lf 15637749897) (lf 14564335817) (lf 129758144512170)) (node (node (lf 47832446984211) (lf 14362001443) (lf 47832446984211) (lf 47832446984211)) (lf 132503030800529) (lf 132506252353741) (lf 66527500640313)) (node (node (lf 85232590957988797898440714) (lf 117660629778496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524816023593) (lf 66526426882121) (lf 3391773)) (node (node (lf 106113677893785) (lf 16241279077) (lf 106113677893785) (lf 106113677893785)) (lf 1532063) (lf 123709823844560) (lf 3375457)))) (node (node (node (node (lf 319495) (lf 3309933) (lf 319495) (lf 319495)) (lf 10773348927599370633250) (lf 614467) (lf 57731273252903)) (node (node (lf 936836693155217544) (lf 10940022812) (lf 936836693155217544) (lf 936836693155217544)) (lf 7315267629) (lf 6241787981) (lf 1657386792527921232)) (node (node (lf 7896026205551489900690) (lf 11677491246) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 8929043885775664726162) (lf 117661972979858) (lf 942139)) (node (node (lf 103914386137229) (lf 16643981379) (lf 103914386137229) (lf 103914386137229)) (lf 4094124083) (lf 136903761928345) (lf 3457327))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 88858040197222780681601030) (lf 56630151012359) (lf 62129454243881)) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (lf 97318524510375) (lf 44535523139655) (lf 64329148424243)) (node (node (lf 101715094462601) (lf 113261912113206) (lf 101715094462601) (lf 101715094462601)) (lf 16443187381) (lf 14832836821) (lf 139104597410012)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 68725987057755) (lf 3440961))) (node (node (node (lf 909820593553113227) (lf 9664225296) (lf 909820593553113227) (lf 909820593553113227)) (lf 3825606697) (lf 1646665) (lf 8855486620552901755048)) (node (node (lf 954862087250813074) (lf 136350046027806) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783085) (lf 62128917192777) (lf 136905641320661)) (node (node (lf 32437673631771) (lf 12482986042) (lf 32437673631771) (lf 32437673631771)) (lf 100617327796375) (lf 118211661586583) (lf 3482023)) (node (node (lf 53330676293661) (lf 15369764960) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 1135030266232406172) (lf 3457359))) (node (node (node (lf 5301854219) (lf 100065759117336) (lf 5301854219) (lf 5301854219)) (lf 90068884532266470469812234) (lf 14564270217) (lf 1941613)) (node (node (lf 47832446984199) (lf 15033172003) (lf 47832446984199) (lf 47832446984199)) (lf 8855234388183685070992) (lf 123709085524113) (lf 1693419987324829752)) (node (node (lf 711654513434574986) (lf 15369502784) (lf 711654513434574986) (lf 711654513434574986)) (lf 136902151184567) (lf 66526963769369) (lf 3473695)) (node (node (lf 123708011454621) (lf 16913309820) (lf 123708011454621) (lf 123708011454621)) (lf 864793395251757214) (lf 123709555343520) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3342691) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 7084274890716363292816) (lf 138553901154406) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1441187618644951072) (lf 1089997568963535010)) (node (node (lf 5301985311) (lf 117657945423896) (lf 5301985311) (lf 5301985311)) (lf 129204227498123) (lf 50033081278475) (lf 139104127639757)) (node (node (lf 100615985504407) (lf 15704809578) (lf 100615985504407) (lf 100615985504407)) (lf 63225878470707) (lf 8855378520966094717072) (lf 136905574121688)) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 136904298930391) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (lf 1482921) (lf 11953940565911115726914) (lf 128108608643271)) (node (node (lf 1204243) (lf 113260167282716) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 14832738507) (lf 132507057856689)) (node (node (lf 31338296188951) (lf 11677769774) (lf 31338296188951) (lf 31338296188951)) (lf 7852171315) (lf 7852433491) (lf 8389566573)) (node (node (lf 8117288054694580748428) (lf 15369617486) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107371) (lf 9150593986187843141784) (lf 3309875))) (node (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 113812943986823) (lf 136905372803303)) (node (node (lf 14161240211) (lf 10603749406) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 13960339658) (lf 133605898215603)) (node (node (lf 119309428007061) (lf 15369420854) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 18144022437905) (lf 138552827412566) (lf 18144022437905) (lf 18144022437905)) (lf 95509714816837451367415836) (lf 53332555702301) (lf 3178821))) (node (node (node (lf 112710479093899) (lf 15369109520) (lf 112710479093899) (lf 112710479093899)) (lf 11342766217) (lf 5436416009) (lf 7315742795)) (node (node (lf 17044108140551) (lf 12215148598) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607919) (lf 114912858316945) (lf 139104933028053)) (node (node (lf 50029725442059) (lf 128655343566906) (lf 50029725442059) (lf 50029725442059)) (lf 66524279136309) (lf 118761685827734) (lf 3277077)) (node (node (lf 88521357631633) (lf 136354475212896) (lf 88521357631633) (lf 88521357631633)) (lf 9298023808193998979228) (lf 53332287299617) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3506535) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 138554169589866) (lf 417827) (lf 417827)) (lf 12953526449) (lf 893029)) (node (node (lf 44533509398537) (lf 126454038577176) (lf 44533509398537) (lf 44533509398537)) (lf 6862972516324592599178) (lf 129206375243915) (lf 132507057627309)) (node (node (lf 118209782161559) (lf 16241680498) (lf 118209782161559) (lf 118209782161559)) (lf 102816485367955) (lf 63228026216531) (lf 1121530463204868280)) (node (node (lf 86322065875085) (lf 737347) (lf 86322065875085) (lf 86322065875085)) (lf 136901614182553) (lf 136903762043033) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (lf 1876149) (lf 1745101) (lf 127558852821158)) (node (node (lf 3422740499) (lf 15369207836) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 15906513101) (lf 132506990739632)) (node (node (lf 84628054252200188107210760) (lf 131953073193006) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7852171285) (lf 7852499029) (lf 8389369917)) (node (node (lf 8117414157133615890572) (lf 133054732320846) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12550824107) (lf 51133398212635) (lf 3473719))) (node (node (node (lf 614411) (lf 85771570872336) (lf 614411) (lf 614411)) (lf 127005875298439) (lf 127008023109831) (lf 136904835915945)) (node (node (lf 15944596496403) (lf 123155906297886) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622097) (lf 62127843434573) (lf 133605831098546)) (node (node (lf 7969822190145161576596) (lf 133053121708086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396146124410372118) (lf 1540279456911474758) (lf 3227907)) (node (node (lf 53328528793617) (lf 15435874394) (lf 53328528793617) (lf 53328528793617)) (lf 139100906021045) (lf 139103322218701) (lf 3162439))) (node (node (node (lf 918828892453707914) (lf 133050571571216) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637815465) (lf 14564270279) (lf 130307900137643)) (node (node (lf 47832447000599) (lf 12886237248) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833297) (lf 132506252353743) (lf 9150688575524852891828)) (node (node (lf 32437673615371) (lf 138550948364346) (lf 32437673615371) (lf 32437673615371)) (lf 66524279136297) (lf 66526426882133) (lf 3490073)) (node (node (lf 123705863954577) (lf 15705350250) (lf 123705863954577) (lf 123705863954577)) (lf 1581215) (lf 1585320401054597152) (lf 3359067)))) (node (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 136355683172466) (lf 1466531) (lf 1466531)) (lf 106115557105825) (lf 1941733)) (node (node (lf 114910844559497) (lf 136349643374616) (lf 114910844559497) (lf 114910844559497)) (lf 4094009387) (lf 128656552321162) (lf 9298240007367613317292)) (node (node (lf 118209782210711) (lf 100067235512366) (lf 118209782210711) (lf 118209782210711)) (lf 133602945163411) (lf 118211795902611) (lf 1024059)) (node (node (lf 103914654638221) (lf 15704342595) (lf 103914654638221) (lf 103914654638221)) (lf 9150449853405433495704) (lf 136904298930377) (lf 3309867))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (lf 56628540153895) (lf 1630279) (lf 1908841)) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 15906480269) (lf 1990771)) (node (node (lf 119307280507029) (lf 102266795671606) (lf 119307280507029) (lf 119307280507029)) (lf 16443154611) (lf 14832804051) (lf 139104664527037)) (node (node (lf 1288047087694594070) (lf 123159664394326) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 35738222026805) (lf 1810525) (lf 3350935))) (node (node (node (lf 11476885643) (lf 100065222246416) (lf 11476885643) (lf 11476885643)) (lf 8486322024707295297670) (lf 963883583378350214) (lf 132506789159081)) (node (node (lf 117108257235091) (lf 128653464518686) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 53331750412305) (lf 66528306159669)) (node (node (lf 1269787) (lf 12482797626) (lf 1269787) (lf 1269787)) (lf 12416639143) (lf 119311441748167) (lf 3326211)) (node (node (lf 53328528777241) (lf 16643981402) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 139103053652125) (lf 3375437))) (node (node (node (lf 5301854225) (lf 86871619387416) (lf 5301854225) (lf 5301854225)) (lf 8560118009301034123400) (lf 15638077641) (lf 129758144315562)) (node (node (lf 30238650327047) (lf 14362632278) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607889) (lf 123709085556881) (lf 1693419988130267224)) (node (node (lf 87421711769739) (lf 12885639232) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023577) (lf 66526426882073) (lf 3522845)) (node (node (lf 123705863938201) (lf 16242221170) (lf 123705863938201) (lf 123705863938201)) (lf 1499311) (lf 1013430876934635680) (lf 3440993)))) (node (node (node (node (lf 581639) (lf 3342701) (lf 581639) (lf 581639)) (lf 1384611) (lf 680003) (lf 1612345848116297798)) (node (node (lf 936845489248239752) (lf 95667980976156) (lf 936845489248239752) (lf 936845489248239752)) (lf 7315365933) (lf 7315529805) (lf 1657386792527921200)) (node (node (lf 7896026202252887867526) (lf 113261375242286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482805) (lf 133055135768722) (lf 876635)) (node (node (lf 121506572181645) (lf 16912449603) (lf 121506572181645) (lf 121506572181645)) (lf 4094124059) (lf 9150593986187843240136) (lf 3506479))) (node (node (node (lf 110511187435657) (lf 3473785) (lf 110511187435657) (lf 110511187435657)) (lf 88859811084653856798556166) (lf 98530627489893313900199942) (lf 66527500755017)) (node (node (lf 10403111059) (lf 95668115193886) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1504246261309063238) (lf 7718199347)) (node (node (lf 119307280507017) (lf 117659958689846) (lf 119307280507017) (lf 119307280507017)) (lf 12685058197) (lf 16443449557) (lf 139104597409980)) (node (node (lf 18144022470681) (lf 128657222615126) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860061) (lf 53332555816989) (lf 3473729))) (node (node (node (lf 42333143965709) (lf 113259361976336) (lf 42333143965709) (lf 42333143965709)) (lf 7046832169) (lf 5436416071) (lf 9150634525732254580904)) (node (node (lf 954862087519248530) (lf 138549069316126) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849709) (lf 62128917192721) (lf 136905641320629)) (node (node (lf 50029859676187) (lf 123157785346106) (lf 50029859676187) (lf 50029859676187)) (lf 12282290327) (lf 118761685926086) (lf 3514795)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472861) (lf 1135028616360984732) (lf 3490127))) (node (node (node (lf 5301985291) (lf 102264782405656) (lf 5301985291) (lf 5301985291)) (lf 102816082665643) (lf 15638012041) (lf 110016824868412175078228012)) (node (node (lf 87421443301523) (lf 15033720928) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 132505178546321) (lf 136905641238745)) (node (node (lf 837756402579759250) (lf 126456722931776) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 123709622509781) (lf 3490079)) (node (node (lf 106113677861009) (lf 128658296356966) (lf 106113677861009) (lf 106113677861009)) (lf 1581121) (lf 1859683) (lf 3539297))))) (node (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773784) (lf 131957099724906) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953559225) (lf 1089999767986790562)) (node (node (lf 9961593097067841011718) (lf 10201284632) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 129205167055019) (lf 99740291233316286277107722) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 16107044899) (lf 118208171548823) (lf 118208171548823)) (lf 63225610002451) (lf 8855446076609772716176) (lf 136905574121656)) (node (node (lf 51131384569877) (lf 138551351017536) (lf 51131384569877) (lf 51131384569877)) (lf 136901614280857) (lf 123709622509721) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 1876137) (lf 1679561) (lf 128108608643239)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 15906480331) (lf 132507057660081)) (node (node (lf 48930482233367) (lf 15369355310) (lf 48930482233367) (lf 48930482233367)) (lf 4094107701) (lf 6241853525) (lf 8389566557)) (node (node (lf 8117414157133615939732) (lf 126457662455886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107355) (lf 9150593986187708924056) (lf 3326259))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (lf 127004935774343) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 14161436819) (lf 113260301500446) (lf 14161436819) (lf 14161436819)) (lf 35737416622125) (lf 13960339654) (lf 134156727894226)) (node (node (lf 119309428007049) (lf 126456051843126) (lf 119309428007049) (lf 119309428007049)) (lf 1396146674501828646) (lf 9003002018649834406036) (lf 3162371)) (node (node (lf 35736342749209) (lf 15033172058) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 68725987057693) (lf 3227973))) (node (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 7047159881) (lf 7315742763)) (node (node (lf 30238650343447) (lf 12482723875) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 123709085573321) (lf 139104933028021)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 118211594469526) (lf 3293461)) (node (node (lf 88521357598865) (lf 138553498501216) (lf 88521357598865) (lf 88521357598865)) (lf 1581243) (lf 1585320401323098192) (lf 3473751)))) (node (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (node (lf 811043) (lf 133057014022256) (lf 811043) (lf 811043)) (lf 12953460897) (lf 958565)) (node (node (lf 97316510998665) (lf 128653061865496) (lf 97316510998665) (lf 97316510998665)) (lf 8633859947400709554314) (lf 129206509461643) (lf 139104127393965)) (node (node (lf 118208171532435) (lf 16643981347) (lf 118208171532435) (lf 118208171532435)) (lf 133603213615283) (lf 50033618214931) (lf 1024115)) (node (node (lf 103914386186389) (lf 15033172035) (lf 103914386186389) (lf 103914386186389)) (lf 7084382990303170461848) (lf 136904298930389) (lf 3326247))) (node (node (node (lf 891803995751907463) (lf 3277173) (lf 891803995751907463) (lf 891803995751907463)) (lf 1026919682631073954) (lf 1876173) (lf 1044962122311188646)) (node (node (lf 3422773267) (lf 128653330300956) (lf 3422773267) (lf 3422773267)) (lf 15906218125) (lf 14027432077) (lf 132506990543024)) (node (node (lf 88520954929301) (lf 133052584837166) (lf 88520954929301) (lf 88520954929301)) (lf 12416622771) (lf 6241820693) (lf 68727329366077)) (node (node (lf 1302559) (lf 136353267253326) (lf 1302559) (lf 1302559)) (lf 12550824091) (lf 6241869851) (lf 3506487))) (node (node (node (lf 10403029131) (lf 86871082516496) (lf 10403029131) (lf 10403029131)) (lf 6715398561535624495238) (lf 118211393151111) (lf 128108608430249)) (node (node (lf 29139004497941) (lf 10604027934) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 53331750412361) (lf 2007157)) (node (node (lf 7969822186296669536392) (lf 136351656640566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639155) (lf 1540279456911474710) (lf 3260675)) (node (node (lf 53330676293663) (lf 15704342618) (lf 53330676293663) (lf 53330676293663)) (lf 103916399599773) (lf 123709890863261) (lf 3293511))) (node (node (node (lf 3154255883) (lf 136349106503696) (lf 3154255883) (lf 3154255883)) (lf 12416524425) (lf 15638012103) (lf 129207851638955)) (node (node (lf 30238650327059) (lf 548899) (lf 30238650327059) (lf 30238650327059)) (lf 106114751733905) (lf 123709085573265) (lf 9298276040562678857908)) (node (node (lf 50029859659787) (lf 12885450816) (lf 50029859659787) (lf 50029859659787)) (lf 66524279136281) (lf 66526963769431) (lf 3522841)) (node (node (lf 123708011454623) (lf 16107044965) (lf 123708011454623) (lf 123708011454623)) (lf 1532087) (lf 123709890896033) (lf 3539291)))) (node (node (node (node (lf 73735) (lf 3178861) (lf 73735) (lf 73735)) (node (lf 1859747) (lf 138554706460786) (lf 1859747) (lf 1859747)) (lf 869298094524989600) (lf 2007269)) (node (node (lf 114910844690577) (lf 138548666662936) (lf 114910844690577) (lf 114910844690577)) (lf 7315234859) (lf 1679437) (lf 1974385)) (node (node (lf 118209782145159) (lf 102266258800686) (lf 118209782145159) (lf 118209782145159)) (lf 133603213598867) (lf 133604958691475) (lf 942187)) (node (node (lf 121506840682637) (lf 16107044931) (lf 121506840682637) (lf 121506840682637)) (lf 9150449853405299277976) (lf 123709622395033) (lf 3359023))) (node (node (node (lf 92919001325703) (lf 3375481) (lf 92919001325703) (lf 92919001325703)) (lf 56628540203047) (lf 56630687899719) (lf 66528037642343)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 8707854109071898132620) (lf 7852679267)) (node (node (lf 101715631349911) (lf 105565330604086) (lf 101715631349911) (lf 101715631349911)) (lf 12685090997) (lf 16443416787) (lf 139104664395965)) (node (node (lf 10805829783) (lf 14362124374) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 53332555817045) (lf 3375425))) (node (node (node (lf 13624369291) (lf 102264245534736) (lf 13624369291) (lf 13624369291)) (lf 1384489) (lf 1035941177416278150) (lf 136904835670185)) (node (node (lf 99516339658901) (lf 131951999451166) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 62127843434513) (lf 112434676543674628493180980)) (node (node (lf 17044376608787) (lf 113262180548666) (lf 17044376608787) (lf 17044376608787)) (lf 12282388647) (lf 119311441748119) (lf 3350935)) (node (node (lf 35736342732817) (lf 16912449626) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472885) (lf 1008927826794610844) (lf 3359055))) (node (node (node (lf 5301985297) (lf 10939990040) (lf 5301985297) (lf 5301985297)) (lf 1400875) (lf 14027399305) (lf 1062978719843958954)) (node (node (lf 47830836371463) (lf 737315) (lf 47830836371463) (lf 47830836371463)) (lf 7084346957107568115856) (lf 132505178579089) (lf 1693419988130267192)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 66526963769429) (lf 3359007)) (node (node (lf 106113677893777) (lf 16643981413) (lf 106113677893777) (lf 106113677893777)) (lf 1499295) (lf 123709823844512) (lf 3473761)))) (node (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 811075) (lf 1612345848116297766)) (node (node (lf 936845490254913676) (lf 100066027552796) (lf 936845490254913676) (lf 936845490254913676)) (lf 11879686315) (lf 7315628109) (lf 1657386792527724592)) (node (node (lf 7896026205551489900678) (lf 117659421818926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3825639475) (lf 1744981) (lf 876603)) (node (node (lf 121508719730837) (lf 117661569302606) (lf 121508719730837) (lf 121508719730837)) (lf 3959840811) (lf 8265118743802991411352) (lf 3522863))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (lf 96218610196615) (lf 98531217785703672605851654) (lf 66528037642313)) (node (node (lf 12013723795) (lf 100066161770526) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 114912858300615) (lf 134706483716307)) (node (node (lf 119309428007063) (lf 12214550582) (lf 119309428007063) (lf 119309428007063)) (lf 16443220149) (lf 14564368533) (lf 139104597278908)) (node (node (lf 18144022470673) (lf 131955757547606) (lf 18144022470673) (lf 18144022470673)) (lf 35738221977629) (lf 68725718605853) (lf 3506497))) (node (node (node (lf 86321394720907) (lf 117657408552976) (lf 86321394720907) (lf 86321394720907)) (lf 7046897705) (lf 5973286983) (lf 9150666052578913616040)) (node (node (lf 954862087519273109) (lf 11677319203) (lf 954862087519273109) (lf 954862087519273109)) (lf 106114751783081) (lf 101553310987325458780586000) (lf 139104664576213)) (node (node (lf 32437539397651) (lf 12483076154) (lf 32437539397651) (lf 32437539397651)) (lf 828762948696850582) (lf 972895731106496662) (lf 3547567)) (node (node (lf 53328528744465) (lf 128657893703776) (lf 53328528744465) (lf 53328528744465)) (lf 139100905971869) (lf 1843297) (lf 3244369))) (node (node (node (lf 3154370567) (lf 105563317338136) (lf 3154370567) (lf 3154370567)) (lf 129204361732267) (lf 8560262142083443769480) (lf 139104396091627)) (node (node (lf 100615582834835) (lf 1876131) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497287824) (lf 132506252353681) (lf 136905641238713)) (node (node (lf 837756402579759242) (lf 128655746220096) (lf 837756402579759242) (lf 837756402579759242)) (lf 136901614297257) (lf 136903762043093) (lf 3522847)) (node (node (lf 123705863905425) (lf 131956831289446) (lf 123705863905425) (lf 123705863905425)) (lf 1441187618913452080) (lf 106994141370980030466244642) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2462306c60d0cf9 0x216250dc2d105b2 0x286e50d8853059e 0x10ca50ec4d30979) (w 0x132c2624a1f88e6 0x132423584c49443 0x289650d86a09447 0x1dda513c849100d)) (q (w 0x28a63db87779092 0x18dc4f24a2b836a 0x15ec4464a2d93ba 0x1eda518c637145f) (w 0x15ec4484a339092 0x6d251aca1113c2 0x13942624a3782e2 0x1f063af87c09473))) (q (q (w 0x28bc4ee4a3b880a 0x20ec41c4a2f9406 0x1bdc51fc7bb147b 0x208a521c4051483) (w 0x1012522c8391076 0x11cc2d34a4785b2 0x292e300862a9493 0x10ca526c475098d)) (q (w 0x21243cb4a4f8b16 0x20e441d87f494a3 0x1be452ac5ed14a7 0x29660e785ec94af) (w 0x1fca52dc6370de9 0x212441b4a5d8eee 0x1d6441c86f894bf 0x298e42487f294c3)))) (q (q (q (w 0x1874532ca27106d 0x1e22533c63714b6 0x109410d87c90fe2 0x29ae3ad880a94d3) (w 0x1ea23cbca330f2d 0x10d42644a5f94be 0x29be133865e94db 0x287a538c44f0991)) (q (w 0x29d62638a738946 0x208253bc4a3098d 0x13ac2194a799092 0x1d7c3bf4a7b89ca) (w 0x29fe41a881894fb 0x2a0610d867d0f0a 0x109433e8a7f0f8d 0x2a0e11b82b894ff))) (q (q (w 0x1012542c4cb098d 0x16f44584a87859e 0x10d42634a8993a2 0x22f414388c09517) (w 0x2a3e53d84c0951b 0x256a548c10b0ac9 0x1322549c71d0e3e 0x18dc5124a7594ea)) (q (w 0x73c0e58862944b 0x17b437986a0952b 0x1edc3f98821080a 0x85418b80128de7) (w 0x26cc22689cc952f 0x2a6e27784c69533 0xd1a3d0c8430f41 0xcec3774a9d86d6))))) (q (q (q (q (w 0x11ac2398564953f 0x2a8e53c88069543 0x138c2194aa58d36 0xc62553c46b08ae) (w 0xa8c39e4aa9865e 0x19fc3554aab8542 0x1f1e41a87c6955b 0x1b2a557c58d0e15)) (q (w 0xf1c4b64ab18db2 0xe0c1174ab3930e 0x2ade2cb85fa956b 0x2acc1ee83d312a5) (w 0x2ae627685fa9567 0x22f255dc6510e09 0x4a55ec3ed07d6 0xd840a94abf91ea))) (q (q (w 0x2b0e1be81489583 0x1efc562c7fb0ff1 0x100c564c5eb158f 0x1f6e41387da9597) (w 0x1f72566c4f90bf5 0x1d643d547dd8ff6 0x2b3e52e85ea8f57 0x25b23f6c8490fd9)) (q (w 0x4a568c95b0e26 0x5dc0bc88f991f2 0x244c0094ad392b6 0x23b6476801295ab) (w 0x4a47ec8fd0025 0x139c21948e991d2 0x17dc2fd85cd0b92 0x2b6622684c095af)))) (q (q (q (w 0x10cc2e684e10bf1 0x2b6e56b85970b22 0x2b762e685c90865 0x293a55ac3891569) (w 0x2b1c2014a4f8b02 0x272c56d89a095bf 0x1e6e3ad879a95c3 0x185430b83e30e79)) (q (w 0xd2a571c22b045a 0x340be4ae586c2 0x1384219417d82fe 0x10cc47f801282ff) (w 0x2b9e42487a891ff 0x1be2574ca5f0695 0x2b9c3db4aeb947e 0x1eba577c34b15db))) (q (q (w 0x1df41a58af18eba 0x185430b873a95e7 0x1f9641d87e495eb 0x2be62a88af78ef2) (w 0x20dc57dc8490fc5 0x2bfe3d5877895fb 0x1e7a472c8e50025 0xdac4e1475f8ebe)) (q (w 0x253a3cfc973127a 0x2c064a0893d0ade 0x1df2581cafb0fe5 0x2b2c466477d8eba) (w 0x28cc3f14b059186 0x25dc1b589e49467 0x1fe42f54b079282 0x2b6c4a8475d8eba)))))) (q (q (q (q (q (w 0x1e8a584c9451276 0x1d463c383090ea2 0x23d64dc88f5045d 0x1cf2585c7c50849) (w 0x8ba586c6150c2e 0x1e2a489c9fb1226 0x1c223abc21b0eae 0x185c364478b8db2)) (q (w 0xa1c33a4b0f8c22 0x2c4e36c86c89623 0x1f5a58ac6010ce5 0x2c663f98b179092) (w 0x131a58dc44d098d 0x20243104b1d8882 0x2c8636c8704963f 0x26ea3acc759163d))) (q (q (w 0x1aba58fc9bf0c8a 0x19243184b238d12 0x29ac3f34b258482 0x150c0cf80dc964f) (w 0x1c844e7433d867a 0x1f62594ca9312ca 0x13842624b2b9076 0x2cbe31b8620965b)) (q (w 0x4a598c8e10025 0x2a9c35848f191e2 0x160428a85609667 0x9461088250966b) (w 0x2cde13082670d61 0x1abc35684750cb9 0x184c30b87069673 0x11cc23c86b09677)))) (q (q (q (w 0x2cfe3ad8824967b 0x2d0602b86750c0d 0x2d0e48f856f1261 0x22ac4f385bf138d) (w 0xa8415686748b7f 0x18542568694968b 0x1a6c52286fa968f 0x2d2e22884c69693)) (q (w 0xe4e1ca82250725 0x2621cac2cd0809 0x113c2634b4d80a2 0x88c1148390969f) (w 0x2d4e11b89cc96a3 0x9c423f4b55927e 0x1a4e30a869296af 0x1e045acc8430e8d))) (q (q (w 0x1bda5adc21b000a 0x1b4c37c4b5d8c6a 0x2d7e2bd86f88da7 0x1d1e3a487470009) (w 0x131a3a4c46b08b1 0x297c37d4b618056 0x1d242624b638696 0xdac44a47498992)) (q (w 0xdac48c4b6586d2 0x13a42194b67922a 0x2dae1b786f896d3 0x188a5afc36f16bd) (w 0x18443024b6d846e 0x1d6c3d64605842e 0x2dc61b5840496df 0x19ca5b9c6370df5))))) (q (q (q (q (w 0x29e43eb4b758cfe 0x1d6e3ad87bc94f3 0x20925bbc6cf0e75 0x2de6202875b8eb6) (w 0x2dee36783b30e7d 0x230a5bec67f0e75 0x2bb41a44b7f86d6 0x2dda5c1c4011703)) (q (w 0x1cc4314b858cf6 0xcfc39d4b87919a 0x2dbc4054b898e82 0x2dbe367873c9017) (w 0xbbc04c4b8b8cf6 0x2e3e27484c6971b 0x1aaa5c8c67b0e81 0x15043a04b938c8e))) (q (q (w 0x1f4642187d0972b 0x1cfa5cbc4ed0be5 0x1b9439f4b998792 0x24b4166886a9737) (w 0x2e7e15982cf173b 0x1c125ceca1b1739 0x2bec4104ba18c6a 0x2e961b789849747)) (q (w 0x139c5d3c443098d 0x11042be84329753 0x15925d5c5670ac2 0x2ebe2c18bad8882) (w 0x14d42f984bf0ac9 0x2ebc5d584330a66 0x2ece03b88589763 0x13225dac83b1011)))) (q (q (q (w 0x2ba437b4bb7889a 0x2ee629d843295d3 0x2eee2558aa10ac2 0x25c25dec4750be5) (w 0x9b432e4bbf80ee 0x10ca5e0c6ab0d5e 0x160c2194bc38a7a 0xa941f14bc58afa)) (q (w 0x2f262278566978f 0x10ca5e5c5950865 0x88c1cb4bcd88da 0x2f3e532861e872f) (w 0x1be25e8c5350865 0x88c17e4bd38aea 0x6dc2fb42fd85fe 0x2f5602b84c485ff))) (q (q (w 0x202e310880b0695 0x196a5ebc32f071d 0x2f66382870904e2 0x131a17fc53505fd) (w 0x139c0bf4bdb88da 0x21de43b801282ff 0x1a825eec7ab0691 0x2d643e24bdf9046)) (q (w 0x1bba5acc425000a 0x68a5f0c737067e 0x4a5f1c06307b2 0x13e4219421d843a) (w 0x2f9e23a843297cb 0x17da5f4c5fd0d91 0x17da5f5c5fb0956 0x1cea5f6c5f908e6))))))) (q (q (q (q (q (q (w 0xda443c4bef8a7a 0xcfc1f24bf1922a 0x184430143e58e6e 0x89c01f84328c07) (w 0x2b7e56f85e8807f 0x17662ec842d0bb5 0x20a22edc4dd0bd9 0x293c5484bf38ff6)) (q (w 0x2fd62a086c69523 0x1c125fbc5710bd1 0x146c5fcc6570b12 0x1c225fdc5350866) (w 0x15825fec70504e2 0x10125ffc56708da 0x1cc42a4c0195da 0x24ca602c9151807))) (q (q (w 0x1b3c3988c078e7e 0x1d4410d4c098b6a 0x302e19286b90ea3 0x272606c72113a1) (w 0x1cf2607c4ab0966 0x2bdc2a74c11874a 0x29742f44c13836a 0x6d260bc1b5182b)) (q (w 0x13d42fc4c1981d2 0x12145ac4c1b8406 0x11ac3184c1d8906 0x18043634c1f88ea) (w 0xcdc156822e9843 0x308e3848bfd0e76 0x10021e1c3c30801 0x7e42824c2595d6)))) (q (q (q (w 0x10b421485f30bee 0x18d436786f4984f 0x1ab2614c62b0d8e 0x11c40224c2b85e2) (w 0x19143584045804e 0x30be58185ec985b 0x1f1c3ef4c318aa2 0x2d6226fc4df084a)) (q (w 0x10ca3e3c50f0a16 0x1ac23efc5970b22 0x101437d82c50c6a 0x163c5e54c3386ea) (w 0x2f962798be49797 0x6d252eca5d0bd9 0x295437d4c3582b6 0x21ca52ac6370af6))) (q (q (w 0x159a61bc84b037e 0x9bc0214c39889a 0x122434286709877 0x2fce5f987f8987b) (w 0x248261fc3130d91 0x2c6425e4c418e26 0x2bc43f44b198bda 0x7fc03a885295e3)) (q (w 0x311657f83489887 0x8ba623c67f1265 0x2f641978c498d06 0x24b2625c70917fa) (w 0x16c42a74c47988e 0x1dfc3f18c4d836a 0x1ff43f987c31092 0x6d2627c0f90eff))))) (q (q (q (q (w 0x134c34d4a5d94ba 0x2be657c81b498a3 0x18dc6234c5381f2 0x311e406861d0e26) (w 0x91462ac6490c59 0x3166130825098af 0x316e40185ff0c39 0x227262ec721122d)) (q (w 0x16ec2de893307a6 0x16d42dd8c0718bf 0x313e62785e8980f 0x1b7c630c7131265) (w 0x1f2e3e5842498c7 0x4940dd814d10f1 0x31960198148824b 0x8bc34a824718a9))) (q (q (w 0x319e1f78c5c98ab 0x21e2634c3751231 0xc4c62e4c6b821a 0x2f62637c6cb18db) (w 0x31261878bfd1892 0x2fc6248aa90e11 0x1b6c2bf86cb0ac2 0x31c626585f29893)) (q (w 0x18dc30e8a650df5 0x1ea2639c929125a 0xd242f48a6394c6 0x31de55e891898eb) (w 0x31cc63cc67f18c1 0xdbc2b3843518f7 0x31f42ac84c898fb 0x24542b4858110f2)))) (q (q (q (w 0x31f663186c70bfa 0x31fe63983e716cd 0x24645b381cf18e9 0x24cc2dd83e7122a) (w 0x22f462e8c7f0cfe 0xdbc63d4c758602 0x245463a810710f2 0x1584070855d086a)) (q (w 0x2084510869a98eb 0x18dc30e88071092 0x31fe494867b125a 0x1fcc640c4cb0bd5) (w 0xd243d48849098a 0x245448c8b67039e 0x105c17a80428f53 0x151c2ec81f302a6))) (q (q (w 0xc6411283330662 0x16ec3d48ab507ce 0x31fc33f86831266 0x15ec43c8107117a) (w 0x10d407080bf18ea 0x177c63e855d0ac2 0x1b2c18086c70bfa 0x249c624893118c6)) (q (w 0x17664908c6711c2 0x13123d4c20115b5 0x2a9430e4ab589da 0x24b463ac637154b) (w 0x10d426284cb09da 0x17644918bc50aba 0x24c463186c70bfa 0x249c4708c671892)))))) (q (q (q (q (q (w 0x2484494842d0cf6 0x7246038c4e8bb3 0x1c12624c8bd18ba 0x11642644c4f8d46) (w 0x134c5a445d98bb2 0x31e44964b498c6e 0x24541b78b4918cf 0x24c463688790cf6)) (q (w 0x16042bf89230d96 0x15742b48bc50a7a 0x31f6494842d124e 0x31fe43c859317b1) (w 0x2f62624c9271892 0x249c6248c838ad2 0x3b40f08c309893 0x10e44938c7f190b))) (q (q (w 0x1b6c48a892d09a6 0x2af448c8c831252 0x1b6c4938c49035e 0x31fe6368c79122a) (w 0x31fc491858f1895 0x249c47086db0d96 0x18dc2698aa49897 0x1fa63fd87e898ff)) (q (w 0x311e07c8551188e 0x10e4641cc7f18cd 0x17f46414c878cf6 0x19ec21c8c630d8e) (w 0x32261458a969907 0x320e4988c83123d 0x311c55e8b6718f5 0x245463186c70bfa)))) (q (q (q (w 0x311e494891d0872 0x31bc63dcc631241 0x247c6258931188e 0x176448e845718fa) (w 0x7fc2fd4c479242 0x132c26b885318df 0x201c42488210d36 0x319c2b486370c3a)) (q (w 0x21e463186c70bfa 0x10e433d8c470aea 0x312c64189231262 0x247422b8c7d123e) (w 0x176649489210bb2 0x22f2623c0751179 0x31044994c4b87e6 0x31ee63d86c698cf))) (q (q (w 0x1a6a2ecc5d90cd2 0x24b431b8a5b148a 0x1f0c3d84c7d9252 0x320e27684c68f63) (w 0x322e2ae802b0ac1 0x10d448a81170acd 0x24c45a48c7f06de 0x15fc48e892310f2)) (q (w 0x29c42b48bc50b02 0x2d2621689271916 0x164c48c8c8510f1 0x249c6248bd907da) (w 0x31d44984c498cfe 0x132c26484351892 0x24b4494867b098a 0x24c263ac9230cfe))))) (q (q (q (q (w 0x10e464384d31892 0x24a448a8c75123a 0x31b4491867f125a 0x17f45a4891f0d96) (w 0x19fc49686df0d8e 0x312633d89290bb2 0x1cfc636c3a318b9 0x2d0a63ac92715ba)) (q (w 0x248c624856917b2 0x2d24365892718ea 0x24b436f86c70bfa 0x24a433d85d90cfe) (w 0x17664908c411266 0x17643348c630d8d 0x249c5ec45d99242 0x24b42698c7c9693))) (q (q (w 0x1a6c5f985e69893 0x29b6536861c990b 0x31ea643c7b10699 0x17662ec8c7b8c02) (w 0x323664584570ab9 0x3182647c37f0e15 0x324e2198c918d0a 0x1a7a2ecc9270bb2)) (q (w 0x16142f94c9589a6 0x32665b386f6992f 0x2f622ecc5d91241 0x10cc2998c9b8a6e) (w 0x32762ec89271922 0x10e434d8ba30a99 0x3840924c9f89a6 0x1bec2a785ed06c2)))) (q (q (q (w 0x209c41e87e70fee 0x132c092c69b104a 0x2d0c64f891d098a 0x144c29c8533123e) (w 0x24c431b8c910866 0x19ec493892d193a 0x248c49485d90a12 0x14cc5a44c9198f2)) (q (w 0x1b5a5a4c5d90a6e 0x17fc5338c730652 0x131c4018831086a 0x136421287c90fe2) (w 0x237c48d84cb09b6 0x4944968929124a 0x18dc64f891d0e26 0x24b45a489311686))) (q (q (w 0x142433d86610d6a 0x247c29985390a3e 0x249c25384330a26 0x2472092c9290bb2) (w 0x31e40924b49898e 0x6d2092c9231922 0x4944904c7981f2 0x12c425685f2824b)) (q (w 0x326a64ec4331923 0x319a64dc4331796 0x49464d8ca18d0a 0x17ca64dc9270bb2) (w 0x2f2c29b8535189e 0x249c64d86810866 0x1f1264dc1250bb2 0x1f1621287ff1086)))))))) (q (q (q (q (q (q (q (w 0x10cc29985350be5 0x17640928ca1124e 0xfbc2058b669947 0x24cc48b8ad70e7e) (w 0x249c37d87130e42 0x246450d8402994b 0x1cfc0dd82010766 0x21e4389893315ae)) (q (w 0x249c2778ca50aea 0x2094413883d0f7a 0x24b431b84cb0d36 0x15cc3e24ca58cf6) (w 0x2a942a684830bfe 0x329448e8439097a 0x209c42487e70fae 0x132c34d88251042))) (q (q (w 0x14d4490891f1946 0x147c28985330a6e 0x24b431b8ca10866 0x249c49288df1236) (w 0x142433d86610d6a 0x326c49881250bb2 0x19fc63341259252 0x20c2092c1251937)) (q (w 0x109436b87c90fe2 0x328e31b861c9943 0x193431682630e15 0x329e1a786c8994b) (w 0x1934654c2450c59 0x1b7418586c89957 0x14d4611873e995b 0x1a1436c84330a66)))) (q (q (q (w 0x238449385d918ce 0x91464483189847 0x324e4938c92995f 0xb4009848f08a9) (w 0x197c33c862b0c5a 0x93a658c2230546 0x18ac316830b08a2 0x32ba659c65f045e)) (q (w 0x1804315862d08a2 0x1fcc2f34caf844a 0x1f8c26288490996 0x99c31984350a9a) (w 0x249c4708cb3195e 0x115265ac6010cf2 0x18ac65bc62d005a 0x134c64286351973))) (q (q (w 0x11443194cbb923a 0x32f62478013048e 0x19ec65d8cb3196a 0x2d0c48f892d0a12) (w 0x144c65885370d92 0x308c2ec8c930a2e 0x238449381250c02 0x1fcc0dd85ec996b)) (q (w 0x14442484cb034a 0x4c3f184c500aa 0x18cc21a84510a9a 0x180433c8caf04ce) (w 0x32be3008cb3197a 0x10d441387e70a99 0x99c34d8633104a 0x134c65c86350cbe))))) (q (q (q (q (w 0x16f444e8caf123a 0x2d0c3648cb1196a 0x14e429b8535123e 0x238464985170a26) (w 0x1764284867b124e 0x308c49681250c02 0x18ac5378632904b 0x20964128920904f)) (q (w 0x249c28985551939 0x31d434a4a6f8bb2 0x145c29b8cb10d92 0x17644708c93085a) (w 0x209c412892314de 0x308c09289270c02 0x191438241259242 0x209624784c48bb3))) (q (q (w 0x21e2092cc9b0249 0x24545b3836f0402 0x308e36c873a94df 0x31d633a828b18b9) (w 0x324e0e681e318ed 0x1b6439e8c6d0d95 0x248409287131266 0x327624484c49937)) (q (w 0x245a657c43302fe 0x1fc462d4cb187e6 0x143e387530c72 0x1544242850f0032) (w 0x1f5c3f18a1d0a9a 0x1fcc3fd8849101a 0x134c21c85e70ff2 0x15440748878890b)))) (q (q (q (w 0x154458185e68c73 0x10963e4842498b7 0x2cb23e4c5bb1241 0xcd43774b2d8912) (w 0x3262659c6c70d9a 0x1b2c1f786cf07ce 0x212441b8c5d1912 0x19c42fe8a6d100e)) (q (w 0x4942448a710cea 0x29b649889270866 0x1f642f385ab1439 0x2024424883b0fe6) (w 0x2f7a403c4d3100e 0x19f441d8a718536 0x1bd462488171072 0x1b1c3ff86cf1086))) (q (q (w 0x237c48d85fd0bfe 0x18dc33086b5124a 0x19f649684d31252 0x24a431b88070c39) (w 0x16d45bb4bdf925a 0x1fcc41b85e714b6 0x4c2468c7496ef 0x10d42b3810b0202)) (q (w 0x15a42d3867d17be 0x248c536891d191a 0x10cc24b812511c2 0x326c4988637124e) (w 0x29b66208929125a 0x24641ba81d30801 0x245c1e983c9113a 0x20e441d87bb0e42)))))) (q (q (q (q (q (w 0x15a42c386f510f2 0x1b3c1d98b2d191a 0x29b456e873b0e82 0x18dc4938433024a) (w 0x24a44968c9b1262 0x317241ccc411266 0x19d42558741074a 0x2cb624484c514db)) (q (w 0x247421c867d17bd 0x24a40928b43165a 0x247c4908931092e 0xea4339467d9266) (w 0x299e53385fd0d9a 0x286c512875b0805 0x17dc26584f50376 0x246453385690be6))) (q (q (w 0xecc39089170792 0x1cec3a084390d9e 0x248c6578add123a 0x248441c891f0cfa) (w 0x24a40928c411266 0x326c49889270866 0xa6c53f467d925a 0x1a842bc85771073)) (q (w 0x246c4108b770d36 0x299e4998637124a 0x131253fca530de9 0x2dde2448b2d89c6) (w 0x2f7e0e481e118ed 0x15ec2b0810110f1 0x2ddc2194c418ad2 0x1aac329822e9893)))) (q (q (q (w 0x12942558331168a 0x1b6461186cb0e7a 0x2f042518a6c98eb 0x2384389893318ea) (w 0x19f44938433024a 0x143c2858c1c8cfb 0x12f42a6863d003e 0x1f5c3f1861d0c46)) (q (w 0x1fcc3fd8849101a 0x10e42f38c5b0ff2 0x19f633e8920803f 0x1cf23ebc5930e11) (w 0x3e41a447e398da 0x2484631867c8ff3 0x212606c85468cfb 0x49438987e31265))) (q (q (w 0x19f6490867d0d96 0x19cc33880590925 0x24a4651892c8fc7 0x2d9c1ba8c6a94db) (w 0x2cac4044c1d9232 0x20264968a6d143a 0x1b7c595c5c90e75 0x16ec39d893298c7)) (q (w 0x237c48d801f0b6a 0x3e448a4c6b924a 0x17e429d85fa98db 0x326631a86ac98eb) (w 0x287264dcadd0e75 0xa841464caf8872 0x11342ae4cb58752 0x31ee63d867c9977))))) (q (q (q (q (w 0x1294490874118c1 0x32d44938c7b0866 0x1804366867100b2 0x2384092867d162a) (w 0x238632286aa8cfb 0x214a63dcafd0a99 0x32f603a89190406 0x319a65fc3690809)) (q (w 0x249c21985371936 0x180a660c67d024a 0x8441274603842e 0x9561088254849f) (w 0x181a376c6170dd9 0x85418d4607842e 0xa36109828c8637 0xa3a148c2130521))) (q (q (w 0x844129428f8426 0x1bae30b86ea84a7 0x2a7a18cc2150631 0x185c3774a9f8c2e) (w 0x1a4630a86908ddf 0x196a32cc6130cb1 0x184c32f465b8c26 0x1a5630a86948cbf)) (q (w 0x2aa232ec6130cb9 0xff45ce4aa9842a 0x2f862a08be0973b 0x190265ac2151969) (w 0x183c36b46418c16 0x121e20d84868daf 0x190a13dc20b04f5 0x83418446438c16)))) (q (q (q (w 0x8ee104823a8613 0x8f2288c41d0a21 0x106421f423d8412 0x10f620c843c887f) (w 0x2cd22ffc20f0bfd 0xecc6044b358202 0x309e2e58c269813 0x2d02605c60f1815)) (q (w 0x10743e34b41842e 0x2fee1138bfa8f8f 0x7a62ac00b18a9 0x1d4c002401f8ade) (w 0x1d563aa80048ea7 0x123a5c74b0009 0x1d3c002474d8e9a 0x1d3e3c0821a800b))) (q (q (w 0x86a3c0c7830435 0x1e1c10d47838f0a 0x86e3c4821a8f0b 0x1dca250c7d50941) (w 0x20ec3b54773908e 0x1db63fd876c8ed7 0x1dd23b7c7c30edd 0x210c3ff47758f86)) (q (w 0x1e2642187cc8f0f 0x1d2a3c8c8430f21 0x21143c0474b908a 0x1f0e41a88008f03) (w 0x1e0a3a6c8350e99 0x207c0024783906a 0x1e1640f8784800b 0x1f3a3b3c7f10ecd))))))) (q (q (q (q (q (q (w 0x1fc43a947cd8fe2 0x10963f884248ea7 0x1e9a3c7c7b50f1d 0x1ed43aa47a78f6a) (w 0x84610880128eab 0x4a110c2210025 0x84c0094217842e 0x85610a80128427)) (q (w 0x4a10fc21f0025 0x240400947b59176 0x1f5648680128f9f 0x4a3f8c9090025) (w 0x244400947fb9136 0x200648280128fff 0x8ba009c8510025 0x3c117400b8016))) (q (q (w 0x46008822e801f 0x8be304841f0bfd 0x2f822ffc6110c0d 0x83460546078c2e) (w 0x20d602a8b40903f 0x318241dc61518a9 0x210e09289271936 0x24cc422c3a50e81)) (q (w 0x12943908713122e 0x210c35f86710ce6 0x210e33e8cc1024a 0x2482423c4a50be5) (w 0x13d451248439086 0x31ec52d48518996 0x8a412683189137 0x146c229828d0c66)))) (q (q (q (w 0x22ee0638215075a 0x31c10a84530a35 0x88c32e86b09203 0x2aa232ec6930552) (w 0x1c74490490586a6 0x2c10a49099256 0x1c74495490d801e 0x1312421c8431223)) (q (w 0x31c3644b41894a 0x12c43574be18a36 0x31563448bc09817 0x1a7a630c7c10805) (w 0x1e9263dc4030eb6 0x2bf42a74cc18ea6 0x57463c4cc38df2 0x2fd629a8bf4998b))) (q (q (w 0x331e36485370d99 0x1aac35882a90d25 0x210e42189209993 0x332e39f82ad0d21) (w 0x10d44134b2b9656 0x333e2898cba999b 0x17e2668c0c10a35 0x334e2e784f503f2)) (q (w 0x101451fca3f0df5 0x1aac162863519ab 0x2c5984cd78d5e 0x1b2a66cc00f0022) (w 0x60266dc3010a12 0xc045f44cdd8012 0x337e1e4874097d3 0x2af655e83e918d9))))) (q (q (q (q (w 0x3092636c4531661 0xfbc48b4ce18766 0x33960748c1299c7 0x2482673c7c10801) (w 0x210c674c92f0e32 0x330e0768cc299d7 0x249c1c2838b19b1 0x1c22c84c699db)) (q (w 0x33c6262849519df 0x12f2514ca290801 0x22f253cc69b14f2 0xf4c39f4cf3836a) (w 0x19e4151869499eb 0x33e6076854e99ef 0x330a67dc67b0d35 0x19fc3f14cc386de))) (q (q (w 0x10045bd86f899fb 0x2bec3e08b7b906e 0x20443204cff8fd6 0x2a2c2a846418f02) (w 0xd2435d86f89023 0x2a2e665873a8d77 0x1d6c3504ccb8dca 0xcfc3a04d01880a)) (q (w 0x1d0419f86ec9a07 0x341e2568d058e76 0x1aaa684c4a50ce1 0x132c6354d0b8996) (w 0x180435f89291782 0x49449889270bfa 0x249c66c4c6b8cfa 0x34360ed8ade99b3)))) (q (q (q (w 0xa9466c83d71232 0x1abc44e8649058a 0x12ac2ea83b30d56 0x343e344873b0e7a) (w 0x2df2688c2a519b1 0x180435f8bc10956 0x16d462f87409a27 0xa2c63688269a2b)) (q (w 0x4944938b150c02 0x3362636c67d0a32 0x1aac5be86490dc2 0x128c25282831782) (w 0x249c3f186710ce6 0x2d9c37d4d17824a 0x246268cc2f50c6a 0x41c2b04d1b8802))) (q (q (w 0x174c2ea84329a3b 0x1b7c28988489a3f 0xca412d8a809093 0x321437d86a10536) (w 0x2fba540ca5b0c6e 0x2f7c2f44bef8a76 0x348e5f78d049a43 0x1002692c1e110f1)) (q (w 0x30428e4d2783c2 0x18aa694c5650aba 0x18aa695c4470c8e 0x111c2b24d2d888e) (w 0x34c621387e29a5f 0x1aaa699c6011a55 0x1ab269ac46f08d6 0x159269bc6af08ea)))))) (q (q (q (q (q (w 0xb142024d39820e 0x34f617a86b09a77 0x19c269fc6011965 0x333450e4d418c02) (w 0x19c43f18481084e 0x1b5a50ec4b90c02 0x1b1a666c6fb0652 0x1bd26a1c6df0a26)) (q (w 0x1b843644ccd999a 0x31da6a3c30b1a8b 0x3a63bc1c303b6 0x1342434d4987aa) (w 0x12a404d4487897a 0x3840838cf29a97 0x1a8424f883899e7 0x205241cc6370d36))) (q (q (w 0x1ccc35548158eae 0x353e56385e89a9b 0x339c3fe4d518802 0x34fc214867c9aa7) (w 0x11e42ae4d55924e 0x355e33e84471496 0x292a6acc2a10519 0x153434d84350c6a)) (q (w 0x1fcc3fb8afb167e 0x10d42848c289ab7 0x1fd42a8854f147a 0x73c52c8cff01f2) (w 0xfcc48c8b67117a 0x18041f783e7122a 0x18cc237862c9853 0x357e1f78b669abb)))) (q (q (q (w 0x34dc37086551a21 0x19fc5be8aad0e82 0x344626584d3125a 0x35861518059051d) (w 0x1bba6b1c3b91a19 0x7c4944d65867e 0x34443f18c290bfa 0x246c492867f1a2a)) (q (w 0x109c49084b911be 0x179c5298ccc9a23 0x1c4c38c85a90a16 0x1d0c62f85e68a17) (w 0x1f94367867b0fea 0x142c2a6889b193e 0x18741178787105a 0x24a421c8637100e))) (q (q (w 0x344449684d31852 0x24bc39089170cfa 0x24ac38989330e32 0x345a285c9210e3a) (w 0x24c425c8d1118d6 0x1c8448b8b43123e 0x1c4c4998719125e 0x1d0e490871d1256)) (q (w 0x1fd425e85ab0bcd 0x15343f387e50fb6 0x1c8461489168b57 0x1c4c4998719125e) (w 0x24b4269871d1256 0x2d0c49089310e86 0x10e449447db923e 0x24b426985ab0fb6))))) (q (q (q (q (w 0x24c428585090e86 0x142e4908b43123e 0x2df435f8d311a2d 0x73c66b47438cfe) (w 0x2d9c00f88bd0996 0xf9c49483f31232 0xfbc3f185fd0c02 0x237c48d89250cfe)) (q (w 0x1b1a3edc9210972 0x201e3008a1d0e66 0x24a42428483195d 0x179c3f98b17100e) (w 0x109c3ed892d09a6 0x246c49289270cfa 0x2d0c48f893111be 0x1c644978721122e))) (q (q (w 0x1c7449587131266 0x121628585b51242 0x18046a084a50fc5 0x214c41b8d188fb7) (w 0x135457d8aad0d5e 0x10e42d5854d0996 0x19fc1f787db1252 0x24bc39089170972)) (q (w 0x24ac38989330e32 0x356a403c9210e3a 0x10e449487db0cf6 0x24b426985e70b56) (w 0x12e42428509100e 0x24bc5a1891f1262 0x248438e892b0e32 0x159a242c50b0b6a)))) (q (q (q (w 0x1592285c43501c2 0x34d42ae480788a6 0x18342118ccc9137 0xca43ab881d1066) (w 0x296c37d829b04b6 0x1fd459f8a3d0d42 0x18dc2f38c850fee 0xca656781b484b7)) (q (w 0x108e23984791559 0x226a40ec3e71231 0xd2244dc67f0846 0x202250ec91506de) (w 0x96c64286650cc6 0x18dc26988df124a 0x3332331c92d1252 0x10944118831147a))) (q (q (w 0x96c2dc85b71072 0x120c3e246658c6e 0x18dc63f8a79045e 0x290420047c589a6) (w 0x24645b381c31013 0xecc1e983c9113a 0x29e639d87410d9e 0x43445e87c50cf6)) (q (w 0x158443c84351a3a 0x15a42bb857b0aba 0x24b431b84d30cca 0x355c22d889b1252) (w 0x237c48d89250cfa 0x24bc49589331242 0x249468a825a959f 0x245c38e871911be))))))))) (q (q (q (q (q (q (q (q (w 0x134c38989330e42 0x43453c88bc9853 0x2ed45384c5f820e 0x1f14538ca6d0c1a) (w 0x8bc62f8565086a 0x109443c88031036 0x15a42bc85770af6 0x24a424b86371852)) (q (w 0x249c63681250866 0x134c289891b124a 0x12145678743125a 0x24cc38e892b1262) (w 0x245c38c892f0e26 0x30a625c89210e42 0x317e370830f0d91 0x1f8c327868719b2))) (q (q (w 0x109c30084471496 0x1bdc60485ea98d7 0x246460e81cf0802 0x2b1441587c107ce) (w 0x30264118a3d1052 0x178e2d785e319e5 0x5e402f83d30351 0x31dc0e6889d10a6)) (q (w 0x2b142f185eb0376 0x1a6c415882914fa 0x24cc39089170cf6 0x29e408388bd0e26) (w 0x41c0868b31117a 0x245c49385651522 0x146438989330e42 0x15a44908719125e)))) (q (q (q (w 0x1f8a2f1c57b10f2 0x1f1433d873b0d7e 0x19942bb85e3086a 0x116c63589290c6e) (w 0x24b42698c29084e 0x246c4928acf0e86 0x121449884b911be 0x1c644978721122e)) (q (w 0x1c7449587131266 0x344c21945e39242 0x249c33e8d170a26 0x1afc39e46658cfe) (w 0x175c3f183d30e87 0x199421384291136 0x1ddc67946658cfe 0x22f4533815d0386))) (q (q (w 0x22742b28879020e 0x125c2ea85690af6 0x144c494843304b6 0x249c33e8c6d024a) (w 0x24cc49888df124a 0x24b42da892f1256 0x1f8c6048cfa94cf 0xa2c0bc83b10d8a)) (q (w 0x41c54888bd1662 0x15742b288790a32 0x18dc12d85690af6 0x31ac2eb892907a6) (w 0x249c53384270852 0x248449888df124a 0x24ac332892d0b6a 0x96e2ef892f1266))))) (q (q (q (q (w 0x200c40d822f14e1 0x15dc24b87c5084a 0x198c21986370af2 0x19f463685131252) (w 0x24c448d8925124e 0x24ac39089170e26 0x134c38c892f0e3a 0x1b043f14a67925a)) (q (w 0xa2c0bc83b10e7a 0x14646204a7187a6 0x1f1433d8a711662 0x175c49486630aee) (w 0x10a422d8c6b0892 0x96c21a8a67084e 0x2494332892d09a6 0x177c49884b91236))) (q (q (w 0x1c4c4998721122e 0x1c64497871d1256 0x178c2da84851242 0x12163a187e284b7) (w 0x18e22f1cbe50bf1 0x146a31cc5690b2e 0x17da331c493001a 0x33aa332c5e30afa)) (q (w 0x2b3227cc5f309f2 0x248448887438846 0x96c4918ce91086 0x357c20247c598ce) (w 0x286c0eb882b0f82 0xf9c4298919144a 0x13ec2358a4b1252 0x174444e84cb08ea)))) (q (q (q (w 0x299e496884317da 0xb5c07680eb0475 0x10142a886210f1e 0x1f0457d8a27100a) (w 0x31cc4208837045e 0x18dc0e983750df6 0x10e440e892d1252 0x247c43c8a4b1252)) (q (w 0x160c2cb846d08f2 0x24ac53385fb0ad2 0x24c4390871d122e 0x24842e8889d0d6a) (w 0x248c674884317da 0x3ae3e28c6704b6 0x1b1c36483170a35 0x8ee3ed86010e66))) (q (q (w 0x24223c7c3d119b1 0x210c63384f90846 0x13e612d892319d2 0x311c3e2c7211961) (w 0x17cc49084fb10a6 0x33a412d89231086 0x1be45c2869e94cf 0x1eec3de8a3d167e)) (q (w 0x286c26b8375080a 0x7b40f788531232 0x80c63441ef8376 0x1d441b88530df6) (w 0x18dc21c863915f6 0x24b42b481ef117a 0x24c463380eb09f2 0x165c43c8583123e)))))) (q (q (q (q (q (w 0x248c674884314ce 0x292c48441ef84b6 0x11b423c81ef1252 0x248c674884314ce) (w 0x1f1449041ef84b6 0x22f462180ea89f3 0x18e612d892309f2 0x154421c823b1251)) (q (w 0x3a460c87790fca 0x152431c88790aea 0x210c21489310972 0x24ac07581bb19d2) (w 0x57439089170e3a 0x174444e84f9117a 0x96c49181ef1242 0xf343c7423b98ce))) (q (q (w 0x2ab444d8655090a 0x20ca31cc4270cfe 0x1b5c14c87c58eae 0x101411a83210a52) (w 0xd2437b86fb0802 0x1eac51e87b70696 0x39c0da87790eee 0x1ec5ad4a6786ea)) (q (w 0xefc16b80e301ca 0x100420281b50532 0x1832072c7c114fa 0x1a8434d881b0536) (w 0x29b424184bb084a 0x1b2428485fd0b66 0x1bec36785290d96 0x203c41588410dee)))) (q (q (q (w 0x245418980e50fde 0x246c492837514ce 0x116c35a872311be 0x310c43c85b50376) (w 0x22f42e8889d02ba 0x18e4496863709f2 0x31ac49480eb0bde 0x1c74495823b123e)) (q (w 0x248439089171086 0x33a412d892303de 0x32f449884b918ce 0x248c07584f9117a) (w 0x44c40340e584b6 0x7be155809e81d7 0x1cea11dc02d049d 0x8ec315425b8d12))) (q (q (w 0x1c2c1aa823b8c5a 0x19c2155c62d194a 0x194421944838d02 0x16242bf84328977) (w 0x15fe325862a89f3 0x32e231cc64b1a59 0x10ca3f7c62b08da 0x287a40dc59b0b26)) (q (w 0x3232533c53b0956 0x1a043554a6d97a2 0x29e61348cd894e3 0x1d02567c33719b1) (w 0x10ca5c2c687168a 0x30663a08c098d0a 0x1d0260ec3bb0801 0x1cfa614c68707a2))))) (q (q (q (q (w 0x8f2620c6e7079a 0x1a6c4964c438f1a 0x1c22623c6350ca2 0xf843a04c6986f2) (w 0x1c2a636c68718d7 0x19fc32986ad04d2 0x31de01d815098e7 0x33aa63fcd251231)) (q (w 0x3b448a4c9f8852 0x33ac32b8cd89963 0x2f945564cbd8d0e 0x33ce265875c99d7) (w 0x33ee1ef83e119b1 0x1cfa688c1bb0135 0x16d42de889d19f6 0x16f4636889c9a27))) (q (q (w 0x2ab44964c6d8b6a 0x1ac268bc4cb09a6 0x2f945384d198996 0x1fbc2aa867c94e3) (w 0x3496525860108da 0x8ea634c6dd18d1 0x18041554d2d994a 0x4943ed8c228557)) (q (w 0xab439f4d5b8c96 0x35a65f985ea9acf 0x22741ed81db1231 0x35ae19b8cfb19b2) (w 0x1b2a6b6c0e70369 0x2fc26b7c6dd061e 0xf2448c840107de 0x1ff43e08721122e)))) (q (q (q (w 0xecc44e81d50bd2 0x1cf449085b50baa 0x163434288791846 0x15a4491892709f2) (w 0x33a463380e50db2 0x17f4535861c97e3 0x31c2a686c90fce 0x1424299851b0872)) (q (w 0x11e46ad867d1252 0x1b642b484b90c6a 0xc4c6584d71923e 0x19f4365859b10f2) (w 0x245c2d48c5b0a12 0x10e42b487210b56 0x35c46928d171252 0x39436c89230972))) (q (q (w 0x2fc448f8ce918ce 0x153a2d5c9111242 0x2b9c57d834919b6 0x24825f8c4010f6e) (w 0xe1c63f45ab8b56 0x26262dccd919da 0x73c6254c7f80ce 0x1ac43418a789897)) (q (w 0xf4c2eb4a798d56 0x32c636c8c230e7a 0x1a1c34d8c5b1ad1 0x109c2148cb10cf6) (w 0x24ac48b8d5b17b2 0x249c490871d0e42 0x18d43848bfd1246 0x134c34b86d90e0a))))))) (q (q (q (q (q (q (w 0x33a42d589230972 0x1cf266dc0e518ce 0xcdc3c74ced8d16 0x245c33f873d0f1f) (w 0x248438e87211256 0x16ac36c870917fa 0x345e0728c6719d2 0x349621986891845)) (q (w 0x336e66d8d171259 0x308c39f82ad159d 0x2ff43848cdb0b6a 0x33a42d58c670db2) (w 0x2f8436345ab81ca 0x10e430e85fd159f 0x18e6300863897c3 0x5ec2b280070231))) (q (q (w 0xec41f980c50a36 0x1b241c386cb0cd6 0x1cf465e8c69065e 0x327c39089170f1e) (w 0x17442378bfd0e12 0x1c1423a85f31242 0x33a442185950db2 0x244463385ab01ca)) (q (w 0x113453a40e59242 0x164c64e84328b57 0x32f6136865a98d3 0x18aa634c59b18d1) (w 0x155453a4cdb889a 0x356e24484329a2f 0x2f626b8c2a30519 0x35d62198d738dca)))) (q (q (q (w 0x10ca6b9c4291ae5 0x12fc3384d778a6e 0x34862b88d209af3 0x35ac6bdc6870e79) (w 0x15c467c4c5b98b6 0x332e665843299f3 0x34126b5cbf30d3d 0x120a682c4330d0a)) (q (w 0x2d3c59844838912 0x3945a44d7d904a 0x294e52985e89693 0x1d5a6bfc4290bad) (w 0x20726c0c2d305ae 0x110433e481d9896 0x19f428b84329897 0x249c22884431662))) (q (q (w 0x131a6c2c4c71b07 0x132c58d4d8788de 0x10cc2448d409b13 0x249c31c8d43024a) (w 0x311c3824d8b8c02 0x311e33d81250b12 0x1b2c244851917f5 0xf441d1867519b2)) (q (w 0x308c39e8c11079a 0x11045424bfb8db2 0x245c5fd8125188e 0x247436c89210e42) (w 0x73c6264bfb81ca 0x246448a88bd01f2 0x245c1f383ef07e6 0x247c4908c118e42))))) (q (q (q (q (w 0x2bec59f8bfb188f 0x1ff43f987f714fa 0x1c245fe8c5a97f7 0x2f7c265887918d2) (w 0x249c5fd85e90bce 0x242436c80e5123a 0x248c674893118ce 0x1c7c40e891697f7)) (q (w 0x316e2528bb8989b 0x209c28c84751af9 0x249c3008d571496 0x355e4848c69889a) (w 0x24746748bfb0de2 0x2bec6084d8d81ca 0x247c3fe87f314fa 0x49424486709823))) (q (q (w 0x209426384431b06 0x180460885e70996 0x248448880e5123a 0x304667489231b1a) (w 0x1bec48b83e71abd 0x357e3fa8a3d0e42 0x17a462ec81d18b9 0x24b449486371abe)) (q (w 0x1c7c4954d5f9242 0x2fec6088d5e9b07 0x11bc2604bfb9246 0x357e4128b309823) (w 0x363628c81110ac1 0x1b1a6c7c4cb1af9 0x364e2898d918db6 0x357a625cc4b0ab9)))) (q (q (q (w 0x357e27584c7088a 0x49456785351845 0x192c3008d8b1842 0x11bc5264d958db2) (w 0x24744938d9517b2 0x319c36c870501ca 0x24c45fd856919d2 0x355c5a14a4d9212)) (q (w 0x355e072891d0de2 0x10cc51cc4891471 0x35a26afc9271abe 0x357c4298a2503c6) (w 0x1c8448b83e71232 0x144c28c89211b1e 0x2896072891d1896 0x10f630f80210879))) (q (q (w 0x355c4948a251211 0x15a452686f11686 0x33a4491892d17f6 0x293625386aa944b) (w 0x2fee271864515b2 0x2da26abc4890981 0x2cb42194b6989c6 0x2cb66258513124e)) (q (w 0xaaa6b4c5190ac1 0x1b7453c42ab8c8a 0x2cb253cc7050e16 0x29e45988651091e) (w 0x2da46258519169e 0x29e64938c4b0a26 0x2cb63a780af0e8d 0xecc2048adf1231)))))) (q (q (q (q (q (w 0x2f7c357873d058a 0x13e443c84e30d12 0x10262b489270b1a 0x343c64e8603159d) (w 0x2fbc2194b31885a 0x1ff2687c67f0846 0x348448c8d8f9476 0x21e41b0840d17be)) (q (w 0x2cf42cd8707058a 0x9a43584bdf8ca2 0x336432287071a43 0x1b1c34583310c06) (w 0x14cc5f7873f0d96 0x2cc468784330a76 0x1b642048569124e 0xd842038d1a9b2b))) (q (q (w 0x1a8c1d987c10e0e 0x308c39f87fd1926 0x13c453385e710a6 0x247c5ef8d950996) (w 0x1b6449385690812 0x2422203c0e5123a 0x39448e840994f2 0x2df429a867c9213)) (q (w 0x10cc677849514f3 0x1b644938b31098a 0x29e43018bf49663 0x138c62784331846) (w 0x1c1432885d9124e 0x24245984a798db2 0x1b6438286510bb2 0x39448e840714f2)))) (q (q (q (w 0x1abc152873c9213 0x21e41c38cd90d16 0x2424204891f0ae2 0x101c3848bfd14f2) (w 0x248c4988c670db2 0x39448e8a2519d2 0x10cc289867c880f 0x10b42ce4409924e)) (q (w 0x144c5b44909884e 0x29e64938cbb1636 0x1972598c4e91639 0x20946c2465d894e) (w 0xc625efc6010906 0x29346644cef8662 0x197632e8bc0949b 0x204268dc6cf0d95))) (q (q (w 0x11bc6644811957a 0x350c2194abd898e 0x2f0409286890c06 0x24744938b49089a) (w 0x21e25a4c6f101ca 0x293c0708359143a 0x180c1808cbb1872 0x144c6a187b10d96)) (q (w 0x10cc20487fd0dbe 0x2d2426584e30bd6 0x1026072891d124e 0x249c33f8bdf1781) (w 0x1ff453e8c46943b 0x2d0c2f487f315f6 0x360a204c6f10812 0x245c42984f1143a))))) (q (q (q (q (w 0x1bc4204881d1926 0x2cc4204c0e5123a 0x102240ec0e5123a 0x214e072891d171e) (w 0x10145b3871f19c5 0x2ab4599892b058a 0x214c221846f088a 0x1f0457d88111232)) (q (w 0x2d0c2f487fd0fe6 0x1bc4493881d123e 0x247420484e90852 0x3134495481181ca) (w 0x20445c7846f155a 0x101c633840909d2 0x248c072891d144a 0x12945e8440799d2))) (q (q (w 0x204621288308813 0x1a6c40ecbf30bd9 0x17b421a8a8490a7 0x1144318492b8aa2) (w 0x1f244994a1d849a 0x32ea3e4c4071246 0x24ce22685650182 0x19c4339848f0519)) (q (w 0x289633f8c6d1a2a 0x2cc62f085791071 0x2cce3158479104d 0x1c2a53fca7f0bd9) (w 0x15fa5a4c64d071a 0x12b4219457f8886 0x2f7e6c58c6896cf 0x245445e80f91825)))) (q (q (q (w 0x1c8448b83ef07e6 0x492623c5a90b5e 0x31363008c230afe 0x28945ef8c47123d) (w 0x101c072891d0c02 0x1f2467489231242 0x10a42208a7498d3 0x312e493867d1896)) (q (w 0x132c62585191af9 0x19ec33f893118fa 0x301c68a86cf0db2 0x1c846238917123e) (w 0x101c49180e5123a 0x2ab2603c7c919d2 0x33ec33e865509d2 0x19fc5be87410d7e))) (q (q (w 0x16f444e85b5144a 0x24846348c068cfb 0x1a246118bc0944b 0x180c6a18b1d0866) (w 0x24845128910980f 0x31345ef8b42944b 0x1cec111869097bf 0x336c1ae86bf049e)) (q (w 0x10cc0038475183e 0x132428984a3092a 0x113458d8cbb0aca 0x28945ef8569124e) (w 0x101c2da87c919d2 0x2f7e072891d1246 0x307e36c8bfd1a25 0x307c5a18a7917bd)))))))) (q (q (q (q (q (q (q (w 0x1f2467489210ad2 0x24744918a25080e 0x10f430e4a7981ca 0x8bc4108a27087b) (w 0x18dc2bc856f1662 0x1c8c072892d0e3a 0x24a43e48ce90d6a 0x15e458587890f0e)) (q (w 0x16e42db89251236 0x301a494c4071246 0x2124494867d16d2 0x2d0c2bd8a7910f2) (w 0x24744938c1f1262 0x33a43e485b501ca 0x101c49085bd113a 0x101e51285691246))) (q (q (w 0x131a33ecba70865 0x2fcc35047c9888a 0x24a626e85db10f3 0x34e2286c50d0a9d) (w 0x31742034a25949e 0x3092203c9211246 0x14642ae46d18da2 0x5fc5ed49238882)) (q (w 0x249c072891d193e 0x5fc58e4a799086 0x2d0e0bf84c49663 0x34125efc4410ab9) (w 0x361c6754c0795ba 0x101c53c8ce8983f 0x1304334873c94f3 0x2ff4567846f0f1e)))) (q (q (q (w 0x2c7436c87090e0a 0x2943d083088f1f 0xb5c1df8d5f0e9e 0x101420082991436) (w 0x1ddc3d587b70692 0x22f466280f90ef2 0x24941f383f31232 0x29bc48b8c9f11be)) (q (w 0xfbc48a878f1262 0x2c7448f8721122e 0x33a442186b51242 0x22742fd81bb125a) (w 0x5fc53c85f30ba2 0x39448e8927193e 0x24844888c67080e 0x33a44218c1f0f1f))) (q (q (w 0x24744938c9f02fe 0x2276633840701ca 0x34d43018733159d 0x227426384410886) (w 0x210c3c78bdb0be6 0x247464f817f19d2 0x101c633892701ca 0x101e373870881cb)) (q (w 0x2b723c7c53d0e0d 0x22762fd85f90b2a 0x1cf246fc6fd0e75 0x1ec41a549118dc2) (w 0x10cc25886aa922f 0x24965a084329233 0x237e34488df0d55 0x176e26e8d6b0bb5))))) (q (q (q (q (w 0x209a493c5fd0c3d 0x2c1c37b48278c02 0xa40608210925b 0x29be22785649263) (w 0x29e63a7879104f5 0x159260fc71d1291 0xdd44a74c478b0e 0x313603b89149897)) (q (w 0x29d262ec6010cf1 0x31a62b28c678a66 0x24ea636cbc9089e 0x21445f4c7d810a) (w 0x15ec1ba8d509927 0x5a40b68754993f 0xb1c165874e9993 0x33a603f874699c7))) (q (q (w 0x33ee0b5816f0ea5 0x34162e785cb0865 0x86a591c4f71645 0x2392689c2c70596) (w 0x34564a28011001e 0x345269cc473098d 0x14cc3634d158016 0x357e3008d518a7a)) (q (w 0x24da6b5c5330a35 0x29626bec8bf07da 0x299c4924d839606 0xf7c39f4d858a76) (w 0x362e120862c9b0f 0x1b5a668c53319a1 0x10a42d247c58f8a 0x204466645a18b42)))) (q (q (q (w 0x20464a28d148b4b 0x69a68ac4ef0bf1 0x33526cac3d302ee 0x188266ac2cf0c6e) (w 0x6b2532c6fb14ca 0x1d0205bc1a9016e 0x94a6cbc2a50552 0x180467b425384ce)) (q (w 0x11e42194cf79a82 0xc3c36e86c89b33 0x367615286ae9b37 0x20c418487150dad) (w 0x1a6a418c3250f4a 0x1f7426684bd0932 0x12665138821101a 0xda4583858d1111))) (q (q (w 0x36860ec88989b3f 0x368e11882c50585 0xc6a6d2c44f0985 0x24c42b2431b866a) (w 0x8c45b14da78aba 0x36a631586330c6a 0x36ae11182dd1671 0x1012281c4a30a05)) (q (w 0x44c47e4aef95de 0x36be05f82149b5b 0x1b1c6d8c3350631 0x11b422b4db38d9a) (w 0x2bba6dac5670ac2 0x43c47c4aef86d2 0x99c1274db78226 0x30e26dcc62b0c66)))))) (q (q (q (q (q (w 0x5d40dc4c3998d2 0x36ee0f0888698d3 0x15926cfcd9f1281 0x36f62278bc90a66) (w 0x36e26dfc2f30141 0x12c434a4dc1888e 0x19e46b886709b87 0x371623c86309ae3)) (q (w 0x371e442810f10ed 0x188a6e4c44d0c65 0x11346dc4dcb886a 0x1cf425885d69b9b) (w 0xb4442b4dcf8e7e 0x374e26588249ba3 0x1d3a6eacb3b13f1 0xb3c5774dd78f22))) (q (q (w 0x376e18283469bb3 0x30e265fc2cf197d 0x14cc68b4c39889a 0x1e5e3cb82b89a2f) (w 0x182620f860916b5 0x377623c846f0ac9 0x377e3db8ae7068d 0x2ff419b8413071d)) (q (w 0x2a8458e44138e12 0x1c006811c9bc3 0x379611b89dc9bc7 0x2af25c7c445171d) (w 0x98c3c74abd89d2 0x379e316823b1a5a 0x17dc2fd85cb02fd 0x17e45a087de9bd3)))) (q (q (q (w 0x37126f5c4ef0bf6 0x11bc22c4dc58886 0x37be23684589bdb 0x3360b080cd0311) (w 0x24320b0c6510d55 0x184c1d686730d0e 0x2ff43828aa9065e 0x13e45674df18e12)) (q (w 0x1b241d686730c2a 0x36643834df38db2 0x366618c8aa9045a 0x1b1c0638df11be6) (w 0xc626f8c6d90d92 0x129419886770752 0x19de342873b0e7a 0x243434383d10e79))) (q (q (w 0x1c14554832f0c26 0x37c26f9c70917fa 0x31c33b8df31aa2 0x19de36c86c90d8e) (w 0x88c13486b10d29 0x29cc23c8707071e 0x19e430a881b0866 0xeb46cd83e70ce6)) (q (w 0x1b1c06386771b32 0x19e26cccd510d92 0x23026f8c673094e 0x37ce4ab885700ea) (w 0x18ca6fac715130d 0x84c146824b1202 0x31c1d683190452 0x36e42aa84549203))))) (q (q (q (q (w 0x24040038289104a 0x109c25686810cb6 0x37c41d68319044a 0x18cc32d4901818e) (w 0x155415e82c10d5e 0x12342518acf051a 0x8a438389010ce2 0xeb418c8aa9044a)) (q (w 0x31c6cc84271be2 0x24066a886c90d8e 0x213a6ccc07710d5 0x21726fbc077010a) (w 0x37e66fb88c700e6 0x214a6fdc4d70d41 0x214466485389a6 0x37966f289409bfb))) (q (q (w 0x37e26ffc0f90a9d 0x1a40514e018146 0x230c0e688589c07 0x1a0c3394e0592ee) (w 0x2c7c63c88d69c0f 0x2bfc1a34b1f9296 0x1a6a58fc94b163e 0x38261a387ad167e)) (q (w 0x24fc705c71312a1 0x2c7c704ce091c1b 0x131c31984cb0462 0xc04247821508a2) (w 0x36e258fc6190c6a 0x383e249800708aa 0x274446b815d1161 0x18d41808b1f1c12)))) (q (q (q (w 0x18cc11884c70996 0x6ec247821508a2 0x18cc49880250296 0x383c247821508a2) (w 0xf9c1d7838f0356 0x2fd429c83f307e2 0x19dc5ec84331b26 0x19e46f88e0706c2)) (q (w 0x19cc15782ad0cf6 0xcbc4868aa90506 0x1c143098bfd0e12 0x1b2436380c71202) (w 0x2c7e6fc80e4875f 0xe3c09b80a3163a 0xfcc1f883e71bba 0x10a4567847508fa))) (q (q (w 0x19cc15782a9075e 0xcbc4868aa90506 0x1c143098bfd0e12 0x1b2436380c71202) (w 0x32bc3ac87d8875f 0x21446147598872 0x1f52657c9711203 0x364e4fa800f0016)) (q (w 0x2584007800b11d1 0x3c3da4e098022 0x234400888d10016 0x1cf42a086ec9c1f) (w 0x3c00888ec9c23 0x2a7a709c97b0016 0x1a4a70ac6c9198e 0x1a4e35686b1095a))))))) (q (q (q (q (q (q (w 0xe4270bca530df1 0x3866131832f06a2 0x18ca70dcd5d08a9 0x10e44b94e1d8c02) (w 0x18043164e1f92fa 0x1a1c7088c289c43 0x289c30f4e1187a2 0x389629a851a9c47)) (q (w 0x52a5cacb950dd9 0x359c39d4e278072 0x36ae3458daa9acf 0x9fc714c6870ce5) (w 0x1bae5ca86ea9c57 0x2e5626a84dd1355 0x38b62dd85bd116d 0x38be11586831671))) (q (q (w 0x38c64ea857b110d 0x2952719cbe50d61 0x1dc4ab4e3589ba 0x38d60ef8e349c6f) (w 0x38e64ae85bd1141 0x6b271dc67f0d59 0x38f62e785f9095e 0x2a6dac5191b69)) (q (w 0x10ca71fc3850716 0x171c4eb45158a2a 0x26822e3ce2d1152 0x212a716c86100ee) (w 0x2fac2ee4e4180ee 0x1b6439e4e438bee 0x284257806c9c8b 0x12c43484e478132)))) (q (q (q (w 0x109c21485dc9c93 0x16fe2e385be8bbb 0x1cfa2e3c5dd17d9 0x176a724c73d1c92) (w 0x4622edc57b03be 0x10ca725c5611916 0x1402726c4f509f6 0x393e25684750d46)) (q (w 0x347c2558add0bad 0x9a43564e518a82 0x395626985ea9ca7 0x395e46e87131195) (w 0x17ca72cc8d115ba 0x1b2272dcd5117ea 0x1a7272ec33b065e 0x39861678e5f8c6e))) (q (q (w 0x398e17682f31c1d 0x52a732c6c10c09 0x1c644654e67807a 0x98420b4e6991b2) (w 0x331c2194e6b84c6 0x19fc6818b7c9cdb 0x1cf472887409a07 0x39be32286ac9ca3)) (q (w 0x232a6cec68b1b39 0x1cf2738c8c10e42 0x2352739c6e7079a 0x19fc73ac8cb0e3a) (w 0x9a43594e779ce6 0x1c2c3998e528d67 0x348273cc65317fa 0x23445338d218ca6))))) (q (q (q (q (w 0x39ec6a687069cf7 0x194c4688e7914ce 0x39e65f285f29a9b 0x1efc5628d190bd9) (w 0x230c43a81e10802 0xe2c1c682690766 0x194c383873f06c2 0x1c5c46a4d198ad2)) (q (w 0x17b273dc8d90cfe 0x342e3df8ac51a16 0x342c20182c50d59 0xecc1e9889903b6) (w 0x194c2b48e7b0e82 0x342e6a68d190db2 0x342e68583e71185 0x23345e584f311bd))) (q (q (w 0x237e6a688d11a16 0x235436c871711b1 0x383c46f8c7317fa 0x1b945fe48df9cee) (w 0x346633f873c9a17 0x1c1a46fc8df1ce1 0x13f42194d4d8716 0x39de1628a3a89fb)) (q (w 0x1474694800908ad 0x34a627c8d6a8a3b 0x329e3008ca7075d 0x1c0c13884790cbd) (w 0x39ee38a88dc8e07 0x292a73ec7151181 0x35c273fc47908da 0x9141208319001a)))) (q (q (q (w 0x35043428e569d03 0x1c844604e838912 0x1ed424786791912 0x180466385171196) (w 0x1924740862c9d0b 0x33dc1518c891c1e 0x32263008d410cf2 0x8ea740c71311b9)) (q (w 0x9fe111827f0cbe 0x3a1436386df1cad 0x11442218e830866 0x39c2741c60111a2) (w 0x2428d4e85875a 0x14643da4e8788aa 0x34c47434e8988a6 0x3a143668cc71d12))) (q (q (w 0x3a0c300866d00b2 0x3a1604e8df69a63 0x90445e849300a6 0xcd43438e0f04c2) (w 0x198c36386cd1966 0x11ac22384711aba 0x3a0c46388d10852 0x18046988df10ce6)) (q (w 0x11546a18e808cc7 0x10cc4658493000e 0x23446988df10cc6 0x3222331ce830c02) (w 0x144c6a186c70dc6 0x1b8e300842d198e 0x134c16781db1609 0x23342df88c3077a)))))) (q (q (q (q (w 0x6ac64883e91132 0xc2c364833f0682 0x22f4112865f0476 0xef646b88dd0962) (w 0x18b413682731d09 0x383c3648319048a 0x32cc2aa83bd0dde 0x10cc34084ad0d0a)) (q (w 0x115445e88c10dc6 0xa2402a828b00a2 0x231c4688007001a 0x19e46a082a31d06) (w 0x32ca1dec6010cc6 0x114c74486e31812 0x198c6a0860111a2 0x3a1c3428cb28b7f))) (q (q (w 0x39f2371c6010866 0xa8c46e883b061e 0x331c21686791a82 0x13342d2483b8c02) (w 0x2cfc41b869b09a2 0x15d42a687e715f6 0x142429c814f10ea 0x235c32f86c704e2)) (q (w 0x20ec391867f0dbe 0xac371851f1abe 0x32e422a8635004e 0x23441de85bf1192) (w 0x180435a88cf118a 0x236c74188c7086a 0xef63318d410cf6 0xc2c36486e11cf5)))) (q (q (w 0x3a141308e0f0476 0xa2c02888bd1182 0x350415188c70512 0x11bc23586630cf2) (w 0xef46ae8e8308e2 0x15d466144cd8c02 0x2ec0a7887509a3 0xc5c36685091262)) (w 0x91412088bf1ae2 0xa8c3708e0f04c6 0x1b3c30086791a82 0x483)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,1349335297463611990350640413746811213680492578),(31,954875282531164297),(34,109412682498185),(91,8117414157133615882380),(102,703177750965524787600633831443),(114,1425454),(117,1040450275608092807),(146,8966185102140568354862),(176,1121528814205796553),(190,102265185861787),(191,1026944424327389391),(247,7674696811761380884625),(264,91819019944070),(265,94018043199622),(266,98416089710726),(267,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(279,194621209395299),(285,8560329705972183711912),(286,10847144907794660253702),(288,1551068840320843082101422368432715305618855989118386233374),(295,819750800968704134),(296,1035923583082487942),(297,1049465169229701254),(298,1035927981531652230),(301,1139544862318362829),(317,10994736881380184383498),(319,5030631863957386563715866889134251),(326,837765199746654346),(327,1053937981860438154),(328,1053944578930204810),(341,75264598474127207284015278),(382,1080969475564880016),(383,8302007727800959885463),(388,11289920815357093109778),(396,837769598330101906),(397,1103514961828012178),(404,29319845686869884500394006),(414,121508719665298),(457,1116998273120780440),(458,11806208971939372072977),(459,9150449853405299318936),(471,9187577560622870315190),(478,614091710400100361194259595294),(481,11806479192865420607517),(498,9039899997201130422428),(515,1139547609419415733),(516,1026942225236975816),(521,75264635255000071962632344),(529,1139543212648243401),(530,14942313105852063088706),(542,886463599420017561080559157320),(543,12027736546106405347334),(577,1085496717980852429),(578,626471110829865672536963514556),(579,827043686533867342118183862342),(588,13245271208861257801798),(592,124523344331401877609070604),(605,9187564044325960188108),(614,614091710400100360641752162334),(616,4464634531228745654297),(623,2028478670243140771177216585777168),(636,1121521666105204940),(638,8892357580805304320145),(641,8265082710607321956496),(645,118211593429015),(646,12618090910408166268950),(648,12470512453668838203410),(650,8412683687543608770707),(654,599232500218713724553526886600),(703,1121523315976560841),(720,1117015867454570648),(722,511805285337479959051515661745160391819330),(725,8523422702080295076047),(739,1135030814645682332),(748,1121530463808970968),(749,36574175493945280184918033),(750,138553297805468),(753,8892357587952868163744),(767,16242262243),(769,15705358563),(770,16242229475),(771,136355885326525),(772,245127845437653925773738852358),(774,13429788191944845393964),(796,9187573052624927908041),(800,2271889873848535090615370251567138),(801,13282196222757367775272),(812,1117024664621465768),(813,1080992019110232232),(814,5111781311226121239412233716981960),(815,1117024664621220008),(817,614091710400100362843527036958),(818,8892357587952868188320),(827,9335174031210683580598),(830,8523422699331046203596),(840,1080994218401956012),(841,9298244509318241452204),(842,1135039063399170220),(857,8892393620597372297385),(861,7626953570371634206016490371997718),(872,309521584070535900715876286496),(873,13872496542212319518776),(875,13724936101522781667380),(885,9150688575525389566132),(886,1117027414004367540),(887,1135043461982617780),(889,1020099166546597742856454406176),(897,131957033476281),(929,9335137998014946812064),(931,14351864145614343323654),(932,1035945575932575878),(933,14499438098204019736582),(934,14647012050793696149510),(935,14315123789751604543522),(936,2312442300355490579888528234397714),(937,14942159955973048975366),(938,15089733908562725388294),(939,15089887040847405711394),(940,279805884750272098667825020966),(941,3023169),(942,1932097572630560800),(943,3547439),(947,3318037),(949,3449113),(950,3514649),(951,3547417),(953,3416349),(954,3547421),(955,3383583),(958,3514655),(959,106691061284777037918363670),(960,14499591230488700059682),(961,14647165183078376472610),(962,14794739135668052885538),(963,3187043),(964,3187015),(965,1139547611231617208),(967,1121523865128444088),(968,3186987),(971,1445681871819456550),(973,3481903),(975,9150548936445525671993),(976,3186995),(979,3350835),(980,9335079445721024831641),(981,3449143),(984,3547447),(986,711649014735487006),(992,3547457),(993,3252579),(994,2515308503280075497716417898545186),(995,2028466291749516060052333485178886),(996,114363102470279),(997,15052993570294320398402),(998,3318087),(999,1035908187906162790),(1000,3187019),(1002,1089951383434608754),(1003,1121530461929537689),(1005,8966180598543021744334),(1006,3514703),(1007,1026944424662892697),(1009,1062978719843991756),(1010,3449175),(1012,3514711),(1014,3383643),(1015,8560329705974532849870),(1016,1080944184179867760),(1020,11437373169657520209951),(1021,702641815480746012),(1023,1116972981198831736),(1024,1053922586415644778),(1027,1040450275608019079),(1028,36574286156377732552261664),(1029,31435871654542306642804758),(1032,819754099772031030),(1034,13318999609771288756258),(1037,1121521666105114777),(1038,1661881594719895584),(1039,4316799350066922192914),(1042,129206576603275),(1043,614091710584585833374241325254),(1048,14905496195391520399378),(1050,8929287106547042967691),(1052,4103505916690493054526937070523963172245274690),(1057,1094498417932353582),(1058,1139540462862295211),(1059,1013428677374484683),(1060,626471110239484295984830455961),(1064,7464483870335431241857682461565031),(1065,34156139369260888915304480),(1083,684627416971264024),(1084,1589832797848731696),(1101,9335137998014275797193),(1102,9335174022963675136160),(1117,571996610281023758743960379530),(1135,9335174030106943537182),(1136,1121528814205984976),(1138,819735405792378934),(1140,837749804301860922),(1142,864771402066083904),(1144,927821796849270862),(1146,963869287847886934),(1148,80273610948698),(1150,1008886590141939808),(1151,7822338331537795268742),(1152,864777995175854127),(1154,837771247530205330),(1156,1117015867454570701),(1158,8412526043962317013138),(1160,1139544312226742453),(1161,1135006073687965820),(1163,1950089428668301334),(1164,72846340947973834312122568),(1169,8966090515553747280019),(1170,8412710709691397300424),(1171,1612413468148555814),(1172,34155991763778151360233489),(1173,871613158451873708387380494358),(1174,7626800096939443895885715120914528),(1176,116009685147786),(1177,1040450275608486035),(1293,864786795631353905),(1294,1044962121035997319),(1295,1026940026280878284),(1296,13893189713),(1297,13893189833),(1298,8412683683694915084441),(1299,3383655),(1300,1292568831210225696),(1301,1445673074652561430),(1302,9150621011627119288416),(1303,9150621011629736509529),(1304,69518842983037269615321177),(1305,2810177),(1306,9150666047626010296409),(1307,10551947470165694996502),(1308,129206509478033),(1309,1950094376537817120),(1310,3449209),(1311,1445722007819452472),(1312,1445722008624889912),(1313,36574286156377732283760672),(1314,3088753),(1315,11806425149669892161553),(1316,9150593986187708997784),(1317,1094503917638443206),(1318,9298244509318241714379),(1319,1026940026482163865),(1320,3383599),(1321,1697910392007360544),(1322,299615645461932312132019552281),(1323,36574286124865180886564896),(1324,12986944725439260139551),(1325,13872496542763753201752),(1326,29319698112917294823981078),(1327,3088695),(1328,1896081971361808440),(1329,2892087),(1330,36573843430029008950460454),(1331,125359158403281),(1332,2028448957264014187371642338213922),(1333,3481959),(1334,569521334997426736627015319752),(1335,972895730904776839),(1336,72846451646456524242059469),(1337,1026940026280878283),(1338,1026940026280861894),(1339,113813212455110),(1340,2150183023526277184971203076702218),(1341,1026937277300465809),(1342,3547423),(1343,36574286156395326617550880),(1344,281390219126316311108330459184358956596295704282497058),(1345,11142297321521979711530),(1346,13893156945),(1347,11806425149669892284448),(1348,1080949679992873053),(1349,9335151511563212128460),(1350,8670739917045080899614),(1351,8412670174545569169553),(1352,8412683683694915035271),(1353,1523819),(1354,1008885485730537503),(1355,1094477525801844870),(1356,932354531118497878),(1357,123708951281809),(1358,11437526296992653131814),(1359,1135043461982617785),(1360,118211527385238),(1361,3023207),(1362,34156139369264188121284678),(1363,72846267160992591470190726),(1364,837771247731761298),(1365,139104596893867),(1366,1139543212648366288),(1367,1121523864993988761),(1368,1139547611231568050),(1369,851266649557827642),(1370,132506252337354),(1371,1013424278857842841),(1372,1085491219751624864),(1373,1121530463808848073),(1374,9298244509316563960009),(1375,963850593868234838),(1376,7969714099905478328377),(1377,55314591967526261657600136),(1378,3514721),(1379,2892097),(1380,1445708812874547232),(1381,29319845686888028388589600),(1382,1085491219751575712),(1383,1099011914909532372),(1384,16912957498),(1385,707150362641645626),(1386,1134987379708313724),(1387,9335079445721628926112),(1388,1040449725382910154),(1389,9335079445721024561305),(1390,1139536065151606984),(1391,29319845722916825407553568),(1392,9335065899184390094926),(1393,1139536612692541596),(1394,1396217593001721878),(1395,3383607),(1396,36574286156372784414244886),(1397,1445722008624758840),(1398,2629943),(1399,19647073926779507122053142),(1400,2810167),(1401,1292563883072208918),(1402,16980418780),(1403,2810143),(1404,26599578080260235488083990),(1405,3383639),(1406,3088727),(1407,2547999),(1408,9150593984536427307062),(1409,2892119),(1411,9150593972441799458873),(1412,68008792688825782694953014),(1413,14315123807345938333762),(1414,16980418748),(1415,16309330098),(1416,1062978718233223343),(1417,1139547611231699122),(1418,1094504467595583658),(1419,3383631),(1420,29319698112943136233275424),(1421,127008023118031),(1422,118211460325577),(1423,113261375897744),(1424,1139547611231748312),(1425,1139543210634641553),(1426,1085494517078286505),(1427,2941271),(1428,1917114),(1429,626471413208890032881827225804),(1430,16616688715106468934918845048620662790),(1431,13208413754460270542886),(1432,8412728725739442659529),(1433,74962256293719262833090758),(1434,118211795427475),(1435,132505111175335),(1436,74962293209726508034556072),(1437,16711983288),(1438,132505715417264),(1439,3481969),(1440,121509995208909),(1441,1026944424327373002),(1442,129206173802669),(1443,1135039063399211180),(1444,1121523315305160857),(1445,127007553347719),(1446,6494024117452704669832),(1447,118211460325511),(1448,1116998273120780461),(1449,1035877396009836583),(1450,1035927975893524519),(1451,65289669010057027776749704),(1452,2028448957264014187361744988487686),(1453,2028404384168011861222355525255174),(1454,1693481561117065272),(1455,13872496542762679066649),(1456,114363102060679),(1457,36573843362457421347078166),(1458,1116976274834137143),(1459,1067478470241165512),(1460,1085492868750647503),(1461,13872496542762075086873),(1462,13208332681418425950255),(1463,139104060145781),(1464,11806461178466844147744),(1465,13872496541113814548536),(1466,1139543212648317098),(1467,132506923425997),(1468,1661864000386105376),(1469,8357145114802306061043868258205728),(1470,1139544862318485724),(1471,7084261359569871495198),(1472,1445686270402904086),(1473,19647258430258388293386262),(1474,1139539913106604205),(1475,1008893187614048303),(1476,139104060407989),(1477,139100838338669),(1478,7121204408759574691976),(1479,132505044328583),(1480,139102986403949),(1481,1085497268072218825),(1482,1080977166776803345),(1483,1085491220020134095),(1484,1139544860908855483),(1485,1139547609688088764),(1486,1080959577744744497),(1487,1080943079768596527),(1488,136905573990505),(1489,3023191),(1490,9150449786876590481433),(1491,127007553347785),(1492,127008694198473),(1493,68917073721256414755258518),(1494,972895730905194646),(1495,1013428127551529110),(1496,68917073721254765286482070),(1497,864770298594459695),(1498,3449191),(1499,127008023109834),(1500,1026942225639637192),(1501,8412710711340798976150),(1502,1049462423001170121),(1503,927847080649941009),(1504,74962293209726508034818248),(1505,1103507267595632840),(1506,1026944424662982860),(1507,7084401006900703273116),(1508,968389382498336903),(1509,1121521666642092236),(1510,1026940026280837319),(1511,1697914241036337190),(1512,1026942225236984008),(1513,13872496542762007986201),(1514,114363102093451),(1515,7084382990303103352984),(1516,75264635363109006095352008),(1517,119310971953353),(1518,1896046233139953686),(1519,972895731106570441),(1520,7261706826296608980219839304622159),(1521,58337054090517623562469515),(1522,1085492869623087313),(1523,1049464071731683532),(1524,134156726853683),(1525,123709555318944),(1526,123709823721632),(1527,139104060383445),(1528,40546382714877364928629657437309501462),(1529,3023201),(1530,133605831188693),(1531,12986944727638752886809),(1532,1121530462063894697),(1533,9187564043225576104141),(1534,136905573990569),(1535,118211594494102),(1536,1400655221998616608),(1537,819734300642893855),(1538,819750799357165599),(1539,626472622208501129055070486728),(1540,9335119983616638746824),(1541,1085489020191482032),(1542,16107044923),(1543,995408229403074696),(1544,1049453076279804105),(1545,26599578134303431016529942),(1546,1292586425544015904),(1547,29319845722898681519357974),(1548,76473229087281614337671356),(1549,1013430876196315281),(1550,11806479192865622130720),(1551,128655075008566),(1552,1099011915513651410),(1553,1139547611231781084),(1554,36574286084320138514333728),(1555,8855450584058294812829),(1556,1139539913106481325),(1557,1085497268139204777),(1558,1121528813870252208),(1559,1544788004408262688),(1560,29319698144468883111936022),(1561,7626978365443625745080110658355225),(1562,10551803340134145040406),(1563,5756068777307792465944),(1564,1040456872678252694),(1565,900821639964467334),(1566,1139539913509298381),(1567,1099011914909311159),(1568,1139547609687875765),(1569,14462706746241732370438),(1570,1292563883072307222),(1571,1013428126947156118),(1572,8892389114798990287048),(1573,9150404751430072582169),(1574,819750794995089425),(1575,9187577559523492823249),(1576,13577312604388730871887),(1577,26599578080272879938953242),(1578,626472622171585122908373622984),(1579,1085494518957400233),(1580,1035925232752582790),(1581,1026942225639629000),(1582,1094503917571096746),(1583,1139544311555645621),(1584,1950094376806252576),(1585,1139544312227045589),(1586,55616491349509745386070151),(1587,1026940026213753030),(1588,720663362091008139),(1589,1139540462862180509),(1590,1026938926433222791),(1591,1013428677374058641),(1592,123709823844433),(1593,9335174030111171870889),(1594,123709354016928),(1595,65288783422205408773849233),(1596,10551929453568162258970),(1597,34156139261156903793066016),(1598,927841582420713503),(1599,6494033124652764766344),(1600,1585381974309830688),(1601,132506252337350),(1602,34156139369260889183813712),(1603,1950088878576943126),(1605,118761685926023),(1606,8486475169637500305608),(1607,1121523865061089449),(1608,130307229155533),(1609,819741998902067247),(1610,13577312604388260962352),(1611,1121520017039089872),(1612,132506990280809),(1613,9335151509363786260680),(1614,129206576603341),(1615,36573585126059736060657689),(1616,2515308503280075497729613917339700),(1617,13208413754460270772294),(1618,1121523315976634537),(1619,9187577560622870356153),(1620,1044962122311065769),(1621,1121523315976364201),(1622,1121529913046130869),(1623,927847086958313519),(1624,626472924476854022259514900667),(1625,76171477315282266889027794),(1626,851278747542053002),(1627,70126220951341723301773511),(1629,1040450275608510671),(1630,1080992019110232241),(1631,96718234826095207838384153),(1632,11326598117525976858630),(1633,36574286084332234618626073),(1634,86441553801710807428620317),(1635,133605831123122),(1636,123615100291544634567647238),(1637,626472924366164552817562976456),(1638,931043344219167655751412547668),(1639,8966158070098450620623),(1640,119311374639255),(1641,123708816728209),(1642,299615645461891771489036132384),(1643,596758433233301074223644999712),(1644,810743601982406702),(1645,1044962122311327951),(1646,837755303000883335),(1647,1139540462862344379),(1648,57126209611323005865492512),(1649,117269494144196338226946082),(1650,26599578134303431016529945),(1651,1950094376806318112),(1652,117570471139428293165596682),(1653,76473450479742294387597524),(1654,1139544862318100653),(1655,851282596369686674),(1656,70730646913614396473835720),(1657,1932159145617358880),(1658,1139544860908806301),(1659,76171292834334579537576138),(1660,12618009843415447429145),(1661,122407096840658888262115334),(1662,9335137998015013961932),(1663,849303339624973870246088081440),(1664,34155991687204313848217632),(1665,1139543212648267957),(1666,1026944424931295389),(1667,76473708765677925569274061),(1668,1062978719844114637),(1669,1139547609419653289),(1670,29319845722916825407553565),(1671,9335137998015148269772),(1672,936828446482432033),(1673,122105197422654854925770786),(1674,1013430876330262673),(1675,1026940026482221263),(1676,1139544862318485692),(1677,133604757094517),(1678,972895731106177177),(1679,1139536064882999453),(1680,1121528812326559913),(1681,9335169527061367455961),(1682,626472924476876542457211945160),(1683,11806353092076122865689),(1684,9187505488733570433170),(1685,1085494518957662409),(1686,75264192600716640590938286),(1687,1040450275608436886),(1689,8966203116541158547657),(1690,132506990485703),(1691,132506990485680),(1692,119310904795334),(1693,1441249191900151840),(1694,1085495067505336465),(1695,623996742166823858302160109778),(1696,1094504467595583690),(1697,1139544311555875029),(1698,1139544311555596466),(1699,1139544311555612853),(1700,68915893012521213693763723),(1701,7674768884197953249416),(1702,1121530463204679849),(1703,1445708812874612768),(1704,133605831155925),(1705,1589806406616678432),(1706,623996742166823858300951838766),(1707,1058460275534569670),(1708,851282595832750218),(1709,8670996651920655474888),(1710,127008761258150),(1711,1094503917571219669),(1712,1067481768171782315),(1713,29319845722916825340444701),(1714,1135043461982617789),(1715,139104597278893),(1716,1094493471136465043),(1717,119311374639250),(1718,10551785325735635533849),(1719,1121529911972421813),(1720,8670987639222433071242),(1721,76473745650164372365574357),(1722,626472924366146538418785059016),(1723,1103507267192979656),(1724,8707921672962181816519),(1725,1139544861915447469),(1726,100059853537310),(1727,1008927826257715356),(1728,123616834470152191827386402),(1729,12654903332112488210463),(1730,1026942225639661768),(1731,1139544860908757149),(1732,127008023109713),(1733,1044962122311000233),(1734,1094493471136735379),(1735,1589806406348177440),(1736,1121529913046376658),(1737,8929034874177625145458),(1738,76472675500278829288685715),(1739,139102986313901),(1740,1080943082922958895),(1741,1121529913046163637),(1742,1139543210836074669),(1743,554662729758529199673098903609),(1744,5829873742162616893457),(1745,96218676338727),(1746,968388282987135111),(1747,972895730300936330),(1748,571996609764109550677930729494),(1749,76473708761179824573505709),(1750,67707778714526292569571424),(1751,98416425255046),(1752,1103484175502434450),(1753,8966135548799832473746),(1754,73450730012249808406995078),(1755,968361341193633882),(1756,8523413684433464967302),(1757,684600475714592801),(1758,968391031765778567),(1759,8892267485169968095368),(1760,69823804979450584575099014),(1761,1135039063399309484),(1762,1040450824827379878),(1763,48060409819999336426815512),(1764,1040455773166624934),(1765,1612398074918617126),(1766,69823804979453883109982342),(1767,9335151502765642449052),(1768,6862837375892594237487),(1769,129206508937297),(1770,15369437304),(1771,11031603344631304355874),(1772,279794095952418218034696757270),(1773,11437499272096421175334),(1774,128107534688406),(1775,1445686270402904102),(1776,118211393167510),(1777,963870386017198219),(1778,8486511180284925698087),(1779,75264192600716640389611694),(1780,8412728726288862544029),(1781,8412728721337906045073),(1782,1049465171377447046),(1783,1035947225669755014),(1784,129207784546474),(1785,927843788424085562),(1786,138551350526011),(1787,86871082917935),(1788,113260302041135),(1789,13577312602188029493265),(1790,1008893184392683567),(1791,12617969311018801094687),(1792,515045322516402924517489442863),(1793,62871706577752443885592712),(1794,8265006123021417054241),(1795,1085496717980573866),(1796,8412553066109837049914),(1797,138550679658550),(1798,16912924726),(1799,810742502202261534),(1800,76473708765686170228523181),(1801,864790096045736000),(1802,9298276039463032791218),(1803,36574286124867380446691360),(1804,1116998273120755879),(1805,69823804974949734867583110),(1806,1094503917571063974),(1807,8486466149785069477952),(1808,1094503917638443174),(1809,1860043827621675046),(1810,121510397894802),(1811,65289410570967669760229511),(1812,1139539913509019818),(1813,1139539913509036205),(1814,113259362074671),(1815,74962293205222904917500072),(1816,1116976276981891161),(1817,8892375604000980631728),(1818,36574175471427282584936465),(1819,927843781712404497),(1820,8264979100320718872634),(1821,1139543212648366256),(1822,8301958174457740894356),(1823,9187505475537685807239),(1824,684626313499500568),(1825,9298172441827256565916),(1826,1139547611231781052),(1827,53199082463666751790989448),(1828,9335151511563211866284),(1829,65289927304997658451706002),(1830,1026944424327389329),(1831,1067481219825541326),(1832,9335115476167445512380),(1833,1085497268139139241),(1834,12987016787981905813536),(1835,16912728094),(1836,1013431425616298014),(1837,1094498969366208720),(1838,133605830893749),(1839,13577348635934797389872),(1840,111225640025577860217970735),(1841,8892141388778314014750),(1842,134705611301043),(1843,65289410570967669760229521),(1844,16241639454),(1845,869298093518282912),(1846,8966144564796388343986),(1847,1121528814205984944),(1848,12483543070),(1849,1139547610761617589),(1850,15704768542),(1851,1950155949793017888),(1852,8892357587952868196564),(1855,1094503917571219657),(1859,7896161342680993431751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc12483ef1ae1 0x53c43a85751986 0x2a7c28489310176 0x2b3c36782411966) (w 0x357446484cd0f6a 0x11b4223844b08e2 0x236c33183bd0852 0xeba120c60111a2)) (q (w 0x2c521dec6c90616 0x32ac70786871556 0x1b6433b86c90616 0x9061208e570c02) (w 0x10ca225c3f11a59 0x33da238c6810c8e 0x1b84238865f084e 0xc2c3648cc70dba))) (q (q (w 0xa146a08db91c1e 0x234400380590512 0x292c300863304ce 0x92c3da42858482) (w 0x1b1c364828d018e 0xa32266c6dd1b36 0x31c18787b50496 0xa322dfc6c70d92)) (q (w 0xae2331c24907de 0x2b418487a119c6 0x1d7c3d8834b068e 0x230c1b586f71082) (w 0xe6446788b907ce 0x18d435a88bd051a 0xc7413b82311496 0x198c45f88db0d9e)))) (q (q (q (w 0xa1411484cd0b7e 0xc7630082410c66 0xc7415987151519 0x8a42df86e111ba) (w 0xa1412086010c66 0xc762da8740850b 0xa1470782831ce1 0x292c300863304ce)) (q (w 0xc3c73842858482 0x1a1c70786e10d92 0x904525863304ce 0x395c30082850ce6) (w 0xa161ae85648483 0x133668f83e10e89 0x16fe4b5857510f9 0x1b8e4a7857510f5))) (q (q (w 0x222241dc4750cbd 0x279245ec56f0aea 0x22f645e88950ae2 0x233e4da857b1109) (w 0x24c6214842d0a09 0x233e45e88cf1385 0x2a364418571133d 0x2a7e2ae846f1919)) (q (w 0x278a582ca6b0c3d 0x10a644c8930ae2 0x12d40354cab88ee 0x69c0d68741009e) (w 0x109c3ef8acc9967 0x13b427f8df89973 0x2fc1ac8db09987 0x354428985610d8e))))) (q (q (q (q (w 0x90446c4ce3998e 0x2af62138abc8483 0x34c621384951445 0x20026b6c1bd1ad9) (w 0x27b471f800f0022 0x23026d8c38b070a 0x2332707c3ef07ee 0x2a5654a884f03c6)) (q (w 0x1d0271ece3d0fbd 0x1c8449f4e3f8d0a 0x39f61f38e7b926a 0x21460284e51275) (w 0x15f40bf4915922a 0x2f142fd4e818bf2 0x3a1606b81529d07 0x12b439f86e90865))) (q (q (w 0x2f0a744c229168e 0x299c728873f095a 0x76c5654e8b88e6 0x206c1c38e849d1b) (w 0x109c216859e9d1f 0x33462ab8cd09d23 0x381273ec3e91cf9 0x444864a95952a)) (q (w 0x20c635c8830921b 0x36aa702c4e902c1 0x184441a4dab8456 0x21262c08848906b) (w 0x367a749c47317b5 0x83c3044d9f87fa 0x38461148e108c13 0x35ca238c61508e1)))) (q (q (q (w 0x88c71744318862 0x133611584cc9ae7 0xd7a717c22d1d1d 0x185474446638cc6) (w 0x46c004811e9d13 0x47e2e988488237 0x1a42424c1e1193d 0x7f408d46918546)) (q (w 0x70c45b41eb83d6 0x25847044c9f93ce 0x331c37786c89c13 0x292c3008cb69d1f) (w 0x33760038cdc996f 0x94e016862904a5 0x19b402c82a30521 0x3a5621c86208c53))) (q (q (w 0x1f8a74bc4a30925 0x18442178e998c2a 0x184c30a86ac9d37 0x3a7e0ea88a29d3b) (w 0x3a863168d5d0cbd 0x3a8e50286371431 0x19cc33880590519 0x16414f828c9d4b)) (q (w 0x1cf2753cb151a82 0x20543214ea98822 0x1f1e21b87c6902b 0x268a19fc33f0e0d) (w 0x1a52755c86309ae 0x2852756c6731be2 0x1cfa757ca010c6e 0x443ff4eb187c6)))))) (q (q (q (q (q (w 0x1ffe4fc800b001e 0x1d2270dce1b0c65 0x1bea3a4c007091e 0x2f40bd4a5394a6) (w 0x3ad625a806c9d67 0x3ade34586eb19d9 0x2c0078011042d 0x441084eb98c22)) (q (w 0x1ece3c287b29d77 0x3042371c6e31279 0x1bda608c65b08ea 0x55c3aa4ebd8c6e) (w 0x370c33a415982b2 0x1bae375873c9b87 0x15842b3846d1771 0x1b9429d87089d7f))) (q (q (w 0x3b0e31b861e9d83 0x2d8a762c439118d 0x3b1e1b7857501da 0x3ae2764c3050691) (w 0x35363838d4d070a 0x3b2e1bc837f1d71 0x19146968de71799 0x379e1c787089a5b)) (q (w 0x371e2a481131b8d 0x222c007801110ed 0x2002766c88b0016 0x27b4008800f0016) (w 0x4400582129d9f 0x3c00588f09da3 0x24ea478c9a50022 0x1ab2769c9a7046e)))) (q (q (q (w 0x1ac276ac7070e6a 0x194c76bc70b1d16 0x3b5a76cc22705e2 0x1aba76bc6f11baa) (w 0x1b9421986891ca2 0x1a2476084329db7 0x194476d873d0e7e 0x3b5e3788dd51dae)) (q (w 0x3b6e39e86a50e0d 0x3b5a0adc15b1151 0x1c5c7674edb9db6 0x2c6c9821316ea) (w 0x1b9c75c8011001e 0x3b6476d86170db2 0x336276bced705d6 0x1c6c7044cd987d6))) (q (q (w 0x24345898d930792 0x1bc46ea80111d72 0x375676b83d707b6 0x215a76cc6d90e0d) (w 0x5c40ad4e379c6e 0xbc43298ed482b7 0x17da6eaced71baa 0x1c8447c4ed595ba)) (q (w 0x1c7c1f38e089daf 0xe1433f868b1d9e 0x36c276dcdd50716 0x2c4c6c9871716ea) (w 0x3ae410a82131dbb 0x3b7e6ea83850716 0xe64554828d1db9 0xe141c58eb906f6))))) (q (q (q (q (w 0x1cf276ec2b31baa 0x3b744b08ee18792 0xe1476f800b0c2e 0x3b7676d8dd50716) (w 0x1c5c6d88ea91c75 0x3b845548b131b26 0x3b7400786170c26 0xe2c75c837b1db6)) (q (w 0x1ab21bdcdd5070a 0xdec00886130822 0x37541c2838b1db6 0xdec00886170e7a) (w 0x37541c583851db6 0x37541c5838519b2 0x10465e88c8a86f7 0x375435686ff19d9))) (q (q (w 0x3b6c1bd83db05d6 0x21b403b89ac86f7 0x1c6c38b896497a3 0x3e4073888499b3) (w 0x202e11b880a9b63 0x3c008800b11f9 0x7640ea884a9bab 0x69c027806a9d53)) (q (w 0x5c444c4edb835a 0x574450416782ce 0x21ec074893c9dbb 0x7244314edf9b62) (w 0x276c6ea4ee1838a 0x364e0088d929bab 0x3b8e42b80731181 0x280a772c0731195)))) (q (q (q (w 0x2182773c94f046e 0x13c43584ee59dca 0x3bae07c834a9dd3 0x2de61678b791cc1) (w 0x1ade37b86b70c3d 0x2a7430f86cf17d1 0x28f43d58bb50dee 0x38a61418e2897d3)) (q (w 0x100a776cdfd1345 0x71c2004eef859e 0xc0c1a64ef186d2 0x3bd625a86949de7) (w 0x3bde080810b0425 0x1c1c383790231 0x1e9c4194ef9801a 0x185c30987048f4f))) (q (q (w 0x2e7c50d89809df7 0x2e7e13482f89437 0x27c04d826b05f1 0xe1c1c688f09dfb) (w 0xda45c08cbe9dff 0x3c0605f85609703 0x2ada781c53d0b45 0x8a41cb4ab783d2)) (q (w 0x217c03988c8872f 0x349a783c91f1e0b 0x12c13d4f098f82 0x36066c088329e17) (w 0x247a785cf0b0571 0xd943ab4f0d859e 0x2144644f0f86da 0x3c4e0bb8abe9e23))))))) (q (q (q (q (q (q (w 0x1cbe37b872f0d39 0x28278acd5d0865 0x3c5e11d826104ca 0x296278cc37d1d71) (w 0x19a42624f1b8ad2 0x3c7e3cf84049e3b 0x1d1a790c47d0141 0x1d44cf4f2382da)) (q (w 0x19b42624f2590be 0x3ca638989b29e4f 0x19d2795cd35098d 0x3cbe3408f2d8912) (w 0x17ea798c06711e9 0x172c7264f3389de 0x334c3ef85fb0bee 0x26d442f88a71e6b))) (q (q (w 0x6ec0e781cb0382 0x3cde0e388851372 0x3ce65e0846f0d55 0x146a6fdc2d91bf5) (w 0x1d1a79dc6cd198e 0x13843ef4f3d81ea 0x3d063248e3a9e7f 0x1a2c3a08d371a3d)) (q (w 0x17ac33d831c9e87 0x1efc59f8ac50d3e 0x1b3c5ae4f458f7a 0x3d1e39089b296bb) (w 0x1f7c2fb4f4992b2 0x3d365b486b09e97 0x3d3e3bb83a10369 0x6d43bc839b17b9)))) (q (q (q (w 0x3d4601e80a097bb 0x17ca7a7cf4f0691 0x3a2c2fc4f5382fe 0x206c3854f558bee) (w 0xcc419a873e9eaf 0x3d6e3288e329eb3 0x1cfa7aec6cf16f9 0x16447264f5f8a7a)) (q (w 0x1cfa7b0c5f70bf2 0x2144cf4f638db2 0x292c2418d2c9ecb 0x12c42194d2d8c02) (w 0x3ba27b3c6af167a 0x5a47914f6985ea 0x3dae5d385a29e47 0x179a79ec0ef1e79))) (q (q (w 0x2f2c2fd4f6d8af2 0x172e2e585cf02fe 0x17e42fd85cf1795 0x3dc634484329edf) (w 0x19da7b9c6e516d1 0x26f44e08f758c02 0x3de618c86c89eef 0x3dee03f80790ea5)) (q (w 0x1cfa7bec6250985 0x19fc3574f7f8dbe 0x180436f8f149f03 0x3e0e76f88c89e2b) (w 0x86a7b3c53b1ecd 0x13b43584f859ef6 0x386e3008e1a9f0f 0x3e2614f82a90ce9))))) (q (q (q (q (w 0x1abc358868d0975 0x13f627b84fc8977 0xbb447a44bb8976 0xcdc39e468d85e6) (w 0x3fc55f4f8b8676 0x3b6423c8cbc9f1b 0x11e468f4cbd8f16 0x3e3e3c58ed91ec6)) (q (w 0x351a654c2711951 0x1a1478a4f918c02 0x1bec29486d69e2b 0x1c7c4ac4f938dee) (w 0xd846a94f95937a 0x2e6e68f8b9a9aa7 0x17ca7cbc6e71c91 0x19542194f999986))) (q (q (w 0x3e765e585f69f37 0x3a127b0c1ff1ec1 0x1c4c4e74f9f86ee 0x1c4c4ba4fa18e22) (w 0x1c3c4e94fa3930e 0x330666083089f4b 0x3e9e50c85bb13a9 0x1be27d4c07512e1)) (q (w 0x1cc641b84010e62 0x3ba25b8c2cd16e1 0x1dc40b94fab8c92 0x10742a941738e9a) (w 0x2bc0b947718832 0x8340578cc09f5b 0xd9c16a8404841b 0x3e46228c7885ab)))) (q (q (q (w 0xf163d983c4988b 0x3e923d9c5a91825 0x10e45b64cc18e26 0x3ebe01d814e9f4b) (w 0x3ec636186c5075d 0x3ece15682a51cdd 0x21aa7daccaf01c9 0x1cc4384fb780e6)) (q (w 0x3eee23e80429f73 0x2e5442e84d310d5 0x275c38c8a16972b 0x57460b4fbd9982) (w 0x3efe38889de982f 0x26ba67dc07f19f5 0x1c444a84fc1810a 0xda40768b8292a3))) (q (q (w 0x14ec23c859e9f87 0x1ac27e2c7090e0e 0x3f1e278865305e6 0x22fa7e4c0690865) (w 0x312c43d4fcb98fa 0x2e9443f4c4b96ca 0x3b443a4ba596ca 0x381a7e6c5491dbe)) (q (w 0x2efc42c4fcf8506 0x34b63228d2c977f 0x21b2768c00f1da1 0xe1c3844fd180e6) (w 0x1cc42c4fd38dce 0x3f5e36c8ace9fab 0x3052796c6851e59 0x282260accc50b7a)))))) (q (q (q (q (q (w 0x19c27ecc7190e3a 0xf346ea4fdb9ab6 0x3cf45854fdd87a2 0x305a7f0c0791fbf) (w 0x1c744ef4c178b7a 0x26a438b89ac9fc7 0x364e4fa8d929fcb 0x26a64d0871d1351)) (q (w 0x3f9e437836b10a9 0x3fa62018401059a 0x236a7f5c08511ad 0xb3c64a4fed810a) (w 0x1f042018bbe992b 0x2fcc72a4bbf8ffa 0x2fcc6284fef992a 0x21e472a4bf39caa))) (q (q (w 0x16ec430487989a6 0x5744e84ff190e2 0x2b1c5434ff39162 0x1c3c4e04ff59caa) (w 0x17142e087ca9fef 0x1f2c1df87569ff3 0x1cc4304ffb8802 0x3ffe04288c09ffb)) (q (w 0x2cc40f500192ae 0x3ffe7ff80e4a007 0x1bd2802c71513ad 0x218a803c60f0c16) (w 0x984356500980ea 0x4036322870aa017 0x403e4d980f9127d 0x1eca808caed1dd5)))) (q (q (q (w 0x1a404d47b38b5e 0x405640d84e52027 0x405e0e790110809 0x1cb639687271849) (w 0x1dfe3bf87b30bd1 0x3eb23d9c4f11f01 0x22ca7d6c07f00f2 0x1c5c4e950198b7a)) (q (w 0x3c4a7eccfd9139e 0x132c04d4f1382f2 0x407603381a8a037 0x5ee003800902f5) (w 0x60a80fc3351219 0x24d2810c0070012 0xf404d502382e2 0x409e03481a4a04b))) (q (q (w 0x4072814c6e50e11 0x35c0a4501d87c2 0x35c1ef81a6a057 0x40163909004a05b) (w 0x10ca817c6490d61 0xdf463b5031823e 0x1a1c1f08e4498ef 0x34ee3db8d3aa067)) (q (w 0x21327d5c2f31f55 0x188a81ac1db03c6 0x133c7b650378bfa 0xe1c36e8708899f) (w 0x3a5611b8e949edb 0x40e65098711140d 0x3e844eb871d1419 0xdac2b786fa9f43))))) (q (q (q (q (w 0x14ec2a1814aa077 0x281c38e89d0a07b 0x284c38989d0940f 0x40fe1e588f49427) (w 0x410649d836b135d 0x1ffe408836b0ffd 0x30943678b7d1651 0xe343268706a087)) (q (w 0xf841ef8e08a08b 0x2c00887f0a08f 0x76c4525049801e 0x23dc4c68a68a097) (w 0x265c534504d9392 0x1a4a534c90713de 0x249a349c6ad055a 0xaa404c49278c6a))) (q (q (w 0x41461328150a09f 0x414e21986851fb5 0x154282ac3d11219 0x33323e3c54f0f8e) (w 0x70c4514ccd8c7a 0x416614f8ed0a0af 0x70c450505b84da 0x25a438f8a08a0bb)) (q (w 0x2144694cd999b2 0x418604288caa0bf 0x21a2831c07710cd 0x41844d0506580e6) (w 0x259c75e896aa0c3 0xf5c75c506792c6 0x734426506987b6 0x3fac4d5506b8386)))) (q (q (q (w 0x282c38e89d4a0db 0x27f438e89cca0df 0x41ce4868f3aa0e3 0x25b283ac71512c9) (w 0x255a83bc71f0e22 0x327c46e4fff9ffe 0x235438888dc993f 0x41ac6d0884ea0f3)) (q (w 0x37466e889669b43 0x285a568d00515a1 0x25a250bc71b0e2a 0x285e50b896d0e1e) (w 0x2182804d0091199 0x1c4c4e6506b8e26 0x41ae8358870a0f7 0x305283ec1bf1155))) (q (q (w 0x1cc8354c158386 0x3ede7db88d6a0ff 0x2602840cfc50e7d 0x25a2841c89103c2) (w 0x21fa4b4c7190e42 0x274a842c1cf0392 0x421e4b4895b0e36 0x42260e781e110e9)) (q (w 0x422e443872110f9 0x423644387191125 0x1dfe07485710efd 0x41ce0088eb920e5) (w 0x44007800b11f1 0x7240e18872a11f 0x21d40ea8898a123 0x27c48245091a122)))))))) (q (q (q (q (q (q (q (w 0x220c2bd89aea093 0x423e4e5908ea127 0x101a84ac57b12d5 0x77c426440786f2) (w 0x3502754cea910e6 0x21f284bcc5d0546 0x15c44e25095a12a 0x2144d05099912e)) (q (w 0x7340ef8874a137 0x213c0e4884aa13b 0x754458509da13a 0xba420b509f9122) (w 0x41dc83a41f783ee 0x42864868b12a0eb 0x1e2c6a886570b3d 0x19fc75250a39db2))) (q (q (w 0x143457b8a36a14b 0x41dc83a8a0c95ef 0x41d6252805a941b 0x215a0fbc3d903ed) (w 0x6d4039886102e2 0x429e21685a6a0ef 0x69a854c3d91a91 0x184c31550ab8766)) (q (w 0x42b622685648c57 0x3942857c28b0cf1 0x2c75d50b19542 0x5c44d04ebb801e) (w 0x42ce0da80852002 0x26826bdc3db1af5 0x259a85ac9570e42 0x11b42d350b7981a)))) (q (q (q (w 0x256a2d3c5610ace 0x42a420b4e399c72 0x5744ad50b983e6 0x137416886a0a177) (w 0x1d443750bd8c6e 0xb4449450bf935e 0x30d451b88a885a3 0x22442b889be9253)) (q (w 0x21bc03b89aea183 0x3ad61578eb4a187 0x286a77ac2af1de9 0x41c6e34a1b8566) (w 0x3f361a28fcc9b8f 0x29c2823c3d3208d 0x3a7459c4a71885e 0x2cae2e48b2a9673))) (q (q (w 0x3ada40ac60b1029 0x10a47ad4eb78452 0x3c5630b8f149eb7 0x12ea79ac1f11e69) (w 0x8ac7a144bb8456 0x169680385a49e87 0x2caa65cc42b1971 0x3a747b34b2b8dbe)) (q (w 0x12ee17684ba9ecf 0x3d0a60bc1c3182d 0x397c4e84f4387c2 0x431e1518ed0a18b) (w 0x234a864c4dd10c1 0x1c7c43e4ec59d8a 0x1c8443050cb911e 0x31d42d150cd90ae))))) (q (q (q (q (w 0x7144264c758bf6 0x30de61b8874a19f 0x434646e81bd116d 0x433e61b81bd219d) (w 0x178e2fb85910bc5 0x2f6e2fd8bdb18e9 0x262a869c0c10d99 0x15d444747718ee2)) (q (w 0x291452d50d5937a 0x15bc4ae50d79cbe 0x15d4446495992b2 0x41f446650d99376) (w 0x54a6d0cda110c6 0x2712655c5fb1956 0x257283ec9e70ade 0x392529c96b14a6))) (q (q (w 0x6f445550db87ea 0x224c0de88b2a1bb 0x43867e088daa1bf 0x1d02862d0c513a9) (w 0x1c844e650e395ba 0x243436450e592c6 0x35ec39e8eb90c2a 0x22640e8884ea1cf)) (q (w 0x259a0e8d0cf186e 0x15bc4f04c378e36 0x25aa867ca11137e 0x1d442b50e992b2) (w 0x257438f89dea1d7 0x43be21a8ca2a1db 0x3352756c2131d59 0x422446150f186ea)))) (q (q (q (w 0x17c10350f3a10a 0x94287ac0a1013a 0x77c42c50f784ca 0x254c0f0887c83bf) (w 0x43ee1f78ad0a1f3 0x131287ec5410d95 0x1c9c56f50ff80b2 0x15447a451018e52)) (q (w 0x3eba881c0e1021a 0x1c644d0437d86fa 0x4347c64faf935a 0x1e5e3cb84029f1b) (w 0x3354882c3752115 0x254c3908974a20f 0x42543908e30a213 0xfa488490e5220e))) (q (q (w 0x2ca2885c3ef01ca 0x21485a910d8e92 0x442c082810d1ce2 0x1a82082c3ef01ca) (w 0x209485a481d903a 0x2ca440e84cb09a6 0x2ca2885c637059e 0x18546044dd39ba6)) (q (w 0x289c65185fd0ce2 0x123c2208dd30de6 0x42d2379cb29086a 0x144c3798c09810a) (w 0x15842b290871ce2 0x442c2b4856f1e92 0xfa488490e5059e 0xfbc08283f701ca)))))) (q (q (q (q (q (w 0xfdc7384105a1f6 0x374e88486f3839e 0x25fa0efc1df10fd 0x374c082471f8e3e) (w 0x4422082c3ef07d2 0x23a26e9c3ef07d2 0xf047c24ed79dae 0x177c71c88a115be)) (q (w 0x3e16473895512be 0x442e06981f10291 0x1e5c2e082792099 0x1c8445483b91ac6) (w 0x8c487b910b1f0a 0x29418a80ff06be 0x421c866908b1dae 0x136426d80e51ce2))) (q (q (w 0xd841ba837306e2 0xb3c66a82d1103a 0x9e607283f70c6e 0x3d248438d8d1dad) (w 0x439413c85690ade 0x1bcc6e9810507de 0x3d22082c3ef1ba6 0x9e62b4856f0ac2)) (q (w 0x42da168d0571185 0x41608285c187de 0x42d2379c03b001d 0x2bec2a884390e92) (w 0x36368728b290fe6 0x68a7c2c5130d95 0xfd4082504d83e2 0x76c0e78898820b)))) (q (q (q (w 0x73c46342d185a2 0x73c469505792e2 0x73c3da50f792fa 0x73c884510f91da) (w 0x1c841f7896aa223 0x2752082c10513aa 0x44564b591138e42 0x2c2a88bc5b90f95)) (q (w 0x3c43a3882d199a 0x25544738e0f01ee 0xdc46894ccda00e 0x315662a8432a00f) (w 0x2da479551199bc2 0x8545ba8e8ea237 0x447610b82130442 0x42d24b4c3ef12d1))) (q (q (w 0x8bc2658b69003e 0x1d4c31a8803155a 0x28f407b80f10dea 0x16d42f487f51b1a) (w 0x1cf43a086cf0dbe 0x2584872871d0e32 0x1c84473895512be 0x11c5688b290cfe)) (q (w 0x10043a99006803f 0x36343e080f701e2 0x11c2f48adf0ffa 0x21046898c609b1b) (w 0x3dc0788ccd0ea6 0x16e48218c1306e2 0x16d42d485b70b5e 0x11c00f83b31b1a))))) (q (q (q (q (w 0x257c87287190e26 0x1c8470788e712aa 0x7e56883f501ca 0x18d41af8c591c75) (w 0x28f437c86f506c2 0x1b3c2da85e90fea 0x11e33f873d0e82 0x304e133827106bd)) (q (w 0x318633f8e3b1672 0xd7c8528f8b1e31 0x11c6308c59054a 0x7c76b831501fe) (w 0x44247a4877f2116 0x383c1fa867f07d2 0x1c840828ad11652 0x2ab408690b0803f))) (q (q (w 0x1bd41ba86352116 0x17a43fa8a3d0df2 0x1cf43a086cf0b6a 0x11e5688b290cfe) (w 0x88c27b903107c5 0x2ce469b90cd044a 0x422c16282cd0d5e 0x19fc884884915be)) (q (w 0x33361d98ad11652 0x31661af8c5918c1 0x422c7328c61821a 0xf841b08375214a) (w 0x16d471c8b7d2086 0x7c02383b3199a 0x25841f491090bbe 0x2ca41fa80e50e42)))) (q (q (q (w 0x3ce200fc10515a2 0x9e42b28513154e 0x43a484a810d821a 0x258433f801f0ad2) (w 0x25a41f78ad11652 0x7e08285df0e42 0x2d6a13cc3ef210d 0xdcc03f807901e2)) (q (w 0x1f0453e8405036a 0x17a469b87fd058a 0x1d0445485b51a3e 0xe741dc83b7076a) (w 0x23dc4e4898d0766 0x16d482149699396 0x304a553c3751092 0x38ec59c831501fe))) (q (q (w 0x2b7c6c682c51dae 0x39c41fa80e50cfe 0x422c7a48b2907ee 0x2d6e0828ad1154e) (w 0x10e43bc87e52205 0x38488690b52166 0x4292609cf491ce2 0x3b5a689cb750542)) (q (w 0x399462c80ff1826 0x1d0482183611a26 0x422c5ad85b516fa 0x25d47a48969154e) (w 0x23dc4e4898d07d2 0x39433f895b139a 0x2ca41fb8e7107ea 0x31824b4c10515a2))))))) (q (q (q (q (q (q (w 0x410c8458e6506c2 0x344c2da8aa716fa 0x25a40238ccd0766 0x3944e583e912ea) (w 0x4145688b2907ea 0x38c40868f48808f 0x19fc02385690ade 0x9e41f78ad11652)) (q (w 0x7e082801f1396 0x25c2023cb69098d 0x3fdc4e2410d9c3e 0x2a9e04f8df892d3) (w 0x3925adcb690981 0x1c644c14c1387f2 0x318673b87fc98b3 0x212a6c6c3ef1651))) (q (q (w 0x25d2707c1e303c2 0x44447384c5998b2 0x38e627888249c3f 0x399662a8ddd1559) (w 0xfa41fb83ef1c3d 0x14cc219401f803e 0x228c0ec88589cef 0x73c4bd4f19a06a)) (q (w 0x359c7584f3991a2 0x2e465c88e5e9acf 0xa32758c1c71105 0x326a7fbc6751f12) (w 0x3e12803c4270d0a 0x1cbc1ff4f858dbe 0x289c3e08821106e 0x144c5d55031901e)))) (q (q (q (w 0x1b3281ac4e102fe 0x2eaa821c3150a32 0x52a28acbaf0a2a 0x5e402d4bab8a72) (w 0x19743098a4ca163 0x293614382f68cbb 0x184e30986150d55 0x3722315c62b1665)) (q (w 0x11344998da7042e 0x2cce167869c9267 0x37e4859c3eb01c9 0x13142448bc4a207) (w 0x3e0e7e68f82a21b 0x13b42708b2b02fd 0x2b6424789329f9b 0x19ec5bc5111969e))) (q (q (w 0xafc012824ea23f 0x1ac4318847f166e 0x1e2c2ee42bf8c8e 0x2a722eec1f5026e) (w 0x58c3a35121846e 0x15d4441415f82be 0x74c0ee884c82c7 0x252c89089fea247)) (q (w 0x35a60878d68a243 0x449643581dd1121 0x3d22756c21f1d59 0x874750512787e6) (w 0x85c5a591298422 0x6dc6ee512b9696 0x157e224855ea25b 0x335a756c2171d59))))) (q (q (q (q (w 0x2f5c364512f8aea 0x2cea898c70917fa 0x44ce1168227071e 0x259a89ac6690981) (w 0x37ee42b89571bf6 0x1aac136829f1499 0x17da526c6af0ce6 0x2f1456b513783d2)) (q (w 0x44ee24a84c8a273 0x10ca89ec46b0ab9 0x13847a549f193e2 0x44fe3ad83fe9e97) (w 0x19d28a0c28b0425 0xce406e4ef59dea 0x22828a1c14b02a2 0x24da8a2c87d03a6))) (q (q (w 0x7044265147974a 0x3b8446651498396 0x268a770d09d1112 0x73c4bf5057a0ae) (w 0x73c4ba49df93be 0x25c40f1885ca13b 0x78c4ba514b9346 0x4274465514d90c2)) (q (w 0x277e4ef88d4a13b 0x453e46581c11151 0x228c43f81bd1185 0x21ce0e38872a2a3) (w 0x36ba6ddcdbb12e9 0xdbc6d451538226 0x3bc40738a2a9b53 0x3a663088e989de3)))) (q (q (q (w 0x218a8aac07510b1 0x383e707888903ba 0x24fa8abd09d138d 0xbb4847515987ea) (w 0x12ac605515b85e6 0x12ac2588bc09817 0x457e04290b2a2bb 0x302e2528f891815)) (q (w 0x436a647c653191d 0x13ec2fd5161810a 0x241605f8904a2c7 0x1b1a5eccefb17b1) (w 0x3928b2c7050c4a 0x45942ae5167810a 0x21ce0e08872a2cb 0x45a64d084d313a1))) (q (q (w 0x45ae55b846b1449 0x2172637c4fb18dd 0x45b64b888c70396 0x23328b7c4491521) (w 0xb444bb88ab0382 0x36cc05f86cc85a3 0xe6459451718ac2 0x2bce57981b4a2e7)) (q (w 0x45d606981010295 0xfe421983f71b81 0x3ac30a84b11a86 0x33aa6e0c7db0c02) (w 0x34da896c743225a 0x20cc7c951778cfe 0x12c46a185d6a2f3 0x43328bdc7db0c02)))))) (q (q (q (q (q (w 0x132c26b85fb03da 0x18dc16783751a02 0x27344e880e5110e 0x370489683f922d6) (w 0x272c56e89a10732 0x45f680285c90b9a 0x31bc8bfc0752199 0x46061cc8ef12116)) (q (w 0x56c8c09161127d 0x22a41dc917d1196 0x25d44e38add0ba2 0x1c844e589a113aa) (w 0x35fa8bed173200a 0x39544e84d7f884e 0x1efc0838ac51cca 0xdac4248401110e))) (q (q (w 0x25d4454893f0772 0xfdc39089a113aa 0x175c255842f0b6a 0x45ec6bf8c8d0a6a) (w 0x45f42ef900522e6 0x115c0198c0e9ccb 0xca416280e10aca 0x2744269863710f2)) (q (w 0x2124866888718aa 0x232c1dc815b00ea 0x27544ba88a9139a 0x12ac73287211342) (w 0x323429a85d7085e 0xe642da917b1afe 0x45f42ef9173200a 0x184430b8f789093)))) (q (q (q (w 0x39961fb8d1f045a 0x6745a88b9f0145 0x38c46664f7982a2 0x34d424280e5144a) (w 0x10ac33f83f91136 0x3fd46094ccd93aa 0x27541b58ccd13a2 0x442439090b51cf6)) (q (w 0x35a46e08e6507ee 0x45f48b983990b6a 0x333680288490baa 0x1ff40708c87127d) (w 0xc042b28231050a 0x1b242238d5d1caa 0x1ccc4d08d1f13a2 0x180439086150cfe))) (q (q (w 0x460680285b50fb6 0x235a8c1c7211395 0x45fa8c2c8c709a6 0x45dc24283df22b6) (w 0x45fe4d0867f1136 0x3c8c20083710e9d 0x15940708329073a 0x17f465184350876)) (q (w 0xb4c34d867b0fc6 0x1f045138b3f05ae 0x1ff43f987f710f2 0x27442698e550c6e) (w 0x25d44e688cb22fe 0x272447b89a113aa 0x460c68f8721131a 0x40142ea83990b6a))))) (q (q (q (q (w 0x45f44248ccd2302 0x8941f14849a2e6 0x39340eb8860999b 0x17242e885fb1152) (w 0x1c844e58975138e 0x3c8e80288490376 0x45f64ba81db1151 0x45fe79188490e42)) (q (w 0xbcc0a98e0f03bd 0xf8475c826904d6 0x45dc24283df033e 0x1f8c74c84331136) (w 0x17542ef81bb0cfe 0x35a4732419f8ba6 0x3a12135cd1f1e72 0x99c70c890d007a))) (q (q (w 0x1b2454a90f31496 0x111c31986870e66 0x6ec3ed86011b82 0xffa6b4c42b0bbe) (w 0x3de40a54dc1859e 0xf41fc83f71542 0x36ec8a6909d020e 0x45fc0cf826b0e42)) (q (w 0x45cc80283991e46 0x44c2135c8490376 0x22742ee86c906a6 0x192c23a8ddd0c06) (w 0x1c1477d878b15ba 0x1b6465343538db2 0xee45148c349093 0x25d445488cb1453)))) (q (q (q (w 0x3840dd81b70e42 0x2b7423a8ddd113a 0xd8436c87051df6 0x2d141f14c358f16) (w 0x35fc6e78409066e 0x3bec36c8399186a 0x340261ac5350f16 0x38664bb89e11d56)) (q (w 0x2e548848d011819 0x25da606c3991c32 0x30340efce0f03be 0x5d40d1805f1436) (w 0xe3c10b83df0672 0x44c07281b70cee 0xd841fc8a25022a 0x1c844e341158a32))) (q (q (w 0x1f041ce840082eb 0x134c72a83290ffa 0x26844ba89d11196 0x3841b081750e42) (w 0x19dc8198eb8981b 0x5d487983870702 0x11bc6ee8115181a 0x17442ea8d1f0ca2)) (q (w 0x45cc4248a9f186a 0x2ff477d878b0b6a 0x9ac36c87050c6a 0xa46dc4115a00a) (w 0x18042238d5d0aca 0x3036101916284d7 0x39439083ed20c1 0x10ca08ac11507d6))))))))) (q (q (q (q (q (q (q (q (w 0x19fc74c84851136 0xc645548e84890b 0x39967288bc0986b 0x25c2755c58315b9) (w 0x45ec8ae4f23a096 0x175c5948f799afe 0x14ec1cc8ae31d56 0x27b2825d005022a)) (q (w 0x3a6468750618e3a 0xe6482585d51652 0x3aaa825c115200a 0xdac8ac4ae395c6) (w 0x1ff407287c10802 0xee46b185e9059e 0x271c45489d103b6 0x2b8c39089d512ea))) (q (q (w 0x15a480283990b6a 0x2ca2571d04b022a 0xdd452a89cd1cfe 0x293c2698dbb110e) (w 0x25d44e389d11a3e 0x1c844e589a113aa 0x412c57185d10baa 0x2b8e08a90050732)) (q (w 0x3de26b1cc4b0809 0x2a026ddcd0f0baa 0x45ec2eb89cd092e 0x198447b89c90e46) (w 0x1fd451e87f7167e 0x16d44d084d30bce 0x2e2c6424a81938e 0x39fc4e6863714b6)))) (q (q (q (w 0x28f454083dd1a3e 0x274426985e70fea 0x3aac4e391731b76 0x1c844e589a113aa) (w 0x15a480285b515c6 0x420a52dc1150a76 0x17a42f38f2309a6 0x175c2558f669503)) (q (w 0x22a40ea8adf058a 0xecc4e385b50ad2 0x401436c853b1b9e 0x296c2c688870b0a) (w 0x4562571c975022a 0x1f040728d2706d2 0x2b7c4e887fd059e 0x15a44ba8ae31502))) (q (q (w 0x221c45481d50766 0x373c39089c70b1a 0x16d480286d90a76 0x2a0608a8a5b0b0a) (w 0x33c21d815f0311 0x20643e88783090e 0x21e414d860d102e 0x2c5c59f863518a2)) (q (w 0x1fcc3fb8ed90eea 0x395412b838b0ffa 0xf5c4e8908f09a6 0x754540837b1af6) (w 0x271c44388a9139a 0x26344e488f71342 0x373c24b83b30e42 0x1c8c2da917b0bae))))) (q (q (q (q (w 0x401436c85850a76 0x198408a8a5b0b1a 0x3a6468f415fa2e6 0x16248b9815f0baa) (w 0x456802811514b6 0x21cc43a81d31131 0x2f14536415fa2a2 0x340221dce9b22ba)) (q (w 0x7044c344d789ae 0x5746b647d1916e 0x22d446d894f10e7 0x8dc42a4a5b912a) (w 0x3c047254a6d90ce 0x2b8e29a90fc9503 0x39d258bc3f31bf9 0x161c2fd4b8b810a))) (q (q (w 0x3a6e0bb8216990b 0x367e4bb8d9f1c31 0x3866229824b0c65 0x32fa780c28f0761) (w 0x24ec44181e11a9e 0x353e4d189711356 0x18c274dc1791d35 0xb3c43c500584c6)) (q (w 0x2efe5df85eaa097 0x420e42a80e71095 0x248287ec3ed2001 0xfc44658921810a) (w 0x45364d0895b07e6 0x2fa28a8c3f115a1 0xfcc46e4be986d6 0x39438989b1010a)))) (q (q (q (w 0x32328a8d15115a2 0x3ffa8acc5350a76 0x252a7ffc3f707ea 0x3fd28b1c9ff046e) (w 0x379a8bfc1e106d2 0x14d42a08d6f17fa 0x26841f589209bcf 0x454408a914c9243)) (q (w 0x259438e895aa29b 0x8c40708af292cb 0x18042238d5d0aca 0x45dc17390eaa2a3) (w 0x46061fc88c112ae 0x28f411a875722f1 0x1de457983c1077e 0x35b40738ef1046b))) (q (q (w 0x43aa8bcc1c106d6 0x18dc8bc887d18de 0x45444b1918112ce 0xfe4460815d0382) (w 0x256c47387230d6a 0x25ac1b5895f12ae 0x44b689683faa1d7 0x10146fd8c6f2289)) (q (w 0xb3c5f487bb1046 0x8dc89689670c6e 0x43ac072826b12c6 0x24d44b0896b06d6) (w 0x34ea6fdc9531142 0x35b475a809d0eee 0x23047228ef902ba 0x6dc209838f040a)))))) (q (q (q (q (q (w 0x22740dd85dd10fa 0xd846ee847d08ea 0x1b643c58bf90e0a 0x24d44ad89531bf6) (w 0x25847558add0b92 0x45344b285d11142 0x45471b4965822a 0x259460683eb01ca)) (q (w 0x25848a68add1d56 0xda47844965822a 0x21f43fe83b31a77 0x14ec2c685e91b9e) (w 0x22840ed85b50ad2 0x43f40724dfb92ba 0x3fea71bc11507d6 0xb5c2bb85790f82))) (q (q (w 0x21e452987fd05a6 0x3de44b386371caa 0x239c4b085b5092e 0x25ac4aa895f12ae) (w 0x258c4ae88a103b6 0x294e08a914d22f6 0x45ec52991590bad 0x2ca44b2914d1afe)) (q (w 0x25ac49a895306d6 0x18d45f94a53822a 0x19ec6b48a4b12ce 0x1f6c73f84471a66) (w 0x258468f89570b6a 0x2b7a699d14d022a 0xecc1628a25212a 0x12148bb8d35033e)))) (q (q (q (w 0x17544a985b50cfe 0x4544b08d1f0ba6 0x2fa4411419fa29a 0x289631b82cf0d42) (w 0x8dc0cf896709a6 0x25ac4ab83f901ca 0x454699896312a6 0xfec1719046833f)) (q (w 0xf1269ac48522ee 0x10046b4d0670656 0xb4c16b87c1147a 0x395443c87fd0fea) (w 0x73c69a89670c6e 0x255c47387231182 0x24d44a9836b12be 0x34d64b1818512d6))) (q (q (w 0x293c4b390f9220d 0x67c07285691b76 0x24d42da8d3507f2 0x347c2e9895312d6) (w 0x258c8a685d512c2 0x25745948a531a66 0x67e71b811512ca 0x3e02135ce7f04d5)) (q (w 0x100415287bf19e6 0x39147c583b307c6 0x1e2c5ec83610cfe 0x35fc4508dfb03b6) (w 0x254c36c895d0b6a 0x43e45f9896694a7 0xe1c31a86510cf6 0x3ae43c587051f16))))) (q (q (q (q (w 0x347c81984f917f2 0x25842da8a530baa 0x19dc36c895d126a 0x33c0c44a539eea) (w 0x20643a3878302ca 0xa6c3068239102e 0x18d443c88530c3e 0x33412b838b1db2)) (q (w 0x41a40ea8775144e 0x125c3fe87f30766 0x13e42f38dcf10fa 0x2f642b4853b0b1a) (w 0x1c8c2da8d7f1142 0x257c4ad88e712c2 0x258c2fe86d912aa 0x25741bd896709a6))) (q (q (w 0x3e3c1c290e6819b 0x33468f83dd17f2 0x1b6433b8f7514a6 0x25945948661033e) (w 0x4544b08957126a 0x41844e540cda29a 0x59638e89fc819f 0x67e4ba871d12fd)) (q (w 0x2e2a0eacc1f127d 0xfc4072823987e6 0x17ea14dc0cd1352 0x1eea1c2c4fb03da) (w 0xfcc06647758ed6 0x2b42bb8b588f07 0x18f42f4808300fa 0x2fa45628a9d0696)))) (q (q (q (w 0x1edc3dd87bf15ce 0x18f61b58237080a 0x205e45781db12fd 0x10ca429c3f305a1) (w 0x173430a83f104d6 0x18048bd87db1a86 0x3ae24b2c0cd229a 0xf341e88ceb0caa)) (q (w 0x10ec24287e31d32 0x45342e485cd0cfe 0x27f65f487ba8877 0x18dc49d8ed3150e) (w 0x132c3504a53934e 0x6ec41185fb17e7 0xb3c7698a5317d2 0x26ac4d38eab0c6e))) (q (q (w 0x25c44d790411276 0x27f42024c1f934a 0xb3c3ff82370c6e 0x89c11589e913f2) (w 0x173456e89f1045a 0x18dc5f449e98b92 0x418c11b90c313e3 0x2e7420287bb1b32)) (q (w 0x3948b58385174a 0x3924fec5830856 0x8dc4f84d339fd6 0xdac54387bb20be) (w 0x3944fe8d331fda 0x39460f85cd13d2 0x2594066843b07e2 0x24024f4d14d0536))))))) (q (q (q (q (q (q (w 0x2b747558bb3070a 0x39460f89e912f6 0x2594066843b07e2 0x2152480d14d0536) (w 0x45ac1c28c4b09ae 0x18dc1678c93128a 0x24dc4a58add1d56 0x24044a78945128e)) (q (w 0xfc40728c1f0b9a 0xa6c4b280cd0876 0x75c42744d7a29a 0x45241f989019132) (w 0x3a6475585fb1c9a 0x6ec8a685c90b9a 0x17ec7268bb293d3 0x6ec4f4897b1d56))) (q (q (w 0x17240728c1f09ae 0xa6c1f889650876 0x26aa21dd14d019a 0x135e4d7904114a6) (w 0x133c1df857714d1 0x1eec3fa84010bd2 0x115c0138c0e899f 0x207c37c44578aca)) (q (w 0x38405684570ad2 0x28f43d591210696 0x286c16582c7099e 0xdac11b863d058a) (w 0x265c45889ff13c2 0x16d450889ef120e 0x2fa222bc4d7092e 0x28b43dd84cf846e)))) (q (q (q (w 0xdac7fa8a8713ba 0x18f41f990e08c7b 0x35fc08a85b508ae 0x18dc825445789ae) (w 0x207e4a089471296 0x3de426b8457129e 0xfc42eb80e5085e 0x3348a685b522b2)) (q (w 0x10ec6bf829b12ca 0x27a679189a288af 0x22c645881db13c1 0x10ec066885308ad) (w 0x18343e1881888af 0x2cfc30f8c51045e 0x1fcc3fb82c9144e 0x260431b8e5510f2))) (q (q (w 0x39424b8f79046e 0x16d48ac83f10bae 0x19848a687230d6a 0x25f44b8897b1afe) (w 0x24dc4298977130a 0xa6c4b280cd08ae 0x3f8c4e3443b8876 0x16d431e8fea88af)) (q (w 0x135c1f98fed103e 0x12141f880e504d6 0x174c2ea85b50536 0xf4c5868d1f0ba2) (w 0xa6e8a6843b019a 0x33458b81cf1ce9 0x73c46d4497a0ae 0x73c45f44d793ca))))) (q (q (q (q (w 0x125c072460d9282 0xa6c06683f307e2 0x125e8a6843b0ba2 0x461446b82371449) (w 0x9ac6fe81cf21ee 0x125c24283f101ca 0xfcc82b84d70c1a 0x17545868d1f0536)) (q (w 0x174406683d30ba6 0x3ed2135d14d0876 0x3341f9829b87e2 0x1c74443426b84d6) (w 0xf9c135443b911e 0x19fc732426b819a 0x16141a94485961a 0x125e1348cbc86a7))) (q (q (w 0x379a31ec3f10199 0x2e545df47c38a76 0x3b6240cca1b1d52 0x2c4c48686530d66) (w 0x4022359c8e10c06 0x9bc6a780a31032 0x2ff476c8569173e 0x81c07286d90c9a)) (q (w 0x23c48bf8ecc9033 0x384c7ee88112092 0x2c4a408c3d1079a 0x204440c86030746) (w 0x12ac25987830d66 0xecc39c83cd07a2 0x44cc3e18dcf0bae 0xd4c36c80cd0b6a)))) (q (q (q (w 0x18f4072914d04d6 0x2c4c82a8dce8c7b 0x1b64066860322b2 0x1ace6bf914d04d6) (w 0xf443e1ceb92141 0x1acc8b285351b9e 0x3bec3c58bfd070e 0x3341a9863d0b1a)) (q (w 0xd4e8a6826b0db2 0x464335817b0761 0x177420981b71c8a 0x377428c8fb1113a) (w 0x2b743828a9f08ea 0x259436c80cd0b0a 0x9ac1a986770c22 0x383c6cf417ba29a))) (q (q (w 0x21e44c041b792ee 0x286c0db8ea915be 0x1aaa0dbc5691a9e 0x27c0db44138ca6) (w 0x9bc70041b78c6a 0x104c24b81b71db2 0x2ff42c68783040e 0xf4425584b31d72)) (q (w 0x175c1d98739079a 0x5ec6bf91591b9e 0x3342da83f101ca 0xd4c33b89650db2) (w 0x3341f3914d04d6 0x8540bc81a282f7 0x37748b78133026e 0xabc5899131062e)))))) (q (q (q (q (q (w 0x19447c78e490c06 0x2c3427c87050c96 0x2a9a09bc6d907a6 0xec41f9818b0326) (w 0xfc41878b9f01ca 0x19dc343866b1d72 0x393c7c78bf9026e 0x13e438286510ba2)) (q (w 0x2c3468f86d90baa 0x174465883e707a6 0x9ac0bd85d50ba6 0x3ffc066d14d019a) (w 0xfbc0664115822a 0x2646fc40cd822a 0x4de8a48900822b 0x33464691590a39))) (q (q (w 0x10146d1834a82f7 0x1cea0c5c7c10f62 0x2bd469241b7989e 0xabe643880e84d7) (w 0xd4e76f8f83117d 0x2f921a7c34f1551 0x2aec13544138c22 0x9a4839426b8db2)) (q (w 0xaa4382870b0dba 0x3bec7ad81610ca2 0x1c245eb86ca82c3 0x58228ec6db0a6a) (w 0x18442098add1796 0x1b642e485cd159e 0x1c143288adc82c3 0x1b640b085851df6)))) (q (q (q (w 0x177648b87ea82c3 0x18f627986a30fc5 0x1ace0da8a371db9 0x20523c1c07301c9) (w 0x2046350869f053a 0x69213ec27d0561 0xfc4072481580be 0x207e56385ec9033)) (q (w 0x2532429c07321b5 0x45c537490187de 0x1c243288d76922f 0x128c28049658e16) (w 0x27f66ee865a93e3 0x17fa512cf450809 0x18ce26186330cde 0x4e425a84b10359))) (q (q (w 0x26b209cc59f0866 0x2d6225ac0850986 0x2d62291c5230162 0x4aa297c52f014e) (w 0x17623baca870eea 0xaa46164a378dca 0x29c0da4a5391c2 0x40ea053c0e30256)) (q (w 0x13f404d40e38c6a 0x421a534c0d9031a 0x2a7e46c8a6f87e6 0x13f48124aa7839e) (w 0x421a554c5d31a3e 0x299c0a94abb87ce 0x2aec4c14b17834a 0x299c0514aa7954e))))) (q (q (q (q (w 0xfb446c4b598296 0x17dc6068d04972b 0x24e04981ac9767 0x2ecc7de83dd1d15) (w 0x27d455389e30376 0x2efe2e88fbc9767 0x278c0dd8bb30bf2 0x7145ca4bb3954e)) (q (w 0x2ece4498bb310da 0x2ece5d990df1729 0xb9449784c517a1 0x17e462d8f6705ea) (w 0x6ec65c89f50bf6 0xb965d98aa713c6 0x341445981bf1729 0x2f9443685910bee))) (q (q (w 0x27d465c82e509fe 0x2ecc55389e30376 0x2e562708bd085cb 0x30325ebc5d11ea9) (w 0xf9c50b4bf98b2e 0x166468387de942f 0x3d842fc85f71262 0x6ec50b8adb05ca)) (q (w 0x2ecc4fa8aa713c6 0x2fe40df886c85cb 0xb942e88add1166 0x2ecc1f688d9142e) (w 0xb9655389e313ea 0x165c0eb8c6f10d9 0x27d42e88add1166 0xb944c18aa713c6)))) (q (q (q (w 0x27d47b049319f7a 0x285e4988aa713c6 0x17e42fb8b950fbd 0x24c455389e313ea) (w 0x23640dd83f9125e 0x260c50b886d0396 0xe14682493185ca 0x2efc4594a178bee)) (q (w 0x260c498889303a6 0x2e5655389e305ca 0x3ef439f83d3210d 0x17e47268bb38a7a) (w 0x21b44598a17172a 0x71c0ee81d311b2 0xb944c189311126 0x27d40dd8aa713c6))) (q (q (w 0x24c61f988d885cb 0x124a40fc4d3103d 0x10cc2368a73098e 0x3f6471f89f51766) (w 0x285e7de908707a6 0x12d2539c7b716f5 0x38fc219847308da 0x3f644fa83f1125e)) (q (w 0x29bc46c8fbd07a6 0x12d68438bb3142e 0xec41f7831b0e7d 0x5e47de83d30516) (w 0x3f6450bc00d210e 0x136465044b5896a 0x18fc880852d065a 0x1bec37c85ed0bd2)))))))) (q (q (q (q (q (q (q (w 0x1eec3df8a3d158a 0xb3c1ba8a870eea 0x1b5c3d38308865b 0x1dd419180ab0a5b) (w 0x25340768fc30a9e 0x33fc843872107de 0xb941d98375184a 0x1cfc4e08a151126)) (q (w 0x15a45e2858f0b22 0x283c29e851f0e46 0x274c4fa842d1a1e 0x12d480c40ab8a76) (w 0x1cfc1d9856915be 0x274c29e853b059e 0x2ac5454323954e 0x10b434b832313c6))) (q (q (w 0x3f62055c53d0a76 0x14ec0558a0f16fa 0x15ac4e040ab8a7a 0x364c7a086048647) (w 0x13c41e683d10fc6 0x3e048bb84f71ca2 0xb3c4368a0f0cfe 0x3ef44fa82c5059a)) (q (w 0x22ca2b5d0871fb2 0x2d2450a458f87a6 0x44444e08c890ade 0x19f22c8c5690bbe) (w 0x1a1c1e8873d0dca 0x15bc88889c08c7f 0x18fc708467d8ad2 0x19cc302849313ea)))) (q (q (q (w 0xa0c33a80530952 0x3f647de8687210e 0x1dd65d38adc8c7f 0xf44343863f0561) (w 0x3ef47ec90870506 0x98c3c784328563 0x18fe326862d0afe 0x3b42a88a331a4d)) (q (w 0x260c318894d086a 0x35341b0826306fe 0x15a4326863f0e0e 0x206c4498bcb13c6) (w 0x1e3e4fa84f91382 0xfd43fe8d3b1299 0x7842de892f0bd2 0xf7c4c188b30156))) (q (q (w 0xecc3c78d9307ae 0x14ec39f8b8513a6 0x10cc4f188930a7a 0x27d42b48bcb1036) (w 0x189c31286328f1f 0x3e2c39d870714ce 0x1312313c9f50dce 0x2b7a319c9f514ce)) (q (w 0x24bc0ed85bd059e 0xf4c58889831166 0x130a3d3c3b319be 0x1e3e3c7847308da) (w 0x15a431987a70e81 0x1e9e342878e8c67 0x193455684e31a1d 0x18cc1418d93141e))))) (q (q (q (q (w 0x27d43d386751ce6 0x31048434633a10e 0x1a1c334863f1b26 0x3a4c62d843317de) (w 0x18ca31fc9f50f1e 0x18ce4e9863f0912 0xe94205819507c5 0x38fc2fc84b7170a)) (q (w 0x18cc4f1817f15ba 0x1a1479686710c4e 0x18fc213842d0912 0x2ac497419593ea) (w 0x14f45cc82871306 0x299c2398433210e 0x1a1426284b793ea 0x65430286790ce2))) (q (q (w 0x189e2b485e8832b 0x8c411b8d5d1401 0x25344c182cf0572 0x1ff43af83ef07ce) (w 0x18ce143892f04ee 0x278c3198a850bd5 0x446a31fc44505ca 0x2c2a3c7c9f50cfe)) (q (w 0x131c3a384410646 0x1364052807900fe 0x17a42f582130996 0x1e3c50786330c7e) (w 0x16d4485899913e6 0x116c2e889e30ba6 0x24bc14589f51a3e 0x3f42191c2e5050e)))) (q (q (q (w 0x19bc22184c109d6 0x27d468f83230c0a 0x153a191c287125e 0x25d222dc50915f6) (w 0x71443f46338a1a 0x44c08788ec8c7f 0x19fc8bb90e28f1f 0x23b657885508f4f)) (q (w 0x13cc538864918a9 0x33aa519c427085a 0x237c46d4a859f36 0x2bc62528492954f) (w 0x1e0a588c43514e9 0xa84768478387e2 0x2dee384833717fa 0x33c25c2ce051891))) (q (q (w 0x30b435886890ca2 0x16a5cacf810d5e 0x3b449b4bb3a1fe 0x312c8a34bbf90fe) (w 0x7b472685f897f3 0x17440fc85f6981f 0x7b41c28ed4983f 0x30b6372870c870b)) (q (w 0x2f92566cacd1da9 0xbda624c8e10c2e 0x1b946274c4b87f2 0x324e32886b0990f) (w 0x17fa635c68b18d5 0x194c5908ca518e6 0x176451b8c489963 0x2b1418e85ea9893)))))) (q (q (q (q (q (w 0xb7448e83950f7e 0x132c42e89a32296 0x12ec7d98c491cde 0x25c4478868b14a6) (w 0x17643738cb1146e 0x23fa18ed00d06c2 0x3c00586890afe 0x294c4708eb90022)) (q (w 0x185c373831d16d2 0xc762ec8a371962 0x3b3c25dc7171b25 0x1c143458d210dce) (w 0x2c8455686ab0e16 0x12ee58984ba8bb3 0x19fc75c890d1d9e 0x176432986130d16))) (q (q (w 0x3ae448684ba8e2f 0x2c7688b751002 0x12ee75c8011001e 0x21762ec86530c26) (w 0x1cf43a086e51249 0x36742ec86510c26 0x3c0238bc71710ba 0x3afc1f98ef91d66)) (q (w 0x373c29a83f1172a 0x2b74344867f0d4a 0x184c6208e731a3e 0xcbc11485d90ca2) (w 0x1c5c3738709066e 0x217433f8cd890bb 0x1c5c37387091f16 0x347c56e8dce90bb)))) (q (q (q (w 0xde442e8f630a3a 0x1b9c7e98709066e 0x176432886530e2e 0xf44884451d8c26) (w 0x1c844ae45d99c26 0x17ac7ee8717938e 0x176420087bf158a 0x13b426583b3152a)) (q (w 0x2da22ecc51d09e2 0xb1474e885da052 0x13b454a8e130806 0x2172470c3b309e2) (w 0x1ff43e088e10456 0x13c454a84cb0bd6 0x276c42e48e189da 0x13b42ec836111c2))) (q (q (w 0x321c5b445d98a3a 0x13a4586885d9ca2 0x2c843518e4491c3 0x13a45cd8b68923b) (w 0x14742ec88e0924b 0x89c6858b688bb3 0x256a2ecc51d0bb2 0xcdc38448e18d66)) (q (w 0x2382529c6e7146f 0x313c73948e19252 0x1ff453e86e711c2 0xd4a470c4cb0bd6) (w 0x271a5cac0e11776 0x2e5447089e30e32 0x1c2429a838706f2 0x294c48e89250e7e))))) (q (q (q (q (w 0x8b437388df16d2 0x13b454a85d90452 0x3dca116c51d09e2 0x16d40dbc1b70c2e) (w 0x8b628e822d0bb3 0xecc0f182c51595 0x2c344328e9d0b6a 0x237e4bd8af513b6)) (q (w 0x23863298e530e19 0x13b446f8a370975 0x1cdc47084cb09e2 0x100488444bb8e72) (w 0x6ec2f587fd0f82 0xc6406189050372 0xd845b485350d96 0xf4438b82290f16))) (q (q (w 0x237c1d987370976 0x13c427683f70996 0x18145ba8cd88e6f 0x12ec1e882a10e6e) (w 0x237c274885c8977 0x12ec26584f109da 0x1cde33f8e508977 0x6de2ec84bb036d)) (q (w 0x8b225dc0072275 0x6de18e851d036e 0x147633884a30fc5 0x2b142f4817b1519) (w 0x2b744d184010f7e 0x33b439d83b30b6a 0x133444188a503a6 0x1c2432883610702)))) (q (q (q (w 0x23c434589a50e0a 0x255a1c0cc8f080e 0x1b644d6871b07de 0xa843a043818702) (w 0x101e3458b751816 0xc740db838112e1 0x33b41e883188703 0x1b247e98eff018e)) (q (w 0x1e2c36c91310d8e 0x3eba266c1b70702 0xf4485a45d98cee 0x1e2c7228f8b1d72) (w 0x19fc2ec860518e6 0xe0618e81b70702 0xe0430184cd1fc9 0x2bba18ec31d036e))) (q (q (w 0x154a266c0e7038e 0x3cf40da45d98d7a 0x3bc242ec1c100f2 0x41ec50248df838e) (w 0x2476820897091c3 0x24962ba80e90a9d 0x1aba452c1c11149 0xfcc78849a589e2)) (q (w 0x3c12502c3f1123e 0xf9c4b94a3787e6 0x2a3601980a094a7 0x3cdc7a483f31191) (w 0x2e561f38f489597 0x54a565cacb12e6 0xcc6884b9b973e 0x32e468285e29893))))))) (q (q (q (q (q (w 0xdc0848ac28bc7 0x313e2dd85e89587 0x1a4162881b1e3d 0x27140d68cb30142) (w 0x17a462784cb0b6a 0x15a471e89b514ba 0xe9c4d989b902a6 0x1edc78980370446)) (q (w 0x3840da87770fe6 0x2b2c0aa91271192 0x31ce7a483e712e6 0x270c4dd82d91cbd) (w 0x195432b864f137e 0x1a9c1f882fc990f 0x217c643827508fe 0x26fa353c67b12e6))) (q (q (w 0x29a416284cb0d3e 0x19ec35380990136 0xf9c78980371372 0x1c4c4e246a7831a) (w 0x1a9c643c74114d3 0xac01483a71366 0x6d43bd8b3f1e26 0x2b2c0aa88c901c2)) (q (w 0x3c92353c1350322 0x12b4253809b0986 0x6443538433190e 0x26e463980d9031a) (w 0xac01b83a71366 0x449c4648f491e26 0xc8438983c48987 0x100420283490532)))) (q (q (q (w 0x130c1b0838912e6 0x1de43bb87ab0f6e 0x23cc4db80e1036a 0x449c46481851596) (w 0x24f44d981550732 0x291a261c2571e92 0x166442f89bf0f3e 0x313c4da8f350bc6)) (q (w 0x25cc56589b90ad2 0x1672353c7f30f6e 0x291e2368d1f1ebe 0x52a639cf051031) (w 0x3cd404c8a47031a 0xe9c4dc802f18e6 0x3d247898037224e 0x130c1c6826304d2))) (q (q (w 0x31ca523cf29138a 0x2d9a639cf49224e 0x1d04639809b08e6 0x54406c818d0322) (w 0x3ca44e28a470292 0x3c4c4dc80370986 0x23d201bcf49074e 0x130e06b818d209e)) (q (w 0x1c06380833b0721 0xaa43478a1f0145 0x26e406b818d11ea 0x270c3cf8a608553) (w 0x4e40da859b0ef2 0x1c04154814901c2 0x2b2c4dc86cf0a7a 0x28ea09cc56902aa))))) (q (q (q (q (w 0x206c3fe82c50f3e 0x64c2ea85e90146 0x4e439f85b514ce 0x3c4c0198acb1372) (w 0x29a42b48973136a 0x449c1d389b31192 0x26e479a8f49006e 0x384261814a8273)) (q (w 0xaa60aa8acb036a 0x130a29ecf0d137d 0xcec798468f8066 0x1cfc3478153035a) (w 0x2a3426585eb0b6a 0x1a3e0198acb058a 0x10141b084c302a5 0x1fcc38989c50d1e))) (q (q (w 0x4e415487770f6e 0xe9c4d988c91596 0x3c4c0198037224e 0x26e479a89b51e92) (w 0x406c194413992e6 0x406c2f542a981c2 0xd8420287bf158a 0x27142dd82a902a2)) (q (w 0x2b2c0c681910e82 0x3c4c01989b302aa 0x38451584048553 0xaa40a9814b06c2) (w 0x3c4c01981551596 0x27145628c4e8553 0x1c04202873d0f7e 0x15a44b98acb06c2)))) (q (w 0x27140c987408987 0x1ddc26586a70136 0x2b2c07081b514ba 0xe9c4d981551192) (w 0x3d247898033224e 0x4e44dc8f35136a 0x68f8ad2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,9150620989088540336225),(27,529893349174655382460547932246),(31,954875282531164297),(34,109412682498185),(35,1085492868750631110),(73,544756790596415182150296567953),(83,708186330525489717430808944659),(85,76473487292155195501846575),(91,8117414157133615882380),(102,133605495595214),(103,1917157),(113,113647623771502378138214455),(114,1425454),(117,1040450275608092807),(130,9150666050926625734753),(134,8486466157489234174016),(138,62266173684730159453765679),(141,963870386419859607),(143,9335146994218279608473),(146,8966185102140568354862),(155,711654512695713825),(156,39382720286207301306289754012266930262),(172,123615100178952994481725446),(173,85765866643483),(175,864778000343957537),(176,9335174031211086225629),(177,7600743172038122463310),(178,128658296324187),(179,711654509138894875),(185,1825580289944514897476308764278790),(186,15033172027),(189,8486497688185728516296),(190,102265185861787),(191,1026944424327389391),(197,1072108970797933207916078432278),(202,626472924439956026663842168946),(207,15705047104),(219,76473745654660274002067534),(232,711654513233231905),(234,15704965174),(239,1008911879848984609),(245,7896075758342134489233),(247,7674696811761380884625),(251,869295894763380881),(262,282270278373146871828672757766),(264,91819019944070),(265,94018043199622),(266,98416089710726),(267,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(278,76473745654660274002067614),(279,194621209395299),(282,118071179614531193319503968690908673177191760875039581545097805846),(284,128655410454575),(285,8560329705972183711912),(286,10847144907794660253702),(288,1058472916629209118),(295,819750800968704134),(296,1035923583082487942),(297,128106460790951),(298,1035927981531652230),(301,1139544862318362829),(309,76473745663681218024767700),(316,1982647),(317,10994736881380184383498),(318,71333560175304735186067596),(319,5030631863957386563715866889134251),(322,972895730301067431),(326,837765199746654346),(327,1053937981860438154),(328,1053944578930204810),(333,927847088905240640),(340,1446837440516155705413096186592285043921313736607102533663),(341,75264598474127207284015278),(343,1616822506151526422),(344,1089985470845526130),(351,72846304000435343800713398),(360,1008911880251736097),(362,11806208971389213605905),(370,16241279009),(382,1080969475564880016),(383,8302007727800959885463),(388,11289920815357093109778),(396,837769598330101906),(397,1103514961828012178),(398,9335174030109896605774),(401,42041744291720667438282244645521866783),(404,29319845686869884500394006),(406,1349350272047792569611518550783156927389179926),(414,121508719665298),(415,1121523863249158325),(423,102266997989522),(425,963870386419859479),(445,139104932995265),(446,65288746528713412862705809),(448,76473745654670719966511182),(450,9335079445721628532881),(457,1116998273120780440),(458,11806208971939372072977),(459,1116998273120706712),(471,9187577560622870315190),(478,9187577560622870315189),(481,11806479192865420607517),(482,2515266397298923014271456770277404),(498,9039899997201130422428),(515,9335137998015013953709),(516,1026942225236975816),(520,68916926151810173283926151),(521,1085492319867273425),(529,1139543212648243401),(530,14942313105852063088706),(536,9335174029561080512725),(541,15704719384),(542,886463599420017561080559157320),(543,12027736546106405347334),(549,75264192600716640590979254),(555,15705309280),(557,1860102650487037974),(568,8892398125847945208020),(577,1085496717980852429),(578,76473708761182573486997692),(579,827043686533867342118183862342),(587,76473745663680668939722921),(588,13245271208861257801798),(592,124523344331401877609070604),(602,1089992070666625138),(603,626470808561436214839311949938),(605,1053956125950001287),(609,2631783334081844480699275992061655028756824112),(614,2398324453952576544793),(615,1042418959786412277015595376687),(616,4464634531228745654297),(619,9150593953745940783137),(623,2028478670243140771177216585777168),(636,1121521666105204940),(638,1085492868750647441),(641,8265082710607321956496),(645,118211593429015),(646,12618090910408166268950),(648,12470512453668838203410),(650,68917073721254765286047891),(654,1062978719844016334),(657,16617236416925606785221221818539524102),(662,307044495029234019142147137554),(663,16617236399593237087901235419493253126),(670,8855401021364125573169),(687,7969961829224621981831),(693,1089933786348920879),(703,1121523315976560841),(711,9335142476323255894044),(712,4908925025725309231941974661800025),(720,1117015867454570648),(722,62476231120297846563851675032787419202),(723,74961665925842512922214550),(725,8523422702080295076047),(735,9150422813659485626426),(736,16107626608),(739,1135030814645682332),(741,75264044999739703767072925),(748,12618090908207934758934),(749,36574175493945280184918033),(750,1544765462204956694),(753,8892357587948841181337),(767,16242262243),(769,15705358563),(770,16242229475),(771,136355885326525),(772,29922832695026112912244742),(774,8264961087019841667105),(777,16175112400),(787,1585386372356341792),(788,130305752514731),(789,9150666051479267909830),(793,103370241644737440403423254),(796,9187573052624927908041),(798,72846451650959024357777614),(799,7084234306634415071249),(800,2271889873848535090615370251567138),(801,13282196222757367775272),(812,1117024664621465768),(813,1080992019110232232),(814,623996742093032377856596467912),(815,1117024664621220008),(817,571983915489858026226276548746),(818,8892357587952868188320),(827,9335174031210683580598),(830,4908925025725309231915586382733401),(838,8892294512816187121750),(839,295400655230935135224055696273949638926422),(840,1080994218401956011),(841,9298244509318241558704),(842,1135039063399170220),(857,86445058993852977741291542),(859,931039112868091513011654033446),(861,7626953570371634206016490371997718),(872,309521584070535900715876286496),(873,13872496542212319518776),(875,13724936101522781667380),(881,9150548930945954291766),(885,9335169527061367193780),(886,1117027414004367540),(887,1135043461982617780),(889,68915413320603656676008073),(896,9039881982802352586920),(897,131957033476281),(907,15033909344),(911,128655745876027),(918,37783396393906147640672288),(919,7627097172625338603273428251639856),(920,8357145076113027251948350610014240),(923,76473450479740094089068732),(929,9335137998014946812064),(931,14351864145614343323654),(932,1058472370632253579),(933,14499438098204019736582),(934,14647012050793696149510),(935,14315123789751604543522),(936,2312442300355490579888528234397714),(937,14942159955973048975366),(938,15089733908562725388294),(939,15089887040847405711394),(940,279805884750272098667825020966),(941,3023169),(942,1932097572630560800),(943,3547439),(947,3318037),(949,3449113),(950,3514649),(951,3547417),(952,188030850195478),(953,3416349),(954,76473081513331774044373199),(955,3383583),(958,3514655),(959,3579078225696647274521),(960,14499591230488700059682),(961,12549611537),(962,14794739135668052885538),(963,3187043),(964,3187015),(965,1139547611231617208),(967,7932964730244871307328),(968,3186987),(971,19647258394225192691089440),(973,3481903),(975,9150548936445525671993),(976,3186995),(979,76473450479740095162712240),(980,9335079445721024831641),(981,3449143),(984,3547447),(985,9335137998013738647697),(986,711649014735487006),(992,3547457),(993,76473745663674068514472104),(994,2515308503280075497716417898545186),(995,465523393786755840861655188370248951742470),(996,114363102470279),(997,15052993570294320398402),(998,3318087),(999,1035908187906162790),(1000,9298023790048297885727),(1002,1089951383434608754),(1003,1121530461929537689),(1005,8966180598543021744334),(1006,3514703),(1007,1026944424662892697),(1009,1062978719843991756),(1010,3449175),(1012,3514711),(1014,3383643),(1015,8560329705974532849870),(1016,1080944184179867760),(1020,11437373169657520209951),(1021,702641815480746012),(1023,74960116241692341310070841),(1024,1053922586415644778),(1027,1040450275608019079),(1028,36574286156377732552261664),(1029,31435871654542306642878486),(1032,500915584819723041118006952914951292125218),(1034,66496823744058005491163275),(1035,8633941003393546592289),(1036,1531950),(1037,1121521666105114777),(1038,34155991763778153507848224),(1039,11843318655411645177888),(1042,129206576603275),(1043,614091710584585833374241325254),(1048,1819518576525467666),(1050,1090000867430719627),(1052,4103505916690493054526937070523963172245274690),(1053,1117024664621293736),(1057,1094498417932353582),(1058,1139540462862295211),(1059,1013428677374484683),(1060,9335174031210683621561),(1064,7464483870335431241857682461565031),(1065,12281176081),(1070,64639512227615910957281337215088304154),(1081,10551947467966604615705),(1083,684627416971264024),(1084,34155991763780352463994912),(1101,9335137998014275797193),(1102,9335174022963675136160),(1106,7600761162795520892959),(1112,8855446047466539458593),(1117,571996610281023758743960379530),(1118,1117015863091470423),(1127,1117015867252736089),(1135,2398346975798534291481),(1136,16913317990),(1138,819735405792378934),(1140,837749804301860922),(1142,1400667868462891030),(1144,927840490828922958),(1146,963869287847886934),(1148,80273610948698),(1150,1008886590141939808),(1151,7822338331537795268742),(1152,133053457252406),(1154,102266997989527),(1156,1117015867454570701),(1158,1026919683100868776),(1160,1139544312226742453),(1161,1135006073687965820),(1162,7711662360801439039519),(1163,972895730905047175),(1164,72846340947973834312122568),(1166,9150512907648506642489),(1168,113262650408991),(1169,8966090515553747280019),(1170,12618117929806504124441),(1171,1612416774937829414),(1172,10552240204141474078742),(1173,871613158451873708387380494358),(1174,7626800096939443895885715120914528),(1176,133053457252382),(1177,8523368657784717525126),(1192,138550679789622),(1196,8265105217604838694970),(1202,75264524628593670587252920),(1204,138554707198038),(1234,1085497266461343889),(1236,15705161806),(1263,8634085138376321482785),(1268,8265069192108703334433),(1272,8855446076609906958536),(1278,8855486620552029077654),(1282,117660294234191),(1283,16108044400),(1286,16913350842),(1289,16913399920),(1291,1090000317205160075),(1293,1080969473349263407),(1294,1044962121035997319),(1296,13893189713),(1297,13893189833),(1298,5131915129334377353029298560565280),(1299,3383655),(1300,19647221536757595215470614),(1301,1445673074652561430),(1302,9150621011627119288416),(1303,9150621011629736509529),(1304,69518842983037269615321177),(1305,626472622171607640907651326121),(1306,9150666047626010296409),(1307,963873134258864175),(1308,129206509478033),(1309,1950094376537817120),(1310,3449209),(1311,1445722007819452472),(1312,1445722008624889912),(1313,36574286156377732283760672),(1314,3088753),(1316,9150593986187708997784),(1317,1094503917638443206),(1318,596758434229898198144056254608),(1319,1026940026482163865),(1320,3383599),(1321,117660294234176),(1322,299615645461932312132019552281),(1323,36574286124865180886564896),(1324,12986944725439260139551),(1325,708176662587380121594640662619),(1326,29319698112917294823981078),(1327,3088695),(1329,2892087),(1330,36573843430029008950460454),(1331,125359158403281),(1332,138552827142230),(1333,3481959),(1334,8486322008206566809616),(1335,1982623),(1336,8892389116998885998797),(1337,1020139065046356348182167224352),(1338,1026940026280861894),(1339,113813212455110),(1340,2150183023526277184971203076702218),(1341,1026937277300465809),(1342,3547423),(1343,36574286156395326617550880),(1344,65289927304997659861041304),(1345,11142297321521979711530),(1346,626470506330030859574549512361),(1347,11806425149669892284448),(1348,1080949679992873053),(1349,9335151511563212128460),(1350,7674638256168789745799),(1351,8412670174545569169553),(1352,8412683683694915035271),(1353,1523819),(1354,1008911880251637793),(1355,1094477525801844870),(1356,932354531118497878),(1357,123708951281809),(1358,11437526296992653131814),(1359,16241279006),(1360,118211527385238),(1361,3023207),(1362,34156139369264188121284678),(1363,9335137963375833579550),(1364,5132046385739734070127860844208268),(1365,139104596893867),(1366,1139543212648366288),(1367,1121523864993988761),(1368,1139547611231568050),(1369,851266649557827642),(1370,132506252337354),(1371,1013424278857834649),(1372,1085491219751624864),(1373,1982657),(1374,1135039612953682121),(1375,963850593868234838),(1376,7969714099905478328377),(1377,6752269527285920596103),(1378,3514721),(1379,2892097),(1380,1445708812874547232),(1381,14362001441),(1382,9335137994166656237728),(1383,1099011914909532372),(1384,2064570),(1385,707150362641645626),(1386,1134987379708313724),(1387,9335079445721628926112),(1388,1040449725382910154),(1389,9335079445721024561305),(1390,1139536065151606984),(1391,29319845722916825407553568),(1392,9335065899184390094926),(1393,133605495578802),(1394,1396217593001721878),(1395,3383607),(1396,36574286156372784414244886),(1397,1445722008624758840),(1398,2629943),(1399,19647073926779507122053142),(1400,121509860958346),(1401,16926990787607296603275286),(1402,16980418780),(1403,284753715345052498618726211606),(1404,26599578080260235488083990),(1405,3383639),(1406,3088727),(1407,2547999),(1408,9150593984536427307062),(1409,2892119),(1410,1914087023150120998),(1411,9150593972441799458873),(1412,68008792688825782694953014),(1413,14315123807345938333762),(1414,16980418748),(1415,16309330098),(1416,1026940026280861767),(1417,1139547611231699122),(1418,1094504467595583658),(1419,37887237359087562859652910133361606792),(1420,29319698112943136233275424),(1421,127008023118031),(1422,118211460325577),(1423,113261375897744),(1424,1139547611231748312),(1425,1139543210634641553),(1426,1085494517078286505),(1427,2941271),(1428,1917114),(1429,76473524289237686672859340),(1430,16616688715106468934918845048620662790),(1431,13208413754460270542886),(1432,8412728725739442659529),(1433,13577312604388730609711),(1434,118211795427475),(1435,132505111175335),(1436,9150670557827942449320),(1437,16711983288),(1438,132505715417264),(1439,3481969),(1440,121509995208909),(1441,1026944424327373002),(1442,129206173802669),(1443,1135039063399211180),(1444,1121523315305160857),(1445,127007553347719),(1446,6494024117452704669832),(1447,118211460325511),(1448,1116998273120780461),(1449,1035877396009836583),(1450,1035927975893524519),(1451,65289669010057027776749704),(1452,37887480728195765903539943364824760456),(1453,8892357580805170086086),(1454,1693488165703065656),(1455,13872496542762679066649),(1456,114363102060679),(1457,36573843362457421347078166),(1458,1116976274834137143),(1459,1067478470241165512),(1460,1085492868750647503),(1461,13872496542762075086873),(1462,13208332681418425950255),(1463,139104060145781),(1464,96718529974000387191210001),(1465,13872496541113814548536),(1466,1139543212648317098),(1467,132506923425997),(1468,299615645646426766220542205984),(1469,9187577552375257735339),(1470,1139544862318485724),(1471,7084261359569871495198),(1472,279794095952431733781381193750),(1473,19647258430258388293386262),(1474,75264524664632914107597007),(1475,1008893187614048303),(1476,139104060407989),(1477,128653464297519),(1478,7121204408759574691976),(1479,132505044328583),(1480,911200341589544643311241584688),(1481,1085497268072218825),(1482,14362878038),(1483,1085491220020134095),(1484,1139544860908855483),(1485,39881221349444341421271402074963345544),(1486,1080959577744744497),(1487,8855301948225745174700),(1488,136905573990505),(1489,3023191),(1490,1116998270905163831),(1491,127007553347785),(1492,127008694198473),(1493,65289853522512868277403784),(1494,972895730905194646),(1495,1013428127551529110),(1496,68917073721254765286482070),(1497,7674777890847049482379),(1498,3449191),(1499,127008023109834),(1500,1026942225639637192),(1501,8412710711340798976150),(1502,1049462423001170121),(1503,7084369463005371957271),(1504,74962293209726508034818248),(1505,1103507267595632840),(1506,1026944424662982860),(1507,7084401006900703273116),(1508,968389382498336903),(1509,1121521666642092236),(1510,1026940026280837319),(1511,1697914241036337190),(1512,1089984369185931311),(1513,13872496542762007986201),(1514,114363102093451),(1515,9335079445719749492893),(1516,9187577558973267247304),(1517,74961702814824861489430680),(1518,151046518514938761147261861910),(1519,972895731106570441),(1520,7261706826296608980219839304622159),(1521,58337054090517623562469515),(1522,1085492869623087313),(1523,1049464071731683532),(1524,1042418959786412277015595376678),(1525,123709555318944),(1526,123709823721632),(1527,139104060383445),(1528,40546382714877364928629657437309501462),(1529,1657439569421598768),(1530,133605831188693),(1531,12986944727638752886809),(1532,1116998272919207993),(1533,9187564043225576104141),(1534,136905573990569),(1535,118211594494102),(1536,1400655221998616608),(1537,819734300642893855),(1538,819750799357165599),(1539,626472622208501129055070486728),(1540,113262180294687),(1541,1085496717645291693),(1542,1013428676904624273),(1543,8412728728488221335697),(1544,8855486620551492485288),(1545,1302574),(1546,29319808829440772280672285),(1547,3579078226246335963158),(1548,76473229087281614337671356),(1549,1013430876196315281),(1550,11806479192865622130720),(1551,1139534415279661201),(1552,1099011915513651410),(1553,1139547611231781084),(1554,36574286084320138514333728),(1555,8855450584058294812829),(1556,1139539913106481325),(1557,1085497268139204777),(1558,9335174025162094452920),(1559,1544788004408262688),(1560,29319698144468883111936022),(1561,7626978365443625745080110658355225),(1562,4381461043096104420541146531512456),(1563,131953878524016),(1564,1040456872678252694),(1565,900821639964467334),(1566,1139539913509298381),(1567,1099011914909311159),(1568,1139547609687875765),(1569,14462706746241732370438),(1570,26296202859679909463449626),(1571,1013428126947156118),(1572,7674534665130150518817),(1573,7084346956007787978896),(1574,819750794995089425),(1575,12987070831177367224352),(1576,13577312604388730871887),(1577,26599578080272879938953242),(1578,626472622171585122908642083016),(1579,1085494518957400233),(1580,16241918016),(1581,1026942225639629000),(1582,1094503917571096746),(1583,1139544311555645621),(1584,1589867979603378208),(1585,1139544312227045589),(1586,55616491349509745386070151),(1587,1026940026213753030),(1588,720663362091008139),(1589,1139543211641249949),(1590,1026938926433222791),(1591,1013428676904296593),(1592,123709823844433),(1594,74961702814824861019668632),(1595,65288746528717261354746001),(1596,10551929453568162258970),(1597,34156139261156903793066016),(1598,927841582420713503),(1599,6494033124652764766344),(1600,1585381974309830688),(1601,132506252337350),(1602,1013428127618302105),(1603,8707854112369291255894),(1604,8929233021562488823895),(1605,118761685926023),(1606,8486475169637500305608),(1608,130307229155533),(1609,1121528812326690992),(1610,111225344855148633803726895),(1611,1121520017039089872),(1612,132506990280809),(1613,9335151509363786260680),(1614,129206576603341),(1615,9298167906338033598497),(1616,2515308503280075497729613917339700),(1617,13208413754460270772294),(1618,1121523315976634537),(1619,9187577560622870356153),(1620,1040455771153162409),(1621,4564077006535383658608659358941318),(1622,1121529913046130869),(1623,927847086958313519),(1626,851278747542053002),(1627,73450914556265487358607560),(1628,1085491218744606873),(1629,1040450275608510671),(1630,76473745663680668939780273),(1631,96718234826095207838384153),(1632,1982589),(1633,1085491219281461295),(1634,86441553801710807428620317),(1635,133605831123122),(1636,123615100291544634567647238),(1637,626472924366164552817562976456),(1638,7084401006900166336668),(1639,8966158070098450620623),(1640,14564352151),(1641,123708816728209),(1642,299615645461891771489036132384),(1643,596758433233301074223644999712),(1645,1044962122311327951),(1646,102265051635847),(1647,1139540462862344379),(1648,57126209611323005865492512),(1649,1094498968695120058),(1650,26599578134303431016529945),(1651,1950094376806318112),(1652,117570471139428293165596682),(1653,76473450479742294387597524),(1654,1139544862318100653),(1655,851282596369686674),(1657,1932159145617358880),(1658,1139544860908806301),(1659,76171292834334579537576138),(1660,12618009843415447429145),(1661,122407096840666035289055259),(1662,9335137998015013961932),(1663,849303339624973870246088081440),(1664,34155991687204313848217632),(1665,1139543212648267957),(1666,1026944424931295389),(1668,1062978719844114637),(1670,29319845722916825407553565),(1671,9335137998015148269772),(1673,76473450479738993235148974),(1674,1013430876330262673),(1675,1026940026482221263),(1676,1139544862318485692),(1677,133604757094517),(1678,972895731106177177),(1679,1139536064882999453),(1680,1121528812326559913),(1681,9335169527061367455961),(1684,9187505488733570433170),(1685,1085494518957662409),(1686,5050921703014810272329389951074478),(1687,1040450275608436886),(1688,128656753631370),(1691,132506990485680),(1692,119310904795334),(1694,1085495067505336465),(1695,623996742166823858302160109778),(1696,1094504467595583690),(1697,1139544311555875029),(1698,1139544311555596466),(1699,1139544311555612853),(1700,68915893012521213693763723),(1701,7674768884197953249416),(1703,39881383643388025501506792008601681967),(1704,133605831155925),(1705,1589872377649922080),(1706,623996742166823858300951838766),(1707,1058460275534569670),(1708,851282595832750218),(1709,8670996651920655474888),(1710,127008761258150),(1711,1094503917571219669),(1712,1067481768171782315),(1713,96723215973969593341706272),(1714,1135043461982617789),(1715,76473561092630749182853276),(1716,281379259157627926092768140398049644469248166937772060),(1717,119311374639250),(1718,10551785325185745502233),(1719,1121529911972421813),(1720,8670987639222433071242),(1721,9150670557278186635437),(1722,626472924366146538418785059016),(1724,8707921672962181816519),(1725,1139544861915488429),(1726,100059853537310),(1727,123160135016604),(1728,112736502093620529255030818),(1729,12654903332112488210463),(1730,1026942225639661768),(1731,1139544860908757149),(1732,127008023109713),(1733,1044962122311000233),(1734,1917111),(1735,1589806406348177440),(1736,1121529913046376658),(1737,1089970077414260850),(1738,76472675500278829288685715),(1739,139102986313901),(1741,1121529913046163637),(1742,1139543210836074669),(1744,1008893188419747873),(1746,968388282987135111),(1747,972895730300936330),(1748,571996609764109550677863374870),(1749,9335169526511208620205),(1750,67707778714526292569571424),(1751,98416425255046),(1752,963853886832238615),(1753,8966135548799832473746),(1754,73450730012249808406995078),(1755,968361341193633882),(1756,8523413684433464967302),(1758,968391031765778567),(1759,8892267485169968095368),(1760,11806425149670160793647),(1761,76171182131344440615600298),(1762,1040450824827379878),(1763,968361341193633816),(1764,1040455773166624934),(1765,1612398074918617126),(1766,69823804979453883109982342),(1767,9335151502765642449052),(1768,8855274904080005603375),(1769,1499200),(1770,1008905284121591904),(1771,11031603344631304355874),(1772,279794095952418218034696757270),(1773,11437499272096421175334),(1774,128107534688406),(1775,1445686270402904102),(1776,118211393167510),(1777,963870386017198219),(1778,8486511180284925698087),(1780,8412728726288862544029),(1781,8412728721337906045073),(1782,1049465171377447046),(1783,1035947225669755014),(1784,129207784546474),(1785,927843788424085562),(1786,138551350526011),(1787,86871082917935),(1788,113260302041135),(1791,12617969311018801094687),(1793,62871706577752443885592712),(1795,1085496717980573866),(1796,837768498281513018),(1797,138550679658550),(1798,16912924726),(1799,1008889889078911009),(1800,9335169527061300076717),(1801,864790096045736000),(1802,9298276039463032791218),(1803,36574286124867380446691360),(1804,1040455773166362759),(1805,73450914551752541345202310),(1806,1094503917571063974),(1807,864793393640513569),(1808,1094503917638443174),(1809,1860043827621675046),(1810,121510397894802),(1811,65289410570967669760229511),(1812,1139539913509134509),(1813,1139539913509036205),(1814,113259362074671),(1815,75263159357832243644145800),(1816,1116976276981891161),(1817,8892375604000980631728),(1818,36574175471427282584936465),(1820,1085496716705276043),(1821,1139543212648366256),(1823,1139539913106628796),(1824,684626313499500568),(1825,9298172441827256565916),(1826,1139547611231781052),(1827,53199082463666751790989448),(1828,9335151511563211866284),(1829,65289927304997658451706002),(1830,1026944424327389329),(1832,9335115476167445512380),(1834,12987016787981905813536),(1835,16912728094),(1836,1013431425616298014),(1837,1094498969366208720),(1838,133605830893749),(1839,13577348635934797389872),(1840,111225640025577860217970735),(1841,8892141388778314014750),(1843,65289410570967669760229521),(1844,16241639454),(1845,869298093518282912),(1846,8966144564796388343986),(1848,12483543070),(1849,1139547610761617589),(1850,15704768542),(1851,1026940026213728456),(1852,8892357587952868196564),(1853,12483739702),(1854,1581110),(1855,1094503917571219657),(1856,68917073743778261719703712),(1857,8412728725739174199456),(1858,65288783476248604570755208),(1859,7896161342680993431751),(1860,72544293924475519219761333),(1861,1139536064614637756),(1862,29319845686888028388589597),(1863,9298276039463032750258),(1864,1008925627905581208),(1865,14564319433),(1866,108202698242195238399959087),(1867,114912791191690),(1869,1022419930287661190),(1870,16175112368),(1871,7084252339176946802713),(1872,9150666051479267508390),(1873,9298276032309361516649),(1874,8707921672960638042284),(1875,73450951463264431780536494),(1877,9335079445721964552407),(1878,9298240006262598221958),(1879,9150675058121249792105),(1880,7600743148397011410975),(1883,9335169527061702738093),(1884,124806650757288),(1885,1026919682631073959),(1886,13872496542763753201720),(1888,1139547609755197624),(1889,13208413754460270772262),(1890,8486430102296889712670),(1891,4464580488031405129753),(1892,11437499272096421175318),(1893,1121521114201645228),(1896,1026919682631098536),(1897,8486430115490425069607),(1899,102264380407942),(1900,1139547611231748280),(1901,544755279439118145865691332752),(1904,1008893188151312417),(1905,837756401773658159),(1906,86871083008047),(1907,9150620988537844391975),(1908,1085495067438088337),(1909,11437373169657520111647),(1910,1008919576832639023),(1911,11806425149670160719904),(1913,11437247068317056942099),(1914,9298240006266356580493),(1915,968367938397724810),(1917,16711983320),(1918,594274090083935937877033230476),(1921,9150688561780017922200),(1922,963857191340261423),(1923,963865988373282902),(1925,747805852612901954708832616486),(1927,123617129618052973334986786),(1929,7896048723000072126550),(1930,76473598089726430331855014),(1931,4706091024657320857554778139656337),(1932,864776900026572833),(1933,12987485162342346924063),(1934,1067482319538487503),(1936,8597119597583875178641),(1939,1067482318263410859),(1940,14362320982),(1941,1085497266528706761),(1942,1139539912234213546),(1943,1085496716705767594),(1945,1013428677307007121),(1946,1026944420635943057),(1948,1031429878388105249),(1949,1094498968627724434),(1950,117570471175457090184601610),(1951,8412728726838752960665),(1952,9335137998015349260457),(1953,1139543208688459933),(1954,794833976715789493584905240608),(1955,14362001467),(1956,14362820694),(1957,68917073743773863135936665),(1958,8892375604000108175536),(1959,1022632166377712273343293677590),(1960,7674750854956036858001),(1961,8412728728488490205391),(1963,9187523509178923942041),(1964,139102986346675),(1966,1139543212648267893),(1968,1026944424863801489),(1969,1139547611231649980),(1970,963883575726694431),(1971,1085489020795486384),(1972,1085495067438227601),(1973,614088082958482176057200468120),(1974,1121529912375025817),(1975,9187505493131415257245),(1976,9335137999114659856584),(1978,9335174031210683621558),(1979,626472924034033062202361856086),(1981,14942159963120948469778),(1982,8597223194671103729866),(1983,1139544311153205436),(1984,1139543212648169648),(1986,1139544310817661106),(1987,1085495068646301872),(1988,129206173704365),(1989,139104060121269),(1990,6752197464743073595478),(1991,76473745663674069051441309),(1992,9335147005214604058805),(1993,931043344219167655751412285492),(1994,128657223270486),(1995,76473745650166568704188588),(1996,8892344074404938104879),(1998,9187505493132220924064),(1999,65288746582760457151651976),(2000,2064618),(2001,16913006656),(2002,108202661326189092844003375),(2003,1135043453593067613),(2004,927847080649809937),(2005,1085494517682217105),(2006,1825580289945142172347056972333083),(2007,16242032718),(2008,9187573052623585460403),(2011,1080950781652107311),(2012,1134986279256449055),(2013,1049431081818857606),(2014,2064626),(2015,128657893859424),(2016,1117005965338992671),(2017,26296534923593984359268377),(2018,75264635291046463315312792),(2019,1121528812259319953),(2020,8412670170694258139277),(2021,927841589400092719),(2022,76473524262212790373720271),(2023,1085496717980688557),(2025,1139547609419391129),(2026,864770297587687455),(2027,9335174031210079502548),(2028,1982698),(2029,71335294353922738880110792),(2031,16617053857906804222961999335368351754),(2032,16617053857906804222962006482395324439),(2035,9150404794861318774800),(2036,792356585258722879859044245536),(2039,279807093454708262015361998880),(2040,1134986277444886544),(2041,1080949679992332315),(2042,279803768724178326555694850080),(2043,71335294236807155986841738),(2044,123314123386407213708361757),(2046,79170877382687),(2048,927843788423381039),(2049,4316911943906366947368),(2050,1044962120432033961),(2051,9335151508814030446797),(2053,1085497268139008167),(2055,963870381855465495),(2056,11843201539279130247199),(2057,7674768860558251925640),(2058,5050884557559043455770630363947144),(2059,240186664156269352916145717279),(2062,76472675437228434505547921),(2063,1103507265045233832),(2064,102265185853575),(2065,6863008500583537827867),(2066,7674750846159474008204),(2067,66498483964537087903039633),(2069,55617266144289887205113992),(2070,76472675473257231524511897),(2071,1085494517749383337),(2072,888878731603387024313852297264),(2073,9335174031210683146397),(2074,73450656270314461604733078),(2075,1612413468081176614),(2076,138554573144176),(2077,113643491624268673533354039),(2078,8154420235271450837128),(2079,64684505060910222651138134),(2081,1094498968694874259),(2082,1121530463137374361),(2086,56825306493165181198278796),(2088,65288783422209257534333078),(2089,76473229087284912872612040),(2091,8265069192108837552161),(2092,1026919682966642856),(2093,1049464069583937707),(2094,6862891410292029530143),(2095,1035914782559559727),(2098,1053921484755820575),(2099,931005871798895159290219675704),(2100,1139535513248047272),(2101,16912613392),(2102,1080977170870698031),(2103,16644915320),(2104,15705358438),(2105,8966144558197707735208),(2106,8154384211972057038987),(2107,86445058939785592957034518),(2108,138554169868318),(2110,9298167937122211668057),(2111,138548129161247),(2112,626472924513693461712236642456),(2113,6715299469140554866704),(2114,864774697848676383),(2115,1982650),(2116,711652310518341665),(2117,12483493912),(2118,16241590296),(2119,98967590600794),(2120,711654513232846881),(2121,9150512885652569923662),(2122,9150422813660022513722),(2123,1094503917571096749),(2124,9298122867041077305433),(2125,113255737843743),(2126,864777996384026657),(2127,8855139800492855271457),(2129,5132066197314019215469570044534936),(2130,76473450479738993033724076),(2131,9150593986187239162008),(2132,8412584596254762442891),(2133,8117288054694580748349),(2134,1040450275608486038),(2135,1058470170803527819),(2136,7453326872378002735243),(2137,1581102),(2138,13825949774),(2139,16107651184),(2140,564558995374124356240726499467),(2141,837701418608730139),(2142,111225640025575111036100625),(2143,1117005966950203423),(2144,8855401009271242760281),(2146,111230326070529735120338992),(2147,1067478468093370536),(2148,648580475258617937),(2149,128655343943704),(2150,12483428368),(2151,9150666047630171045977),(2152,9297870667660967288857),(2153,1094498966211584147),(2154,8634040080387332194393),(2155,36574286196933771584536624),(2156,8486466127797655748697),(2157,1499182),(2158,8264843959342521901081),(2162,15436562534),(2164,9150593984536695742522),(2166,128657894359136),(2167,13208765039629923311714),(2168,299615645461891771488432029721),(2169,864778000075071521),(2170,4543774792309250200227002211983496),(2171,8486367051903113371681),(2172,7084387477404552478753),(2173,2064567),(2175,114363102224523),(2177,113262650966160),(2178,837753101695328313),(2180,12886425664),(2181,55616380669045303061651592),(2182,71032804631086303169609935),(2183,58034269170230913495998497),(2184,8671010164919097753807),(2185,16643981371),(2186,16644522104),(2187,1010189298781447905145468289090),(2188,42041866001036290677712858972241387670),(2190,74962367019223544285446278),(2191,586820152796741659992583954464),(2193,702640711069343769),(2194,8855121781696299016225),(2195,14362599510),(2196,74962256293718157952106630),(2197,74962256293708266441162890),(2199,4888645085047202395536500210270233),(2202,8744815161659289624774),(2203,1013430876934234265),(2204,76472970819351034407256224),(2206,972895731106586825),(2207,1661864000654606384),(2208,1058448728246075526),(2209,534854175943384603354314457224),(2213,8265069192107898028065),(2215,711654509071835169),(2217,968372336846889098),(2218,864770298594459679),(2219,1008911880251195425),(2221,1085466478122246234),(2222,74962293182703810289180872),(2223,12952657951),(2224,12281569311),(2225,8855473083357954695207),(2227,11677589535),(2228,1080977166776877137),(2230,7600923336367873310753),(2231,8412683683695116361863),(2232,73450582442805770187129014),(2233,1916987),(2234,65289927079803932852248712),(2235,1139543212648112304),(2238,864776896872398881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c0a48191190d 0x26cc46482a90986 0xcc01b9127074e 0x3cd44da8f491e26) (w 0x64609c89731372 0x28c13e84fd0a79 0x36406b818d11ea 0xb1478980331372)) (q (w 0x1c0439e8a6884fb 0xcc4d9868f0292 0x4e40c8827d1e26 0x3d241d3803712e6) (w 0x16ec3a089c48553 0x132c04c83290326 0xaa40a58a8d01c2 0x4e40c882c504fa))) (q (q (w 0x5544648acb12e6 0xdc89383a71366 0x26d47a48f130066 0x3d241f389b91e6a) (w 0x4e63db8a86806f 0x3cd20c8c3cf207d 0x7c401b41939372 0xaa623f8fc884fb)) (q (w 0xe9e03484f70145 0x1bec20286990bd9 0x1ddc51e87b70fe6 0x36544e244c38ef2) (w 0x1be410e872701a6 0x1eec4dd8a3d1696 0x270c3cf840519aa 0x267c02f80691036)))) (q (q (q (w 0x132c26985b50136 0x2b2c4dc85ed0bd2 0xec0c989b503e2 0xb147a483e712e6) (w 0x267a29ec2e1123e 0x2a1c042879f202a 0x26e429e87fd0f82 0x25cc01d81f11596)) (q (w 0x247c4648f4907ce 0x1c2c3cf453d85c2 0x1a3e4b98acb150e 0x17b426582a90135) (w 0xac34787bf158a 0x54406c80d30242 0x9b448f853d02a6 0x2b2c4dc82e104d2))) (q (q (w 0xec0c989b503e2 0x1a3a154cf4907ce 0x2a1c35083610c6a 0x14f64b98acb059e) (w 0x8fc017813304e9 0x10cc10e847508d6 0x83211fc0d901a6 0x12400d832b0d72)) (q (w 0x297452b83490696 0xe3407084011386 0x8fc0a9814b06c2 0x26e44c5853d01ca) (w 0x1f041cc893d1596 0x1fdc59f87fd0f62 0xf9c4b984cb14b2 0x42ac200423f9e92))))) (q (q (q (q (w 0x206c219879f01b2 0x1f0411f8a6708e6 0x17c0348a590ffa 0xaa405080990996) (w 0x26d40f88acb1372 0xf9c4b9803b0326 0x8fe464827d1e92 0x267c154c0851031)) (q (w 0x26fc34680a109e2 0xec11281f1047e 0x2cb211fc8c91e92 0xd2c00d80490642) (w 0xca43fe87b10692 0xa640d385b50bd6 0x14f620284010766 0x2bc0b98755222d))) (q (q (w 0xd2c2f5801b0092 0x2b9c56281b50692 0x14f43db87bf0eee 0x2842bc85770996) (w 0xe3413480e11386 0x26dc0a9814b06c2 0x24f4565898b11e6 0x26d40f881850732)) (q (w 0x25cc01d82570326 0x232413e8f4907ce 0xba057c23f0ad2 0x1a410e843308d6) (w 0x9a4131809900be 0x36401d81f10266 0x1a45f3427d81a6 0x3d92347c09904ea)))) (q (q (q (w 0xb8448f869994f6 0x54409080290d1e 0xec0f889b904fa 0x36411f85691192) (w 0x11fa13ec0af01a6 0x87421982e18056 0x9b402f806902a2 0x9f4050809b04d2)) (q (w 0x15a405780d901a6 0xec0f889b9047e 0xfc47a440afa24e 0x9f61b08ff4847f) (w 0x299c4df899f02a2 0xf404d84fd14f6 0x16c4b984a50866 0x2afc090828107ce))) (q (q (w 0x6a406c80d30b6a 0x2b2c4dc80670346 0x2bc0c89127136a 0x8fc01b891f1e92) (w 0x282347c1f10326 0x15a453385e918c2 0x1c640b946a78b6a 0x1e403f8777036a)) (q (w 0x267a0b9c4050f6e 0x2844df84f1140a 0x27040b982c5059e 0x384060833b0d96) (w 0x1e7c353814b1d0a 0x26e44c588f31c5e 0x26d40c283991596 0x12cc48f91271192)))))) (q (q (q (q (q (w 0xf9c4b980a5034e 0x68c02f8abf061a 0x64c01b88f501ae 0x3d24057819103e2) (w 0x322052c23f0d1e 0x150429a83430276 0xc34052803d0866 0x68c259805f157e)) (q (w 0x1a3c47a80d7034e 0x3d2405781911372 0x14f2052c1f1006e 0x1ff43e084050596) (w 0x131c7b241738bd6 0xe0c4b981730996 0x262c47989b706c2 0x449c464893d1596))) (q (q (w 0x16d401580e1123e 0x69c052806711ea 0x7c411f80370346 0x26d47a480af0322) (w 0x1e7c35341738326 0x5cc74283e712e6 0x12cc03388f51c5e 0x2b2c4dc81a70346)) (q (w 0x3d240578191136a 0xcc0f88193006e 0x1a6404d4173814a 0x36406b88f500ce) (w 0x449c46489b902e6 0x7c411f891f015e 0x25ca0b9c0a50066 0x5444df899f04fa)))) (q (q (q (w 0x299c27e8a7b05d2 0x6a404d80990b6a 0x36406b88f500ce 0x9f60f88acb1372) (w 0x23d41c186a712e5 0x5240a5806706c2 0x5cc13e81a70346 0x2b2c4dc80a50066)) (q (w 0x3d240578191136a 0x64c11f8037123e 0xcdc19f403783e2 0x2be87f828e814b) (w 0xbe20b9c6250e09 0x13320c8c2250452 0x8641844193859e 0x29445738f0b068e))) (q (q (w 0x8fe1678a870f6e 0x3f7a13ec81b0f15 0x15dc5798d01093a 0x335431b8b790af2) (w 0x28e413e89c30f3e 0x1c4c4e089bd138a 0x229c0ae87190e3a 0xb3c0c98885006e)) (q (w 0x23cc4db8b9512e6 0x8dc4dc8acb1316 0x267c03c8f05127a 0x247c89388c9010a) (w 0x7a456d430d9366 0x1e543d2823e867f 0x3352347c7530a7b 0x15a42cc89c30f3e))))) (q (q (q (q (w 0x221427781ff0bf6 0x23240428193133e 0xf9c4b98a3707e6 0x2b2c7a4830d136a) (w 0xc3648f893d046e 0x1e7c1b4827d1109 0x9f64b989b9127a 0x147c230849d1615)) (q (w 0x10cc68086fb0d3a 0x8c43168d5d0c6a 0x3dec3ca87a5047e 0x5740da885d01de) (w 0x1eec51e87b70eee 0x1c7454387bd167e 0x3574736423f859e 0x64c5c082310602))) (q (q (w 0x229c01b888506a6 0x3dd451c89c3047e 0x26dc38e89bd0c02 0x26e449e898b11e6) (w 0x271418689bb0732 0x267c35a8f491e52 0x247c89388c9010a 0x1a665658b9512e6)) (q (w 0x10b453a8625159d 0x9f43c586d91db2 0x267c4d986990f3e 0x26ec48f89b9010a) (w 0x2e5489388c9061a 0x26ca13ecf29138a 0x9f4186c9c10e32 0x1a6626e85ea84fb)))) (q (q (q (w 0x247c893827d1e09 0x3d241f98f0684fb 0x229c43989b28d4f 0x267c277889d03f2) (w 0x24f44428393010a 0x1ae646483fd1372 0x2b74380c59718dd 0x26e435c87059ec2)) (q (w 0xd8454387b70eee 0x1a9c565891f04fa 0x13ac5d346b9a24e 0x1c6438e853c8e4f) (w 0xd2c07789b31ef6 0x24f44c588f3046e 0x1edc5738f490732 0x247c13e8361150e))) (q (q (w 0x8fc4e1453d9596 0x267c3008f751472 0x1c744e08e55137a 0x23cc4db87190b7a) (w 0xe644dc893d1316 0xd8454387bf158a 0x26ec565891f04fa 0x449c46489b50a7a)) (q (w 0xdc45386b91e92 0x3dda01bc9b30d4e 0xe4c4d987190e3a 0x232429e89bb006e) (w 0x294c13e83fd224e 0x1bfc65340379e92 0x397431682710722 0x8c411b89bb0c02))))))) (q (q (q (q (q (q (w 0x1c444de8969127a 0x271413e891f172a 0x64347423f806e 0xd1c1a5804b015a) (w 0x2944573823f0572 0x2a1c3db870f0e22 0x27145ca8973059e 0x247c13e8361006e)) (q (w 0x24f4565898b11e6 0x17b201bcf490732 0xfc401b423f89a6 0x8a47cb40379e92) (w 0x17243238e3284fb 0x974320453d95ba 0x1a3e40d870c8c83 0x178a353c53b0b3d))) (q (q (w 0x1a3478245e383ea 0xb1431a8a428d1b 0x2dc235cc6af0d56 0x2f9442f89b51592) (w 0x1ae42da84cb09fa 0x1bfe4dc8acb0e82 0xd843cf86531db1 0x2e541868037137e)) (q (w 0x270c3cf86fe8ea7 0x33b472286cf0dbe 0x26fc49e83d10d16 0x2e544b9830d006e) (w 0x1e967a483f1123e 0x217e4de871d1365 0x1e7c37f88738cfe 0x1b3c36c86df1386)))) (q (q (q (w 0xc3401b89bf127a 0xfc448f8b9512e6 0x31428d46ff9e92 0x21cc39e479f8a6a) (w 0x1bfe01b89bf0dfe 0x14cc3568b3d1ee1 0x3b6459086cb04d2 0x217a439c6d90ca6)) (q (w 0xdc4df868d1c76 0xf341f8891f07e6 0x26ea346c6ff1e92 0x1a3431a8649099e) (w 0x10043dd88731386 0xf341d188f50ea6 0x247c3d286ff0766 0x2b2c5ca897307e2))) (q (q (w 0xdc4df89b9127a 0x271201bcf49061a 0x388a01bc0371e52 0x39b2186c7b70bfa) (w 0x133e525860108d6 0x3c2c1b3820b1bad 0x1a3611b84051506 0x1bfe4a78b73128d)) (q (w 0x1d4e3db88371865 0x316a3d2cc6302fd 0x217e26284c708da 0x25d2442ca2b0801) (w 0xdac4a948a7a29e 0x5c44b348f392d6 0xdac54348f593a2 0x247e4a68983142a))))) (q (q (q (q (w 0x2ce249ed08512ed 0xae24b4c2230d16 0x343c1c0499f859e 0x3b245768c1c8703) (w 0x2804757843c9367 0x15bc504822f0cfa 0x15dc58587890f0e 0x136423089f31332)) (q (w 0x132c50a84d3135a 0xa8c3368290887b 0x1442148c2c321fe 0x11862a885530a42) (w 0x2532288c6811709 0x29bc46c80f904f2 0x2c442a845219382 0x15a44fa8afb0a42))) (q (q (w 0x132c33e45219382 0x1e1e17285eb0bd2 0x18c23adc75b1929 0xa843394789849e) (w 0x30e44e049b58e82 0x131c1298290936f 0xb9c77489a5098a 0x26da129c4f107ea)) (q (w 0xa464fa80e101f2 0x26de24782890cf1 0x352a4dcc2bd2149 0xfc449749bb8946) (w 0x270e617854e937f 0xec23adc75b1ddd 0x123c51149c58636 0x19fc5078fef135a)))) (q (q (q (w 0x278c18d873d0cf6 0x16d468f85d10762 0x260c7ec8a170516 0xfc449783e707de) (w 0xb944fa83d302f2 0x399a497d087001a 0x309c280498383e2 0x3e041368aac8a03)) (q (w 0x2816213916e935b 0x28266c98719211d 0x280250bc0851f5d 0x64a50fca83174e) (w 0x287c5378e69056e 0x1edc528856b02fe 0x33ac507894d197e 0x3ef47ec842913ea))) (q (q (w 0x421c0428930856f 0x2f0a50fc7191f5e 0x28ae66f8b990d0a 0x21446c8c0f17a1) (w 0x17cc5158c590156 0x27d47ec908715ba 0x287a515cfaf1f7a 0x274c84383ef056e)) (q (w 0x165c846847905ca 0x17e22cbd087137e 0x65250fc5d103ea 0x28ac2198c070912) (w 0x3f647de85970156 0x32fc480419593ea 0xfbc15b459785ca 0x1c14263908d08de)))))) (q (q (q (q (q (w 0x1cc042886d1f5e 0x27d456e82e5210e 0x2a7c7de81950be6 0xe1446c419598b2) (w 0x2f4472680850156 0x2ae7de89f51f5e 0x21b453780731cd1 0x31640ca80ab09de)) (q (w 0x2402055d08707ce 0xfc4843419586d2 0x421c05589be856f 0x236650b80e48157) (w 0x24061b58c011539 0x22cc26585bd1d19 0x364c1d983d3135a 0x421c33f8c290e82))) (q (q (w 0x278c4e98fd91f7a 0xadc072856b0156 0x19fc34f8a0e9457 0xecc3a08a378cf6) (w 0x1fdc3e08b3f0806 0x3f647de85eb0ffa 0xadc07285bd0ad6 0x278c54f81cf13a6)) (q (w 0x3d5c4494a438156 0x101465f891f06c2 0x291e4a683fd13ea 0xa443a7863b1401) (w 0x1edc3bb81b510ba 0x26644858635148e 0xefc4a6815d13e6 0xa44500463b8782)))) (q (q (q (w 0x1d7c53e868d036a 0x18ec34e882b0f82 0x19841cc83bf0782 0x285c0ae856b13e6) (w 0x2ac4f189d3039e 0x19ec84383ef129a 0x3ef47ec867f141e 0x21742958b0a8523)) (q (w 0x1ee43bb87730312 0xa447778adf0f6e 0x19fc50784d909b6 0x26644858fd91f7a) (w 0x16f40e7856b13e6 0x274c0ae80ab13c6 0x62684383ef129a 0x364c302859115bd))) (q (q (w 0x1d045c486730766 0x15ac8438c290312 0x73c2de8a171e5a 0x2ac4f18a9f13a6) (w 0x3f647de82b701ca 0x27020c4ca430996 0x16cc2a584c7089e 0x12043bb87ed036a)) (q (w 0x7c40a84291898a 0xac01389c11912 0x1cc263886d089e 0xa443db840506c2) (w 0x73c50b88b30ad6 0x2be405589e313a6 0x131c0aa80f9086a 0xc6c5a783b11382))))) (q (q (q (q (w 0x73c50b83d30faa 0x22cc49780ab13c6 0x421c1f7894d1f7a 0x7c43bf908c8523) (w 0x2e42b08d951382 0x5dc1d88daf018e 0x137443682910012 0x1d0439f867f141e)) (q (w 0x421c1e98fd90996 0x39425a8fbd125e 0x2a7c0e789d3056e 0x62445980ab13c6) (w 0x3f6451b8fbc8523 0x1fdc59f87410637 0x3942b582910bd6 0x278c54f81cf056e))) (q (q (w 0x62445983d30156 0x2822148d0871f7a 0x5440a6803b01ae 0x384094889303e2) (w 0xd8443681b50bda 0x1cc53e8ac5096a 0x283c4158829144a 0x30a43a0867f0636)) (q (w 0xadc072856b1fb2 0x2ac4f18a9f039e 0x3ef40c488b307a6 0x111423f4129a10e) (w 0x364c3ea8657007a 0x35c06986ed0866 0x2e6a295c9f501b2 0x6b43ea8a8d011e)))) (q (q (q (w 0xf4c0f8852b1b2a 0x29c03c8ce88a57 0x1edc3dd87770ed6 0x14ac84681950b2e) (w 0x12d47d7886d1616 0x21426e84db125e 0x1cfc342867f141e 0x242c7ec8c290e82)) (q (w 0x3941fe89f31332 0x278c54f81cf056e 0x421c7de83d30156 0x4a42f081958996) (w 0x274c2d785b90b6e 0x62445980ab13c6 0x3c9c3a041298522 0x8dc3cb81898766))) (q (q (w 0x364c4a685911402 0x15ac7de8c4107de 0x4a4141827701ca 0x73c15b8fd9210e) (w 0xa4605589e3153e 0x1f045a78105123d 0x15bc33e880f1382 0x19841488a15087a)) (q (w 0x3f6426580e507fa 0xadc50784d31f5e 0x2ac4f18a9f039e 0x73c0c48ade820b) (w 0x16f40ca88b28313 0x3ebc08281890b6e 0x3ef450784d909a6 0x3942b589d31fb2)))))))) (q (q (q (q (q (q (q (w 0x2ac4f18a9f056e 0x28aa082c4cb0252 0x6267ec8fbd1a06 0x163c3a04105820a) (w 0x20ac2f5831b0b7a 0x274c7de90870ffa 0x73c15b80e50ad6 0x41405589e3153e)) (q (w 0x15bc0848f8c832b 0x364c50a891f06fa 0x1ba437285450bda 0x224c25b8a7b158a) (w 0xc6c2cb84c51052 0x1d0439f86850cda 0x2141d9886d1f5e 0x6543e0840300e6))) (q (q (w 0xa0c0c48a0f020a 0x2a7c0e781290516 0xff415b80e50ad6 0x27d47ec8fbd210e) (w 0x3162082c0ab13c6 0x421c082812987ce 0x31642b589be820b 0xc6a0c4d0871576)) (q (w 0x278c2f587f7167e 0x62408285b50156 0x3fbc7d78a21032b 0x19ec33f866d141e) (w 0x2ac4f18fd91f7a 0xa4607281050b6a 0x35fc2eb8e511681 0x3f648438a170646)))) (q (q (q (w 0x150407280ab13ea 0x24c40828fbd0e7a 0xa46148831ba10e 0x421c1f88abb18b2) (w 0xdf61f7891e8647 0xc8e84383a50645 0x3e045078bfd0879 0x289c56285eb0996)) (q (w 0x364c3db87bf0ad2 0xf441f2840315be 0x3ef484383b307a6 0x2ac4f18fd90cc2) (w 0xff40c481050b6a 0x189c29087f2896b 0x16d44fa853b09f2 0x110c327847e896f))) (q (q (w 0x19cc219803f0c0a 0x12dc5fe87330a82 0x41405589e313ea 0xfe7ec8fbd1e5a) (w 0x289c562843d0bd1 0xdf421ec7b70f7e 0x134c4368faf007e 0xac45078d9309ba)) (q (w 0x278c33084cb1f02 0xfc407285b50156 0x421c7de8fd9020a 0xf12158c3fd0646) (w 0x1a7c350829d04be 0xc9c0c29177141e 0x100c20285d70866 0x1f0459f84a50a82))))) (q (q (q (q (w 0x1ff43fb86750e7a 0x12d415885eb032a 0xe647ec8fbd1982 0x27d44f9890b210e) (w 0x4142da80ab13c6 0xdf212fc3230312 0x6547a282b19ce6 0x3940c480ab13c6)) (q (w 0x421c7de83cd07e2 0x1ccc40d8708832b 0xac448f83611126 0x6244fa84050b2e) (w 0x4141f883ef01ca 0x134c7d78f2d210e 0x278c1fe825f032a 0xc8c7ec8fbd0156))) (q (q (w 0x19ec5d0869c8563 0x2b143738e730c4e 0x1ef43df843d167e 0x3f6433081950562) (w 0x4142da80ab13c6 0x3ef412f83fd0312 0x45dc39b4195a10e 0x65450782b19f02)) (q (w 0x3ef4843825f079a 0x421c09489f51fb2 0x4a60949086832b 0x3b443df8cf31359) (w 0xc6c1d983cd0806 0x2ac4f189f5210e 0x4a40c481050b6a 0x97e7de8fd90cfe)))) (q (q (q (w 0x25343c3836b1b1d 0x12e40db83ef142a 0x2ac4f19087142e 0x4a41fe81890b6a) (w 0x343c5ba860501ca 0x41433f8675094a 0x24c47ec89f51f7a 0xe0212fd08704be)) (q (w 0x3adc605886d00ee 0x421c12f83d105da 0x4144fa8fd91f7a 0x39409483fd032a) (w 0x110c5a5878884bf 0xfbc33986050c96 0xfcc7348a1714f6 0x19d42a084a50866))) (q (q (w 0xa0c70886870e7a 0x3ef4843822307a2 0x39408289f51fb2 0x4a41fe825f05fa) (w 0x299c385431b832a 0x4144fa8a17007e 0x9b45cf82fd01ca 0x97c18d82f90522)) (q (w 0x24c4094819507fa 0x15a4386403fa10e 0xecc1e983e515be 0x278c7de9087007e) (w 0x62408285b50156 0xc6c17c826d173e 0x65409483fd04be 0x1efc21e875c807f)))))) (q (q (q (q (q (w 0x97c507803f06fa 0x3f64330908701ca 0x4142da80ab13c6 0x421c1f8812907fa) (w 0xf44504403f85ca 0x2ae7de9087079a 0x2ee2082ce3b13a1 0x4a60a4814d08f6)) (q (w 0x271a0c4c0ed1701 0x134c52a419595b6 0xa461b586b884bf 0x271a172ce7313aa) (w 0xc6e453909d0ba2 0x1312049c0970125 0x19ac33784431ca2 0x27347d7862d0c62))) (q (q (w 0x3f647de8a83010a 0x39401f87191396 0x9dc5378e69056e 0x17a42da8e3e8647) (w 0x1c2c4e385691036 0xdac84689d50e0a 0x3f647de8405197e 0x39401f87191396)) (q (w 0x2b1455d8c59056e 0xc9e52887b70f3a 0x229c84e8bd7138d 0x38fa1bec9cb0376) (w 0x3a2c40d8efd0966 0xdac84689d50e16 0x272c7ec8405197e 0xdf462c82b701ca)))) (q (q (q (w 0x27447de8a6f1576 0x1c2a1f2c03f0e32 0x10f638386e5179a 0x19a45bc862d1399) (w 0x2754375836b0cf6 0x3cb426284c7087a 0xadc8b344b59396 0xf9225bca6f1cd2)) (q (w 0x12d426580971e8a 0x3947ec84b71f5e 0xc9c191819118b2 0x2e7c7de8a6f06fa) (w 0xfc38c89d105fa 0xadc17c826d04c2 0x12d204bc2c51576 0x271c0428faf09de))) (q (q (w 0x9841938323012e 0x3f645cf82f904da 0xb1462c8e6901ca 0x27447de8a6f06fa) (w 0xbf40c8803f0e32 0x2e9a04bc2b71576 0x20d44e2419194f6 0x10cc0c88af1001a)) (q (w 0x19cc2a084a50c0a 0x1a1c6cb8f890e7a 0x421c17e80970506 0xadc4e58fd91f7a) (w 0xfc38c893f1576 0x456c27e82e4812f 0xadc46c41919396 0x1812172ca6f1cd2))))) (q (q (q (q (w 0x2ab452684c70c4a 0x1b3c0c882e516d2 0x19fc3a08d190a82 0x3ef4843837d012e) (w 0x316453789cb1fb2 0xfc38c893f1576 0x1c648ad8ffc812f 0x39a415b80e5007e)) (q (w 0xdac1a4419194de 0x3e42a989d50d7a 0x3ebc51c8a99087a 0x18643188435010a) (w 0x3f647de86730c0a 0x39401f87191396 0x31645378e69056e 0x131450b42e59576))) (q (q (w 0x43144e6862d0cd2 0x1cd434f87070996 0x274417e82e50cf6 0x3947ec83a50322) (w 0x9a41e68e69056e 0x2b9c055826104da 0x1ef459f87b715f6 0x3ef41e9914f0806)) (q (w 0x29bc01f8719210e 0x2aec62c83b3058a 0xfc38c893f012e 0x9d401d8ffc812f) (w 0x1a143474191871a 0xb961c38e730dce 0x272c0dd909d0329 0x29ec40d8c2c832b)))) (q (q (q (w 0x35d2191c4c71472 0x122423a83811036 0x18644e584c9098e 0xda41a543278972) (w 0xc8c1c6908e87cb 0xc9c4308e2905ca 0x421c0428faf00e6 0x1c644e58fd91f7a)) (q (w 0x39a415b80e5007e 0x18643028abb14de 0x10f60428ae0864f 0x12d64e887b31f5d) (w 0xc9c8468193010a 0x3f647de807310c2 0x2aec62c8a6f1cd2 0xadc0728237012e))) (q (q (w 0xc9e01f8719127e 0x3ef40428a870969 0x39403988611fb2 0x31645378e69056e) (w 0x12d601f87191576 0x1e9c33d8e6113a1 0xc6c1e989c70e82 0x1edc25a88a7213a)) (q (w 0xd2c3d68ae7167e 0x272c7ec8fbd210e 0x39411b809714de 0x2aec62c836b056e) (w 0x12d601f8719127e 0x42744308705138d 0x3ff2290c9cb0396 0x412295c9cb0e0a))))))) (q (q (q (q (q (q (w 0x1f8a082c6350c6e 0x19fc7c084f7134a 0x15dc24e8fe089ef 0x33545bc8d010af2) (w 0x271c27b89d1059e 0x23dc4c689c90a56 0x4141b5807310c2 0x12d4073908d0a42)) (q (w 0x1864302832713aa 0xadc0728fd91f7a 0x2aec62c8a6f1cd2 0x25c01f8719127e) (w 0x2c2c0ac885c864f 0x22a47fc85c500fe 0x1edc1e984670eee 0x27245438a251a02))) (q (q (w 0x149c16788f7131a 0x2d246208a08896b 0xda41b5908d13aa 0x421c2da8c29096a) (w 0xadc0728fd91f7a 0x29bc84e8c591cd2 0x15a401f87191576 0xd9c2338810896b)) (q (w 0x3bbc350836306d6 0x1fdc3e08b3f080a 0x23dc25a85eb0ffa 0x39462c82cf139a) (w 0x2aec537909d056e 0x3eba25ac03f0e32 0x13de26584d3098e 0x21847d7832313a9)))) (q (q (q (w 0x2141b0836b211a 0x1f042028cbf00e6 0x17b440e87fd0c6a 0x3ef484e84f7096a) (w 0x29bc73489cb1fb2 0x39455d8c59059e 0x1c6449f8327056e 0x2a6c7d74323807e)) (q (w 0x39a4039808510c2 0x271c15b80e514de 0xc8e01f87190646 0x45dc7a080ab1ca1) (w 0xc8c4e8867f1f02 0x3f647de8327139a 0x25c01f87191396 0x18146bc851c8647))) (q (q (w 0x45dc72880ab1e82 0x3f647de867f1f02 0x25c01f87191396 0xe3438643278646) (w 0x275440d84330dca 0x18845978f2d0c6a 0x21413b8a271f5e 0x453c77787970f6e)) (q (w 0x421c1d983d30156 0x10d44e58fd91f7a 0x64c84682cf0646 0x39a415b80e5046e) (w 0x316419389d114de 0xfc38c893f1576 0x1bac1b5911e8157 0x164c21844b593aa))))) (q (q (q (q (w 0x272c0ca84b520a6 0x8944e6860513a2 0x42347ec8fbd142e 0xadc07282370326) (w 0xc9c4e88a6f1cd2 0x2ac49f8abb18b2 0x2ae01f8719139a 0x28ea0cace29211d)) (q (w 0xdac597880f0a42 0xb3c19184351f7a 0x39411b8193211a 0x27445378e69056e) (w 0x24fc55d8c59064e 0x65225ac03f0e32 0x111417282550322 0x3f647de908708de))) (q (q (w 0x181419180971396 0x12d44ea8193211a 0x273411b80851f5e 0x1c6419389d1127e) (w 0x39455d8c59007e 0x25e5378e69056e 0x2ac32d82e50329 0x272c7ec8fbd210e)) (q (w 0x8dc0c9908d0c0a 0x29bc73482b701ca 0x2aec62c832713a2 0x273425a89d5127e) (w 0x25e04b803f0e32 0x2a6480785d90ff1 0x2bec0428faf089a 0x39a420287b715ce)))) (q (q (q (w 0xc8c21a893f14de 0x1c6419389d1059e 0x39455d8c59007e 0x2ae04b8619056e) (w 0x4274846843d138d 0x3947de81bb038e 0x31645378e69056e 0x64601f87191576)) (q (w 0x3f4c5a48c291411 0x3ef4843859915ba 0xda484689cb1fb2 0x644055836b13aa) (w 0x1c6449f8abb18b2 0x12dc7d78443007e 0x65215bc323012e 0x3f4c5a4870b0c4a))) (q (q (w 0x30c451c90c8832b 0x271c0ca85691036 0x113454c900f056e 0x42344ea84b71f5e) (w 0x2ac1b0836906d6 0x274404b86190322 0x24fc1918435064e 0x272c7ec8fbd210e)) (q (w 0x29bc734803f0e32 0xfe13c8abb18b2 0x1ada01ac0350135 0x28a04bc80f1082) (w 0x299c7b340ab83fa 0x23340e3893c8323 0x212a0cad0f31112 0x1c3c44942798ae2)))))) (q (q (q (q (q (w 0x3e72172c897056f 0xc8e6828cd303f2 0x2782193c63312e5 0x5e440a443da182) (w 0x12d60dd82d1152a 0x27c225bcf3913b5 0x3ea442c44f788ea 0x149e07685508a43)) (q (w 0x29dc264452b8ae2 0x2b722a5c4330a8b 0x184c56b85f91d26 0x4442b3456b89da) (w 0x231a2c7c44d0a32 0x290454345919d62 0x165e53d84c68b27 0x2a0a2d9cddf150d))) (q (q (w 0x17161678e610cce 0x17b22ecc56f0bd1 0x1c1443445e18ade 0x12e427c81b68c0b) (w 0xec41f88d60836f 0x26f486a854e8c43 0x25d445388848c4b 0x185486346279196)) (q (w 0x18ce38f89528c2b 0x18ee1778389082d 0x228c46181bf10b1 0x1c7440b41bf826e) (w 0x1c744ef4657a2fa 0x177c1f9909d0ccf 0x1814447467d9652 0xfcc46a81c70396)))) (q (q (q (w 0x115c4bf89ed1652 0x1c1443046058cfa 0x22a40e981d70876 0xdf2346c9751396) (w 0x1c7434683d307e6 0x2ca433e84570c0a 0x2ca21becb2907ce 0x10b4538460587ce)) (q (w 0x1a3e36c86c68d1b 0x18ea18ec37b0639 0x10b459541fd83fa 0x1ade21790068c77) (w 0x64235ec1ff1bd5 0x184c5e041919d3a 0x1b9e5868e508c27 0x2a12374c42722b9))) (q (q (w 0x10bc51946ed844e 0x190630586408e1b 0x1dfa1c0c37b0701 0x13c4795470f8392) (w 0x1c7e34487408e33 0x140220ec41d0a45 0x7c455445018852 0xcb62bd832c8a47)) (q (w 0x281200fc6f1003d 0x10bc374475d8856 0x1ba677d8b7a885f 0x140231ec4ed0c79) (w 0x89c4394501885a 0xdf61be8fa08ee7 0x1dfe2a790030df1 0x1e1e1c483830015))))) (q (q (q (q (w 0x223c2848d1b17a5 0x282c2a48fd90c4a 0x1e264a889488c4b 0x4823d3c4a30be5) (w 0x111421940b5816a 0x1ee67df89e68f67 0x1f5650587111431 0xc9429880a90a59)) (q (w 0xdbc5b5812b0692 0x1ec43b7857501da 0x14b657d88370fd6 0x153a3f6c64d0c05) (w 0xfcc594481199fe 0x205e2b78e16902b 0x3ae241ace1708ad 0xec2436c3d1079a))) (q (q (w 0x39143cf84b10d22 0x180c322886d0e7e 0x2c4c36c8b2117fa 0x2ca42a48fa11fb2) (w 0x224e2b4906f10e7 0x3912459c8151ce9 0x10cc46ac73f0962 0x1b64326864b10da)) (q (w 0x18c4003824e91b3 0x1a44236828f0ee6 0xec421983f11556 0x1cfc722879f0962) (w 0x236436c85491b1a 0x2c3c30188730a66 0x3f647d08b291626 0x1f04200819e8d23)))) (q (q (q (w 0xe341a9854f0fd6 0xd8434883b310da 0x180c29988d91db2 0x41bc5898873161e) (w 0x36347ec85091126 0x20542a48fa106fa 0x41ba348cb290c0a 0x3f647d086911562)) (q (w 0x21ce1548b288d23 0x1762449cb7f117d 0x21b439f490b958e 0x10fe30d843e923f) (w 0x2ce21f80b30aa5 0xefc024801b0419 0x100463c8eeb0ff2 0x10fe3e08a7d0f62))) (q (q (w 0x3e4c18480010165 0x1d3c3e688330f42 0xc841e0821b0eae 0x1fe4200840504b2) (w 0x1ddc3d587b71dd6 0x2ce1b580f90ef2 0xf0430dc2590efd 0x2cc20084050ae6)) (q (w 0x1ddc3f588410f6e 0x331421f8c4515e6 0x1dfe07c836b02ba 0xc8414c82590789) (w 0x1edc20087cd880a 0x31145798c790eee 0x13c4057492f81f2 0x2a1c1628a071e86))))))))) (q (q (q (q (q (q (q (q (w 0x115a057c0e5080a 0x2b1431285d90e0a 0x1eec3df8afb147a 0x3e841be80af0f6e) (w 0x1cc43489ed0de2 0x205473a80f901ca 0x67c6c681d506d6 0xec41f886910c0a)) (q (w 0xf4c49781550b5e 0x1ad44d4877f115e 0x3e84391837d1fb2 0x7541b58b290732) (w 0x1a44302819f1b1a 0x27ac48188151cea 0x39d2312c71d132a 0x18943bfc81510e6))) (q (q (w 0x2b9c7d687f88c4b 0x1cc43080af0f6e 0x5541d883f101ca 0xdf4454892f07a6) (w 0x2ca41cc8fa10e46 0x1a44302819f06d6 0x36340ea88151cea 0x18944e4898d11ee)) (q (w 0x115a057c77f1352 0x131c26584ef0bc2 0x5643f08461086a 0x3e4039807f10c2) (w 0x1fac3bf89a911ee 0x18944c6843f0ffa 0x36340ea869106d6 0x2ca41cc8605033e)))) (q (q (q (w 0x55c7ec86b506fa 0x206440a8e75015e 0x186c20241599652 0x1ddc05987b70ae6) (w 0x31145798c790782 0x1fac42081590c4e 0x1dfc0578185087e 0x189447b898d1392)) (q (w 0x67c1b58e7501f2 0x2ca41cc869103aa 0x1ad46c688150c0a 0x3e84391837d1fb2) (w 0x19045438818815f 0x1b5c59486190842 0x1d5c36488330c06 0x1bec37c825d0d9e))) (q (q (w 0x3e8439186b5106e 0x2ce1be84051fb2 0x56607283f11651 0x1ad43a88347056a) (w 0xb2c0ac44219fb2 0x2b9c0da80ef0842 0xefc1e080b30eee 0x2ce1be8401080a)) (q (w 0x30e421fc2a91351 0x1b243018b290c37 0x6d437c80e10d9e 0x1edc3dd8777147a) (w 0xdc587837d0166 0x2ce7ec8d8d015e 0x2cc4f5871d1391 0x2ce6c6917303aa))))) (q (q (q (q (w 0x1e3454380010479 0xf043c086410ea2 0x182c233825d077e 0x1bdc1a48401080a) (w 0x1ddc51e87ab0f6e 0x60da8af30ef2 0xdf40da80e10c35 0xdc7ec8b29161e)) (q (w 0xd1a11ecd8d015e 0x1d443c08a871886 0x182c233825d0c82 0x437b80ef01ea) (w 0x10041e083bf080a 0x2a7407783088003 0x1e843c2825915e6 0x14a436b882d105e))) (q (q (w 0xefc1e080010c1e 0x1eac3db8401080a 0x8f43bc8777147a 0xdf47ec86b50c32) (w 0x36340ea8fa10e46 0x60598b290732 0x216a059c2371031 0x21741ca89a91dd2)) (q (w 0x1ebc3be8159010a 0x1d4450380b3153a 0x18d412e86370e9e 0xefc1e082c50c16) (w 0x20dc20084050dee 0x7541be86b50f6e 0x1b3c8388b290732 0x363400086030d92)))) (q (q (q (w 0x182c30f41599fb2 0xb2c03c84210c12 0xefc1e08819056a 0x2ca41cc8d8d03aa) (w 0x2147a689a8847b 0x18dc50383f101ca 0x1eec51e86f70c6a 0xdf4162823d0802)) (q (w 0x41c45948b0f1f0a 0x180c36486cf1f42 0x3f646c680af006e 0x10fc5b49118847b) (w 0x28f437b8637140e 0x289c11e84050f76 0x3bc07a815915ce 0x2c3c7c2837d01c2))) (q (q (w 0x41c40ea8b290de2 0x180c36486cf1f42 0x363405780370002 0x2cc57941599fb2) (w 0x754000907102b2 0x66c6837d1652 0x4481871d11ed 0x36341b581d48003)) (q (w 0x5661f98e748167 0x605980011165 0x8f6457871d1151 0x36c09781410ac1) (w 0x2edc06681a90356 0x4be10b805900a2 0x33468f8dc51975 0x88c151824f0e82)))))) (q (q (q (q (q (w 0xec4097800d051e 0x1b3437086031d36 0xdc5878f850d96 0xf4c1f88d8d015e) (w 0x4be5948fd91f42 0x1afc5db80cd0e7d 0x288c68f41418c06 0x7c48324259819a)) (q (w 0x9640d481ab01b6 0x16402881411a8a 0x146440081790762 0x3e141f880e5025e) (w 0x36340578037161e 0x3e8459483d31fb2 0x50604289a881b7 0x41940d5ca7b169d))) (q (q (w 0xfc407280851352 0x2bc01b8b0f1f0a 0x3e845948d8d1fb2 0x39d411e871d01b6) (w 0xd2206dc001102a 0x1ddc3d587b70f9a 0x237c0da8af30ef2 0x2c3c636428f81ce)) (q (w 0xa3c21d810b1fb2 0xe6406d88f71392 0x75440a8e751652 0x3e8439180b30002) (w 0x3634057803706fa 0x2ca440a8e75087e 0x6a40f88ffc856b 0x23e402c805104b2)))) (q (q (q (w 0x4bc07283b10a32 0x10ec15a83f115a6 0x36c47b89c9051e 0x39d41cc823d07a6) (w 0x440a8b2903aa 0x3e84391837d0166 0x36340578037161e 0x1b3c5cc40019fb2)) (q (w 0x4be1f3819e81b7 0x6000828f9652 0x180c594900510d9 0x3d8c2ea8dce856b) (w 0x155427c8585056a 0x180c46c8b211db2 0x41bc58986d91562 0x3e847c280011652))) (q (q (w 0x36340578037161e 0x6dc72440019fb2 0x391455580cd0962 0x2c3c7d086d91ec6) (w 0x3f646c680af006e 0x40aa83e70762 0x18845db42b59652 0x1cfc39e8603019a)) (q (w 0x2bc01b8fa10d92 0x40aa8fd91b1a 0x3aac41a43bf9652 0x180c35f8cbb0ad2) (w 0x3f6406685b50d9e 0x10fe2d58da68843 0x16487f8a230dcd 0x34c43738b4e8a53))))) (q (q (q (q (w 0x1b3428c85290426 0xdf406687330842 0x2bc01b8b0f1f42 0x2cc1d88fd91b1a) (w 0xf9c0cf82b520de 0xefc594800102aa 0x288c5b384c4856b 0x1d043108141077f)) (q (w 0xfcc0728e75056a 0x2c3c7d08f8507e2 0x5547ec80af006e 0xad66c68b290002) (w 0x15a46e686bf1975 0x2cc2e286f920e2 0x3f6436786d920de 0x36340ea80af006e))) (q (q (w 0x1eec51e87b714a2 0x67c77787bd167e 0x3947d08b290792 0x10861be82b50766) (w 0x11342638a7b1ff9 0x3e1421086c90c06 0x36340578037161e 0x273c00380e51fb2)) (q (w 0x8f41f98e7502ba 0x3e8459482b507a6 0x110462a44218002 0x1dcc5b484c7089a) (w 0x3c7c28421140e 0x36340578037161e 0xad41e883cd1fb2 0x1ae2210cb291f42)))) (q (q (q (w 0x1b3c39a886109fa 0xdf430186c900e6 0x2bc01b8b0f1f0a 0x8f40ae8d8d1fb2) (w 0x67c059800107a6 0x3e8459482b50792 0x8e611c8b288167 0xfcc73a84210281)) (q (w 0x152a0a0c0e51652 0x2a6421f86310c9e 0x3e1483880851352 0x3f640578037161e) (w 0x39d40ae908f1b1a 0xf4c11e814107e6 0x2ca41e683d10002 0x50615a80e51f42))) (q (q (w 0x17143018b1320dd 0x294459f81410c32 0x3f6477787b70f7a 0xecc6c681d506fa) (w 0x273c07283c9033e 0x8f41f98e7502ba 0x3e8459482b507a6 0x2cdc31841418002)) (q (w 0x2cc2268b690c92 0x1dcc11c906f1352 0x5748478141140e 0x2c3c7c283f31cea) (w 0x3f646c680af006e 0x8f41e683d10002 0x3e8459482b507a6 0x659483f101ca))))))) (q (q (q (q (q (q (w 0x3c52059c1fb0bed 0x3b145974141848a 0x232446d88d711a6 0xad60ad90ba8473) (w 0x25921bec4a30921 0x21482b44218a66 0x124648286ca887f 0x15c484c85bb110d)) (q (w 0x14a62a485ed0bd6 0x22222a5d0f912b9 0x1f8a2ddd09121ba 0x416c35545c58d2a) (w 0x37c4340851d0d5e 0x221c073893e8c13 0x5f402781ac8c17 0x402c316460f8306))) (q (q (w 0x36c0cf461b8c92 0x26840b8895681b7 0xc5c3664171918e 0xc7c10646218a32) (w 0x308c156890c8c4b 0xb42313cb131ec6 0x24b2318c1bb0352 0x193e4f089e5145a)) (q (w 0x236a26bc4d71309 0x23cc49a46919126 0x26041b58a108daf 0x3af446d46f19296) (w 0xb7c58f473591a6 0x18263048cfc85bf 0x261443f825f1301 0x97e4bb897112fa)))) (q (q (q (w 0x235c427836f1c69 0x234c45f88db10ea 0xab46114751919a 0xdac60e47739ec6) (w 0x235c16c884e8f1b 0x40488547a19186 0x200652791748f9b 0x220c4d7909321e1)) (q (w 0x279a416c9a71356 0x322417c9c70e26 0x382c5aa48338202 0x361a41ac8e1046e) (w 0x183c0d348698dc2 0x183e21c854c834f 0x2bd473c825b1789 0x18dc317907090e7))) (q (q (w 0xd1c37d82310c6a 0x29cc3dd8ae7147a 0x2fe483781bb0802 0x16142aa85870bf2) (w 0x324425683b30ad2 0x2a2c39d873f033e 0x75400083011732 0x41c2317cfa1140e)) (q (w 0x224e11882371b92 0x20dc53980db16d5 0xc4c0ea836f1f42 0x36e594803f0002) (w 0xc4c36188730c5d 0xfc59480011f42 0xd2407381588c5f 0xc040dd80db15ce))))) (q (q (q (q (w 0x161c21d836f0ad2 0xfc000831303aa 0x3aac2c2906f1652 0x448c61240db9f42) (w 0x1b3c0cf83b307a6 0x12b439d8cdf0e82 0x2f1406d85f91c9a 0x15f42b48fa11d56)) (q (w 0x7542c3843b06de 0x2ca401f80010626 0x2b7206dc58520de 0xfc06685c91662) (w 0x2e0a0acc0cf1f42 0xecc2b0836b01c2 0x1d04361819f20de 0xc0439d8cdf1846))) (q (q (w 0x17dc0dd831303aa 0xfc594800102b2 0x21ce06780db1f42 0x10cc36f83a30e7d) (w 0x17cc2ae846b115f 0x144c362862e9167 0x17cc43984ad1166 0x47d080db02b2)) (q (w 0x36e067803f1652 0x56611b816516a9 0x10043db8ae7068e 0x9ac072906f06d6) (w 0x67c1d9865707e2 0x1cfc67a8a8b1a56 0x1b0c36284331732 0x7547d083010a26)))) (q (q (q (w 0x2ca401f80010626 0x59606d8457019e 0x10ec68e82a91ce9 0x754573883716be) (w 0x1b3c22089a90626 0x41bc22386030d8e 0x3e842ae846f1642 0x115c01f8b290002)) (q (w 0xdac097426b81b6 0xfc000831303aa 0x9ac1a4462f9652 0x11bc590906f0c5e) (w 0x38418981d50602 0x3e840b2855d0ac2 0x22bc01f8b290002 0xfc59480011f42))) (q (q (w 0xe8c0004165819e 0x2cbc838426b9652 0x224c1a687ad14d6 0xc0464683f101ca) (w 0x1584070831303aa 0x2ca4000855d086a 0x3254097462f807e 0x19ec59487ad167e)) (q (w 0x2e2a097cfa10e82 0xd241b7843b1a3a 0x2b6407289a9025e 0x281c070862f07e2) (w 0x129c25686890ac2 0x1d0483786c30d82 0x109c1358f630e7e 0x7547d0830102ca)))))) (q (q (q (q (q (w 0x2ca401f80010626 0x32ea097c0db08ae 0x17aa0b2c6030d8a 0x384265834d14c6) (w 0x10cc2208de1098e 0x33c18981d50602 0x3340b28d430b6a 0x115c1f3867d025e)) (q (w 0x2ca40008fa101b6 0x12ac5a0426b807e 0x4bc01f80cd04d6 0x9ac449881884d7) (w 0x75409780cd02ca 0x2ca401f80010626 0x224c58d8602825f 0xe8c1f88e8b01ca))) (q (q (w 0x418981d51f42 0x4bc0678b29007e 0x9ae3bf89a882cb 0x5640ea416582ca) (w 0x2ca401f80010626 0x41bc2c6843a82b3 0x19f42d9836b06d2 0xc4c0ea8301033e)) (q (w 0x115c594803f0002 0x18be0b2812f01b6 0x2a741b58ae714e5 0x195c7b1906e8caf) (w 0xc4c0ea83011f42 0xc4e594803f0002 0x2b646e786d918a9 0xc4c29d8c5b1a3e)))) (q (q (q (w 0x18bc503826b1d26 0xe8c1f88e8b01ca 0x5940978569019e 0x115c1f3867d033e) (w 0x2ca40008fa101b6 0x185433c40cf807e 0x7c402241658ce2 0x17ca022c09f013a)) (q (w 0x2a5204fc6130b06 0x356433a426b87ee 0x101416281908627 0x7845fb87fd0f82) (w 0x18cc87690cb1f2a 0xd84687859b0b12 0x3b641bd81611642 0x10ac21385b5007e))) (q (q (w 0x246230acad10ca2 0x3612317c53b14ce 0x2dd2319c0cd0c22 0x64415286331372) (w 0x12e418e86d91a32 0x2b4430a80cd1652 0xd3c5584633807e 0x19d45788409001a)) (q (w 0xc743c586e90972 0x1b6468c867f1df6 0xa340068d6a8cf3 0x19d419882bd0d96) (w 0x184468f8c5b178e 0x14ec0c88fd7054a 0x2ca433f8d190cf2 0x2b4436c837b0c2a))))) (q (q (q (q (w 0x258230ac633007e 0x4332319c9cb0e42 0x17a40dd81d90146 0x12cc30f880d158a) (w 0x766219863504e6 0x15a429d8a671db2 0x17f411b84970716 0x39475c8bd921ca)) (q (w 0xf5c7ba86771cf6 0x18542da83e907d6 0x22a456e89c71652 0xfc36c86331a3e) (w 0x196c7c88f748967 0xf8a33cc225014a 0x19e43198d1f0966 0x12ce01f86151652))) (q (q (w 0x2c545ec8c5b1689 0x185439084b31556 0xfc36c86331652 0x354c2f444b38e72) (w 0x196c0ed85691db2 0x35ec58a910917b2 0xfc36c82231556 0x8dc0ec465b9652)) (q (w 0x15a453390e50bfa 0x39476c8cbd1d82 0x2ff47ba86771cf6 0x38241f483eb0716) (w 0x22844ae865b07c6 0xecc39c86790966 0x347c59486150b6a 0xfc36c863315ba)))) (q (q (q (w 0x14d4610843083b3 0x2b740ec8dcf0a76 0x185459486331a3e 0x3ae20ecc03f0db2) (w 0x12ce3478ab1065e 0x3b430e8b270aa5 0x33485a8f490872 0x422c2fe86691822)) (q (w 0xde41c386771cf6 0x192c87286350c2a 0x1a1c259850903b2 0x2ff43e1803f1652) (w 0x2f2c590878b06f3 0x1b645948d7f0d0e 0x7642158427007e 0x1f0a259c03f1c8a))) (q (q (w 0x10ac2cd8fd3071a 0x3e3c1bc8b208c2b 0x1a1c36c81d90856 0xfc72284b31652) (w 0x6540c5910886f3 0x3e9407283f907d6 0x15443f587e714d6 0x39ec85a80ed0872)) (q (w 0x19a43358ecb0982 0x16247a48acf0bfa 0xde42b4847308da 0x1a1c87286152116) (w 0x3e3c59483611092 0x1b6472284b30ba2 0x7642158429007e 0x3b47078bf08317)))))))) (q (q (w 0x422c73d91090146 0x9a41f181990342 0x1b643e1837f0716 0x3e2c1b083b3007e) (w 0xf842eb41998e72 0x162423d8f490332 0x15a42cd84730b2a 0x7642158429084e)) (w 0x1998316 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,1035928528602734689),(26,7674750846158937096327),(27,14362787926),(31,242),(34,62871485216827957417484428),(35,1085492868750631110),(73,66498631664601462463430801),(75,130568453148416927244681254),(79,614091105974079552172769075408),(82,136904768463029),(83,708186330525489717430808944659),(85,62871263855890825760309384),(87,15704932439),(89,1013430876934512797),(90,7896026205551422775430),(91,8117414157133615882380),(102,133605495595214),(103,1917143),(109,15705317591),(113,113647623771502378138214455),(114,1425454),(117,1040450275608092807),(130,76473228853040000707387482),(134,8486466157489234174016),(138,62266173684730159453765679),(141,963870386419859607),(143,9335146994218279608473),(146,8966185102140568354862),(148,564567458592767445992035500180),(151,15705243863),(155,711654512695713825),(156,15200626059232449781792),(160,626471715551038917278556414121),(172,128658295873575),(173,85765866643483),(175,864778000343957537),(176,9335174031211086225629),(177,7600743172038122463310),(178,1058470170803470504),(179,711654509138894875),(184,927843788423544859),(185,9187577554025263595719),(186,15033172027),(189,8486497688185728516296),(190,102265185861787),(191,1026944424327389391),(196,279800745413397015364444094489),(197,1139547609754992826),(200,132505983983792),(201,34154552728566677006180377),(202,1008911880251703329),(204,9335174019114847387833),(207,15705047104),(211,544750443661998666759114227858),(213,8412683688093565460615),(219,626472924403031012219519860928),(223,864778000343892001),(232,711654513233231905),(234,15704965174),(236,1139547609755091130),(239,1008911879848984609),(245,7896075758342134489233),(247,7674696811761380884625),(251,869295894763380881),(254,869298093518168209),(262,282270278373146871828672757766),(264,91819019944070),(265,94018043199622),(266,98416089710726),(267,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(278,76473745654660274002067614),(279,194621209395299),(282,118071179614531193319503968690908673177191760875039581545097805846),(284,7261716728910819203424703360581662),(285,8560329705972183711912),(286,15704752156),(287,12987016787981637378080),(288,1058472916629209118),(295,819750800968704134),(296,1035923583082487942),(297,1085481322133446801),(298,1035927981531652230),(300,76473524235187343647654045),(301,1139544862318362829),(303,41210936217157393979016444960349552672),(309,1008911881929359393),(316,5608458770086332391440),(317,10994736881380184383498),(318,9335174029561348718773),(319,5030631863957386563715866889134251),(322,972895730301067431),(326,837765199746654346),(327,1916992),(328,596758433233301089616807780384),(333,927847088905240640),(340,12550004767),(341,75264598474127207284015278),(343,1616822506151526422),(344,9335137998015148032176),(346,837755294678491163),(347,133051108532248),(351,72846304000435343800713398),(360,1008911880251736097),(362,11806208971389213605905),(367,7600927850414539522192),(368,70125667467947568205463687),(370,138554706690072),(382,1080969475564880016),(383,8302007727800959885463),(388,11289920815357093109778),(390,1445780281935847462),(393,71335294236808805858263178),(396,837769598330101906),(397,9335047902378402201633),(398,1139547611097399374),(401,9187505493130878361745),(403,103371053648268698405306390),(404,29319845686869884500394006),(406,164715609380834053906844411840907626881046),(414,121508719665298),(415,9335079445721024553113),(423,102266997989522),(425,963870386419859479),(445,139104932995265),(446,128656887890123),(448,76473745654670720771915854),(450,9335079445721628532881),(457,1116998273120780440),(458,11806208971939372072977),(459,1116998273120706712),(467,72845344589573134576918664),(471,9187577560622870315190),(478,9187577560622870315189),(479,1067478470241149130),(481,11806479192865420607517),(482,2515266397298923014271456770277404),(498,11437274089914821189654),(515,9335137998015013953709),(516,1026942225236975816),(520,68916926151810173283926151),(521,1085492319867273425),(526,2028471242300489109506482273075206),(528,75264524628592021319811256),(529,1139543212648243401),(530,14942313105852063088706),(535,1117025214175879373),(536,9335174029561080512725),(541,15704719384),(542,8855446079355061403737),(543,67707446821755595146928159),(549,75264192600716640590979254),(555,15705309280),(557,1860102650487037974),(560,846853145309220564801958363154),(568,8892398125847945208020),(577,1085496717980852429),(578,76473708761182573486997692),(579,827043686533867342118183862342),(584,9003105598140916899991),(587,76473745663680668939722921),(588,13245271208861257801798),(592,124523344331401877609070604),(602,554663635604321152065554440225),(603,1031447472856350753),(605,1053956125950001287),(609,710614156725252678529719926816),(614,2398324453952576544793),(615,601709892044926880138495885490),(616,4464634531228745654297),(619,9150593972440189042721),(623,2028478670243140771177216585777168),(635,8855486617253091852491),(636,1121521666105204940),(638,1085492868750647441),(640,8855410050012112601245),(641,8265082710607321956496),(645,118211593429015),(646,12618090910408166268950),(648,75264524660125465115746509),(650,68917073721254765286047891),(654,1062978719844016334),(656,927847086018789407),(657,626470506071744879957868945548),(659,12617969311017995788313),(660,106394769969700992501547040),(661,12618009843414642122777),(662,6957173539756478022558477596229657),(663,16617236399593237087901235419493253126),(670,76473450461725696653500592),(674,13893214406),(677,8265006138415116664865),(687,7969961829224621981831),(693,1139543211977072800),(703,1121523315976560841),(711,8966158069548157690003),(712,7600770210677578539041),(713,299616552525263421529146122272),(715,1026937277166174353),(720,1117015867454570648),(722,62476231120297846563851675032787419202),(723,74961665925842512922214550),(725,8523422702080295076047),(729,279794095989347741577211330592),(733,8264852999535111446559),(735,9150422813659485626426),(736,16107626608),(738,76171182131347189663367340),(739,1135030814645682332),(741,75264044999739703767072925),(748,12987052816778924843040),(749,36574175493945280184918033),(750,1544765462204956694),(752,12987052816778589241376),(753,1085492869622636697),(767,16242262243),(769,15705358563),(770,1917121),(771,136355885326525),(772,76473450479740095229968564),(773,819738701105192983),(774,8264961087019841667105),(775,12618036865563303231567),(777,9150670557827942711496),(781,1085497268072366249),(784,1094498968694907027),(786,282270278373169389826809610246),(787,626472924476817994562544238760),(788,130305752514731),(789,9150666051479267909830),(791,8892375604000712237256),(792,554663635604325655665584472097),(793,1876154),(796,9187573052624927908041),(797,9335147007963584798933),(798,8892389117548709028049),(799,7084234306634415071249),(800,277330306866150144393750085666),(801,13282196222757367775272),(807,7626800101776549316084055187292256),(811,5131994359914411147643331310567456),(812,1117024664621465768),(814,623996742093032377856596467912),(815,1117024664621220008),(817,571983915489858026226276548746),(818,8892357587952868188320),(819,8634085138376321359905),(827,9335174031210683580598),(828,626472924476872042704532906165),(838,1085496718383653069),(839,1139547611231699154),(840,9150449851754554531870),(841,9298244509318241558704),(842,1135039063399170220),(844,12987016787981905428497),(851,8265136759850902552728),(857,86445058993852977741291542),(859,1139544861915750605),(860,596758433233301089616807788576),(861,7626953570371634206016490371997718),(862,1026944423991386257),(872,309521584070535900715876286496),(873,13872496542212319518776),(875,9150449853955188408377),(881,9150548930945954291766),(883,1139540462124204220),(885,9335169527061367193780),(886,76473450479738445022986409),(887,1135043461982617780),(888,9150666030035837517881),(889,68915413320603656676008073),(895,931005871429744064899861381174),(896,123708548259985),(897,131957033476281),(898,1139536065151049873),(902,76473708761182573151494313),(903,436899197472727065),(907,15033909344),(908,1085497266461548689),(911,1139543211641512124),(915,127007486189713),(918,37783396393906147640672288),(919,7627097172625338603273428251639856),(920,8357145076113027251948350610014240),(922,931005871429635980159749652510),(923,76473450479740094089068732),(929,9335137998014946812064),(931,14351864145614343323654),(932,1058472370632253579),(933,14499438098204019736582),(934,14647012050793696149510),(935,14315123789751604543522),(936,5030631862445970836599073125040158),(937,1020135437826175646525613670425),(938,15089733908562725388294),(939,15089887040847405711394),(940,279805884750272098667825020966),(941,279807093454649707523289243680),(942,118210990121095),(943,3547439),(947,3318037),(949,3449113),(950,3514649),(951,3547417),(952,188030850195478),(953,1139547611231649965),(954,76473081513331774044373199),(955,3383583),(958,3514655),(960,14499591230488700059682),(961,12549611537),(962,14794739135668052885538),(963,8412584594056007590023),(964,138554170064950),(965,1139547611231617208),(966,96718677800160054364004384),(967,7932964730244871307328),(968,3186987),(971,19647258394225192691089440),(973,3481903),(975,121510397894811),(976,8855301933380122583070),(978,76473524271219989628461263),(979,1013430876934611147),(980,9335079445721024831641),(981,3449143),(984,3547447),(985,8412670174545703395463),(986,711649014735487006),(988,138554170409056),(992,3547457),(993,76473745663674068514472104),(994,2515308503280075497716417898545186),(995,465523393786755840861655188370248951742470),(996,114363102470279),(997,15052993570294320398402),(998,64986551913254707258335368),(999,1035908187906162790),(1000,9298023790048297885727),(1002,138555110015096),(1003,1121530461929537689),(1005,8966180598543021744334),(1006,3514703),(1007,1026944424662892697),(1009,1062978719843991756),(1010,3449175),(1012,3514711),(1014,1121524965713928361),(1015,8560329705974532849870),(1016,1080944184179867760),(1020,11437373169657520209951),(1021,702641815480746012),(1023,74960116241692341310070841),(1024,564565645203929936007949082760),(1027,1040450275608019079),(1028,36574286156377732552261664),(1029,31435871654542306642878486),(1032,42041297796418856933272514776873041942),(1034,1917087),(1035,36574286124867380379582496),(1036,1531950),(1037,1121521666105114777),(1038,34155991763778153507848224),(1039,11843318655411645177888),(1042,129206576603275),(1043,614091710584585833374241325254),(1046,41210936217151951820151936521968410656),(1047,16913268832),(1048,1819518576525467666),(1049,64987511238522682488291475),(1050,1135033562148757543),(1052,4103505916690493054526937070523963172245274690),(1053,1117024664621293736),(1057,1094498417932353582),(1058,1139540462862295211),(1059,1013428677374484683),(1064,7464483870335431241857682461565031),(1065,12281176081),(1070,64639512227615910957281337215088304154),(1071,1026942225639669967),(1076,1139544311152943261),(1078,1139535512979595432),(1083,684627416971264024),(1084,34155991763780352463994912),(1090,19647258430245742634549270),(1101,9335137998014275797193),(1102,9335174022963675136160),(1106,7600761162795520892959),(1107,864778000343449633),(1112,8855446047466539458593),(1117,571996610281023758743960379530),(1118,1117015863091470423),(1127,1117015867252736089),(1130,9335174031760976093372),(1135,2398346975798534291481),(1136,16913317990),(1138,819735405792378934),(1140,837749804301860922),(1142,1400667868462891030),(1144,927840490828922958),(1146,1080966172666748955),(1148,80273610948698),(1150,1008886590141939808),(1151,7822338331537795268742),(1152,36572404367797585294180384),(1156,1117015867454570701),(1157,11843354684208932642848),(1158,1026919683100868776),(1160,1139544312226742453),(1161,1135006073687965820),(1162,7711662360801439039519),(1163,972895730905047175),(1166,9150512907648506642489),(1167,9335151504415446753448),(1168,113262650408991),(1169,8966090515553747280019),(1170,12618117929806504124441),(1171,1612416774937829414),(1172,10552240204141474078742),(1173,871613158451873708387380494358),(1177,8523368657784717525126),(1196,8265105217604838694970),(1202,75264524628593670587252920),(1204,9335169526511208628397),(1217,65289410557456870878118033),(1231,11142342363015744405542),(1234,1085497266461343889),(1236,15705161806),(1238,1139543212648169641),(1241,309519768837001462063827255318),(1242,9335115480016877224109),(1243,1058470171138973835),(1245,923349534779777160),(1249,29319698144469983294652438),(1263,8634085138376321482785),(1268,8265069192108703334433),(1278,8855486620552029077654),(1283,16108044400),(1286,16913350842),(1289,16913399920),(1293,1080969473349263407),(1294,1044962121035997319),(1295,1139534414742790297),(1299,3383655),(1300,19647221536757595215470614),(1302,9150621011627119288416),(1303,9150621011629736509529),(1304,69518842983037269615321177),(1306,9150666047626010296409),(1308,129206509478033),(1310,3449209),(1311,1445722007819452472),(1314,3088753),(1316,9150593986187708997784),(1317,1094503917638443206),(1319,1026940026482163865),(1320,3383599),(1323,36574286124865180886564896),(1324,12986944725439260139551),(1325,708176662587380121594640662619),(1326,29319698112917294823981078),(1327,3088695),(1330,36573843430029008950460454),(1331,125359158403281),(1334,8486322008206566809616),(1337,1020139065046356348182167224352),(1338,1026940026280861894),(1340,2150183023526277184971203076702218),(1341,1026937277300465809),(1342,3547423),(1343,36574286156395326617550880),(1344,65289927304997659861041304),(1345,11142297321521979711530),(1347,11806425149669892284448),(1348,1080949679992873053),(1351,8412670174545569169553),(1352,8412683683694915035271),(1353,1523819),(1354,1008911880251637793),(1355,1094477525801844870),(1357,123708951281809),(1358,11437526296992653131814),(1360,118211527385238),(1361,3023207),(1362,34156139369264188121284678),(1363,9335137963375833579550),(1365,139104596893867),(1366,1139543212648366288),(1367,1121523864993988761),(1368,1139547611231568050),(1369,851266649557827642),(1370,132506252337354),(1371,1013424278857834649),(1372,1085491219751624864),(1374,1135039612953682121),(1376,7969714099905478328377),(1377,6752269527285920596103),(1378,3514721),(1379,2892097),(1380,1445708812874547232),(1381,14362001441),(1382,9335137994166656237728),(1383,1099011914909532372),(1384,2064570),(1386,1134987379708313724),(1387,9335079445721628926112),(1388,1040449725382910154),(1389,9335079445721024561305),(1390,1139536065151606984),(1391,29319845722916825407553568),(1393,133605495578802),(1394,1396217593001721878),(1395,3383607),(1396,36574286156372784414244886),(1397,1445722008624758840),(1399,19647073926779507122053142),(1400,121509860958346),(1401,16926990787607296603275286),(1402,16980418780),(1403,284753715345052498618726211606),(1404,26599578080260235488083990),(1405,3383639),(1406,3088727),(1407,2547999),(1408,9150593984536427307062),(1409,2892119),(1410,1914087023150120998),(1411,9150593972441799458873),(1412,68008792688825782694953014),(1413,14315123807345938333762),(1414,16980418748),(1415,16309330098),(1417,1139547611231699122),(1418,1094504467595583658),(1419,37887237359087562859652910133361606792),(1420,29319698112943136233275424),(1421,127008023118031),(1422,118211460325577),(1423,113261375897744),(1424,1139547611231748312),(1425,1139543210634641553),(1426,1085494517078286505),(1427,2941271),(1428,1917114),(1431,13208413754460270542886),(1433,13577312604388730609711),(1434,118211795427475),(1436,9150670557827942449320),(1437,16711983288),(1439,3481969),(1441,1026944424327373002),(1443,1135039063399211180),(1444,1121523315305160857),(1445,127007553347719),(1446,6494024117452704669832),(1447,118211460325511),(1448,1116998273120780461),(1449,1035877396009836583),(1450,1035927975893524519),(1451,65289669010057027776749704),(1452,37887480728195765903539943364824760456),(1453,8892357580805170086086),(1454,1693488165703065656),(1455,13872496542762679066649),(1456,114363102060679),(1457,36573843362457421347078166),(1458,1116976274834137143),(1460,1085492868750647503),(1462,13208332681418425950255),(1463,139104060145781),(1464,96718529974000387191210001),(1465,13872496541113814548536),(1466,1139543212648317098),(1467,132506923425997),(1468,299615645646426766220542205984),(1470,1139544862318485724),(1472,279794095952431733781381193750),(1473,19647258430258388293386262),(1475,1008893187614048303),(1476,139104060407989),(1478,7121204408759574691976),(1479,132505044328583),(1480,911200341589544643311241584688),(1481,1085497268072218825),(1483,1085491220020134095),(1486,1080959577744744497),(1487,8855301948225745174700),(1489,3023191),(1490,1116998270905163831),(1491,127007553347785),(1492,127008694198473),(1493,65289853522512868277403784),(1494,972895730905194646),(1495,1013428127551529110),(1496,68917073721254765286482070),(1497,7674777890847049482379),(1498,3449191),(1501,8412710711340798976150),(1502,1049462423001170121),(1503,7084369463005371957271),(1506,1026944424662982860),(1508,968389382498336903),(1509,1121521666642092236),(1511,1697914241036337190),(1514,114363102093451),(1515,9335079445719749492893),(1516,9187577558973267247304),(1517,74961702814824861489430680),(1518,151046518514938761147261861910),(1519,972895731106570441),(1520,7261706826296608980219839304622159),(1521,58337054090517623562469515),(1522,1085492869623087313),(1524,1042418959786412277015595376678),(1525,123709555318944),(1526,123709823721632),(1527,139104060383445),(1529,1657439569421598768),(1530,133605831188693),(1532,1116998272919207993),(1533,9187564043225576104141),(1534,136905573990569),(1535,118211594494102),(1537,819734300642893855),(1538,819750799357165599),(1539,626472622208501129055070486728),(1540,113262180294687),(1541,1085496717645291693),(1542,1013428676904624273),(1545,1302574),(1546,29319808829440772280672285),(1547,3579078226246335963158),(1548,76473229087281614337671356),(1549,1013430876196315281),(1551,1139534415279661201),(1552,1099011915513651410),(1553,1139547611231781084),(1554,36574286084320138514333728),(1555,8855450584058294812829),(1557,1085497268139204777),(1559,1544788004408262688),(1560,29319698144468883111936022),(1562,4381461043096104420541146531512456),(1563,131953878524016),(1565,900821639964467334),(1566,1139539913509298381),(1567,1099011914909311159),(1570,26296202859679909463449626),(1571,1013428126947156118),(1572,7674534665130150518817),(1573,7084346956007787978896),(1574,819750794995089425),(1575,12987070831177367224352),(1576,13577312604388730871887),(1577,26599578080272879938953242),(1578,626472622171585122908642083016),(1579,1085494518957400233),(1581,1026942225639629000),(1582,1094503917571096746),(1583,1139544311555645621),(1585,1139544312227045589),(1586,55616491349509745386070151),(1587,1026940026213753030),(1588,720663362091008139),(1589,1139543211641249949),(1590,1026938926433222791),(1592,123709823844433),(1594,74961702814824861019668632),(1595,65288746528717261354746001),(1596,10551929453568162258970),(1597,34156139261156903793066016),(1598,927841582420713503),(1599,6494033124652764766344),(1600,1585381974309830688),(1601,132506252337350),(1602,1013428127618302105),(1605,118761685926023),(1606,8486475169637500305608),(1608,130307229155533),(1609,1121528812326690992),(1611,1121520017039089872),(1612,132506990280809),(1613,9335151509363786260680),(1614,129206576603341),(1615,9298167906338033598497),(1616,2515308503280075497729613917339700),(1617,13208413754460270772294),(1618,1121523315976634537),(1619,9187577560622870356153),(1620,1040455771153162409),(1621,4564077006535383658608659358941318),(1622,1121529913046130869),(1623,927847086958313519),(1626,851278747542053002),(1627,73450914556265487358607560),(1628,1085491218744606873),(1629,1040450275608510671),(1633,1085491219281461295),(1635,133605831123122),(1636,123615100291544634567647238),(1637,626472924366164552817562976456),(1638,7084401006900166336668),(1639,8966158070098450620623),(1640,14564352151),(1641,123708816728209),(1642,299615645461891771489036132384),(1643,596758433233301074223644999712),(1645,1044962122311327951),(1646,102265051635847),(1648,57126209611323005865492512),(1649,1094498968695120058),(1650,26599578134303431016529945),(1651,1950094376806318112),(1654,1139544862318100653),(1655,851282596369686674),(1658,1139544860908806301),(1659,76171292834334579537576138),(1660,12618009843415447429145),(1661,122407096840666035289055259),(1662,9335137998015013961932),(1664,34155991687204313848217632),(1665,1139543212648267957),(1666,1026944424931295389),(1668,1062978719844114637),(1670,29319845722916825407553565),(1671,9335137998015148269772),(1673,76473450479738993235148974),(1674,1013430876330262673),(1675,1026940026482221263),(1676,1139544862318485692),(1678,972895731106177177),(1679,1139536064882999453),(1680,1121528812326559913),(1681,9335169527061367455961),(1684,9187505488733570433170),(1686,5050921703014810272329389951074478),(1687,1040450275608436886),(1691,132506990485680),(1692,119310904795334),(1694,1085495067505336465),(1695,623996742166823858302160109778),(1696,1094504467595583690),(1697,1139544311555875029),(1698,1139544311555596466),(1699,1139544311555612853),(1700,68915893012521213693763723),(1703,39881383643388025501506792008601681967),(1704,133605831155925),(1706,623996742166823858300951838766),(1707,1058460275534569670),(1709,8670996651920655474888),(1710,127008761258150),(1711,1094503917571219669),(1713,96723215973969593341706272),(1714,1135043461982617789),(1715,76473561092630749182853276),(1716,281379259157627926092768140398049644469248166937772060),(1717,119311374639250),(1718,10551785325185745502233),(1719,1121529911972421813),(1720,8670987639222433071242),(1721,9150670557278186635437),(1725,1139544861915488429),(1726,100059853537310),(1727,123160135016604),(1728,112736502093620529255030818),(1729,12654903332112488210463),(1732,127008023109713),(1733,1044962122311000233),(1734,1917111),(1735,1589806406348177440),(1736,1121529913046376658),(1741,1121529913046163637),(1742,1139543210836074669),(1744,1008893188419747873),(1746,968388282987135111),(1747,972895730300936330),(1748,571996609764109550677863374870),(1749,9335169526511208620205),(1750,67707778714526292569571424),(1751,98416425255046),(1752,963853886832238615),(1753,8966135548799832473746),(1754,73450730012249808406995078),(1755,968361341193633882),(1756,8523413684433464967302),(1758,968391031765778567),(1759,8892267485169968095368),(1760,11806425149670160793647),(1761,76171182131344440615600298),(1762,1040450824827379878),(1763,968361341193633816),(1764,1040455773166624934),(1765,1612398074918617126),(1766,69823804979453883109982342),(1767,9335151502765642449052),(1768,8855274904080005603375),(1769,1499200),(1770,1008905284121591904),(1771,11031603344631304355874),(1772,279794095952418218034696757270),(1773,11437499272096421175334),(1774,128107534688406),(1776,118211393167510),(1777,963870386017198219),(1778,8486511180284925698087),(1780,8412728726288862544029),(1782,1049465171377447046),(1783,1035947225669755014),(1784,129207784546474),(1785,927843788424085562),(1786,138551350526011),(1787,86871082917935),(1788,113260302041135),(1791,12617969311018801094687),(1793,62871706577752443885592712),(1795,1085496717980573866),(1796,837768498281513018),(1797,138550679658550),(1798,16912924726),(1801,864790096045736000),(1802,9298276039463032791218),(1803,36574286124867380446691360),(1804,1040455773166362759),(1805,73450914551752541345202310),(1806,1094503917571063974),(1807,864793393640513569),(1808,1094503917638443174),(1810,121510397894802),(1811,65289410570967669760229511),(1812,1139539913509134509),(1813,1139539913509036205),(1814,113259362074671),(1816,1116976276981891161),(1817,8892375604000980631728),(1818,36574175471427282584936465),(1820,1085496716705276043),(1821,1139543212648366256),(1824,684626313499500568),(1825,9298172441827256565916),(1826,1139547611231781052),(1827,53199082463666751790989448),(1829,65289927304997658451706002),(1830,1026944424327389329),(1834,12987016787981905813536),(1835,16912728094),(1836,1013431425616298014),(1837,1094498969366208720),(1839,13577348635934797389872),(1840,111225640025577860217970735),(1841,8892141388778314014750),(1845,869298093518282912),(1848,12483543070),(1850,15704768542),(1851,1026940026213728456),(1852,8892357587952868196564),(1853,12483739702),(1854,1581110),(1855,1094503917571219657),(1856,68917073743778261719703712),(1857,8412728725739174199456),(1858,65288783476248604570755208),(1859,7896161342680993431751),(1860,72544293924475519219761333),(1861,1139536064614637756),(1863,9298276039463032750258),(1864,1008925627905581208),(1865,14564319433),(1866,108202698242195238399959087),(1867,114912791191690),(1869,1022419930287661190),(1870,16175112368),(1871,7084252339176946802713),(1872,9150666051479267508390),(1873,9298276032309361516649),(1874,8707921672960638042284),(1875,73450951463264431780536494),(1878,9298240006262598221958),(1884,124806650757288),(1885,1026919682631073959),(1886,13872496542763753201720),(1889,13208413754460270772262),(1890,8486430102296889712670),(1891,4464580488031405129753),(1896,1026919682631098536),(1897,8486430115490425069607),(1899,102264380407942),(1900,1139547611231748280),(1901,544755279439118145865691332752),(1904,1008893188151312417),(1905,837756401773658159),(1906,86871083008047),(1907,9150620988537844391975),(1909,11437373169657520111647),(1910,1008919576832639023),(1911,11806425149670160719904),(1913,11437247068317056942099),(1914,9298240006266356580493),(1915,968367938397724810),(1917,16711983320),(1921,9150688561780017922200),(1925,747805852612901954708832616486),(1927,123617129618052973334986786),(1930,76473598089726430331855014),(1931,4706091024657320857554778139656337),(1932,864776900026572833),(1933,12987485162342346924063),(1934,1067482319538487503),(1936,8597119597583875178641),(1942,1139539912234213546),(1943,1085496716705767594),(1945,1013428677307007121),(1946,1026944420635943057),(1948,1031429878388105249),(1949,1094498968627724434),(1950,117570471175457090184601610),(1951,8412728726838752960665),(1955,14362001467),(1956,14362820694),(1957,68917073743773863135936665),(1959,1022632166377712273343293677590),(1960,7674750854956036858001),(1961,8412728728488490205391),(1964,139102986346675),(1966,1139543212648267893),(1968,1026944424863801489),(1969,1139547611231649980),(1972,1085495067438227601),(1973,614088082958482176057200468120),(1974,1121529912375025817),(1975,9187505493131415257245),(1978,9335174031210683621558),(1981,14942159963120948469778),(1982,8597223194671103729866),(1983,1139544311153205436),(1984,1139543212648169648),(1986,1139544310817661106),(1987,1085495068646301872),(1988,129206173704365),(1989,139104060121269),(1992,9335147005214604058805),(1993,931043344219167655751412285492),(1996,8892344074404938104879),(1999,65288746582760457151651976),(2000,2064618),(2001,16913006656),(2002,108202661326189092844003375),(2003,1135043453593067613),(2005,1085494517682217105),(2008,9187573052623585460403),(2011,1080950781652107311),(2012,1134986279256449055),(2013,1049431081818857606),(2016,1117005965338992671),(2017,26296534923593984359268377),(2018,75264635291046463315312792),(2019,1121528812259319953),(2021,927841589400092719),(2022,76473524262212790373720271),(2023,1085496717980688557),(2026,864770297587687455),(2028,1982698),(2029,71335294353922738880110792),(2035,9150404794861318774800),(2036,792356585258722879859044245536),(2039,279807093454708262015361998880),(2040,1134986277444886544),(2041,1080949679992332315),(2043,71335294236807155986841738),(2046,79170877382687),(2048,927843788423381039),(2055,963870381855465495),(2056,11843201539279130247199),(2057,7674768860558251925640),(2059,240186664156269352916145717279),(2062,76472675437228434505547921),(2063,1103507265045233832),(2064,102265185853575),(2065,6863008500583537827867),(2066,7674750846159474008204),(2067,66498483964537087903039633),(2069,55617266144289887205113992),(2070,76472675473257231524511897),(2071,1085494517749383337),(2072,888878731603387024313852297264),(2073,9335174031210683146397),(2074,73450656270314461604733078),(2075,1612413468081176614),(2076,138554573144176),(2077,113643491624268673533354039),(2078,8154420235271450837128),(2081,1094498968694874259),(2082,1121530463137374361),(2086,56825306493165181198278796),(2088,65288783422209257534333078),(2089,76473229087284912872612040),(2091,8265069192108837552161),(2092,1026919682966642856),(2094,6862891410292029530143),(2095,1035914782559559727),(2099,931005871798895159290219675704),(2100,1139535513248047272),(2101,16912613392),(2102,1080977170870698031),(2103,16644915320),(2104,15705358438),(2105,8966144558197707735208),(2106,8154384211972057038987),(2107,86445058939785592957034518),(2108,138554169868318),(2110,9298167937122211668057),(2111,138548129161247),(2112,626472924513693461712236642456),(2113,6715299469140554866704),(2116,711652310518341665),(2117,12483493912),(2119,98967590600794),(2120,711654513232846881),(2122,9150422813660022513722),(2123,1094503917571096749),(2125,113255737843743),(2127,8855139800492855271457),(2129,5132066197314019215469570044534936),(2130,76473450479738993033724076),(2131,9150593986187239162008),(2132,8412584596254762442891),(2134,1040450275608486038),(2135,1058470170803527819),(2136,7453326872378002735243),(2137,1581102),(2138,13825949774),(2139,16107651184),(2140,564558995374124356240726499467),(2142,111225640025575111036100625),(2143,1117005966950203423),(2150,12483428368),(2151,9150666047630171045977),(2152,9297870667660967288857),(2153,1094498966211584147),(2155,36574286196933771584536624),(2156,8486466127797655748697),(2157,1499182),(2162,15436562534),(2164,9150593984536695742522),(2167,13208765039629923311714),(2170,4543774792309250200227002211983496),(2171,8486367051903113371681),(2173,2064567),(2175,114363102224523),(2177,113262650966160),(2178,837753101695328313),(2180,12886425664),(2182,71032804631086303169609935),(2183,58034269170230913495998497),(2184,8671010164919097753807),(2185,16643981371),(2186,16644522104),(2190,74962367019223544285446278),(2194,8855121781696299016225),(2196,74962256293718157952106630),(2197,74962256293708266441162890),(2199,4888645085047202395536500210270233),(2202,8744815161659289624774),(2203,1013430876934234265),(2204,76472970819351034407256224),(2206,972895731106586825),(2207,1661864000654606384),(2208,1058448728246075526),(2209,534854175943384603354314457224),(2213,8265069192107898028065),(2217,968372336846889098),(2218,864770298594459679),(2219,1008911880251195425),(2223,12952657951),(2224,12281569311),(2225,8855473083357954695207),(2228,1080977166776877137),(2230,7600923336367873310753),(2232,73450582442805770187129014),(2235,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac4bb81d710c5 0x2f847a441a19e32 0x131c01f80cd216a 0x6ec20087b7144e) (w 0x35fc88490e5113a 0x11bc3e183e107b6 0x2ff431a864b08ea 0xd847c581991642)) (q (w 0x10ac214803f0db2 0x62c39c83b303b2 0x66623c878a8317 0xfc0ec818b1db2) (w 0x260426989708317 0xde65e5870a83b3 0xef20c5c18b15a1 0x79c0a543bd8dba))) (q (q (w 0xef40b241e78066 0x8dc157861e877b 0x422c8728e7b01da 0x30c55842af8602) (w 0x5d42a5442b818a 0x11b6884908b03c2 0xc043db845b1561 0x3b42368fc30802)) (q (w 0xdfc8458e7b2212 0x3d8c1d983610716 0x3d245e5881b0ad2 0x2ca43428bfd09f2) (w 0x2bd401f86d91846 0x2e0a1bfcad10316 0xfac884846d06d2 0xabc73d80e501da)))) (q (q (q (w 0x18d47a48f630766 0x2ac418085fd0c9a 0x11e421985332116 0x2f2c1bf90a31db2) (w 0x1a145fe881b09f2 0xfc36c8c231652 0xabe568818b15ea 0x10d455288f515f1)) (q (w 0x132c3a48217005e 0x21407490b5098a 0xd6423680e51ce2 0xfa41fa831507ee) (w 0x2ac484590e5055e 0x17f433484330a66 0x11e4326826704e6 0xdfc76c90a30c6a))) (q (q (w 0x206c27c8bcb1e92 0x19ec57a8bfd0ad2 0x2ca4342867f0db2 0x62c01f8ad11846) (w 0x2940cc867881d3 0x19fc07487c3066e 0x308c7b18af51652 0xfc0c58ad10ee6)) (q (w 0x3d6473b86ca814b 0x331c47f40e98dc2 0x24340058eb90022 0x26ba0c5c0e9001e) (w 0x1a7c26989a71cbe 0x8fc581860e8333 0xd660529114855f 0x3c00580111dad))))) (q (q (q (q (w 0x397c5518ca286ff 0x116e22080468717 0x11e668f871f0865 0x12ce1e483d302bd) (w 0xc8e7b784fb0645 0x2f1472684ff0a01 0x3a0a260ccd31d06 0x13062608cd309de)) (q (w 0x13fe21c80f91015 0x52a280c6e30dfd 0x228219cc1510672 0x56c4ad815d02ce) (w 0x59e3258adc82b7 0x22a5c6d917f9 0x15d467245898602 0x15d43a94595a116))) (q (q (w 0x19fc63186ec8b37 0x24dc0e588548c2b 0x25d40e588608c3b 0x21bc31b88668cb7) (w 0x19f6811893e8cf3 0x1a7a344c54b0f85 0xb3c34f46c3a27e 0xa9c04d82fc8dc7)) (q (w 0x236c2ba8874854f 0x10c42208d5a8dd3 0xc7488884c7098a 0x16444b844318972) (w 0x21bc38289e48b23 0x74c0eb81db112a 0x246da41d793f2 0x1d4e0798ef28ddb)))) (q (q (q (w 0x1dfe7ec830f0001 0x1442424c6871369 0x2da46494511885a 0xcdc3e148678866) (w 0x3d8c3c5854b1df6 0x144c2c08560866f 0x39fc6d38d5c90e7 0x3dfa449c601088e)) (q (w 0x2c6c066489d8ba6 0x22ae0e988aa915f 0x14ba459caad1301 0x18dc45948c988ca) (w 0x1dcc19b48b38c6a 0x19fc6848cfc866f 0x23ce1398fba91b3 0x18fa30ec61d117d))) (q (q (w 0x18fe4bd88590bc6 0x72c42588650bc5 0x2e9a31fc63f038e 0x39fc219486582fe) (w 0x14cc0a549039abe 0xa9c11382f8920b 0x13bc0ff80a10d7a 0x242429f87b29233)) (q (w 0x9845618c77005e 0x28415382f9044e 0xfa401989190212 0xa9e36c88d4844f) (w 0x29217cc4891ae1 0xfdc0ca47b387de 0x26ec6d248d587d2 0xcc2278a9114f6)))))) (q (q (q (q (q (w 0x6ec1f483f7096e 0x9aa48cc1091b7a 0xddc815426b87d2 0x52c29d809286ef) (w 0xa9404d8a7b01b2 0x1672049cc7f00ce 0x31dc01780d9088a 0x24c00582431586)) (q (w 0xfdc16884b706ee 0x6ec13580331232 0xbe08487b307d2 0x3632049c5391209) (w 0x19fc18941098912 0x131456884e90e6e 0x90e00383ef07ea 0x13c4135c0732199))) (q (q (w 0xfdc73887b30c26 0x2b4433f83f501ca 0x2c545c7831387de 0xfd401f8007051a) (w 0xdde1f78ad10cfe 0x1b7c5558b150625 0x2b4433f803f0866 0xfbc31982430212)) (q (w 0x90e6c68b8f06ee 0xc4e222803908fd 0xdde0dd8adb005d 0x436c23fc2cf1039) (w 0xd6487286370b3b 0x374c79f8717216e 0x28742b484cb06ee 0x1ecc12182231076)))) (q (q (q (w 0x14cc08b8bc88e6f 0x16863d98a490b42 0x363434387370f4a 0x40840d283e28e6f) (w 0xfdc745853f00d6 0x5fc27085f101d2 0x299c00383e909de 0x287487240e988e6)) (q (w 0x1674239c6350c6e 0x374c85b83590e2e 0x1cdc07485a106ee 0x3a626582430ad2) (w 0xd641218473216d 0xbe01788d488e7 0x1c5c239856f0b39 0x374c12190b706b2))) (q (q (w 0x132c270c02f1e92 0x42da29fc0e9122e 0x1cfc33d83b318f6 0x6ec2f786df18c6) (w 0x2b5c0bf83f5173a 0x3a46e9853f09de 0x3a601f84cb0486 0x1c5c2ce8569122d)) (q (w 0x90c85b802f09c2 0x138623983e92212 0x422c135c70504d5 0xb3c1ac8d0106ea) (w 0x71c1bb908a8a7f 0x394738853f06ef 0x42dc27083f507ee 0x11cc1f491090486))))) (q (q (q (q (w 0xfa41bb910889c3 0x15d451f8a8686ef 0x89406e453f86ea 0xe432c8271029e) (w 0x172456e88650626 0x2b6c3ef81f50be6 0x39c41bb853f2116 0xfd47a483f701ca)) (q (w 0x42dc3d980091762 0xfa488483590486 0x13140848b6108e6 0x150c0a7403981d2) (w 0xd7c1858d6718b6 0x89c66a81f106c2 0x1b7c3d983e901ca 0x436a06ecb4f07ea))) (q (q (w 0x10cc06e908b0a7e 0x111401680270ade 0x2d3c26390e51e92 0x1c5c26e90cd1696) (w 0x4242708039005e 0x42dc01f8b61098a 0xfa488483590486 0x43ec1f780e908e6)) (q (w 0xfc61f8632804f 0x9e01386110c2e 0xbe4438713112d 0x53c3f289252115) (w 0xd544cf847d0f32 0x357485b8a4b0462 0x142405d91770886 0x1b347a484331206)))) (q (q (q (w 0x425c300858f0212 0xd6418a8001161e 0x39c456883e92212 0x2b6a01cc3ef07ee) (w 0xe5c31b85930376 0x1c5c1af90b706c2 0x439400f825112d2 0x2aac36786df0072)) (q (w 0x3941468223053e 0xd648848ad107ea 0x9c1f48315161e 0xfc13b83ef014a) (w 0x1c5a01cc0270426 0x9c36f801f1686 0x2b443008359161e 0x2ee18a800107de))) (q (q (w 0x433a8b0f077d 0xfbc01c8ed7062a 0x2ec3658517004e 0xfbc0138ed7062a) (w 0x6ec56d815e8177 0x4334380859481bb 0x3a61ac850900e6 0x324370826b01bd)) (q (w 0x3d2406e80e90d96 0x174428a817d02b6 0x39438b8add18c6 0xfdc1fa801f1ce2) (w 0xfa41ac8b0f004e 0xc54000860115a2 0x4334810907de 0x441461240c9862a))))))) (q (q (q (q (q (q (w 0x17cc0dd85690fbe 0x1b7c219817f17da 0x1cec38b83b30d9e 0x19a4064801f0e82) (w 0x2c3c30080bb0212 0x9c76b83150002 0x2b441f4910906b2 0x435c87240bb87de)) (q (w 0x3261ac85691206 0x3d4c38b8141003d 0xfd407282cf0192 0x19ec34390b70022) (w 0x351c5ba86cf0e66 0x1b2466386731be2 0xd648848ad10176 0xfa418a8b0f0002))) (q (q (w 0x9c1f780391dae 0x53c8454039807e 0x38842a682730aea 0x14e41228ca915f6) (w 0x3d243a488210a12 0x350c6a8869f0d8e 0xefc26584350dbe 0x42dc16788250992)) (q (w 0x594072867b0cfe 0xd646a389b70ce2 0x2b4431983e92212 0x3634247803f07de) (w 0x40d441240bb8072 0x9c00f87170e92 0x180401c863306b2 0xfbc6c6803f0176)))) (q (q (q (w 0x1a745d185528073 0x39436382cf0a12 0x10d478a86351e92 0x38747108dc907ea) (w 0x18047c8837f048a 0xfa4884803901c2 0x1a1c33d803f0c66 0x2b446c6867f216e)) (q (w 0x14fc7a440bb87de 0x3b5c8458111038e 0x433427788250e0a 0xfdc0728e7100e6) (w 0x7c31b871707ea 0x19fc85b80bb21ca 0x44241ac8039004e 0xfbc568863307d2))) (q (q (w 0x71c29f40bb9b1a 0x3fc3a48ed68193 0x44247a480c92116 0xfd4072803907d2) (w 0x363401383f71ce2 0xfbc1ac90e50c6e 0x123c87f86748193 0x71c1ba912e81bb)) (q (w 0x3d24064908b216e 0x37476b811101fe 0x318c1fb817f1ce2 0xe4013801f0e2e) (w 0x18cc1f4910906b2 0x2ec01f83ef15a2 0x36bc869401f9b1a 0x18046a0848f1dae))))) (q (q (q (q (w 0xfc6c680bb003e 0x7e01c83ef004e 0x259429b848b16b5 0x22b2013cb3b0aba) (w 0xe64bd88d10382 0x57c16886bd037d 0x1845d940bb8072 0x1f42030cbd50916)) (q (w 0xe416887050e26 0x22641fe813702be 0x3a82064c3fd114e 0x197a06fc62d04e2) (w 0x22a2074c47d04e6 0x13c45b040ff8e42 0x2bec3e087308213 0x207c54341118fd6))) (q (q (w 0x5067a585f8826f 0x53e67786070d95 0x36ca0bec72112d5 0x31b2113cdb90ab6) (w 0x90e6e48dcd0052 0x22bc5b48a67199d 0x12443844251819a 0x10cc28986db0ac2)) (q (w 0xc4e89e8c8c84d7 0x15720f2c1e518d1 0x3b1c4f2417382e6 0x13021aac9411112) (w 0x217c2fd435f83f2 0xf44345874086eb 0x21740ab874686ef 0xd2a0abc3670e9e)))) (q (q (q (w 0x15d4293439786de 0x11ce1008140888b 0x1ddc3f287f31255 0x222c886447d8ef2) (w 0x1c4444744919106 0x124406744c1912e 0x15f4445888302fe 0x1386342802e8923)) (q (w 0x17e228ac3f12115 0x2fa40dd882310a2 0x21ec5fc823719aa 0x149e43f88950c6e) (w 0x1bd401786cf0d6d 0x1d04017453f9082 0x72c425454d8766 0x17e41fb8e4d10ea))) (q (q (w 0x1f042a684030376 0x39416785270a7e 0x2f142b484e10a2a 0x225431b857d1116) (w 0x124425c80cd0b0a 0x390442144e190fe 0x33427083eb1836 0x12e44458bc50b06)) (q (w 0xb92270c88d0922 0x160c270888b180e 0x27a172c5850afa 0x22445f2842f0d02) (w 0x222c5e2858505ca 0x2e24017409f8afa 0x222c58a829f1da2 0xfc34686490d02)))))) (q (q (q (q (q (w 0x2f945e286810d5e 0xb9604f888b0afa 0x160c1728add005d 0x1f6c01f42e59116) (w 0x34fa270c4b1085f 0x1c8c15b88270aaa 0x15f42c185851116 0x309215bc2e5013e)) (q (w 0xfac0dd887f17f2 0xe9414685f907ea 0xecc28e8849091a 0x18043678671162a) (w 0x301c35b86850e82 0x15f42b482b7112e 0x124425c809f09c2 0x222c5e28585112a))) (q (q (w 0x116a04fc0cf0b06 0x144c18942b78852 0xb965cb85f31cf2 0x2c8222dc3f32115) (w 0x17da0b3c33702ce 0xaa444144918ba2 0xfbc3e4811889c3 0x3342738923175e)) (q (w 0x222c0178add007e 0x1456845845b013e 0x422c43a84ef09c1 0x116c04f85150be6) (w 0x27c3c1884a813f 0x27e845845b10ea 0x19fc2118bef0b45 0x138670e803e88b7)))) (q (q (q (w 0x14562db85b91615 0x4224293c3f308d9 0xfa29fc3fd1112 0x13e413542a7854e) (w 0x29ec58e843284d7 0x161633b803e8a9b 0x27744f0863706a9 0x1f1a1aac9e51bca)) (q (w 0x27a2c7c7990fca 0x185c80f459581ce 0x16860ae8af28b3b 0x1b9a2e4c6cd007d) (w 0x2f5a2f7c6af1a6e 0x2ac401f45f187ba 0x18b617a89a48c23 0x36c232cc0cd1845))) (q (q (w 0x2a5c7ec45958b2a 0x19c600680090002 0x3d8233bc6ed007d 0x1a362c38f33019a) (w 0x6fc01c87051be9 0x254a366c2d102be 0x166479986cd0536 0x6ec16881bf02be)) (q (w 0xa6c0e080c88537 0xe43828e568193 0xa6e16881bf02be 0x9c40a940c98192) (w 0x25c2138c0e90cbe 0x1c4c45346cd914a 0xe414d87050fa2 0xe6168815f037e))))) (q (q (q (q (w 0x212a14dc53f10fd 0x21d229fc84f038e 0x14fe29f81dd0396 0x1bb6300863d196d) (w 0x26c2380cb15007d 0x1b3c68c47318e26 0xc2e185803e8e6f 0xfa187c30f007d)) (q (w 0x1b7401f43118622 0x1b86370803e8dbb 0xfa364c6c9007d 0x1b2c01f46c78d8e) (w 0x1806300803e8d97 0x17fa3a4ca97007d 0x1b0401f45ff8d6a 0x1b16362803e8d83))) (q (q (w 0xfa35fc6bf007d 0x1b7c01f46d98db2 0x144e289803e8dbf 0xfa28bc517007d) (w 0x1b6c01f45198a32 0xc5e18b803e8db7 0xfa18ac315007d 0x308c01f4125824a)) (q (w 0x1ece631803e8f4b 0xfa31dc63b007d 0x350c01f47d19a7e 0x2076525803e8fb7) (w 0xfa08fc11f007d 0x2fd401f481f9aaa 0x2146663803e9087 0xfa31cc639007d)))) (q (q (q (w 0x350401f42ab8556 0x2196567803e90bb 0xfa445c6b51a45 0x354401f4827904e) (w 0x2266491803e911f 0xfa452cd5f007d 0x33dc01f43af875e 0x22be6cd803e914f)) (q (w 0xfa46acca7007d 0x39fc01f49059cb6 0x246670a803e922f 0xfa491cb13007d) (w 0x32dc01f49259d1e 0x24b6722803e9257 0xfa497cce3007d 0x1ad437549319a8a))) (q (q (w 0x24f676c803e8dd7 0xfa4a4cd6f007d 0x317c01f494d9b66 0x25867b1803e92a3) (w 0xfa3c5c78b007d 0x3e4401f49739d4e 0x25fe6a3803e92f7 0xfa4ccccad007d)) (q (w 0x3dd401f49b19e76 0x26de696803e936b 0xfa4dccc5d007d 0x308401f49bd9e2a) (w 0x2706851803e937f 0xfa4e2d043007d 0x447401f49cf9f0a 0x278e81a803e93a7)))))))) (q (q (q (q (q (q (q (w 0xfa066c0cd007d 0x40cc01f49eba2e2 0x27c65f4803e93db 0xfa4f9cfb1007d) (w 0x41cc01f4497892e 0x1a3e347803e93eb 0xfa500cb21007d 0x133c01f416182c2)) (q (w 0x2816710803e899f 0xfa35ac6b5007d 0x96401f4a09961e 0x282e6c8803e84b3) (w 0xfa3b9c773007d 0x1f0c01f442b8856 0x1a26344803e8f87 0xfa30ac615007d))) (q (q (w 0x189c01f486990d2 0x152e2a5803e8c4f 0xfa310c621007d 0xef401f418b8316) (w 0x946128803e877b 0xfa44ec89d007d 0x240c01f48939126 0x53e0a7803e9207)) (q (w 0xfa113c227007d 0x21cc01f4337866e 0x283e7e6803e90e7 0xfa50ace1b007d) (w 0x2b8c01f42e585ca 0x59e0b3803e942f 0xfa135c26b007d 0x196401f49119222)))) (q (q (q (w 0x1a36346803e8cb3 0xfa50ecf6d007d 0x3f9c42c403f8dda 0x39ec1b583588ddb) (w 0xa740ab83c49443 0x2cfc20186e30e56 0x1ff43fb87c114fa 0x266c487836306ce)) (q (w 0x1cae167836b13ee 0x86c32182971505 0x127c23384251026 0x2cfc3cd86e30d42) (w 0xb3c4fb899b121e 0x6b40488152884b 0x55a048c1f101b2 0xecc04888b50782))) (q (q (w 0x10943de877b0806 0x29642f585690b6a 0x147c37882cf0e56 0x29ec2788b0709ae) (w 0xd9c1b084cb09de 0x266c4878b6506c6 0x1a441b589f913ee 0x1cda048c34507fa)) (q (w 0x15bc4ea41578766 0x60c0d443c1938e 0x8042ca4425816e 0x127e2698b1888cf) (w 0x26228fc427214d 0xfcc73d46438336 0x74c0de8d7c8e57 0x39f449b4737913e))))) (q (q (q (q (w 0x1cac4a287050c1a 0x183439b887a8c1b 0x25042f889368e6f 0x1cac45f81c9038e) (w 0x2514306887b0e6e 0x39f430e45f18376 0x18761f6860d8be2 0x21ec58483f91899)) (q (w 0x24dc0f181dd1282 0x1c8c0dd860d0c3a 0x4a22f8c5f110aa 0x2e7a306c42d0a86) (w 0x187604c809b09fa 0x3832061c0c30d95 0x3a04059472b8be2 0x139c74140b383f6))) (q (q (w 0x7ec0598d050b9e 0x287c25687408167 0xfc411d41fb87a6 0xa845ba8b2889cf) (w 0x115a150c74106ee 0xb7411d864715ba 0x181c30d86170bde 0x115a2e7c8d90db2)) (q (w 0x41645b48b750eea 0x1b7c30b85ef0b9e 0x1b64303861b0dc2 0x67c148906e8b9f) (w 0x1dee68f81a10e6f 0xbac82c8b9316ea 0x1b3c2f78b6905da 0x186c37086df0c2e)))) (q (q (q (w 0x173c2ef86d90c0e 0x191c354877a8f37 0xbac16e88d90476 0x177c2f7879b05da) (w 0xa8430386cf0b9e 0x185c370861b121a 0x1bb2150c5c90db2 0x205c53f891d09aa)) (q (w 0x2c1c35c44d58ade 0x1aac31a84d512ee 0x173e152896889ab 0x75e4c281d71169) (w 0x442438b81e32199 0x185e1f982eb0c0f 0x185c30dc68b0bdd 0x191e17585ee8c2f))) (q (q (w 0x185c54a46a98d16 0xbb430d46178d52 0x173421946178c2e 0x67c0e9843a8c37) (w 0x186c3a18cb9047a 0x1b7c35486170ba2 0x1a2c11587410e7a 0x2f9435741d38376)) (q (w 0x1a2c11587b30c2f 0x7be15281ee8c37 0x1b2c05f860d08d9 0x1b7c39d8535029e) (w 0x186c0d081ef09fa 0xf841ed82a50722 0x8a41a281d307a2 0x6ec345822b0446)))))) (q (q (q (q (q (w 0x22840ed895c817f 0xf44052414f92a6 0x2fc49680bf0343 0x1a2c49641d38d16) (w 0xdac40b41ef87c2 0x33c22b819f006e 0x17442da81d3068a 0xf8439e86cf0e82)) (q (w 0xe460f7906f0d16 0x17ac02b83b10e2d 0x132c5b48e97158a 0xdac20286b90f7e) (w 0x3a6c5c789708c1b 0x442442c83b100ee 0xd8c1e2460d8c1a 0x3fa416a84050e42))) (q (q (w 0x18d430f880f0f82 0x1dc4d78b690d56 0x2754501886f1dce 0x18344fb890f130a) (w 0x2dd438085fd0d82 0xb7482c847901ca 0xac47c482c505da 0x8a41a287230722)) (q (w 0x74c149822b0446 0x16d444e81ef030a 0x1cf436787410ba2 0xf84323868b07c2) (w 0xf6c35441ef8d16 0x256460a88c085ab 0xdc450895b12ba 0x20244b84391868a)))) (q (q (q (w 0x20221edc91d135e 0x38ec31a83e186d6 0x74c1ac8b292212 0x5f2306c39905aa) (w 0x3941cc8e2d09aa 0x5f47be879a82fb 0xb5416e82ed03a6 0xdc35584a50b6a)) (q (w 0x24b4255861304a2 0x15042eb822b1afe 0x183415287410e7a 0x5f61a281ef0d16) (w 0x25ac1528c9907c1 0x74c34583770e82 0x175c255873685bb 0x2ca41e8873d0a82))) (q (q (w 0xb540f781d30d16 0x173a26ac17d05ba 0x1b7c29a8d19137e 0xb7426a8c0b0bae) (w 0x67a16ec17d03de 0x1cf42a085d71816 0xb744a983d10e82 0x5f416a81ef0d16)) (q (w 0x5f40d0892c82fb 0x1c04594417d8d16 0xa941e88aab12d2 0x5f43678ced0d16) (w 0x1b3c67683d1014a 0x5843b9417d82fa 0x8ac29e89688343 0x1ae216ec17d0342))))) (q (q (q (q (w 0xd141ac91091442 0x1b3c1cc82d503a6 0x1a2c16e82a50e7a 0x1a2c3d9822b17ca) (w 0xa9430b42dd82fa 0x1ecc11582dd0e82 0x309216ec17d0d16 0x254c3678e790ad2)) (q (w 0xddc39d896b0dae 0x68434587b30456 0x36745b786b889ab 0x1a2c4b586d712a6) (w 0x17f45e786f68a7b 0x8dc0cf8e291166 0x1b3c148819f92fa 0x39429e83d10e7a))) (q (q (w 0x135456e8b931b56 0x1ecc5f281d305ba 0x5f40d0822b0d16 0x1a422e7c2d5068a) (w 0x2adc42c860d80e6 0xa442e78ba50e0a 0x1cf43678dab01ca 0x2b745c9853d07a2)) (q (w 0x8ac3d98be509aa 0xb540be81a105ba 0xa46345834503a6 0x1c1455b860d0dd9) (w 0x18361a285cf974a 0x289c71489271559 0x183420087b720de 0xa444c28a031dce)))) (q (q (q (w 0x2e4c6d580e50a7a 0x1ecc1158add17ca 0xb7426a81a10d16 0xd140e982d502fa) (w 0x26140cf910882fb 0x2e4c6d580e50d9e 0x1cf42a08be515ba 0xecc496822b0e82)) (q (w 0x67e16a868b02fa 0x3b9c202830d16e9 0xb1482c86351406 0x8a46b98aad0d72) (w 0x1cdc345822b0446 0x39436781d3033e 0x2f9456e8b931b56 0x8ac3a0873d0a82))) (q (q (w 0x1a2c0be83b3125a 0x3942e782d5068a 0x2b745f28b931b56 0x24b416a822b068a) (w 0xecc3a0873d0a82 0x1cda0cfc68b02fa 0x302c36782d503a6 0x1cf42a085d70956)) (q (w 0x24b40f78741033e 0x5f6345817d0766 0x26144f28ac90809 0x53461d903c833f) (w 0x13642f341a18a86 0x7be1ef891083a7 0xc6c0f7867f0ccd 0xbb403380a283df))))))) (q (q (q (q (q (q (w 0x8ac6df80108457 0x347c27e803d03de 0x6ec54a84b7032a 0x3c8469e41ef8ba6) (w 0xbd474e847909fa 0xe24008429187ba 0x2c3416ac1290706 0x1ac06981a3017a)) (q (w 0x17c405f82911dc2 0x7bc1f4837b07ba 0x340dd85d30baa 0x23440e188ac83df) (w 0xf4055429193b6 0xb7617a84fd0866 0x22a41f387211141 0xc6e17a8b22861b))) (q (q (w 0x4041f387210721 0x271c4f282d508f3 0xc3416e81c301aa 0xc6c03682910b76) (w 0x2fc00681bb1b42 0xb441f485f106f6 0x11e446544b783de 0x424416e80d505aa)) (q (w 0x1b425b8aa7119a 0x17c405f82910636 0xb446d083e906f6 0x1b60dd800d03de) (w 0x3563c3803302a5 0x7be1c18389001d 0x105c0a983d70de5 0x150c06a87b503de)))) (q (q (q (w 0x3d4421942d58a76 0x233484882d509fa 0xc6c17a829100da 0xdec05f81bb1b42) (w 0xb5616883e90be2 0x1ab4007827302a5 0x1ce419e83d70322 0x1fea0c8c1ef082e)) (q (w 0x391a16ec8fd0386 0x16ec0c882dd0066 0xbd42f880bf05aa 0x368414883e906f6) (w 0xa4603681bb05a2 0xb5617a82b11651 0xb7647e81cd0025 0x1e1c00582f1082d))) (q (q (w 0x1ac0d180d705ba 0x1b40dd818305aa 0xa441f383dd0baa 0xfa42f8837b017e) (w 0x48415b80cc80d7 0xbc400780d70252 0x1c0f781910866 0x174c03681bb00d6)) (q (w 0xdec05f82910baa 0xb52035c3e90be2 0xa441ee8ee107ce 0x6ec050406b80d6) (w 0x2fe54a8195007a 0x2094ce93087d 0x60e19d832f1a32 0xf7c06b812902a6))))) (q (q (q (q (w 0xb9c17980e51c26 0xf411581cf017e 0x6ec1488a95032a 0x52c08588fc817f) (w 0xf4291819d00be 0x13f405f81bb032a 0x17540368433152a 0x4a603582910ba6)) (q (w 0x3e2c09086a505c1 0x37547cf83391d0a 0xf4115806d05e6 0x4a405081bb0522) (w 0x2fc0ca803d0376 0x17542198a9509fa 0x1b603582910ba6 0x2fc036842308ad))) (q (q (w 0x1ac54a843309fa 0x1ae14885d50ba6 0x175421984231ce9 0x1b603582910ba6) (w 0x398c1ef81831d09 0x13f401e806d0142 0x10cc0dd8a95032a 0xa442e985d500d6)) (q (w 0x1b61f38e70807b 0x2c3201ec06b007a 0xf44ed8f3907ba 0x39ac127403d8522) (w 0x43c6d6406b87d2 0x4a60f088aa817f 0xa6c0948e9f12ed 0x60e84888cc8253)))) (q (q (q (w 0x64645481c3138d 0xb3c3de8b3f0d39 0x18a4264422b9dde 0x9e443142918586) (w 0xade7d389e484f3 0x253a16ac36b0801 0x28f43d586f70696 0xb8648582d485bb)) (q (w 0x2c3218dc4cb0d35 0x1c4c50489fb0746 0x3952197c9cb0c66 0xb6434f433b8b6a) (w 0xcbc382433d89ba 0x10fe88788fc87af 0x11e62a78afd0df5 0x15e02980570349))) (q (q (w 0x17d225bc32f151d 0x260226ac4ef03fe 0x41f450c4523839e 0xecc34886c28a7b) (w 0x326c39f8bd90cf6 0x235c46187a11cae 0x2dc44514541865e 0x301407288b5109a)) (q (w 0x1acc0da83f102ba 0x2f642fb81bb03ea 0xac01484e101c2 0x28822e7ca7d0f82) (w 0x218420280731032 0x1f042e789750cb6 0x4922e7c69f1056 0x42dc64d83f100e6)))))) (q (q (q (q (q (w 0x4961978a1310d6 0x179e568878320d5 0x4942e7867b1936 0x326c5684125865e) (w 0x286c07283f10522 0xac0148125058a 0xcbc5b084cb08e6 0x11cc5b084cb0a82)) (q (w 0x10b424a802909c2 0x48401580070992 0x389428d84290a6e 0x7c08d80c11ad6) (w 0x141c5b04125865e 0x10a400f8121024a 0x496060851b085a 0xa464318ff10bd5))) (q (q (w 0x146c29b8b7d0bcd 0x141e0608e25024a 0x395a25dc02b0975 0x49425d8b7d0a0e) (w 0x10b4712801f0242 0x496060851b0a6e 0x230c59f82cf0d41 0xfc41f387e701ca)) (q (w 0x15bc31b8e710a9e 0x1c4c46e833711b6 0x234c46b88cd1196 0xac01484e101c2) (w 0x141e6c1854e8977 0x8dc80b80790121 0x141c8678b01059e 0x54a048c4cb006e)))) (q (q (q (w 0x1fac0f887b115ca 0x15bc60a854f1146 0x24449b8985046e 0x141a048c721006e) (w 0x280c4be85418ade 0xfc41f380e50122 0x5408d803701c2 0x69a048c4cb0046)) (q (w 0xe4428381f11566 0x2441ac8e7b21d2 0xdc28480e10e42 0x1354084851b0a72) (w 0x1384265811b024a 0x7c090802b0052 0x35ac71283370e46 0x10b424a84bb0182))) (q (q (w 0xac26480070a36 0x13540848b610996 0x48401b811b024a 0x35ac7128509003e) (w 0x35ec06a40918182 0x25d206ac32f03d6 0x141e4ea89c70a82 0x39433d803916f1)) (q (w 0x1c5c1f8873b19ea 0xac01484e113ba 0x2c1c4f289e112ee 0xcdc06a85070122) (w 0x12ec29b853901c2 0x1c28d842d092a 0x2d84265802b0992 0x46c09284d50212))))) (q (q (q (q (w 0x48401b8d6b1c4a 0x246284801f0182 0xd8445b81f102a5 0x286429e8479182e) (w 0x11e206ac7131d46 0x15bc31b81eb1582 0x3544e689d50a0e 0x20bc509803701c2)) (q (w 0x138425d809117b2 0x2d8426484cb092a 0xa400380370a12 0x10b421480230056) (w 0x42428d85370a72 0x4946b58e2509aa 0x7c06081210236 0x144c2ad85968123))) (q (q (w 0x23a206ac32f0122 0x23e400987210f06 0x42c264848f0f6a 0x354048855b0182) (w 0x3b8c3908ee48027 0x9d4714800a8213 0xf9c4a882fd0726 0x46e19785850212)) (q (w 0x395c77287131f71 0x21b439e412581ca 0xf9c17e839304ea 0x46c08486bf0cd2) (w 0x35407281251402 0x2da426480290046 0x156c2a2843308ea 0x4c08c8b4f0a26)))) (q (q (q (w 0x2442ab80c1003e 0x38d48724109865e 0x67c84590cd216e 0xb0c162873b0b6a) (w 0x46e33786bf0cd2 0x43341ac85db216d 0xb0c33d82c52116 0xcc448841258ce6)) (q (w 0xaf413a8ed11262 0x46c71581250c52 0x28041f58bf90726 0x144c5a78b690996) (w 0x3b8438b8ad1065e 0xa4270802301aa 0x151421984750992 0x155c5a785130ab6))) (q (q (w 0x46408483f10122 0xcbc060801f0026 0x8e0f981a48027 0x35646081c910f9) (w 0x42646581c9110d 0x4e00980cf0121 0x122c02990250865 0x14e1978a7b096e)) (q (w 0x46e1978b6916c1 0x11cc2fd853502fd 0x5fa092c32f0402 0x156c263832f0a26) (w 0x4e0488013033f 0x4c0bf853305fd 0x35ac2fd4091865e 0x2d84060811d03d2))))))))) (q (q (q (q (q (q (q (q (w 0xfdc0488013033e 0x9e44e140918026 0x142426584f103be 0x6961fb8012833f) (w 0xc244f3867b0dd5 0xf0c0c3808d0942 0x344018805d0772 0x1d943d187610f96)) (q (w 0x1e143c087570686 0x32c29883010152 0xecc14c832b08d2 0x4b4095834904ba) (w 0x1dbc3d88d6305aa 0x1fac57d86cf0f82 0x27942a784d108f2 0x142407088bd0726))) (q (q (w 0xda44ec898f11f6 0x544a0888912ee 0x560608549023a 0x12e408d85330639) (w 0x279c6b583368063 0x1760608e250122 0x5402e8713138d 0x2440d284810a92)) (q (w 0x17624780ce802b 0x4c00a8037017e 0x30ba00ac1a50122 0x2d842a7808d8996) (w 0xdc08e88cf017f 0x244060850901c2 0xc426040cb834a 0xdc08e80cb19f2)))) (q (q (q (w 0xc60d280c10a12 0x1fa40188557025d 0x418083490f5e 0x2fa018c01501c2) (w 0x33c01b811d0ae2 0x1424070803110f6 0xc600a81a50182 0xac08d85450841)) (q (w 0xcbc0d280c1023a 0x23941b48876817f 0x155c2ad8709004e 0xd845fc80bf0226) (w 0x69400980c10062 0xd844b28bf8804f 0x2345b04031865e 0xdc08e857119f2))) (q (q (w 0x9c43f8937019e 0x540d280c10a12 0x15c41ca887e804f 0xc41fc854f01ca) (w 0x1ff43f987c115f6 0x132c0cf8b7d0a52 0x389428d8b610a6e 0x14240708037023a)) (q (w 0x69404880130182 0x9c6688489002a 0x2dd43898ad48063 0x44c6db8213042e) (w 0x304013848f0062 0x8dc6ec40278026 0xfe447287cf01ca 0x1fc43c789331b8e))))) (q (q (q (q (w 0x44c0d280c101c2 0x9c02e85570026 0x17611b8aee8063 0x1252046c32f18cd) (w 0x2fe0d280311bc6 0x32a08dc42d0a35 0x1384214853717b2 0x46c05f808d0a36)) (q (w 0xc408e80290056 0x6940608015004e 0x27d200ac01307da 0x123c10f821d0442) (w 0x5408381030182 0x4a00ac32f0026 0x5600a8027902a 0x10d42ad8553006d))) (q (q (w 0xc62018c50901c2 0x2360008a0d1eb2 0x89411d86a31d11 0x2094857831919de) (w 0x2174109828910a2 0x2fe21489b90c02 0x146c2148459004e 0x3042ad802b1c4a)) (q (w 0x542648015034a 0x3041f98ed6802b 0x1fa401840278026 0x2441f685268057) (w 0x32e0098103002a 0x9a08dc3f30119 0x14e402b40278196 0x4a4275854d0812)))) (q (q (q (w 0x131c2a283ed03be 0x2446f1855b0992 0x9c00a81bb034a 0x46a00ac32f0026) (w 0x46a02bc4c9091e 0x15c22c84bf017e 0x30428d8e250852 0x540838027000e)) (q (w 0x46a02bc1a50026 0x41c7128057104a 0x4c0608027002a 0x160453a4013834a) (w 0x2f7a00ac32f0ab2 0x4c2ae40278026 0xf9c08f8ad080af 0x24619784c516d2))) (q (q (w 0x35c3778c350d95 0x6a40d185430262 0x32e1ee8ad08183 0x32a028c0511de9) (w 0xc6450b411b87ce 0x2d1c06c8229035a 0x2f5402a8675077e 0x37202ac32f00a2)) (q (w 0x6a413584b10956 0x180c02880550182 0xcbc0098cbb13d6 0x347c08f8c1880a3) (w 0x27ac301811b00a2 0x32ec0f9809107ce 0x48408c8013004e 0x14619783e9000e)))))) (q (q (q (q (q (w 0x123c30183e713d5 0x4840098cbb00a2 0x48400a83e9000e 0x561f480070232) (w 0x12ac1778d49034d 0x1940fb809b0132 0x7cc881832f02f2 0x2aa028c32f149e)) (q (w 0xf64007910305de 0x1440d18b1707aa 0x4fc09e8a4f00ca 0x4640f98121026a) (w 0xcbc00a83e9000e 0x54c01d910280a3 0x24600a910280ab 0xfa400381190076))) (q (q (w 0x30619790a88157 0x18c02f83eb05f5 0x2ac85c80c10346 0x1c08c81f30276) (w 0x7ba055c32f07d2 0x7cc055815317c6 0x1441f480070232 0x7dc58f40ab865e)) (q (w 0x3760f9841705b6 0x46e03290750351 0x37400781fd05bd 0x4cc00a81f3082e) (w 0x1c08c80ab01ae 0x24206ec32f07d2 0x374060819b171a 0x4640f980ab0262)))) (q (q (q (w 0x152055c3e9000e 0xf64060818f03de 0x105a02ac32f03e6 0x7cc1c481fd05be) (w 0x476197835e81bb 0x4a609d840d0131 0x3c06b80cd034d 0x7cc048812903ee)) (q (w 0x5e402a80dd009e 0x46400a80510156 0xcbc1f480070242 0x1463298aae809f) (w 0x9d428980410865 0x293c26782550626 0x1a4c3588681065e 0xfac00383e91856))) (q (q (w 0xe24178841707ba 0x14e40a9404183e6 0xcbc5278433191a 0x1541d38df880ab) (w 0x104324865504e6 0xe2417883e70632 0x3940f983e9044a 0x3340d6404187d6)) (q (w 0x23cc7428a4f00ca 0x15619780d7000e 0x293c31780650359 0x35c00380431d0a) (w 0x33476d4043865e 0x35c02a8043084e 0x42e417a82eb001e 0x10e19780c103e6))))) (q (q (q (q (w 0x7bc17580630229 0x39402080430276 0x7cc00a804f07d6 0xfa400381210232) (w 0xcbc2194015865e 0x10e1978ada8083 0x2b72027c32f15ad 0xcbc5274055865e)) (q (w 0x1961978bba80c7 0x2a42048c32f02fd 0xcbc5e240ab865e 0x3761978be48183) (w 0x2f2a08ac32f14e9 0xcbc3ef4121865e 0x4be19787d08253 0x3a008c32f0021))) (q (q (w 0xcbc005400f865e 0x4c61978c9a8017 0x332a09ac32f09f1 0xcbc687413b865e) (w 0x4fe1978664827b 0x206a0bfc32f14cd 0xcbc413418f865e 0x67e1978d1e8337)) (q (w 0x24320d2c32f18d9 0xcbc3d441e9865e 0x8061978d1683d7 0x39e210fc32f1c99) (w 0xcbc5b4425d865e 0x9d61978d2884d7 0x102213cc32f18b5 0xcbc7194289865e)))) (q (q (q (w 0xaf61978e8a8533 0x26da161c32f0821 0xcbc2e542db865e 0xbae1978f3485bf) (w 0x3b4217dc32f1fb5 0xcbc2d542fd865e 0xc761978c5485ff 0x44e2198c32f13c5)) (q (w 0xcbc6824343865e 0xe4e19784fc86bf 0x27d21d3c32f16b1 0xcbc58b43b9865e) (w 0xe1619783848787 0x178a1ecc32f1599 0xcbc42f4409865e 0x104619786bc881b))) (q (q (w 0x416219fc32f067d 0xcbc53d4421865e 0xe0619783808867 0x6aa22cc32f20a5) (w 0xcbc75d41ab865e 0x6de19781b688d3 0xefa12cc32f04b1 0xcbc3c343bf865e)) (q (w 0x11e619787c288eb 0x219a245c32f0d11 0xcbc3134495865e 0x12ee197862e8943) (w 0xde21bfc32f06fd 0xcbc1914379865e 0x133e19785108647 0x62a218c32f0861))))))) (q (q (q (q (q (q (w 0xcbc304418b865e 0x946197825089a3 0x240a1bac32f06e9 0xcbc12144d5865e) (w 0x11e19780468487 0x502275c32f1ea5 0xcbc2394141865e 0x13e61978a0e88e7)) (q (w 0xb920b3c32f02cd 0xcbc34642e5865e 0xac619782b089fb 0x1dd2283c32f0a99) (w 0xcbc30e4509865e 0x2ce19780b28a23 0x2002293c32f1bd1 0xcbc0f74529865e))) (q (q (w 0x3b6076839683df 0x7060e080f91451 0x126c09588c90259 0x126e2aa8dee865f) (w 0x14de4c580f90ee1 0x14e665d80132159 0x21429ec3f31189 0x153638e898c8a83)) (q (w 0x155e5fd81350a71 0x15664ce87131319 0x16064aa87211319 0xecc158459787e2) (w 0xdac20282d5058a 0x67c7ae83e08b57 0xac48bb86350766 0x13521f0c67f0d5a)))) (q (q (q (w 0x26222e5c6010906 0x5f485245cf810a 0x26543008715133a 0x176e1cc85970a9a) (w 0x173c2f1c5cb0a71 0x15344ca85971236 0x21446ae80408b9f 0x1fe477583010462)) (q (w 0x25bc241899b06d6 0x26241f3860105b6 0x1dc43f587b1010a 0x25542e7898b01f2) (w 0xd142cb891b0bb6 0x160429e854d132a 0x4f45fd888a85b7 0xca22e7c5390cfe))) (q (q (w 0x2622032c06501c2 0x73c29e45418a82 0x16ac0dd8ab9131e 0x3cbc1c0813d1336) (w 0xf9c4b787c10972 0x16044c68713133a 0x106420f8623101e 0x264c2cb891b046e)) (q (w 0x246c2c0854105b6 0x269442d45418b2e 0x12f44b78989059a 0x3e0415884cb0792) (w 0x150413b82b9058a 0x2634389899d0cfe 0x20343af87dd0b02 0x246c11b8623101e))))) (q (q (q (q (w 0x107c20d84190b2e 0x10216dc2db1326 0x1c2432883c98db6 0x265220dc18f0e16) (w 0x2db216dc2db0a9a 0x14f22a0c41f0832 0x6c61b5834b0362 0x73c42d8323131d)) (q (w 0x25bc46280c90396 0x14e44c440c98376 0x264c57d80850a6e 0x14de29e8a270a82) (w 0x26541a289b50ab1 0xa5453c453d8a9a 0x1014201836306ce 0x1f043af8a830192))) (q (q (w 0x14f44c98541101e 0xc477899107e6 0x265c4b782cf0732 0x32648d854d05b6) (w 0x1f043d881b1150d 0x106411b8ca3101e 0xdac16d8997083e 0x1a7452286f68807)) (q (w 0x28143a786350656 0x23bc4c882310466 0x2812119c2db132e 0x22c31a885b1e2e) (w 0x2cfc34f869d0996 0xb3c1a281b10f5a 0x6ec30082db132e 0x100c4c987010cf6)))) (q (q (q (w 0x19ec3c882331236 0x9dc14a870104f6 0x265c16783990006 0x100c4c9836b05b6) (w 0x4142001c91b132a 0x281411d888104c6 0x1be431a8569024e 0xc0436486cf0dee)) (q (w 0xd141a5834701c2 0x1eac51e81bb0c02 0x1b3c098898e8363 0x1bec33d899d0bca) (w 0x1a7439786a10dee 0x8c45028d5d0c6a 0x294451e88210362 0x180416d89970f32))) (q (q (w 0xd2409388808467 0x1b24018830102a2 0x1bec3678569137e 0x28f43d587e50dee) (w 0xc60dd8601068a 0x132c04580a110b5 0x9b401888230d42 0x3a8406f863501d2)) (q (w 0xae411884e1140a 0x265c16780030466 0x264c300836b05b6 0x265448d899b0806) (w 0x3a401840038376 0x138450280df0c6a 0xffc3dd81b10462 0xb6c4cb82cf0006)))))) (q (q (q (q (q (w 0x100c4c9860106d6 0xe4ca891b1336 0x1d14145912b15e1 0x1c0442e80c70752) (w 0x132c4df86c9133a 0x1a8436787250cf6 0xb6c4cb86f70d3a 0x14da018c6011336)) (q (w 0x267c13b8df109aa 0xc431a8a050462 0x1ef45288a3d167e 0xc20287b70f76) (w 0xdac20189930c02 0x25bc16780c91336 0x15344ca82db132e 0x91c27040039236))) (q (q (w 0x16041f380028063 0x11342a281348007 0x1804121408b8a72 0xe2cb80028193) (w 0x262404283f71189 0x246c0018939003e 0x132c03240038b2e 0x14242f940658b6a)) (q (w 0x2dd42108f80824f 0x6c63008c5712f6 0x8a418589190cc5 0xcdc12d81348453) (w 0x5fc56c42338db2 0x15f408a42db8a72 0x14121d4c44d0a72 0x10c0fd85f90812)))) (q (q (q (w 0x7ee2e88bed07ae 0x2d2c04886db1075 0x1c046f886830926 0xcd41d681e902ca) (w 0x99c36385c9129a 0x18040048007103a 0x66a19ac4e1049a 0x214448289f30c7a)) (q (w 0x100e40e86010852 0x1df437c8a5b0c15 0x1e643ce8a3d05ba 0x7e436782410572) (w 0xbdc3648bf907e6 0xa7c162840f12e6 0x11c435782771176 0x15a46f884f3027e))) (q (q (w 0x224c40380410336 0x146c1d48c47019a 0x18d411883350806 0xa4300881d04ce) (w 0x92c07280070012 0x211a09fc4e1049a 0x1b6c37e80410946 0x4fc1d7864b077a)) (q (w 0x93440e82670c02 0x340c234413f89c2 0x1040668bbc8497 0x24bc6f883a909aa) (w 0x207427083f10582 0x93609f86011b72 0x18f441d85171415 0x84424984c70122))))) (q (q (q (q (w 0x100c28d42dd84ce 0x37c416e800d129a 0x13841f882c11372 0x4fc3008db9103a) (w 0xd5c2e4424d849a 0x2142160c4e10c02 0x934270860106ae 0xcd4142851a866b)) (q (w 0x18046f884d50582 0xa16006824d09c2 0x11c432f8427114d 0xc2c4cc897f10a2) (w 0xa1402c885d02ca 0x138440e82670c02 0xb746b84285849a 0x180432f842707de))) (q (q (w 0x92409f881d04ce 0x92614284e1049a 0x10437e82890f4d 0xef41ab86c90b92) (w 0xa2613386010c96 0xd5c0d882291249 0xa24124863d06ba 0x93440e84e10c02)) (q (w 0xc5410841b1850a 0x244263422990a2 0x6c44dc8df10926 0x4fc12682850452) (w 0x4ba09fc60109c2 0xd442ce83790d0e 0x1046ae8701048a 0x17ca0d8c6011be2)))) (q (q (q (w 0x112c09742298e66 0x146c0d8894d0452 0x124c432800d1362 0x110c235846f088e) (w 0x13544dc87010082 0x6c609f86011be2 0x135436d88d50e11 0x91630081b11be2)) (q (w 0xb4108848f1255 0x1a541118ea10cbe 0x1c22a402d8c02 0x144c0168b970926) (w 0x13544dc87010a2e 0x210c214813f1be2 0x84612286010362 0x253440f83f31f31))) (q (q (w 0x167462b86491b16 0x210c6f884d51c0e 0x180436381b110a2 0x2532124c2450422) (w 0x3a8432f835b09ce 0x1a5401682230ac2 0x13544dc87010492 0x2144214813f1be2)) (q (w 0x84412286010362 0x124c25f8904805b 0x37c44dc802d001a 0xb630081b1027e) (w 0xe8c25f8c2707c5 0x3d642f985f70816 0x2dd434386df0e7e 0x6c44288843005a)))))))) (q (q (q (q (q (q (w 0x1c044dc8df109aa 0x359a016c13f0c02 0x10460f82030dbe 0x17dc7ac846b0a0a) (w 0x33443241b18be6 0x6c60d888430e66 0x26fc28b801f017d 0x110c02080550dbe)) (q (w 0x18041d681b108a2 0x135433f802d0cda 0x10205fc13f0d0a 0x1b24428822908d6) (w 0x180434284d5017e 0x24428e40bf827e 0x80e2aa8e868363 0x1f8c21784270be6))) (q (q (w 0x4fc05f87b30362 0x122402042118c02 0x1482122c4430453 0x2fe412090bf184a) (w 0xfd41fc8a1f03f2 0x32d42b481bb07c6 0x1b3c1d983a50816 0x21245c485f90b92)) (q (w 0x1adc3a087a50be6 0x9143f1842f0422 0x1ecc42e80590362 0xb409f8601017e) (w 0x325c37e892a817f 0x180410186c7025e 0x4be2f980bf027e 0x9143f1842f084e)))) (q (q (q (w 0x217409f86010362 0x1f8c25f85f28407 0x80c216888f1086 0x80e09f860110ba) (w 0x24ba108c6011209 0x2e5c108803f075a 0x223c4288843114e 0x2fc3008429085a)) (q (w 0xfe01682030cda 0x10425884ad025d 0xa32097c03f0406 0x8ec4d883ef001a) (w 0x219413082bb0b3a 0x11bc22388a70532 0x4fc30084271aba 0x80c151866d017e))) (q (q (w 0x4ba05fc03f005a 0x19b401f80bf077e 0x8ca016c02d0406 0xe4c357403f819a) (w 0x1be436a8640817f 0x2146a7412f8df6 0x80e82f8ed2827f 0x1a1433587db0081)) (q (w 0x41b422084b68423 0x8ce21483fd1436 0x1584122c5190425 0x109c0318ef70eba) (w 0x159c22086768493 0x8cc266424d8a32 0x2604126810f11ae 0x19bc4a5916307ce))))) (q (q (q (q (w 0xa1c072862107de 0xa2c12488911126 0x4c08a8e4a8467 0x39408b811320da) (w 0x11241248429050e 0x45e14582330426 0x45c124c1a520d9 0xa1c07282330426)) (q (w 0x39208bc3f30516 0x3344224233a0da 0x93608b8a130422 0x9861e9819f0e81) (w 0x28d435f8ef70ac1 0x1b7c70b84590ad2 0x2784508828b0d9e 0x16d402a88b10e7a))) (q (q (w 0x7c49686f10e82 0x84413083e71302 0x284c08b824d074a 0x57c08e853e822f) (w 0x13c45a74211832a 0x158429d85a6849b 0x3bac024862484c3 0x29f43d88c79069a)) (q (w 0x71446142858006 0xa1e29f887f10b2 0xa264e087ed1279 0x78e0f18d8f0d31) (w 0xc2dc85b71941 0x279c08e8870851b 0x237486881c9038a 0xa660ee8394838b)))) (q (q (q (w 0x18045028b5d0d91 0xd2c18082310002 0xa8e3d58a3d0692 0xaee02084d51a5d) (w 0x9162b088070489 0x362c13987030291 0x127c75281e90376 0x10d415090b704fe)) (q (w 0x42d473d83110172 0x17242b389bf0e2e 0x109c28c8621138a 0x91428f85690902) (w 0x122432c8df100b2 0xaec016868510ba 0x2e606786010fb6 0x138432484070495))) (q (q (w 0x84c229881d0336 0x122425286590172 0x1a146f8885d00b2 0x18043ed82bb084e) (w 0xadc2f44059819e 0x1e7451e8ac50dea 0xb3483540b98f32 0x2e415c82c5013a)) (q (w 0x6ec254882f1f46 0xd040a4885d0a3a 0x246434083e70d9e 0xc3c28f819b0d92) (w 0x2b4414182fd115e 0x224c70c805901ca 0x229417f8569000e 0x94118881d0c6a)))))) (q (q (q (q (w 0x37c413b84e1048e 0xb4300880709aa 0x144c2b0402588a6 0x2e626a82bb013b) (w 0x16456886212281 0x180401280b91be2 0xc67d81b480b3 0x84e2d785e88173)) (q (w 0x17b2122c8d91a05 0x914268424b8ae2 0x163428c8560848b 0x1e2c50942738202) (w 0xd2457f81b484ff 0xfcc01482488543 0x1722124c3f101ca 0x164300881d0ab6))) (q (q (w 0x95412782670d6a 0x9262e083f10492 0x41b4127c4331049 0x956072807310d6) (w 0x394836824f1f6d 0x144c3f883f307e2 0xfc412a42b78a32 0xfcc46b8a13139e)) (q (w 0xec40ca8ce084ab 0x2f408085690182 0x3cb40208bff1132 0x2844378898107e6) (w 0x45c4e7861107ce 0x1b2c36785c11426 0x2f615b82550fe2 0x19dc08783f10465)))) (q (q (q (w 0x180412a87f1017a 0x41b205ec2b70b92 0x8ce1f880e507e6 0x69212ac45309c1) (w 0x22448928aef01c2 0x3945ce80ab22c6 0xfc422781ab1e5a 0x92405e89cf04aa)) (q (w 0xf9c4c085c11296 0x278478d88d6817b 0x132c27791531916 0x6ac5a78dbd0a26) (w 0x2b143db829910d6 0xda41a387af15ce 0x458c79680ab1122 0xfc422780e50192))) (q (q (w 0xf9c4c0894b000e 0x4d413f42498602 0x1ec41a383610de2 0x132421a8623101e) (w 0xfc42fe80e522c6 0x26e485789ff1e5a 0xc5c1248215091e 0x284c1f380bd0602)) (w 0x281c08b85c11296 0xbd8466 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917106),(1,67),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,14161666199),(10,7121154867514808877195),(15,1695927),(17,66498041229166870657138828),(18,8671010164364979265650),(19,972895730905194647),(21,1932160251974828183),(22,129208120254578),(23,16912678936),(24,1058472919314014343),(26,7674750846158937096327),(27,14362787926),(28,105563720744993),(30,9335137991967364071457),(31,1139547611097391310),(32,14228750536),(33,1139534414675706009),(34,62871485216827957417484428),(35,132505379922118),(39,1139534415280070816),(40,9187564034427402395801),(41,64080706283422559432220811),(42,139103322218696),(43,972895730905170071),(44,1058472920454709362),(46,255035295166715121084143968278),(48,936862535705043083),(49,119311441690777),(50,547234484875516184432147161114),(53,7121289984850552684678),(54,12953305118),(69,136904701567183),(70,1053963271567491218),(72,123709286916303),(73,7859263322892843270280),(75,130568453148416927244681254),(78,118761685950614),(79,123709487775768),(82,2039994),(83,708186330525489717430808944659),(85,968386083359498375),(87,15704932439),(89,1013428127551463581),(90,7896026205551422775430),(91,8117414157133615882380),(92,1002817873374779577945752330262),(93,932350686586437665),(94,131955825270896),(95,1085497266796888209),(96,123709622509772),(97,134154512720019),(100,8671010164368804855982),(101,106115557179549),(102,14832820430),(103,1917143),(106,6862900447730471485473),(109,15705317591),(110,132506252378321),(111,9150666051479267647654),(113,113647623771502378138214455),(114,1425454),(116,136355549880457),(117,1040450275608092807),(118,11437526309087280939033),(127,10469466140),(130,76473228853040000707387482),(132,711652310518546465),(134,8486466157489234174016),(136,849264650346164774728439889952),(138,119311240388806),(141,61964384996721368115658891),(142,123709487816849),(143,1139528917520195737),(144,136904298930380),(146,8302007726701180100761),(147,9335092956520511045839),(148,123709622419609),(151,511804786755282129721090455014657052999714),(152,1139544861982859464),(154,136903762043084),(155,279803768576604373966018437152),(156,15200626059232449781792),(157,76473745650166570851860680),(158,1139543212648243404),(159,39881383643388025501506792008601427999),(160,1013430876330262681),(167,8265006138415385100321),(171,1139543212647424061),(172,128658295873575),(173,837756402578743323),(175,864778000343957537),(176,1139547611097473245),(177,7600743172038122463310),(178,1058470170803470504),(179,1139547610426384600),(184,927843788423544859),(185,75264635322574959376261330),(186,15033172027),(189,8486497688185728516296),(190,139104395567159),(191,14832836817),(193,8264852999535111446558),(196,279800745413397015364444094489),(197,76472675635411010251489448),(199,136903761952921),(200,1008892084478025759),(201,34154552728566677006180377),(202,1008911880251703329),(204,911198830801286066893874798640),(205,9150666053678626570438),(207,139103053611165),(208,4482947376886669760739649415938182),(210,118211392749703),(211,544750443661998666759114227858),(213,968390482009923719),(216,8707921672963255599313),(219,76473745654659724246352064),(223,864778000343892001),(224,26296534919090934823247901),(226,9298127373939239034905),(232,711654513233231905),(233,12987016787981905887309),(234,15704965174),(235,9335169499568207233057),(236,8855365002463449587776),(239,1008911879848984609),(241,34155733486830477442940945),(242,716158662482206859),(243,65287861012938631364616327),(244,98968060395688),(245,1139534414675976345),(247,869296444452053131),(251,869295894763380881),(253,9335065914028267380889),(254,869298093518168209),(256,119311441748175),(257,69520835506141546326384679),(262,282270278373146871828672757766),(264,7932964729695182004257),(265,12986944727089064181787),(266,98416089710726),(267,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,123709286916241),(272,99515601338502),(275,4685796232327918672648607372558470),(276,1058462474557808840),(277,34156139369243294849949728),(278,76473745654660274002067614),(279,194621209395299),(282,118071179614531193319503968690908673177191760875039581545097805846),(284,7261716728910819203424703360581662),(285,8560329705972183711912),(286,15704752156),(287,12987016787981637378080),(288,1058472916629209118),(289,8523413693780991590574),(290,1139543212648317134),(293,12986944724889504055321),(294,1085485721588998279),(295,1058462474557333643),(296,132506655105239),(297,1085481322133446801),(298,1058472920454840455),(300,1139532216189665437),(301,1139544862318362829),(302,1085491220020134100),(303,41210936217157393979016444960349552672),(304,74961665952865759953879190),(309,132505379938511),(312,614090803631881119930512515220),(313,136903627317395),(314,1121515618388508818),(316,121510599155912),(317,10994736881380184383498),(318,9335174029561348718773),(322,71946777681972486200700469567958466566),(323,864778000075456545),(324,626472924144758580237777051800),(326,2515308503280075556285756197109812),(327,1916992),(328,106394770293986003725320208),(333,1008911879848075288),(336,16926990841650492131721238),(337,15533198908101577072662),(339,139104932700348),(340,12550004767),(341,9187564045425673175214),(343,279805582297415733729571758112),(344,1139543212648005808),(346,837755294678491163),(350,139102785249468),(351,72846304000435343800713398),(353,8154433776310325674119),(360,1008911880251736097),(362,11806461178467179749408),(365,1040453024387555530),(367,9187491980133442781341),(368,299610809352780439751368302624),(370,8892366595152122937559),(373,123705595469969),(380,71032730763038616022532234),(381,8707921672962383143112),(382,98967590625448),(388,11289920815357093109778),(390,12953288732),(391,12550840499),(393,8486475169637500330190),(395,12550824083),(396,837769598330101906),(397,1657439569421631592),(398,76473708761179823500034248),(401,1121520013012082833),(403,103371053648268698405306390),(404,29319845686869884500394006),(406,164715609380834053906844411840907626881046),(407,209530010150096005081521412084636491548285924710367238),(408,1013428127685795990),(411,139104932823256),(412,7969808679346279465096),(413,12987503185538090393632),(414,13577312604388260847633),(415,1139534414675697817),(417,9335065929424584671392),(423,102266997989522),(425,963870386419859479),(426,5030631862445970836595770831593519),(428,1523832),(431,123709890822301),(442,1013431426153570464),(443,1139543211641364653),(445,139104932995265),(446,128656887890123),(447,102266662387880),(448,9335174030111171772494),(450,1139534415279677585),(453,36574175493948582075613232),(456,554661821994100195746759786551),(457,132505379938449),(458,11806208971939372072977),(459,11437526291493953937430),(467,4482848325663525781442146834940040),(471,1121530463406276790),(476,117659825176744),(478,1121525514999775400),(479,130306356666570),(480,1117015858930720855),(481,4239479217460481894408915371786376),(482,2515266397298923014271456770277404),(484,136905641001160),(491,139103321661585),(492,1139543211977146528),(493,5030547671036954320631944035401760),(496,5132046387853694033956232042569760),(498,11437274089914821189654),(516,132506251927705),(518,121510599196879),(520,123708950913169),(521,1085492319867273425),(525,1121528812058116249),(526,2028471242300489109506482273075206),(528,98967926169768),(529,1139543212648243401),(530,544750443661998666759114162314),(533,139104932290707),(536,76473745627638676774846671),(537,116562259992721),(541,15704719384),(542,8855446079355061403737),(543,67706930159792552986853409),(546,12618117929805699014681),(555,15705309280),(556,9335110971468507898056),(557,76473708761182572614697112),(560,846853145309220564801958363154),(563,8301904116411758010391),(564,98967590600871),(566,1008911882130751521),(569,1013430876330533017),(570,869296444452053127),(572,1139547607003398312),(574,86748064946293707244830742),(575,279805884528870633537433624608),(577,1085496717980852429),(578,76473708761182573486997692),(579,827043686533867342118183862342),(581,1139547609419382956),(584,1139534415279685789),(586,9187564032779678744752),(587,9335174029561080193193),(588,13245271208861257801798),(589,1035947225468428422),(592,9335174021863827734696),(601,9334903784441547784225),(602,554663635604321152065554440225),(605,1085495068377948360),(608,138554169819160),(609,710614156725252678529719926816),(614,2398324453952576544793),(615,1121528814138679501),(618,129208120189132),(619,9150593972440189042721),(623,2028478670243140771177216585777168),(624,129208120033446),(629,1013430876934668495),(635,8855486617253091852491),(636,1139539363686392015),(638,1013428124397019281),(639,257522661221303457866307723295),(640,7626800098753644282063944331755574),(641,8265082710607321956496),(643,968390482010407057),(644,9335092956520846590159),(645,118211593429015),(646,12618090910408166268950),(648,4300346260868479114723735360340104),(649,14430150867),(650,117269494288334069109948482),(651,14295916691),(652,14430134419),(657,8855301908088200896543),(659,1013428677307007133),(660,64987289796530653948436616),(661,12618009843414642122777),(662,6957173539756478022558477596229657),(663,16617236399593237087901235419493253126),(668,127008090284239),(674,13893214406),(677,139104932790441),(683,1121528813870309583),(687,7969961829224621981831),(693,1139543211977072800),(703,1121523315976560841),(706,1139547610694828214),(708,1916979),(711,412439344547089440561368749610893110755334),(712,7600923336368410181665),(713,299616552525263421529146122272),(714,1013393482733314071),(717,1020135437826175645975857856537),(720,225322014140726817328243908630),(722,62476231120297846563851675032787419202),(725,792358098593123057195991621664),(729,279794095989347741577211330592),(733,8264852999535111446559),(735,9150422813659485626426),(738,76171182131347189663367340),(739,1135030814645682332),(740,15168323762),(741,1085496718316478671),(743,626470506330044367624853905523),(748,12987052816778924843040),(750,1544765462204956694),(752,12987052816778589241376),(753,1085496718316462287),(759,1139543212715114672),(767,15705333875),(768,15772475619),(769,15705358563),(770,1917121),(771,1008911882130685985),(773,819738701105192983),(775,12618036865563303231567),(776,139104932741298),(777,9150670557827942711496),(778,9335137998014946836649),(784,124259243876499),(789,9150666051479267909830),(790,1085497266461483153),(792,554663635604325655665584472097),(796,1121525515335426249),(797,1139542662825386197),(799,72846082531392026856136735),(801,57128238951367436309504136),(807,7626800101776549316084055187292256),(811,5131994359914411147643331310567456),(814,623996742093032377856596467912),(824,15705006227),(827,1035946125620854931),(828,9150620967646654177296),(830,837769589873172507),(839,139104932872402),(840,9150449851754554531870),(851,8265136759850902552728),(858,115),(859,1139544861915750605),(861,7626953570371634206016490371997718),(863,16443531475),(864,16443531443),(866,15235440819),(868,16376414386),(869,16376283314),(870,7600923335263932129311),(872,309521584070535900715876286496),(873,13872496542212319518776),(875,9150449853955188408377),(876,16980582645),(877,16712114389),(878,16712114357),(879,16980549845),(880,16980549813),(881,13577312604387119996975),(883,1139540462124204220),(884,9150296712869919252510),(886,9150449851753615007760),(888,9150666030035837517881),(895,931005871429744064899861381174),(902,76473708761182573151494313),(903,436899197472727065),(907,15033909344),(908,1085497266461548689),(911,1139543211641512124),(915,127007486189713),(917,12214255649),(918,37783396393906147640672288),(920,138552290271310),(922,931005871429635980159749652510),(929,9335137998014946812064),(931,14351864145614343323654),(932,102816350814342),(933,14499438098204019736582),(934,14647012050793696149510),(935,14315123789751604543522),(936,5030631862445970836599073125040158),(937,11437373171306787553299),(938,15089733908562725388294),(940,279805884750272098667825020966),(941,279807093454649707523289243680),(942,118210990121095),(943,3547439),(947,3318037),(949,3449113),(950,3514649),(951,3547417),(953,139104932823213),(955,3383583),(958,3514655),(959,15705006261),(964,138554170064950),(965,139104932790456),(966,96718677800160054364004384),(971,19647258394225192691089440),(975,121510397894811),(978,139104932954332),(981,3449143),(984,3547447),(985,139104060448981),(988,138554170409056),(992,3547457),(994,2515308503280075497716417898545186),(995,465523393786755840861655188370248951742470),(996,114363102470279),(998,64986551913254707258335368),(1002,138555110015096),(1003,1121530461929537689),(1005,139103389278421),(1006,3514703),(1010,3449175),(1015,8560329705974532849870),(1020,11437373169657520209951),(1023,74960116241692341310070841),(1029,31435871654542306642878486),(1032,42041297796418856933272514776873041942),(1035,36574286124867380379582496),(1036,1531950),(1038,129208187412678),(1042,129206576603275),(1046,41210936217151951820151936521968410656),(1047,16913268832),(1048,1819518576525467666),(1049,64987511238522682488291475),(1050,1135033562148757543),(1052,4103505916690493054526937070523963172245274690),(1057,15168413909),(1064,15168348338),(1065,12281176081),(1074,134155586945236),(1076,139102986346653),(1078,1139535512979595432),(1081,118211795427478),(1084,34155991763780352463994912),(1090,19647258430245742634549270),(1095,15168381141),(1100,972895730905194643),(1101,9335137998014275797193),(1102,139102516641949),(1111,136904365793461),(1127,1117015867252736089),(1135,2398346975798534291481),(1136,16913317990),(1140,837749804301860922),(1142,1400667868462891030),(1144,927840490828922958),(1146,1080966172666748955),(1148,80273610948698),(1151,7822338331537795268742),(1152,36572404367797585294180384),(1156,1117015867454570701),(1160,139104060145845),(1161,1135006073687965820),(1162,7711662360801439039519),(1163,129208120189129),(1166,9150512907648506642489),(1167,9335151504415446753448),(1168,113262650408991),(1169,139104932872370),(1172,10552240204141474078742),(1173,8671014676764995207368),(1174,139104932954300),(1176,139103388999858),(1188,136903292051637),(1190,1017928976990388370),(1192,139103389049013),(1196,8265105217604838694970),(1200,139104932823228),(1217,65289410557456870878118033),(1231,11142342363015744405542),(1234,1085497266461343889),(1236,15705161806),(1238,1139543212648169641),(1240,124259176693906),(1241,309519768837001462063827255318),(1242,1139547610694869174),(1245,923349534779777160),(1246,9335156013513639256230),(1247,134156191064274),(1255,139102651064498),(1257,9150670557272549179526),(1263,8634085138376321482785),(1268,8265069192108703334433),(1270,1139547610694394013),(1272,127243907094936548807204902),(1278,8855486620552029077654),(1280,139104932921560),(1282,129208187412646),(1283,16108044400),(1289,16913399920),(1290,8671010163818981802118),(1291,14832804018),(1294,136903694655641),(1296,102266795728953),(1299,3383655),(1302,9150621011627119288416),(1303,9150621011629736509529),(1304,69518842983037269615321177),(1308,129206509478033),(1310,3449209),(1311,1445722007819452472),(1314,3088753),(1320,3383599),(1323,36574286124865180886564896),(1325,708176662587380121594640662619),(1326,29319698112917294823981078),(1327,3088695),(1330,36573843430029008950460454),(1334,8486322008206566809616),(1337,1020139065046356348182167224352),(1342,3547423),(1344,65289927304997659861041304),(1345,11142297321521979711530),(1347,11806425149669892284448),(1348,1080949679992873053),(1353,1523819),(1354,1008911880251637793),(1357,123708951281809),(1358,11437526296992653131814),(1360,118211527385238),(1366,1139543212648366288),(1369,851266649557827642),(1370,132506252337354),(1374,1135039612953682121),(1378,3514721),(1379,2892097),(1381,14362001441),(1384,2064570),(1386,1134987379708313724),(1391,29319845722916825407553568),(1395,3383607),(1396,36574286156372784414244886),(1397,1445722008624758840),(1401,16926990787607296603275286),(1403,284753715345052498618726211606),(1404,26599578080260235488083990),(1405,3383639),(1406,3088727),(1408,9150593984536427307062),(1410,1914087023150120998),(1413,14315123807345938333762),(1426,1085494517078286505),(1427,2941271),(1428,1917114),(1431,13208413754460270542886),(1433,13577312604388730609711),(1434,118211795427475),(1436,9150670557827942449320),(1439,3481969),(1444,1121523315305160857),(1445,127007553347719),(1446,6494024117452704669832),(1447,118211460325511),(1448,1116998273120780461),(1449,1035877396009836583),(1450,1035927975893524519),(1451,65289669010057027776749704),(1455,13872496542762679066649),(1456,114363102060679),(1457,36573843362457421347078166),(1462,13208332681418425950255),(1465,13872496541113814548536),(1466,1139543212648317098),(1467,132506923425997),(1470,1139544862318485724),(1472,279794095952431733781381193750),(1473,19647258430258388293386262),(1475,1008893187614048303),(1480,911200341589544643311241584688),(1483,1085491220020134095),(1492,127008694198473),(1493,65289853522512868277403784),(1494,972895730905194646),(1495,1013428127551529110),(1498,3449191),(1503,7084369463005371957271),(1514,114363102093451),(1516,9187577558973267247304),(1517,74961702814824861489430680),(1518,151046518514938761147261861910),(1525,123709555318944),(1526,123709823721632),(1527,139104060383445),(1529,1657439569421598768),(1532,1116998272919207993),(1535,118211594494102),(1537,819734300642893855),(1540,113262180294687),(1542,1013428676904624273),(1545,1302574),(1547,3579078226246335963158),(1549,1013430876196315281),(1560,29319698144468883111936022),(1563,131953878524016),(1566,1139539913509298381),(1570,26296202859679909463449626),(1572,7674534665130150518817),(1573,7084346956007787978896),(1575,12987070831177367224352),(1576,13577312604388730871887),(1577,26599578080272879938953242),(1586,55616491349509745386070151),(1589,1139543211641249949),(1592,123709823844433),(1594,74961702814824861019668632),(1596,10551929453568162258970),(1598,927841582420713503),(1599,6494033124652764766344),(1600,1585381974309830688),(1601,132506252337350),(1602,1013428127618302105),(1608,130307229155533),(1614,129206576603341),(1615,9298167906338033598497),(1618,1121523315976634537),(1621,4564077006535383658608659358941318),(1623,927847086958313519),(1633,1085491219281461295),(1636,123615100291544634567647238),(1638,7084401006900166336668),(1641,123708816728209),(1642,299615645461891771489036132384),(1643,596758433233301074223644999712),(1645,1044962122311327951),(1646,102265051635847),(1651,1950094376806318112),(1658,1139544860908806301),(1664,34155991687204313848217632),(1665,1139543212648267957),(1670,29319845722916825407553565),(1673,76473450479738993235148974),(1674,1013430876330262673),(1676,1139544862318485692),(1678,972895731106177177),(1680,1121528812326559913),(1692,119310904795334),(1707,1058460275534569670),(1710,127008761258150),(1713,96723215973969593341706272),(1714,1135043461982617789),(1716,281379259157627926092768140398049644469248166937772060),(1717,119311374639250),(1718,10551785325185745502233),(1727,123160135016604),(1728,112736502093620529255030818),(1732,127008023109713),(1748,571996609764109550677863374870),(1756,8523413684433464967302),(1760,11806425149670160793647),(1761,76171182131344440615600298),(1762,1040450824827379878),(1764,1040455773166624934),(1765,1612398074918617126),(1767,9335151502765642449052),(1768,8855274904080005603375),(1770,1008905284121591904),(1771,11031603344631304355874),(1773,11437499272096421175334),(1774,128107534688406),(1776,118211393167510),(1778,8486511180284925698087),(1782,1049465171377447046),(1784,129207784546474),(1785,927843788424085562),(1787,86871082917935),(1788,113260302041135),(1791,12617969311018801094687),(1793,62871706577752443885592712),(1796,837768498281513018),(1797,138550679658550),(1798,16912924726),(1807,864793393640513569),(1810,121510397894802),(1811,65289410570967669760229511),(1812,1139539913509134509),(1816,1116976276981891161),(1820,1085496716705276043),(1821,1139543212648366256),(1825,9298172441827256565916),(1827,53199082463666751790989448),(1829,65289927304997658451706002),(1834,12987016787981905813536),(1835,16912728094),(1836,1013431425616298014),(1839,13577348635934797389872),(1840,111225640025577860217970735),(1848,12483543070),(1850,15704768542),(1853,12483739702),(1864,1008925627905581208),(1865,14564319433),(1866,108202698242195238399959087),(1869,1022419930287661190),(1872,9150666051479267508390),(1874,8707921672960638042284),(1878,9298240006262598221958),(1884,124806650757288),(1886,13872496542763753201720),(1889,13208413754460270772262),(1890,8486430102296889712670),(1891,4464580488031405129753),(1897,8486430115490425069607),(1899,102264380407942),(1904,1008893188151312417),(1907,9150620988537844391975),(1909,11437373169657520111647),(1910,1008919576832639023),(1911,11806425149670160719904),(1921,9150688561780017922200),(1925,747805852612901954708832616486),(1927,123617129618052973334986786),(1934,1067482319538487503),(1942,1139539912234213546),(1943,1085496716705767594),(1945,1013428677307007121),(1950,117570471175457090184601610),(1955,14362001467),(1956,14362820694),(1959,1022632166377712273343293677590),(1972,1085495067438227601),(1973,614088082958482176057200468120),(1981,14942159963120948469778),(1984,1139543212648169648),(1987,1085495068646301872),(1993,931043344219167655751412285492),(2000,2064618),(2001,16913006656),(2002,108202661326189092844003375),(2005,1085494517682217105),(2016,1117005965338992671),(2018,75264635291046463315312792),(2019,1121528812259319953),(2021,927841589400092719),(2023,1085496717980688557),(2026,864770297587687455),(2039,279807093454708262015361998880),(2041,1080949679992332315),(2043,71335294236807155986841738),(2046,79170877382687),(2048,927843788423381039),(2055,963870381855465495),(2056,11843201539279130247199),(2057,7674768860558251925640),(2059,240186664156269352916145717279),(2062,76472675437228434505547921),(2067,66498483964537087903039633),(2069,55617266144289887205113992),(2070,76472675473257231524511897),(2071,1085494517749383337),(2072,888878731603387024313852297264),(2075,1612413468081176614),(2076,138554573144176),(2077,113643491624268673533354039),(2082,1121530463137374361),(2086,56825306493165181198278796),(2091,8265069192108837552161),(2094,6862891410292029530143),(2099,931005871798895159290219675704),(2100,1139535513248047272),(2101,16912613392),(2102,1080977170870698031),(2103,16644915320),(2104,15705358438),(2107,86445058939785592957034518),(2108,138554169868318),(2111,138548129161247),(2112,626472924513693461712236642456),(2113,6715299469140554866704),(2117,12483493912),(2119,98967590600794),(2122,9150422813660022513722),(2125,113255737843743),(2127,8855139800492855271457),(2130,76473450479738993033724076),(2135,1058470170803527819),(2136,7453326872378002735243),(2137,1581102),(2138,13825949774),(2139,16107651184),(2142,111225640025575111036100625),(2150,12483428368),(2151,9150666047630171045977),(2156,8486466127797655748697),(2162,15436562534),(2164,9150593984536695742522),(2167,13208765039629923311714),(2170,4543774792309250200227002211983496),(2171,8486367051903113371681),(2180,12886425664),(2185,16643981371),(2196,74962256293718157952106630),(2202,8744815161659289624774),(2203,1013430876934234265),(2209,534854175943384603354314457224),(2213,8265069192107898028065),(2218,864770298594459679),(2219,1008911880251195425),(2223,12952657951),(2224,12281569311),(2225,8855473083357954695207),(2228,1080977166776877137),(2230,7600923336367873310753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96012802904a9 0x1be2014c44d0c55 0x43c02c411794be 0x2a2484f85e8821f) (w 0xdd2119c9e1087a 0x7d40a0852702fe 0x313c192828c8283 0x28f43f986f90bd2)) (q (w 0x31143bc877708ba 0x3e463c8c5314ba 0x260437881cf0493 0x956508894b13de) (w 0x313c19284630519 0x1fcc37c86fb0bd2 0xa843bc8777147a 0x42da13fc1b514ba))) (q (q (w 0x146441940bd817a 0xa66001874c851b 0x1d52002c0030009 0xc41c42b78006) (w 0xaee0018b0a8573 0x1d2a160c0030e8d 0xc66442dd8006 0xc2e00185a485ff)) (q (w 0x3cf2188c0031ef5 0xc10643158006 0xcd6001852e841b 0x137a196c0030659) (w 0xc28a43418006 0xe001832e868f 0x1fcc09581870bd1 0x35b43bc87770ed6)))) (q (q (q (w 0x73c1b480e711be 0xcbe21a9036830f 0x16ea129c3f104a5 0x61415a4351835e) (w 0x56e0d7815a856b 0x60a00ac00d0029 0x334712418386a2 0x6de1bd81b686a3)) (q (w 0xd5e54a863f037d 0xc1c15dc2c10575 0x40aa183c3490da6 0xbbc174891308ea) (w 0x261c01980690132 0x327c0e681cf10e2 0xd6e46e81bb13ce 0x1041ad858717d5))) (q (q (w 0x21cc0dd8ad50eba 0x30a1adc1c5112e 0x34c0d680231aca 0x334255840c8047) (w 0x21c44c380690046 0x279c64f81cd039e 0x158402085870b1a 0x6ec1ad851917fe)) (q (w 0x71444b887311ba 0x30e1b586ba8047 0x119400b85b90669 0x4b409585e90bda) (w 0x1243d7876d158a 0x39c0e483490542 0x5c0b78002838b 0x4b40da85e90bda))))) (q (q (q (q (w 0x7243b6877d158a 0x1d9c418400381ce 0x4ac054853101a2 0x83200bc3250392) (w 0x6c2dc8463060e 0x6d42f485ed02de 0x1da43b787770ffa 0x1bec1a58325002e)) (q (w 0xc41f87af16be 0x15ec0e480e7038a 0x28042a589fc8007 0x2a622182be802f) (w 0x235a068c6011299 0x73c4c3412b8a46 0x305c001412d91ba 0x117c160834682df))) (q (q (w 0x5ac2d684bd003a 0xcc19c401d80f6 0x36402041c58216 0xb0682e88c0857f) (w 0x7261f681c900d9 0x7260e483e72115 0x2572183c09f1111 0x4740e4817507ce)) (q (w 0xc96300823a82eb 0x72418381bd0619 0x396460d41bd82ea 0x39620e4c5830182) (w 0x6f40e485f7181a 0xfb40ba81830376 0x7440598df882eb 0xfac07281751dc2)))) (q (q (q (w 0x89465540b387da 0xfa41f3834f0632 0x4040858543142e 0x17dc06683310122) (w 0x2cc0bac5870bf6 0x6ec05984fd0376 0x42c00a821c8307 0x6f43218148837b)) (q (w 0x7f401d83890f9a 0x5260dd80b305de 0x11d40348aa111fd 0x31fc04c80a103de) (w 0x69c06c81430266 0x51c2b04133882e 0x109482683a7018a 0x404069801100ce))) (q (q (w 0x1a40224011801a 0x14d41a880410866 0x69c2b085651306 0x51c0bf8e02808b) (w 0x1160d3804500c6 0x6741a884330145 0x5140a185610266 0xe0c008804501b2)) (q (w 0x5476b4045882e 0xe0c00880450216 0x5240dd80b3082e 0x3192008c3e70196) (w 0x103406640458216 0x5340478095016e 0x23e06b81010f9a 0x6b40bf8bd50199)))))) (q (q (q (q (q (w 0x5402f814d0346 0x35c022808f0442 0x2cc1f3837f0706 0x4417481490376) (w 0xf1c1ea837e802b 0x52400882e9002a 0x450c5d585608023 0xf9c0e18716802b)) (q (w 0x1c840c840458306 0x440c183e71142 0x389a008c06d008a 0x2e1a022c58b0216) (w 0x23e85981830022 0x1b40e683e72199 0x461f68011011e 0x1b600883f30c0d))) (q (q (w 0x161c89b80eb02f5 0x2945a8408f8eba 0x54049818d0a22 0x4468e81e702a2) (w 0x1b401981b90012 0xfcc0d283f9011e 0x24e0dd811307ee 0x25605084af0131)) (q (w 0x12b42558ff70119 0x3372046c009000e 0x254046809b00d2 0xfe404980631376) (w 0xcc0dc83f307ee 0x44c0d2808f00da 0x164067406d8376 0x23e1538134811b)))) (q (q (q (w 0x24003811d0301 0x6ec1f981b908da 0x24e03681130022 0x28e86681dd2211) (w 0x1b40ef809f07e6 0x2d5a036c0930022 0x19c020800b0892 0x17ec54a406780d2)) (q (w 0x1b400881bb1892 0x17d401a835e80d3 0x6ec0348195050e 0x65201ac06d0022) (w 0x1b400881bb0bf6 0xd7c0ce804480d3 0x36403340458bea 0xcc0e281510296))) (q (q (w 0x1a40858045152a 0x1b400881bb006a 0xd42fd82d0806b 0xd603680110376) (w 0x404a022d0f713b9 0x18c1688a950066 0x1b400881bb0b0e 0x4741434035806a)) (q (w 0xd40ca806782be 0x17da01ac06d0022 0x2a540df858706be 0x1b400881bb050e) (w 0x57a034c03508ee 0x1a40198195023a 0x19a019c06d0022 0x157a034c06d0022))))) (q (q (q (q (w 0x2442fb835f06a2 0x52c01a800901b2 0x6ec03485870216 0x42c2c380150066) (w 0xcc00481bb00d2 0x1c4433a89de802b 0x26ec00387410046 0x2c1528421095a)) (q (w 0x2540e2815104d2 0x52c06c875d0082 0xb440ca80330216 0x6ec0088a95006a) (w 0x10cc066806d002a 0x6ec085814b01b2 0x2a5416881950066 0xd4008806d002a))) (q (q (w 0x1a670f87168067 0x24e008806d002a 0x8e011871322ad 0xb44003809307a6) (w 0x1b400a81950216 0x1d0401140938022 0x24c256810b000e 0xcc01a806302fe)) (q (w 0x440368015032a 0x5609689e6800f 0x14e2011c4330989 0x4ac4f040338ad2) (w 0x1b6289855c806b 0x2eba049c6db0d95 0x6ec6424027804e 0x2de08086768167)))) (q (q (q (w 0x17e42fb84f50181 0x17341a180cc818b 0x27c56880a3018a 0x4423680110376) (w 0x31651c85068147 0x3b5c0f280ff029d 0x76c30380c5016e 0x23406791090e2e)) (q (w 0x41c003801110e6 0x44da046c6b50146 0x161c5688043019a 0x10e05181bb011a) (w 0x6ec01c849115a1 0x28c2c380430022 0x10e008804300d2 0x93c02f80cd0351))) (q (q (w 0x23602181bb02f2 0x1d240bb80d30519 0x6540218007087e 0x52003c01105a2) (w 0x2348ab83d30e26 0x1c00882d1152a 0x38e46e1408d8086 0x68c06683cf091e)) (q (w 0x23406c811f096a 0x5e40ca81bb0516 0xb44003805f0086 0x10a046c011152a) (w 0xb44003805f2162 0x68a051c011152a 0x5205bc0d70796 0x33431883d30e22))))))) (q (q (q (q (q (q (w 0x9a41e180d90866 0x3c01d8b4d0136 0x2dc04689df0502 0x1c0bc8a9500be) (w 0x10c008819505a2 0x3641e140158376 0x2641be82690866 0x10204cc03b0136)) (q (w 0x364029809b8882 0x6a40d1811b019a 0x28c04c800f079e 0x17c04680b7002a) (w 0x10c0dd800702f2 0x4454a82d1032a 0x1c0918066800f 0x2cc04f400f8022))) (q (q (w 0x25c200ac007001e 0x10c00a84ef0552 0x5600880071186 0x54461915522d9) (w 0x540df85270022 0x6ec007809f0b0e 0x6fa007c0070022 0x8440a085871e66)) (q (w 0x3c00380110376 0x161c06685f6802b 0x44007821100a7 0xfcc00a80070376) (w 0x9b404a40078086 0x4634287a4801f 0x159a00ac4330199 0x3952021c5650402)))) (q (q (q (w 0x16d42ec405f8572 0x1cfc1d982d480cf 0x295c3fe86cf0f82 0x15d4889408d8bda) (w 0x26628689d4812b 0x3d3a051c4cb19ad 0x2ce42088370f62 0x153a05bc6010489)) (q (w 0x28f43d587e50186 0x32e24483c88187 0xc9c3f280c30131 0x16ac4eb40998fca) (w 0x27544ba87bb0f1a 0x3d1c07c8af70132 0x1bec52f8dda8133 0xdac0e040c38c6a))) (q (q (w 0x35e49f88a913aa 0x3ae49a839112d5 0x107207fc4cb0651 0xd2c2f6845d0042) (w 0x2b9c56285511bfe 0x1efc08885c302da 0x1e3417088850f6e 0x3462010c36b0776)) (q (w 0x2fa080c6e107be 0x18dc1ed40bf85ce 0x82085c9a7135e 0xadc40240218ade) (w 0x1cc44d04111845e 0x2b4208dc0850227 0x12e4091cb29016e 0x4b60168b288257))))) (q (q (q (q (w 0x21ca099c409110d 0x1647a4414381c2 0xb6a0a2c0e101f2 0x14e42e7842304f2) (w 0x31ac4348eb8828f 0x31ac4348e088293 0x14e42e58b288297 0x3a4c054414d8246)) (q (w 0x2a62e9819f04d6 0x257487484cb0119 0x19241718f870d62 0x24d44b580a90296) (w 0x81438f8128811b 0x15ac09383b30a12 0x56c1c8888509da 0x1b5c12980f9011a))) (q (q (w 0x3d2400f83fb126a 0x6bc4a9896b029a 0xab45f7408d8246 0x138c13582bd0316) (w 0x236390808c8247 0x3a4c5928123098d 0x48e29c844d04a2 0x2682046c08d15a1)) (q (w 0x536046812b003e 0xf042ba813301ad 0x26840a380991e92 0x27544ba895b0256) (w 0x266046814d127e 0x336c2b482310185 0x4ba061c5391b92 0xf0481d85e108c6)))) (q (q (q (w 0x27541b588f7138e 0x10242cd8886825f 0x10141db812f09da 0x2b143db883705aa) (w 0x35c3fc87af15ce 0x2642ff80c31e92 0x4ac4d086970c32 0xc144ba89d506d6)) (q (w 0x2344ad814d127e 0x1b44019900e8133 0x2644eb83bb1366 0xdac4ad812b1342) (w 0x25d44ea814d127e 0xf046184033811a 0x3e1c21a84cb138e 0x192459282e3205e))) (q (q (w 0x35c0548869211e 0xfec0918f49201e 0x4ac4d081af02fa 0x53449f897512b6) (w 0x36242f64099811a 0x11342b48c83138e 0x10d423040a98a72 0x271c17f8c830fc2)) (q (w 0x3bac01081690036 0x2a47a4900f18f2 0x1ddc5738afb158a 0x275c3c687b70f7e) (w 0x24fc1b580330132 0x256c4ba89d5029a 0x23447b89c91342 0x1024366401b8256)))))) (q (q (q (q (q (w 0x860d7859120ae 0x1a4278841117b5 0x6ec00383570042 0x6e0d7812b0036) (w 0x255a010c3150e9d 0x14e48744033a2c2 0x6c85b408d8ad2 0x2a68b090b48133)) (q (w 0x6d472a801d047d 0xa8c3bc87f50fb2 0x25742698b29028a 0x239c4b589350dae) (w 0x2a439086b512be 0x6d200ed0b50132 0x1eec3bc82d5073a 0xdac59481450546))) (q (q (w 0x744ad89d5127e 0x1ad409686b50152 0xa60148538803b 0x84a04cc01f0039) (w 0x514151827f0fea 0x24d436b895d011a 0x26400e895f12d6 0x102046c6b5005a)) (q (w 0x1c8404640c39472 0xe7416a408d9652 0x130c15181b50f76 0x271c0148f490782) (w 0x256c0168601028a 0x2ca44ea836b13a2 0x7404c808d127e 0x6e88486b50036)))) (q (q (q (w 0x1ad40d7802d00d1 0x9c200dcb290036 0x18045028d5d057e 0x18417c401d89aa) (w 0xa8c3dd402989ca 0x25ac2ec895c80c3 0x8244cf8906811b 0x151c19983188133)) (q (w 0x50468a828681af 0xb640f141238376 0x4be0fa84908257 0x1cec2f9867b0635) (w 0x3af437d86cf0ad2 0x1eec3de8a3d167e 0x1852099c6370802 0x4c6f041458e1a))) (q (q (w 0x87c5f68c74828f 0x17441eb811d03f2 0x26b436f8392829b 0x5240a7cb7d219a) (w 0x255c12280cd00ea 0xdfa0bbcad11652 0xfec0be83e105c6 0x5dc00f893502f3)) (q (w 0x2ca40808359035e 0x7c4ab417795a2 0x2bec2d5860f126a 0x17643fe87f30f82) (w 0x177c0bb8f4921d2 0x43941ac8ad11652 0x5140a541778036 0x2ca40bb895d0ba2))))) (q (q (q (q (w 0x7c019414b95a2 0x162c44c8ed68067 0x67c00a8b4f049e 0x2b4408f8b29019a) (w 0x28f46b482d4802b 0x1ff43fa82d30f82 0x239c4af8e5510f2 0x34c813852882ef)) (q (w 0x255c0d5824f11d2 0xdfc12b803b02ee 0x7c400a902d203a 0x4ac43e90cd023e) (w 0xcc49a86d70006 0xad45688b2902aa 0x23d431b88e712be 0x256c2d785b10296))) (q (q (w 0x6c872835902b6 0x7c6ff89348077 0xabc3f9895715f6 0xec7a490e90bb2) (w 0x6c87283590bbe 0x16bc2d8814b11ea 0x2e4201dc15b12b6 0x4cc3de83b3167e)) (q (w 0xb6442986d7080a 0x43941ac811d10ae 0x34e56885d10036 0x20442b4812f0b7d) (w 0xcc49a86d701f2 0x25742e880d31e92 0x16c40a588f50076 0x56c568895b0b5e)))) (q (q (q (w 0x1dc0a7403b86b2 0x5c406680e50292 0x2ca400f83f5048a 0x5e433e411d95a2) (w 0x2ca40d78101023a 0x4761ac815b15a2 0x4ae00f916102e1 0x43bc2b2412f835e)) (q (w 0x1bec4028569045e 0x3d45138a3d05fe 0x2e0c3db87bb01c2 0x4bc33e8a2105aa) (w 0x1ad408e89d10c6e 0x6c87283591526 0x1c8447b839d0742 0x403c5108b8281eb))) (q (q (w 0xe7407a812b0cfa 0x6bc01d87210742 0x3d63f985d88077 0x2df43a086bf1a25) (w 0x28fc200411d8cfe 0x2ddc04d80428257 0x2fc42b807512ae 0x3d2443e887307f6)) (q (w 0x6d463c80e101ce 0x19fc2d587b70eee 0x314205fc935035e 0x1b3c33d9067148a) (w 0x259c31b873f0e82 0x17a097c96312d6 0x15dc2bc8b3f158a 0xb5409587bd0f7e)))))))) (q (q (q (q (q (q (q (w 0x4ba02fc4d30c6e 0x922095c957019a 0x4ac097cf4921d2 0x257c2ef805f0766) (w 0x24d4549895b12da 0x258c4b589670066 0x13ec2f9412b92ae 0x1d40608041219a)) (q (w 0x1d0439f86850dbe 0x2ca406681330766 0x37cc1eb85be8267 0x3d2407c843915f2) (w 0x255c095895d0266 0x258c4b6896b035e 0x4ae4b38033126a 0x21f484a81870005))) (q (q (w 0xe4b588e712be 0x52626e82d91a01 0xb0c0328825042d 0x35fc3ed8513166a) (w 0x177c59480150bae 0x2cd406b401580c6 0x141c28986df139e 0x2ca451c8063002a)) (q (w 0x1964f887ba802b 0x5486640d7950e 0x4bc00ac6370292 0x25ac4af85df0006) (w 0x35b2001c93512b6 0x21f42ca88df046a 0x3402097c8e712be 0x9c16c805518e2)))) (q (q (q (w 0x4bc1eb858710ae 0x18dc49a80d31142 0x259c095800312ba 0x1b5c4b58b29017e) (w 0x1ad401d89630066 0x1012001c01b12da 0x1edc1908f931b02 0x1de43bb8885147a)) (q (w 0x3d2463c8c4501f2 0x2fc4b386370006 0x2ca401989350dae 0x239c4b5896d12c6) (w 0xec35a801b12be 0x11c220831c8007 0xce30187db04d6 0x102023c46f0c25))) (q (q (w 0x2ddc220813d013a 0x2ab2019c0330086 0x2a2023c67f008e 0xf84666401f803e) (w 0x19fc17382b11672 0x84150409d82fa 0xe6c1da83b705ae 0x23dc8b4805f1a02)) (q (w 0x8631b87211392 0x3d2404a843918a5 0x1c5c1eb81332116 0x433404e90b70042) (w 0x21403a807b01ca 0x2a4c5688b29216a 0x7c73d8a2106b2 0xec001801b21ca))))) (q (q (q (q (w 0x384019900e8043 0x16ac3db8777036a 0x1d605986fa80bf 0x2b4400a860b1c62) (w 0x18dc5108e7b0e42 0x2f74442401586b2 0x161c02a84ea80f7 0x5438b8873175e)) (q (w 0x182c07090e515a2 0x1c8473d8a2100f6 0x42dc03d900f003e 0x39ec510802100be) (w 0x2b441ac8721003e 0xec00d80031652 0x19fc44d86128007 0x2af432e8ab4802b))) (q (q (w 0x1c8c568401f89da 0x110411440038006 0x10c439809a8043 0x18c5d680408077) (w 0xe00191088087 0x17e00181af00d1 0x17c86682eb2115 0x71c0e581af0072)) (q (w 0x1c1a001d1090006 0x10202fc6dd070e 0xb5c20240698dca 0x4d419b407b86ce) (w 0x29400140958022 0x429414f82b08137 0x10204ecd1316ea 0xb430240a98c96)))) (q (q (q (w 0x34e8af8956817f 0x4ae06987211241 0x2a6a097c24708d1 0xfa473d4133886a) (w 0x52636d87d6826b 0xf74393889d0081 0x4d407c892920ee 0x3940958601187a)) (q (w 0x11f43028ad107d6 0x4d407c812b0ade 0x4d405f89c6826b 0x3d2435a872113aa) (w 0x52e28d80d0826b 0x227400e806b0012 0x180461e83eb013a 0x2acc3028ad103e6))) (q (q (w 0x1c3c07587132116 0x4ac0d783fd0bbe 0x4d44ad8f4907d2 0x1ac05f895c80d7) (w 0x66a035c6b5026a 0x14e430285e3122e 0x294095806b089a 0x2fe0b189ae80d7)) (q (w 0x102075c90909a9 0xa644e80290e4e 0x2b440c8860107ba 0x4d603587210c0a) (w 0x4d438b81cd2199 0x28209ac3eb00d6 0xc9427b82e901d2 0x1b840fe81650772)))))) (q (q (q (q (q (w 0x7340848865219a 0x1c5c0c883dd113a 0x1804052872115a2 0x6ec0d783e90c0a) (w 0xfac09a806b000e 0x180404e8ad08143 0x2861f580a10c0a 0x1c4c5688ab30051)) (q (w 0xb040e6885707fa 0x180403581af12ba 0x4004050895b1652 0xfac07280a1035e) (w 0xa435a812c8053 0x1ae10781108053 0x312050c2371b95 0x1ac582410990e6))) (q (q (w 0x18dc1a6807f0f5a 0x439485b835916aa 0x5b40b483a10366 0x446390871b0cc2) (w 0x426c03980c52199 0x3e47a4860b10e6 0xfac072872101c2 0x1aa062c3e90c0a)) (q (w 0x187c03f80790606 0xd645aa8637069a 0x1eac5da90e5216e 0x44406281b50ef2) (w 0x394302866107d2 0x1c8438d802907d6 0x392062c3e91cf6 0x44639083eb1ffa)))) (q (q (q (w 0x2cba096c0291399 0x131c21a8551164e 0xf041ee889d0866 0x42dc56883590322) (w 0x4b411b8085216a 0x1c56580f90222 0x39405283e90e56 0x316062872107d6)) (q (w 0x446052803315a1 0xbc41bf412da01e 0x19fc1ee81010bde 0x39ec568815b02fa) (w 0x4b4604413587d2 0x1c8401483e901c2 0x4f4197855c825b 0x2b445aa8013013a))) (q (q (w 0x2ddc072811121ca 0x3d241e0847c829f 0x1de45da812b029e 0x39409a812d036a) (w 0x29401483e907d6 0x4b606286050e42 0x2b44866867f0c59 0x1c5c09681cd0256)) (q (w 0x832062c0c50c0a 0x215a096c34b063e 0x4d603986351ed2 0x8dc03f812d0699) (w 0x8c6e840498092 0x187c407875f1506 0x3cb461e82770bfa 0x18dc56880430912))))) (q (q (q (q (w 0x8dc052896b12ce 0xa44b183eb01ca 0x3d24073887d10e6 0xfa4062893501f2) (w 0x3940d7900101c2 0x10a096c0c507d6 0x104220806300ae 0x42541b7816e8087)) (q (w 0x25ac473895f10fa 0x30f43ed804280af 0x1ec402481b4829f 0x16a4046415b94fa) (w 0x53c7a490e90a9e 0x1ff4407861f0bfa 0x2b4402b815b0fd6 0x2944ae86b512b6))) (q (q (w 0x15e4b180e5046e 0x18dc0d7812d2002 0x394052896b12ce 0x258c1f4893507d6) (w 0x2363028029018a 0x2ba41bf836103ed 0x4b656886cf0dc2 0x4b44328f1d0e79)) (q (w 0xf7444e81fd0866 0xfac072823715a2 0xa44b189670c6e 0x3e405280d512d6) (w 0xfa449a80071596 0x23416081cd10ae 0x34c06281af12ba 0x3d22046c605018a)))) (q (q (q (w 0x24d407080f90222 0xa404680c507d2 0x35409a805681ab 0x24d401483eb01ca) (w 0x34c04680c507d2 0x3e045684057818a 0x39480082f509e2 0x15c0e683eb10ae)) (q (w 0x234062895d035e 0x113c0d040578c0a 0x390c09285630b8e 0x50423984fd0b0e) (w 0x16542338f4903d6 0x24d402b80e101f2 0x14c7a4408d87d2 0x3e42ca8467011a))) (q (q (w 0x14e1f4893500ae 0x1de443e87ab072d 0x256c56880b903d6 0x203c30f822f1006) (w 0xfac072823702b6 0x239c33080570d6a 0x25ac31b83e9126a 0x259c0298963014a)) (q (w 0x5d2029c0d30052 0x403c305846709fa 0x23602b83e91cf6 0x1cfa03ac36f00e9) (w 0x3d24205802700aa 0x15a42ba86cf009e 0xdbc03a80b31d7a 0x23402b81eb2116))))))) (q (q (q (q (q (q (w 0x1c8456883e91cf6 0x43941ac863700a6 0x13e09590b70052 0x3e041bf84151221) (w 0x19fc0be81450ad6 0xfa42768e7b15a2 0x14e052804f00ae 0x514834891106fd)) (q (w 0x2b4433f817d048a 0x15c1f480531cf6 0x3022027c0a5009e 0x8dc763908b03d6) (w 0xd6431b83eb01ca 0xa487290b715a2 0x1cac0038acb00ae 0x6c2029c3e9009e))) (q (q (w 0x1d0c3d986130826 0x14c56880758cfe 0x13c0dd80570052 0x1d8a014cb29014a) (w 0x92a027c08705ba 0x14e451740538996 0xa473840578ad2 0x21e18c86c88053)) (q (w 0x131a046c6371d8d 0x85c8944047808e 0x31615982f68167 0x8ea069c2b30555) (w 0xacc6dc40d58566 0x446159891481cb 0x272092c2b31d49 0xacc121409d8566)))) (q (q (q (w 0x4b615982268257 0xc92064c2b30191 0xacc08e41358566 0x58e0038aca823b) (w 0x59685b808d2115 0x1c22014c3ed0051 0x39c2034c64b00d2 0x304c001c0290006)) (q (w 0x1b5c06b895282d3 0x25ac31b8029068a 0x2fcc26340d7846e 0x299441e8435167e) (w 0x58c4ac903b02db 0x8dc16780d7000e 0x254c36b863702d2 0x25744b1896712d6))) (q (q (w 0x44220b7c029068a 0x18dc4f841718052 0x1eec1a28b5521ca 0x1c8485b836b150e) (w 0x5d60b4817102de 0x439431b816d0df5 0xdac1a282cf16aa 0x58c2b78721216e)) (q (w 0x5bc0b481750e2e 0x16ca0b6c35902e2 0x8dc06b8a83073e 0x2a1c3db8a51059e) (w 0xdac85b816921ca 0xa643e940d782e2 0x1ec43ee84870ea6 0x20c407880d0932))))) (q (q (q (q (w 0x1d645978721009a 0x25c40868637046e 0x25f44bb898103b2 0x136014895311d6) (w 0x255c6e0839b1539 0x210421c87c10f62 0x18dc11b903b14ca 0x439485b856f06d6)) (q (w 0x35c0038163009a 0x20e330816d02d2 0x12642b685730575 0x299407980fb00fa) (w 0x28b421c880b1d2a 0x27744f08de51346 0xdac04188fb13b2 0x35c0038163009a))) (q (q (w 0x5a40b68661068a 0x28c2f0404d86b2 0x273c135407d8ade 0x4c1a480150602) (w 0x1c5a019c03301c2 0xd14019803700fa 0x1edc573836b0cfe 0x5c42d587bf158a)) (q (w 0x142c1a54033809a 0x33411b8b6d023a 0x13404e85fd21ca 0x3e944d1408382d2) (w 0x20c01b807d13ba 0x2b9c5138ac50066 0x16ac1b587b70f7e 0x2742fe867f068a)))) (q (q (q (w 0xd640b8804d02d2 0x11e27880468067 0x13401980290c0e 0x40417988f08107) (w 0x1be2051c9e92296 0x1f0441b83ff02ae 0x28c7d2880f144e 0xdac0b1817d058a)) (q (w 0x42d421c8a648147 0x8dc0518e3b0c6a 0xdac014856f21ca 0x1c5c04e85fd02c6) (w 0xcc02681690106 0xce568835902e2 0x1360dd84910071 0x2b44b3806b1d85))) (q (q (w 0xd2c1cf80190096 0x294411b8a831202 0x10143db8a2715ce 0x1f0404b401986d6) (w 0x20e61b8637150e 0x20c00c82cf216d 0x5c41b58661046e 0x312a00cc16921ca)) (q (w 0x37418e874303da 0x19fc0a287b31672 0xcc014801902fa 0x59200ccad10006) (w 0xe12041c237067e 0x1dc53290cd0ad2 0x20c85a86370872 0x42dc0b8836b046e)))))) (q (q (q (q (q (w 0x640b4816321ca 0xcc03a80330006 0xd6456880190376 0x27b450e848a8007) (w 0xce06680948033 0x1d664e84ab0021 0x640c785d50021 0xa1c669815e8033)) (q (w 0x13602685990242 0x1de0dd82df0245 0xa041c44f0155 0x2b1c03e4003814a) (w 0x2b1403e40978b56 0x21f42ad8da88147 0x38408380d1212a 0x9041a28059021e))) (q (q (w 0x1ad430080290036 0x902055c96b0006 0xc014801b1826 0x31c10e40d78d6a) (w 0x26fc3648b4b104a 0x18d436784cb01aa 0x40ec37c85ed12ae 0x43a451e8ac5026e)) (q (w 0x2ac3dd87bf006e 0x1b5c4b3895d150e 0x2741a2802912a6 0x2ae001860101ae) (w 0x9402c810f0259 0x10d407240c78c02 0x37607081030aa2 0x16cc1cd839f0f2d)))) (q (q (q (w 0x38c5024107859e 0x41c3dd8231147a 0xdac85b8717150e 0xdc300809d02e2) (w 0x6c12080d7018e 0xd1400186b50052 0xc01683590156 0x352055cad10d6a)) (q (w 0x18040748a0504ca 0x2d441318468818f 0x37206ac1510672 0x8c406a80e10bba) (w 0x2bf406e40e3868a 0x37c31a81512076 0x15bc14d80e3140a 0x58c0dd860103c2))) (q (q (w 0x3761b58345018e 0x344072802b0f5d 0x38407e81030696 0x6c120823101aa) (w 0x31c05581bb0052 0x1ad406b8601013a 0x21a015c3450006 0x54409280fd137a)) (q (w 0x3a8406f82250446 0xa400d82410056 0x27406380ab0376 0xc35a80d70c02) (w 0x37438b402b868a 0x274014801b0482 0x1c07580d70c02 0x5c435a80030156))))) (q (q (q (q (w 0x3f406c814a810f 0xac1b0815102a6 0x27940eb81e10536 0x9040758171010e) (w 0x1c0dd80290036 0x180404e80c70156 0xd1400186b501ae 0x2b4435a8003005a)) (q (w 0x63c034870a8007 0x19343f78ca48037 0xe05280028057 0xef2034c0770175) (w 0x2ca203bc3af0196 0xcec3d240038006 0x1d6c3df867b158a 0x19ec7f740879dde))) (q (q (w 0xecc4b0892d0b6a 0x129c1df4087810e 0x235c04388c6813b 0x102043c8c3119a) (w 0x155c01f40a58886 0x2ae2068430807f 0x39ea049c5170125 0x389419b40038006)) (q (w 0x85436440bb9ad6 0x133c1c040cb842e 0x172c06940d18972 0xa404d8e7081a7) (w 0xa41fb80028053 0xa605d868e8007 0xa04dc3990005 0xf3400140d7861e)))) (q (q (q (w 0x376141800281b3 0xa06fc28b0005 0xeac00140e38e92 0x3f61d8800281d3) (w 0x9ea081c3d30005 0x26c18441078136 0x4761f78002821f 0xa091c8190005)) (q (w 0xeb4001412587e6 0x52e1f38002825b 0xa0a8c3a30005 0xc5c0014157874a) (w 0x5961e8800282bf 0x3c2a0b4c8af0005 0x2524001416d8136 0x5c64a8800282df))) (q (q (w 0xa0bac09b0789 0x42bc00141779d36 0x5ee436800282f3 0xa0c0ce290005) (w 0x26c29641839f9e 0x62e3bf8002830f 0xa0c6c91f0005 0x188400141918966)) (q (w 0x67667a80028337 0xa0d0c3770005 0x7ec00141a38ce2 0x69e04d8284834b) (w 0x122001c2a90005 0x26c0ad40498136 0xdac62280368137 0x75473a80cf0602))))))))) (q (q (q (q (q (q (q (q (w 0x56e8378001051e 0xa606781a30051 0x68e4ea87131431 0x3e820d4c1870889) (w 0x20448e41ad8052 0x3e43d88eeb034e 0x69e36d8bd88103 0x10020d7c5011295)) (q (w 0x296c4ea41b1a022 0x267c54182028367 0x32bc09141b9859e 0x6fe042891c837b) (w 0x5b614a8dd702d9 0xa42028c38d00a1 0x131c2658cc309e2 0x5b477741c18246))) (q (q (w 0x1ee167807b133e 0x266105809911d5 0x3f20b6c795020d 0xdbc08b41c38cd6) (w 0x9f2076c0ed0aea 0x2bac202411781b2 0x5e62478178838b 0x2efc0ec85711861)) (q (w 0x15244bb810d10fe 0x3b4c1f28882821b 0x167c23d8e468393 0x5940bd848b092e) (w 0x36636c8dcf01b2 0x36408181c30e79 0xcc06580e30126 0x24e36c8585136a)))) (q (q (q (w 0x152c13782bd21e9 0x544840838f092e 0x3405d816f0c22 0x1b644da80330126) (w 0x3f402d80e2801b 0x1cf40cb86690cd6 0x1b641038103033a 0x48a006c00d0b0a)) (q (w 0xd84840405b9bf2 0x8cc3088a8701d2 0x1ddc3db87f30176 0x5542158177036a) (w 0x48c04386d9001a 0xdc086805b0b0a 0x26d40198353032a 0x152c2b4813e801b))) (q (q (w 0x420439f838f0b6a 0x65409180870db2 0xcc308815102de 0xcc00680090176) (w 0x19ac3cf80fc801b 0xe3c39e80d702de 0x1e2c2a5833702f6 0x4f202dc5850db2)) (q (w 0xcc02d800d1d22 0x1adc090400d823a 0xcc02d800d010f 0x392006c6d9023a) (w 0xce0918601088e 0x2cfc049c1990c9d 0x2a1c3dd87bd147a 0x104019825f059e))))) (q (q (q (q (w 0x1b3c36f867b0d0a 0x2fe4091873f0e82 0x66c08c40d9817a 0x28b202cc60100b2) (w 0x3a6167822b0332 0x193c2c98a310389 0x3a433d873b0d9e 0x3a61d981030366)) (q (w 0x1ddc16780cd01b2 0x2cfc3dd8a3d0f6e 0x16412f8a870f7a 0x345fc86b5017a) (w 0x24a02cc123032a 0x1cfc3a086cf0cf6 0x1edc3bb82cf01d2 0x1ef459f87bb147a))) (q (q (w 0x6545fc825f150e 0x16401280cd0246 0x16635a80bd001a 0x15443f580811f95) (w 0x28540728231086a 0x1ad409186010482 0x4dc8364081806e 0x2fe412f8355105a)) (q (w 0x1bec4d74093832a 0x154457d8837010a 0x28142708635086a 0x5c40c0800b048e) (w 0x24c30082410102 0x16401b8353119e 0x345fc86b50246 0xe4c281400b832a)))) (q (q (q (w 0x55c4d6889b0cea 0x1d0475c86df0d7e 0x33468181a116fa 0x268a02cc67f048a) (w 0x21444189a10e1e 0x236c0c3852a8103 0x21d446688bf1d8a 0xdc05b80810e46)) (q (w 0x48c0ca800b00b2 0xb2005c00d0d6a 0x3b4c0c940818d6a 0x1adc3678735010a) (w 0x2042b480c10dfe 0x1c54387bb147a 0x40c10240938246 0x144c33d821f0e82))) (q (q (w 0x17dc26583130dc6 0x1ef459f80930be6 0x27c65780cd150e 0x2fe40058081000e) (w 0x1d02049c123001a 0x19fc0a2824502f6 0x340668093017a 0x21405f40938016)) (q (w 0x2140e4409f8dd2 0x2a1c3db8ae71f96 0x335446d40bfa0da 0x27c05f88d711a6) (w 0x53204fcbf9195e 0xe41438191113a 0x3ae41768204817f 0xf6412e89110ba2)))))) (q (q (q (q (q (w 0x116c3d9817b1672 0x27c33f8145048a 0x24c01b8353017e 0x34091800b0102) (w 0x184543400b823a 0x26ac49d89af001b 0x90409181bd0006 0xc08940618d6a)) (q (w 0x2c72b800b0127 0x27e2c48b808017 0xa247e2818d0941 0xc4d440c18db2) (w 0x4940058e750016 0x96c09083368017 0x24aa06cc6d902c2 0x171417e84270c9a))) (q (q (w 0x3a6300816901ba 0x27744f28a2d13e1 0x43609189411bca 0x16a09bc8ed0691) (w 0x622043c6d9010e 0x2bc503843b0602 0x16d464080aa827b 0x15ec5b940ab812a)) (q (w 0x21040558bf9130a 0x25dc073809b0ffa 0x230c43f893712fa 0x48c35a811d0192) (w 0x355c13a40ab8016 0x146400b817f0aaa 0x48c08e80c90026 0x23c5404017812a)))) (q (q (q (w 0x47400b861102a2 0x1be475e8056802f 0x2a84220913480af 0x3cb42eb80410e76) (w 0x1b2c6e7801302ae 0x4740d980570d9e 0x9643a04057939e 0x40c07e866b0cde)) (q (w 0x51c2e4408f80ae 0x6d204ac9cf08b2 0x6ac3a880732106 0x15c047815502ee) (w 0x32405e89cf012a 0x15e00b8123023a 0x392c08c817f16c1 0x1b04362873f04c2))) (q (q (w 0x2cca047c15f023a 0x19ec0d5833d0cf2 0x1f6c0bc867301c6 0x15c0a8812d011e) (w 0x43451e87b70eee 0x1ef459f80c90f76 0xb3c08e80171ac6 0x2f40558123017a)) (q (w 0x2c08e801717f2 0x131401084c6802f 0x2a0202bc0910043 0x15c28989cf0afa) (w 0x5e005811d002e 0x21fc4bb870f12e9 0x47401b80579186 0x167c24d8d38811f))))) (q (q (q (q (w 0x24605d85330012 0x54449682bd1e39 0x161402d80910c22 0x5c005811d136a) (w 0x357409780e480b7 0x21440c084590886 0x47409186011262 0xd2c2d48b528123)) (q (w 0x2b142a781af0bd2 0x1efc5738afb147a 0x25601b87b70f76 0x458c38781051d8d) (w 0x252c4488a1113fe 0x358c54382c511ae 0xd4c01b8355012a 0x11440184095919e))) (q (q (w 0x5e40c080e303d2 0xc6300809102e2 0x23c02d8bf90129 0x2c018811d0246) (w 0x8dc046405b802e 0x24dc4c0897d130a 0xc44418408d90fe 0x22342a78525014e)) (q (w 0x8dc86c81c511a6 0x6bc1a4834b1dce 0x2bec51e876b0132 0x1eec3bb8a5115ce) (w 0xd4c1678a870f6e 0x24601b8bf9011a 0x1cc0d4813310d5 0x235c4a588911422)))) (q (q (q (w 0xdc02d80870122 0x1ad408e8123002e 0x5e00580310e46 0x6dc49681571e5d) (w 0x4c6ee405b8cfe 0x19fc3098aad002a 0x12140a889ce8027 0x16c00984e904d6)) (q (w 0x3b9c26640138062 0x3e0466b82c5129e 0x25c46d40158cfe 0x16e33f88bf119a) (w 0x13c4431870f10c1 0x13c466b4015802a 0x1cc00a88951096 0x19fc467805700b6))) (q (q (w 0x81200acbf9006e 0x2e5c30987190ba2 0x116c00a84ed0ad6 0x5c33f801301a2) (w 0x2c08e81230062 0x4ea00bc0cf002b 0x152c6e28e910d4e 0x474060838f04c6)) (q (w 0x4c2043c1170016 0x2ea40b38121013a 0x5c36c80870c76 0x253a043c00b002a) (w 0x21ec4a58941065a 0x25635a81231286 0xd4c01b8057027a 0x5c04380150246))))))) (q (q (q (q (q (q (w 0x3dac0934097823a 0x21c04b84f90c76 0x21e00b80150016 0x248c347815f0175) (w 0x5c04380150c06 0x149419587c4812f 0x3b416382cb1bfe 0x13340d88575030e)) (q (w 0x27bc4838a1122c6 0x24446b894b1122 0x21c04b8bf9011a 0x5c01b87230246) (w 0x1842043c6b5023a 0x12ec299896102a2 0x3643228e930b3e 0x2c0438017045a))) (q (q (w 0x1c3c7d58860811b 0x62c21d845703d2 0x48c039817d015e 0x24fc38789408123) (w 0x474048809790f6 0x21c01b80151cea 0x246005811d002e 0x29e21484430229)) (q (w 0x14cc39f81510d95 0x49c05385a31e06 0x23404884f90a12 0x2360058017002a) (w 0x3041c7826b1a41 0x8b406c8169111e 0x21c00b800b023a 0x21e00a808d0c06)))) (q (q (q (w 0x26c32b87fd00cd 0x56483784570602 0x48c35a80af20e2 0x233c02b8e75012e) (w 0x23400a8353006e 0x15e08e8087002e 0x1ad421d81a920dd 0x13e4263843503aa)) (q (w 0x5c01b808700ae 0x1c8c005811d002a 0x65402680be802b 0x22c0054015802a) (w 0x48c04f9038802f 0x2144061404d8982 0x284c8358b810602 0x15e017812300e6))) (q (q (w 0xb42bf808f012e 0xd4c01b82410c02 0x2c08e8015002e 0x5e00a8fa10d6a) (w 0x48c00b80d31f41 0x3e8a00bc0150016 0x20d42664087802a 0x3834091802f059e)) (q (w 0xba046c11d0117 0x54046408f81ce 0x395c00b8087017a 0x174469408d802a) (w 0xb3c0458875117e 0x17609183531426 0x5408e8087011a 0x19a403b408d802e))))) (q (q (q (q (w 0x125435784c50852 0x13347e384f1058a 0x1cc017883520d6 0x3e84267811d0246) (w 0x2340438e0d1cae 0x54005811d002e 0x48c0648fa0802f 0x1c9c8354077823a)) (q (w 0x474039809500ae 0xb430081230016 0x214405240578d6a 0x47409180e301ca) (w 0x35c13381e8811b 0x11444d8881d09c2 0x120c004c08d0012 0x18040bc80570306))) (q (q (w 0x1dc1a98fa10016 0x2c08e8017002a 0x90483c4057810e 0x15e35a801500ae) (w 0x66c2fe80a10381 0x9343fe880f13a6 0x2384835809b1c72 0x48c03986b50246)) (q (w 0x22c05e8e0d00ef 0x5c02b8087002a 0x382a045c00b023a 0x54045860b011e) (w 0x22e00a8fa1023a 0x154c5b680b100d5 0x1fac40784c7086a 0x2bcc278807f00f2)))) (q (q (q (w 0x238441a906b0136 0x48c03986b5023a 0x54330805d1c1a 0x22c1a9803700ae) (w 0x2c08e801717f2 0x14c263405d810e 0x1ebc21a87b9158a 0xc043fc8137003e)) (q (w 0x1f5426080af0aea 0xd4c02e8789009a 0x2fe400a808b006e 0x47400b8057010e) (w 0x2e00a8e570016 0x2c00a81c7005d 0x49400a8e57010e 0x5600189ae8017))) (q (q (w 0x182005c14b0015 0x24b200bc123037e 0x152c245817b0d0e 0x69a00fc00b143a) (w 0x41b4091402f8852 0x1edc1b1807a809b 0x1ff43948ce680a7 0x15bc39685e9102e)) (q (w 0x1260248c7880af 0x1ad4091877715ce 0x12341de405d81f2 0x66c5a480411d5a) (w 0x2c2c68639004a 0x4d2030c6b50c02 0x3a40158df10152 0xebc36d80610246)))))) (q (q (q (q (q (w 0x102015c9b50c02 0xac2bf82fb013a 0xae30083af0db6 0x6f41678adf1dd9) (w 0x24b41d98123009a 0x1d400886850b6a 0x161400f8569031e 0x24c72b40118016)) (q (w 0x8c83540618022 0x10c244812300e6 0x163401780110016 0x395c015800b00c2) (w 0x1f246f6402f8022 0x63c02084c70e16 0x41ac0a48a390866 0xb3c80b807306c2))) (q (q (w 0x48c00588351426 0x3e8c4178e0d006e 0x44030802f1cae 0x1df402440118056) (w 0x48c3cc879d0f56 0x3e8a015c0f90d6a 0x37c2017c1bd0062 0xcc059804101be)) (q (w 0x1804012819b0fb6 0x3e400b40258d6a 0xdc01886b50482 0xc40918fcb004a) (w 0x32408d40178022 0xdac00640258246 0xdc07c81230346 0x9040178017004a)))) (q (q (q (w 0x5c70680110d6a 0x2162006c0171426 0x38485e803b1472 0x203c513809b1042) (w 0x32bc0a785fd0c3e 0x25f411b86370016 0x176200bc1230d6a 0x1fac3fe8dff0b52)) (q (w 0xdc07c856f0136 0x25f44ba8017004b 0x1ad449b8977130a 0x5e008800d0246) (w 0x2145738ed30695 0x3f041b58a870f6e 0x18c0368042805f 0x21bc3118a39086a))) (q (q (w 0x3b9c04d8073101e 0x1ad400581231406 0x28e44e780428067 0xd2c1a48a6d0602) (w 0x2a1c03987b715ce 0x53c2fe803306d6 0xce091800b005e 0xa5c03c831102d9)) (q (w 0x2cfc04c81b90332 0x1eec3de8a51021a 0x3f041b58a870f6e 0x1512024c123059e) (w 0x1e645da8623086a 0x1865018ee71506 0x267c039802314d9 0xdac54387b714a2))))) (q (q (q (q (w 0x3cb4244827700c2 0x1240a7803b0bfa 0xcc07080ef10e6 0x3400886610016) (w 0x8e0918017059e 0x405c02e802b00a5 0x280c4878ee713ca 0xae09182cf13ee)) (q (w 0x2734024c5af0bb1 0x1745628c7913ba 0x2a1c3db87bf0eee 0x8c01b802b06d6) (w 0x5c008800d0cc2 0x16f407f40238246 0x32c44f882502ba 0x10c36f811f166a))) (q (q (w 0xe2a015c00b0106 0x2b7c0358043853a 0x16bc0b5821b086a 0x132c0da80b9098e) (w 0x11fc23e837306e2 0xac01b8b0119aa 0x1fc60180791472 0x48c16786610d6a)) (q (w 0x18dc4a0894311c6 0x444010402b929e 0x2c09188730076 0x16dc185402181c2) (w 0xee3fe88410bb2 0x1ac10d84350085 0x3bbc03c8311098e 0x136c26c803b0f82)))) (q (q (q (w 0x11fc1b983710996 0x2c0407880f719aa 0x31f40158021006e 0x24fc4a3894f0c6e) (w 0x8c47189431282 0x198435a8017059e 0x1c8c008800d0246 0x8631b8064802f)) (q (w 0x234c46d8a87046e 0x5c46188bf0d22 0x5e091800d0022 0x9542d7805d01e9) (w 0x27444f089ff006e 0x2f44a58a11219e 0x2382011c6b511ae 0xdac54388350042))) (q (q (w 0x38347d181230346 0x440068023002e 0x5fc4d6400d823a 0x24b43d2801f02f6) (w 0x2da008c67f0b0a 0x4c01240178062 0x26144be8975037a 0x1ad4091893712ee)) (q (w 0x860068011002e 0x268a00ac0110029 0x16ac04287bf0146 0x547e5867f06d6) (w 0x560918059006e 0x8e039804710dd 0x2b14775807d1bc9 0x16ac3db87bf15ce)))))))) (q (q (q (q (q (w 0x5d2012c67f06d6 0xdcc1b887ff0526 0x16d466b89ad15be 0x40c44e874104d6) (w 0x19fc391889f0202 0xae4a188e30022 0xecc2428d7f0e81 0xac0c285bd1a1a)) (q (w 0x24fc4a080170cfe 0xae00880131602 0xb1416689a510a9 0xdc01180250056) (w 0x48c01080150026 0x3400880170cfe 0xdc0098058802b 0x54461869100b6))) (q (q (w 0x46c008c00d0022 0x123c47c40158246 0x1a0c79786750106 0x5e005908f01ba) (w 0x19d4041848f15a9 0x244c06e86831e5e 0x14413980170e26 0x5e005858d143a)) (q (w 0x32010c2ed1349 0x848354017802e 0xe1c03983b90d06 0x5c267841b071a) (w 0x3400a800b0246 0x5e0088e570022 0x4ac24181790011 0x48c3008183002a)))) (q (q (q (w 0x4248354009801a 0x48c03b807301c2 0x440068e0d0016 0x3600a80170012) (w 0x15c3fe804913ad 0x3e41b5809b15e6 0x238470686b50246 0x48c41788350346)) (q (w 0x2400680371f46 0x4472b80170022 0x7c2c24009823a 0x44c208907e801b) (w 0x166400681230006 0x2ce2001c0090016 0x48c33f8145018a 0x46040800b07ae))) (q (q (w 0x3e4091802f0099 0x460be8010802b 0x2c09183d71fa9 0x42a00bc0091f46) (w 0x1b9c36783b3010a 0x2a842828c910d6e 0x17cc05e802f01c2 0x48c2c380cd05ca)) (q (w 0x2c1eb86b5005a 0xdc0088014803f 0x2435a802d003e 0x48c08d80170006) (w 0x13aa008c1231f96 0x2f402a80330286 0x2c2c38013004e 0x1bb42d0884c8027))))) (q (q (q (q (w 0x3e4039886114da 0x5040098015806e 0xb4005812307ae 0x4a479940138d6a) (w 0x2c0ff84ef193a 0x44009812320fe 0xe0048003002e 0x48c00583d71805)) (q (w 0xe00480031c1a 0x3600585990019 0x1e4c0878219020d 0x2b400282990f46) (w 0x2a0c1a5807100de 0x24043db8a5115ce 0x3434888db072a 0x2c1eb884f059a))) (q (q (w 0x230c45c80090cc2 0x1ad412088d3046e 0x395c0918003117e 0x2a001c11d0006) (w 0xc465740058032 0x2c9c6ff40098246 0xc44117850f0c3e 0x1ad4787821b100a)) (q (w 0x8dc5b1836506da 0x74a006c0f90246 0x2b146ff87c70b52 0x3e4410882915f6) (w 0x12742c78a828023 0x4472f86a1052e 0x1fc03c800d0592 0x48c2b780f90c6e)))) (q (w 0x19fc01e8740801b 0x11400691568023 0x23ac4bc89770012 0x1426b81630cc2) (w 0xe40818011006a 0x3c00e40098006 0x6c00b140a 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1917106),(1,129205502459936),(2,139104932946077),(3,1761313),(4,626468692535310901579019116575),(5,152),(6,41210936229538908626878422669866442888),(8,76473450479737893656182817),(10,337598327631360851255437476940781059309599),(13,9335174024611533095065),(20,139104932937954),(26,8855446067260836151329),(27,14362787926),(28,105563720744993),(31,1139547611097522391),(32,14228750536),(34,8486511185786645037089),(39,23575307996200166655868934),(47,136904768397465),(51,12987503189936136970272),(52,9187491972435854737441),(90,7896026205551422775430),(99,74962256311735307656568879),(103,1917143),(106,5030572429837740257951814373261448),(109,15705317591),(117,9150643533480996839638),(129,16980091037),(139,1139547611030438069),(142,183),(145,46),(146,159),(156,15200626059232449781792),(160,123708950945945),(165,193),(173,9150639002938903887898),(177,704545),(178,16980091053),(179,1139547610426384600),(184,16980394165),(185,75264635322574959376261330),(190,139104395567159),(192,139103993348269),(199,136903761952921),(207,139103053611165),(210,1139534411521564825),(214,16712024290),(234,15704965174),(284,7261716728910819203424703360581662),(286,15704752156),(288,1058472916629209118),(327,1916992),(373,123705595469969),(401,1121520013012082833),(416,247617025176164644919093821456),(476,117659825176744),(491,139103321661585),(516,132506251927705),(555,15705309280),(572,1139547607003398312),(619,9150593972440189042721),(639,257522661221303457866307723295),(768,15772475619),(769,15705358563),(776,139104932741298),(840,9150449851754554531870),(858,115),(876,16980582645),(917,12214255649),(943,3547439),(953,139104932823213),(1020,11437373169657520209951),(1029,31435871654542306642878486),(1047,16913268832),(1057,15168413909),(1174,139104932954300),(1263,8634085138376321482785),(1280,139104932921560),(1302,9150621011627119288416),(1330,36573843430029008950460454),(1337,1020139065046356348182167224352),(1345,11142297321521979711530),(1354,1008911880251637793),(1378,3514721),(1395,3383607),(1439,3481969),(1457,36573843362457421347078166),(1570,26296202859679909463449626),(1770,1008905284121591904),(1778,8486511180284925698087),(1787,86871082917935),(1835,16912728094),(1840,111225640025577860217970735),(1850,15704768542),(2000,2064618),(2001,16913006656),(2041,1080949679992332315),(2046,79170877382687),(2072,888878731603387024313852297264),(2077,113643491624268673533354039),(2082,1121530463137374361),(2103,16644915320),(2219,1008911880251195425),(2230,7600923336367873310753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2574519 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x98c06a80b502a5 0x5c46ea800d048e 0x180407580c70302 0x1c0dd800b0246) (w 0x40c0088005152a 0xd02006c0030072 0x2cfc73086a1093a 0x13fc21b87ad0ada)) (q (w 0x28b4405834b16c6 0x276400680451bca 0x240e7836b059e 0x1cac54a808901f2) (w 0xd400284d702c6 0xc01c81030022 0x12c02740098246 0x3cc21c875f1506))) (q (q (w 0x2d8c532884101f6 0x15bc11b86372076 0x23344698691059e 0x2445c88c30482) (w 0x1426b8011006a 0x1ad401c81230206 0x58c3958a950112 0x267d180058006)) (q (w 0x240e78005105d 0x160028e570006 0x1a41918df722d9 0x47400281bb0246) (w 0x45b2004c0030072 0x2c091808505d6 0xc01c811d000a 0x340a0800a801b)))) (q (q (q (w 0xc01c811d000a 0x40c40a08238801b 0x236c11b82cf0c6e 0x234c46e869111ae) (w 0x2400688c30482 0x1cac0028409034a 0x6ec0038039023a 0x2c35a81230006)) (q (w 0x3fcc09c828e8007 0xc043fc8c4515ce 0x14d40b98611006e 0x192c0cf80411086) (w 0x63c00d8a0106c2 0x1dcc0b2892d0962 0x45c36c904508f2 0xc7d081230016))) (q (q (w 0x5f482283b8800b 0x191402f86d9007e 0xc0028fa10016 0x1430181ac800b) (w 0x1600181d50006 0x1600280031ce9 0x29ca003c003051d 0x1ebc5738ac500ce)) (q (w 0xdc18087f90ade 0x33c000845706d6 0x14001800720de 0xc7d0800303aa) (w 0x608e80031cea 0xc4ef871d22ad 0x16640b340018002 0x5747fe40058016))))) (q (q (w 0xc091815b047a 0x4002800b07ae 0x2c0fa81a4800b 0x7540148014800f) (w 0x1c002860301b6 0xc005812307ae 0x39d40018fa10002 0xc7d040058006)) (q (w 0x40dd8039034a 0x49408e80050016 0x296 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h59 h61 h95 h97 h109
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z822,Z4155,Z822,Z822⟩,(R (R Z1629 u31 31) u64 64),Z2525⟩,⟨⟨(R u7 Z318 7),Z3926,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1057,Z1852,Z2782⟩,⟨⟨Z542,Z4006,Z542,Z542⟩,Z1235,Z2058,Z3113⟩,⟨⟨(R Z669 u109 109),Z4075,(R Z669 u109 109),(R Z669 u109 109)⟩,Z1430,Z2253,Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z903 82),(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R Z404 u71 71),Z3945,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1107 82),Z1929,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z564,(R Z4024 u109 109),Z564,Z564⟩,(R u18 Z1293 18),(R u34 Z2119 34),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z717,(R Z4104 u109 109),Z717,Z717⟩,(R u61 Z1466 61),Z2272,Z3553⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,Z950,Z1777,Z2670⟩,⟨⟨(R u65 Z447 65),Z3965,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1166 95),(R (R Z2005 u111 111) u119 119),Z2947⟩,⟨⟨Z604,Z4041,Z604,Z604⟩,(R u82 Z1334 82),(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z780,Z4121,Z780,Z780⟩,Z1514,Z2342,Z3619⟩⟩,⟨⟨⟨Z277,(R Z3908 u109 109),Z277,Z277⟩,(R u82 Z997 82),(R u34 Z1810 34),Z2700⟩,⟨⟨Z512,Z3982,Z512,Z512⟩,Z1214,Z2039,Z2998⟩,⟨⟨Z625,Z4058,Z625,Z625⟩,Z1394,(R (R Z2219 u111 111) u123 123),Z3352⟩,⟨⟨Z796,Z4137,Z796,Z796⟩,Z1546,Z2446,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z4159,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u95 Z1634 95),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z353,Z3931,Z353,Z353⟩,Z1065,Z1881,Z2793⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,Z1260,Z2064,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z694,Z4079,Z694,Z694⟩,Z1437,Z2257,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),(R u98 Z1736 98),Z2630⟩,⟨⟨(R u1 Z414 1),(R Z3951 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1115 82),(R u98 Z1938 98),Z2904⟩,⟨⟨Z575,Z4028,Z575,Z575⟩,(R u18 Z1303 18),(R u34 Z2131 34),(R u61 Z3184 61)⟩,⟨⟨Z721,Z4109,Z721,Z721⟩,Z1478,(R u61 Z2282 61),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z961,Z1781,Z2680⟩,⟨⟨Z455,Z3970,Z455,Z455⟩,Z1186,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z612,Z4045,Z612,Z612⟩,(R (R Z1364 u31 31) u59 59),Z2170,Z3318⟩,⟨⟨Z784,(R Z4125 u109 109),Z784,Z784⟩,Z1530,Z2367,Z3639⟩⟩,⟨⟨⟨Z288,Z3913,Z288,Z288⟩,(R u82 Z1007 82),(R u34 Z1815 34),Z2732⟩,⟨⟨Z519,Z3986,Z519,Z519⟩,Z1222,Z2043,Z3010⟩,⟨⟨Z630,Z4062,Z630,Z630⟩,Z1400,Z2223,Z3432⟩,⟨⟨Z810,Z4142,Z810,Z810⟩,(R u127 (R u95 Z1586 95) 127),(R (R Z2458 u47 47) u64 64),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4163,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1643,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z392,Z3936,Z392,Z392⟩,Z1074,(R (R Z1899 u97 97) u109 109),Z2802⟩,⟨⟨Z554,Z4014,Z554,Z554⟩,Z1271,Z2089,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z704,Z4087,Z704,Z704⟩,Z1442,Z2262,Z3517⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3848,(R Z164 u2 2),(R Z164 u2 2)⟩,Z917,(R u98 Z1742 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u1 Z424 1),Z3957,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1126,(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z593,Z4032,Z593,Z593⟩,(R u82 Z1319 82),(R u34 Z2137 34),Z3196⟩,⟨⟨(R u7 Z729 7),Z4113,(R u7 Z729 7),(R u7 Z729 7)⟩,(R Z1498 u125 125),(R u61 Z2295 61),Z3579⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3899,(R u65 Z226 65),(R u65 Z226 65)⟩,Z966,Z1791,Z2690⟩,⟨⟨(R Z484 u2 2),Z3974,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1192,Z2017,Z2966⟩,⟨⟨Z616,Z4049,Z616,Z616⟩,Z1369,(R (R Z2195 u47 47) u59 59),Z3324⟩,⟨⟨Z788,(R Z4129 u109 109),Z788,Z788⟩,Z1535,Z2371,Z3661⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3917,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u82 Z1011 82),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z525,Z3994,Z525,Z525⟩,Z1226,Z2047,Z3071⟩,⟨⟨Z634,Z4067,Z634,Z634⟩,Z1407,Z2230,Z3445⟩,⟨⟨Z814,Z4146,Z814,Z814⟩,(R u127 (R u95 Z1594 95) 127),Z2479,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3813,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u18 Z894 18),Z4167,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u34 (R u1 Z1663 1) 34),Z2594⟩,⟨⟨(R Z400 u71 71),Z3940,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1087 18),(R u34 Z1911 34),Z2878⟩,⟨⟨Z559,Z4019,Z559,Z559⟩,Z1282,Z2106,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z713,Z4097,Z713,Z713⟩,Z1447,Z2268,Z3539⟩⟩,⟨⟨⟨Z176,Z3860,Z176,Z176⟩,Z937,Z1763,Z2653⟩,⟨⟨(R u65 Z440 65),Z3961,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1151 u31 31) u55 55),Z1958,(R u61 Z2919 61)⟩,⟨⟨Z598,Z4036,Z598,Z598⟩,(R u82 Z1328 82),(R u98 Z2152 98),Z3223⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z4117,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,Z1503,Z2331,Z3615⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3903,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z971 18),(R Z1796 u97 97),Z2695⟩,⟨⟨Z498,Z3978,Z498,Z498⟩,Z1202,Z2025,Z2992⟩,⟨⟨Z620,Z4054,Z620,Z620⟩,(R u95 Z1379 95),Z2205,Z3333⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,Z1540,(R Z2378 u109 109),Z3683⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3922,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1025,(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z531,(R Z3998 u109 109),Z531,Z531⟩,Z1230,Z2054,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z652,Z4071,Z652,Z652⟩,Z1424,Z2240,Z3463⟩,⟨⟨Z818,Z4150,Z818,Z818⟩,(R u127 (R u95 Z1599 95) 127),(R (R Z2485 u111 111) u128 128),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z823,Z4156,Z823,Z823⟩,(R (R Z1630 u31 31) u64 64),(R Z2537 u97 97)⟩,⟨⟨(R u7 Z319 7),Z3928,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1058,Z1854,Z2783⟩,⟨⟨Z543,Z4007,Z543,Z543⟩,Z1247,Z2059,Z3117⟩,⟨⟨(R Z670 u109 109),Z4076,(R Z670 u109 109),(R Z670 u109 109)⟩,Z1432,Z2254,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z906 82),(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z405,Z3946,Z405,Z405⟩,(R u82 Z1109 82),(R u98 Z1932 98),Z2897⟩,⟨⟨Z565,Z4025,Z565,Z565⟩,(R u18 Z1296 18),(R u34 Z2122 34),Z3177⟩,⟨⟨Z718,Z4105,Z718,Z718⟩,(R u95 Z1474 95),Z2273,Z3559⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3866,(R Z190 u66 66),(R Z190 u66 66)⟩,Z951,Z1778,Z2671⟩,⟨⟨(R u65 Z449 65),Z3966,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1178 u71 71) u119 119),(R (R Z2006 u71 71) u111 111),Z2948⟩,⟨⟨Z605,Z4042,Z605,Z605⟩,Z1337,(R u98 Z2161 98),(R Z3228 u125 125)⟩,⟨⟨Z781,Z4122,Z781,Z781⟩,Z1516,Z2343,Z3620⟩⟩,⟨⟨⟨Z281,Z3909,Z281,Z281⟩,(R u82 Z998 82),(R u34 Z1811 34),(R u61 Z2705 61)⟩,⟨⟨Z513,Z3983,Z513,Z513⟩,Z1215,Z2040,Z3001⟩,⟨⟨Z626,Z4059,Z626,Z626⟩,Z1395,(R Z2220 u123 123),Z3384⟩,⟨⟨Z797,Z4138,Z797,Z797⟩,Z1547,Z2448,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z4160,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u95 Z1635 95),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R u7 Z362 7),Z3933,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1069,Z1882,Z2794⟩,⟨⟨Z547,Z4011,Z547,Z547⟩,Z1265,Z2065,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z701,Z4081,Z701,Z701⟩,Z1438,Z2258,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z912 82),(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u1 Z415 1),Z3952,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1119 82),(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z588,Z4029,Z588,Z588⟩,(R u18 Z1306 18),(R u34 Z2132 34),(R u61 Z3186 61)⟩,⟨⟨Z722,Z4110,Z722,Z722⟩,Z1479,(R u61 Z2284 61),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3895,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z962,Z1782,Z2681⟩,⟨⟨Z459,(R Z3971 u109 109),Z459,Z459⟩,Z1187,Z2011,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z613,Z4046,Z613,Z613⟩,(R (R Z1366 u31 31) u59 59),Z2174,Z3319⟩,⟨⟨Z785,(R Z4126 u109 109),Z785,Z785⟩,Z1532,Z2368,Z3641⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3914,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1826 98),Z2733⟩,⟨⟨Z521,Z3987,Z521,Z521⟩,Z1223,Z2044,Z3013⟩,⟨⟨Z631,Z4063,Z631,Z631⟩,Z1401,Z2224,Z3434⟩,⟨⟨Z811,Z4143,Z811,Z811⟩,(R u127 (R u95 Z1588 95) 127),(R (R Z2459 u47 47) u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3799,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 (R u65 Z862 65) 82),Z4164,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1644,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z395,Z3937,Z395,Z395⟩,Z1076,(R (R Z1900 u97 97) u109 109),Z2804⟩,⟨⟨Z556,Z4016,Z556,Z556⟩,Z1274,Z2093,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z706,Z4091,Z706,Z706⟩,Z1443,Z2265,Z3521⟩⟩,⟨⟨⟨Z172,Z3849,Z172,Z172⟩,Z922,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u1 Z426 1),Z3958,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1129,(R u98 Z1949 98),(R Z2911 u128 128)⟩,⟨⟨Z594,Z4033,Z594,Z594⟩,(R u82 Z1322 82),(R u98 Z2145 98),Z3220⟩,⟨⟨(R u7 Z735 7),(R Z4114 u109 109),(R u7 Z735 7),(R u7 Z735 7)⟩,Z1500,(R Z2298 u47 47),Z3602⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3900,(R u65 Z227 65),(R u65 Z227 65)⟩,Z967,Z1792,Z2691⟩,⟨⟨Z486,Z3975,Z486,Z486⟩,Z1197,Z2019,Z2968⟩,⟨⟨Z617,Z4050,Z617,Z617⟩,Z1370,(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨⟨Z789,(R Z4130 u109 109),Z789,Z789⟩,Z1536,Z2374,Z3665⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3918,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1012 82),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z528,Z3995,Z528,Z528⟩,Z1227,Z2051,Z3091⟩,⟨⟨Z643,Z4068,Z643,Z643⟩,Z1412,Z2231,Z3452⟩,⟨⟨Z815,Z4147,Z815,Z815⟩,(R u127 (R u95 Z1595 95) 127),(R (R Z2482 u111 111) u128 128),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3816,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1666 1) 34),Z2604⟩,⟨⟨(R Z401 u71 71),Z3942,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u18 Z1089 18),(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z561,Z4020,Z561,Z561⟩,Z1285,(R (R Z2112 u97 97) u109 109),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z714,Z4099,Z714,Z714⟩,(R u61 Z1454 61),Z2269,Z3540⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,Z938,Z1765,Z2654⟩,⟨⟨(R u65 Z441 65),Z3962,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1156,Z1959,Z2922⟩,⟨⟨Z599,Z4038,Z599,Z599⟩,(R u82 Z1329 82),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z777,Z4118,Z777,Z777⟩,Z1504,Z2332,Z3616⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3904,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z981 18),Z1799,Z2696⟩,⟨⟨(R Z509 u66 66),Z3979,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1210,Z2028,Z2994⟩,⟨⟨Z621,(R Z4055 u109 109),Z621,Z621⟩,Z1381,Z2211,Z3335⟩,⟨⟨Z793,Z4134,Z793,Z793⟩,Z1541,(R Z2379 u109 109),Z3684⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3923,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1048,(R u98 Z1840 98),Z2753⟩,⟨⟨Z532,Z3999,Z532,Z532⟩,Z1231,Z2055,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z666 u109 109),Z4072,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1427,Z2242,Z3464⟩,⟨⟨Z819,Z4152,Z819,Z819⟩,(R u95 Z1600 95),(R (R Z2486 u111 111) u128 128),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3774,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z824,Z4157,Z824,Z824⟩,(R (R Z1631 u31 31) u64 64),(R Z2538 u97 97)⟩,⟨⟨(R u7 Z320 7),Z3929,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1059,Z1867,Z2787⟩,⟨⟨Z544,Z4008,Z544,Z544⟩,Z1248,Z2060,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z671,Z4077,Z671,Z671⟩,Z1433,Z2255,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),Z2623⟩,⟨⟨Z406,Z3949,Z406,Z406⟩,(R u82 Z1113 82),(R u98 Z1936 98),Z2898⟩,⟨⟨Z571,Z4026,Z571,Z571⟩,(R u18 Z1297 18),(R u34 Z2125 34),(R u61 Z3182 61)⟩,⟨⟨Z719,Z4107,Z719,Z719⟩,(R u95 Z1475 95),Z2274,Z3560⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3868,(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,Z1779,Z2678⟩,⟨⟨(R u65 Z450 65),Z3967,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2958⟩,⟨⟨Z607,Z4043,Z607,Z607⟩,Z1341,(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨⟨Z782,Z4123,Z782,Z782⟩,Z1525,Z2344,Z3632⟩⟩,⟨⟨⟨Z282,Z3911,Z282,Z282⟩,(R u82 Z999 82),(R u34 Z1812 34),(R u61 Z2708 61)⟩,⟨⟨Z517,Z3984,Z517,Z517⟩,Z1217,Z2041,Z3003⟩,⟨⟨Z627,Z4060,Z627,Z627⟩,Z1398,(R (R Z2221 u111 111) u123 123),Z3417⟩,⟨⟨Z805,Z4139,Z805,Z805⟩,Z1552,Z2453,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3791,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z4161,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u95 Z1637 95),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z372,Z3934,Z372,Z372⟩,Z1070,Z1888,Z2795⟩,⟨⟨Z548,Z4012,Z548,Z548⟩,Z1267,Z2076,(R Z3123 u128 128)⟩,⟨⟨Z702,(R Z4083 u109 109),Z702,Z702⟩,Z1440,Z2259,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z914 82),(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u1 Z420 1),Z3954,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1120 82),(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z590,Z4030,Z590,Z590⟩,(R u18 Z1308 18),(R u34 Z2134 34),(R u61 Z3187 61)⟩,⟨⟨Z723,Z4111,Z723,Z723⟩,(R u95 Z1484 95),Z2285,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3896,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z963,Z1789,Z2682⟩,⟨⟨Z460,Z3972,Z460,Z460⟩,Z1190,Z2014,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z614,Z4047,Z614,Z614⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2191 u47 47) u59 59),Z3321⟩,⟨⟨Z786,(R Z4127 u109 109),Z786,Z786⟩,Z1533,Z2369,Z3642⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3915,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1827 98),Z2736⟩,⟨⟨Z522,Z3988,Z522,Z522⟩,Z1224,Z2045,Z3015⟩,⟨⟨Z632,Z4064,Z632,Z632⟩,Z1403,Z2226,Z3437⟩,⟨⟨Z812,Z4144,Z812,Z812⟩,(R u127 (R u95 Z1589 95) 127),(R (R Z2460 u47 47) u64 64),Z3733⟩⟩⟩,⟨⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R u82 (R u65 Z864 65) 82),Z4165,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1646,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z398,Z3938,Z398,Z398⟩,(R u18 Z1081 18),(R (R Z1903 u97 97) u109 109),Z2805⟩,⟨⟨Z557,Z4017,Z557,Z557⟩,Z1277,Z2094,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z711,Z4093,Z711,Z711⟩,Z1445,Z2266,Z3524⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,Z926,Z1746,Z2647⟩,⟨⟨(R u65 Z434 65),Z3959,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u7 Z1135 7),(R u98 Z1950 98),Z2912⟩,⟨⟨Z595,Z4034,Z595,Z595⟩,(R u82 Z1323 82),(R u98 Z2148 98),Z3221⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4115,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1501,Z2329,Z3613⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3901,(R u65 Z237 65),(R u65 Z237 65)⟩,Z969,(R Z1794 u97 97),Z2692⟩,⟨⟨Z489,Z3976,Z489,Z489⟩,Z1199,Z2020,Z2969⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,(R u95 Z1372 95),Z2198,Z3327⟩,⟨⟨Z790,(R Z4131 u109 109),Z790,Z790⟩,Z1538,Z2375,Z3671⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3919,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1021,(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z529,Z3996,Z529,Z529⟩,Z1228,Z2052,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z646,(R Z4069 u109 109),Z646,Z646⟩,Z1413,Z2233,Z3458⟩,⟨⟨Z816,Z4148,Z816,Z816⟩,(R u127 (R u95 Z1597 95) 127),(R Z2483 u111 111),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3817,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z901 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z402 u71 71),Z3943,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1094 18),(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z562,Z4022,Z562,Z562⟩,Z1288,(R (R Z2115 u97 97) u109 109),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z715,Z4101,Z715,Z715⟩,(R u61 Z1457 61),Z2270,Z3542⟩⟩,⟨⟨⟨Z185,Z3862,Z185,Z185⟩,Z940,Z1768,Z2655⟩,⟨⟨(R u65 Z443 65),Z3963,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1157 95),(R (R Z1979 u47 47) u55 55),(R u61 Z2931 61)⟩,⟨⟨Z600,Z4039,Z600,Z600⟩,(R u82 Z1331 82),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z778,Z4119,Z778,Z778⟩,Z1510,Z2333,Z3617⟩⟩,⟨⟨⟨Z262,Z3906,Z262,Z262⟩,(R u18 Z983 18),(R u34 Z1800 34),Z2697⟩,⟨⟨(R Z510 u66 66),Z3980,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1212,Z2031,Z2995⟩,⟨⟨Z622,Z4056,Z622,Z622⟩,(R u95 Z1384 95),(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨⟨Z794,Z4135,Z794,Z794⟩,Z1542,(R Z2380 u109 109),Z3686⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3924,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,(R u98 Z1841 98),Z2778⟩,⟨⟨Z539,Z4000,Z539,Z539⟩,Z1232,Z2056,Z3111⟩,⟨⟨(R Z667 u109 109),Z4073,(R Z667 u109 109),(R Z667 u109 109)⟩,Z1428,Z2250,Z3465⟩,⟨⟨Z820,Z4153,Z820,Z820⟩,Z1606,Z2488,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z826,Z4158,Z826,Z826⟩,(R u95 Z1633 95),(R Z2539 u97 97)⟩,⟨⟨(R u7 Z322 7),(R Z3930 u109 109),(R u7 Z322 7),(R u7 Z322 7)⟩,Z1064,Z1877,Z2788⟩,⟨⟨Z545,Z4009,Z545,Z545⟩,Z1251,Z2063,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z690,Z4078,Z690,Z690⟩,Z1436,Z2256,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z909 82),(R u98 Z1735 98),Z2624⟩,⟨⟨(R u1 Z411 1),Z3950,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1114 82),(R u98 Z1937 98),Z2901⟩,⟨⟨Z572,Z4027,Z572,Z572⟩,(R u18 Z1299 18),(R u34 Z2128 34),(R u61 Z3183 61)⟩,⟨⟨Z720,Z4108,Z720,Z720⟩,(R u95 Z1476 95),Z2275,Z3561⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,Z953,Z1780,Z2679⟩,⟨⟨(R u65 Z452 65),Z3969,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1184,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z611,Z4044,Z611,Z611⟩,(R (R Z1363 u31 31) u59 59),Z2166,Z3317⟩,⟨⟨Z783,(R Z4124 u109 109),Z783,Z783⟩,Z1529,Z2345,Z3635⟩⟩,⟨⟨⟨Z287,Z3912,Z287,Z287⟩,(R u82 Z1000 82),(R u34 Z1813 34),(R u61 Z2709 61)⟩,⟨⟨Z518,Z3985,Z518,Z518⟩,Z1218,Z2042,Z3004⟩,⟨⟨Z628,Z4061,Z628,Z628⟩,Z1399,(R (R Z2222 u111 111) u123 123),Z3418⟩,⟨⟨Z808,Z4140,Z808,Z808⟩,(R u127 (R u95 Z1583 95) 127),(R (R Z2456 u47 47) u64 64),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z4162,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u95 Z1640 95),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z391,Z3935,Z391,Z391⟩,Z1072,Z1894,Z2799⟩,⟨⟨Z551,Z4013,Z551,Z551⟩,Z1268,Z2077,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z703,Z4085,Z703,Z703⟩,Z1441,Z2261,Z3506⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3847,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1740 98),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z423 1),Z3956,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1121 82),(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z592,Z4031,Z592,Z592⟩,(R u82 Z1316 82),(R u34 Z2135 34),Z3195⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,(R u95 Z1485 95),(R u61 Z2286 61),Z3578⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3897,(R u65 Z225 65),(R u65 Z225 65)⟩,Z964,Z1790,Z2683⟩,⟨⟨Z471,Z3973,Z471,Z471⟩,Z1191,Z2016,Z2965⟩,⟨⟨Z615,Z4048,Z615,Z615⟩,(R u95 Z1368 95),(R (R Z2193 u47 47) u59 59),Z3323⟩,⟨⟨Z787,(R Z4128 u109 109),Z787,Z787⟩,Z1534,Z2370,Z3649⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3916,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u82 Z1010 82),(R u98 Z1828 98),Z2745⟩,⟨⟨Z524,Z3989,Z524,Z524⟩,Z1225,Z2046,Z3017⟩,⟨⟨Z633,Z4065,Z633,Z633⟩,Z1404,Z2229,Z3439⟩,⟨⟨Z813,Z4145,Z813,Z813⟩,(R u127 (R u95 Z1592 95) 127),Z2476,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3810,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4166,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R Z1658 u128 128),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z399,Z3939,Z399,Z399⟩,(R u18 Z1083 18),Z1905,Z2859⟩,⟨⟨Z558,Z4018,Z558,Z558⟩,Z1280,Z2100,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z712,Z4095,Z712,Z712⟩,Z1446,Z2267,Z3536⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,Z935,Z1754,Z2652⟩,⟨⟨(R u65 Z437 65),Z3960,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u7 Z1141 7),Z1955,(R u61 Z2917 61)⟩,⟨⟨Z597,Z4035,Z597,Z597⟩,(R u82 Z1325 82),(R u98 Z2151 98),Z3222⟩,⟨⟨(R u95 Z756 95),Z4116,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1502,Z2330,Z3614⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3902,(R u65 Z238 65),(R u65 Z238 65)⟩,Z970,(R Z1795 u97 97),Z2693⟩,⟨⟨Z497,Z3977,Z497,Z497⟩,Z1200,Z2021,Z2990⟩,⟨⟨Z619,Z4053,Z619,Z619⟩,(R u95 Z1378 95),Z2200,Z3328⟩,⟨⟨Z791,(R Z4132 u109 109),Z791,Z791⟩,Z1539,(R Z2377 u109 109),Z3680⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3921,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1023,(R u98 Z1838 98),(R Z2751 u125 125)⟩,⟨⟨Z530,(R Z3997 u109 109),Z530,Z530⟩,Z1229,Z2053,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z650,Z4070,Z650,Z650⟩,Z1423,Z2235,Z3460⟩,⟨⟨Z817,Z4149,Z817,Z817⟩,(R u127 (R u95 Z1598 95) 127),(R (R Z2484 u111 111) u128 128),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z902 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R Z403 u71 71),Z3944,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1103 82),(R u34 Z1922 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z563,Z4023,Z563,Z563⟩,(R u18 Z1290 18),Z2117,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z716,Z4103,Z716,Z716⟩,(R u61 Z1465 61),Z2271,Z3543⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,Z949,Z1769,Z2664⟩,⟨⟨(R u65 Z446 65),Z3964,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1160 95),Z1985,Z2946⟩,⟨⟨Z601,(R Z4040 u109 109),Z601,Z601⟩,(R u82 Z1332 82),(R u98 Z2158 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z779,Z4120,Z779,Z779⟩,Z1512,Z2339,Z3618⟩⟩,⟨⟨⟨Z275,Z3907,Z275,Z275⟩,(R u18 Z985 18),(R u34 Z1801 34),Z2699⟩,⟨⟨(R Z511 u66 66),Z3981,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1213,Z2033,Z2997⟩,⟨⟨Z624,Z4057,Z624,Z624⟩,(R Z1391 u123 123),(R Z2218 u111 111),Z3339⟩,⟨⟨Z795,Z4136,Z795,Z795⟩,Z1545,Z2435,Z3691⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3925,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1053,Z1850,Z2781⟩,⟨⟨Z541,Z4004,Z541,Z541⟩,Z1233,Z2057,Z3112⟩,⟨⟨(R Z668 u109 109),Z4074,(R Z668 u109 109),(R Z668 u109 109)⟩,Z1429,Z2252,Z3467⟩,⟨⟨Z821,Z4154,Z821,Z821⟩,(R (R Z1628 u31 31) u64 64),Z2513,Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
