import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s1106479 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136354072559706) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524526737) (lf 14564384967) (lf 3260709)) (node (lf 113809185431687) (lf 136901614297269) (lf 1859683) (lf 3162467)) (node (lf 50029859676187) (lf 113812943986823) (lf 139104396091627) (lf 128652524994576)) (node (lf 88859811084653856798556166) (lf 114363102478478) (lf 1117025763931635894) (lf 16644333688))) (node (node (node (lf 13355786375) (lf 136355146301546) (lf 13355786375) (lf 13355786375)) (lf 63225610002451) (lf 14564270233) (lf 3424567)) (node (lf 3422773267) (lf 103366643826858) (lf 1892455) (lf 3539307)) (node (lf 1279072873654468628) (lf 15638143177) (lf 1657395039200673872) (lf 133051108442136)) (node (lf 12416589993) (lf 16174948553) (lf 1711438235534524508) (lf 138550143057966))) (node (node (lf 2885902347) (lf 7852171315) (lf 1810525) (lf 3547567)) (node (lf 117108257235091) (lf 4228341791) (lf 66528037642281) (lf 3309941)) (node (lf 86441664369572064459407374) (lf 120410416439435) (lf 16443662547) (lf 286750)) (node (lf 102816082649227) (lf 120410819158163) (lf 1056893) (lf 15369453626))) (node (node (lf 918828892453707914) (lf 11437260579116744491030) (lf 6376087639) (lf 3359063)) (node (lf 819738705199775878) (lf 1745097) (lf 1630362445917470762) (lf 3539325)) (node (lf 1417379) (lf 15906480331) (lf 136905641074869) (lf 16912449566)) (node (lf 15906218125) (lf 14832803989) (lf 3547567) (lf 138552290541646)))) (node (node (node (node (lf 1204363) (lf 16107044965) (lf 1204363) (lf 1204363)) (lf 132503030849681) (lf 66526426882073) (lf 3309863)) (node (lf 783705509597364358) (lf 136901614280857) (lf 133606435250403) (lf 3408231)) (node (lf 32437673615371) (lf 1035941177416278150) (lf 139104127639725) (lf 138548129792016)) (node (lf 127004935774343) (lf 62127843434573) (lf 13872528070710125199448) (lf 102266258800686))) (node (node (node (lf 11208417415) (lf 138554572243056) (lf 11208417415) (lf 11208417415)) (lf 133603213615283) (lf 52233044189267) (lf 3359035)) (node (lf 14161191059) (lf 139100906021045) (lf 1612345298024710182) (lf 3408241)) (node (lf 8117414157133615939732) (lf 1663051) (lf 132506789224625) (lf 10940022812)) (node (lf 1400875) (lf 8855378520966094717072) (lf 139104664395965) (lf 117659958689846))) (node (node (lf 13624254603) (lf 16443154611) (lf 16980353243) (lf 3342661)) (node (lf 1237015) (lf 21475344440) (lf 132506789404841) (lf 3424633)) (node (lf 88521156264080) (lf 1053955576194228362) (lf 2007157) (lf 12482723870)) (node (lf 8633859947400709554314) (lf 1744981) (lf 3162371) (lf 138550948364346))) (node (node (lf 43431850270727) (lf 12282290327) (lf 6376054815) (lf 3490135)) (node (lf 10330573028832560988180) (lf 1876181) (lf 130307900334251) (lf 3441023)) (node (lf 1876137) (lf 15906611405) (lf 9298262528114529304756) (lf 12215148598)) (node (lf 1360121175480811534) (lf 48934106587207) (lf 3277077) (lf 126458199326806)))) (node (node (node (node (lf 1105927) (lf 16913309820) (lf 1105927) (lf 1105927)) (lf 1080961229026295952) (lf 119311441764505) (lf 3440943)) (node (lf 97317584773263) (lf 32439015923739) (lf 827491) (lf 3539303)) (node (lf 120407060603027) (lf 5973286983) (lf 9298240007368016167084) (lf 102264782405656)) (node (lf 6715398561535624495238) (lf 132505178595533) (lf 16712114409) (lf 119858445107246))) (node (node (lf 92918464454791) (lf 133603213598867) (lf 12765570287955624935450) (lf 3506491)) (node (lf 12013756563) (lf 139100905906333) (lf 15503777959) (lf 3539313)) (node (lf 17044242358287) (lf 50033081278475) (lf 132506722107568) (lf 117658213859356)) (node (lf 32438747488267) (lf 63228026216531) (lf 139104597278908) (lf 128655075131446))) (node (node (lf 11476885643) (lf 16443220149) (lf 139103053766813) (lf 3408207)) (node (lf 30238650327059) (lf 175930450886712) (lf 136904835670185) (lf 3187075)) (node (lf 811043) (lf 6241755211) (lf 68727329415253) (lf 14630469662)) (node (lf 11879686315) (lf 7852499029) (lf 3260675) (lf 117661569302606))) (node (node (lf 25840603750411) (lf 3825655849) (lf 14832771233) (lf 3359067)) (node (lf 88520954912905) (lf 56630687899719) (lf 129758144315562) (lf 85771570872336)) (node (lf 1026919682631073954) (lf 44535523139599) (lf 2040023) (lf 14362632278)) (node (lf 97318524510351) (lf 52232641470535) (lf 3359007) (lf 136353804124246)))) (node (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 63225610018867) (lf 119311441666201) (lf 3277107)) (node (lf 1204243) (lf 11584834533905444192282) (lf 1876195) (lf 3391851)) (node (lf 120409073868939) (lf 15638012103) (lf 1974385) (lf 15369175064)) (node (lf 7046766631) (lf 14027448465) (lf 1121530463204868280) (lf 128654538260526))) (node (node (lf 900812294115631238) (lf 8929061901273685835922) (lf 120960977617098) (lf 3408193)) (node (lf 1220629) (lf 516151) (lf 62129454243913) (lf 3473779)) (node (lf 10551816850382935736334) (lf 120410416455883) (lf 1666395641519816754) (lf 131951865233436)) (node (lf 90068884478223274941366282) (lf 102158438002440724053245970) (lf 778303) (lf 138550679928886))) (node (node (lf 9887797121270329483274) (lf 31339772698647) (lf 14832738461) (lf 3539279)) (node (lf 100615582834835) (lf 680003) (lf 9150634525732254580904) (lf 3416479)) (node (lf 1859747) (lf 7315628109) (lf 139104664576213) (lf 15704342558)) (node (lf 11879686285) (lf 14832836821) (lf 3416479) (lf 128656685744206))) (node (node (lf 81605370723237347941498886) (lf 8120639541) (lf 14765719712) (lf 3490139)) (node (lf 7969822190145161576584) (lf 98530627489893313900199942) (lf 62129722712141) (lf 117657408552976)) (node (lf 30239724199943) (lf 12322848423038629232654) (lf 1990839) (lf 15704809578)) (node (lf 96768768688294) (lf 12617996333166656798742) (lf 3490079) (lf 126458467762266))))) (node (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (lf 132503030849709) (lf 972895731106496662) (lf 3309861)) (node (lf 113811198713999) (lf 101717107875993) (lf 63229100089443) (lf 3309923)) (node (lf 50029725442067) (lf 127008023109831) (lf 132507057873101) (lf 131951059927056)) (node (lf 100617059377319) (lf 114363102445710) (lf 2039929) (lf 16912449571))) (node (node (node (lf 10134610055) (lf 138554169589866) (lf 10134610055) (lf 10134610055)) (lf 92484965266054652776169490) (lf 16711884953) (lf 3473719)) (node (lf 5570453523) (lf 103366643826842) (lf 1612345848116297798) (lf 3178861)) (node (lf 1279072873654468620) (lf 14564270217) (lf 132507057856721) (lf 136349643374616)) (node (lf 15637815465) (lf 14027399313) (lf 1711438235534458972) (lf 102266795671606))) (node (node (lf 5033517067) (lf 12416622771) (lf 68725718605853) (lf 3178821)) (node (lf 117108525703317) (lf 4228309039) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 10805813401) (lf 129206509461643) (lf 16309313747) (lf 1335326)) (node (lf 129205167055019) (lf 133605361344659) (lf 8658034801) (lf 126456320278586))) (node (node (lf 1171471) (lf 101717107957927) (lf 6376087631) (lf 3408215)) (node (lf 963870385950048390) (lf 1876169) (lf 1630362445917274154) (lf 3359103)) (node (lf 1482915) (lf 13758980237) (lf 139104664330421) (lf 11677319203)) (node (lf 8707709976289488486540) (lf 9003002018649834406036) (lf 3383707) (lf 119861129461846)))) (node (node (node (node (lf 1335435) (lf 16108003440) (lf 1335435) (lf 1335435)) (lf 132503030800529) (lf 12691760790363645214744) (lf 3309867)) (node (lf 927820697673220230) (lf 136901614182553) (lf 1053968771944571042) (lf 3424615)) (node (lf 50029859659787) (lf 1035945575462789254) (lf 139104396091597) (lf 10200793112)) (node (lf 100617059360903) (lf 62127843434569) (lf 13872528070710125199416) (lf 11677491246))) (node (node (node (lf 13355901063) (lf 136355683172466) (lf 13355901063) (lf 13355901063)) (lf 133602810945683) (lf 51133398278171) (lf 3391803)) (node (lf 10403111059) (lf 139100906021037) (lf 15638257891) (lf 3441009)) (node (lf 8117414157133615939724) (lf 50033081294923) (lf 132506990739664) (lf 95667980976156)) (node (lf 32438747504683) (lf 1728595) (lf 139104127525053) (lf 119858981978166))) (node (node (lf 10403045515) (lf 12685090997) (lf 14832853149) (lf 3342663)) (node (lf 30238650343447) (lf 175930450886712) (lf 136905372803273) (lf 3449251)) (node (lf 319523) (lf 1053962173263995018) (lf 68727597867123) (lf 548894)) (node (lf 8633913990596238000266) (lf 6241820755) (lf 3187075) (lf 14362001475))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 6375989279) (lf 3539287)) (node (lf 10330573028832560988168) (lf 125358554317000) (lf 130307900137643) (lf 3473791)) (node (lf 1482925) (lf 15906480269) (lf 9298276040562678857908) (lf 12483584058)) (node (lf 1360121175480778766) (lf 52232775721031) (lf 3375385) (lf 128657222615126)))) (node (node (node (node (lf 1543626759) (lf 128658296356966) (lf 1543626759) (lf 1543626759)) (lf 1080961228892078224) (lf 14564384969) (lf 3457327)) (node (lf 114909770817679) (lf 1414164371814629418) (lf 860261) (lf 3211625)) (node (lf 102814874558603) (lf 5973352521) (lf 8855504637150434525356) (lf 113259898847256)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 16712114393) (lf 11677769774))) (node (node (lf 110511187435657) (lf 6863008549520194945170) (lf 12765570287405265141786) (lf 3522875)) (node (lf 14161240211) (lf 851282596235411612) (lf 1044962122311188646) (lf 3359091)) (node (lf 52228882915351) (lf 58829174300683) (lf 1990771) (lf 119857237147676)) (node (lf 58827831894059) (lf 50033618214931) (lf 139104060407996) (lf 131953610063926))) (node (node (lf 13624369291) (lf 9002857885867424759956) (lf 16980353237) (lf 3440975)) (node (lf 47832446984211) (lf 21475885112) (lf 9150666052579048063176) (lf 3219847)) (node (lf 1368227) (lf 7315497035) (lf 68727597867093) (lf 827422)) (node (lf 12684992683) (lf 14564368595) (lf 3293443) (lf 119860592590926))) (node (node (lf 25840603750407) (lf 3825655833) (lf 14564335777) (lf 3391835)) (node (lf 101715631349909) (lf 56630687948871) (lf 129207784521898) (lf 9663922192)) (node (lf 1368103) (lf 12322848423588720623686) (lf 2039991) (lf 14631067738)) (node (lf 97318524477583) (lf 52232641470487) (lf 3408159) (lf 138552827412566)))) (node (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 63225878454323) (lf 16711885013) (lf 3309875)) (node (lf 1543675923) (lf 103916399648939) (lf 1908965) (lf 3441003)) (node (lf 837755303000948874) (lf 13490512009) (lf 13577380161132188991568) (lf 126454038577176)) (node (lf 11879653543) (lf 132505178595473) (lf 2072701) (lf 131953073193006))) (node (node (lf 900812294652502150) (lf 1482805) (lf 120960977617050) (lf 3440961)) (node (lf 10182981059645284720658) (lf 516143) (lf 66527500755017) (lf 3506547)) (node (lf 10551960982613777399830) (lf 129206509478091) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 102816082665643) (lf 120410953392339) (lf 210015311609918) (lf 113262180548666))) (node (node (lf 774704907479523466) (lf 11437260579666835947558) (lf 16980353181) (lf 3162451)) (node (lf 118207768879251) (lf 811075) (lf 1925227) (lf 3441021)) (node (lf 368681) (lf 7315496973) (lf 139104664576181) (lf 16107044894)) (node (lf 15906250925) (lf 16443449557) (lf 3449251) (lf 131955220676686))) (node (node (lf 96216999387275) (lf 8120639529) (lf 14765654176) (lf 3539291)) (node (lf 7969822190145161560200) (lf 98531217821732469624815622) (lf 62129722712109) (lf 119856431841296)) (node (lf 56628540203047) (lf 114912858300615) (lf 1892567) (lf 16107044899)) (node (lf 96768768688270) (lf 12617996332616565440534) (lf 3522847) (lf 128657491050586))))) (node (node (node (node (node (lf 1204359) (lf 15436914790) (lf 1204359) (lf 1204359)) (lf 97318524493969) (lf 1777753) (lf 3326245)) (node (lf 113811198697611) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 50031738724379) (lf 127007486173319) (lf 132507057873069) (lf 133050571571216)) (node (lf 96218610196615) (lf 113813011087502) (lf 66528306077785) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 133057014022256) (lf 11208351879) (lf 11208351879)) (lf 92487031301390908245950482) (lf 9150562459341049888920) (lf 3506487)) (node (lf 10403094675) (lf 103366643761306) (lf 1612345848116297766) (lf 3285391)) (node (lf 103914654638235) (lf 15638012041) (lf 132507057856689) (lf 138548666662936)) (node (lf 15637881001) (lf 132505178546321) (lf 139104664527069) (lf 12214362166))) (node (node (lf 9597722763) (lf 12685058227) (lf 14832853205) (lf 3195205)) (node (lf 954862087250813074) (lf 4228309023) (lf 136905372803303) (lf 3375481)) (node (lf 10805813393) (lf 129207314768011) (lf 16309313715) (lf 11677319198)) (node (lf 129205167022219) (lf 1089988771796639890) (lf 1056889) (lf 131953878499386))) (node (node (lf 17043571204107) (lf 12416639143) (lf 6376087583) (lf 3424599)) (node (lf 1253401) (lf 1745101) (lf 1630361895557480490) (lf 3383707)) (node (lf 1417385) (lf 14832771277) (lf 9298276040563618513076) (lf 11678277678)) (node (lf 1433647) (lf 1761367) (lf 3178765) (lf 14362124374)))) (node (node (node (node (lf 1335443) (lf 16242221170) (lf 1335443) (lf 1335443)) (lf 797232803100295312) (lf 12691900403601361141784) (lf 3359023)) (node (lf 1187857) (lf 1116994424494424216) (lf 1089997568963535010) (lf 3457383)) (node (lf 50031738740763) (lf 1035945575865442438) (lf 139104396091565) (lf 95667712540696)) (node (lf 127005875364007) (lf 62127843434513) (lf 13872528070710125068344) (lf 113261375242286))) (node (node (node (lf 13356032135) (lf 138554706460786) (lf 13356032135) (lf 13356032135)) (lf 102816619585683) (lf 12765570287955625001034) (lf 3440955)) (node (lf 12013723795) (lf 139100906021021) (lf 15638257831) (lf 3457393)) (node (lf 8117414155484147122316) (lf 58829979623499) (lf 132506990739632) (lf 100066027552796)) (node (lf 58827026571307) (lf 50033618231379) (lf 139104597410012) (lf 15369420854))) (node (node (lf 11476787339) (lf 16443187381) (lf 139103053766869) (lf 3342667)) (node (lf 47830836387863) (lf 175930450886712) (lf 136905372803241) (lf 3473785)) (node (lf 352291) (lf 1679437) (lf 66528306159701) (lf 13825064990)) (node (lf 8633913991695749628042) (lf 5704933397) (lf 3195139) (lf 16107044931))) (node (node (lf 43432789811215) (lf 1515577) (lf 14832836817) (lf 3211609)) (node (lf 88520954929301) (lf 1630279) (lf 129758144512202) (lf 3506559)) (node (lf 1876141) (lf 8707854109071898132620) (lf 2040051) (lf 13825761358)) (node (lf 11142112669538808283150) (lf 52232775720983) (lf 3391773) (lf 131955757547606)))) (node (node (node (node (lf 2617368583) (lf 131956831289446) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 16711885015) (lf 3506479)) (node (lf 97317584773261) (lf 1414164371814629402) (lf 893029) (lf 3342697)) (node (lf 120409073885339) (lf 14027399367) (lf 9298226494919463764140) (lf 117657945423896)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 16712016089) (lf 15369355310))) (node (node (lf 110512261243017) (lf 8929061901273753084066) (lf 121510733439179) (lf 3350935)) (node (lf 14161436819) (lf 1135011022027194524) (lf 1908841) (lf 3391859)) (node (lf 52228882915343) (lf 58829979607051) (lf 64329148555315) (lf 15369207836)) (node (lf 58827831861259) (lf 63227757748243) (lf 1056863) (lf 133053121708086))) (node (node (lf 13624500363) (lf 1499191) (lf 14832803997) (lf 3457359)) (node (lf 30238650327047) (lf 581699) (lf 9150666052579048063144) (lf 3375485)) (node (lf 1400995) (lf 7315529805) (lf 112434676557187076642734132) (lf 1875998)) (node (lf 15906218155) (lf 14832804051) (lf 3326211) (lf 15369617486))) (node (node (lf 43432789794823) (lf 8120639543) (lf 14765719760) (lf 3440987)) (node (lf 7969822190145161576596) (lf 47834057990151) (lf 1941613) (lf 95667175669776)) (node (lf 30239724216359) (lf 12322848423588720623630) (lf 1990887) (lf 1876131)) (node (lf 96218744414351) (lf 12617996333166656897094) (lf 3440927) (lf 14630559834)))) (node (node (node (node (lf 9597689991) (lf 131957099724906) (lf 9597689991) (lf 9597689991)) (lf 32439284424723) (lf 14564368537) (lf 3359031)) (node (lf 1812127763) (lf 103916399648923) (lf 1941733) (lf 3457387)) (node (lf 981870491076804746) (lf 14564335817) (lf 1657395039200706664) (lf 128653061865496)) (node (lf 12416524455) (lf 16174948557) (lf 14020102025498824900700) (lf 133052584837166))) (node (node (lf 1812062219) (lf 3825639475) (lf 120960977551514) (lf 3473729)) (node (lf 86321931657363) (lf 516127) (lf 66527500754985) (lf 3539315)) (node (lf 10551960982613777399822) (lf 129207314784459) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 129204361732267) (lf 133605092925651) (lf 8658067577) (lf 117660227125306))) (node (node (lf 918820095555379338) (lf 11437260579666835947542) (lf 139103053717661) (lf 3277139)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 59930565173291) (lf 3473789)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 139104933028053) (lf 16241279006)) (node (lf 12684992653) (lf 14564368533) (lf 3482023) (lf 133054732320846))) (node (node (lf 113809185431691) (lf 8120639513) (lf 14497218720) (lf 3318163)) (node (lf 1269787) (lf 118211393167559) (lf 68726792478765) (lf 15369109520)) (node (lf 56628540137479) (lf 114912858300559) (lf 1892535) (lf 16107462768)) (node (lf 96768768655502) (lf 119311441748167) (lf 3178789) (lf 131956025983066))))) (node (node (node (node (node (lf 1335431) (lf 15705350250) (lf 1335431) (lf 1335431)) (lf 132503030849705) (lf 66526426882121) (lf 3211559)) (node (lf 113811198697607) (lf 136901614297241) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 32437673615379) (lf 963883583378350214) (lf 139104127639757) (lf 136349106503696)) (node (lf 127005338443943) (lf 1712209) (lf 70926620893241) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 136355548954736) (lf 13355835527) (lf 13355835527)) (lf 102816619602099) (lf 1794139) (lf 3522871)) (node (lf 12013707411) (lf 102816283967642) (lf 1612345848116068390) (lf 3375473)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 132507057660081) (lf 10469228572)) (node (lf 8560118009301034123400) (lf 16174948497) (lf 139104664527037) (lf 113261912113206))) (node (node (lf 11476770955) (lf 12148170901) (lf 14832853197) (lf 3260741)) (node (lf 954862087519248530) (lf 4228243487) (lf 132506789404873) (lf 3408249)) (node (lf 10805780625) (lf 981897982156300426) (lf 1099011914909499570) (lf 12214255646)) (node (lf 6862972516324592599178) (lf 1089990970819895442) (lf 1056881) (lf 136351925076026))) (node (node (lf 43431850270731) (lf 12282388647) (lf 6376054863) (lf 3473751)) (node (lf 31337759301653) (lf 1876173) (lf 130307900334283) (lf 3408255)) (node (lf 1482921) (lf 15906513101) (lf 9150688575524852891828) (lf 12214255651)) (node (lf 1360121175480811558) (lf 52232775721043) (lf 3244303) (lf 15369683030)))) (node (node (node (node (lf 89070240874630) (lf 16644874360) (lf 89070240874630) (lf 89070240874630)) (lf 1080961229026328720) (lf 14564384981) (lf 3408175)) (node (lf 88520417992841) (lf 1531963) (lf 1089999767986790562) (lf 3506535)) (node (lf 102814874558611) (lf 1646665) (lf 139104127393965) (lf 100065759117336)) (node (lf 127005338427527) (lf 14027448525) (lf 13872528070709319761976) (lf 117659421818926))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 133603213631667) (lf 12765570287955625000986) (lf 3473723)) (node (lf 14161207443) (lf 139100905971869) (lf 128108608413863) (lf 3482023)) (node (lf 8117414157133615890572) (lf 58829979639883) (lf 132506990543024) (lf 102265050841116)) (node (lf 58827831877675) (lf 63227757764691) (lf 139104597409980) (lf 126456051843126))) (node (node (lf 13624270987) (lf 12685058197) (lf 139103053766861) (lf 3359055)) (node (lf 47832447000599) (lf 21475885118) (lf 132506789159081) (lf 3539321)) (node (lf 417827) (lf 5436448843) (lf 66528306159669) (lf 14362001438)) (node (lf 7315234859) (lf 7852466261) (lf 3227907) (lf 16912449603))) (node (node (lf 43433863553039) (lf 3825655861) (lf 14832836769) (lf 3277145)) (node (lf 88520954929289) (lf 47834058006599) (lf 129758144512170) (lf 3539327)) (node (lf 1876149) (lf 1695823) (lf 2040039) (lf 14362001443)) (node (lf 97318524510375) (lf 48934106488855) (lf 3522845) (lf 133055269191766)))) (node (node (node (node (lf 4764852231) (lf 133056342933606) (lf 4764852231) (lf 4764852231)) (lf 32439284441139) (lf 14564384921) (lf 3522863)) (node (lf 7674638247921714299016) (lf 1414164371814563866) (lf 958565) (lf 3359083)) (node (lf 120409073868947) (lf 14564270279) (lf 9298240007367613317292) (lf 119856968712216)) (node (lf 8486322024707295297670) (lf 16174948559) (lf 136905641238745) (lf 126455514972206))) (node (node (lf 756688309946753158) (lf 8929043885775664726162) (lf 121510733373595) (lf 3375425)) (node (lf 7748434236364146507923) (lf 516155) (lf 66528037642343) (lf 3424627)) (node (lf 52228882882575) (lf 99739700883462732043010058) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 90067113590792198824411146) (lf 102157552558725185994768402) (lf 1056831) (lf 136351656640566))) (node (node (lf 42333143965709) (lf 31339772796967) (lf 16980353229) (lf 3490127)) (node (lf 47832447049751) (lf 614467) (lf 8855486620552901755048) (lf 3391869)) (node (lf 1466531) (lf 5436448781) (lf 139104933028083) (lf 15435874334)) (node (lf 12685025453) (lf 16443416787) (lf 3350935) (lf 126457662455886))) (node (node (lf 43433863667727) (lf 66524279136281) (lf 120960776274080) (lf 3473755)) (node (lf 7969822186296669536392) (lf 56630151012359) (lf 68727060930667) (lf 113259361976336)) (node (lf 56628540153895) (lf 12322848423588720590862) (lf 1990871) (lf 15436374118)) (node (lf 792729753094504590) (lf 12617996333166656897046) (lf 3473695) (lf 15369715802)))) (node (node (node (node (lf 11208302727) (lf 133056611369066) (lf 11208302727) (lf 11208302727)) (lf 63225878470707) (lf 16711885001) (lf 3408183)) (node (lf 5570224147) (lf 103916399583387) (lf 2007269) (lf 3506539)) (node (lf 1286173) (lf 15638077641) (lf 1657395039200706640) (lf 131951596797976)) (node (lf 15637749927) (lf 14027432081) (lf 1711438235534524524) (lf 136351119769646))) (node (node (lf 2885804043) (lf 3557187605) (lf 120410617757850) (lf 3522881)) (node (lf 99516071190675) (lf 4228341815) (lf 66528037642313) (lf 3178869)) (node (lf 10551960982613777367054) (lf 129207314800843) (lf 16443662563) (lf 138548935098396)) (node (lf 129205167038635) (lf 133605361361107) (lf 8658067569) (lf 119859250413626))) (node (node (lf 918828891648401546) (lf 11437260579666835849238) (lf 139103053652125) (lf 3293523)) (node (lf 118207768879239) (lf 1679561) (lf 1630362445917470794) (lf 3506557)) (node (lf 1384611) (lf 14832738507) (lf 139104933028021) (lf 16643981342)) (node (lf 15906349229) (lf 16443482325) (lf 3514795) (lf 136353267253326))) (node (node (lf 96216999387271) (lf 101717107974297) (lf 120960776274080) (lf 3514795)) (node (lf 32437673631771) (lf 127007486189767) (lf 110016824881924623227781164) (lf 126453501706256)) (node (lf 88858040197222780681601030) (lf 114363102478534) (lf 1761463) (lf 16241680498)) (node (lf 96218677297294) (lf 14564384979) (lf 3195173) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c616a82db0945 0xe02419c31d05d5 0x1a1a41ac385062a 0x1b942f848378dca) (w 0x20ee36586109073 0x4ea41ec6e50c6d 0x18fa41fc2bd021a 0x1b2c36448418bc2)) (q (w 0x162c422c63b1087 0x212613a884785a2 0x1b24425c6cb0d55 0x213e2c58521109b) (w 0x183220cc41905d5 0xae43c348518dca 0x12dc29048538576 0x215e25b858890ab))) (q (q (w 0x177c376c6ed0b75 0x1b8c2dd48598bf2 0x1b1442ec5e310b7 0x218637286c490bf) (w 0x128c431c8370d89 0x18a2432c4b710ae 0x217c2c648678dca 0x21ae42282d090d3)) (q (w 0x1774346486d8b1a 0x217e42f885690df 0x20f6168883d0c19 0xa4a438c8610c39) (w 0x16ec37385d90c56 0xcfc21c4873856e 0x21de1ae883290eb 0x1b9435348798706)))) (q (q (q (w 0x148443ec6e310f7 0x216a43fc4b70b76 0x17ea42dc5e3056e 0x18dc16748818bc2) (w 0x1b8c442c5e31107 0x222615b88878b76 0x220a445c1c303fd 0x17da441c1e910a2)) (q (w 0x79a446c6130d5e 0x43409e483d907a 0x21e643c8384911f 0x1e22448c1b303d1) (w 0x3a449c2bb056e 0x136244ac1570462 0x1472257c319095e 0x12dc44bc58f109a))) (q (q (w 0xbaa44cc5bd09ee 0x226e18a83090722 0x178c44ec6370599 0x74c0ea85ae913f) (w 0x228e43386369143 0x14aa452c2cd0526 0x18dc16448a78a02 0xf4c43b48a98bc6)) (q (w 0x10f421d847908f6 0x17a4352864690ef 0x22ae1cb847c8bd3 0x1b52456c771001d) (w 0x18340f548af8bc6 0x22c615b82ce8c1b 0x1b5c2ec88b38c72 0x22de3578654916b))))) (q (q (q (q (w 0x183631b85e30c19 0x11f245cc5c10ec1 0x19fc32b48bb8742 0x188245fc615117b) (w 0x1b6431c48c18bb6 0x11843a848c38dae 0x231e15f8748918b 0x18c2338c6e50ce1)) (q (w 0x1b6431548c98bbe 0x232646486789197 0x1b523b9c773001d 0x1e1400748cd8ce2) (w 0x1dae3b5800e8f0b 0x2ee16e85e90175 0x181416e85d70c91 0x233e1c982ea8bd3))) (q (q (w 0x11e423e845708a6 0x234e181837e91a3 0x16ea467c447119d 0x235e2ed88d58dd2) (w 0xbac22b838f08f5 0x23664688421083a 0x236e22b845305d5 0x237622783390879)) (q (w 0x1682208c4110831 0x23643e844198dae 0x23862ee861291bf 0xbaa471c26d01ed) (w 0x11a43f948e5871e 0x11a43e848e78ec2 0x119c3a748e98e9a 0x3a474c8e908d6)))) (q (q (q (w 0x18723bac2eb0eea 0x23b631b88eb8dca 0x1b4c32248ef84be 0x191620582dd0cda) (w 0x97c478c5df0c49 0x127c2d648f38bf2 0x1b2c33248f5893a 0xfe447cc5f511ef)) (q (w 0x23f6372866091f7 0x23fe2c683f90d8a 0x17d22f8c87b0be1 0x23cc09c49019182) (w 0x14842f086b09207 0x217431b463f8c7e 0x1da63b4800e920b 0x185a483c6af0dd5))) (q (q (w 0x19ac0f586178bc2 0x242e47b86529213 0x9d43f8490d87f2 0x113c175490f8f52) (w 0x1b5e36c86d6889f 0xa52488c5df0bf1 0x244e31b85e30c52 0x177c30a49159162)) (q (w 0x5c248bc5f903d6 0xb723b8c7e70ee2 0x175c30249198c86 0x12c0ff45d782ba) (w 0xa840588263001e 0x1d1a131c1bb054a 0x221433046058572 0x70c0fc488587f2)))))) (q (q (q (q (q (w 0x24760e184f09237 0x187a477c8ef05a5 0x13ba48fc2951196 0x1b9432749218912) (w 0x24961d088da9247 0x198c493c6d90ce5 0x1d6a495c42f1253 0x24963aa8761124a)) (q (w 0x20a2496c5c50ebd 0x1fc2497c81b098a 0x22a433049318b8a 0x97c454861c9267) (w 0x24d61bb874c9153 0xddc49bc8b70bed 0x24ee1d887509273 0x4e249ec86f0ccd))) (q (q (w 0x20ec3104917922e 0x24e409f483b83d6 0x25063ad87db127f 0x24fe3a2893f0f19) (w 0x17dc32b813f1269 0x184c30a85dd0bbe 0x1d14234878e8bbf 0xdfc02780888c27)) (q (w 0x11a43f349358706 0xd7c17549438eaa 0x4fa4a2c47b06fe 0x1d143c7894791f6) (w 0x252e36586529293 0x25363c6846b0e89 0x1f8a462c8c50e9d 0x2316462846908ca)))) (q (q (q (w 0x7fa4a7c3410871 0xaec3a24951831a 0x11944004953857a 0x11ac3ef49558ebe) (w 0x11a43f849578ebe 0x1d9400749598ebe 0x1db63b6800e92b7 0x25763ae84830eb1)) (q (w 0x4fa063c247018d 0x91e16381eb111a 0x64a163c89b0a61 0xc7c26c419382a6) (w 0x14c2446c52f0a5a 0x1ab244dc31d0642 0x2586290895f8bba 0x1b144b1c6e50d2d))) (q (q (w 0x146c426858e92cb 0x25a6182838292cf 0x18a62f18629052d 0x106636385d90831) (w 0x16d4435496b8b1a 0x1834168496d8b72 0x5ec306c5b90b6a 0xca41d5843e92df)) (q (w 0x25ce1d5840292e3 0x18b44bac6cb0d6d 0x25de43d86968c5b 0x25ee27089798a3a) (w 0x25f62dc85b50595 0x8324bfc6e50d65 0x230c16649818342 0x1b524c2c5a11307))))) (q (q (q (q (w 0x262626f898792c6 0x187a4c5c97f0d4d 0x263e35a898d8db2 0x14e42d088af0d65) (w 0x138a457c5b5043e 0x127428a499192ee 0x15ec2bb88169327 0x1fa42ba87ee932b)) (q (w 0x12dc4b34995932a 0xa8a4b3c5b509ee 0x1b1a4cbc2430496 0x244c16649998dae) (w 0x267636885c89337 0x267e0ae80010bfa 0x1d7a41dc83b04b5 0x1b6435a49a18a96))) (q (q (w 0x14e44bf86c49347 0x14e44c7825c934b 0xfb412e498f8b72 0x1764362861f0b1a) (w 0x16d435986b50bc6 0x21c42c643ed8b72 0x14ec1f983e704ba 0xfb62dc85b507da)) (q (w 0xfce2dc85b51139 0x1ace35a86d90d11 0x1ad640c857b0fe1 0x1ad42b785710fd1) (w 0x21c64d087608d6b 0x26862b685710fdd 0x268441585770fe1 0x1ea42bc87ee934f)))) (q (q (q (w 0x15fc2bb87b49353 0x172400049a99352 0x87c4ca45c98b96 0x26ae18a830a8b97) (w 0x1aa234bc69709c5 0x178c34b49ad8dae 0x26be47081e68d2f 0x97c30e85e307e5)) (q (w 0x26c62dc827307e7 0x26ae1c289ab0701 0x72a4d9c89f0c39 0x1b6430749b583a2) (w 0x7fc4da81fc936f 0x26ce4d9825c936b 0x26d40a9815503fd 0x9cc13a8722936b))) (q (q (w 0xb3445182969373 0x1e1a451c5b90b6a 0x261c27249bb84ea 0x26f61ca82ea930f) (w 0x18ca0f6c17b03d9 0x152c2d045e18bc2 0x26fe27a859e8c67 0x27063e885710fbd)) (q (w 0x12324e1c17b0951 0x13ca4e2c1590932 0xe124e3c05100a6 0x260c2ce49c9867e) (w 0x13402784f29307 0x87c2a583ec9397 0x273e25b858e939b 0x193a4e8c50109dd))))))) (q (q (q (q (q (q (w 0x177431e487b90f6 0x27562a485ac93a7 0x275e0b981a903fd 0x266a4ecc02d03f9) (w 0x7ea4cdc5b90b6a 0x274c35649db8386 0x20ea4eec2d113a7 0x18ac14a49df843e)) (q (w 0x87c4cd45d98bb2 0x266e28085ac8c57 0x1ab42ee863d059d 0x15bc2b6848c93c3) (w 0x15e42be848c93c7 0x113e226844e93cb 0x159a0f6c5b903d9 0x23b412e49e787b6))) (q (q (w 0x104406d840291db 0x27a627a89d48823 0x45c21d49eb8a6e 0x27be357869c93db) (w 0x9442d649f18c5e 0x76c0fd49f38b66 0x75c0fd49f583aa 0x27d64fa85b303a6)) (q (w 0x18aa4fbc19b03f5 0x87c14a462b81fa 0x138c4f8829693f3 0x1b6434c49f18366) (w 0x16ba4fec61f13f7 0x96a4ffc4f50a92 0xf5c1e2491f923e 0x280e1ca83829403)))) (q (q (q (w 0x281635a8483134d 0x1ade35b86cb0d35 0x1392503c53709be 0x14aa35bc5370d6e) (w 0x26dc34c4a09898e 0x16e427281e90d33 0x190c368865a936f 0x282e16e83b70cb7)) (q (w 0x233a4dbc329136d 0x11e423e88cf888a 0x283e1cb8474941b 0x273a508c4090b1d) (w 0x13dc2d149cf8b6a 0x285627b851e9427 0xbaa50bc6cb0d15 0xf641754a19888e))) (q (q (w 0x287617e837e9437 0x193e2c688610c9d 0x79c25284dd0a39 0x14bc0d184d889bb) (w 0x104c17548618a56 0x107c1754a1f881e 0x26364c686729443 0x10d4511ca1f0805)) (q (w 0x111450c4a2586be 0x8440b2820e944f 0x28a625a81a68423 0x13724f5c9eb09bd) (w 0x177435386110d1a 0x188431185e30bb6 0x9dc25b825f0c3a 0x13760bd85b90b6a))))) (q (q (q (q (w 0x176e2da89890b45 0xdfa2eec39311c9 0x1b542d14611872e 0x190a4c4c5e311cb) (w 0x267616e8001133a 0x85e10b821d133d 0xbaa0afc15f001d 0x118c38b499f8742)) (q (w 0x17a40ae4a2b8e26 0x28b61ed85ac8bd3 0x28be3c684670f1d 0x1e72518c5e10529) (w 0x97c10f881702f6 0x18dc2f1861d04ba 0x178e2dc85b505a2 0x18763c784610f21))) (q (q (w 0x28ce38a84610e2d 0xdfa245c4990915 0x11242d84a35867e 0x2c414e811a946f) (w 0x11a4066813a9473 0x28f636c85f29477 0x12362bb857b0919 0x87c217898d04b9)) (q (w 0x26724c6c2bf0762 0x16b251fc32b0662 0x14c1a44a4183be 0x4fa521c43b0872) (w 0xb32522c25d1202 0x17144364a478b82 0x11e40a283a890db 0x292617282e108ea)))) (q (q (q (w 0x16ea28ac3690a29 0x14f2525c8530b8e 0x137a148c4e50522 0x13142984a4d89ee) (w 0x28f651e8672949f 0x29460868431107e 0x19cc0a083710861 0x1b9c32086d90bf6)) (q (w 0x26721b8c4650dde 0xbaa2fdc3b3075a 0xb42529c421083a 0x106c5104a5584fa) (w 0x267e1ce899e9443 0x295e19781010861 0x14c429581db0a29 0x1a7435786768a2b))) (q (q (w 0x4ea34ec4e5085a 0x7fa52cc2c101fe 0x9449a49f793ee 0x12c1c04a5b8706) (w 0x1b9c2dd4a5d80a6 0x16ec44f86e294bf 0x298628384ec913f 0x1882531c9530599)) (q (w 0x19a2310c25d11ae 0x16ea46bc25d11e2 0x299635788f18dd6 0x30c3954a678caa) (w 0x2406480825c94d3 0x14043d04a6b8276 0x29b62e185bd0f36 0x29be1fb88f9027d)))))) (q (q (q (q (q (w 0x4ea538c2a70f11 0x66c0c948fb91f6 0x192632482dc94e7 0x221606b82c51109) (w 0x241c3464a758e8a 0x1e6c25b84a30b76 0x128c431858e8d1b 0x1e5c3cd8863896e)) (q (w 0x29de46185a2920f 0x1e5a483c9bb120d 0x19fc36f468d8d1a 0x35c162813e8dbf) (w 0x29e63c380630e8a 0x14fc28b81d509e5 0x29e253dc2e50ab2 0x1ab435785f70af2))) (q (q (w 0x18443cd84b70a36 0xdfc1c3856d0f3e 0x1e3c30e830b070a 0x29e63cb84f50aee) (w 0x1b8a53ec67f0cd1 0x22524c4c5bb1312 0x28c43774a7f838a 0x114c47287a09463)) (q (w 0x1bd40a384770882 0x1a9c28d8387071a 0x12dc25186870dca 0x29a41f14477880a) (w 0x71a472c4410886 0x91414d82330012 0x75428b88db0b62 0x241a534c54709e6)))) (q (q (q (w 0x1e543b28a690902 0xbcc53a490785ca 0x1e3c541c4631503 0x1e4453c878d0aee) (w 0x2a162bc87870f2e 0x254c03680d7127d 0x51c1c386f50e8a 0x24fe3c6847908ea)) (q (w 0x1e6c534848108ed 0xb9427a87950eca 0xa642f086ee88ef 0x1e240808a878b76) (w 0x6a453f87451126 0x29fe2a384f3042a 0xfec03a83b3147d 0x195c334814106e6))) (q (q (w 0x1bb41b8867f0bf2 0x35c16281010b76 0x118c3c987630f16 0x1614251407585e6) (w 0x1b2c36a868b0b3a 0xdc637186e90dca 0x12041b888530b75 0xf7c39587a114fe)) (q (w 0x24fc220845508a6 0x2a1420284090e1a 0x15b43cf85790f0e 0x118c2bb878f05e6) (w 0x13d43c88a790f1a 0x111421c43718f2e 0x146a1b8c3710b0b 0x29e642b85f9909a))))) (q (q (q (q (w 0x29fe3cb879b096e 0xdcc32b86df0b3d 0x29fc1cb878d05e6 0x1e5c27a8475070e) (w 0x15b43cf878f0652 0xf6c2a485770c3a 0x195e2ac87a107be 0x1cac523844314ed)) (q (w 0x11e40a189531376 0x1e8432b84090e1a 0x13d41ed855907be 0x1e7c2bb878f0af2) (w 0x291a32bc7910ada 0x190431346df9082 0xd0c540878c8c4f 0x33c13b862094ff))) (q (q (w 0xf8c22085a2950b 0x2a14386841d1513 0x1b5453f800f014e 0x1d942dd86e30dca) (w 0x1e7c2bb878f0f0e 0x151c42982150ada 0x146a53fc7970af2 0x10743538475070e)) (q (w 0x2a14371870d0dca 0x1e6c25b87871496 0x29fc3d088db0a02 0x1e5c27a879510a6) (w 0x15b43cf878f0af2 0x151c10a85770c3a 0x292e1b884e70cae 0x1cac53fc1010e89)))) (q (q (q (w 0x24fc22084550862 0x2a22545c78d05e6 0x2a2c1a1800f014e 0x1b9436c86d50ce6) (w 0x1d942dd86e30dce 0x83c0d34a898652 0x3c4079814702e2 0xf8c23c84d3048a)) (q (w 0x236c28085090b62 0x1c344298a890f42 0x151c52584050812 0x1e543c8861d0cae) (w 0xdc4273879709ea 0x1d942bc81970f0e 0x15b43cf85770f1e 0x1e2415f898881e3))) (q (q (w 0x11041ef8547112a 0x102449f870c81e7 0x83e53a8197880a 0x28bc3cf878f01e6) (w 0x10ec058854681e7 0x3cc3d0844d0ab2 0xd143c6800f05e6 0x1e1c3c780f1067e)) (q (w 0x139c2bc85770ada 0x1e5c27a876506e2 0xe04013837e81e3 0x26ec06b862081e7) (w 0x33c13b88fe857f 0xbcc49f870d0812 0x187453d8a0f0f1a 0x1e1c3cb87950cae)))))))) (q (q (q (q (q (q (q (w 0x1e7c2bb878f0af2 0xf7c1ed85490ada 0x1024067890c86e3 0x24fc1c3870d06e6) (w 0x1e3451782f308ea 0xdc421c8329067e 0x1e1c3cb83db07be 0x1e7c2bb878f0af2)) (q (w 0xb1453243718ada 0xe1c28d87450d5a 0x12dc179878d01e6 0x1e5c27a879b120e) (w 0x1e7c3c785790f0e 0x187407883710ada 0xe5c07944d38aee 0x1884541878c8c43))) (q (q (w 0x15e43c3879709a6 0x15dc3c880f10f1e 0x3f40868a7089a7 0x18c3a282c50282) (w 0x128c17683ef070a 0x1abc37285f70d0e 0xe1c28d86ad0d4e 0x11da1f7c4b701e6)) (q (w 0x13a41f7878d05e6 0x1e6c53484810a8a 0xb9427a87950eca 0xdc42bc87870f2e) (w 0x1c3430e879101e2 0x15dc3c784d30812 0xafa1f7c56d0f3e 0x1d43a242bf858a)))) (q (q (q (w 0x24fc22084550e56 0xfbc310878d05e6 0x101420484070e1a 0x1e1c3cb83c909a6) (w 0x15b43cf878f0af2 0x15dc30e879101e2 0x3c64dd858e80eb 0x1e1a1f7c86b0b1d)) (q (w 0x1e3c2bc8745057e 0x8542b6879f0aee 0x139c2a385770c3a 0x161403ac37100ea) (w 0x18944dd825c857f 0x35c1fc86690cfe 0x8543c38745058a 0x28bc1798445032e))) (q (q (w 0x139c19f85470f1a 0x1e7c1b88075057e 0x15dc2b687870f1e 0x1d62ba87970af2) (w 0x1d4536856d0f3d 0xdfc079830a80eb 0xdc620a8474857f 0x1e7c3c682f3041d)) (q (w 0x1e1c3c7861d057e 0x15e42bb856d0872 0xd9c1b483610f2e 0x1e84281879b0b7e) (w 0x1e5403a82eb0a0e 0x8bc44940758aea 0x11de06b813a841f 0x134e1b4836708e9))))) (q (q (q (q (w 0x190a273c87d0b75 0x121c16e86810da2 0x215c251838b0aa6 0x1a9c362868f0a36) (w 0x198433486e50cfe 0x13a617984b707ea 0x146a2a2c4b70945 0xfd41c486651096)) (q (w 0xe2625b82f309d2 0x13a628d89ad0b39 0x28bc17981970711 0xd9c15f87a10f1a) (w 0x1e2c1b0850706d2 0x13d426d87930ec6 0x1e7c536878f0f2e 0x26ec53143898f36))) (q (q (w 0x1ab4357863d0b0b 0xf5423a83870a36 0x12dc1c482eb07a6 0x13d429987950f36) (w 0x15d43cb80750756 0x29b42bb85790f0e 0xb321c4c56d0f3e 0x1984372863710a6)) (q (w 0x26ec179819707ea 0xf5430e8a0f0f1a 0x140c17583bf07a6 0x1e3c3cf8a6d0712) (w 0x15dc2b687970f0e 0x1d41d585750af2 0x155c2d640758f2a 0x190e16287448713)))) (q (q (q (w 0x16fc3d088db0711 0x34c1fd46578f2a 0xafa069c5fb147e 0xbac2ee86618676) (w 0xcf422384388cd3 0x28fc25c85208d0f 0xfe41d983ad0026 0x1b8c37286a707ea)) (q (w 0xdcc37486cb0cca 0x1bac357865506ee 0x43421843ad85e6 0x1ab623285ba8973) (w 0x128c25481990985 0x196e32d82dc8987 0x214a33cc67f0cf1 0x46421f420f841e))) (q (q (w 0x1d9651885ba8cff 0x212e3cb885f0f35 0x21f63cd887f0f2d 0x218243fc9bb148d) (w 0x1541a34893872e 0x1a2a44ac4ef09da 0x9f444f48ff9296 0x24362228874920f)) (q (w 0x114c2d6493f8c3a 0x1e844c4c5591297 0x214c3464a318b7a 0xb9421388950902) (w 0x292e3cb878d05e6 0x1e4422281971501 0x1e7c2bc87871496 0x1e3417980750ada)))))) (q (q (q (q (q (w 0x292e3cb85770f1e 0x5f4198832b01a5 0x128c25483730976 0x1abc332868b0caa) (w 0x16ec37486eb0d96 0x109c44a848110a6 0x1e1c3c987630f16 0xb942b6879f0af2)) (q (w 0x1e3c3c682f30792 0x299c1b940d38aee 0x111421c83290c86 0x21841c380d30f22) (w 0x1e543c682f31496 0x1e3c2bc87870f2e 0x34e03a856d0aee 0x10c42e9810b0001))) (q (q (w 0x1a0c47283290cfa 0xecc0be870d09da 0x10142048481090e 0x221434683fb094e) (w 0x136c3c987630f16 0x35c3cb879b096e 0x199437386d90ce6 0x1ab437486cb0d16)) (q (w 0xe6402f410b858a 0x11540618143024e 0x13c415f81bf038a 0x40419487890e56) (w 0x10bc21680fd021a 0x10241f4870d11ca 0x30e172878f080a 0x3c20dfc3870a41)))) (q (q (q (w 0x1b14339810b0186 0x1b8c37386e50db2 0x1e3c3c382c50d5a 0x30e3cb879b096e) (w 0x1d12078c57910a5 0x15dc2bc85330186 0x34c03a894b0f42 0x1e44449856d0f3e)) (q (w 0x1d43ca80d3121a 0x254c34640c38ada 0x65c1af84ed0902 0x34e3cb878d05e6) (w 0xeb4368838b1231 0x1a342a984870d02 0x1d8c3c585bb1096 0x1e6c3cb82f30f26))) (q (q (w 0xeb646d85ac8217 0x34c085c8530215 0x1e341a6878709b6 0xfa64cf88608767) (w 0x1e8434387910766 0x1d42998669075a 0x1e7c2bb878f0af2 0x1e5406182eb0ada)) (q (w 0x28bc49f86688187 0x21543cb43b38f2a 0xdca32ac3870f36 0x1aac32a466585e6) (w 0x26ec2c586c90d96 0x15241ed83df08ea 0x19563cb879b096e 0x19a4069885310bd))))) (q (q (q (q (w 0x1e543cd865505d6 0x1e3c2bc87870f2e 0x30c2a4856d0f3e 0x34e03a85770766) (w 0x26ec0cb864f06e5 0xe5c1ef878d05e6 0x34c4308387133e 0x15e43c387970f2a)) (q (w 0x15242b6879f0f1e 0x30c29f84ed0652 0x30e03a85770766 0x170c51883e90f35) (w 0x1e542b6879f0186 0x131429540c380ea 0x30e2ba80c281a7 0x4f21d9c38710a9))) (q (q (w 0x9cc16843e980da 0x1b449c813c8c9f 0x195c2e1879e8cab 0x31e05380c68caf) (w 0x642245c1590915 0x127c2b3419182a6 0x15a624f85688acf 0x8da247c159091d)) (q (w 0x5540e3423782ae 0x72e0aa81ca838f 0x6520e4c1550391 0x55c11c419582a6) (w 0x12be24d84ae8473 0x8d22b2c49f0ac9 0x55c119423582ae 0x15ae24f856a8467)))) (q (q (q (w 0x144a0e6c1550399 0x126c26a4513893a 0x135e24d84d689ab 0x144228bc49d0a2d) (w 0x126c26c4511893a 0x19ce24f89e689b3 0x2792340c15913c5 0x564246468b82b2)) (q (w 0x190e1618642891b 0x215a0dcc14d0371 0xb5417d468d8b86 0xcde16b833685f7) (w 0x8922aac4970aa9 0x53c1114225829e 0x5fe0a5817e8447 0xeda24ac49509fd))) (q (q (w 0xb641dc43b785b2 0x6de0a681b68773 0xbe20c0c14b0301 0x54424242f985aa) (w 0x5460a88486890b 0xb2a243c465107d 0x170c43244ff856e 0x11de16284768d5b)) (q (w 0x2912357c4551491 0xb5c51f46c9858a 0x17ee16c85fa8d97 0x98a32ac46b0ca9) (w 0x1704443426382c2 0x1b8e30989488da3 0x22e9c5d30001 0x173400045d58baa))))))) (q (q (q (q (q (q (w 0x173e2e780008b9b 0x572000c5d10001 0x17fc0ae45d18bfa 0x17fe300815c8bfb) (w 0xb720aec60302b9 0x1bbc2dd42dd8c8e 0x17b636c85ec8b77 0x17322f7c6410bdd)) (q (w 0x1b4c2fe45cd8da6 0x173e36185ce8bfb 0x17fa000c6a50001 0x1a9416e45ff8d4a) (w 0x180633e865e85bb 0x17522e9c67d0ba5 0x54c00745d58c6a 0x58e0b1800e82a7))) (q (q (w 0x3a0acc159001d 0x55c007415582aa 0x5860b0800e82af 0x3a301c743001d) (w 0x1dfc00746358eee 0x191e3be800e8c83 0x3a32fc729001d 0x1de4007467d8f02)) (q (w 0x1e0038170801f 0x5c2005c00b02e1 0xb6c242400d801a 0x54616d815082e3) (w 0x5420b8c49102e1 0x126424741518922 0x12160cf84ae85b7 0x11da247c5c109fd)))) (q (q (q (w 0x1194528447788d2 0x12be2e188548923 0x128a27fc4611319 0x214c43e46a5927a) (w 0x22541c385bd141e 0x15b42a184750f3e 0x18741d687a10af2 0xf541de83d307ae)) (q (w 0x1d43ca82eb077e 0x17043d043bd8186 0x1b4e1c384ae8d87 0x1e4443081970215) (w 0xcf41ae835f05e6 0x1e84517878d0b7a 0x1e3c334879f09da 0x15b42a18787075a))) (q (q (w 0xd342bc85410aee 0x1e543cb83bd05ca 0x30c03a84db0a66 0x30e4dd884680eb) (w 0x1d2085c5c50f3d 0xcbc33240758aea 0x1e821dec78d032f 0x146c27a84f7075a)) (q (w 0x1d43cc8795096e 0xe1c1cb83bc875b 0x59426c85308ccb 0x218436cc99303b6) (w 0x22dc332887c8dcb 0x1e443c7861d11e2 0xe1c3d085bd0f2e 0x257c28e46e788ea))))) (q (q (q (q (w 0x2c00381568dd3 0xeb61d6879a8dd7 0xef2377c387073a 0x17a21dec387071e) (w 0x167a25dc4bb097a 0x180430d45e98dae 0x1ca602881c88c03 0xa9c15181d30391)) (q (w 0x147a3a1c0090166 0x1b4371477793a6 0xe7432b879a8dc7 0xce415f465786ce) (w 0xe1c33283ac8ef3 0x1e7c3c780750f32 0x15dc30e87910ada 0x217431b887e875b))) (q (q (w 0xf7c3d08547041e 0x15e4245845307aa 0x1e54175856d0f3e 0x83e03a85770c3a) (w 0x1e641ed85590dcd 0x15b43cf857700ea 0x1c3410a8a848ccb 0x11d41e9841d0a8e)) (q (w 0x1a9c45b8665075a 0x83c078885d11e2 0x15e43c387970916 0xbac2b6879f0f1e) (w 0x1d42bb861d0f2a 0xeb62ec85f2841f 0x15b43cf85c5041d 0x26ec4ee84ae841f)))) (q (q (q (w 0x1e5c1c383970f36 0x17662b6879f0af2 0x974460863b14a9 0x1c342a380cf042a) (w 0x11d44dd841d07b6 0x15dc3c7848b0bb2 0x1d4521856d0f3e 0xbac22283bf0c86)) (q (w 0x15e43c3820f0f2a 0x83e2b6879f0b8a 0x5f41c5803d0bf5 0x146c1bc8431085a) (w 0x1a9c45b8679094e 0x217447886ed142e 0xcbc17980f111aa 0x1e6c3c684f7096e))) (q (q (w 0xd9443082bf0f42 0x11041b4835f11b6 0x1e5c3b187930f2a 0x1e7c3c785790f0e) (w 0x1874107834d0ada 0x1d43cc87910aee 0xe2e080847681e3 0x10940a1872b0e8a)) (q (w 0x22dc1de847b08ea 0x214c2dd88f11102 0x15e43c3879701e2 0x83c172856d0f1e) (w 0x1e643c885770c3a 0x142c430407580ea 0x170c3d0879b01e3 0x1e7c3ca86570b7a)))))) (q (q (q (q (q (w 0x1bba1dec20f0ada 0x10e4517854109ce 0x1e7c2bb835d071e 0x15e422388530ada) (w 0x1bd406b86e2894f 0x109417981470e8a 0x11ec23a878d080a 0x111c42984a70ef2)) (q (w 0x83c17283bd00ea 0x15dc2b687870f1e 0x4f203ac7970af2 0x10ca107c379126e) (w 0x13c1a543bd9252 0x139e1c1837f094f 0x14ac29881db1325 0x16c40ef85128bb3))) (q (q (w 0x1aa2321c94b0bf7 0xe1c28f45e98bd2 0xe7c0a2847a8caf 0x17a428f466588b2) (w 0x34003895a8dc7 0x40451d46e78016 0x13240eb820c8ddb 0x142c295852f0b66)) (q (w 0x1df61ae84388ddf 0x1b7203ac57500e9 0x152c22085a112c2 0x114c3d080750f3a) (w 0x12dc1c3879505d6 0xdda3bfc7970f36 0x2672034c06905ee 0xcc41958103080e)))) (q (q (q (w 0xbcc216842f07ea 0x214c2bf878f0762 0x23f4338885d00d2 0x118c2d086d51246) (w 0xe5c1d3878d0dea 0x1e2c3c983870efe 0x1cac22083c90ec6 0x152c222879108aa)) (q (w 0x1e8403a879d0f3e 0x1e5c3ca82eb08a6 0x1b544a9885c8207 0xcae3d0854b0b42) (w 0x16e430e857f0185 0x11043cd84b70656 0x1d43ce854b088a 0x1e5417584530f42))) (q (q (w 0x233421740c38f2e 0xec453f842e8657 0xcc603a879d0f1e 0x19c4198857f0b09) (w 0x167437086d51082 0x1cac220886109ea 0x152c222879108aa 0x114c3d080750f3a)) (q (w 0x40c061879505d6 0x230c52340c38f3e 0xcc623287448207 0xbac22287910186) (w 0x26ec4c240c38f2a 0x152c220857d10a6 0x1e743cf84530f42 0x30c3ca82eb00ea))))) (q (q (q (q (w 0x101e2b8861c8187 0x128c21686790d1d 0x14ba2c2c32f05e6 0x214c368461d89ea) (w 0xbac22987a10ae6 0x30c20380c30f2a 0x30e3ca82eb088a 0x13c001830b0705)) (q (w 0xafc395c34b080f 0x1e061eb85b08eff 0x145a3c4c21f14d5 0x13b4279883f83aa) (w 0x212e4a98886908f 0x1a5242ac02502a5 0x152c43646958baa 0x140444a485784fa))) (q (q (w 0x137c4f7866690bf 0xcbc179848307ea 0x259452648658762 0x21b62a584830d1a) (w 0x256a198c3310f21 0x184c511841101be 0x86412d487d8f2a 0x15f42eb81730f0e)) (q (w 0x12fc26086490966 0x1e5c27d84f9096a 0x257c1d986570a42 0x25f431b863d11d6) (w 0xb6c43e870d04fa 0x21d41bd879b0f32 0x10ec029894d141e 0x1d8c3c587930872)))) (q (q (q (w 0x1e7419885b90792 0x184a10cc475070e 0x86619882190776 0x212c10c840f0c25) (w 0x30c3ca82eb00ea 0x15cc42940c38f3e 0x1b443d042198186 0x12fe2fd85ac8767)) (q (w 0x86444344c18aba 0x13e607e843a8433 0x10e22ebc55d0b59 0x195e1d585fb8652) (w 0xb42368c33f108d 0xbcc25147938c7e 0x18fe31f82ce908f 0x212e10f88ed12f9))) (q (q (w 0x30c10c85710c25 0x86612885b28187 0x16b42d982510acd 0x1b9e3ca86e690a7) (w 0xbea1dcc65b0771 0x120c26f4017802e 0x14043cc832f05f7 0x1754325465b89ea)) (q (w 0x117422f82ea90fb 0x117e1ec8a2c88bb 0x13dc2ce487f90a6 0x224e2bd8860910b) (w 0x230e18c83150a55 0x2336297831f0a59 0x5e1ba801706e5 0xbd41fc801306f1))))))))) (q (q (q (q (q (q (q (q (w 0x239624484ec91ab 0x14e429b80a3076d 0xd641a884de91e3 0xd662a5888486a3) (w 0x221608c83450879 0x246615382ab0391 0x1224472835f1129 0x239612282368913)) (q (w 0x24e618e8321114d 0x24f6313821504b9 0x24fe21e80b30789 0xb94223833d0d0e) (w 0x256e4cf847a9293 0xfd24b0c3210bb1 0x2d43a1496585e6 0xb7c26385d88e87))) (q (q (w 0x2cc1a4843c931b 0x267652183c50012 0x229c44a84c71389 0xe3429049bb8a02) (w 0x13cc1b4883e93bb 0xca44f5483f89da 0x278e21d843d0756 0x20ca4f2c50309d9)) (q (w 0x14aa419c3d906ca 0x24fc21c49e78a06 0x27ae088843a927f 0x16c219ec33d14c1) (w 0x8da511c55f0552 0x8de15082a50162 0x832516c2510ad1 0x33c3c34a2f83a2)))) (q (q (q (w 0xa16142828b0e1a 0x1e3a518c99f114d 0x259251fc2f30ae2 0x267c4f349658762) (w 0x2916065813a93cf 0x291e1b483610871 0x24fa1b2c36505d5 0x2926368883f05ca)) (q (w 0x292e43a83d3127d 0x29461bf8317057d 0x24fa530c3d310e9 0x7540e34a638672) (w 0x14f4120855494cb 0x157417542418a6e 0xf7c1eb88748aab 0x130626082ea94cf))) (q (q (w 0x175e22785d705d5 0x3da524c33f1491 0x29a6185802b0042 0x29ae175850710a5) (w 0x13cc536c04d0701 0xf645304a718686 0x279619d89e494c3 0x5de25e81770949)) (q (w 0x162225ec2570b15 0x35c09f4a759332 0x29fe17684a294f7 0xdfa50dc35f1435) (w 0x45c21f4a818632 0xd842954a838786 0x26f61c889bc950b 0xbac1ca84cb0bb1))))) (q (q (q (q (w 0x28761ca8a1c9513 0xbaa330c2df0cc1 0x140449c8a8b88be 0x234c2538382951b) (w 0xbf427344a78606 0x1b661b086d8951f 0x2182548ca850bb1 0x15941f146d98db2)) (q (w 0x27ae1e189ea8acb 0x14ea549ca7d0d75 0x142c4294a958a92 0x66c0c84a9785ca) (w 0x2a6617285128323 0xfd254dc3b107ed 0xec45374a9d8762 0x24a41fd4a6f819a))) (q (q (w 0xf1c2014a9f885a 0xf1e49a80050046 0x24fa464c8c9052d 0x2a865108415088e) (w 0x139a535c8db14d5 0x24e42734aa3862e 0x1662552c2df062e 0x41427f4aa78abe)) (q (w 0x11ec20f88da89ff 0x141c2d64aa988fa 0x2aae510859708de 0x221c556c5c70f35) (w 0x259424186a4955f 0x2aac3cb879905e6 0x1e7429584b5098a 0x105403a850b0f1e)))) (q (q (q (w 0x1e54202841f1442 0x1c340668a9e898b 0x1e3c0a383b10e8a 0x15c44c08a3f0f3a) (w 0x15bc2cc87970ada 0x1e6428685a5065e 0x132c453852b0a62 0x131423a844111b6)) (q (w 0x1e343c887951552 0x2abc1d988870216 0x28fe29185ac898b 0x1e640cb88bd0d3d) (w 0x16b44cd878f0cb6 0x15742b787970ae2 0x267c22983870f1a 0xe8403a879d0f2a))) (q (q (w 0xecc55784c50216 0x2a7a262c8870f22 0x165c2d6465b8652 0x1e6c555c50b0a56) (w 0x288446d838f0b8e 0x13144438795083e 0x2ac6443810b0766 0x1c341c080cd0cb5)) (q (w 0x51c04883b10e8a 0x1e3c2b689810f3a 0x169417682fd0b32 0x14ac29884e70a1a) (w 0x171c3cd84cb114e 0x110426288d10f22 0x11d422b879511b6 0x42c1d988871562)))))) (q (q (q (q (q (w 0xe5c556465b910e 0x1314443865b0e1b 0xbac1e98a42898b 0xf1232dc50b0a02) (w 0x14ac3cd4791816a 0xd842d685970b8e 0x105420d8075127e 0x11243ca841f1442)) (q (w 0x221c26285c10f42 0x1d432d887e955b 0x42a32dc4490f2a 0x24fa558c887155a) (w 0x288420a841b06ba 0x196c2e1879a86bb 0xc7403a835d0f3e 0x17043d084491562))) (q (q (w 0xd7626288870f2a 0x2ab432dc38f1441 0x221c085835d0f2a 0x11d422486c286bb) (w 0xd7426288870d87 0x19c2e986c08f3f 0xddc03482410442 0x189c45b89a304ba)) (q (w 0xfec33586670cc6 0x92c3c386e7050a 0xbcc24183ab04da 0x1e6452185990ae6) (w 0x1434291879d0f2e 0x15bc51b899b0f1e 0x15c42eb86f500ea 0xe9c1d083c90aba)))) (q (q (q (w 0x1124557899f073a 0x1e542c183b30b36 0xd7426287630f16 0x42c3cf83870f1a) (w 0x1c343614067910e 0x1d62248a0e80d3 0x13141ae806900cd 0x16dc3714067910e)) (q (w 0x42e1b1805e80d3 0x1eda142c105085d 0x2414247435d84fa 0xece27b897a86c7) (w 0x2852262c1a903f5 0x4242ea46c193a6 0x11541754109820e 0x116623a845588b2))) (q (q (w 0x1eb4006800b0ed1 0x940f981908d87 0x7ce00386c28323 0x13ca256c4ad03f1) (w 0x149c0fd46c3938a 0x7fa371c1c3123a 0x16c2373c9f7032a 0xec44954245848a)) (q (w 0xcfc52546f5953a 0x1d8e1ec8a188e1b 0x1e1e21e80b30871 0x28823c5c0cd128d) (w 0x10ea3c6c41b13ce 0x16023cac3d907a6 0x25923cbc48b0a8e 0xfd21dec3b1077a))))) (q (q (q (q (w 0xd1a3ccc4331252 0xd1e27984ef06c2 0x7ca3cfc3291239 0x8c415141f38f5a) (w 0x241625b83ee8463 0x4ba258c4b10329 0x652097c12b014a 0x2c4150491d833e)) (q (w 0x75c297492b854a 0x4a40ee805e928f 0x119409e4127824e 0xf5c2b341298202) (w 0x113c21d41dd8a82 0x27ec4d189e28a83 0x274e4b086d892f7 0x176a02dc1d900b5))) (q (q (w 0x262c28d41d989ee 0x27de1ca837e93cf 0x12a4359c6b30a6d 0x13944bb85209433) (w 0x594101888c955b 0x2ac6420897c955f 0x1b74374c5b50dd1 0x26ce13989b29567)) (q (w 0x87c55ac5b90b6a 0x55e0568156956f 0x10fc21e83d506c9 0x1b0636088b086cb) (w 0x16e42da89b911dd 0x26be0d989ae91df 0x29962798a6509d9 0x12a234cc69909c5)))) (q (q (q (w 0xc541b24ab985da 0x14da55dc3850702 0x87c29d4abd8906 0xfce2dc83f2957f) (w 0x87c12d4ac182f6 0x2b160d9883c9587 0x202a563c17b11dd 0x2b2624d849d0a56)) (q (w 0x2b2e31b88eb04b5 0x18cc566c9990b15 0x16a62d48a2c959f 0x268c27289710a79) (w 0x120c0f6860f13f6 0x183e0ef851683db 0x7b610f81b303d9 0xa8a4b8c3c5087d))) (q (q (w 0xf5421e49199232 0x19fe33f8a2d878a 0x762568c9990b3d 0x9f438a41d98906) (w 0x280e1808a0295a7 0xe542ec83190705 0x11343c0854095ab 0x196c23d444d85c2)) (q (w 0xd0c4d5465b88f2 0x16d450847818006 0x2b5e18c830a9423 0xc2a56ccab10d61) (w 0x21144e7430b862e 0x9f4204884585a2 0x14e256dc5b90b6a 0x132c2954add8906))))))) (q (q (q (q (q (q (w 0x13bc1b084f295bf 0x1bc03b86f295c3 0x1d3403586f695c7 0x35c1fb46f795c6) (w 0x1d6c07f873895c7 0x14142774ae58f8a 0x2ba606b86c895cf 0x2bae2e085c71051)) (q (w 0x1f6c40a82f306f1 0x13bc30782a495db 0x174c305460f95c2 0x1c32041b7836e) (w 0x1daa577c80d0016 0x2bc63e0800b000e 0x7e2463c8c70e8d 0x2c003815502a6))) (q (q (w 0x7e4025885482a7 0x34578485583f6 0x2bce495885495e3 0xa920a9c00d02a5) (w 0x54c0dd8af395e6 0xaf43024af58eaa 0x1d643cf83748c0b 0x1a431b84f71246)) (q (w 0xe342dc85b705a6 0x2c301479f8a96 0x1d540068755000e 0x1d34031879e95ef) (w 0xf7c2b3479f810e 0x1d8457cc5b30b5e 0x8bc0ff875d0f3e 0x9b413182a10316)))) (q (q (q (w 0x80c379875b0ebe 0x7440eb81db0402 0x7e2100caf70e92 0x2bdc0dd820104ca) (w 0x26942c542018e92 0x1e7e568858a84c7 0x9fc4a982b70401 0xaf43028283050e)) (q (w 0x14c41b389928403 0xec450c427f8a5a 0x92c150428385e6 0x6840ce81f8934b) (w 0x2b4615582369433 0x269257dc50d155d 0x141444649a58486 0x267c2984afd82da))) (q (q (w 0x2c06197837295ff 0x7f2581c3690a25 0x70c1a34b05833a 0x2c1e2ba8796868f) (w 0x122a584c4b30b01 0x151c0e18b0b8aea 0x8c611880b31256 0x2c0e2d78b030b61)) (q (w 0x1fc0fb4b0d849a 0xb2a0c2c205030a 0x108c23c41f79596 0xe7c1d182ea9597) (w 0x81c1018af6961f 0x5940b58af49623 0x1a2a57ac1df03b6 0x6f45734b138eaa))))) (q (q (q (q (w 0x2c562df851c837b 0x28640fe804d0395 0x6760d0819d02ca 0xdca58bc4b70a39) (w 0x2632485c3f51216 0x266a4c6c2e1133e 0x16ca10cc5010432 0x12ac2964b1991b6)) (q (w 0x6cc3ac8ae715fa 0x16b42ae892d1106 0x59437b88db133e 0x1d2415b81d703a6) (w 0x14341d08b190556 0x12b455744ab8eaa 0x236c4cf85ad0aba 0x12ac3a2852d03a6))) (q (q (w 0x14341d08b1903ae 0x12ae1d383970eaa 0x12b62af82a90b5d 0x1ca64d28729132d) (w 0x1d5429884cb11b5 0x146449248839446 0x2c66432874c95cf 0x52402882090391)) (q (w 0xa244cb88bb134a 0x236c20f845b0b32 0x140457388830a4a 0x1d542af8a23095a) (w 0x6842cc48838b36 0x133429585310b4a 0x1d5446d8925083e 0x5224cbc5190b36)))) (q (q (q (w 0x16c41458ae7855a 0xe9c23c855d0b32 0x1d54298899f1637 0x267c23a4b1d899a) (w 0x1664590c55d163f 0x1d5458e81a11647 0x288258ec997099a 0x2c9e2d68b258a16)) (q (w 0x265c3aa8b1d0b26 0x7aa441c88315ee 0xbcc067817b0bbe 0x1d3c47487450dee) (w 0x1d5c0ce8387074e 0x15bc4cd85310ae2 0x6843858b1f0aba 0x231c3a387550516))) (q (q (w 0x283c3a684cd0ae6 0x13344cb8b23132e 0x24ea2efc8830eaa 0x187c4d1853d146e) (w 0x87c280825d12ba 0x1d742d7870b019e 0xa243a388c70e9e 0x15c42b6826d0496)) (q (w 0x1d5c3a485990ae6 0x11d23a2c55f0ade 0x1d1426588db147e 0x1d542ef8af70abe) (w 0x1d162ca85df9106 0x16ba441c5ab0a55 0x20cc441855f164a 0x265c57b48338eaa)))))) (q (q (q (q (q (w 0x1d163a285df1066 0x177c2c98755164d 0x24b448345df8e8a 0x1d243af82b70e8b) (w 0x1d143af48338e16 0x47411881c89107 0x8a415082a300a2 0x177c441870a8453)) (q (w 0x139c58c87568463 0x1d7437a82ed0afa 0x249422d87510452 0x89c15180fd146e) (w 0x142c3ac82310c0a 0x16bc22084f50a02 0x102441982a90b62 0x1d7c28c859b0e9e))) (q (q (w 0x10c2114c70b0bbe 0x15fc3024231865e 0x1c2c2ef875f0e8a 0x45421d42298452) (w 0x1d1647f84a28deb 0x1382359c6b30945 0x22fc0f548338366 0x22fe19f83809107)) (q (w 0x1c52463c3b1153d 0x1a247fc70f0afe 0xb941d4490789ee 0x1340fc43a985c2) (w 0x265e0c18af69277 0x7f258cc38708e9 0xe9c37b493b9276 0x2a4c29e46f7872e)))) (q (q (q (w 0x7f2549c3b11536 0x2b520d1c1a3033e 0xd2c41a4ad585be 0x7d41534b1d85be) (w 0x2c9622588769647 0xbaa593c54904a5 0x104c3b14b298ac6 0x2cb619280fa9657)) (q (w 0x1a2a340c4990d01 0x1264246468b8932 0x2cbe1f288c4891b 0x42a2d4c3df0b51) (w 0xb4258410b8092 0x12c62e088b0805b 0x285225cc4650971 0x343754a158b7e))) (q (q (w 0xe561ca8ade8dd7 0x284a319c5bd0c65 0x11a45714a138b7e 0x2a6e2308a9a95c7) (w 0x295a57dc16d15f5 0x118c0cb4a5788c6 0xfa623583e8832f 0x2592447c465111d)) (q (w 0xc74552496588c6 0x29ee2348a7a954b 0xee2598c5c3162d 0x15c444942d985b2) (w 0x1b062e386c08773 0x25aa0dbc14d036d 0xba422648938b6e 0x25ae0b28afc889b))))) (q (q (q (q (w 0x2352274c5bf09d1 0xb7c3bc48d588ce 0x26162e089848ef3 0x1e621dec4630779) (w 0x118454f479988c2 0x29be2328a6e953f 0x1e2a249c4930975 0x119c48544bb88d2)) (q (w 0x242e20d8aa08f17 0x1612482c2bb1209 0x171452a458588ce 0xb06160888e94ab) (w 0x29ea447c4611539 0x170c1ac4a7b858a 0x170e0b68aae86b3 0x22224ddc2df1375))) (q (q (w 0x17044394a9d8b82 0x231e23088c690e7 0x2412432c46710c9 0x75428949058b8e) (w 0x1f063e08af09543 0x2abe00180050235 0x72a578c20915fd 0x2bf60fc893b03aa)) (q (w 0x7f24c9c2df1325 0x1a140a84b3382e6 0x126c24e852c82a3 0x1f84179881a8d0b) (w 0x6340c1888c966b 0x264e4c984d8966f 0x13bc2768055038d 0x5fe303817e9673)))) (q (q (q (w 0x181e04380850c05 0xbcc59dc57d0ead 0x13bc5708516967b 0x205c25b882a8a2f) (w 0x2c006867c95c3 0x1fca59fc80f000e 0x1825a0c7ef0a96 0x20c04b406186d6)) (q (w 0x7f4242838286d7 0x2ac0c9826a890b 0xec429b4193800a 0x17e62fc858a9687) (w 0x204243dc87b06ed 0x2d16407880d0a96 0x19f43c2854b15dd 0x2d14003800b001a))) (q (q (w 0x17602e81e28f0b 0x1c005800d02b1 0x89c3754b478932 0x14e44c5851c9693) (w 0x262e2db8483096e 0x276604389d90709 0x2d2e3da854b0f6d 0x151a5a6c8710eb9)) (q (w 0x29408e4b0b9616 0xa8415182530382 0xa94029811c84a7 0x25744234b4f9256) (w 0x2a025a8c74f0eae 0x294218fc4d7063e 0x62c4a944d788e6 0x15cc5a64a818c06)))))))) (q (q (q (q (q (q (q (w 0x26b450a4b4d8af2 0x8145a449ad9426 0x62c03f826b03fa 0x8bc150407f81ba) (w 0x2bd458984ee96a7 0x2bd615b87490386 0x180a589cb1112a5 0x8c0558b558096)) (q (w 0x16c42b9856696af 0x2d6628982e506d2 0x2d6e2bc816502ce 0xdd4194857d0d85) (w 0x2d6c0e1888b00c6 0xe3428f86a71246 0x60c2bc85b90b6e 0x1d6c15b87490c0a))) (q (q (w 0x1b0e27a8953040e 0x70c445892b0c0d 0x1d345ac82b70e92 0x15e40b281670d86) (w 0x254c10386050306 0x70c34585168d87 0xadc3a486c30a22 0x254c103860502ca)) (q (w 0x258c3538b148a23 0x257425b84e10a2f 0x15cc3af875909ee 0x14b43ad46c38ec2) (w 0x13842c784f5096e 0x199c47e89ef0d8a 0x1d6a491c75f0b6e 0x163c43884b70452)))) (q (q (q (w 0x9b42dc85b70b1a 0x8a6126875f0402 0xe1619483850e99 0x186425182f105b9) (w 0x28c1d782230926 0x21c427e85370a72 0x13d41a985af0ec2 0x258c4bf84e509c2)) (q (w 0x92c11486c5106e 0x1d2c57b823b049a 0x6a415c87530e82 0x25743ae87590376) (w 0x1d240e1857d0eae 0x10242bc8953056e 0x80438585730ebe 0x8a6302857f0e9e))) (q (q (w 0x1d344af81bf06fd 0x163c5a882ed0d9a 0x14b43ad84b710c6 0x1394270832909ea) (w 0x1d642db883712c6 0xadc3a4891b12ba 0x18443a641bf8eae 0x15fc3a782ed167a)) (q (w 0x10fc08b860685e3 0xddc1d587510e9a 0x16e417883f5111e 0x15e43ae82b70e92) (w 0x7f4031857f0e9e 0xd22178c531070e 0x1a7c45e82f106fa 0x14c428584f509c2))))) (q (q (q (q (w 0x2d3425b875b0a5a 0x6fc362858d0b1e 0x7f43ac895d1246 0x6844a9891b1276) (w 0xadc3a485b7034a 0x15f43ab826504da 0x15fc3a784090af2 0x8a43af82010e16)) (q (w 0x5ac58641bf8352 0xa3450c89528453 0x18142b981bf134a 0x6fe10082b70e92) (w 0x2a6a100c5b704c5 0xaac57b42638812 0x2be454c856684cb 0x10dc5a7428d9606))) (q (q (w 0xd2658881f885e3 0x18ca1a9c5730c09 0xcae2dc84430656 0xcac3b082a904c9) (w 0x1d3c0c1875d0762 0x9ac39387510af2 0x2ac08781170afe 0x6fc49582a701fa)) (q (w 0x181411683530ebe 0xcaa132c2b70e92 0x9944a9432b8762 0x1d240898a8084cb) (w 0x2a02089c605056e 0x1d8419587510232 0x1d7407e83530ebe 0x18142bf874f0af2)))) (q (q (q (w 0x1d2415381130e4e 0x265a089c265056e 0x44c4a982a90556 0x44e30282b70e92) (w 0x254a195c02316a9 0x44c135832b03fe 0xa9c1328605037e 0x21ea089c2b70e92)) (q (w 0x1bcc4ee82f3071a 0x181c10284b70e9a 0x7e43ab874f00c6 0x1d6c2be857f03fe) (w 0xaac5a481830692 0x1d7c2dc85b70eaa 0x1814113826506a6 0xcae15b87490226))) (q (q (w 0x13d427b84f10eb1 0x1ec379838d00d2 0x994303874d009e 0xe34483875880d3) (w 0x61434586f30c1e 0x1d8414e80690c06 0x8bc3ae832b10e2 0x89c1a4875b06a6)) (q (w 0xadc3a486050226 0x1a613286070e9a 0x1a45a481d703f1 0x1d2430281130eaa) (w 0x13dc4c54069856e 0x254444587570eb2 0x1d7c1a4875b00d2 0x21c43b08227042a)))))) (q (q (q (q (q (w 0x44c117875d0656 0xd4c15b87490c0a 0x12dc2e1875a80d3 0x14e435c886f094a) (w 0x1d5c57a81df12ba 0x5cc0c1818d1692 0x1d54195887100d2 0x1d7410a83530ebe)) (q (w 0x1d243028113045e 0x2bca034c953056e 0x1a415b87491622 0x89c150407b92a6) (w 0x1a430282b70e92 0x12dc3ad807b80f6 0xa82089c3530ebe 0x61615b874900d2))) (q (q (w 0x63614681db15f1 0x215410285110de5 0x1d5457a8b4909de 0x1d2415282650c0a) (w 0x8be4a98069056e 0x13ec00d85fd02fd 0x21bc4c584a50a8a 0x80435c827904f6)) (q (w 0x8bc3ac895d0a72 0x1d6c0c282150576 0x12844e2811300f6 0x1d7c12a87530e82) (w 0x1a45a9875d06a6 0x1ee15b87490c0a 0x2cea089c57d0c09 0x215203dc60500f6)))) (q (q (q (w 0x44c4e2822f031a 0xa94132851912a6 0x1ec43882a1044e 0x1a41a98b530eba) (w 0x1ee15b87490c0a 0x1d6c589885512a5 0xa84152822700f6 0xadc3a4826500d2)) (q (w 0x10fc3a840698c0a 0xa34361407b8652 0x70c0dd81a90eb6 0x15cc03482b70e92) (w 0x44e302857d0eae 0x2c4c0fe801d034d 0x2d2413386030226 0x6fc3aa8227045a))) (q (q (w 0x1a40e081bb0c0a 0x9aa0bfc2b70e92 0x60c0fe818596ae 0x18140df8af71626) (w 0xadc3a480690376 0x6fc0fa8184831b 0xe120c2c0690c0a 0x258c1fc84e505e6)) (q (w 0x1a40d485b911fa 0x163405c8b26834f 0x69c2f586c501d2 0x374385827d0812) (w 0x62c13580c90056 0x1d6430281bf0b6e 0xadc3a489530386 0x26f43a640e980d2))))) (q (q (q (q (w 0x9fc29882830ac6 0x94c0b981ef0a92 0x43c08b826b0ea2 0x63407486030156) (w 0x6ec30281bf0eaa 0x61403481c30382 0x254c15b87490546 0x268c5a18750831b)) (q (w 0x12943018689022e 0x70430281730316 0x7d615b874900d2 0x10242c681a70d89) (w 0x1fc015870b04fa 0x32405582130c06 0x15240fa826b03fa 0x1b0c25b81671606))) (q (q (w 0x6140c6875b0226 0x16dc3aa817f0546 0x7040dd81a9037e 0x15cc3af875d0eb2) (w 0x1d5c4ae857f0e9e 0x254c0e186050afa 0x1fe03482b70e92 0x9ac129854903e9)) (q (w 0x180c055810f022e 0x6140d18af701d2 0x6ec30281bf0546 0x1d2403489530382) (w 0x12d43af8757056e 0xe1c27a886081d3 0x22f44fd837709c2 0x2d44179868f0d12)))) (q (q (q (w 0x133c04380630e9a 0x2d2408986030346 0x12d40748227045a 0x1d5c3a7895d00fe) (w 0x1d542be85730afe 0x6ec0d486050b72 0x254c0e187590382 0x1d7403482b70e92)) (q (w 0x69c31b82d280ff 0x1c2c4ae827d0812 0xac06e87570ebe 0x15f42b980c90046) (w 0x62c2bf826b0e9e 0x1d6430281bf0b6e 0x1fc14d89530386 0xae15b874900d2))) (q (q (w 0x218c31b82ed034d 0xaa4589875b05a6 0x254c0e187590b6e 0x9f403482b70e92) (w 0x18142b9875f0812 0x23f4131875081bb 0x163422086c513da 0x3a63b08b4d1126)) (q (w 0x1c2c13e840901ba 0x9a405780d903fa 0x1fc3ae85b70192 0x25740e0802b0c06) (w 0xadc3a489530386 0x18142b9875f00d2 0x43e4c9827e81bb 0xaa4361875b166e))))))) (q (q (q (q (q (q (w 0x1d540c181ef15ee 0x1d240e181bb0352 0x15cc2508069056e 0x16dc07441138c0a) (w 0x1d7c20482b70e92 0x1392074c6050ae6 0x23f44b1826300f6 0x28a203dc0690352)) (q (w 0x1b14075858f005e 0xaa457b807b0bd6 0x7c413e840901d2 0x2bc06c80dd0e16) (w 0x1d7c089826b0192 0x18140df85b70ae6 0xa6c3ae87590376 0xac301807f053e))) (q (q (w 0x254c0e1895d0382 0x2cec03482b70e92 0x15e4302857f0e9e 0x45c42a402b8c0a) (w 0x12dc559859e805f 0x1a627b85bf0a96 0x1ee2d4846f0b31 0x168a03fc21f04b9)) (q (w 0xb3a057c4f70b7a 0x1b8442085b90b7a 0x2be38e8441015e 0x1c64467857b1465) (w 0x2bc2b7872281bb 0xbfc51a898d0e3e 0x111c22482eb0e4a 0x3742bd8a33088a)))) (q (q (q (w 0x11a438540af8e32 0x261c31940dd8e2a 0x22bc38882a70352 0x23fc2b887230a96) (w 0x10dc1a0802302ae 0xdfc1c18329144a 0xf9422487250882 0x1c6c2bb87210906)) (q (w 0xbf451a871d015e 0x1c6422282eb01ba 0x26e44c240e9888e 0x23fc2bb87210a96) (w 0x1c2a075c7230b72 0x3a4089c71708ca 0x16e42da863e81d3 0x28cc2b88723096e))) (q (q (w 0xe1c1cb88cf0e3e 0x1c64057871b01d2 0x1c542b880ea815f 0x3ae136898481d3) (w 0x119c22480e90e49 0x110405787131456 0x3a652085b0815f 0x340058007001d)) (q (w 0x1c0aa400f900e 0x1c3b6417f801a 0x6163ea800d0016 0x6363eb817b0f4d) (w 0xb040d3c0ff0e65 0x1a6444841bf827a 0x27c20e0c2b70366 0x4340d341ef856e))))) (q (q (q (q (w 0x20cc4fe825a834f 0xcbc24841f582f6 0xb0c24181f48403 0x26bc31141f5843e) (w 0xb0c0bd821f04b6 0x1760e6805c844f 0x73606b80cb0e29 0x7ea117c2b71585)) (q (w 0x94e00180250396 0x98e23184650e99 0x73438780cd0f51 0x34003863484cb) (w 0x2bba133c8050016 0x5ec40c4269801a 0xe6c29842798f6e 0x83e235820e84f7))) (q (q (w 0x291213fc0d704bd 0xadc3b2428381fe 0xa5402081b8851b 0x5520dcc2b70526) (w 0x91a14ec0db01be 0xec455f424780ee 0xae15e802a8587 0xdd4179832f1025)) (q (w 0x170453b42bd86ee 0x17041b142d3891e 0x171c2e288268657 0xd4e27b88328693) (w 0x6121b1c275113d 0xdda1c2c2890516 0x232421843af85e6 0x1ea413287888813)))) (q (q (q (w 0x17042d14443856e 0x1b8442084b0891f 0x110446184f5091e 0x18441758317163e) (w 0xf3405d448f8fce 0x48414a8285047e 0x2642f688cb124e 0x6fc45680e50be6)) (q (w 0x20c03180850292 0xcb43e8883501e6 0x1f943e58329065e 0x1f8c08688c5056e) (w 0x2ee08f830f0e9e 0x5c26f84830449 0x51c1ab835b039a 0x5e1f486f900b2))) (q (q (w 0xc6c0a488e30591 0x1f4403c84e7011a 0x179c30d864b002e 0x173c2e985d50bca) (w 0x2e411f809b0b92 0x48409182950026 0x178445b89ef0582 0x32442088810bde)) (q (w 0x10c4248867b0cee 0x1dbc3e5811f0176 0x6bc3a787e3021a 0x1fac0d98067036a) (w 0xc3c16f88c5056e 0x5e23784710882 0x177422d80bb0e61 0x6cc03387e705c2)))))) (q (q (q (q (w 0xb042f988cb052e 0x1f44194883500c6 0x1d3c3f1810d065e 0x16622088c5056e) (w 0x1fcc2ec8a130fd9 0x11d422080590fd6 0x18c16085f30dae 0x139c41a8319062e)) (q (w 0xca419787d10bba 0x1fac3a787e30fce 0x23a202cc2e105be 0xb3203cc8c51492) (w 0x56c0c0408d921e 0x87c11780190372 0x26e43388eb00fe 0x2ee21483cb1415))) (q (q (w 0x23a208fc08112d1 0x214456415b8106 0xd041c04181810e 0xadc195407d80fa) (w 0x19a20dcc90f036b 0x23a44628835077e 0x736225843c837f 0x6fa112c2b7113d)) (q (w 0x73439841bf8fce 0x8be2e0808c839b 0x1cc431b80ff0c51 0x294c23e8143059a) (w 0x73211fc2b70fce 0xcfc45180fd01fe 0x1d3c0dc88e9118a 0x15b448787eb0352)))) (q (q (w 0x283c222848e8373 0x231403c8949067e 0x160421185bb11d2 0x193c38a859b138a) (w 0x7363d485c1056e 0xadc0e6856f045d 0xa4c43385e10c6e 0x1fac0dc87ef043e)) (w 0x6e60d487a9056e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053941280395296874),(11,38884401829037738377691475826805399581),(21,63),(22,109413622153383),(23,8080516174183870578843),(44,579421832738838741532059197499),(45,797222905616375946),(46,321265438430319699119964784956359499186314),(48,1067447680156934282),(51,95663820357678),(52,37783396492999086157127775),(58,1139543211574493391),(60,76171255940846431783010399),(61,75264561540098963818348705),(62,986402681496150155),(63,93695994050526330485137430),(70,96723216118101278320148542),(77,562195989859546511480684895228321331601454),(87,121506236194840),(93,2028476197083329784508317662986258),(97,918844286824349742),(99,116560246309013),(105,1121528814205984976),(110,117657945497624),(116,139104597278893),(117,833234658325659710),(120,626472622171585122908373622984),(121,114363102478471),(129,209465354207288),(132,123615100291544634567647238),(133,111611974123661),(135,5111781311226231937892171847663784),(137,119856968753176),(143,1040445877024596103),(147,544755278406032920444406988938),(148,10551947471814895312910),(151,8117414157133615882380),(168,224308023345251),(169,8412526042313250930856),(170,94018043199622),(171,98416425255046),(172,124804368777350),(173,963866537256673375),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,194620672491619),(187,13208413748962376736809),(191,8412526040113959207050),(192,7896138804887620280406),(194,927840490828922958),(198,8486430115490425069607),(200,100067437764751),(201,569508035411287266775788642451),(202,1035927981128999046),(203,100949254004974105169363023),(206,1053944579802652841),(209,128104850071694),(211,981870484633411611),(218,68725785452600),(219,163425616307353245215308726278),(220,64684246734409753994903611),(222,1085496717980590253),(223,4929207435026950826423691464400982),(224,3984978645767281827854),(227,837765199746654346),(228,1053937981860438154),(229,1053944578930204810),(236,309519770608105091763266093130),(238,136355885244596),(246,36390740160449585979756314297146662926),(247,3984978645767281827866),(249,819754099772031030),(250,284758853980834193189330411567),(251,4722645736836559159334),(256,32342160285471893740576790),(263,23879015370797896071069710),(264,131953275027600),(267,16616688732438838669006218255830958086),(268,1139543212648267957),(273,11289668611578937106450),(274,70375052894264),(275,34760565381055563587575855),(276,9335133493863080468661),(280,104576031423286146071388186),(281,837769598330101906),(282,1089973376620331187),(283,8929070911221921120426),(284,1089973376620322962),(287,35561068133569841311414256492492439583),(288,921139219441970303187357958226),(290,1139544860908757171),(291,3468343696069031616534),(297,70729023428980979902242951),(305,13825204315),(306,963870386016215063),(307,1035926881885814886),(308,8929251051358054056050),(316,9150620988537844391975),(317,1085495067438088337),(319,93694961032856553415557151),(321,708130114515660468784554287129),(322,104575551798932480008347677),(326,576512433309761562),(328,7505387856700126030729720984199195),(334,968367938397724810),(350,6774904233074746505169469876854798),(351,8486466158589753508040),(352,1288079525166702606),(353,111829918476942290041921591),(355,596757225119620152176533700742),(361,563009333223710776),(364,282280555275775397087943393298),(365,16242262243),(366,14794739153262386675778),(376,66800641758581733673107611),(380,12027664488512367419398),(381,13355960682703672369226),(389,1035947225669755014),(399,8855486620551492485288),(408,119858445148206),(411,12175256455500821782538),(414,1139539913509396685),(419,71032730812578761746538634),(420,16644964481),(424,1630361895557636173),(425,109412398870107956040917039),(428,114852565094406983399596124),(430,1116992766971658265),(433,576527279065645111),(434,8412701700842472407194),(437,62871780364736984255660168),(440,136903963369680),(450,9187406391946964574286),(452,1139547611231781084),(453,10551947485560401289245),(458,1121528814205788361),(468,1080981022584717456),(470,1292567181875626010),(471,100949106390486919353589774),(473,38690238422652149723578410),(475,12470404365078758055954),(476,8892393618398818992328),(478,284757342233196325944452268058),(483,329429557023886424276479991291152797139087),(500,10551893428619366842385),(502,299616552599009877521965965362),(503,4722911475605067776056),(505,427872754617073686),(515,69521130771167260804972683),(516,232760536037143350028437635098),(520,68916704763853643288092819),(524,1697927436652413020),(545,35560540662162896232638749285040775194),(550,1139531116543705242),(551,1139536064883155144),(554,125359158263965),(556,1026939476256555165),(558,1139536064882999453),(559,139104060383445),(571,1288077325875011610),(578,74961997935707891241967758),(579,1288079525166702614),(580,73450951463264434129682638),(581,15705358563),(582,1859799),(583,4888590616897573025396189446193211),(584,3394610777814538117142),(585,2454431560583041301546289728946210),(586,13429788193594314162220),(595,70730683825120790760251596),(597,1139543210903052318),(598,1139547610761617589),(599,1657391190909968464),(600,21475860539),(604,12765561280205473407007),(605,26599578080276728162492430),(606,930969599633468175430514532391),(607,9335151511563212128460),(608,626472924366164552817562976456),(609,7302553858654636807934968194465862),(610,96768768458795),(617,15906570445),(618,1117024664621465768),(619,8486479672687170502817),(620,1117020816129196200),(622,2454451368833296749082463522988054),(627,8634058125577939419334),(628,37783212016548400826384464),(636,120960977616923),(639,2332704912893443004169322554957846),(649,1080994218401956012),(650,76171219020335037466517712),(651,1634875391796412520),(672,9335079442422691332250),(674,13208413754460270772294),(682,9335174032309725266120),(690,5111781311527836122423186156847252),(691,1117027414004367540),(692,1135041812513849524),(693,1135043461982617780),(706,2170475350252355925755882562535503),(733,237503102304318),(740,14351864145614343323654),(741,459414444951658547),(742,14499438098204019736582),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,76473745632148873740386504),(748,9298244509318241714380),(749,37782916841616125547216970),(750,125358554357967),(751,1139547611097038878),(752,3547451),(753,599232498668646706283597455382),(756,1661898639633449068),(758,3416349),(759,3547421),(760,3023135),(764,316949224343254284145827381304),(765,120960977616971),(766,14499591230488700059682),(767,14794739135668052885538),(768,2777395),(769,80273610948638),(774,427872754080202766),(776,132505044336838),(777,117659421892654),(779,3547439),(782,132505111232621),(784,132505044336775),(787,3547447),(789,5719008629037870809143),(790,3039547),(793,1711436585998639196),(794,1035908187906162790),(800,1089951383434608754),(801,76473561182725833756418252),(802,247614909629780805311978291224),(803,1080944184179867760),(804,15052993570294320398402),(807,1441222253663936537),(810,24181431293142290460262417),(811,120960976576587),(813,1121521666306465952),(815,702641815480746012),(816,8671005660219488985293),(818,13758603409),(824,3383643),(825,1117027414004408500),(828,3514715),(830,1116972981198831736),(831,599229175598864247485581377675),(832,2040035),(834,16175112368),(835,129207314825421),(837,1859767),(838,13872496542763753201752),(842,13318846477486608433158),(843,1860046026913169450),(846,264948790558054204299589271594),(850,1544791853705740358),(854,36574286196931022469922886),(855,1080982672120594589),(857,35063091988392191936053318),(858,8053899350),(859,35063092001900240965287978),(864,563012083009585211),(868,28411823044005510452002830),(869,2028466290842674116885172300431366),(872,76171182131347190535807180),(873,1657439569958543463),(875,3416445),(876,5111781311226121239412233716981960),(879,238052656529464),(881,72846451542859436610936974),(882,5111781311226121239412233716990152),(883,8486322025257252274310),(884,1914091971288039519),(885,1026919683100868776),(886,86441553801714655652192281),(887,626470506182420868841535291536),(890,990912328639144093),(891,132505177284623),(902,73148683047312037668110543),(916,8633918501343362138284),(917,4746653365566915466453483746058440),(929,1053958323832209555),(930,1508763056686776390),(945,1026942225773961416),(948,819735405792378934),(949,837749804301860922),(950,927821796849270862),(952,963869287847886934),(953,981864992377716826),(954,7822338331537795268742),(955,1445725856714293328),(956,8486488679886492393677),(958,990912328639324365),(959,579425459663930110651060027592),(960,8671005660219421343883),(962,76171477310752275358351477),(963,120960977551507),(965,26599578134329822517215302),(966,9187564045425740382425),(968,1089988771796639923),(969,4722875446807511941176),(970,120411087610010),(971,614092012594657280801826586802),(972,27506309415048039130251290),(975,38690238458685894813351992),(992,837768498281513018),(1048,196819561537603),(1051,3383655),(1052,3383583),(1053,18740416487088478128226318),(1054,4722645736836022222886),(1055,9298240006267967611082),(1056,3547457),(1057,3449209),(1058,316949224232528776559396896824),(1059,13208337187768711700559),(1060,4722911482203211284535),(1061,34760122474550209836146710),(1062,3088753),(1063,38690090862213657464012856),(1064,3383599),(1065,9335169527061367455956),(1066,792729753094414482),(1067,4612231017210124419097),(1068,157788509290558),(1069,227057741840443),(1070,227057741840446),(1071,76473450479738995181469900),(1072,74962293209726508034818248),(1074,284758853980834210783664201807),(1075,3383611),(1076,38690090862203211029659704),(1077,207266532278328),(1078,309521584070648513799190675530),(1079,3481959),(1080,1135043453391888414),(1081,563001634427650090),(1082,1058466873409683663),(1083,1026941676017680538),(1084,8412692695292820635790),(1086,12064467880474358923270),(1087,9335169527061367455961),(1088,3547423),(1089,1508739963184005134),(1090,1058466873409495179),(1091,8590704702),(1092,8590704699),(1093,1058448728514674830),(1094,74962293209726508034556072),(1098,8707921672962785788108),(1099,38690090848700109802897464),(1100,37783396483988588098945080),(1101,132505715417264),(1102,226507985764408),(1103,70375052918840),(1104,139104596893867),(1105,427874403951656986),(1106,4722645738485893709866),(1107,1139543212648366288),(1108,279253966913847318),(1109,132505648357536),(1110,963850593868234838),(1112,21475885115),(1113,27918336059),(1114,25569525819),(1115,3481935),(1116,16912490526),(1117,132505648308384),(1118,3514703),(1119,1058466322915647630),(1120,3449143),(1121,132506990485703),(1122,14631485535),(1123,34760011924705551143452694),(1125,3416379),(1126,132506990485680),(1127,1026942225773895887),(1128,1139536064547512480),(1129,1040449725382910154),(1130,103375480398456633684475911),(1131,12654745688531666354198),(1132,1139536063943147673),(1133,139103523545288),(1134,1139531116141191322),(1135,76472970769781198311571534),(1136,3481903),(1138,1089975025887764626),(1139,138552827412575),(1140,14362984543),(1141,3383607),(1142,11843088949288446083094),(1143,9150269659933791535126),(1144,916177787583101432530488442964),(1145,10588710352276196474902),(1146,16980418780),(1147,3449175),(1148,2810143),(1149,232759326963731768409197854742),(1152,10588710352276196573206),(1153,153521491862174760834003288078),(1154,4464621029226359226415),(1156,1544768760202969102),(1157,9187568545176204550346),(1158,1058466323251216591),(1159,1117010367546572857),(1160,3514655),(1161,1445689569206222874),(1162,576494841123717146),(1163,18740084369123510921117710),(1164,76473192009122789901680778),(1166,1049465169229701254),(1167,18740527172059268993302554),(1168,1094504467595583658),(1170,995410424936398878),(1171,3416411),(1172,2842967),(1173,103366643761299),(1174,16644055070),(1175,9298280537558256320614),(1176,136353804197974),(1177,23018848312),(1178,7674777888649368436870),(1179,2744607),(1180,1139543212648243401),(1181,96768768655499),(1182,15975686546254390026262),(1183,8929215044004330766538),(1184,4868288370025977775842530292842510),(1185,15369683039),(1186,68916594074383651178070176),(1187,1085497266528559277),(1188,1090000317138518221),(1189,139104597410005),(1190,113261375381550),(1191,990912328639307915),(1194,136354072559711),(1195,136353267253343),(1196,136353804124255),(1197,1085492869287542944),(1198,1089999759597133854),(1199,3481969),(1200,76171219020326789786992841),(1201,3383659),(1202,103367400792108542938767439),(1203,2535600816102068336287974356025400),(1204,1040445877024571527),(1205,9150670557278186635437),(1206,25300820024),(1207,3800457151938784780302),(1208,73148092724476231900414098),(1209,972895730300797011),(1210,3449203),(1211,3023211),(1212,1634877041063854184),(1213,1032518465439651539981880352866),(1214,21475614776),(1215,3383667),(1216,833263249520951440),(1217,38690238436163497555902520),(1218,563013731270246456),(1220,139104530301141),(1222,9298244509318174769353),(1223,287236849347511855567058911254),(1224,1661887643308867626),(1226,7651246166),(1228,3121529),(1229,1139544862318485724),(1230,599233709292125307270466224332),(1231,132506453704913),(1232,16711041110),(1233,3416435),(1235,8053997654),(1236,7651115062),(1237,8486466158039661658246),(1238,563012083009683536),(1240,427872203720302614),(1241,4722645736286467596310),(1242,8633913992245169733770),(1243,61356933390079197899472910),(1244,136349642858551),(1245,626470808782878213465190285513),(1246,1085492868750647503),(1247,1711498159119638644),(1248,113257751429198),(1249,13208332681418425950255),(1250,16242229475),(1251,129207784136843),(1252,1058466322848465038),(1253,129207784038539),(1254,309521584070567438007828676663),(1255,113643491664804369251631160),(1256,1139543212648317098),(1257,41875712501564385193265023557654118603),(1258,139104060407925),(1259,96216797241383),(1260,932356185352691847),(1261,1058448728581857422),(1263,284744949562809522495590547470),(1264,24764219454),(1265,7505387898412236316570225952514146),(1266,1085496717980852429),(1267,13688060625574446301264),(1268,139102985822317),(1269,1094495670428213395),(1270,990912328639144083),(1271,3481963),(1273,139104060407989),(1274,1139531663749259406),(1275,1085481323207401670),(1276,11585073226335566356506),(1277,3416427),(1279,139100838338669),(1280,1103514963975757970),(1281,1085481323139809415),(1282,65977879126102),(1283,35063092006408789468790858),(1284,1085497268072218825),(1286,1026941126060925088),(1287,132505916866767),(1288,113643491624267574021652505),(1289,1711436585461702748),(1290,1657393389933256784),(1291,3449191),(1292,101716571013289),(1293,1026942225639629000),(1294,1085485721589465289),(1295,125358889951436),(1296,136904500256972),(1297,1139547609687875765),(1299,125359158419656),(1302,73148092724475682144600210),(1303,797232803033186448),(1304,9335137998015416795348),(1306,1058466322915647686),(1307,139104597270716),(1308,851278746333962378),(1309,10551929457416385806361),(1310,2842911),(1311,9335151512112900833489),(1313,8634067138824709456076),(1314,86441664369585258934517785),(1315,130306826453197),(1316,623994928667413969166757707983),(1317,599234011523580212577161568458),(1318,13356005721448725102666),(1319,1121528813870252208),(1320,8486479672687237652682),(1321,125358889861273),(1322,175929981124633),(1323,104576031414278396255133725),(1324,10551960980964509982742),(1325,7674777888649368625296),(1326,114363102093451),(1327,228707009282110),(1328,1058466323519676623),(1329,73148129640483477639520461),(1330,8670987639222433071242),(1331,1103511116020621519),(1332,569517707961641409315949715604),(1333,76473708765686172980248776),(1334,936862535503929483),(1335,284753715345052500267926495246),(1336,1058470171206344843),(1337,1035925232752582790),(1338,14056995511447220715608),(1340,2596448045819939095722619451408464),(1341,1288077325875011598),(1342,3514711),(1343,1612398074985767010),(1345,1094495119531794579),(1346,1085495067505434827),(1347,38689094494809606832078874),(1348,623997044324487280414646984908),(1349,9335115476167982416072),(1350,9335137998015148269772),(1351,70730204196260227071967433),(1352,9298244509318241714379),(1353,284755831186615783449415794710),(1354,1666466560019677234),(1355,9335169527061703000269),(1357,12618090910408166268950),(1358,8389378107),(1359,27808651550416138681237526),(1360,1080994218401956011),(1361,70730204205267426326708425),(1362,9335137988668561154249),(1363,9335174025162094215349),(1364,1139547610224918688),(1365,76473745654662473696542925),(1366,316946806159533123664890904618),(1367,102265051635847),(1368,29058916408),(1370,427872204525608982),(1371,4243179011357081280534),(1372,1612398074918617126),(1373,8412701699742960402574),(1374,13651113095330943262802),(1376,3800457151938784780310),(1378,38689574110155523683115046),(1379,74959009090228408648327190),(1380,15369633904),(1381,136903962919065),(1382,14056995511447220715576),(1383,316950433453554854159270510648),(1384,76473487157030168680571050),(1385,963853891261874233),(1386,9298244509316563935374),(1387,1049465171377447046),(1388,24763949112),(1389,4464621029226829242393),(1390,13651113095330943262770),(1391,1121528814205796553),(1392,9150675058121249792105),(1393,12617969311018801094687),(1394,1080966175620202523),(1395,9334903784441749110928),(1396,28412966746644430125785102),(1397,16913399937),(1398,6774919088359350094984720541106190),(1400,8892375604000107913361),(1401,846779546095444138),(1403,98967590600734),(1405,9335169526511208620205),(1406,8744810635517526139046),(1407,1085495068847669424),(1408,100949253964441708053258310),(1410,833262699832221838),(1411,614092012926716688527107997874),(1412,614091408057942482793086238886),(1413,1099011915446370482),(1415,125358554357905),(1416,1085466478122491934),(1419,13577380165530571079783),(1420,14765719633),(1421,42041886283446498497149689204177330345),(1422,8634058125027780444298),(1423,1085492869287575764),(1424,76473745672688417816412376),(1425,6899884020519520125071),(1426,1026941122302419098),(1428,9335156008563756302517),(1429,1026942225773961431),(1430,70427898891316682862829716),(1431,14630510679),(1432,1657391190910009447),(1433,96768768458791),(1434,9298194954321929101383),(1436,8707921672960638042284),(1439,1116991675178483832),(1440,9298249001915302977622),(1441,13651113095330339184727),(1442,1135043461781430389),(1443,124806650757288),(1445,9150675031733708955702),(1446,138550746980382),(1447,8043694750228364476572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1106479,get4 s1106479 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1106479 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc40e6c14310ed 0x1dc2117c4410fc6 0x283a195c2070406 0x123c2ec8321086a) (w 0xe5c1df877905d6 0x1f9c11288e9118a 0x1922196c5c10b36 0x424271851b069e)) (q (w 0x18f40be896312be 0x193c47788a30c6e 0x8fc187871504ca 0xefc2ee877905d6) (w 0x154c0da88e9118a 0x1fb427b84b70f3e 0x1f9c3f287cb065a 0x1d3c26d87a90ede))) (q (q (w 0x72a084c2b70b82 0x2b542b5804d02d6 0xe5c3bc86e505c2 0x1f9c11288e9118a) (w 0x1363de85c10b36 0x1fb427b84b70f3d 0x4242a38549009a 0x26544d3848b121e)) (q (w 0x170429985750ada 0x1ef40dc84db0352 0x170415b808c809b 0x50c028811a811b) (w 0xca432d843d0f0e 0x138c22088e9118a 0x1f9c27b8a1310e6 0x219c36a862f13de)))) (q (q (q (w 0x1ef40d482b70526 0xe5c1ca82be80a3 0x1384474832909ea 0x15bc502887309ca) (w 0x2342c180510fda 0x27bc31b864f0e2a 0x87c149862f10ce 0x6a40dc804d0fde)) (q (w 0x1ef42e087a9056e 0xafc170848e809b 0x21c4564051872e 0xf0c0c081be811b) (w 0x42647488c5067e 0xb4a0bec8e910b9 0x21d4278844109ea 0x23a44628109067e))) (q (q (w 0x15d42b6890f036a 0x182c04d41098fd6 0x34402085d30c12 0x1fc14982950032) (w 0xadc475886704b6 0x4cc14a409b843e 0x219c42e813380fe 0x87c2e082b711d6)) (q (w 0x170415b889d0fde 0x23a419f88c48303 0x1f2c04d889c8373 0x1d3c2e082b70ede) (w 0x1d3a04dc7a90fde 0x168a0dfc7a90302 0x3f408680ff045e 0x6e442e828d0daa))))) (q (q (q (q (w 0x13d40df82730e2a 0x1f9c4e284ef09e6 0x1fac3a785c1056e 0x8be3d487ef043e) (w 0x12842b7890f0135 0x26e0f28109045e 0x10d44c285490a8d 0x17641908a0f0882)) (q (w 0xe5c3bc86e500a2 0x122c2cd82b70fce 0x21e41a0808c8213 0x1de4175831714a2) (w 0x1104169422f8fce 0xefc2ee822f08ea 0x1e7c2a48b0b0786 0x4243f684f7096e))) (q (q (w 0x136c2e087e70fe2 0x23a4462856d0fd2 0x4262e082b7113e 0x424117c56d121d) (w 0x8fe1c386c08213 0x42604d85750211 0x17fc2a8865d076d 0x41c08685390a7a)) (q (w 0x21cc14689a3035e 0x41e2e082b714be 0x283c3bc84451511 0x284a0d7c7e7072e) (w 0x8fc23a8441116a 0x231421181af0fda 0x9cc38a810711d2 0x604487827104de)))) (q (q (q (w 0x1dbc3f287e90906 0x136c3a785c10b36 0x41e3d487ef043e 0xadc47588670265) (w 0xadc112889d043e 0x6fc2b7890e8267 0x13404d8109020e 0x18c262404d8f7a)) (q (w 0x26e15b813d052e 0x26a083c38f0ef1 0x298a04dc8810bc2 0x26ca084c2e5088e) (w 0x6063d4871504ca 0x6be2e082b71229 0x3f40868b250fc5 0x6020d7c7e7035e))) (q (q (w 0xa5407f87310286 0xadc167863710ce 0x1d3c2e0804d042a 0x3542e4423f8f7a) (w 0xcb607f8914851b 0xb320d7c1af0e9d 0xa544338637045e 0xadc0d7873101fe)) (q (w 0x1d3c2e0804d042a 0xe20d7c23f0f7a 0x3d42cc8325028e 0x59c124842301ee) (w 0x243c00280ad014e 0x8e411a818104da 0xadc3a781af037e 0x1ef42e0804d042a)))))) (q (q (q (q (q (w 0xabc15887708073 0x16cc466845c809b 0xd8c3f840a78a1a 0x12dc4ca40ad8ada) (w 0xe3446f40f58b16 0x116c2d641818fce 0x15240c0851f09ea 0x18f4421895f01ea)) (q (w 0x1fc448788b10c76 0x1fb42b686f90b8e 0x14cc0268207040a 0x156c22d85b081eb) (w 0x1fcc10182070ee2 0x60428f41af8072 0x81431e86f912be 0x76c487877105a2))) (q (q (w 0x16cc2ab855b09ea 0x116c0c0c5c70b62 0xadc07a81af0fda 0x3d601c87f30f7a) (w 0x14bc2d68559133d 0x294c23c41af8fce 0x1fcc3f381af0a16 0x16ac46641af8072)) (q (w 0x1fcc3f381af08ba 0x23640be41af8072 0x15b448782cd0c6e 0x1fcc3de82b70fce) (w 0x6bc3f685c70072 0x38a0bec14301ea 0x94c07c80fb017a 0x2bf40ce889b006a)))) (q (q (q (w 0x142c28082eb0ee2 0x16c42d985590ab6 0x1f9c01c87f3014e 0xd601c87f308b6) (w 0x784095812f10a9 0x14cc4ca40a783aa 0x12dc1c385f8817b 0x141c52980bd08fe)) (q (w 0x11fa05ec4f50fce 0x144c1b38869080a 0x1f9c46c88e9017a 0x155c3f880a7056e) (w 0x1ef43f685b30a92 0x243c01c87f30b62 0xe43f985b10aae 0x2b2053c7ed0b8e))) (q (q (w 0x171c0538451118a 0x3d40be80350fda 0x1ea43de82b70286 0x5a01ac0390fe6) (w 0x16bc51b88db0a02 0x80c3b8855b0b62 0xd8a00bc7310fce 0x1fc450785c511d2)) (q (w 0x16b4285856d14a6 0x29e2ad82b70fce 0x23144d385c506c5 0x14cc15b80a70892) (w 0x2b40a38212815b 0x1ef40eb82b302ce 0x231402c8408815b 0x110446d85010fc6))))) (q (q (q (q (w 0x156c2d885af146e 0x80c10380170ee2 0x1cc407f82b70fce 0x15d43f440178e9e) (w 0x13d43f8851d096e 0x171c2d885b30aae 0x27c1e682d880b3 0x231402b8285090e)) (q (w 0x112437c830f0fc6 0x48c090814711b6 0x17b44af80590882 0x18e431e88390ce2) (w 0x1fb42e382cf0c6e 0x1f9c3f280ad002e 0x1fcc29987a9056e 0xd439880ff0072))) (q (q (w 0x14aa00bc7bd0e9e 0x236c1d08421165a 0x1ef43f380a70b56 0x221a02bc24f0496) (w 0x1fb42e388d911d2 0x1f9c0eb82b300ae 0x1fcc01a8017056e 0x15e3de87a90072)) (q (w 0xfa402cca3d14ad 0x236451b87d10fc6 0x16bc22085010fd6 0x1be43b8855b0b62) (w 0x1f9c1048203040e 0x1b2a04fc0ff056e 0x12e406880d5079a 0xc3c3f18a59050a)))) (q (q (q (w 0x112409087d111d2 0x19c42f688d911b6 0x110431b86391072 0x1fb42e38181059e) (w 0x1f9400b8057013e 0x1ea415b876f0fce 0x1cc407f80390fe6 0x5e3de874f006a)) (q (w 0x15b43f885c50b75 0x1cc407f82b70136 0x267c29740578f7a 0x283a04dc5590b4e) (w 0x15c28588e914a6 0x1fcc04d874f0b5a 0x14ba02bc7e70072 0x1fcc02b85ab08e2))) (q (q (w 0xc4c32240578072 0x147429083cf06aa 0x12dc487858b07de 0x15d43f4856d134e) (w 0x18ec31e884312be 0x15c3f685c7059e 0x14cc15b87e50f96 0x1ef401a801701ca)) (q (w 0x2bf4012891c80af 0x14c429784850a02 0x26e2ba83970ada 0x22c404fc5c5134d) (w 0x1f441f488390c6e 0x14cc3de82b70136 0x51c37c80390fe6 0x162c4ff851c8137))))))) (q (q (q (q (q (q (w 0x15b44d384b7121e 0x210c4af85750fd2 0x171c458863b0c7a 0x14cc02b809b0fda) (w 0x1cc407f80390fe6 0x5c3de874f006a 0x8bc04f8224802f 0x236447485330f7a)) (q (w 0xe43f987e7002e 0x162c4f4851c802f 0x1fc42ba87e9096e 0x15b4421895f0b8e) (w 0x81c31d863d0fda 0x9cc15b804d0592 0x2c6201ac45b0f52 0x257c2c6851f080a))) (q (q (w 0xb4431d863d1086 0x1fc410385c50fda 0x15242ab855b0ee2 0x16cc2d884f503b6) (w 0x1fcc15b845b006a 0xa5a01ac7a904e6 0x4e41f9806313ae 0x18dc41c8867148a)) (q (w 0xd439880ff0592 0x1ea4139874f056e 0x24ec04681fc806b 0x97c0b9885b11d2) (w 0x23ac24387e313d6 0xadc16686371072 0x1c54139874f04ca 0x15b43f8404d8f52)))) (q (q (q (w 0x99401a804d0b8a 0x116c3de87150e9e 0x13600b80390fe6 0x97c0d4817303f1) (w 0x17d446588c1052e 0x15e13982b70be6 0x4e44d880631665 0x1cc407f8057148a)) (q (w 0x1c541328035009a 0x1ea43de82b7002e 0x1fc200bc74f0072 0x23a444485c51596) (w 0x1fcc3f3814311b2 0x96a01ac7bd0072 0xcb43a7404d82e6 0x1ea43f7821f056e))) (q (q (w 0x51c1d3847e80af 0x283c3e883e90df2 0x171c3f887ed0846 0x18c448880570b8a) (w 0xd439880ff052a 0x1fbc10f874f056e 0xd63de87a9002e 0x1ef410f80170fdd)) (q (w 0x23b416440178f52 0x9cc3a78265056e 0xa0a046c7a90e2a 0x26e39880ff075a) (w 0x5c3de80350119 0x3fc15b8912806b 0x132c5538770811b 0x236c2118203040e))))) (q (q (q (q (w 0x171c136890f0fda 0xadc3f388b10592 0x29e22488c4813f 0x114c056c4cb15fd) (w 0x1fc43f680bd91b6 0x27c45885c50b8e 0x1f9c22d8731011a 0x116c04d408d8e9e)) (q (w 0xd4053808d0e2a 0x1ea43de82b7002e 0x5e3a780390fe6 0x2c3a01ac2b713f1) (w 0xe623c847b083a 0x2682046c1d30565 0x178401a409b806a 0x3564658034813f))) (q (q (w 0x7aa071ca9d0fe5 0x23ac0bd825f026e 0x15d431b87e910a2 0x243c0df81b5059a) (w 0x1d3c2e087a9056e 0x38e07187bc81eb 0xadc0f581350135 0x3ee0bd86b48137)) (q (w 0x18dc42888670136 0x3d407185830962 0x1e3c3d487bd0e9e 0xa3204dc7f3002e) (w 0xadc48f40f581a2 0x17540a881768247 0x7aa095c21d042e 0x153c29c40138026)))) (q (q (q (w 0x4be341815d02e2 0x1c603980710ba5 0x97a039c5010a5d 0x23ac41b812b0026) (w 0x18dc0d881ab10a2 0x1f943e582cb107a 0x5ec2e282b70ede 0x5ec2e282b7158a)) (q (w 0x4ae15b81f68027 0x1714095821f0025 0x243c2e5801382f6 0x1ea400b878f0fe2) (w 0x4bc4ca41358f7a 0x2740d881ab0ba6 0x25fc12e82950526 0xb2c31b88eb10ce))) (q (q (w 0xadc3b787e50f96 0x4ac0ba81790026 0x6cc45240138b8a 0x171415b81350026) (w 0x5c3c787f1121e 0x1d3a009c7bd0f52 0x21640a0409d84ca 0x1742095c74f11d2)) (q (w 0xe5c29840f581ea 0x6c40d580f4825f 0x1f943e58a870256 0x1dc47482b70ede) (w 0x1d3a07ac7d10e9e 0x732095c7a90266 0x43439887e308b6 0x4ce3f380fd01fe)))))) (q (q (q (q (q (w 0x160c09980fb0245 0x116c43b40fb843e 0x1be439887e3028a 0x1ac07e80ff021a) (w 0x1f9c13286c90886 0x16d407d87a9043e 0x3ee3d4874f0256 0x23640a180570e61)) (q (w 0x1fbc10f87e701ea 0x15e3a781330f52 0x79c03881ab02b9 0x4ec09e825901a2) (w 0x18bc31888e11222 0x4cc02b85b5006a 0x9c413782730e2a 0x1d3c2b687ef01f6))) (q (q (w 0xadc3b787e50f96 0x5c3c787a90f7a 0x11e2009c0130136 0x92c2d7401791b6) (w 0xe942984057849a 0x6e42764071898e 0x6e402888e88137 0x15e43de88c51292)) (q (w 0x15e44e280790026 0x14607180130fe6 0x2ec25183110b11 0x86c1a884fd0926) (w 0x18cc2cf83cb0146 0x1b5c4218abd15ba 0x18ec41b896312fe 0x12c424186370c72)))) (q (q (q (w 0x1f2c2bc87ef1682 0x1fcc2e0876f0fca 0x38c00987f10f7a 0x15f402887eb0fd2) (w 0x7444b540518026 0x14203ccb3909de 0x22c2028c0130ae6 0x171442d86370b8a)) (q (w 0xbaa05dc7bd0fe2 0x15cc05d40d1899e 0x1a2c04d40bb8026 0xf5c521409b8026) (w 0x2a5c4298a0f01c7 0x2314224887f0b5a 0x26e00985790136 0xea207ac8c50175))) (q (q (w 0xacc4fa815b06fa 0xf5c21d8439024a 0x214c23a847904a2 0x112443f85b30b5a) (w 0x4c2bc809b01ea 0x290a04dc0bb00a2 0x1a2c0ee8a0f00f2 0x15e42be887f152e)) (q (w 0x16cc2d682510026 0x1b4c3f440798892 0x15e443f857d08ea 0x1fb4458863d12be) (w 0x26c07a844900f2 0x16d402880130f7a 0x295203cc7f10176 0x26e26f86a11082))))) (q (q (q (q (w 0x294452983290e2a 0x23a43f38397141e 0x140428587eb0906 0x13d43f887bd056e) (w 0x15e43f7844900f2 0x3d405d857d0fd2 0x2c5a028c01300a2 0x1fa402887ed13c2)) (q (w 0x4c3de82b70afa 0x13d43f880bb0b6a 0x146009857300f2 0x9ea01cc1470071) (w 0x240423b40798992 0xbcc4e140bb81ae 0x3ee04381fe81eb 0x3fe4dc835d0e1d))) (q (q (w 0xf9413280cf0e15 0x4ae005817e8247 0x4ce006800b0239 0x1ff209ac80d04d1) (w 0x1a8a09bc7390202 0x4ac15341518b92 0x18b4161415d8dd6 0x35c3d54171806a)) (q (w 0xb5c10741758fc6 0x82c03c417785aa 0x7cc13a8b3e80f3 0x1c006865e82f3) (w 0x34323417d8016 0x29ea0bfc00b000e 0x13dc2744181926e 0x6ae28580d2833b)))) (q (q (q (w 0x3400580070ee5 0x5fe405817e8017 0x14ba005c7f70015 0x1dc09441af872e) (w 0x29920d8c73f0fc2 0x272c3c041b5867e 0xa8c2268790837f 0x73608a84510dea)) (q (w 0x13ca0e9c3df0ad1 0xc0c43c41c5838a 0x159c28780e283d7 0x13c2071c5b10b66) (w 0x31c13541f789ea 0xc841928a5b01ee 0x126c37282e10632 0x1cd40be40c78bb2))) (q (q (w 0x1c1c03787de82fb 0x1860f08060840b 0xa52091c2550245 0xadc14c41e1856e) (w 0x85e171898c841f 0x8a210dc467075d 0x118c580421d8496 0x8a61628a44844b)) (q (w 0xb42117c46b048d 0x1a1444642358b8e 0x8fe22986428473 0x2ba20c9c0b10325) (w 0xb84056424788d2 0x2ee16280ba815b 0xaf2126c685058d 0xae41b1424f88c2)))))))) (q (q (q (q (q (q (q (w 0x73615681cc84a3 0x9fa129c2f10549 0xadc03f4259858a 0x8d615d823480ff) (w 0x8fa118c4630461 0x1184549423f8ab2 0x9462e2825084b7 0x2ca2134c1d50255)) (q (w 0x5bc22785b1152e 0x9c6082873e84df 0x9fe224887f08f1 0x236c46885dd1545) (w 0x1a32141c4530892 0x2852146cb31109a 0x43c11c42939322 0x2cd403684ba821f))) (q (q (w 0x1d8438487250fc2 0x12dc13342398fe6 0xa560bf87850b16 0x69a14bc1f10701) (w 0xbe20d3c0fd0a82 0x13d4146429990fa 0x8d642082348563 0x3215bc4510875)) (q (w 0xcfc4d542b98306 0xaf602a8a6c8577 0x2182078c0f105d5 0xdfc16f82e706c2) (w 0xe4407842c589ce 0x60c0fc42c785ca 0xb8436c4183840e 0x92412241f985d2)))) (q (q (q (w 0x926157812c848b 0x14c2165c9bd06fd 0x64c135819f14e6 0x1f20c9c0ab0162) (w 0xefc2ee407d8736 0x1d6423487ea833f 0xb3619c8a2084d7 0x16d41a984f712f1)) (q (w 0x1d4423587d2859f 0x2b6c385426384c6 0x2aea168c4690286 0x152415842d5867e) (w 0x22ca158c5b10b66 0x1d242da8aaf12f6 0x144c0ef82b085b3 0xb44506827f080a))) (q (q (w 0xb3c3b080a705b2 0x25644a1875b096e 0x120c3a488e90212 0x9fe13584690eba) (w 0x21045298a550e15 0x139405386a1141e 0xe5c50183290db2 0x6cc241827f0c42)) (q (w 0x11a43a4875d0eae 0x16e40da826b00a2 0x15cc4ac89430006 0x15e4084857d0d16) (w 0x1882158c61311d2 0x6cc241827f136e 0x11a43a4875d0eae 0x18c0da826b00a2))))) (q (q (q (q (w 0x15cc00186130562 0x15f42bc868b11d2 0x28340928a368367 0x2abc5248a6114ce) (w 0x22fc16a86210bba 0x62c04389b5067e 0xc34585790366 0x1aca001c8e91286)) (q (w 0xa340d9c3e707d6 0x2412146c4f704ff 0xac62028a5315a6 0x11d41c389e1095d) (w 0x2b6c3858a53059f 0x29c23485b90b6a 0x11a43ad89591286 0x2d3414688e685a3))) (q (q (w 0x1d7425b895d05a2 0x2564234875b0eae 0x41c2bc826b0ae6 0xb3a146c8e90afa) (w 0x16e42da80a70562 0x184c47481071286 0x15cc4ac857d0fd2 0x88a158c28d0fda)) (q (w 0xf2c05188f10c02 0x14dc56e8359047a 0x1b3435c86dd0b16 0x239c5a084f70dd2) (w 0x1fb424184b70562 0x16d414689a90fd2 0x15cc4ac842704aa 0x15e41358003051e)))) (q (q (q (w 0x13d404d40a38afa 0x294c43f870b0137 0x250c2dc80a7141e 0x1884194857312b2) (w 0xfc429b422391d2 0x1b1441b897f0946 0x2a4425a81b30b12 0x1d744ae8223169a)) (q (w 0x25642da84690eae 0x15f42bc826b0ae6 0x88e47483970c42 0x294c43f809b0e29) (w 0x250c2dc80a7141e 0x1884194857312b2 0x3ac063409b91d2 0x2c7c220844b0292))) (q (q (w 0xc840408023141a 0x2a445a081f91406 0x120c04d88e70dca 0xe5c11189a90fd2) (w 0x9542dc80a30c42 0x9ac2b989591286 0x23a42be81070af2 0x77417085408137)) (q (w 0x16b4429829f0552 0x28e4a180a70b66 0x13dc25b895d04fd 0x1d6c3ab875d169a) (w 0x31e2be857908d2 0x1fb424184b70765 0x239c06389a90fd2 0x9542da8aa10146)))))) (q (q (q (q (q (w 0x15e4135857312b2 0x3ec0d4857d020e 0x23a404d80030316 0x1c154826e818f) (w 0xe5c50182070dca 0x3ec0fe81bb018e 0x41c04d818b010e 0x250c2b985790afa)) (q (w 0x28da04dc00311d2 0xcfc27986d1053e 0xd94533868b018f 0x3cc1c9838f0bba) (w 0xc04d833f0c42 0x1b32001c94311d2 0x1a3427b809b8dd2 0x202c4088b45096e))) (q (q (w 0x287c4078805100e 0x11ac3ea40eb880a 0x11ac3eb40fb8eaa 0x11ac3ed418b8eae) (w 0x11ac38941dd8eb6 0x45409641f98e16 0x88e2ee80f2822b 0xe462857f0005)) (q (w 0x8f63fc84650ead 0x95640184650ec1 0xa363aa84650fed 0x1db2001c57f0005) (w 0x1f82158c60308d6 0x1d6a167c76108d6 0x1e4a16ac7fd08ca 0x16e42da84b704fa)))) (q (q (q (w 0xb9e46d847485b3 0x1d6a178c96d139d 0xbe63ab875d10da 0x180a181c86d0fdd) (w 0x1d5a188c8ad08d2 0x1d6a189c7e908d2 0x2af2196c7ed08d2 0x1ab436283f112fe)) (q (w 0x21c41a7c1b30d1a 0x11a425b875d12ba 0x424168435392b2 0x2462168c8c511d2) (w 0xb440288117045a 0x15cc0018311118a 0x25745a6827e85a3 0x9fe25b84690eba))) (q (q (w 0x13dc13f80690fdd 0x9ac2bc82d111ce 0xc4c196857312b2 0x9f44358a1080d3) (w 0xae213fc5b90b6a 0xf8c4da89f50ac6 0x17741be83c10182 0x9fc3858a5308ea)) (q (w 0x12dc47481091286 0x1e1c196857312b2 0xc4c23488c5014e 0xc18880690af2) (w 0xa9c55080a280d3 0x23a40848117045a 0x142051c573118a 0xc442bc80a300d2))))) (q (q (q (q (w 0x2d341a740698006 0x12dc234875d12ba 0x12dc28b8a4c8147 0x45e24184f70183) (w 0x1b5417688370a89 0x1104467835906fe 0x30213fc4830f0e 0x1fbc241827f0652)) (q (w 0x1a447384f70146 0x250c135857312b2 0xc4c462857911d2 0x1a60018311065a) (w 0xcfc52480a70f0d 0x2714001831100d2 0x1a647488c50af2 0x29c4a78a01097d))) (q (q (w 0x2446288e90212 0x2408c867e8147 0x23a41a08051014f 0x3062bc88c500d2) (w 0x10fa08cc35304d5 0x15cc08c427f945a 0xcb418980a30182 0x12c3c080690af2)) (q (w 0x1a4004834104fe 0x12e2bc88c511d2 0x1a63fd84650eb1 0x38a060c147015d) (w 0x214c289816b03be 0x38e2248a430776 0x1f7201bc037064d 0x257424182b988d6)))) (q (q (q (w 0x146c3538963149a 0x1f62168c5b509ee 0x1d721a7c75908d6 0xeac55e42b98572) (w 0xca4353843912fe 0x12dc2a582d10a36 0xae41a784f70b6a 0x16e413e898485a3)) (q (w 0x1ffc232875c86a7 0x12e2bf804a86af 0x20445a284f714f1 0xd6e25b85b5100e) (w 0x14423486c10e91 0x137c4bb851a86bb 0x279c55e43638b6a 0x28da1b2c5b509ee))) (q (q (w 0x21fc0b581df0ce6 0x1c34289438d8892 0x424224887f071a 0x29742bc827e8723) (w 0xe5c00183110682 0x64a13fc8c50096 0x3c426c8795034a 0x24d4048827b1136)) (q (w 0x92400641938706 0x72c15b81830152 0x17c0a481cd0222 0xc2c1c1819302b6) (w 0x294c5468579071a 0x1124507847b1442 0xe5c3bc89430006 0x9fc00488c50096))))))) (q (q (q (q (q (q (w 0x135c0dc89d280bf 0xe5c3bc89431442 0x3040444183918a 0x6d44388ad506a6) (w 0x30622089c50eba 0x29443b181b912c1 0x1de44a188ab08f6 0x3020c9c8c5072e)) (q (w 0x754129805108d2 0x2440d7810f03be 0x2b5c267808913ee 0x112c47385d915aa) (w 0x60c507844505d6 0x23141cb87790326 0x2bfa060c9591286 0x28d40448ad70122))) (q (q (w 0x15cc2bc80c10576 0x244a183970006 0x60c507844504fe 0x2314025805f0326) (w 0x16840d98a748183 0x11a45a6875d12ba 0x256447385b500a2 0x2fc09541a58ae6)) (q (w 0x8b415380b70376 0x10dc0a480d9034a 0x133c0ad89f7086a 0x176456a84b515ae) (w 0x110413f83130006 0x283c22282eb0896 0x1de402f81930306 0x3042bc8943072e)))) (q (q (q (w 0x2bfa05bc04b118a 0x28d42798ad703e2 0x1a2c05b81b90576 0x60c50784450182) (w 0xe5c001805f0326 0xe4a188c50096 0x12e207841301e1 0x17e30883fd0871)) (q (w 0x2de36c849b1521 0x3062ec849b0dc9 0x12e1cb84150095 0xbf443083690181) (w 0x15fc00140c1858a 0x2dc1908a908007 0x14aa06cca51067e 0x23a20adc49b093a))) (q (q (w 0x1c2a001c57f0006 0x144234875d10ae 0x297421e41938b72 0x11ac3a441a58682) (w 0xd1421c41af8f76 0xd9c43f41b39486 0x1d220dac415143e 0x28520ddc7bd08d2)) (q (w 0xa0e5c9630d4e 0x11ac3d340038afa 0x212a0e6c0030e8e 0x2dc21c422d8b72) (w 0x1b144bf8abd0756 0x2a5c167854b0b1a 0x287c20984050b6a 0x105c0fc827701f6))))) (q (q (q (q (w 0x23a41b8895708ea 0x62c15c834f039a 0x7e63be8a42816f 0x38e42984d301c5) (w 0x21b2124c2750399 0x10141ff81dd0bf6 0x255c15c8475016e 0x23a42bd818b0ae2)) (q (w 0x267c0ee40b7869e 0xe1c0fc82d10776 0x15c44ab80fb016e 0x2de474857b0316) (w 0x287c43f83ff148d 0x267c071427b8ae2 0x9ec23a81f90776 0x15c407d80b7059e))) (q (q (w 0xffc34340b791d2 0x2ac20140e3943e 0x7e647483090562 0x9ee4a686f712dd) (w 0x73429384eb005e 0x70c13d402f8492 0x18ac0d7802f09de 0x92423a818b039a)) (q (w 0x213a017c4390876 0xbc13dc1dd096e 0x11d41c3818b0b6a 0x9ea017c54b0492) (w 0x152c01783bb133e 0x62c07d88e90b6a 0xbe1248475070e 0x16cc14f8125155d)))) (q (q (q (w 0xe8428089d103f2 0x27e04f86b083f3 0x16cc35785630119 0x13d442984ef0b5a) (w 0x16d4147809f0a36 0x16ca046c475070e 0x146c27a84ef053e 0x12dc04681af15b2)) (q (w 0x6cc07e81f903ba 0x62c0e685b50876 0x11e41248475070e 0x38c01782cf067a) (w 0x15ec2b8895701f6 0x2dc474848d0572 0x27e56c851a811b 0x77427a81af896e))) (q (q (w 0x2341dd899f10a6 0xe1c124802f059e 0x62c05b80e308ea 0x12342b8857b12ae) (w 0x16d447480fb0572 0x23619c8a1e805f 0x11a43a382751399 0xd6c40540b78006)) (q (w 0x9d456040e3900a 0x17c0ad808c8367 0x15ec19c80ea80bf 0x10e41fe837e81d7) (w 0x17c1b880eb03f3 0x2340fc405f805e 0x17e017805f11ea 0x17c51a83fd10e9)))))) (q (q (q (q (q (w 0x1ea202fc475005e 0x236001874708d2 0x7e62a585b50b3d 0x265413dc4690eb9) (w 0x60c08f814884ff 0x7e439041838622 0x225c35482770dae 0x9425984b50a3a)) (q (w 0x2342da8969060a 0x9ac19684f705b6 0xc4c08c830283f3 0x1bd40c1832d03f2) (w 0x294c20283110326 0x250c0848a2112b2 0x11ec02f826b11ce 0x10e4194802f129e))) (q (q (w 0x11a405b875c8233 0x2de00180130376 0x239c05b89ed0231 0xbc0848a2112b2) (w 0x1d0a08cc05f1286 0x2d425983831646 0x2ce18b83210166 0xbe419684690605)) (q (w 0xca4059831301b2 0xf4c1e2893f084a 0x294c20280b70232 0xbc0848a2112b2) (w 0x9ac16d88e71286 0x6e452540b380be 0xaa455740b5805e 0x1324003826f055e)))) (q (q (q (w 0xc1401284b3098e 0xb6c001858112d2 0x2d40598391071a 0x17c4a181091442) (w 0x187a003c43b005e 0x87c13b825d01aa 0x11a4091875d0e16 0xc444f680130376)) (q (w 0x16e421d80fd000e 0x2564529808d0006 0x250c0848a21034a 0x2c22003c02f00be) (w 0xc5c44d83830322 0x1c1e984250642 0x2d416d80b30722 0x250c0018a531442))) (q (q (w 0x11d4017805f0212 0x1b442bd80e2800f 0x105450f8499101e 0xb643d74025880a) (w 0x17e00187b30e1e 0x26e40d985e30f85 0xa44da80c300be 0x16d408d814301c2)) (q (w 0x17e05580c90006 0x1ee43da81170f5d 0x2ce00187b30f62 0x16e40bd806b1205) (w 0x40328138816b 0xedc350865d1102 0x7fc0d486b709ca 0x263c11080b50f36))))) (q (q (q (q (w 0x1c7c381848304ee 0x20743ad877b0f9a 0x4e2000c5b9102a 0x1bfc0358a150be2) (w 0x7fc0d4829280cb 0x204c27b80650186 0x1962dc85b50eae 0x2d627b848306c5)) (q (w 0x2d438e8277109d 0x152c2da8065096e 0x41e485dc80cb 0xe1c2a580651016) (w 0xe3c1c98399072e 0x7fc0d48aac8003 0x120c25b84dd0186 0x208c40d87251052))) (q (q (w 0xe5c1c385b50002 0x1a5a000c38f0726 0x146c0ff86a70352 0x20b426e84f70186) (w 0x205c3908ae1103e 0xa40598001104a 0xc2da80e10022 0xe3c1c98397070e)) (q (w 0x15943ba40018192 0x19606f80ed02c6 0x281405ac1cb1499 0x4413882f1042) (w 0xdec20180ab00ca 0x10e407e832906fa 0xe4c213894f0876 0xe1c1c7802507ca)))) (q (q (q (w 0xbc00383970af6 0x201425b83648003 0x20344078b45100e 0xeec2ee880b1022) (w 0xe1c2bd80010756 0x60178007072e 0x1b441dd84990bb9 0x1961c7839710ea)) (q (w 0x9423c85710001 0x1941c38397071e 0x1e4a000c02f000e 0x18d43b484b704ea) (w 0x1bd40a480df0c8e 0xc2dc85b500be 0x15ec23c8399070e 0xe4c48684c1129e))) (q (q (w 0x2ac1be838f072e 0x6d421c837b0806 0x23d42ee83bb0876 0x9601780070002) (w 0x16e413c806b122d 0x1bd40a4405f8006 0xa402f80c3136a 0x1d7c383867d01be)) (q (w 0x100c06480ab004a 0x130407e837d06f6 0x15ec4a7843b0872 0x11e42ee83bb121a) (w 0x16d400088f5036a 0xe3c1c98399072e 0x17a2000c02f000e 0x285419640258b6a))))))))) (q (q (q (q (q (q (q (q (w 0x2d042a5827a8053 0x94014405f91ce 0xe5c1c3832d09ee 0x17c473802f000e) (w 0x96000826b12b2 0xc141bd80a70621 0x1961a080a68053 0x7a428f81a903ed)) (q (w 0x1af435c861712be 0x9fa053c5b90b6a 0x21c30980a70a6e 0xa40ac89c900c6) (w 0xcb41c380b7110a 0x6e43c38007072e 0xbc43a83ab0002 0x29244e284a10902))) (q (q (w 0xe5c4ac805f004a 0x4473802f000e 0x1be423486f2804b 0x29e2b780248053) (w 0x2682055c4830169 0xca405580b584f6 0xe5c19683870872 0x94017800711ce)) (q (w 0x4053831304d6 0x26b41a883368157 0x10c11085d50c9a 0x138429e82d7029a) (w 0x1a9c4b1897f149a 0xc4400884f7142a 0x2d4241835d00ca 0xc4c05583ab0782)))) (q (q (q (w 0xdbc213826b014e 0xe5c196808d070e 0xbc00388e70bba 0x4601280011286) (w 0x9400886811491 0xbc0038001072e 0x48c55a870a8023 0xfb2012c4690286)) (q (w 0x2941f1854904ea 0x1d7410f80250236 0xc00981bb08d2 0x23444ac85dd011a) (w 0x4400383970722 0x10ec01780011286 0xaac0358af6804b 0x16b42d9860d0ac6))) (q (q (w 0x6240c784f50c26 0x257c259851f02e6 0x25f43c9863d096a 0x944f6831104ea) (w 0x16e42da843906f6 0x1774196808d070e 0x250c4ac83990052 0x4400080a305b6)) (q (w 0x960178007072e 0xc4c257827515b1 0xe1c25f83d7004a 0x1774196808d071e) (w 0x44003839712b2 0x9601780011286 0x87c01a862d0a79 0x11a44e3875d0902))))) (q (q (q (q (w 0xc00981bb0236 0x25f2009c0fd011a 0x16b427a82750eee 0x16d44ac802514ce) (w 0xe5c196808d070e 0x1c00089430bba 0x31a012c011005e 0xeac09280130d02)) (q (w 0x21d42d88787087a 0x196c260855d0372 0x250c2ee8011004a 0xe5c1c9838f0002) (w 0x1eaa000c02f000e 0x1e001874708ca 0x1b5c2bd89bf10c1 0x44c13b858d0d8e))) (q (q (w 0x283c20284170826 0xa3413188c50b6a 0xd5c4aa854b000e 0x26c34640118002) (w 0xb5425b84f70a96 0x11d2009c357047a 0x442bd8013080a 0x40348955118a)) (q (w 0x129425e8adc8023 0x1aac41b897f1086 0x12dc241851b0d4e 0xb542bd84f7047a) (w 0x1a40088387072e 0x1c13188c50b6a 0x41ab89550a96 0x4e19d8a1e8023)))) (q (q (q (w 0x234c4308503143d 0x4e50784130026 0x963df84650e91 0x15ec11e84b71091) (w 0x16e42da801305aa 0x1c1468263118a 0x441ab89550a96 0x2312008c00104aa)) (q (w 0x1a009c0010af6 0x16d4427802984ea 0xe1c009823d096e 0x25541ab82550a96) (w 0x98c008839705aa 0x446285710002 0x12c42282d48023 0x1014014857b047a))) (q (q (w 0x23142dc85b508ea 0x25540088263051a 0x446283710002 0x10e2a4884e805f) (w 0xa41c385b5097e 0x8f425b8011071e 0xb544aa88c50af6 0x4131802f072e)) (q (w 0xbe00088c50ae2 0x11d4207841314d5 0x13d404f406586e2 0x8f425b85b50b5a) (w 0xb544aa80290026 0xa340328387072e 0x23141318011005e 0x8f425b80430002)))))) (q (q (q (q (q (w 0x16d44aa80290026 0x1941cb82d5070e 0xa3400888c5005e 0x23142b8800104c6) (w 0x462bb80018002 0xcb2009c2750119 0x3cc188402f9132 0x10e47481a50f0e)) (q (w 0xc4c06c8013005d 0x9ac47480010aea 0x101400888e712b2 0x259c13b80dc805f) (w 0xcb452985750626 0xbc1c38397071e 0x250c4748001080a 0x239c4ac826b011a))) (q (q (w 0x6bc189402f8022 0x11d41c380130aea 0x13dc4ac80010b6a 0x23a40178a0f065a) (w 0xbe008826b11ce 0x272032c96f0c25 0x194046406b8246 0x5244f5831080cb)) (q (w 0x2440318065010e 0x3c418b889b10f2 0x6944ac847b0026 0x15d40838a530626) (w 0x447a801111d2 0x28e2032c02f08ea 0x1e542d88797024a 0x26e2ba83bf0ab2)))) (q (q (q (w 0x194196801305e1 0x15d40d283130136 0xc23a847b080a 0x2564474802f0002) (w 0x8fc2ee40658022 0x23a40328397071e 0x401788f50022 0x10a017c0010ada)) (q (w 0x250c0dc8875033e 0x4017801111d2 0x442bb88c48023 0x15c44ab40018002) (w 0x260a017c2490023 0x16e42da852b09ea 0x19620c858a8087 0x11042da8043096a))) (q (q (w 0x1124167854b0002 0x12dc03240438002 0x15ec0c5804303ba 0xae422085b50a96) (w 0x40178449059e 0x56c59540118022 0x251413b87ac805f 0x105c2098401015e)) (q (w 0x2ba021c00308de 0x9d413e876901b6 0x10d41a084030046 0xc17e8a1d0706) (w 0x111c0ad82eb0002 0x2ca032c001088a 0xbf41bf832904ea 0x1b442bd844505d6))))) (q (q (q (q (w 0x26e24684470892 0x5bc0b4816d02f1 0x160c02180650136 0x4400084450006) (w 0x104c40782ea8087 0x36c4dc4065882a 0xd0420180230cfa 0xbf41bf8383086a)) (q (w 0x15c43db880f05d6 0x111c001804300ca 0x10e0088001088a 0x1b4420080eb06fd) (w 0x1054017857b138a 0x400884470892 0x10400d8298805f 0x4e425184a509ca))) (q (q (w 0x1b14440883712c6 0x120c04c858b0d9e 0x1ebc3d887691696 0x1ee43da87a50ece) (w 0xc2dc85b50e8e 0x205c563879c8037 0x1f22020c3530a96 0xa94020882d156e)) (q (w 0x14bc08781df03aa 0x2bc0a480830122 0x422584490882 0xa9c11687c080cb) (w 0xa740b1864102c2 0xf9400d80650822 0x15c423e804306de 0x10dc194830f0af6)))) (q (q (q (w 0x2a4426784b500c6 0x55c0648449146a 0x10d420183830046 0x28741a0802f05fa) (w 0x1114223815b05d6 0x176a00dc0110002 0x36c0a480910c3a 0x20bc410867d140a)) (q (w 0xd0420180230036 0x28d41c18329086a 0x56c17582fd143a 0x111422384490882) (w 0xbc23e83e50896 0x6e00885710002 0x201c14a899906b1 0x202c408880d101e))) (q (q (w 0x1960b7816902da 0x208c40d81ed0f41 0xa9402087c9105a 0x59c0b282b50392) (w 0x20c047832709aa 0x11f422580af0292 0x1104224806505d6 0x10dc22284470b6a)) (q (w 0xe0c06480630002 0xc9a020c37f0682 0x1044077815f09aa 0x104059408f8806) (w 0x100c011808f0652 0xdfc21a83410706 0x19422282eb05fa 0x1124021848d0da2))))))) (q (q (q (q (q (q (w 0x15ec00d85b50882 0xbc008847d0ae2 0x2082011c001088e 0x20bc40c882703b2) (w 0xdfc19480231056 0x1b4403282eb05fa 0x12342b8857b0036 0x11042da80110086)) (q (w 0x422284470892 0x25b42c540118aee 0x100c14e80af04ee 0x20fc2778435068a) (w 0x13a427a84f7069e 0x255c0c5854b096e 0xc5424685710af6 0xb3c4cf82eb03ba))) (q (q (w 0x16d407d82b9039a 0x111422384490882 0x4008846d070e 0x201c25b819c8037) (w 0x20444078b45100a 0x15ec36888cf1016 0x6c1cb848d0ae2 0x422384490882)) (q (w 0x462bb8011070e 0x85402640138026 0x2dc25a82a70966 0x138c0d480130b16) (w 0x1b6c31389631086 0x13dc2ce86e10daa 0x85c1948437065a 0x28d41bf82db04d6)))) (q (q (q (w 0x25642c0805f05fe 0x110400185b90b6a 0x233c22488e7011a 0x111c4a182eb11d2) (w 0xe0088001088a 0x24400dc1f10111 0x22fc1118a7109e6 0x112454480ad067e)) (q (w 0x1a0422282eb119e 0x111c0018a21141a 0x444a188e90002 0x95c55c837e8047) (w 0x25fc52685390652 0x167436a883712c6 0xbe27b84830b6a 0xc641bf83290bb5))) (q (q (w 0x9b401785490b32 0x40a020c4f70906 0x9ac02080438b72 0x8c19686811492) (w 0x233c05a856f0626 0x23a4046844911ce 0x288422282eb0882 0x444a18001088e)) (q (w 0x29241358a130006 0xc011832d0d02 0x44474844911ce 0x168a001c0010882) (w 0x4447384410b6a 0x239a011c0010892 0x4c00084490086 0x1baa020c01112b2))))) (q (q (q (q (w 0x21c10183110456 0x15242a3896f0c26 0x8c27a852f0b42 0x184421a83410082) (w 0x2b5418c84cf00c6 0x23422085b50a2a 0x23a4467844911ce 0x1114223894305d6)) (q (w 0xc4c4ac80130002 0xc2ba848b0022 0x11040208a128047 0x239c1358023065a) (w 0x8e00084490022 0x6e538801b09e5 0xc4454182d30375 0x6c2a1843f14ba))) (q (q (w 0x230c12684f50122 0x4c22488e70882 0xc6411188bf12b2 0x111422382eb146a) (w 0x8c19f8a51141a 0x446780030aea 0x6e008894311d2 0x120425186df0d21)) (q (w 0x6c19686d1096e 0xc4c0118a3505da 0x16e44ac80130aea 0x233c22488e7088e) (w 0x4447480011286 0xe001856d0006 0x304469835f094d 0x98c4628001072e)))) (q (q (q (w 0x236a008c003051a 0xe5c00882c505fa 0x15ec14682630002 0x2b32008c003118a) (w 0x16d42a58359005e 0x1c13180010882 0x2a3a009c4b70006 0x4c12a88db08ae)) (q (w 0xa3413188c50002 0x672009c00300d2 0x11c414182550a96 0x12dc0098387071e) (w 0x1104034801105aa 0x255414682630002 0x23142bd823d06ae 0x152c4c140118006))) (q (q (w 0x236c1dc825509ea 0x422085b90b6a 0x23141468029072e 0x2612009c00304c6) (w 0x11042dc82550a96 0x6e00180290002 0x27440f88091078d 0xbf41c1801b00e6)) (q (w 0x287c455801305c2 0xa34131839713ca 0xc462848d06ae 0x152c0148ace8027) (w 0x11042da88db04aa 0xb5425b828d0002 0x3244b940238006 0x231410f807f0a76)))))) (q (q (q (q (q (w 0x2d3a017c003000e 0x1060e184ef0b56 0x8d4198802f004a 0x1b3c362862712fe) (w 0xc1ab85b50b16 0xbe000845b096e 0x1c2dc817b13bd 0xd5429040438006)) (q (w 0x102c33782dd0a3a 0x20c44e7814901ca 0x16d434886b10d9e 0x422d830f165e) (w 0x6c017854d092e 0x20c16a837f096e 0xa403180430662 0xbf41c1841308fa))) (q (q (w 0x8f400880130046 0x25541ab848d0af6 0x2ac40018263118a 0xc4aa8029004a) (w 0x129429a883a8087 0x16e40bd82350d22 0x13600182d5000e 0x10c02680410661)) (q (w 0x18c00d845b005e 0xbf41bf83830052 0x98c00080230826 0xb5425b848d06ae) (w 0x15ec11e80110026 0x6e0018955118a 0x940bd81c30661 0x1b3c313807f04be)))) (q (q (q (w 0xa7405782770b16 0x13d420184ef0192 0x152c274834306f6 0x23441ea8255107e) (w 0xe1c238846d0bba 0x4c16a84b70036 0x12342bd823d0022 0x11042dc85b506ae)) (q (w 0xa3413188c50002 0x15dc0018955000e 0x23142b88003118a 0x239415340018006) (w 0x1e40582ea8007 0x10ba008c2711005 0x121c51e8001021a 0x6e2e088028027))) (q (q (w 0x11f2011ca3d0461 0x1f7a012c3a3028e 0x171440040298b8a 0x4479813a805f) (w 0x10e28088cc8083 0x236a026c001110d 0x1714417405f8826 0x40411440658b82)) (q (w 0x1c8c39e875f0f6e 0x8c09e40698002 0x412840238002 0x236000813a8107) (w 0xfd2047c001027d 0x409e409b8002 0x27e0008140813b 0x10b2051c001085d))))) (q (q (q (q (w 0x41fc40a58002 0x2ae00083fa814f 0x10ca057c00107ed 0x41ba40b38002) (w 0x2de0008376816b 0xde2060c00106e5 0x44a040c38002 0x19e000806681ab)) (q (w 0x2bb206cc0010d39 0x414240db8002 0x600088fa81bb 0x22ea06fc8410591) (w 0x4d42cc82890292 0x14342d28af1040e 0xe8456f84cb015a 0x236c229845b083e))) (q (q (w 0x2aac51040e1901a 0x1ac080804081c7 0x9b44c080250eba 0x1cec3ce859902f6) (w 0x116c07085a50ffe 0x1ed42b885b70892 0x107c2b788170ae6 0x20b2020c1db0996)) (q (w 0x283c02080e18b82 0x203420f80ad15be 0x165454240eb872e 0x382076c3971442) (w 0xafc0768a0f11b6 0x20342b8856f01d6 0x10423a40eb872e 0x203420f80ad15be)))) (q (q (q (w 0x3be40682e68083 0x62db80cd0001 0x10446d80e301dd 0x86a020c0e1101a) (w 0x15cc4d387b50302 0x1d74036856f102e 0xe1c07587dd0b06 0x10602083a70e0a)) (q (w 0x386132806b0e8d 0x26a075c5c10fe5 0x3be59a881b0d4a 0x2ba07dc5c10f71) (w 0x1c92081c5b711ae 0x170440d41098b82 0x44e24c899e821f 0x29a08bc5c11021))) (q (q (w 0x16dc067817b1212 0x1f8403787088233 0x1dc25d406f8b82 0xbcc3a280c28237) (w 0x4d62e087e08247 0x33407d82870211 0x15b4020413981ae 0x4f62e088228277)) (q (w 0xda09fc8f90155 0x17043844037861a 0x9c00e83268283 0x1d5c12387ae803b) (w 0x33c08140278fd2 0xeac27c80348207 0x23c05587470e92 0x194c44085e111ee)))))))) (q (q (q (q (q (w 0xbcc2db821b0cb2 0x1d1c4ae80f4829b 0x194c4408a17011e 0x9a07ac21b0cb2) (w 0x9e3d787c3043e 0x55e1ce85231129 0x5720bcc78d0b31 0x1b404741338266)) (q (w 0x6061ce81aa82bb 0x4b205bc937016d 0x14344a340a98152 0x60e440808e825b) (w 0x27a01dc3230075 0x87c05d409f827e 0x3460688a30827f 0x16c20c4c3b10165))) (q (q (w 0x177c3af418b8496 0x1445118770831f 0x64e51e80b28323 0x3e20cec4830b09) (w 0x1c0c0a38033050e 0xfa4064871f0f66 0xce04686ed0716 0x1c0a3839f08fd)) (q (w 0xcc38f870311b6 0x202c2db86ed07d2 0x16dc2b782388067 0x2362118415080a) (w 0xe0417680630975 0x21bc53f40f98c22 0x120c031866710f2 0x12d44978a6f1536)))) (q (q (q (w 0xb344118a910036 0x33404680f90676 0x14642db86650ec2 0x3ac20d84050276) (w 0xe742118109082a 0x2bac08b80651442 0x2bac08b80ec811b 0x15bc15f40f980ca)) (q (w 0xe7420f841501f2 0x2bac08b80651442 0x120c276882281f3 0x206c4e284b501de) (w 0x6c069852b0762 0x4ec299876306d2 0x1054075841f080a 0x45c0328a21073a))) (q (q (w 0x5220cfc0f915d6 0x108c297836d012a 0x194510839d08f6 0x6a04acaeb022e) (w 0x140c41188651216 0x14cc40d809509ea 0x105407584050276 0x67c07c8135011a)) (q (w 0x2bac08b80651442 0x125204ac0650ade 0x13940e7803f02a2 0x29f44fd88d509be) (w 0xed43478689117a 0x12d407784a30246 0x4ec41184830a56 0x1e0c1a684050a32))))) (q (q (w 0x206c19481350f9e 0x2541b080d3166a 0x2bac08b8a21073a 0x3e4032841501d6) (w 0xef408088b8807f 0x206c01f89490036 0x254194836101a6 0x23439f80f9026a)) (w 0x3ac202813b0a66 0x194510839d082a 0xfe2e08aeb022e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,38991104701380416334151705),(1,73146985798218124566413458),(3,1080980472493310064),(5,981883686357368922),(6,1026919682631073939),(7,1053941280395296874),(8,9298140883638609731611),(9,3394610782212584628246),(11,1139536064547455136),(13,138553095888986),(14,8560262142083443318919),(17,264946977058585755172072538126),(18,118760745934993),(19,569517102465632822895342714894),(20,136353267327054),(21,63),(22,109413622153383),(23,136354072633434),(25,214033720529048555203558831687935984736627329761255450),(26,1414193508872806426),(27,315820256189040086022676158314906763001990),(28,125359090770065),(29,977373488317800582),(31,16913211521),(32,1121529364296507506),(33,1139543212648112304),(37,76473450457222096489210063),(38,1048638),(40,14362820694),(43,139104060121269),(44,86744375574962615928217629),(45,797222905616375946),(46,321265438430319699119964784956359499186314),(47,1139536064883138775),(48,130302598029450),(50,16913465473),(51,11677450286),(52,86447346507247450219020379),(53,963870386016411671),(55,9298086833846346965007),(56,1085494517279621265),(57,1139543212648169648),(58,1139543211574493391),(60,1085494517682217105),(61,75264561540098963818348705),(62,1085487920612253835),(63,11437499272096421175318),(65,991287),(71,1288063580368977934),(77,1540279456911474758),(78,1288063580369010702),(79,215426352397781678270938529806),(81,1558296054712647706),(82,1558296054712647754),(83,1540279456911376406),(84,66498705451566761984024716),(85,1540278906820018198),(86,1121528813668868272),(87,1540279456911474710),(89,1558295504352788506),(90,1504246261309063182),(91,1292577078822617102),(93,3209985700644520189978),(94,9335174030110702149808),(96,1504246261309063238),(97,1504245711217672206),(99,4949502225542595383057993164087451),(104,76473450479740094290428073),(105,1121528814205984976),(106,594273482669123684322274099214),(108,32342381650910976496189482),(109,827016490278240978391219650574),(110,12765561280206010277917),(111,29058646072),(112,117659959230487),(113,76473745654666871944454352),(116,139104597278893),(117,138552827453526),(118,9187564041576442880203),(120,626472622171585122908642083016),(121,114363102478471),(122,329432214789998731231614273333930437558286),(125,138550679969846),(127,136351656902713),(129,319415129713762427550740922393),(131,1035948325181448397),(132,138548666703896),(133,111611974123661),(135,138553901195366),(137,132506386596049),(138,66499000599488434212601996),(139,16913309825),(140,2616685881118736353298705581023246),(141,217903743965704396274835644441),(143,1040445877024596103),(147,544755278406032920444406988938),(148,10551947471814895312910),(149,1026919682631098536),(150,1139543210836074669),(151,132506722099376),(153,68916815340722098231640220),(154,138552290582606),(155,8855419025868774957083),(156,76171513947507200765452311),(157,136905371951218),(158,138554169630826),(159,34759827313132582266462234),(160,138548129832976),(166,2453380090100033907633372128541270396125757454),(169,8412526042313250930856),(170,94018043199622),(171,72846451650959023888015566),(172,124804368777350),(173,16175112400),(174,10551893428619366809617),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,35063091929836598069747738),(186,8043744286519219970071),(187,2914887338908084027406),(188,75264635367615354770325688),(190,810742502202245148),(191,1080962878159519856),(192,1139547611097522381),(193,1950092725592440846),(194,927840490828922958),(196,12765664862997775466522),(197,1139544860908789941),(198,8486430115490425069607),(199,1139543208419590174),(200,76473745560083579966652502),(201,1292583126337929242),(202,1035927981128999046),(203,100949254004974105169363023),(206,2332742055024220923773504356761679),(209,128104850071694),(210,990912328505090187),(211,626466576398653769611267530779),(216,5801393130689613225708248638021663),(219,163425616307353245215308726278),(222,1085496717980590253),(223,8671005666816961405067),(224,3984978645767281827854),(226,1058470170803527819),(227,837765199746654346),(228,1053937981860438154),(233,1135041812513923252),(240,172627285393434),(245,69823878775441777262977166),(247,3984978645767281827866),(249,819754099772031030),(250,284758853980834193189330411567),(256,32342160285471893740576790),(258,9150512881256066572303),(263,1414162721943142426),(264,131953275027600),(268,1139543212648267957),(269,12322888959833724805134),(270,1139542662825058485),(274,12322906976431257542726),(275,34760565381055563587575855),(279,355810211635912726),(281,837769598330101906),(283,8929070911221921120426),(288,921139219441970303187357958226),(290,139102986346675),(291,3209985700644520189966),(295,827014676888993628745944915982),(297,8154375214670621786268),(300,11437373169657520111647),(301,34760233285634986286137366),(306,963870386016215063),(307,1035926881885814886),(308,1067478468093370536),(328,7505387856700126030729720984199195),(331,7674777890848593273003),(350,114363102224523),(351,8486466158589753508040),(352,1288079525166702606),(353,111829918476942290041921591),(354,614091105900292572028834799814),(355,626472622171585122908306514120),(357,8892357580805170086086),(365,16242262243),(381,13355960682703672369226),(399,8855486620551492485288),(405,8892294512816187367510),(419,71032730812578761746538634),(420,16644964481),(437,62871780364736984255660168),(450,9187406391946964574286),(452,1139547611231781084),(453,10551947485560401289245),(458,1121528814205788361),(468,1080981022584717456),(500,10551893428619366842385),(515,69521130771167260804972683),(551,1139536064883155144),(554,125359158263965),(556,1026939476256555165),(559,139104060383445),(571,1288077325875011610),(579,1288079525166702614),(580,73450951463264434129682638),(581,15705358563),(582,1859799),(584,3394610777814538117142),(597,1139543210903052318),(598,1139547610761617589),(605,26599578080276728162492430),(607,9335151511563212128460),(608,626472924366164552817562976456),(609,7302553858654636807934968194465862),(619,8486479672687170502817),(627,8634058125577939419334),(639,2332704912893443004169322554957846),(650,76171219020335037466517712),(672,9335079442422691332250),(682,9335174032309725266120),(740,14351864145614343323654),(742,14499438098204019736582),(747,76473745632148873740386504),(751,1139547611097038878),(752,3547451),(759,3547421),(766,14499591230488700059682),(776,132505044336838),(784,132505044336775),(787,3547447),(810,24181431293142290460262417),(811,120960976576587),(816,8671005660219488985293),(828,3514715),(832,2040035),(834,16175112368),(837,1859767),(842,13318846477486608433158),(858,8053899350),(881,72846451542859436610936974),(883,8486322025257252274310),(887,626470506182420868841535291536),(891,132505177284623),(916,8633918501343362138284),(917,4746653365566915466453483746058440),(949,837749804301860922),(959,579425459663930110651060027592),(963,120960977551507),(965,26599578134329822517215302),(972,27506309415048039130251290),(1056,3547457),(1059,13208337187768711700559),(1071,76473450479738995181469900),(1074,284758853980834210783664201807),(1079,3481959),(1084,8412692695292820635790),(1087,9335169527061367455961),(1088,3547423),(1089,1508739963184005134),(1093,1058448728514674830),(1098,8707921672962785788108),(1101,132505715417264),(1104,139104596893867),(1107,1139543212648366288),(1108,279253966913847318),(1109,132505648357536),(1115,3481935),(1116,16912490526),(1117,132505648308384),(1118,3514703),(1119,1058466322915647630),(1120,3449143),(1121,132506990485703),(1123,34760011924705551143452694),(1126,132506990485680),(1128,1139536064547512480),(1133,139103523545288),(1134,1139531116141191322),(1146,16980418780),(1147,3449175),(1160,3514655),(1168,1094504467595583658),(1170,995410424936398878),(1171,3416411),(1172,2842967),(1173,103366643761299),(1174,16644055070),(1176,136353804197974),(1177,23018848312),(1179,2744607),(1180,1139543212648243401),(1182,15975686546254390026262),(1183,8929215044004330766538),(1189,139104597410005),(1197,1085492869287542944),(1202,103367400792108542938767439),(1208,73148092724476231900414098),(1210,3449203),(1220,139104530301141),(1229,1139544862318485724),(1230,599233709292125307270466224332),(1231,132506453704913),(1233,3416435),(1245,626470808782878213465190285513),(1246,1085492868750647503),(1248,113257751429198),(1250,16242229475),(1251,129207784136843),(1253,129207784038539),(1256,1139543212648317098),(1258,139104060407925),(1260,932356185352691847),(1261,1058448728581857422),(1265,7505387898412236316570225952514146),(1270,990912328639144083),(1271,3481963),(1273,139104060407989),(1277,3416427),(1283,35063092006408789468790858),(1284,1085497268072218825),(1287,132505916866767),(1291,3449191),(1292,101716571013289),(1293,1026942225639629000),(1295,125358889951436),(1296,136904500256972),(1299,125359158419656),(1303,797232803033186448),(1304,9335137998015416795348),(1306,1058466322915647686),(1307,139104597270716),(1309,10551929457416385806361),(1311,9335151512112900833489),(1313,8634067138824709456076),(1319,1121528813870252208),(1320,8486479672687237652682),(1321,125358889861273),(1323,104576031414278396255133725),(1326,114363102093451),(1330,8670987639222433071242),(1332,569517707961641409315949715604),(1335,284753715345052500267926495246),(1341,1288077325875011598),(1342,3514711),(1349,9335115476167982416072),(1350,9335137998015148269772),(1354,1666466560019677234),(1355,9335169527061703000269),(1357,12618090910408166268950),(1359,27808651550416138681237526),(1362,9335137988668561154249),(1364,1139547610224918688),(1365,76473745654662473696542925),(1367,102265051635847),(1380,15369633904),(1384,76473487157030168680571050),(1387,1049465171377447046),(1391,1121528814205796553),(1393,12617969311018801094687),(1394,1080966175620202523),(1395,9334903784441749110928),(1397,16913399937),(1400,8892375604000107913361),(1401,846779546095444138),(1405,9335169526511208620205),(1407,1085495068847669424),(1410,833262699832221838),(1411,614092012926716688527107997874),(1415,125358554357905),(1416,1085466478122491934),(1420,14765719633),(1421,42041886283446498497149689204177330345),(1422,8634058125027780444298),(1423,1085492869287575764),(1424,76473745672688417816412376),(1439,1116991675178483832),(1441,13651113095330339184727),(1443,124806650757288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1106479 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59c0d081d302f1 0x2560f88a2e811b 0x22fc077c4f30122 0x3bc1c040f9867e) (w 0x18c53d88b881df 0x2204091c57301f6 0x3bc19480a50cf6 0x3e400d83b10882)) (q (w 0x27140978515011a 0x14cc08b8a0f0ade 0x22ac1cb80650276 0x22e20a8caeb007e) (w 0xbb4463819f81ae 0x3bc19481510706 0x3ec04680f90036 0x22ac09785150ae6))) (q (q (w 0x15bc4e28441072e 0x14cc01f8117141e 0x3be0328aeb0276 0x42417680cd118d) (w 0x2440a388b90706 0x11041cb88ab0276 0x3bc2658a270036 0x2bac507811700ca)) (q (w 0x4e453440f9807e 0x116445588b90292 0x231c1af82eb07c2 0x1104513801b05da) (w 0x3bc26582bf0652 0x283c2b7839701d6 0x19401f813b022e 0x15cc07d410995d6)))) (q (q (q (w 0xe0a0a8ca7b0273 0x220407c81090246 0xafc19480a50cf6 0xec4220856f072e) (w 0x132c513801b0276 0x45c03280eb01de 0x3e601f8aeb141e 0x18c45c815100c9)) (q (w 0x42401080968247 0x184091838315ae 0x19ec44080f90a5e 0xca420383b1014a) (w 0x116451382bf0036 0x11042b780ef0996 0x4ec08b8397141e 0x3ac01f806515d6))) (q (q (w 0x3be2e087c88043 0x19ec2f080350271 0x170439f801101ba 0x2bac09d801b0762) (w 0x6c445c401180ca 0x220401085b70b82 0x3ec0cf80ab0cd6 0x3bc1a380670ae6)) (q (w 0x271422085b70022 0x14cc2b7810f05e6 0xfc23a8021026a 0x4ec075801b0762) (w 0x3ba01ac06515d6 0xca40e280118022 0x4ec00d819f118e 0xd409c806515d6))))) (q (q (q (q (w 0x43c17989c50882 0x4ec29984750ade 0x4d40328aeb007e 0x25c201ac0eb0042) (w 0x5e207cc009138e 0x198c14489a3152a 0xbcc1d580ab0292 0x8409a856f021e)) (q (w 0x15cc07d819f0996 0x4ec23a8117144e 0xfc23e806515d6 0x11dc45c410981d6) (w 0x3f410786311222 0x29945788109087e 0x13cc0d4826901f2 0x2b7c222856f138a))) (q (q (w 0x3ac26580ad011a 0x15cc07d80ef043e 0x11d408b8035144e 0x2bac01f813b0a66) (w 0xb419340f980ca 0x22e200fc195003e 0x16dc033817b045e 0xb6032856f021e)) (q (w 0x7fc44584eb01f1 0x3ec0cf801f005a 0x2b7c0568573011a 0x3ac01a8a270996) (w 0x11d42b78021026a 0xfc09d8533022e 0x3ba016c06515d6 0x83400f80131116)))) (q (q (q (w 0x141404682650762 0x2b445c801b0ae6 0x5140a184cb15be 0x3ac01684550896) (w 0x11d42b7844108fa 0xfc09d8533022e 0x4f200fc06515d6 0x289c00d83b1033a)) (q (w 0x3ac28a84b50996 0x43c2208021026a 0x4ec08b84750ade 0xb60328aeb007e) (w 0x2b400e808d006d 0x11540a281430996 0x24404540378ade 0x272c26580ad003a))) (q (q (w 0x7c01b8035144e 0x11d42b789c5005a 0x4ec299811708fa 0x8401f806515d6) (w 0x23dc0cf80aa803b 0x86c1d880fb0ca6 0x43c00d857305e6 0x4ec08b856f144e)) (q (w 0x8409a80eb00ca 0x7e57583a1070e 0x23dc055819f0271 0xbcc10d802d8ca6) (w 0x4d40758065021e 0x15bc03183870042 0x27201ac01d00ca 0x22e401bc6591102)))))) (q (q (q (q (q (w 0x10ec19480fd016a 0xeac1d8801b0872 0x4ec2db801f006a 0x4d4075806515d6) (w 0x18c00e83870042 0x7ec0e18010806b 0x149c00f806f00ce 0x115451389c5112a)) (q (w 0x14cc2db84410ade 0x8407580650276 0x741d0839d074e 0x4601a811715d6) (w 0xb0c136854902f1 0x198c31389a300fe 0x55c1d880ab0cd6 0x7401081170036))) (q (q (w 0x4ec299856f138a 0x15cc07d819f15d6 0x2aa00fc0eb00ca 0x22dc53e80c10cae) (w 0x5e201fc6230c4a 0x81c294812b0ac2 0x19c0fe81bd03fe 0x984136817302f6)) (q (w 0x87c00f803f00fe 0xe1c01081350b6e 0xd408b801d133e 0x14cc2b789c5021e) (w 0x3ec0cf8aeb0276 0x3ac00880650ae6 0x30449b8476803f 0x10e421d832901fa)))) (q (q (q (w 0x22dc037821a8117 0x2ac4ed866700ce 0x6c44a83b10a4e 0xe1c01081350b6e) (w 0xd400e839d074e 0x14cc2b789c5021e 0x3ec0cf8aeb0276 0x3bc07580650ae6)) (q (w 0x1b8c033408d803e 0x86c060806f0652 0x8409a80eb0b6e 0x1be57583a7070e) (w 0x2ac1d5808b1171 0x234037865311ee 0x3ec0cf801f01de 0x1942b7810f0ae6))) (q (q (w 0xe1c010813501d6 0x460088035003a 0xbcc087856f00c9 0x8409a80eb0022) (w 0xbcc2b7810e8023 0x22040ae88b8803f 0x3ec0cf80ab0cd6 0x289c52183ab0ae6)) (q (w 0x4d407580650b6e 0x45c1d0839d0042 0x2bac00e83a70282 0xb411240358022) (w 0x4ec01a801b0762 0x4d4075806515d6 0x4f400e83870042 0x3ac032801f0022))))) (q (q (q (q (w 0x572008c021026a 0x6e2db806d016e 0xe0404b804900c1 0x7e104836a803b) (w 0x8604882890291 0x8400682030111 0x15c4008402d8122 0x254277401180ca)) (q (w 0xb1428080d10086 0x115c46d82fd0706 0x12c507844908a6 0x15c41a4839702b6) (w 0xd6008848d0af6 0x4b44e2853f0b5d 0x44517820d13a2 0x1f1c04187a28087))) (q (q (w 0x3dc15480c90922 0x14fc02b80bf0b5e 0x27145a3868b02b2 0x7c4496814913a2) (w 0x11040218afb010e 0x233401788ab08b6 0xca429584cf064a 0xb143088383009e)) (q (w 0x236c50484491186 0xd241cb815b141e 0x17143e340438022 0x20ac17d881880cb) (w 0x1714415406f9042 0xeac1d885470107 0x32407b87228117 0x2ac13680b901ce)))) (q (q (q (w 0x17bc47b82c90242 0x37433d86751082 0x16dc2e2873d020a 0xbb4017845b0882) (w 0x115c22484e70636 0x56c0088a0f11b6 0xa3c0288349072e 0x24441c5875e811b)) (q (w 0x15e40f087b70c62 0x171439e882b020a 0x2341d8808b042a 0xbc22d828f00a2) (w 0x112427382ff0916 0x4450788db08ae 0x2361a4839702b6 0xa944958a5d0239))) (q (q (w 0x2340328349072e 0x16ac2d2845b006a 0x283c22480430a02 0x2c7204ac3490022) (w 0x25415e81c903e2 0x14042738319025e 0x115c46d80430a1a 0xe5c507815b0892)) (q (w 0x722021c0110692 0x74415e834b052e 0x2de2e38006812b 0x115c04a83970726) (w 0x2da04ac01108a6 0x68c0d085990aba 0x84c1c9838f03e2 0x25423a83970422))))))) (q (q (q (q (q (q (w 0x2e6021801103a2 0x2dc17484530981 0xe5c0088393071e 0xd2c15f40bf8086) (w 0x14c415e850b0996 0x2092060ca4f0a5e 0xa2c0a440c98b8e 0x874450800d01a3)) (q (w 0x116c23e80430b32 0x3cc0aa801108ea 0xd415f82e3057a 0x35c1d8809e801b) (w 0x1d6c3fe8ae50f66 0xec43fe409f8b6e 0x1a5206ec5c70fda 0x12a426180ab0032))) (q (q (w 0x1aec19a886f14fa 0x120c29b80d90d72 0x20243fe881d102a 0x171c3f6877b0f9a) (w 0x324006854901ba 0x55418780990ada 0xbb407982bf15ae 0x160c15e84e70696)) (q (w 0x11d422b84410352 0x10c05c80bf0182 0x10c2b78011006a 0x1ecc06b8012801b) (w 0x171c3fe875b0f8a 0x4e22081c300a2 0x244400cc38b0eb5 0x2660bd81e70c2a)))) (q (q (q (w 0x1ff439c88150f66 0x4c03385c70fda 0x15cc2b680c901ba 0x16dc23a845b0ade) (w 0x6a402180350022 0x2640334013801a 0x166204cc5c70b6e 0xacc0b3824b063e)) (q (w 0x1ecc40a80990386 0x6a402185730ade 0xd43f680111142 0x4fa04cc5c70e72) (w 0x2e63e2810d04e6 0x50c156875b0e3e 0x1fb43fe80990f66 0x13ac46880350b8e))) (q (q (w 0x15b406485730b5a 0x157400684530b62 0xe3c05b82e90022 0x4e02180130726) (w 0x2660b3821313b1 0x26f417580d30cc1 0x236c4cd40bf872a 0xe5405f855d0183)) (q (w 0x4c28080350086 0x56a006c00d0022 0x4c00680bf872e 0x13340d08530801b) (w 0x142c265877e8027 0x1cc2978a4f0a62 0x1dac10f824681b3 0x4cc588832b03e6))))) (q (q (q (q (w 0x18c0428021005a 0x15bc18085730dce 0x1434280820d09ce 0x116c22b88db072a) (w 0x4c507813b1156 0x36405f800d04da 0x4401a8043072e 0x16642d284748027)) (q (w 0x11d2010c0110a4a 0x101c4e8834b06be 0xe5406982bf138a 0x364009856d0042) (w 0x10c01a8011072e 0x1241c04013801a 0x16940f1805d008a 0x236c18c859900f6))) (q (q (w 0x116c22b847d09ce 0x860b6856d08ea 0x844010857315a1 0x10c2b68013001a) (w 0x171c04f40218022 0x2b44373805100c6 0xbb4180856f0ae6 0x3401084e711b6)) (q (w 0x11d4064845b08ae 0x15b40b680350026 0x13ba010c0110086 0x3401085090d02) (w 0x5fa010c0110086 0x4140b8402d8b8e 0x152411b87b30f8a 0x13442cc857300f6)))) (q (q (q (w 0x1fb43fe80070e72 0x34010802d0b8e 0x116c22b845308fa 0x44021856d0192) (w 0x1e01a801308ea 0x29433d88810031 0x1fb43fe87390f66 0x15bc18f83290b8e)) (q (w 0x59c2af85990ae6 0x15b406480dd000e 0x116c2208043006a 0x1e009801108ea) (w 0xa8406484ff0f89 0x1c7c3d980cf0ada 0x90c12582890502 0x9b4220800d0086))) (q (q (w 0x1ff401a87ed000e 0x11d422d85c70e72 0x5fa00cc0130022 0x10c2e3801901a2) (w 0x4c23a845b08fa 0x1d6a00cc0070022 0x1f14082821f0176 0x15b456887b30192)) (q (w 0x5ac13680110ae6 0x171c3f687fd0e72 0x11d422d80070032 0x3402180350022) (w 0x15cc02140078026 0x32419481888033 0x1a042b684bf09e6 0x4dc1c585f3124e)))))) (q (q (q (q (q (w 0x1ce400c87b30eb6 0x114c021855d001a 0xe4c1c780b70022 0x1ff401a87ed000e) (w 0x2e2006c0130b8e 0x16c43d980c9055a 0x171c00885730ada 0x340a1875b0e3e)) (q (w 0xd42e387ed0ffa 0x234422980430aba 0xe3c05b82e90022 0x1e00980070726) (w 0x5540e380990565 0x1e1c27980c7024a 0xcfc28485b1087a 0x13042eb855d037e))) (q (q (w 0x41c47a8393016e 0x44224847508f2 0xd400386810ade 0x4400380750086) (w 0x3620f8348800f 0x112418e814908f5 0x4e00384210022 0x45200cc5c51041)) (q (w 0x3140e08065055a 0x8340448167000a 0x18c00885b700ce 0xb62e28b3e8043) (w 0x58c08880a90875 0x81c043802d055e 0x108400980190042 0x21e444d841f0892)))) (q (q (q (w 0x28d427a82e305c2 0x42c1a08329062e 0xc74190852b0a1a 0x2a94003800d0022) (w 0xb8c18b800d0596 0x4e003801105c2 0x11ec52981250291 0x113c1ed85b1072e)) (q (w 0xce417583d30a82 0x4400980bf000e 0x10e47a8a208043 0xce401083490892) (w 0x24fa010c011000e 0x112420d80458ada 0x1c01a83490093 0x12202ec0210022))) (q (q (w 0x840088007006a 0x57c0b1802c8093 0x6943c3807582c2 0x1241cb84490c42) (w 0x86008802100ba 0x12ec024c5c50e45 0x5242d882ad00a2 0x24b41758a5307b6)) (q (w 0xd42db80850dde 0x11ec0318007080a 0x2fc009801111b6 0x12ec3af405d872e) (w 0x10142db841d0e46 0x14ba03dc5c500c6 0x142c1b6814300b6 0x16e46d82eb084a))))) (q (q (q (q (w 0x16c2e2807b0fe1 0xd415f800700ba 0x11ec1c0861105da 0x2fc009801111b6) (w 0x604175405b872e 0x16c1cb841b057e 0xd40038013017e 0xe3c05b405b8022)) (q (w 0x1742b78a5080bb 0xd402d83490836 0xd2202dc013000e 0xcec54680b70836) (w 0x16c00980070022 0x1ec163872a80f7 0x441a4880f072e 0x16c0108013006a))) (q (q (w 0x3b400340858b8a 0x16ba043c05b010a 0x14dc3e28549055a 0x198c44089a3090e) (w 0x5240668a9b0cd6 0x3241d884830eb6 0x1ff440a871f103a 0xd841c480870fda)) (q (w 0x286c03d8a211552 0x4c20280350022 0x108c2e3805b0042 0x171c5648085000e) (w 0x21c1cb805c810f 0x21400980070836 0x2162e2873c80bb 0xa043c10d1259)))) (q (q (q (w 0xe00885b10afa 0x1941d880870f31 0x226299800300a2 0x22404cc5750105) (w 0x14c1cb838305da 0xbc0048055009e 0x106c03d834b0692 0xba417283db07b2)) (q (w 0x840038405006a 0x8602e805b0652 0x13e1a486ef0021 0x80c029c9f30059) (w 0x14bc29584c9009e 0xe5c5298a1b06c2 0x441a48425017e 0x16c0098007006a))) (q (q (w 0x1f12003c02100ba 0x171c39c40138b8e 0xd62e387fc8043 0x1a027c5c70eb5) (w 0x1c7a003c05d0ade 0x237401a40558b8e 0x16e00880fd0202 0x32202ec5c70fd9)) (q (w 0x18c01a838914de 0xdfc43c833906c2 0x16c02e800105da 0x604010804f00aa) (w 0x16dc20a841b1442 0x51423a84050022 0x1ee003847b028e 0x14bc212809103d5)))))))) (q (q (q (q (q (q (q (w 0x22616f82e50a16 0x21e204fca091515 0x1c418b80a98122 0x7c033407185d6) (w 0x10e4030832903de 0x12200fc4f500fa 0x7c27382ed0002 0xaa40288065034e)) (q (w 0xb841ed83d30b62 0x27c286802d00e2 0x22450f8a8d0032 0xd2449680790076) (w 0x23d42db811f00f6 0x51423a84050022 0x6003847b028e 0x2abc00f81670075))) (q (q (w 0x5142db80650566 0x117c2868007028e 0x3f41ed85b10032 0x135c203834b0a82) (w 0x2a34000847b0096 0xf4c17088f505ca 0x7e1a4801108ea 0x204018820b0039)) (q (w 0x27b41548075005a 0x16c4286834b003e 0xf4c22f8407151a 0x51417082e507b6) (w 0x23d402584d7000e 0x11ec23a83490022 0x2a444d401d8002 0x12c00e8425062e)))) (q (q (q (w 0x11d400888f50692 0x4003847b028e 0xe241d880c8803b 0x135c0838361006a) (w 0x17d447b80af0022 0x8402d85b71476 0x107c20d80b7028a 0x13c0a38055019a)) (q (w 0x101420a805d000e 0x11ec000801d01c6 0x600888f508ea 0xe0a00ec399000d) (w 0x7e29788c30122 0xbf42d2808d00c9 0x7c280845709ce 0x2fc46d8aa51176))) (q (q (w 0x740008449000e 0x9cc11340318022 0x1fe43d587fb0f7e 0x15cc13288c70e2e) (w 0x144018813b0bbe 0xbf417680250882 0x114c578806705fe 0x2441c083290b6e)) (q (w 0x14042738319025e 0x22ec00f850d08ae 0x2fc46d8449154a 0x44003801d0002) (w 0x254048838104a6 0x16ac2738319025e 0x2a9445d801f0a02 0x112400380bf11b6))))) (q (q (q (q (w 0x74000845b08ae 0x15b4064401f8022 0x17cc49380a301ba 0x16dc02e8a3b0063) (w 0x15401a83490882 0x7c2b883488077 0x9402781010076 0x2dc0108035001a)) (q (w 0x114c22b845b003e 0x1c00880010892 0xf445034001803a 0x1a6c4ba842b0482) (w 0x6b42fe400789be 0x13840a581990d26 0x27bc25184a90986 0x164c2d6401d90de))) (q (q (w 0x965108018803f 0xee0008a210051 0x2062020c0410105 0x256a025c5c51442) (w 0x11cc236801108be 0x1c8c10f810280b7 0x1c62e280ff0f6e 0x4202dc68500b5)) (q (w 0x81c021846d00a6 0x11b4008805b0406 0x12745104043873a 0x192029c39d0086) (w 0x61c01682a900e2 0xec43c582ed0966 0x1ad202dc57d0022 0xb6c2d8805b0b8a)))) (q (q (q (w 0xe1c20280110a66 0x49a02dc4a108da 0x8cc05882b30012 0x143402d80988013) (w 0xcbc1ed8a530a46 0x256c1e98a43005e 0x14c000846d08e6 0x4428080250076)) (q (w 0x16e1ce8043093a 0x196449680e10305 0xa6c0fd8063016a 0x16c412285790012) (w 0xe9c1c385b70a8e 0x294c50f85270a1a 0xbc19783dd07b6 0x11cc4ad83d31486))) (q (q (w 0xec029800108da 0x122c1ce849d004a 0x44021850100b6 0x10443289308013) (w 0xbc02d804b0012 0x256c50f83d31486 0x140401d802500a6 0x44021849d09ea)) (q (w 0xe7423684050002 0x220c05a400988e6 0x5cc2db85c5040a 0x148c432804b0966) (w 0x19c1d3800109ea 0x1e2c17685b70012 0xcbc1c389310762 0x4454680250076)))))) (q (q (q (q (q (w 0xbc43f8405073a 0x106c54682db1486 0x400882e9081e 0x26020839d08da) (w 0x22021c8f50021 0x11b4021899f07a6 0x151c3458b068013 0x23dc07080a680a7)) (q (w 0x12c17981970ca6 0xec20285750af2 0x24c40128a43005e 0x287c5298a8d07a6) (w 0x24299813b12b6 0x11b41ce84730086 0x260008011070e 0x171439180cf0f6d))) (q (q (w 0x1edc07f825c8087 0x19ac31385c50b6e 0x12c1798043014e 0x14c10a85750af2) (w 0x10741e983db080a 0xba41728a8d0076 0x106c20789310022 0x12cc002830680b7)) (q (w 0x1324298819b0006 0x138c016804b0352 0x13d428682a910ca 0x21c032887f0b62) (w 0x27bc49380b301fa 0xb8420286670cc6 0xec197800907b6 0x1041d882db004a)))) (q (q (q (w 0xbc207893100b6 0xf4c1748a8d1486 0x4400083d905ca 0x15f402140038836) (w 0x2594025841d1536 0x103c498803b0006 0xbc02d8041080a 0xf641e98a8d1486)) (q (w 0xba420d80110002 0x11244ce400385ca 0x21fc22080a4800b 0xec433184f5124e) (w 0xbc197896510ca 0x287c0258931000a 0x401484050022 0x5b4016403b8032))) (q (q (w 0x2a5a02dc16f02d2 0x17143db407188ae 0x19ac313825f00eb 0x5cc07f80431536) (w 0x14259802f0afa 0xb6c19083171262 0xec1758a1f14a6 0x16dc02d8071151a)) (q (w 0xc20280010022 0x1e6510803b8082 0x2014052892912c9 0x34c220832f0762) (w 0x23d43f388070fee 0x1403c849d0faa 0x2420280010022 0xec20a80410006))))) (q (q (q (q (w 0x1422b8aaa800b 0x1601d80090022 0x229c24d85970181 0x107c0048011000a) (w 0x128407840058076 0x4ec02d80030022 0xc8400480050a66 0x1e62e288188077)) (q (w 0x1e4264812d0059 0x14cc09d80090076 0x4400285b313e6 0x46201dc0090a56) (w 0x15d4025407b85e6 0x4014840500f6 0x16c50f893100ea 0x12e00285330276))) (q (q (w 0x401480771259 0x294c025872280f7 0x14cc09d807b00b6 0xec2858579000a) (w 0x16dc03380050022 0x24cc04d404b8b8a 0x1e42bc82f301fe 0x91402983ab0aea)) (q (w 0x226c103802d0ab6 0x294c17589310096 0xec286850b143e 0x4400184050b6e) (w 0x4ec02d80010052 0x4aa016c0050a66 0x86426485b303ae 0x140445380731242)))) (q (q (q (w 0x24016893901e2 0x4ec02d80110006 0x12001c0050a66 0x24f4045402d8aea) (w 0x10c0538a9f0cd6 0x16dc2bc807501fe 0x14aa01dc931005e 0xbcc01d80438b4a)) (q (w 0xcbc016848b00f2 0xc8401780251262 0x115c02f84211272 0xc22088db0892) (w 0x14cc09d802900b6 0x40088009000a 0x15b41a44003880a 0x15bc1a440058006))) (q (q (w 0x171c40a40098006 0x5405081b6804b 0x96c2728291039e 0xbcc43284a9007a) (w 0x1f3440a80db0906 0x199c4f7886f116e 0x198c49380b31346 0x171c19783b1015e)) (q (w 0x79420280010012 0x105402e80050192 0x13a002c0030692 0x105402e8005019a) (w 0xc1a4842300aa 0x13c2db811a800b 0x19c004802505e6 0x17420285b7000a))))))) (q (q (q (q (q (q (w 0xd242118055082a 0xd8400f40058006 0x106c00680b708ae 0x11400180110692) (w 0x106c05b8457082a 0x1401a800d0692 0x1f6a002c0110006 0x7a004c0010b8e)) (q (w 0x115c2e3881d0a0e 0x341a4841b016e 0xc00480050022 0x116c0a284788007) (w 0x20744458066800b 0x5cc0bd801300c6 0x97c03f821b044a 0x19ac3338627116e))) (q (q (w 0x16dc13980cf0156 0xbcc2e385730f66 0x1741d8856f004a 0xd242b680c90ae2) (w 0x1c0c09b8654801b 0x1c7c01c8143009e 0x9402e82f3001a 0xd242db856f0ae2)) (q (w 0x11d41c385c71016 0x3601a800308f2 0x562af824b146d 0x19c0b9888b0025) (w 0x1dc139825f00fe 0x38406a8055007e 0x13040a38093009e 0x16dc17082e50752)))) (q (q (q (w 0x11d41c3880b0002 0x44006800308f2 0x3242e385730f66 0x15bc01282f30ada) (w 0x361a4857100ba 0x1c0c02780d70035 0x174179800d161e 0x15bc2b887b3004a)) (q (w 0xc23a83870ae6 0x362e3880b0692 0x13c09b80310065 0x11041a4800300ba) (w 0x112401a85c708a6 0x44006845b0042 0x5a006c3490ae2 0x10c58f40139176))) (q (q (w 0x5e2ae8591133e 0x16640d082430255 0x132c05682a50546 0x7e28688db0b56) (w 0x6a427080df0d41 0x142c2808a428043 0xbdc01e85c8804b 0x65c11280b50f96)) (q (w 0x110435f8475070e 0x2940a780a1000e 0x19e42b8853d0166 0x1a6c34f8975117a) (w 0xcbc2c1848309be 0xb62ae894a800f 0xb42d6849f163d 0x1bc197802e805b))))) (q (q (q (q (w 0x148c25989fb1486 0xbb42f983d709ea 0x6c0ae85b10b66 0xe9c0a48707055a) (w 0x16dc23a8b1f070e 0x16c009892d0002 0x4400680710006 0x1a200dc2db0032)) (q (w 0x116c017873d00b2 0x6400d84410892 0x16dc12f81730022 0x34020807f00ca) (w 0x1d402480cb01fe 0x11c44dd401b925a 0x2b9a018c44911b6 0xc423a85b3074e))) (q (q (w 0x1fc032801b0a02 0x16c00980010082 0x12406580110006 0x3403a80ff125a) (w 0xba00dc5770b8a 0x1423a80690892 0x340ae8707074e 0x12406580110006)) (q (w 0x17142db892d00ea 0x6e00d86251222 0xcbc00c848d10bd 0x4a42fb88b7016a) (w 0x4400085b7005e 0xe741c3892d00da 0xce006800308ea 0x3f405a893707d1)))) (q (q (q (w 0xeec21c85410652 0x2c7c1c383a10066 0x50c39e85b708ea 0x51c2e2870700da) (w 0xc006805b0026 0x62019c92d0022 0x15dc4dd81010046 0x112446d8471005e)) (q (w 0x1cf403680330882 0x50c0a385c50e0e 0x4c49680010b6e 0x44001800d00b6) (w 0xcc2bf801a8067 0xce2e287068037 0xca407e80370169 0x19b201ac4390a82))) (q (q (w 0x10340a782210b9a 0x35c57182610b0e 0x15f40b9807504b2 0x1e405a84b30666) (w 0x39446088f7116e 0xbb417982f505de 0x19540a485f50bee 0x3f4092809d02ee)) (q (w 0xe9c019801b1262 0x1042d883ab0792 0x266c00c83bf05b6 0xd41eb85ad0a46) (w 0x16dc49683870742 0x16c0098471133e 0xde00680110006 0x1d4241857d00f1)))))) (q (q (q (q (q (w 0x27ec4d18a7b13c6 0x2d432c86511102 0x6401b843d0652 0xf5c1df899b0082) (w 0x24c449685b7006a 0x11c41d083870036 0x267c00880030026 0x21201ac05b001a)) (q (w 0x4a406680490286 0x10201bc5b7011e 0x26242a484811686 0x64280899b10be) (w 0x268c45b80b5065e 0xbc01b85f30bee 0xe74238899f006a 0x4c4968001070e))) (q (q (w 0x44001800d00b6 0x1e201ac01b1262 0x122425a8481108e 0x14040188a3110be) (w 0x285c22b84530002 0x112401780370bea 0x6c498803508ea 0xc006805b0026)) (q (w 0x21201cc92d0022 0x249c01c801914ae 0x116c01780370be6 0xd423a84410892) (w 0x3402d8013125a 0x6c49880110006 0x1840238af2806b 0xbc100809700ca)))) (q (q (q (w 0x33419285ab0032 0x1cc220844911b6 0x11d402485310a5e 0xe9c00281470412) (w 0x1dc03680670066 0x6c498803500c6 0x16dc02d892d0026 0x1600680030022)) (q (w 0x1c2b7838b0f5d 0x2bc427a85730de2 0x166c46d84cb15be 0x4422d84530006) (w 0x29433d888102b6 0x34002813b0762 0x1e2388441065e 0x1bec46d84cb15e1))) (q (q (w 0x1b4033815b000e 0x1400685b700ee 0x1e238801108a6 0x63c46d850d15bd) (w 0x4423880070eaa 0x1e0028583001a 0x662c184ab031d 0x23dc05981310155)) (q (w 0x65c3288653124e 0x1bfa00dc32f05e6 0x1bec1d8801b0ade 0xe1c1d3801900da) (w 0xc008800708ea 0x1e00680050276 0x1bf438085551335 0xe841d3801900da))))) (q (q (q (q (w 0x1c0200dc475073a 0x82405e402f8062 0x1b4033815b005e 0x1d62017c47100ee) (w 0x6c01787550062 0x400885b7000e 0x1409d85330006 0x1bf40094007801a)) (q (w 0x11e41d3892500da 0x442cd800708fa 0x1e00685190006 0x6e03685710df1) (w 0x14642cd83a7124a 0x143400d85de805f 0x2bc4033403395be 0x236c03b84cb0066))) (q (q (w 0x114c2b8815b0e9e 0x62017c5b7005e 0xbc23a83a70036 0x340018011000e) (w 0x2c140a94007800a 0x149c2d885990496 0x19c2ae850d0a46 0xe8437b899f0bae)) (q (w 0x112423a88f5073a 0x442db800700c6 0x1e002800d0006 0x3d200cc4490021) (w 0x6440f9806701ae 0x1c2db815304ce 0x15bc1c3813b0a66 0x3a42ef85271336)))) (q (q (q (w 0x15cc00080250776 0x175c2918599002a 0x157423a839d0742 0x23d40068003163e) (w 0x5600880050032 0xab4028814d004d 0x5414580e10292 0x16641dd857304da)) (q (w 0x175c2d88523004a 0xe841d3855d0ade 0x11e458f8387073a 0x6447a813b08ea) (w 0x3400180010022 0x93a00ac007000a 0x15742fb899b116e 0x11d458f8a7b070e))) (q (q (w 0x1c3fc87e90f5e 0xc2b98169002a 0x3400881650bbe 0x50c3964019800a) (w 0x5d4070810108f2 0x16dc0478a7b013a 0xc2b98015000e 0x3400881650bbe)) (q (w 0x2c6410d401b800a 0xc00d85f7116e 0x2c6c23a401b800e 0xc0088051163e) (w 0x1400684cd02d2 0x9400d8018804b 0x142b880050ade 0x6842298afe8033))))))))) (q (q (q (q (q (w 0x1400c84cd02d2 0x166200cc011001a 0x13340b48019002e 0x44001800d000a) (w 0x6e59085ac8033 0x114c46d899f15bd 0x340b6850d000a 0x96286801b0022)) (q (w 0x14001801102da 0x62c2cc4027801a 0x1404291800f0abe 0x201a007c475005a) (w 0xb6089899f112a 0xbe24d88a7100d 0xb40178adf05d5 0xb6007845708a6))) (q (q (w 0x15c405183b10fd5 0x40409485f3124e 0x116c01685010e6e 0x1cba007c00f0882) (w 0x3f4080810d003e 0x110422d85a50046 0x7ca00fc49d163e 0x644440824b14f6)) (q (w 0x15cc2b886590b62 0xe1c29180b50b32 0xcbc2ae845308ea 0x4ec01385df001e) (w 0x1400380150032 0x440008003001a 0x177c007801f0b6e 0x5400c813b004e)))) (q (q (q (w 0xc0068005000e 0x7e2db80110002 0x29429b844113a9 0x30c32889271346) (w 0xec4197848305e6 0x4340c982c0805b 0x99c25687c2805f 0xbc1d886b48067)) (q (w 0xcbc2b785830066 0x400a813b001e 0x1c00c80270bbe 0x34002801f0b6e) (w 0x142017c0110006 0xbc016828f0ae2 0x9c2ef800f003e 0x16dc00080150032))) (q (q (w 0x14003800d0276 0x2d2019c0110006 0x110445b8475070e 0xcbc04e80230bee) (w 0xb42b881908047 0x177c007801f005e 0x400a8019004e 0x1c006813b0b6e)) (q (w 0xb60088003000a 0xbe0be84ad0e5d 0x404017845b0059 0x3c00f80330046) (w 0x442db80270bbe 0x5400380030002 0x34002813b0032 0x92c51f8598801f))))) (q (q (q (q (w 0x7e2af84750b62 0x2bc42fb801d00cd 0x52404784f505e6 0xa2403580570fc6) (w 0x166424187ab0ae2 0xc3c26587fb0ae6 0x114c22d88db0062 0x157c2b787f9003e)) (q (w 0x146400085b70476 0x4ec29980070b06 0x4c3fa8751000a 0x3400a800f0fee) (w 0x2a003c0110006 0x3c3fb8007004a 0x3400280150032 0x6a002c0030022))) (q (q (w 0xa400180110faa 0x1e00280090002 0x2e3d3818d1151 0x2c03380211431) (w 0xe143d38713019e 0x16644e0857304da 0x13d42868523030a 0x1f5c3ec8483000e)) (q (w 0x7c2ae856f1336 0x17142db8475163e 0x43ea80290276 0x4400180050012) (w 0x16641c28148800f 0x8241018adf0b4a 0x132c238853108b6 0xc009800711b6)))) (q (q (w 0x401480110faa 0x1eea005c0050012 0x6840fa81850e52 0x166427a850d04da) (w 0x132c3ea801715be 0x1e9c00580670fb2 0x132c23885310b6e 0x14cc003803111b6)) (q (w 0xc00980290276 0x1f5c00880090faa 0xa42b98001000a 0xa42b780050002) (w 0xac0268001000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h79 h97 h111 h112 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1106479 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4131,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1211,(R u123 Z2204 123),Z3493⟩,⟨Z333,Z1424,Z2488,Z3765⟩,⟨Z622,Z1779,Z2781,Z3913⟩,⟨Z940,(R (R Z2008 u111 111) u119 119),(R u123 Z3068 123),Z4014⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4160,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1251,(R u112 Z2267 112),Z3575⟩,⟨(R u1 Z423 1),(R (R Z1495 u95 95) u125 125),Z2594,Z3809⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1839 98),(R (R Z2884 u24 24) u55 55),Z3937⟩,⟨(R u82 Z1007 82),(R u112 Z2054 112),(R (R Z3200 u30 30) u61 61),Z4033⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1297 18),Z2329,Z3620⟩,⟨Z489,(R u63 Z1569 63),Z2665,Z3848⟩,⟨Z750,Z1893,(R u123 Z2941 123),(R Z3961 u79 79)⟩,⟨Z1063,Z2097,(R u63 (R u32 Z3268 32) 63),Z4058⟩⟩,⟨⟨(R Z298 u66 66),(R Z1367 u59 59),(R u63 Z2394 63),Z3716⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3879⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3007,(R Z3980 u79 79)⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),Z3339,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4145,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1218,Z2233,Z3505⟩,⟨(R Z347 u79 79),Z1436,Z2525,Z3786⟩,⟨Z632,(R Z1795 u97 97),Z2788,Z3917⟩,⟨Z953,Z2014,(R Z3092 u59 59),Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4164,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1268,Z2277,Z3589⟩,⟨(R u65 Z441 65),Z1533,(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨Z720,Z1852,Z2904,Z3942⟩,⟨Z1023,Z2060,Z3222,Z4039⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),(R u112 Z2358 112),Z3641⟩,⟨Z512,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2680,Z3860⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1901 u97 97),Z2965,(R Z3965 u79 79)⟩,⟨Z1072,Z2117,Z3317,Z4064⟩⟩,⟨⟨Z307,(R u123 Z1387 123),(R u63 Z2401 63),Z3722⟩,⟨(R Z588 u16 16),(R u98 Z1742 98),Z2733,Z3883⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3016,Z3984⟩,⟨(R (R Z1153 u24 24) u55 55),Z2172,Z3417,Z4118⟩⟩⟩,⟨⟨⟨⟨Z88,Z4152,Z88,Z88⟩,(R Z1233 u96 96),Z2253,Z3539⟩,⟨Z387,Z1464,(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨Z651,(R u34 Z1801 34),Z2801,Z3924⟩,⟨Z964,Z2040,(R u123 Z3099 123),Z4024⟩⟩,⟨⟨Z173,Z1280,(R Z2300 u61 61),Z3595⟩,⟨(R u65 Z449 65),Z1546,(R u123 Z2640 123),Z3832⟩,⟨Z735,Z1867,(R (R Z2910 u119 119) u128 128),Z3950⟩,⟨Z1037,Z2076,(R (R Z3226 u125 125) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),Z2365,Z3682⟩,⟨Z524,(R u32 (R (R Z1631 u16 16) u24 24) 32),Z2693,Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z2971,(R Z3971 u79 79)⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3323,Z4103⟩⟩,⟨⟨Z314,(R u32 Z1399 32),(R u112 Z2476 112),Z3733⟩,⟨Z602,Z1754,(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨(R u82 (R Z916 u66 66) 82),Z1962,(R u127 (R u123 Z3050 123) 127),Z3996⟩,⟨Z1158,Z2181,Z3460,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1239,Z2258,Z3559⟩,⟨Z406,(R Z1473 u61 61),(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨Z664,(R u98 Z1828 98),Z2859,Z3933⟩,⟨(R u18 Z974 18),(R u112 Z2046 112),(R Z3123 u128 128),Z4029⟩⟩,⟨⟨(R Z190 u66 66),Z1287,(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z459,(R u63 (R u32 Z1560 32) 63),Z2653,Z3839⟩,⟨(R Z745 u16 16),Z1880,(R (R Z2934 u59 59) u61 61),Z3957⟩,⟨Z1046,Z2088,(R u63 Z3246 63),Z4049⟩⟩,⟨⟨(R Z270 u2 2),Z1349,(R u112 Z2370 112),Z3688⟩,⟨Z541,(R u34 (R u1 Z1668 1) 34),Z2697,Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z2997,(R Z3976 u79 79)⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3331,Z4109⟩⟩,⟨⟨Z323,(R u32 Z1407 32),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3739⟩,⟨Z616,Z1768,Z2756,Z3907⟩,⟨Z934,(R Z1984 u55 55),(R u127 (R u123 Z3057 123) 127),Z4008⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2195 u59 59),Z3465,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1212,(R Z2218 u111 111),Z3495⟩,⟨Z336,Z1428,Z2499,Z3773⟩,⟨Z625,Z1789,Z2782,Z3914⟩,⟨Z948,(R (R Z2009 u111 111) u119 119),Z3071,Z4015⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4161,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1256,(R u112 Z2268 112),Z3577⟩,⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1840 98),Z2897,Z3938⟩,⟨(R u82 Z1009 82),(R u112 Z2055 112),(R (R Z3201 u30 30) u61 61),Z4034⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1316 82),Z2339,Z3632⟩,⟨Z498,(R u63 Z1571 63),Z2673,Z3854⟩,⟨(R u112 Z816 112),Z1894,(R u123 Z2952 123),(R Z3962 u79 79)⟩,⟨Z1064,Z2109,(R u63 Z3269 63),Z4059⟩⟩,⟨⟨Z300,Z1369,(R u63 Z2396 63),Z3718⟩,⟨(R Z564 u79 79),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z3010,Z3981⟩,⟨Z1126,Z2166,Z3341,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1227,(R Z2245 u48 48),Z3524⟩,⟨(R Z348 u79 79),Z1440,(R Z2537 u97 97),Z3787⟩,⟨Z633,(R Z1796 u97 97),Z2793,(R Z3919 u79 79)⟩,⟨Z960,Z2017,(R Z3093 u59 59),Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1271,Z2283,Z3591⟩,⟨(R u65 Z443 65),Z1535,(R u123 Z2622 123),Z3828⟩,⟨Z721,Z1854,(R (R Z2906 u119 119) u128 128),Z3943⟩,⟨Z1025,Z2064,Z3223,Z4040⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),(R u112 Z2359 112),Z3651⟩,⟨Z518,(R u32 (R (R Z1628 u24 24) u30 30) 32),Z2690,Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1903 u97 97),Z2966,(R Z3967 u79 79)⟩,⟨Z1074,(R u34 Z2122 34),Z3318,Z4081⟩⟩,⟨⟨Z308,(R Z1388 u95 95),(R u63 Z2402 63),Z3724⟩,⟨(R Z590 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,Z3884⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z3017,Z3986⟩,⟨(R (R Z1154 u24 24) u55 55),Z2175,Z3432,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4153,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1234 u96 96),(R u112 Z2254 112),Z3540⟩,⟨Z388,(R (R Z1469 u30 30) u61 61),(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z652,(R u34 Z1810 34),Z2802,Z3928⟩,⟨Z966,(R u112 Z2042 112),(R u123 Z3100 123),Z4026⟩⟩,⟨⟨Z185,Z1282,(R Z2302 u61 61),Z3596⟩,⟨(R u65 Z450 65),(R Z1547 u96 96),(R Z2643 u119 119),Z3833⟩,⟨Z737,Z1868,Z2912,Z3951⟩,⟨Z1038,Z2077,(R (R Z3227 u125 125) u128 128),Z4046⟩⟩,⟨⟨(R u65 Z238 65),Z1337,(R u112 Z2367 112),Z3683⟩,⟨Z528,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2694,Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2977,(R Z3973 u79 79)⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3325,Z4104⟩⟩,⟨⟨Z317,(R u32 Z1400 32),(R u112 Z2479 112),Z3735⟩,⟨Z603,Z1763,(R (R Z2752 u119 119) u125 125),(R Z3897 u79 79)⟩,⟨Z917,(R Z1979 u55 55),(R u127 (R u123 Z3051 123) 127),Z3998⟩,⟨Z1161,Z2183,Z3462,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1242,(R u112 Z2261 112),Z3560⟩,⟨(R u1 Z408 1),Z1478,(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨(R Z665 u79 79),(R u98 Z1829 98),(R Z2880 u55 55),Z3934⟩,⟨(R u82 Z997 82),Z2047,Z3177,Z4030⟩⟩,⟨⟨(R Z191 u66 66),Z1288,(R (R Z2325 u111 111) u125 125),Z3616⟩,⟨(R Z483 u2 2),(R u63 (R u32 Z1562 32) 63),Z2655,Z3840⟩,⟨(R Z747 u16 16),Z1881,(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨Z1051,Z2091,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4053⟩⟩,⟨⟨(R Z294 u66 66),(R Z1363 u59 59),(R u112 Z2371 112),Z3697⟩,⟨Z542,(R u34 (R u1 Z1669 1) 34),Z2700,Z3876⟩,⟨(R u18 Z890 18),(R u34 Z1924 34),Z2998,(R Z3977 u79 79)⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3333,Z4110⟩⟩,⟨⟨Z329,(R u32 Z1412 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3741⟩,⟨Z617,Z1770,Z2757,Z3908⟩,⟨Z935,Z1985,(R u127 (R u123 Z3061 123) 127),Z4009⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2196 u59 59),Z3467,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1214,Z2223,Z3496⟩,⟨Z342,Z1429,Z2511,Z3774⟩,⟨Z628,Z1791,Z2783,Z3915⟩,⟨Z949,(R (R Z2010 u111 111) u119 119),Z3085,Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1259,Z2273,Z3578⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨Z700,(R u98 Z1841 98),Z2898,Z3939⟩,⟨(R u82 Z1011 82),Z2056,Z3220,Z4036⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1319 82),(R u112 Z2356 112),Z3633⟩,⟨(R Z509 u66 66),(R u63 Z1572 63),Z2678,Z3858⟩,⟨(R u112 Z818 112),Z1898,(R u123 Z2953 123),(R Z3963 u79 79)⟩,⟨Z1069,(R Z2114 u97 97),(R u63 (R u32 Z3271 32) 63),Z4061⟩⟩,⟨⟨Z302,(R u123 Z1376 123),(R u63 Z2398 63),Z3719⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3013,Z3982⟩,⟨Z1129,Z2170,Z3372,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1229 u96 96),(R Z2249 u48 48),Z3536⟩,⟨Z353,(R Z1446 u96 96),(R Z2538 u97 97),Z3789⟩,⟨Z634,(R Z1798 u97 97),Z2794,Z3922⟩,⟨Z961,Z2021,(R Z3094 u59 59),Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1273,(R Z2297 u61 61),Z3593⟩,⟨(R u65 Z446 65),Z1536,(R u123 Z2629 123),Z3829⟩,⟨Z722,Z1860,(R (R Z2907 u119 119) u128 128),Z3944⟩,⟨Z1027,Z2065,(R (R Z3224 u125 125) u128 128),Z4043⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),Z2361,Z3670⟩,⟨Z519,(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2691,Z3862⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z2968,(R Z3969 u79 79)⟩,⟨Z1075,(R u34 Z2126 34),Z3319,Z4095⟩⟩,⟨⟨Z309,Z1394,(R u112 Z2472 112),Z3726⟩,⟨Z592,Z1746,(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R u82 Z912 82),Z1955,(R u127 (R u123 Z3045 123) 127),Z3994⟩,⟨(R Z1155 u55 55),Z2177,Z3452,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4154,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,(R u112 Z2255 112),Z3542⟩,⟨Z393,(R (R Z1470 u30 30) u61 61),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z654,(R u98 Z1826 98),Z2804,Z3929⟩,⟨Z967,Z2043,(R u123 Z3105 123),Z4027⟩⟩,⟨⟨Z187,Z1283,Z2307,Z3613⟩,⟨(R u65 Z452 65),(R Z1552 u96 96),Z2647,Z3835⟩,⟨Z739,Z1872,Z2921,Z3954⟩,⟨Z1043,Z2080,(R u63 Z3235 63),Z4047⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R u112 Z2368 112),Z3684⟩,⟨Z529,(R u34 (R u1 Z1663 1) 34),Z2695,Z3873⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),Z2991,(R Z3974 u79 79)⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3327,Z4107⟩⟩,⟨⟨Z318,(R u32 Z1401 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3737⟩,⟨Z614,Z1764,Z2753,Z3900⟩,⟨Z922,(R Z1982 u55 55),(R u127 (R u123 Z3055 123) 127),Z4004⟩,⟨Z1167,(R Z2191 u59 59),Z3463,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4158,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1247,(R u112 Z2262 112),Z3572⟩,⟨(R u1 Z417 1),Z1479,(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨(R Z666 u79 79),(R u98 Z1836 98),(R (R Z2881 u24 24) u55 55),Z3935⟩,⟨(R u82 Z998 82),(R u112 Z2051 112),(R Z3198 u61 61),Z4031⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3617⟩,⟨Z486,(R u63 (R u32 Z1563 32) 63),Z2656,Z3841⟩,⟨(R Z748 u16 16),Z1886,(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨Z1053,Z2093,(R u63 Z3265 63),Z4054⟩⟩,⟨⟨(R Z295 u66 66),(R Z1364 u59 59),Z2374,Z3703⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),Z2707,Z3877⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z3003,(R Z3978 u79 79)⟩,⟨(R u82 Z1119 82),(R u98 Z2158 98),Z3335,Z4111⟩⟩,⟨⟨Z330,(R u32 Z1413 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3756⟩,⟨Z618,Z1777,Z2762,Z3911⟩,⟨Z937,Z1988,(R u127 (R u123 Z3062 123) 127),Z4010⟩,⟨(R (R Z1180 u95 95) u119 119),Z2198,Z3488,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1215,Z2231,Z3500⟩,⟨Z345,Z1430,Z2513,Z3784⟩,⟨Z630,(R Z1794 u97 97),Z2787,Z3916⟩,⟨Z950,Z2011,Z3090,Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1262,Z2276,Z3579⟩,⟨(R u65 Z440 65),(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨Z719,Z1850,Z2901,(R Z3940 u79 79)⟩,⟨Z1021,(R u112 Z2057 112),Z3221,Z4038⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1322 82),(R u112 Z2357 112),Z3637⟩,⟨(R Z510 u66 66),(R u63 Z1573 63),Z2679,Z3859⟩,⟨(R u112 Z821 112),(R Z1900 u97 97),(R Z2963 u125 125),(R Z3964 u79 79)⟩,⟨Z1070,(R Z2115 u97 97),(R u63 (R u32 Z3273 32) 63),Z4063⟩⟩,⟨⟨Z304,(R u123 Z1382 123),(R u63 Z2399 63),Z3721⟩,⟨Z568,(R u98 Z1740 98),Z2732,Z3882⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3015,Z3983⟩,⟨(R (R Z1151 u24 24) u55 55),Z2171,Z3385,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4150,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1232 u96 96),(R u112 Z2250 112),Z3538⟩,⟨Z384,Z1447,(R Z2539 u97 97),Z3791⟩,⟨Z650,Z1799,Z2799,Z3923⟩,⟨Z962,(R u112 Z2039 112),(R Z3096 u59 59),Z4023⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,Z1274,(R Z2299 u61 61),Z3594⟩,⟨(R u65 Z447 65),Z1545,Z2630,Z3830⟩,⟨Z723,Z1866,(R (R Z2909 u119 119) u128 128),Z3945⟩,⟨Z1032,Z2067,(R (R Z3225 u125 125) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),Z2363,Z3680⟩,⟨Z522,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z2692,Z3864⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),Z2969,(R Z3970 u79 79)⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3321,Z4101⟩⟩,⟨⟨Z310,(R u32 Z1395 32),(R u112 Z2474 112),Z3729⟩,⟨Z596,Z1751,(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨(R u82 Z914 82),Z1958,(R u127 (R u123 Z3049 123) 127),Z3995⟩,⟨Z1156,Z2179,Z3458,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1236,(R u112 Z2256 112),Z3543⟩,⟨Z402,(R (R Z1471 u30 30) u61 61),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z663,(R u98 Z1827 98),Z2805,Z3930⟩,⟨Z969,(R u112 Z2045 112),Z3111,Z4028⟩⟩,⟨⟨(R Z188 u66 66),Z1285,Z2311,Z3614⟩,⟨Z455,(R u63 (R u32 Z1557 32) 63),Z2652,Z3837⟩,⟨Z742,Z1874,(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨Z1044,Z2086,(R u63 Z3236 63),Z4048⟩⟩,⟨⟨Z262,Z1343,(R u112 Z2369 112),Z3686⟩,⟨Z531,(R u34 (R u1 Z1666 1) 34),Z2696,Z3874⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z2992,(R Z3975 u79 79)⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3328,Z4108⟩⟩,⟨⟨Z320,Z1404,(R u112 (R Z2483 u111 111) 112),Z3738⟩,⟨Z615,Z1765,Z2755,Z3906⟩,⟨Z926,(R Z1983 u55 55),(R u127 (R u123 Z3056 123) 127),Z4006⟩,⟨(R Z1176 u95 95),(R Z2193 u59 59),Z3464,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4159,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1248,(R u112 Z2266 112),Z3574⟩,⟨(R u1 Z421 1),Z1481,(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨Z671,(R u98 Z1837 98),(R (R Z2883 u24 24) u55 55),Z3936⟩,⟨(R u82 Z1000 82),(R u112 Z2052 112),(R (R Z3199 u30 30) u61 61),Z4032⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1296 18),(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨Z488,(R u63 Z1566 63),Z2664,Z3842⟩,⟨(R Z749 u16 16),Z1892,(R u123 Z2940 123),Z3960⟩,⟨Z1058,Z2096,(R u63 Z3266 63),Z4055⟩⟩,⟨⟨(R Z296 u66 66),(R Z1366 u59 59),Z2375,Z3704⟩,⟨Z547,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3878⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z3004,(R Z3979 u79 79)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3337,Z4112⟩⟩,⟨⟨Z332,Z1423,(R (R u112 Z2487 112) u128 128),Z3763⟩,⟨Z621,Z1778,Z2779,Z3912⟩,⟨Z938,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),Z4012⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 Z2199 123),Z3489,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
