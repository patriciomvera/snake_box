import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573715 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1396146674501730326) (lf 1941709) (lf 141838208024582)) (node (lf 82209907429036952849072136) (lf 14027399367) (lf 3260675) (lf 82209907429036952849072136)) (node (lf 720662262378037388) (lf 14430150867) (lf 3424633) (lf 720662262378037388)) (node (lf 3020251149) (lf 14832803997) (lf 3020251149) (lf 3020251149))) (node (node (lf 7305658333200028598407) (lf 101717107875993) (lf 1657386792527921200) (lf 7305658333200028598407)) (node (lf 12013723795) (lf 5167996941) (lf 3457327) (lf 12013723795)) (node (lf 123705863938201) (lf 1540279456911474710) (lf 100065759117336) (lf 123705863938201)) (node (lf 35737416622125) (lf 123709890961617) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 13624270987) (lf 12013887643) (lf 16376283314) (lf 13624270987)) (node (lf 47832446984199) (lf 8781650092566125297862) (lf 3522881) (lf 47832446984199)) (node (lf 12081004712) (lf 66526963769431) (lf 2031736) (lf 12081004712)) (node (lf 106114751733905) (lf 1071983720075411622) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 9961593089371192508422) (lf 178126521466952) (lf 136905641238713) (lf 9961593089371192508422)) (node (lf 101715631349911) (lf 114912858284177) (lf 3539297) (lf 101715631349911)) (node (lf 15637749927) (lf 123709622493337) (lf 126457662455886) (lf 15637749927)) (node (lf 1499315) (lf 16040960227) (lf 1499315) (lf 1499315)))) (node (node (node (lf 9799024774) (lf 101167352037526) (lf 15906480301) (lf 9799024774)) (node (lf 7674566190327676371080) (lf 14564335817) (lf 3547567) (lf 7674566190327676371080)) (node (lf 1318945) (lf 1744981) (lf 3219847) (lf 1318945)) (node (lf 15906250925) (lf 15101321423) (lf 15906250925) (lf 15906250925))) (node (node (lf 92919001391241) (lf 136902151184565) (lf 132507057856721) (lf 92919001391241)) (node (lf 14161436819) (lf 13758980237) (lf 3277107) (lf 14161436819)) (node (lf 106113677861009) (lf 122610110881991) (lf 123155503644696) (lf 106113677861009)) (node (lf 62125695688721) (lf 1013431976446263456) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 9887797121271134789642) (lf 11946770586) (lf 2040053) (lf 9887797121271134789642)) (node (lf 100615582834823) (lf 1712209) (lf 3359055) (lf 100615582834823)) (node (lf 127005338443943) (lf 66526963769417) (lf 105565330604086) (lf 127005338443943)) (node (lf 7084346957107568115856) (lf 132506789404873) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 113809185431687) (lf 14228750536) (lf 136905573990584) (lf 113809185431687)) (node (lf 7969822190145161576596) (lf 123709085556881) (lf 3457383) (lf 7969822190145161576596)) (node (lf 12416524425) (lf 136904298930329) (lf 136353804124246) (lf 12416524425)) (node (lf 4094074931) (lf 15906463915) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 11208302727) (lf 66524816023607) (lf 16175194287) (lf 11208302727)) (node (lf 7674638256168252833928) (lf 14564270217) (lf 3211543) (lf 7674638256168252833928)) (node (lf 35736342732817) (lf 16443416787) (lf 100065222246416) (lf 35736342732817)) (node (lf 1360113478899417126) (lf 1585320401323098192) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 900812294115631238) (lf 136902151184537) (lf 1085498367650955440) (lf 900812294115631238)) (node (lf 117108257235091) (lf 14832738445) (lf 3473719) (lf 117108257235091)) (node (lf 864779649611399312) (lf 122609976533143) (lf 1425454) (lf 864779649611399312)) (node (lf 132503030849709) (lf 1892579) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 918828891648401546) (lf 1441187618913452080) (lf 2007221) (lf 918828891648401546)) (node (lf 118209782145159) (lf 62128917192783) (lf 3490135) (lf 118209782145159)) (node (lf 127005875298439) (lf 119311441764505) (lf 131953610063926) (lf 127005875298439)) (node (lf 8855301943827497287824) (lf 136905372803273) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 927820697673220230) (lf 113812943986823) (lf 1999084) (lf 927820697673220230)) (node (lf 10537361555) (lf 132505178546321) (lf 3457393) (lf 10537361555)) (node (lf 1400875) (lf 9150593986187708924056) (lf 131956831289446) (lf 1400875)) (node (lf 12416622771) (lf 130857723248810) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 13355835527) (lf 101717107974297) (lf 16040911055) (lf 13355835527)) (node (lf 10403094675) (lf 13893214411) (lf 3309861) (lf 10403094675)) (node (lf 53328528744465) (lf 16443482325) (lf 126453501706256) (lf 53328528744465)) (node (lf 1071953480082866318) (lf 1585320401054597152) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 9597722763) (lf 9150449853405433594008) (lf 16443400371) (lf 9597722763)) (node (lf 954862087519248530) (lf 1504246261309030414) (lf 3375425) (lf 954862087519248530)) (node (lf 160532187676712) (lf 972895731106496662) (lf 1753174) (lf 160532187676712)) (node (lf 106114751783057) (lf 1071984270166999238) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 25839664226311) (lf 12953518240) (lf 1693419988130267224) (lf 25839664226311)) (node (lf 1253401) (lf 123709085573325) (lf 3440993) (lf 1253401)) (node (lf 1035927981128999046) (lf 136903762043081) (lf 126456722931776) (lf 1035927981128999046)) (node (lf 12282405043) (lf 1117024664621465768) (lf 12282405043) (lf 12282405043))) (node (node (lf 1187857) (lf 127007486173319) (lf 1958111) (lf 1187857)) (node (lf 121506840682651) (lf 8855378520966094717072) (lf 3309941) (lf 121506840682651)) (node (lf 1417387) (lf 123709890928797) (lf 1417387) (lf 1417387)) (node (lf 16443187381) (lf 1941613) (lf 16443187381) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 101717107957911) (lf 1941677) (lf 1138823)) (node (lf 114910844559501) (lf 14564270279) (lf 3285391) (lf 114910844559501)) (node (lf 990879889489084564) (lf 14295916691) (lf 3449251) (lf 990879889489084564)) (node (lf 11879686315) (lf 14832738461) (lf 11879686315) (lf 11879686315))) (node (node (lf 84122371432583) (lf 136901614297257) (lf 1657386792527724592) (lf 84122371432583)) (node (lf 14161207443) (lf 14027432139) (lf 3506479) (lf 14161207443)) (node (lf 106113677893777) (lf 1540279456911376406) (lf 105563317338136) (lf 106113677893777)) (node (lf 35737416622121) (lf 1013431976714764496) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11476885643) (lf 1458346) (lf 15168323762) (lf 11476885643)) (node (lf 10256777027746147745798) (lf 8191291231262545068174) (lf 3547567) (lf 10256777027746147745798)) (node (lf 1368103) (lf 53332287348761) (lf 105564793733166) (lf 1368103)) (node (lf 132504104607913) (lf 1908841) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 96216999387275) (lf 1679561) (lf 136905641107641) (lf 96216999387275)) (node (lf 101715631349909) (lf 123709085573265) (lf 3260771) (lf 101715631349909)) (node (lf 12416589993) (lf 136903762026649) (lf 131955220676686) (lf 12416589993)) (node (lf 12282388627) (lf 16040960171) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 1105927) (lf 100617260679318) (lf 1974511) (lf 1105927)) (node (lf 7674638247921714299016) (lf 15638077641) (lf 3293453) (lf 7674638247921714299016)) (node (lf 18143888220177) (lf 7852433429) (lf 3383707) (lf 18143888220177)) (node (lf 15906218125) (lf 14967038159) (lf 15906218125) (lf 15906218125))) (node (node (lf 110511187435657) (lf 136901614280857) (lf 1085498367919587536) (lf 110511187435657)) (node (lf 7748434236364146507923) (lf 14832771277) (lf 3326259) (lf 7748434236364146507923)) (node (lf 123705863905425) (lf 122610110881943) (lf 136349643374616) (lf 123705863905425)) (node (lf 62126769446929) (lf 1013430876934635680) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 86321394720907) (lf 11946770586) (lf 16712114389) (lf 86321394720907)) (node (lf 118207768879239) (lf 62127843434573) (lf 3490127) (lf 118207768879239)) (node (lf 100616656707719) (lf 66526963769369) (lf 113261912113206) (lf 100616656707719)) (node (lf 8855301943827497320616) (lf 132506789404841) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 113811198713999) (lf 1630279) (lf 136904768684216) (lf 113811198713999)) (node (lf 7969822186296669536392) (lf 132505178579089) (lf 3285391) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 136903761928345) (lf 126458870415456) (lf 15637881001)) (node (lf 7852171315) (lf 16040878251) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 13355786375) (lf 66524279136281) (lf 1958119) (lf 13355786375)) (node (lf 3422724115) (lf 15638012041) (lf 3490073) (lf 3422724115)) (node (lf 53328528777233) (lf 14295916693) (lf 105562780467216) (lf 53328528777233)) (node (lf 1360113478899417102) (lf 12986944727638820388896) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 900812294652502150) (lf 136901614182553) (lf 1085497268139327664) (lf 900812294652502150)) (node (lf 99516339658901) (lf 15906480269) (lf 3506487) (lf 99516339658901)) (node (lf 1008894837687255184) (lf 999917878962176198) (lf 1490998) (lf 1008894837687255184)) (node (lf 106114751783081) (lf 1612345848116297766) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 918828892453707914) (lf 1441187618913452064) (lf 16712114357) (lf 918828892453707914)) (node (lf 819738705199775878) (lf 53331750412305) (lf 3539287) (lf 819738705199775878)) (node (lf 819750800968704134) (lf 123709622509769) (lf 136351656640566) (lf 819750800968704134)) (node (lf 1466419) (lf 136905372803241) (lf 1466419) (lf 1466419))) (node (node (lf 927837190414786698) (lf 127008023060679) (lf 1999068) (lf 927837190414786698)) (node (lf 10537361547) (lf 132506252353681) (lf 3506545) (lf 10537361547)) (node (lf 163830185680906) (lf 1810525) (lf 136355548954736) (lf 163830185680906)) (node (lf 12148170901) (lf 130857723052202) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 11208417415) (lf 136901614297269) (lf 16040911023) (lf 11208417415)) (node (lf 12013707411) (lf 13893197963) (lf 3244331) (lf 12013707411)) (node (lf 53330676293657) (lf 14832803989) (lf 131951059927056) (lf 53330676293657)) (node (lf 1071953480082833550) (lf 123710025212121) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 10403029131) (lf 9150418326558640242840) (lf 15235440819) (lf 10403029131)) (node (lf 1237015) (lf 131405666967751) (lf 3440961) (lf 1237015)) (node (lf 1417385) (lf 999917878962077846) (lf 1835104) (lf 1417385)) (node (lf 106114751766673) (lf 1071984270166999206) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 43433863553039) (lf 12953452704) (lf 1693419988130267192) (lf 43433863553039)) (node (lf 48932092846089) (lf 114912858316945) (lf 3473761) (lf 48932092846089)) (node (lf 2751782921) (lf 119311441666201) (lf 131954281152576) (lf 2751782921)) (node (lf 12148170899) (lf 1080992019110232232) (lf 12148170899) (lf 12148170899))) (node (node (lf 44531361898505) (lf 963883583378350214) (lf 1949918) (lf 44531361898505)) (node (lf 121506572230805) (lf 8855446076609906966672) (lf 3342709) (lf 121506572230805)) (node (lf 11745452171) (lf 15101305037) (lf 11745452171) (lf 11745452171)) (node (lf 16443154581) (lf 1974509) (lf 16443154581) (lf 16443154581))))) (node (node (node (node (lf 1204359) (lf 101167352135846) (lf 16175177933) (lf 1204359)) (node (lf 114910844690577) (lf 15638012103) (lf 3449251) (lf 114910844690577)) (node (lf 990879889489084556) (lf 14430134419) (lf 3539321) (lf 990879889489084556)) (node (lf 11611234445) (lf 1008927826794610844) (lf 11611234445) (lf 11611234445))) (node (node (lf 110511187370119) (lf 136901614297241) (lf 1657386792259289136) (lf 110511187370119)) (node (lf 12013756563) (lf 14832738507) (lf 3522863) (lf 12013756563)) (node (lf 123705863938193) (lf 122610110882003) (lf 113259898847256) (lf 123705863938193)) (node (lf 35737416622097) (lf 1013431976714764448) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624369291) (lf 1458330) (lf 2007157) (lf 13624369291)) (node (lf 100615582834835) (lf 8781587041621250719886) (lf 3178821) (lf 100615582834835)) (node (lf 56628540203047) (lf 66526426882073) (lf 123156980039726) (lf 56628540203047)) (node (lf 132503030800529) (lf 66528037642343) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 113809185431691) (lf 1745097) (lf 136905574121688) (lf 113809185431691)) (node (lf 6789122479188201341064) (lf 132505178595473) (lf 3359079) (lf 6789122479188201341064)) (node (lf 11879653513) (lf 136904298930377) (lf 136353267253326) (lf 11879653513)) (node (lf 1466515) (lf 15906660555) (lf 1466515) (lf 1466515)))) (node (node (node (lf 9597689991) (lf 1515577) (lf 16175194343) (lf 9597689991)) (node (lf 7674638256168252850316) (lf 14027399305) (lf 3244303) (lf 7674638256168252850316)) (node (lf 35736342732825) (lf 14564368595) (lf 1179664) (lf 35736342732825)) (node (lf 1062946280693907596) (lf 123160269340878) (lf 1062946280693907596) (lf 1062946280693907596))) (node (node (lf 110512261177481) (lf 106115288604825) (lf 1085498367919587504) (lf 110512261177481)) (node (lf 86321931657363) (lf 15906513101) (lf 3359031) (lf 86321931657363)) (node (lf 123708011454617) (lf 122609976631495) (lf 1277980) (lf 123708011454617)) (node (lf 106114751783085) (lf 1859683) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 95118293082253) (lf 35738221977629) (lf 16712114357) (lf 95118293082253)) (node (lf 118209782161559) (lf 53331750412361) (lf 3359063) (lf 118209782161559)) (node (lf 127005875314855) (lf 123709622509781) (lf 123157516910646) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 136904835915945) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 113811198697611) (lf 56630687948871) (lf 16443613405) (lf 113811198697611)) (node (lf 7969822190145161576584) (lf 132506252353737) (lf 3375473) (lf 7969822190145161576584)) (node (lf 15637749897) (lf 8265118743802991411352) (lf 131956428636256) (lf 15637749897)) (node (lf 7852204085) (lf 15235375275) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 10134610055) (lf 66524816023577) (lf 1958095) (lf 10134610055)) (node (lf 3422740499) (lf 8560262142083443769480) (lf 3522841) (lf 3422740499)) (node (lf 53330676293661) (lf 14832836821) (lf 113259361976336) (lf 53330676293661)) (node (lf 1360113478899384334) (lf 1585320401323098144) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 2885804043) (lf 7084382990303170461848) (lf 16443531475) (lf 2885804043)) (node (lf 117108525703317) (lf 1695823) (lf 3522871) (lf 117108525703317)) (node (lf 1008911880453030032) (lf 8191327264458147414166) (lf 1572928) (lf 1008911880453030032)) (node (lf 97318524493969) (lf 1612345848116068390) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 1171471) (lf 1441187618644951072) (lf 16443416757) (lf 1171471)) (node (lf 963853893275631750) (lf 62127843434513) (lf 3318163) (lf 963853893275631750)) (node (lf 1035927981531660455) (lf 136904298930391) (lf 113262583201856) (lf 1035927981531660455)) (node (lf 168228769128466) (lf 132506789159081) (lf 168228769128466) (lf 168228769128466))) (node (node (lf 927837190414786694) (lf 118210990497927) (lf 1933532) (lf 927837190414786694)) (node (lf 85772310036618) (lf 8855446076609906966728) (lf 3539313) (lf 85772310036618)) (node (lf 11745468587) (lf 6510321693) (lf 11745468587) (lf 11745468587)) (node (lf 16443154611) (lf 129757540335786) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 13355901063) (lf 106115288719529) (lf 16040714415) (lf 13355901063)) (node (lf 14161191059) (lf 113263389532298) (lf 3359023) (lf 14161191059)) (node (lf 53330676293649) (lf 1761367) (lf 136349106503696) (lf 53330676293649)) (node (lf 1071952929991475342) (lf 123710025212113) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 10403045515) (lf 9150449853405433495704) (lf 16376414418) (lf 10403045515)) (node (lf 47832447000599) (lf 122609573945487) (lf 3473729) (lf 47832447000599)) (node (lf 1482921) (lf 999917328870719638) (lf 1884262) (lf 1482921)) (node (lf 132504104607917) (lf 1044962122311188646) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 43433863536651) (lf 106115221553312) (lf 1693419988130136120) (lf 43433863536651)) (node (lf 84628054252200188107210772) (lf 123709085573321) (lf 3490145) (lf 84628054252200188107210772)) (node (lf 11879653543) (lf 136903762043033) (lf 136352327729216) (lf 11879653543)) (node (lf 1482931) (lf 1117020816129196200) (lf 1482931) (lf 1482931))) (node (node (lf 44533509398537) (lf 1035941177416278150) (lf 3162371) (lf 44533509398537)) (node (lf 121506572230797) (lf 8855446076609906933904) (lf 3252619) (lf 121506572230797)) (node (lf 1433771) (lf 123709890863261) (lf 1433771) (lf 1433771)) (node (lf 1396146674501828646) (lf 16175177933) (lf 1396146674501828646) (lf 1396146674501828646))))) (node (node (node (node (lf 1204363) (lf 101167352135830) (lf 16175177901) (lf 1204363)) (node (lf 6493974569610265067656) (lf 13490512009) (lf 3482023) (lf 6493974569610265067656)) (node (lf 990879889489035404) (lf 117661972979858) (lf 3187075) (lf 990879889489035404)) (node (lf 15906218155) (lf 15101321431) (lf 15906218155) (lf 15906218155))) (node (node (lf 110512261111943) (lf 106115288703129) (lf 132507191877809) (lf 110512261111943)) (node (lf 14161240211) (lf 15906480331) (lf 3195187) (lf 14161240211)) (node (lf 123708011454621) (lf 119311441748119) (lf 117657945423896) (lf 123708011454621)) (node (lf 62126769446959) (lf 1013431976714698912) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13624500363) (lf 1392794) (lf 204517015191604) (lf 13624500363)) (node (lf 118207768879251) (lf 8781650092566125297806) (lf 3293509) (lf 118207768879251)) (node (lf 100617059377319) (lf 66526963769429) (lf 131953073193006) (lf 100617059377319)) (node (lf 132504104607889) (lf 66527500755017) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 96216999387271) (lf 1745101) (lf 136905574121656) (lf 96216999387271)) (node (lf 7969714099905612644488) (lf 132506252353741) (lf 3424615) (lf 7969714099905612644488)) (node (lf 15637815465) (lf 123709622395033) (lf 123159664394326) (lf 15637815465)) (node (lf 1482805) (lf 15906660523) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10134560903) (lf 35737953558553) (lf 16175194319) (lf 10134560903)) (node (lf 7674638256168252850312) (lf 15638143177) (lf 3522833) (lf 7674638256168252850312)) (node (lf 53328528777241) (lf 14832804051) (lf 95667175669776) (lf 53328528777241)) (node (lf 1433647) (lf 1843297) (lf 1433647) (lf 1433647))) (node (node (lf 110512261243017) (lf 136902151184553) (lf 1085498367919390896) (lf 110512261243017)) (node (lf 99516071190675) (lf 15906611405) (lf 3424567) (lf 99516071190675)) (node (lf 123708011454609) (lf 122609976631447) (lf 131951865233436) (lf 123708011454609)) (node (lf 97318524526737) (lf 2900067) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 112710479126669) (lf 1581121) (lf 2007253) (lf 112710479126669)) (node (lf 118209782145171) (lf 62127843434569) (lf 3473751) (lf 118209782145171)) (node (lf 100617059360903) (lf 136903762043093) (lf 126456051843126) (lf 100617059360903)) (node (lf 8855301943827497320592) (lf 128108608430249) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 113811198697607) (lf 127007486189767) (lf 16376496348) (lf 113811198697607)) (node (lf 7969822190145161560200) (lf 123709085524113) (lf 3441009) (lf 7969822190145161560200)) (node (lf 8560118009301034123400) (lf 9150562459341049888920) (lf 136354475212896) (lf 8560118009301034123400)) (node (lf 7852236853) (lf 130857723248842) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 11208351879) (lf 106115288719541) (lf 1958063) (lf 11208351879)) (node (lf 10134659219) (lf 1663051) (lf 3260709) (lf 10134659219)) (node (lf 35736342700049) (lf 16443449557) (lf 123154966773776) (lf 35736342700049)) (node (lf 1071953480082866342) (lf 1585320401323032608) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 5033517067) (lf 9150449853405433594024) (lf 16443531443) (lf 5033517067)) (node (lf 954862087250813074) (lf 1504246261309063182) (lf 3350935) (lf 954862087250813074)) (node (lf 434221) (lf 999917878962176150) (lf 1687630) (lf 434221)) (node (lf 132503030849705) (lf 131407143526567) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 25839664226315) (lf 12953518256) (lf 2039929) (lf 25839664226315)) (node (lf 963870385950048390) (lf 62128917192721) (lf 3375457) (lf 963870385950048390)) (node (lf 1035923583082487942) (lf 123709622509721) (lf 123158187999296) (lf 1035923583082487942)) (node (lf 12282405043) (lf 136904835670185) (lf 12282405043) (lf 12282405043))) (node (node (lf 927837190347636870) (lf 127007083520135) (lf 16376496348) (lf 927837190347636870)) (node (lf 1286173) (lf 8265082710607389065360) (lf 3277173) (lf 1286173)) (node (lf 11611234443) (lf 15101305045) (lf 11611234443) (lf 11611234443)) (node (lf 12416622741) (lf 130857051963562) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 13356032135) (lf 136902151184567) (lf 1657386792527921232) (lf 13356032135)) (node (lf 10403111059) (lf 1679437) (lf 3440943) (lf 10403111059)) (node (lf 106113677893785) (lf 1540279456911474758) (lf 1245208) (lf 106113677893785)) (node (lf 1450033) (lf 123710025212065) (lf 1450033) (lf 1450033))) (node (node (lf 11476787339) (lf 9150449853405299277976) (lf 16376414386) (lf 11476787339)) (node (lf 47832446984211) (lf 122609439694991) (lf 3506497) (lf 47832446984211)) (node (lf 1482925) (lf 1777753) (lf 1966192) (lf 1482925)) (node (lf 132503030833297) (lf 1071984270166769830) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 43433863536647) (lf 106115221553312) (lf 1693419987324829752) (lf 43433863536647)) (node (lf 84628054252200188107210760) (lf 132505178595529) (lf 3514795) (lf 84628054252200188107210760)) (node (lf 12416524455) (lf 136904298930389) (lf 123159127523406) (lf 12416524455)) (node (lf 12282388627) (lf 1117024664621220008) (lf 12282388627) (lf 12282388627))) (node (node (lf 82209907429036952849072140) (lf 1035945575462789254) (lf 3227907) (lf 82209907429036952849072140)) (node (lf 121506572181645) (lf 1728595) (lf 3375481) (lf 121506572181645)) (node (lf 1400971) (lf 15101304989) (lf 1400971) (lf 1400971)) (node (lf 1396146674501828630) (lf 16175177901) (lf 1396146674501828630) (lf 1396146674501828630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150e0d481ab0a85 0x150c28781a70a25 0x150e14482688a1f 0x15ba272c50b09c9) (w 0x13022bac56b078a 0xd2c28f44c18912 0x14022bcc5410aef 0x15f625d857b8a06)) (q (w 0x15fe280850309dd 0x9a22c0c3b10771 0x142c24e458386b6 0x140428184d8893b) (w 0x11742c2c3990a03 0x16261e284588b0f 0x13fa2c5c50b09fd 0xb5c28644e589ca))) (q (q (w 0x135424c458d8a7e 0x163e1308139098e 0x81a274c48709d1 0x162c256459182be) (w 0x164e28584ec8b17 0xb6e16d82e104d1 0x672170c50108b9 0x5140c8459582fa)) (q (w 0x16660d382548b2f 0x222cdc0cb0675 0x8440fe459d83ca 0x16860c384708b3f) (w 0x11aa2d1c3fb0855 0x112422045a586ba 0x16a611381408b4f 0x12fc2d5c4df09b9)))) (q (q (q (w 0x16be17683a88b5b 0x132e25184df0995 0x22242c485095d 0xb7413444af81e6) (w 0xe941d4837b06ee 0xdec16c83a68b63 0x16c41b3836104d2 0xddc13445b18712)) (q (w 0x62412d45b386f6 0x8b42d445b588ea 0xd461a885828b6f 0x9a2250c4870941) (w 0x142c256458385b2 0x13322dcc4b9095b 0x16ee27f84cd8a16 0x16f6212848909e9))) (q (q (w 0x96a244c4890949 0x5840a045bf835a 0x155c108856e8b83 0x6cc0a045c38a9a) (w 0x171e0d681408b8b 0x125c0ea84830951 0x125e01e819c8907 0x171a2e4c44908d1)) (q (w 0x60c12145c78366 0x11342e045cb84ae 0x90a2e0c46908d6 0x65a2e6c2450086) (w 0x5f41f945cf82fa 0x174e02180088ba3 0x135c285c50b0991 0x112423245d58572))))) (q (q (q (q (w 0x17660de825a8baf 0x91a2edc12d04b1 0x125e23c817b092e 0x26418d80fb0171) (w 0x3ee0f980b88133 0x10bc216828b07b9 0xa24147843083e7 0x177e24384f08bbb)) (q (w 0x8e611e813d0471 0x8f609d813f0475 0x8da2f0c1a504a9 0x7222f1c13b027e) (w 0x19400441c982c6 0x90a2f3c0690bcb 0xa522f4c17103a6 0x7c412245eb82d6))) (q (q (w 0x17be0c181408bdb 0x11f22f8c1630281 0x162c22f447d8a0e 0x84429545078402) (w 0x84c22e420f841e 0x10c02283f68b17 0x10bc14582f68be7 0x1041fb45f5885a)) (q (w 0x164c2644041807e 0x121e24384bc8993 0x13c22c9c3190709 0x13c612a8487890e) (w 0x14d22fbc44508e5 0xdcc2fb45f98422 0x17f60ae81988bf7 0x10aa2ffc3f908e9)))) (q (q (q (w 0x111422e43c98792 0x151c0d2851a8c03 0x15722a3c18f034e 0x140c27346038426) (w 0x140e18a826889cf 0x10ac217816707b9 0xd341a982688c0b 0x18261b282688c0f)) (q (w 0x73a305c13b047d 0xf6a0e7c1d10276 0x746232846902d6 0x160a306c16708d5) (w 0x16f4252458385ba 0x81c0af8156894b 0xcca2dec20b02af 0x131215dc3a90576))) (q (q (w 0x11f6130800108fa 0x96c12c81630475 0x183e1768268898b 0x82a1d6c3ad087d) (w 0xaac1d2461183c2 0x78412546138752 0xe9c14483a48c2b 0x186618b846e8c2f)) (q (w 0xe62016c02d04d1 0x137c279461b85ae 0x166e1a8859a89e7 0x18761eb835908c9) (w 0x187e232816b08d1 0xcf619e8283066d 0x4e22dcc5b904a9 0x22a241c1eb0906)))))) (q (q (q (q (q (w 0x22158c2ab0562 0x110a067c0cf01a2 0xba41d3462183c2 0x49417c4623825e) (w 0x99c13283a3074a 0x189e08f82588c4b 0x18a61b3836104d1 0x183a1afc35f0c11)) (q (w 0x7d4121460985ce 0xd2c2c2845e8c1f 0x340194585878a 0x672006c091011a) (w 0x23620e80338bfa 0x50226ec4f309b9 0x70412e44f3845e 0x18ae13e83388bfb))) (q (q (w 0x18b60a582210411 0x1672268c4df09a1 0x130c25a462f82fe 0xccc00e8336896b) (w 0xb1c00c82c0866f 0x18ce0b5825c8c63 0xcde19b827d0665 0x9fe160863104fd)) (q (w 0x111a160c2d10845 0x105413f41ed83da 0x18c618881d084ff 0x9ea31ac2230281) (w 0x18de1dc83bb003e 0xf6a31cc44908dd 0x131c130463b82c2 0x131e205860484c3)))) (q (q (q (w 0xfc41f780470539 0x113c1bb846e808f 0x18fe16484248c7b 0x19061d383150751) (w 0x812321c5b308dd 0x11a2322c2070036 0x26c07d4647843e 0x18b6064862c81f7)) (q (w 0x2312c3790c49 0x1204000447f88fe 0x4e624c81388003 0x123a240c4df0925) (w 0x130c24a448f8986 0x125628484a68927 0x138a23fc4fd08fd 0x13ac000449989d6))) (q (q (w 0x122e26a848a8003 0x12aa130c4d504c1 0x6413e44a7896e 0x1405185bc8957) (w 0x130e0e18140896f 0x135622e85bb0641 0x1812261c1bd0985 0xc4422144df880a)) (q (w 0x103423d44e3887e 0x13f6051830689d7 0xe9a284c0a9060d 0x16ee1be82e9024a) (w 0x15f612a857d08bd 0x10bc215819f0786 0xeb60e983ac8c0b 0x1352324c1e10489))))) (q (q (q (q (w 0x8a427944d5817a 0x414041825a89e7 0x135610984d48c97 0x11ea326c3fb008d) (w 0x121c212464f882a 0x2a425b465184aa 0x12de15283ee8153 0x9a2329c4510281)) (q (w 0x186232ac3810706 0x6fc0a04619862a 0x71c12d4657838a 0xa14140842a8cb3) (w 0x10bc145842c8cb7 0x160620985808cbb 0x104c32fc3b107dd 0x7b60f6845e8cc3))) (q (q (w 0x198e22783010879 0x10fa0f6c1ed08b1 0x102c2d1466588a2 0xa5e14b82b68b47) (w 0x199e1e082850775 0xec432f82a5008d 0x19a613a82688cbf 0x168a32dc65b0665)) (q (w 0x196c144c289051e 0x11c232dc40b07f6 0x3cc1234435886a 0x11a336c17f0cd7) (w 0x18241d34435886a 0x19c60bc82468cdf 0x812339c2890b5d 0x25c05c467583c2)))) (q (q (q (w 0xcea33bc0ed01de 0x104c23d467984ea 0xd641a782688cf7 0xdac1b1826886b3) (w 0x19fe205847a8cfb 0x150e18a82ab0a85 0x9a2340c3fd0855 0x100c23a46838802)) (q (w 0x1a1e22984728d0b 0x11aa344c1df0415 0x58c235468b8446 0xfec20583d3085a) (w 0x1a3e30485a28d1b 0x1a020ebc1d70281 0x187c0a046818c12 0x11340ee84408d23))) (q (q (w 0x1a4e2248470889b 0x10fa34ac40708e1 0xf6a284c43d0a12 0x100c23843db82ce) (w 0x1a6626e84228d2f 0xe12280c5010729 0x6ec2db469b84ca 0x9fa34ec25904b6)) (q (w 0x9a213fc2630532 0x1a7e1fd82890c32 0x13e2350c44f08e5 0x13741cc426184c2) (w 0x7bc22d44f9883e 0x1a8e26e842483df 0x912352c2d70c36 0xd942d946a78b3a))))))) (q (q (q (q (q (q (w 0x11ba1b2c3a9074e 0x1144239446f8802 0x1aae22884708d53 0x186a356c40709e5) (w 0x50230dc2d70d32 0xfd234cc1c10376 0x170c22d46af886e 0x6c05180088b87)) (q (w 0x1ace10a85528d63 0xfda125c17d0495 0xde413446b58762 0xc3421e46b786fa) (w 0x1ae61d88317862e 0x23604681590339 0x13f235dc1490775 0x774121430d861a))) (q (q (w 0xfc4153829c8d7b 0x9840f646bf87ee 0x704116825c83db 0x1b06113825884c3) (w 0x15f2361c1bb04b5 0xed22bec1a7078a 0x321dac45f09ca 0x36048816d0526)) (q (w 0x90a272c149032d 0x11ea362c247014a 0x44c29646c7881e 0xf0c0a185068227) (w 0x64a364c3b90782 0x12940ca46cb8912 0xf040b08152894b 0xabc1c241538772)))) (q (q (q (w 0x1b3623984710773 0xcea367c1bd04ad 0x7f2368c28f050a 0x11c2369c4b9095a) (w 0x91c12283e30872 0x1b5e0a2856a8dab 0xde61d483790b05 0x10aa36cc40908e9)) (q (w 0x11c236dc40f07a2 0xd6428446dd8802 0xc5e18b84490dba 0x7c436ec6970281) (w 0x10fc18b84690c3e 0xa9c1fb43178892 0x16c28642a787e2 0xae2370c5370dbf))) (q (q (w 0xb5421246e384da 0x14ec16884f88dcb 0x1b5e36b854c89f3 0x108416881a70aa9) (w 0x45429646e7883e 0xdcc23a46e98a6a 0x1b1400446eb87f2 0x6640cb8017007a)) (q (w 0x1bbe0ba86ed848e 0x1172378c411032d 0xec41e045018a02 0x58c0af81968de7) (w 0x1bde18783068deb 0xfc237cc02501cd 0x7c412146fb8806 0xb4c16b85628dfb))))) (q (q (q (q (w 0x46416b85848dff 0x1c0e1fd842c8e03 0x502382c4170d7d 0x1c2610e8707842e) (w 0x1652382c17d0e09 0x5f41fb4595882e 0x1c3637a81408e17 0x97237ac17d0de9)) (q (w 0xe1c23d470f845e 0x19c03180088e23 0x1b4e369825080c7 0x16c0c9817107e5) (w 0xbbc13447138a62 0x10a417a42e985d2 0x66a214c2ad0516 0x11e438ac0150036))) (q (q (w 0x1c660c381408e2f 0x195415585b30709 0x105c377471b8632 0xa3c31d471d8312) (w 0xbf231dc46708d2 0x91217dc2fb04c6 0xbf60fa860f0086 0x108238fc2d1072d)) (q (w 0x1c860d38421878a 0xf22391c3fb08e9 0x1c6c23a43c9881a 0xa5c389471b88e2) (w 0x138426b84890a16 0x14d4370811d072e 0x6c40de84270a62 0xbb429d82c9033e)))) (q (q (q (w 0xbc428682df0a6e 0xa5e205865c8363 0x101c23a83730362 0xf720d8c4070e36) (w 0xbb62178433081a 0x10361fd845308e1 0xf4c34685430b45 0x168e1178256884f)) (q (w 0x11ca304c6090745 0x504213868d8892 0xfec238440d881a 0x1c4e1788268884f) (w 0x1c9614782830b01 0x1c9e14c84010cc1 0xeea394c3b1062d 0x18bc1fb43bb879a))) (q (q (w 0x104c18180090536 0x10f2181c3b109c6 0x1c9c1348303089e 0x9be1d8827904de) (w 0x9bc209865f08e9 0x132c0ca430387d2 0xa740228246879b 0x104c18182a704de)) (q (w 0xec433143038762 0xc0c0bf83f687d3 0x1a0a265c3b10826 0xfa6181866107d2) (w 0x107c16782cb03d9 0x133c26685df09fe 0x3ac28f8345063e 0x10f40b582ff0626)))))) (q (q (q (q (q (w 0xfec227853f07be 0x7434183090d72 0x18dc13d83c30026 0xec420983e90a72) (w 0x1504137853704d6 0x7b6181866107f2 0x3ac28f834509a9 0x110c17f86b1013a)) (q (w 0x57c0a6853303ca 0x19840c384510282 0x11141d8841307ee 0x14e426580090a12) (w 0x9cc13b82870cce 0xc0c0f682650506 0x1ca41d884130a82 0x5360ec8664813b))) (q (q (w 0x7b622881dd087d 0xec40f6426f8282 0x9ee0d8842e84ef 0x58413b81790281) (w 0x16041d884130782 0x100c1374277813a 0x2742c083c102c2 0x104c1d8827707e2)) (q (w 0xb0c23c82c4813b 0xd04235854084df 0x103c2184277867e 0xd041a285288507) (w 0x14ac1a1856e850f 0xd2c2934287850e 0xa1e14385690ace 0xcda161c41b08f5)))) (q (q (q (w 0x11ea142c333050a 0xfc0cb42c58716 0xb2e20b847a807f 0x16ba01fc03f0335) (w 0x14f2167c2630c52 0x47429d4303813a 0x5f4307411d8a1a 0xe9c1a685828613)) (q (w 0xc7e30383a88627 0x3ba1a6c0b301dd 0xf061ee828f0526 0xf7e131826706d9) (w 0x1742186c3270619 0x47429a4327882e 0x107e08f86c087d3 0x1b6a130c12904c1))) (q (q (w 0x106c27244cb85be 0x13562058702899f 0x23215dc38b0575 0x102c340408d883a) (w 0x1cc0018074883b 0x1d6091864a80e7 0x95a272c4130cbd 0x4bc2864527847a)) (q (w 0x14ae16882d50a76 0x159e28b82d50abd 0x3d213dc40704f5 0x27c0694569813e) (w 0x18de15980528ba3 0x81a325c09f0489 0x8740a040cd819a 0x198620384748cbf))))) (q (q (q (q (w 0x95a0c3c1870485 0x11407a46658366 0x116a340c6c5048e 0x171c37646b1878a) (w 0x105c37645c783ba 0x29c22146b982fa 0x1b6e033819c8d83 0x1c0e0dd81c103ad)) (q (w 0x1912393c1e10485 0x75c103464583c2 0x10fa395c01b0296 0xe5429d472d83f2) (w 0x1cc60bc87268e5f 0x81a138c27104dd 0x6a42864733813e 0x1cde13685368e6b))) (q (q (w 0x84c1a280bd0a0d 0x1bf637e870c8e73 0x1b1231ac21b0c69 0x5142a5470d82ea) (w 0x6f4206473b8ac2 0x1124233473d84ae 0x1ab6356873c8e7f 0x10ca279c4f30e79)) (q (w 0x1cf423884610362 0x6c635684f3037a 0x41c081803b00a1 0xa0e172828288c3) (w 0x13c60d384f10e41 0x167c1d984450759 0x15ec24284e708b6 0x139e0ba85f0875b)))) (q (q (q (w 0x22279c1790df5 0x81c00d82fd0c96 0x8160fa81f9040a 0x156a253c4a709f5) (w 0x72a27dc5470a1e 0x78422041cb82c6 0x151e09f860a8a1f 0x6be0d781b50281)) (q (w 0x502305c0f10011 0x1ab610c82218442 0xeea37dc36908d1 0x52620b83b10292) (w 0xeee22184e3060d 0x18a2390c15d02b1 0xd8417442d985b2 0x176a39ec3a5074e))) (q (q (w 0x71c1414741844e 0xd261a483908e87 0x111a3a2c22904b1 0xebc1a3849909ee) (w 0x7bc1d9845b08be 0x12c425684e909fe 0x102c21741ef83fa 0x16cc1d241fd87f6)) (q (w 0x60c0c483f2875f 0xbae17587128767 0x13f224cc1f908e1 0x11442208207061e) (w 0x197438d44e983b2 0x31400444f7885e 0x1cfc14783da818b 0xa3c32a43db8b92)))))))) (q (q (q (q (q (q (q (w 0x13f62e4873f0d1a 0x1821e4c2f10791 0x9a2030c47f091a 0x4ac39e448d87aa) (w 0x1c4e36181408cbb 0x91a335c17b0cd5 0x1914004473d8306 0x1b6e0be86da8e8f)) (q (w 0x1c9a21dc43b062d 0xb4428d47498086 0x95a28dc6ff0a2a 0x3e412246ff8e7a) (w 0xc54147836c8e97 0x1482233c46908ce 0x148a290c20f0d66 0x147a107c20f0c06))) (q (q (w 0x8ac2344603817a 0x166429f46b388a6 0x1722260c4e10982 0x1124366474d8466) (w 0x14223a8c3630e9f 0x195434647538892 0x1acc3a681408eab 0xdae1b587548d67)) (q (w 0x22348c4490d21 0x1a041f9474d8b9a 0x1d5623c81790806 0x16ac22e85fb0729) (w 0x17ee25d84bf0af6 0x11c23abc2190281 0x1ab41034205840a 0x1d6406480c48eb3)))) (q (q (q (w 0x187c200867c8193 0x1d6e22481dd0282 0x1c7a160c1a70581 0x1c7a160c2c109ba) (w 0xfda26ec2d10d46 0xfde1218681086e 0x3d2351c1a709b9 0x16b42cc475d807a)) (q (w 0x75c3ac471f8e3e 0x5141e686e28ebf 0x1d463a885c8879b 0x3d23b0c177048d) (w 0x1b623b1c003000a 0x17ec12a47658706 0x1d660f087588bf7 0x3323b3c4030d25))) (q (q (w 0xa0a0ecc21903b2 0xfca10cc1c507aa 0x1d940bc8403053a 0x1afa141c38b08f2) (w 0x1d6c12146bf88f2 0x1a4c18b840307ce 0x14fc32b84d48eb7 0x1b4c0f783c3078a)) (q (w 0x14f410881d303ba 0x180423841ef813a 0xeec24f83e70af6 0x9140b880f10322) (w 0x14f40a281ef0486 0x84429c8341013a 0x17ec08a811d0a5a 0x1d6c2a083410422))))) (q (q (q (q (w 0x17ee29985310a72 0x1cc40f0817f0191 0x1cc43ac46018e4e 0x17ee30085fa8da7) (w 0x167a166c2cd0691 0x127425681910bd2 0x75424a84908693 0x80404a81e90186)) (q (w 0x127c00584850b3e 0x5c407881910012 0x7bc3368243048a 0x94408a811d0a5a) (w 0x5141a484b904aa 0x1504108809d0a7a 0xc7406c85330eb6 0x2e29885fb0c02))) (q (q (w 0x7f41fd82f10e35 0x69c0cf853f0a1a 0x2e298800b034a 0x30e108834108bd) (w 0x7f41fd828b0e35 0xf1418140d989aa 0x152c1088564822b 0x90c21b8470823b)) (q (w 0x2e005853a8323 0x6420f4c47909e5 0x14d20f7c3ed07ca 0x59c2f7400b8016) (w 0x946261825a83fb 0x65418ec7350a7d 0x107c12843498912 0x1144274847284a3)))) (q (q (q (w 0x4f409f81cc88bf 0x44e089850c8923 0x196224ac2d10a7d 0x47c12d44e98252) (w 0x1a0435a81f28bd3 0x11e40a0817907fe 0x95c118822d044e 0x13841ca43ff8bd2)) (q (w 0xc4075833f0d96 0xe1407a82630c96 0x4240b882450ec6 0xbf422a81fb03ea) (w 0x5041b9853b0c1e 0xfec23a847104b2 0x70c0de86e1033e 0x14c431384e907fe))) (q (q (w 0xffc0de85b70016 0x1a041d940318016 0x95c09481cd02f2 0x2c23c862704b2) (w 0x7bc35f41f58062 0x17a42db81790766 0x2c0fa84790cda 0x7ec3aa85a883f7)) (q (w 0x13720fac00b03ea 0x14b42a08375022a 0x169429d85370a7e 0x9640848627071a) (w 0x95c0b38257033e 0x2c01881f5045a 0x15041a086a48063 0xc7429f850d0a72)))))) (q (q (q (q (q (w 0x11c414c859283eb 0x7340c483b308ea 0x11e412c82570252 0x94608f825083f7) (w 0xfec3aa865308e1 0x7a2128c00b04a2 0x17a42db83b303de 0x7ea0f4c4790c4e)) (q (w 0x9440f487550b6e 0x1d420f4c00b0062 0x4540fa41ef8c4e 0x7d61c5853f0a82) (w 0x95c0e181ef0226 0x98411686270a62 0x14ec018800b03d2 0x9142e680f48017))) (q (q (w 0x7a623384728063 0x46c28f41ef88a6 0x7a622481e88237 0x7ee0dd81c10e0d) (w 0x946091825b04b2 0xe3c1c5821f03d1 0x95c22f84c283d3 0x130c13d814084c3)) (q (w 0x7d41308217043a 0x7a41c5847904a2 0x7a61c7818f0016 0x85c0fac7310281) (w 0x42412d825902c6 0x15a410341e983d2 0x4cc38182450b9a 0x1cc4384825704b2)))) (q (q (q (w 0xe3c0f4818f0016 0x147c087852c83d3 0x95c0e38132821f 0x7a429a425184b2) (w 0x14941a5856483d3 0x11c41a783b884c3 0x504229864708e6 0x95c09981bb0382)) (q (w 0x7d213dc21f04b2 0x81214cc217043a 0x136c2ef842307f2 0x2c28f834b0732) (w 0x9ec0f742fd871e 0x7040a082fd0a82 0x4cc0cf852b0376 0x94412c82570a7e))) (q (q (w 0x14dc14c838f0016 0x63c005810f031e 0x48c36141ef871e 0x101c0de85f484a3) (w 0x9ee23c876504a2 0x62437f80f908e9 0xbf612b82590282 0x14fc28d85850605)) (q (w 0x5042a0825104f6 0x83410b821f043a 0x63c005851f03de 0xf14352421f871e) (w 0x150429e834b04f7 0xcac198846b077e 0x59c1c6820908f2 0x130c29f82fd02ba))))) (q (q (q (q (w 0x67c1c7800b0a3e 0x964091850d04ae 0x124245813885fb 0xdc0c0815b0542) (w 0x64c040807f056e 0x1224247850b032a 0xd2c1cc84e109ae 0x79c24881b10a82)) (q (w 0x1b8428682d305fa 0x96412b8123033e 0x147c0f780f7043e 0x14dc1c7818f0016) (w 0x96c0fd850c806f 0xdc084811904b2 0xe3c0c7800b0a3e 0x147a01bc1e90a6a))) (q (q (w 0x1c3a024c5390686 0x147a03fc1c10246 0x184207bc50d0232 0x112431d4119802a) (w 0x2a410e87468273 0xfac0a686210282 0x78412280430e62 0x5740eb40a98e4e)) (q (w 0x53612b82070412 0x14da0adc10904b1 0x27c2e941818c9e 0x19141228243040e) (w 0x7320f3c29903c2 0x62c31b41e98312 0x7ee0c784fa83df 0x192a104c0f30ec1)))) (q (q (q (w 0x8b42ed40a18142 0x87e20b86fc843b 0x1b6a104c2090505 0x85c12c4283882e) (w 0x53632f814c842f 0xa6621284c90dc5 0x14f2150c3450a3d 0xb4e36382b78e6e)) (q (w 0xbf61d4864106dd 0xdd612386c5095d 0x19ba1dcc6290751 0x16221b0c3a506c2) (w 0x173a1dfc4210afe 0x14ea1ffc147082e 0x105c1f844538226 0x116c06d845887e3))) (q (q (w 0x13bc247857b0102 0xf1416a86e509ea 0xb2c054847a8103 0x143404085368153) (w 0x14fc2a0853d0a3e 0x1114040c6e1063a 0x14b4085850c81b7 0x9ec286410b8a3e)) (q (w 0xefa13dc5410a76 0xa842a043bf87f2 0x11560d9825c8543 0x15f2054c67b0151) (w 0x46c29a4459842a 0x122e0f085bc88bf 0x14d20abc1570d11 0x85428f448f8152))))))) (q (q (q (q (q (q (w 0x14c429e84918afa 0x2a422f8577091e 0x12be3a48648891f 0x123c25780c50915) (w 0x105416340c58a7e 0x1102032c0650536 0xb2c062429b8602 0xa0413e40c58a82)) (q (w 0x55e0ef8156858f 0x9a20efc67f0189 0xb414a430189be 0x4d4230402d87aa) (w 0x118605286c0826b 0x11cc23a8445077d 0x123e248853e877f 0x6760cd84e70339))) (q (q (w 0x190a248c01f0675 0x1a2a257c2630802 0x113c14d44c987ae 0x136e18284428537) (w 0xab423a41e383c6 0x14e226ec607055b 0xabc1f744df8c06 0x3842e444e7854a)) (q (w 0x15c40a2859e81c3 0x9d419a44e98aa2 0x13ee35b83a4866b 0x2e2046c17b0119) (w 0x15de07380ed03ee 0xcea2bfc20f0a91 0x147a2c4c019002a 0x3dc29d4117822e)))) (q (q (q (w 0x164e20f84c281ef 0x169615582af098d 0x3322d4c7450281 0x183438745bd844a) (w 0x105c29845cf845e 0x115611684548bd3 0x47c20f85bf0282 0x17ee17783a88beb)) (q (w 0xbbe177812b0751 0x14ea2cdc2750b35 0xfec14b46018dd2 0xabc3318384852f) (w 0xc02301c4e50762 0x98c34d43018816 0x125624a85368c1b 0x1942307c0d10cf1))) (q (q (w 0x18de2ab856d0ace 0x121e2cc84870dcd 0x54a31dc45f0a75 0x9cc333833b0036) (w 0x17ea0a9c4130762 0x196c13445fb825e 0x10d61fd840b086a 0x11c40e181bd0ca5)) (q (w 0x6f632a83fb052e 0x1692320c3530b65 0x9522d2c60d0c06 0x196407b46438a42) (w 0x147c086852c8c8f 0x1244245410d8a6a 0x18cc21944918c22 0x51428842ed85da))))) (q (q (q (q (w 0x19ac35344338a32 0x54406886108c67 0x1924021860a8c97 0x182c31940438e4e) (w 0x10a319c66b0c17 0x67c376464b8c96 0xabc15283268ca7 0xeb610883ac8cb7)) (q (w 0x197e1878315066d 0x143a333c6e10325 0x13ba18cc30f0632 0xf140d38425075a) (w 0x54e3928152884b 0x11f2335c03f0b39 0x17c02e8095068e 0x167c10083c7072a))) (q (q (w 0x12b41d685ab032a 0x12e425d84bf093a 0x176108814504aa 0x9a202fc3470b1d) (w 0xe1c1bd82c302a6 0xb0e1d886030cc6 0xddc1bd83870869 0xf1e1d684ba868f)) (q (w 0xf142a5873b0b32 0x18fc1d4447d8ac2 0x11f41d6810909de 0x19041e281a70e76) (w 0x4742a585630ac2 0x13be1c385550aca 0x14f40a283c50759 0x150410885990976)))) (q (q (q (w 0xe1c16585310a7e 0x12922a5c2c3068e 0x144c0fd82d500b6 0x152c29a45138ab6) (w 0x444286454b8a66 0xea417481118a5a 0x4241bb83870c82 0x15240a285128a5b)) (q (w 0x19041e283a905d2 0x14b42ac855d0ab6 0x14c4277854b0212 0xb2c161834706ee) (w 0x11f42b14347870e 0x17a08ec565023a 0x94c1ca82cd049a 0xac202fc4bb09b2))) (q (q (w 0xcec13e80130b12 0xcfc241845c849b 0x80405d8095049a 0x17c2bd848509d2) (w 0x67c0fd81a30342 0x15b4108814500ba 0xdcc2b9852f0ae2 0xeb202ec11d053e)) (q (w 0x15ac2ba84bb028a 0x17e108871f0b32 0x18341b9805d0a82 0xf14351405d823a) (w 0x154c2a6854f0aa2 0x14c42d2811d00ba 0xdcc32f82cb070a 0x1761a3860d0586)))))) (q (q (q (q (q (w 0x4761fd871b098d 0x194c12a41a18c1a 0x165425583388347 0x167c0ff81430176) (w 0x8440d184b9095a 0xc540e9854102fa 0x196c1c2830f0536 0x15ba0a1c4790c1a)) (q (w 0x83c29f805f0e3e 0xdcc0a185310016 0x17429b81a10a66 0xd1c30083470586) (w 0x17c29f405d8a6a 0x14fc0a2842480bf 0x54c29d853d092a 0x14cc21a82cb0a62))) (q (q (w 0xe041c186550a82 0x50e29a805d06fe 0x1cba08dc11b0a75 0x190c25f81538b56) (w 0xfa414a833f06b6 0x6d40b3816505f6 0xfec0cf81dd0282 0xc9c376824304ea)) (q (w 0x5020d0c17d0c66 0xec42c081ed079e 0x127433341a384e6 0x190c0a084b9038a) (w 0xfcc0cf845102e2 0x11e41fd829708e2 0x17e02f8540841f 0x17c2a6871f0aa1)))) (q (q (q (w 0x46c2908537041e 0x684298800b0346 0xdcc3368209053a 0x195423c837f0706) (w 0x17629a805d0286 0x17e1f583e10321 0x5141e2852b0949 0x150429e853f063a)) (q (w 0x19fc29b84c50a66 0x1b8423d805f03da 0xfd208dc2cb0a62 0x7340f481790d02) (w 0x46c096821d04b6 0xb0c2d986410bf6 0x11ec02f867f0596 0x10e4018411b80ba))) (q (q (w 0x54c2514143860a 0x70408486e10326 0x16dc12b8259033e 0x50c19b833f06e2) (w 0xfd40b881790282 0xe1436682af054a 0x7b408d86630c1a 0xb0c165853100be)) (q (w 0x46e02e847b06e6 0x96c2db818306e9 0x50e08f86270b36 0x48c36a80db0879) (w 0x7b4262810901f2 0xb2c33f805f0a62 0xe0c32a81430826 0x17e02e847b0236))))) (q (q (q (q (w 0x11e40be85c70485 0xc14050862a81b7 0x91401883710ec6 0xbd4045411b8536) (w 0xec1f9803d055e 0x1834123868101ea 0x50e1f38470807b 0x139c1c24153886e)) (q (w 0x5a401e41a18cc6 0x4cc36e869904ae 0x794262843702a6 0x684306811b03ba) (w 0x36c0058479070e 0x17430682c3023a 0x171201ec05f070e 0x5f412186ed03ba))) (q (q (w 0x7b41f3849881b7 0x1d2c12c84c50237 0x584010411d8486 0x10f4192832f052a) (w 0x1cc0a9804708da 0x3e4091824705f6 0x5042628275004e 0xe1c08e81dd0b3a)) (q (w 0x19b40de86550706 0x11e401e820901b6 0x36c005805d00be 0x11e41c3803d0412) (w 0xf6a013c05d00be 0x1d8c124403d82c6 0x38434980d307ce 0x1b44182843b06ca)))) (q (q (q (w 0x16cc23282850516 0xc5c161844906aa 0x197c366405d804e 0xb0c224805d0c1a) (w 0xe1c3a7405d804e 0x74434a814080bf 0xc3c18a844d0c3e 0x1741c3860d00be)) (q (w 0x17601384490586 0x14d431b84870a7d 0x3f400683e903f6 0x72c298824901f2) (w 0x50410f81dd0456 0xfe418b840307ce 0xf0c27e820d0c3a 0x11941e8837f0852))) (q (q (w 0x1954224838306b2 0x3411486dc801b 0x1a4c32a84fd0c3a 0x36013844900ba) (w 0x1924393860f0ba5 0x9e0f185b30c82 0x1c9a02ec4990281 0x34013871107d6)) (q (w 0x344062853a804f 0x33202fc3710922 0x196c02f81d90442 0x9c3068603070a) (w 0x19fc398831903c2 0x9ec29f4027801a 0x21c1f481fb0a7a 0x72c0088017067e))))))))) (q (q (q (q (q (q (q (q (w 0x191429886110922 0x10c07c80fd01a2 0xdfc165864b0c92 0x34398867f004e) (w 0x18440a5848a8023 0x8140bf8141019e 0xabc152865b07e6 0x1cc418c8603070a)) (q (w 0x9e1c38479001a 0x1b4c0a5811b047d 0x1c9c06886450c22 0x3400880270086) (w 0x85c068814c8023 0x2a4013874b0086 0x3400881e10e62 0x172418682068023))) (q (q (w 0x78428787310c6a 0x3600680110892 0x187a008c4df0a65 0x5c0ac40278896) (w 0x17e0c185f08087 0x39a041c083020d 0xe62043c3a50132 0x752054c2d10baa)) (q (w 0xeaa067c447094e 0x16ca070c12b0c52 0x165207ec39b0992 0xdc2ab411b829e) (w 0x10741e58300806f 0x476131826705ce 0x1502095c48d0d1d 0xa9414e414d881a)))) (q (q (q (w 0x566290857e82a7 0x4c20d0c5af075d 0xfec38d4131837e 0xfbc15180468347) (w 0x6f6097825a808f 0x13941bb846d0a11 0x72e1d883870712 0x1a14338804502a5)) (q (w 0xefa022c4790766 0xeea0a9c3ab067e 0x11bc1af41d181e2 0x1d1a0ecc4690736) (w 0x36a0f1c1e10e66 0xe3206dc4790d0a 0x103c21742058bb6 0x1adc1b0420985ca))) (q (q (w 0x8b4313420f859e 0x87600a80e6842f 0x2e210fc41100ed 0x4b400540b98636) (w 0x8a605383068443 0x774122844309c6 0x66402181968457 0x93633e85c88087)) (q (w 0xbba129c2d7072d 0x197412ac5b306ce 0x9f60c4869284e7 0x108a142c2d10731) (w 0x94e16b82530dd6 0x1262107c121041d 0xc3c114428b87f6 0xa5e0be82428453))))) (q (q (q (q (w 0x17e12d805f04b1 0xa6e20186af0d2d 0xe9a14fc62505e9 0xca090c37f0242) (w 0x167a019c17d082e 0x1d72108c2110b72 0xa4428140a5814a 0x1612072c0e501d2)) (q (w 0x21404140e985a2 0x21609480908107 0x1b62151c4170e15 0x13e429f42a586f6) (w 0x146c2b3856c855f 0xb0e0be83f08563 0xb2e23c82c50019 0xc8a15cc2d50571))) (q (q (w 0x1842166c343017a 0x46200ec01f003a 0xedc2454017802e 0x82c3248461082e) (w 0x4660f080050142 0x8fe11f83eb0e59 0x10c20fac21b03e9 0x19d2167c3d30822)) (q (w 0x14d216bc14b0446 0x106c35d41118222 0x55e002815685cf 0xb0a177c2630b35) (w 0xe1c18f42c38e3a 0xb6132802c85eb 0xa7a127c24f090d 0x105c0cc429f84ca)))) (q (q (q (w 0x115c0ef419982fa 0xc66205864c8603 0xa7a016c2f10059 0xe8426e426784ce) (w 0xc2c04980ce853f 0x162c06e81ff03d6 0x124c1a280bd0426 0x133427f84d3096a)) (q (w 0x5141e287388127 0x33e1148440817b 0x140206ec24508e6 0x7ae29d85410682) (w 0x14ca178c0730041 0x17dc2c3430b8bf2 0x49c1d2431b85a2 0x14dc08a82ae863f))) (q (q (w 0xfe41fd853f0a82 0x1a342a0834b08ea 0xe2c08782cb0a76 0x45628f83870a76) (w 0x10638280410065 0x11c21781fd0855 0x432023c2a707fa 0x91a081c1090206)) (q (w 0x7f623c86bf0be6 0x6400f819d01d5 0x4e06583390026 0x11e424b87210dd9) (w 0x131422f401f82f6 0xd2c18d40eb8212 0xb9c0b384ce82f7 0x61e0c38474854f)))))) (q (q (q (q (q (w 0x110a157c2d70281 0x136a0f2c30503ca 0x170a04dc0b70136 0x2de2b6856f0aea) (w 0x1502173c30b0a81 0xc62185c53d0d62 0x8542c24047808e 0xc9e165868c8637)) (q (w 0x2a19bc2cb08e5 0x11e41c583870082 0x148c074855a8687 0x155c2aa85590aba) (w 0x9a4016813481d3 0x14fa016c13b080a 0x14ec2a0851f02f6 0x14ea09ac1590a6e))) (q (q (w 0x11d4016813501d6 0x14341098700805b 0x14cc2a0851f0a7e 0xbc2075c53b0a7a) (w 0x4d60d9815d02ca 0x95c0b584d501d5 0xb42628123026a 0x26c08a85cd0012)) (q (w 0x198c16583870686 0xc9c0f2838b013a 0xcdc21c832d065e 0xb42c88610805b) (w 0xb619783370872 0x1014175828105ed 0x9a209ac42d0862 0xa06140817b855a)))) (q (q (q (w 0x2c07180130cd5 0x4e221838708f2 0x3aa071c17f03f9 0xe1c14080130116) (w 0xc9c04e86630596 0x96c11c40138c42 0x67415980130016 0x167413a801904d2)) (q (w 0xe1c23c813501c6 0x110c193838b0cc6 0x48c07540138c42 0x452045c5690033) (w 0x9a414a82fb00ea 0xb2c1c3808b0802 0x131404e838b0cc6 0x32c02383270472))) (q (q (w 0xce4310838b08f2 0x1d60f280090026 0xc24b800b01a5 0x11d4009833900ea) (w 0x58c0af816b02d2 0x18840f282cb070e 0x16742214013805a 0xe1c00580cb003e)) (q (w 0x7e0168621013a 0x3a429d824f0a7d 0x11c0fe82410206 0x14c41e1847507f2) (w 0x95c0cd816f02b2 0xe2c165838708f2 0x4c04e83270886 0x5400d86630136))))) (q (q (q (q (w 0x188400f80d3001e 0x452009c1e5005a 0x73c13482950106 0xe2c23c80470802) (w 0xb2c23a86630136 0x70c0e080ea802b 0x2741938387002a 0x7c069800f0662)) (q (w 0x4c0b381e50c42 0xe2c23c8041005a 0x1004334862e801f 0x11d41c5866303fa) (w 0x3c19c84430596 0x16dc332400f805a 0x11e402040138276 0x123c2a040158716))) (q (q (w 0x40c074801b8a7a 0x7e298800b02b2 0x8403981230229 0x7c262825702be) (w 0x17740fe862f0482 0xcac19f838b08f2 0xb2c04e86210652 0xa4404d83250886)) (q (w 0x198c00a800b06e2 0x7e0078387064e 0x40c25c864301d1 0x64c0e0849d02b2) (w 0x904010805500e6 0x2c0fe81710c5e 0x1a7c0ae819f0a62 0xdc41318291003e)))) (q (q (q (w 0x188400a800b0136 0xc9419583290886 0x198c1658387001e 0x3e193838b013a) (w 0xb2c00786850281 0x3c21b8472801f 0xaa414e40158596 0x7e0c5803b07e6)) (q (w 0xb2c0a08015030d 0x540da86b8802b 0x9e1a780268043 0xb9c2a083c50ca1) (w 0x1874341402d8a6a 0x9e2248639004e 0x125429f81ab005a 0x14ec29a853d0a1a))) (q (q (w 0xec400a82cb0716 0xee1c383e9001e 0x9e00a82cb004d 0x19d2010c0210075) (w 0xee0a383ff02c6 0x1bc2010c0150042 0x58426a404782fa 0x5401081b7008e)) (q (w 0x11e16587228043 0x14942b2826108b1 0xb2039c5610ac6 0x14f424a853f034e) (w 0x9c0ac80e90a76 0x14c400783b10716 0xe1c010800b0c76 0xc6c2a0402d808e))))))) (q (q (q (q (q (q (w 0x14f424a853f0a3e 0xec41c580270a76 0x11c005863b001e 0x14c41c3802d006e) (w 0x4c00540218042 0x4e0108387002a 0x642624015822a 0x11c1c38013002a)) (q (w 0x79c00783b1004e 0x114419b400f8042 0x31c055400f801e 0x5620f84528027) (w 0xfa2010c02f0ced 0xb3a013c10908aa 0x10842b2402d836e 0xde21182d10ac2))) (q (q (w 0x11e28f82150a81 0x129203ac20d019a 0xba42c1831d0dc2 0x3da041c53f0592) (w 0xbcc1334027804e 0xbd430382e305d2 0x1054162408b8b76 0x84c2ed851e8137)) (q (w 0x1504299820d05ce 0x33611286fa8157 0x16ca071c3c50531 0x4f411686290042) (w 0x40e1bd837706fe 0x144428c83cd0a29 0x16c0d483cc822b 0x86010814080b7)))) (q (q (q (w 0xc2091c1dd01b9 0x19dc07780fb015e 0x3b40fb80e6826b 0x19dc39385e2828f) (w 0x4fc0c2869302bf 0x24401c805303de 0x60c0af4039811e 0x820afc13f04fa)) (q (w 0xc2010c14102c6 0x51c0ee81618142 0xdfc01c815f0042 0xe7c1ce837b06ee) (w 0x90a010c5b30736 0x8da01cc247014a 0x7c4101814104fa 0x1b12052c16102c6))) (q (q (w 0x2940a385770bde 0xddc1bf813502c6 0x912052c39b073e 0x39c0a380fb0132) (w 0x12b425c85e08133 0x14cc38a81ff0a62 0x5840e9820301ae 0x11e404c80bb0142)) (q (w 0x44409a820d0a6a 0xe7c1bb83870a1a 0x2941bf80210736 0x7c406b80e48043) (w 0x4fc01880fb03ae 0x39439380d68063 0xc40a081770172 0xdec1cf8025000e))))) (q (q (q (q (w 0xdfc017838706ee 0x8da04cc0210b66 0x5040bb87270bae 0xe1c00380990062) (w 0xe7c1bd837706fe 0x94149802f0736 0x33a018c0210b66 0x5040ed85ed03f2)) (q (w 0xe1c01786c502f2 0x16cc01280310012 0x28407240998042 0x5e436240a1815e) (w 0x2404c80a10282 0xbc1cf837b0062 0x8601085b3004a 0xb542a080e30605))) (q (q (w 0x14fc11886e1063a 0x176410285310a1a 0x40c0a085bf0d86 0x843a085390a6e) (w 0x861cf83870712 0x4fc12d827d0989 0x173c262402583ce 0x372017c1e70282)) (q (w 0x964018c1f103f2 0xe7c1c38025005e 0x14f2017c0210736 0xec0e58531091e) (w 0xd141bd83770256 0x147c29a80fd0a82 0xe1c29c8021021a 0xc8a04cc37f005e)))) (q (q (q (w 0x147c29c83450126 0x175a050c5330022 0xadc05040a587ae 0x2942a080990396) (w 0x84017810d0736 0xe241c3853906fe 0x7c0c640218b66 0x100c3388179008a)) (q (w 0x50400fc38908f2 0x112430f40218042 0x1162288122805f 0x11204cc451084d) (w 0x382010c021070e 0x79c26240a185d2 0xfec31e812a814b 0x843438690815f))) (q (q (w 0x8423184728177 0x33c22481d8819f 0x28408840bb8176 0x7040de40a1821a) (w 0x85c09380a4819f 0x11cc22881410176 0x27404040dd8042 0xfdc02f8109025a)) (q (w 0x37439180db0a62 0x2ec1c48479019e 0x11cc2288141088a 0x78c32440818042) (w 0x14f4278820d05ce 0x33e2a0809d0a7e 0xf1404140a18142 0x69c084814502a6)))))) (q (q (q (q (q (w 0x14fc06785330a7a 0x5f42988541013a 0x20429a83fb02fe 0x11d41fc8473089e) (w 0x1922041c0210176 0x28404181e103a2 0x5fc0be83e70a62 0x113c1fc80bb070e)) (q (w 0xfec040853508e6 0x20601084750802 0x204121843703f9 0x7c01084730712) (w 0x860d38422803f 0x91412381dd00bd 0x20e1c086a08103 0xc62050c4130de5))) (q (q (w 0x2ee20583fb096e 0x1af40a0803d0b45 0x17241af8466819f 0x14d206dc449049a) (w 0x79c31d40dd83ce 0x3ee037811a81c3 0x143207ec1e707d1 0x9e40504103822e)) (q (w 0x7d432240a182a2 0x10b400d411785ae 0x1c9c143853107ce 0x140f083bb08f2) (w 0x2c08b85470392 0x3ec050864503ce 0x374327838901fa 0xb7c1f282708037)))) (q (q (q (w 0xeec1ee83d903e6 0x6c2a3816b0392 0x45c00b864503c2 0xe2407d800b0142) (w 0x140f3864f08f2 0x9bc1f687268037 0x15b200ec01d00d2 0xe6207dc56f0afa)) (q (w 0xb9429e80fb0982 0x384143801d0592 0xe24005820d0776 0x3740c0864503c2) (w 0xad4298801b000a 0x53c141401d8142 0x6e08b801b003a 0x60200ec20d0ca1))) (q (q (w 0x6e15a801b0716 0x1922050c2df0345 0x78431083bb014e 0x27c14b815681bb) (w 0x3c06e83b103c2 0x1d3415a81810c92 0x23200dc01b03c2 0x9ca001c00300da)) (q (w 0x16b4142406d803e 0xb641d2408d8b32 0x3c23d40e1874e 0x14a439c856e81f7) (w 0x49404540fd8a9a 0xe2409680e08117 0x45e112820681c3 0x1f606f807d0731))))) (q (q (q (q (w 0xdba08dc12d0771 0x48e1fd82890c32 0x16a2095c1e70021 0x94a03fc07f04a2) (w 0x4ca09ac4ed09ae 0x10e4239413381f2 0x5f435e414f8452 0x6cc0d6814102a3)) (q (w 0x112429341538d72 0x55e0f385a10306 0x11d434681e90a4d 0xa6a0afc13b03ce) (w 0x4bc0af80f90d02 0x55c1238243004a 0xa3404340f982a6 0x35c08d85b30c52))) (q (q (w 0x17c1bf86c50ec6 0x79c09680810b6a 0x17e152801f027e 0x3e40d8823d0d9d) (w 0xe4202fc1e700be 0x14ec2c6834105c2 0xdcc23884450a82 0x16d410682310312)) (q (w 0x96412d85d90d86 0x1632040c05f0a72 0xd041b985870cc2 0x17c29c853b03d6) (w 0x83404081290212 0x186c29f40878462 0xd0418e850d01af 0x11c434a83f90a76)))) (q (q (q (w 0x17c29c8087088a 0x4a408481530a62 0x21e11885410102 0x62423886810d5d) (w 0x21c2e582570306 0x57a040c081023e 0x95c36781bb0266 0x91c012805f02a6)) (q (w 0x8ea012c08102ae 0x9409d813f0ece 0x33a012c1e70102 0x1a4c394831707ce) (w 0x157a02fc1b1004a 0x153428b856d00b6 0x16e15885450ad6 0x14fc2a080bd0a79))) (q (q (w 0x14c4040c51f0a66 0x79c02f81530a72 0x13441698322810f 0xd140a282010966) (w 0x14cc0a6853d0156 0x14e429880110a3e 0x79c02f802502a6 0x1312055c087003e)) (q (w 0x17c0f382590062 0x15b41e280fc8063 0x2f62b786d70ad6 0x1432067c0ab0a75) (w 0x51439c83c30e86 0x54c29c80870a62 0x5ac145814081f3 0x3f60e3874304ae)))))))) (q (q (q (q (q (q (q (w 0x3f428e80f90a31 0x14dc043805f004a 0x16ac03e819481f3 0x12c425984a10902) (w 0x5140a682130402 0x37c03d839880fb 0x80425984810b56 0x51403e814d0426)) (q (w 0x42401280f90a7a 0xa1c01880870a62 0x4ac0a980ab00be 0x84c0a64031819e) (w 0xc8c26984b50402 0xc429e814504da 0xa1c0438531004a 0x54c29c80ab00be))) (q (q (w 0x79c299851f0256 0x13ac0e64031813a 0x95c0f3815d02aa 0x16dc12c82210252) (w 0x1ee0188153004a 0x16dc12c822108f5 0x1f60188153004a 0x9a414a833f01ad)) (q (w 0x16c21e8115089e 0x100415882fb0dc2 0x14c4209841507c2 0x9ea043c53907f2) (w 0x14f429f853b04ee 0x11c421b83bd0157 0x4240cf8539010e 0x5940b3807d00f6)))) (q (q (q (w 0x17c121814f039a 0x4a412b815303ce 0x942db8259025a 0x67c055407b8062) (w 0x21e12c810904ae 0x14ec29b82770151 0x21c20c86e10a7e 0x14e402f807b04d6)) (q (w 0x1f409681090a62 0x96409481cd02ce 0xc42db825702a6 0x9dc1c9407b804a) (w 0x16c365837309c2 0x105423a82b10dc2 0x1ec0b8841307c6 0x14c429c81cd02ce))) (q (q (w 0x95c0cf815303ce 0x964094812d0212 0x1f401880250b6e 0x14f202dc07d0816) (w 0x64c2cb86e10832 0x14fc29d8135093a 0x11ec0f385330a1a 0x91c0b8819f0a62)) (q (w 0x1ec02284c280f7 0x4b4094822100b6 0x16dc12b82590212 0x960a980250062) (w 0x1804086806d0221 0x36c00582348063 0x11c40c484090dde 0x17c23c814108e6))))) (q (q (q (q (w 0x3da02dc01f001e 0xe3c084810f00fe 0x2c035838c80bf 0x1f600f83a480f7) (w 0x97a03fc5b701c9 0xc4c18f40878b6e 0xb7417a40a9824e 0x49c05486b706fa)) (q (w 0x1f61bc807c8153 0x131423a84010c51 0xdfc00f8127063e 0x7c15681208157) (w 0x11e40df84f6819f 0x7c2ec83e9080e 0x17641f440d78212 0x6fc06c40db8212))) (q (q (w 0xdec13440d981b6 0x11c422780d90ce6 0x35c084840708ea 0x6fc02e83c081af) (w 0xf24104842b0996 0x424207821907f6 0xe041f482eb0caa 0x24202ec63b015a)) (q (w 0x10c206cc1bf009a 0x7141ea808f043e 0x17404c80d90282 0x18ec32a82eb0056) (w 0x1c002810907d2 0x27c03f405d8702 0x3dc02880ad0202 0xe0c02e80d70cb2)))) (q (q (q (w 0x212028c0070212 0x71c17582690056 0x101415582ec80bb 0x2160e381b104c6) (w 0x2c403f80c70049 0x14c29d810f00ba 0x180422980d7010a 0x1e084800700a2)) (q (w 0x71c29d8087021d 0x180406b810908a6 0x14e084864680a3 0xe041c1828904d1) (w 0x87403b405d80a2 0x3fc02585e700c6 0xd32031c091011e 0x17403186570516))) (q (q (w 0xfa431d82eb0056 0xe0c13480070212 0x21a003c0510702 0x1c02980d70b26) (w 0x32003c0510212 0x94015c00f0c9e 0x14e087853a80a3 0x17612083e7087d)) (q (w 0x11ca031c5e507d1 0x28c18386f70622 0xc3c2c140778136 0x1fe09680e10752) (w 0xc3418382650c61 0x1cac33a40858146 0x502043c13f0436 0x5f40f684f3054e)))))) (q (q (q (q (q (w 0xaba04cc3b10836 0x83c17c4087810e 0x1b42d880cf074e 0x26e1bf801f0c2e) (w 0xe3204fc3870115 0xfac23d40a3801e 0x2c600d80a301ba 0x5040fc805d08ed)) (q (w 0x34068820b0296 0x19140f0801b0162 0x1c4202ec1790012 0x344105814b047e) (w 0x5e4043864503c2 0x7c23d40b183ce 0x17405880dd07d6 0x18b43ab405d8012))) (q (q (w 0x240bc864500ba 0x17607980f10e4e 0x18ec086808b0205 0x2c623c86f48117) (w 0x31e084822f04b1 0x18ea067c1030a69 0x1c2063c0c7003e 0x66c38b807b00c6)) (q (w 0x7c23c800b007e 0x59c07780ed012e 0x173c2e0846b02da 0x8cc084813b001e) (w 0xb6c047403f818e 0x9c0da802900d6 0xda400581090146 0x9e063803f06c6)))) (q (q (q (w 0x1d4a014c0330015 0x4e41b181970286 0xaf4016802f0892 0x3c11984790052) (w 0xa600581490146 0x52401481b70079 0x92014c01f0016 0xc54346402d801e)) (q (w 0x74c2d3403d805e 0x12b419081ff05fe 0x3c29c8011099a 0x14d42cc84b90a66) (w 0x2c4298403f8a7e 0x1cfc1068223007e 0x1a7c01e836d051e 0x3c017833f07be))) (q (q (w 0xb400f8029004e 0xcc15f8040804f 0x11e415182c30282 0x1c8a014c00f0456) (w 0xb6c032402d8176 0xfe08c847a807b 0x1852009c3050025 0x7c30b404180ba)) (q (w 0x18e00f81a080bb 0x1bda032c3870151 0x17d40894071801a 0x1ee084825b0372) (w 0x23e0658023028d 0x42402886a90149 0x17e04f853b00be 0xd4c30385b30c45))))) (q (q (q (q (w 0x17ec2d94097801e 0x14c0078097074a 0x32029c10900be 0x14c07b810b00ca) (w 0xe9414f83a680bf 0x3c02980f700be 0xaec16240538212 0xd5c1d2800d00fe)) (q (w 0x424029805f801e 0x424116871280cb 0x6ec12e407f80a6 0x50204bc07f0212) (w 0x1fc04b81090bfa 0x1fc113815a80ff 0x19429d407f80a6 0x19403f8014812f))) (q (q (w 0x32c37c401580a6 0x42412d406586b6 0x11d200ac0150986 0x96c11681e900a2) (w 0x1ec00a810904b2 0x56029807f012e 0x17aa028c09f019d 0x134134814104ea)) (q (w 0x1624044404d809e 0x14e084800f0046 0x3c02983a907d1 0x18ea029c0150212) (w 0x3c029807b8752 0x1ea029c0150212 0x1ee00a8109001e 0xeac35b80ff00c9)))) (q (q (q (w 0x39c05a804c80cb 0xfa4011808f01da 0x14c03d80cb00ca 0x1802026c0150212) (w 0x424007804d0752 0x2cc083404d802a 0x24406c81c50282 0xd4402781090046)) (q (w 0x1341ab83e90c02 0x5c0444053802a 0xfa4300804f0212 0x6541d6849e802f) (w 0x1541e281450a6a 0x14fc00b85330606 0xd742a0800d00a6 0x19c2988091033e))) (q (q (w 0x424011808900d2 0xfa43008351009e 0x5e0268357002a 0x18ec026c0510219) (w 0x13ea00bc015002e 0x33c1f4811106ae 0xa3400a8109001e 0x27c086404f802e)) (q (w 0x5402780230c76 0x13600a804c8047 0xe9435b80710669 0x1400780b50b06) (w 0xd5c06580e7002e 0x13e0118109009a 0x39c02780b90749 0x1340658357028e))))))) (q (q (q (q (q (q (w 0x8c0028109001e 0x2d4177817a800b 0x18ec01180cb01ce 0x5400780170c02) (w 0xb6c00680050212 0x42406580e7016a 0xfa4300863b0046 0x8e00b8015000a)) (q (w 0x5c1a885430559 0x54002863b0046 0x3c19e8268800b 0x1f400683a4802f) (w 0x14d2011c00f0c0e 0x34082404d802a 0x3c079803d0096 0x2b4009403d8212))) (q (q (w 0x14004859d01e2 0x1600a86010c76 0x1804002803d07d1 0x2d40804009802a) (w 0x3cc31d81090012 0xfa430080050096 0x9540884005802a 0x1340458357074a)) (q (w 0x14084800f002a 0x22c1ab86130046 0x1400a8109001e 0x100431c4005809a) (w 0x86c38c87268013 0x17b4114844c8027 0x3c238801300b6 0x14ec00780488027)))) (q (q (q (w 0x6c0514015803e 0xfec05086048037 0x1b22011c21508f2 0xec4016403d8762) (w 0xf623c803c805b 0x14c403581af0331 0x9ac01e808101d6 0x24c01182cd008a)) (q (w 0x28c00885410a66 0x14840078539002a 0x9429a40118036 0x4629d8011001e) (w 0x4400780250c75 0xe32008c51f003e 0x119a00ac00f003e 0x3c224868d0026))) (q (q (w 0x4401383890022 0x264005400f802a 0x1d7c0014011801e 0x1104053807701ea) (w 0x4fc0ee83090496 0x1c9a009c00f027a 0x1c3407a401582ea 0x5400180430e7a)) (q (w 0x4c23c814102ea 0x5f401c80328027 0x3c00580a30026 0x5d40c840138022) (w 0x624014800f0016 0x5d423c80150086 0x2c00881510282 0x1bc3054015801e))))) (q (q (q (q (w 0x5401d80030066 0x2c00880130146 0x19fc001c01f001e 0x3e08e80ae8017) (w 0x494174805d05f9 0xc1bf806d013e 0x4e001847a8023 0xcec199830501a5)) (q (w 0x1aa405540158006 0x193a00dc1e706fe 0xc1d1401f8006 0x9e001827e8047) (w 0xc02014c0030c11 0xc06240338006 0xee00181de8073 0xfa01ec0030301))) (q (q (w 0x63c24540038006 0x10e0028538807f 0x1e1fd800708e9 0x1a32022c7670d65) (w 0xaac0044049801a 0xdac0224009804e 0xdcc1fc82c0804f 0x14fc29b868d0d26)) (q (w 0x4a025c5350a76 0x1d429c404d8bd2 0x146094869c809f 0xee0f3803b0aad) (w 0x14e026863b0095 0x12404380d5007d 0x13404e87310006 0xf9c11482488007)))) (q (q (q (w 0x8d423881dd089a 0x11242e4802f0d1a 0xf7c34f402f862e 0xc024802f00a6) (w 0xfc257835e807f 0x11240018049005e 0xbe01b80b68007 0xba01bc5790119)) (q (w 0x11cc23a844507f2 0x177c25d857b034e 0x5640748599097a 0x274006804d0c76) (w 0x14fa017c0030a7e 0x3a405e8073011a 0xa1c04e863b02b2 0xc026802f0a72))) (q (q (w 0xfe20580fa805f 0xadc2a080930599 0xb428f853b0a66 0x18ec017803f0a72) (w 0xb1c00a402d8006 0x111418540158046 0x15ec04e8607095e 0x13400285990976)) (q (w 0xb242ff8020805f 0x12f42ef802f0046 0x1429a800d0b32 0x1340018159005a) (w 0x14391853e800b 0x15f42a04005801a 0x14d4150853f0a7a 0x20c008402182b2)))))) (q (q (q (q (w 0x502008c031019e 0xa4355837f0262 0x48c31e81f300c6 0x8420583fb001e) (w 0x27400285390022 0x16001804d005a 0xec074820d0c89 0xf401b853a801f)) (q (w 0x3c29f8047009a 0x17dc22d400f8c76 0x15ec29e8541078a 0x4402685990976) (w 0x14fc0158535008e 0x14005809d001e 0x11c2be40218006 0x14f429c82a10a82))) (q (q (w 0x4401085350a7e 0x14005809d001e 0xe00f804d0006 0x5c2e880190ec5) (w 0x29412382430872 0x1aa420083e3089e 0x2c006847508e6 0x4c20980250092)) (q (w 0x52002c00303ce 0xf8c30382470ec6 0x6c00684750802 0x4c209804903ce) (w 0x7c0028003004a 0x12a002c0450007 0x141ae867d0012 0x2604e8003009a)))) (q (w 0x16640a283c5078d 0x14cc173853d0a82 0x13404e80090a6a 0x2142d340098a7e) (w 0xc08b85bd013a 0xd83c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(1,152),(2,2040024),(3,16175071265),(4,1080987068757622816),(5,241),(6,16712073399),(14,55916988589755603762937888),(15,207),(18,1753281),(19,16711393433),(21,1810647),(24,12886179873),(25,1035928528602734689),(28,9150666050926625734753),(30,78),(32,12282314909),(33,704545),(38,46),(39,9150409317154053169209),(40,12953264273),(47,1013428126611669145),(48,2877773149089082458118),(54,15100747921),(77,123705796829337),(78,231),(97,113643491624268673533354039),(100,824256599887650954),(102,1121530462734835865),(113,299615645461887276137289482254),(243,1581239),(253,1080969473349263407),(264,36572404367797585294180384),(344,1080987069696835665),(348,12322933991431280402446),(371,136352328237113),(381,1080987069898670224),(420,15975961310911032246286),(424,119311441690777),(474,36573843430029008950460454),(500,123158188392481),(537,8486322008206566809616),(575,218254266155014),(580,3547439),(586,131955220553809),(590,3383599),(598,3383607),(643,36573843362457421347078166),(645,3383631),(715,11142297321521979711530),(731,106115288629401),(752,11806208971939372072977),(802,12349530247),(808,34155991687204313848217632),(834,1802413),(852,1802421),(854,101717107900569),(879,79170139185167),(880,113259361722383),(920,1499309),(925,8486430115490425069607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573715,get4 s2573715 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573715 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x15b435686450065 0x1912007c0030ae6 0x69c01c83c5003a 0x14ec29e8541092a) (w 0x3404e800f0a6a 0x2401e82b50e62 0x12004c00b009a 0x5ca002c00306d2)) (q (w 0x12a424d81d5026e 0x15c04a800108fe 0x6542cb820100b2 0x84425c849d095a) (w 0x1417385410bc2 0xc036850d034a 0x14f40a285350012 0x60268533013a))) (q (q (w 0x1600184490199 0xf14071804f0ca1 0x143416a80050a82 0x7ec29a853d0a7e) (w 0xc036809d0dbe 0xf4004800b03c2 0xa000c04d0002 0xd40304005804e)) (q (w 0x9b424481950b2e 0xed428280c1017e 0x5141e280c30a0e 0x14f417381a70682) (w 0x14fc29a809d0a76 0x1340028541000e 0x14cc1f480790062 0x322002c0010086)))) (q (q (q (w 0x784020817f02f2 0x26c00240078006 0x40848031000e 0xae421940018006) (w 0x13b41a4850b0e76 0xa54211826b09ea 0x95c0b38165033e 0x16dc0a0835104d2)) (q (w 0x1aa422783f90802 0xac23984750d0a 0x2c15882fb0a7e 0x134370802503ce) (w 0x274001800100a2 0x17c0124005803e 0x40028003025a 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h55 h59 h61 h79 h94 h95 h109 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u53 := (R u63 (R u61 (R u45 Z3138 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R (R (R Z3965 u15 15) u29 29) u79 79)
  have u117 := (R (R (R Z3976 u15 15) u53 53) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have u126 := (R (R (R Z3980 u15 15) u62 62) u79 79)
  have good : Claims4 f s2573715 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1366 u31 31) u59 59),(R u126 (R u117 Z2787 117) 126),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z378,(R u98 Z1826 98),Z3323,Z378⟩,⟨(R Z718 u94 94),(R u121 Z2093 121),Z3860,(R Z718 u94 94)⟩,⟨(R u18 Z1082 18),(R u126 Z2374 126),(R u18 Z1082 18),(R u18 Z1082 18)⟩⟩,⟨⟨Z139,Z1428,(R (R Z2881 u55 55) u64 64),Z139⟩,⟨(R u65 Z446 65),(R u34 Z1912 34),Z3540,(R u65 Z446 65)⟩,⟨Z816,(R (R Z2193 u47 47) u59 59),Z3923,Z816⟩,⟨Z1184,Z2472,Z1184,Z1184⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1490 93),(R (R (R u121 Z2961 121) u123 123) u125 125),(R u65 Z233 65)⟩,⟨Z532,Z2005,Z3619,Z532⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2229,(R (R Z3979 u15 15) u79 79),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1225,(R Z2646 u123 123),Z1225,Z1225⟩⟩,⟨⟨(R Z322 u15 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3112,(R Z322 u15 15)⟩,⟨Z597,Z2044,Z3764,Z597⟩,⟨(R u82 Z1000 82),Z2262,Z4108,(R u82 Z1000 82)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u117 Z2727 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1392 u95 95) u123 123),(R u126 Z2799 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z401,(R u98 Z1836 98),Z3339,Z401⟩,⟨Z777,Z2117,Z3868,Z777⟩,⟨(R u82 Z1115 82),(R u127 Z2416 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z184,Z1433,Z2897,Z184⟩,⟨(R u65 Z452 65),(R u98 Z1938 98),Z3559,(R u65 Z452 65)⟩,⟨Z820,Z2201,Z3931,Z820⟩,⟨Z1192,(R Z2486 u128 128),Z1192,Z1192⟩⟩,⟨⟨(R Z272 u2 2),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u126 (R u121 Z2992 121) 126),(R Z272 u2 2)⟩,⟨Z546,Z2011,Z3680,Z546⟩,⟨Z950,Z2240,Z4035,Z950⟩,⟨Z1229,Z2679,Z1229,Z1229⟩⟩,⟨⟨Z333,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3120 u123 123) u128 128),Z333⟩,⟨Z614,Z2052,Z3789,Z614⟩,⟨(R u82 Z1010 82),Z2268,Z4122,(R u82 Z1010 82)⟩,⟨(R u18 Z1293 18),(R u117 Z2736 117),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1401,(R u127 Z2841 127),(R u65 Z117 65)⟩,⟨Z405,(R u98 Z1840 98),Z3424,Z405⟩,⟨Z791,(R u98 Z2151 98),Z3901,Z791⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2456 u47 47) u64 64),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z190 u66 66),Z1439,(R Z2910 u128 128),(R Z190 u66 66)⟩,⟨Z489,(R u98 Z1949 98),Z3577,Z489⟩,⟨(R Z824 u79 79),Z2214,(R (R Z3963 u15 15) u79 79),(R Z824 u79 79)⟩,⟨Z1212,(R u121 (R u117 Z2525 117) 121),Z1212,Z1212⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1628 u31 31) u64 64),(R u126 (R u121 Z2998 121) 126),(R Z296 u66 66)⟩,⟨Z558,Z2019,Z3722,Z558⟩,⟨Z963,Z2253,Z4046,Z963⟩,⟨Z1233,Z2690,Z1233,Z1233⟩⟩,⟨⟨(R Z348 u79 79),Z1779,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z348 u79 79)⟩,⟨(R u93 Z650 93),Z2056,Z3829,(R u93 Z650 93)⟩,⟨Z1023,Z2275,Z4154,Z1023⟩,⟨(R u82 Z1316 82),(R (R u117 Z2748 117) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1423,(R u127 Z2849 127),(R u65 Z127 65)⟩,⟨(R u65 Z437 65),(R u117 Z1881 117),Z3495,(R u65 Z437 65)⟩,⟨Z795,(R u98 Z2160 98),Z3912,Z795⟩,⟨(R Z1179 u95 95),(R (R Z2460 u47 47) u64 64),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z221 65),Z1443,(R u121 Z2948 121),(R u65 Z221 65)⟩,⟨(R Z510 u66 66),(R (R Z1983 u47 47) u55 55),Z3614,(R Z510 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2220 u123 123),(R (R Z3970 u15 15) u79 79),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1216,(R Z2641 u123 123),Z1216,Z1216⟩⟩,⟨⟨Z306,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z3092 u59 59) u64 64),Z306⟩,⟨Z565,Z2039,Z3760,Z565⟩,⟨(R Z967 u81 81),Z2257,Z4073,(R Z967 u81 81)⟩,⟨(R u121 Z1265 121),(R Z2695 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z353,Z1791,(R u127 Z3260 127),Z353⟩,⟨Z701,Z2060,Z3848,Z701⟩,⟨(R u117 (R u93 Z1058 93) 117),Z2368,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u82 Z1329 82),Z2753,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1370,(R u126 (R u117 Z2788 117) 126),(R u65 Z24 65)⟩,⟨Z395,(R u98 Z1827 98),Z3324,Z395⟩,⟨(R Z720 u94 94),(R u121 Z2100 121),Z3861,(R Z720 u94 94)⟩,⟨(R u82 Z1103 82),(R u126 Z2375 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z172,Z1429,(R (R Z2883 u55 55) u64 64),Z172⟩,⟨(R u65 Z447 65),(R u98 Z1932 98),Z3542,(R u65 Z447 65)⟩,⟨Z817,(R (R Z2195 u47 47) u59 59),Z3925,Z817⟩,⟨Z1187,(R Z2482 u128 128),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125),(R u65 Z237 65)⟩,⟨(R Z534 u15 15),Z2006,Z3620,(R Z534 u15 15)⟩,⟨Z917,Z2230,Z4019,Z917⟩,⟨Z1226,Z2647,Z1226,Z1226⟩⟩,⟨⟨Z329,(R u98 Z1735 98),Z3113,Z329⟩,⟨Z603,Z2046,Z3771,Z603⟩,⟨(R u82 Z1007 82),Z2265,Z4110,(R u82 Z1007 82)⟩,⟨(R u121 Z1277 121),(R u117 Z2730 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1393 u95 95) u123 123),(R u127 (R u117 Z2834 117) 127),Z88⟩,⟨Z402,(R u98 Z1837 98),Z3378,Z402⟩,⟨Z788,(R u34 Z2137 34),Z3881,Z788⟩,⟨(R u82 Z1121 82),(R u127 Z2425 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z185,Z1436,(R Z2906 u128 128),Z185⟩,⟨Z455,(R u98 Z1942 98),Z3561,Z455⟩,⟨Z821,Z2203,Z3938,Z821⟩,⟨Z1202,(R Z2487 u128 128),Z1202,Z1202⟩⟩,⟨⟨Z275,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u121 Z2994 121),Z275⟩,⟨Z547,Z2014,Z3686,Z547⟩,⟨Z951,Z2242,Z4038,Z951⟩,⟨Z1230,Z2680,Z1230,Z1230⟩⟩,⟨⟨Z336,Z1746,(R (R Z3122 u123 123) u128 128),Z336⟩,⟨Z615,Z2053,Z3823,Z615⟩,⟨(R u82 Z1011 82),Z2269,Z4135,(R u82 Z1011 82)⟩,⟨(R u18 Z1297 18),(R u117 Z2739 117),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1404,(R u127 (R u117 Z2843 117) 127),(R u65 Z118 65)⟩,⟨(R u1 Z414 1),(R u98 Z1841 98),Z3437,(R u1 Z414 1)⟩,⟨Z792,(R u98 Z2152 98),Z3903,Z792⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2457 u47 47),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),Z1440,(R Z2911 u128 128),(R Z191 u66 66)⟩,⟨Z497,(R u98 Z1950 98),Z3578,Z497⟩,⟨(R Z825 u79 79),(R Z2217 u123 123),(R (R Z3964 u15 15) u79 79),(R Z825 u79 79)⟩,⟨Z1213,(R (R Z2616 u55 55) u59 59),Z1213,Z1213⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1629 u31 31) u64 64),(R u126 Z3004 126),(R Z298 u66 66)⟩,⟨(R Z559 u79 79),Z2020,Z3724,(R Z559 u79 79)⟩,⟨(R Z964 u81 81),Z2254,Z4048,(R Z964 u81 81)⟩,⟨Z1235,Z2691,Z1235,Z1235⟩⟩,⟨⟨(R Z350 u79 79),Z1780,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z350 u79 79)⟩,⟨(R u93 Z652 93),Z2057,Z3831,(R u93 Z652 93)⟩,⟨(R (R (R Z1048 u17 17) u29 29) u53 53),Z2329,Z4163,(R (R (R Z1048 u17 17) u29 29) u53 53)⟩,⟨(R u82 Z1322 82),(R (R u117 Z2750 117) u125 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1424,(R u127 Z2850 127),(R u65 Z128 65)⟩,⟨(R u65 Z440 65),(R u117 Z1894 117),Z3521,(R u65 Z440 65)⟩,⟨Z796,(R u98 Z2161 98),Z3914,Z796⟩,⟨(R Z1180 u95 95),Z2462,(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),Z1444,(R u121 Z2958 121),(R u65 Z225 65)⟩,⟨Z512,Z1990,Z3616,Z512⟩,⟨(R u82 Z906 82),(R Z2221 u123 123),(R (R Z3972 u15 15) u79 79),(R u82 Z906 82)⟩,⟨Z1222,(R Z2642 u123 123),Z1222,Z1222⟩⟩,⟨⟨Z310,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z3093 u59 59) u64 64),Z310⟩,⟨Z585,Z2041,Z3761,Z585⟩,⟨(R u18 Z973 18),Z2258,Z4075,(R u18 Z973 18)⟩,⟨(R u93 Z1267 93),(R Z2696 u114 114),(R u93 Z1267 93),(R u93 Z1267 93)⟩⟩,⟨⟨Z360,(R Z1794 u97 97),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z360⟩,⟨Z704,Z2061,Z3849,Z704⟩,⟨(R u93 Z1063 93),(R u126 Z2369 126),(R u93 Z1063 93),(R u93 Z1063 93)⟩,⟨(R u82 Z1334 82),(R u126 (R u117 Z2781 117) 126),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1389 u95 95) u123 123),(R u126 Z2793 126),(R u65 Z25 65)⟩,⟨Z399,(R u98 Z1828 98),Z3333,Z399⟩,⟨(R Z721 u94 94),(R u121 Z2106 121),Z3864,(R Z721 u94 94)⟩,⟨(R u82 Z1108 82),(R Z2377 u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z176,Z1430,(R (R Z2884 u55 55) u64 64),Z176⟩,⟨(R u65 Z449 65),(R u98 Z1936 98),Z3543,(R u65 Z449 65)⟩,⟨Z818,Z2197,Z3928,Z818⟩,⟨Z1190,(R Z2484 u128 128),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2965,(R u65 Z238 65)⟩,⟨Z541,Z2007,Z3632,Z541⟩,⟨Z935,Z2233,Z4025,Z935⟩,⟨Z1227,Z2652,Z1227,Z1227⟩⟩,⟨⟨Z330,(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),Z330⟩,⟨Z612,Z2047,Z3784,Z612⟩,⟨(R u82 Z1008 82),Z2266,Z4112,(R u82 Z1008 82)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u117 Z2732 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1394,(R u127 Z2837 127),(R u65 Z115 65)⟩,⟨Z403,(R u98 Z1838 98),Z3385,Z403⟩,⟨Z789,(R u98 Z2145 98),(R (R Z3897 u15 15) u79 79),Z789⟩,⟨(R Z1126 u94 94),(R (R Z2430 u79 79) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩,⟨⟨Z186,Z1437,(R Z2907 u128 128),Z186⟩,⟨Z486,(R u98 Z1943 98),Z3572,Z486⟩,⟨Z822,Z2207,(R (R Z3940 u15 15) u79 79),Z822⟩,⟨Z1210,Z2488,Z1210,Z1210⟩⟩,⟨⟨Z287,Z1512,(R u121 Z2995 121),Z287⟩,⟨Z548,Z2016,Z3716,Z548⟩,⟨Z952,Z2250,Z4041,Z952⟩,⟨Z1231,Z2682,Z1231,Z1231⟩⟩,⟨⟨Z342,Z1763,(R u126 Z3220 126),Z342⟩,⟨Z616,Z2054,Z3826,Z616⟩,⟨(R u82 Z1012 82),Z2271,Z4137,(R u82 Z1012 82)⟩,⟨(R u18 Z1303 18),(R u117 Z2745 117),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1413,(R u127 (R u117 Z2846 117) 127),(R u65 Z125 65)⟩,⟨(R u1 Z420 1),Z1850,Z3439,(R u1 Z420 1)⟩,⟨Z793,(R u98 Z2154 98),Z3906,Z793⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2458 u47 47) u64 64),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1441,(R u121 Z2946 121),(R u1 Z206 1)⟩,⟨Z498,Z1958,Z3579,Z498⟩,⟨(R Z828 u79 79),Z2218,(R (R Z3966 u15 15) u79 79),(R Z828 u79 79)⟩,⟨Z1214,(R (R Z2619 u55 55) u59 59),Z1214,Z1214⟩⟩,⟨⟨Z300,(R (R Z1631 u31 31) u64 64),(R u126 Z3010 126),Z300⟩,⟨(R Z560 u79 79),Z2021,Z3756,(R Z560 u79 79)⟩,⟨(R Z965 u81 81),Z2255,Z4067,(R Z965 u81 81)⟩,⟨(R (R (R Z1260 u17 17) u29 29) u57 57),Z2692,(R (R (R Z1260 u17 17) u29 29) u57 57),(R (R (R Z1260 u17 17) u29 29) u57 57)⟩⟩,⟨⟨(R Z351 u79 79),Z1781,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z351 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z2058,Z3832,(R (R Z666 u79 79) u109 109)⟩,⟨(R u93 Z1051 93),(R u45 Z2333 45),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u82 Z1323 82),(R (R u117 Z2751 117) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1425,(R u127 Z2852 127),(R u65 Z129 65)⟩,⟨(R u65 Z441 65),(R (R Z1900 u97 97) u109 109),Z3536,(R u65 Z441 65)⟩,⟨Z797,Z2170,Z3916,Z797⟩,⟨(R Z1181 u95 95),Z2463,(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1445,(R (R (R u121 Z2959 121) u123 123) u125 125),(R u65 Z231 65)⟩,⟨Z522,Z1993,Z3617,Z522⟩,⟨(R u82 Z907 82),(R Z2222 u123 123),(R (R Z3975 u15 15) u79 79),(R u82 Z907 82)⟩,⟨Z1223,(R Z2644 u123 123),Z1223,Z1223⟩⟩,⟨⟨Z316,(R (R Z1657 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),Z316⟩,⟨Z588,Z2042,Z3762,Z588⟩,⟨(R u82 Z997 82),Z2259,Z4077,(R u82 Z997 82)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z2697 u114 114),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩⟩,⟨⟨Z372,(R Z1795 u97 97),Z3317,Z372⟩,⟨Z706,Z2062,Z3854,Z706⟩,⟨(R u117 (R u93 Z1064 93) 117),Z2370,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u117 Z2782 117),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),(R u126 Z2794 126),(R u65 Z28 65)⟩,⟨Z400,(R u98 Z1829 98),Z3335,Z400⟩,⟨(R Z723 u94 94),(R (R Z2112 u97 97) u109 109),Z3866,(R Z723 u94 94)⟩,⟨(R u82 Z1109 82),(R u127 Z2414 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z177,Z1432,Z2895,Z177⟩,⟨(R u65 Z450 65),(R u98 Z1937 98),Z3555,(R u65 Z450 65)⟩,⟨Z819,Z2200,Z3929,Z819⟩,⟨Z1191,(R Z2485 u128 128),Z1191,Z1191⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R Z2990 u50 50) u57 57) u62 62),(R u65 Z239 65)⟩,⟨Z542,Z2008,Z3639,Z542⟩,⟨Z948,Z2235,Z4030,Z948⟩,⟨Z1228,Z2655,Z1228,Z1228⟩⟩,⟨⟨Z332,(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),Z332⟩,⟨Z613,Z2051,Z3787,Z613⟩,⟨(R u82 Z1009 82),Z2267,Z4115,(R u82 Z1009 82)⟩,⟨Z1288,(R u117 Z2733 117),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1400,(R u127 Z2840 127),(R u65 Z116 65)⟩,⟨Z404,(R u98 Z1839 98),Z3399,Z404⟩,⟨Z790,(R u98 Z2148 98),Z3900,Z790⟩,⟨Z1129,Z2435,Z1129,Z1129⟩⟩,⟨⟨Z187,Z1438,(R Z2909 u128 128),Z187⟩,⟨Z488,(R u98 Z1948 98),Z3575,Z488⟩,⟨Z823,Z2209,Z3957,Z823⟩,⟨Z1211,(R (R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53) u57 57),Z1211,Z1211⟩⟩,⟨⟨Z288,Z1606,(R u126 (R u121 Z2997 121) 126),Z288⟩,⟨Z554,Z2017,Z3721,Z554⟩,⟨Z960,Z2252,Z4044,Z960⟩,⟨Z1232,Z2683,Z1232,Z1232⟩⟩,⟨⟨Z345,Z1778,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z345⟩,⟨Z617,Z2055,Z3828,Z617⟩,⟨Z1021,Z2273,Z4139,Z1021⟩,⟨(R u18 Z1306 18),(R (R u117 Z2747 117) u125 125),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1421,(R u127 (R u117 Z2847 117) 127),(R u65 Z126 65)⟩,⟨(R u65 Z434 65),Z1852,Z3493,(R u65 Z434 65)⟩,⟨Z794,(R u98 Z2157 98),Z3909,Z794⟩,⟨(R Z1177 u95 95),(R (R Z2459 u47 47) u64 64),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨(R u1 Z213 1),Z1442,(R u121 Z2947 121),(R u1 Z213 1)⟩,⟨(R Z509 u66 66),(R (R Z1982 u47 47) u55 55),Z3613,(R Z509 u66 66)⟩,⟨(R u18 Z894 18),(R Z2219 u123 123),(R (R Z3969 u15 15) u79 79),(R u18 Z894 18)⟩,⟨Z1215,Z2633,Z1215,Z1215⟩⟩,⟨⟨Z303,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3071,Z303⟩,⟨(R Z564 u79 79),Z2031,Z3758,(R Z564 u79 79)⟩,⟨(R Z966 u81 81),Z2256,Z4070,(R Z966 u81 81)⟩,⟨(R u93 Z1262 93),Z2693,(R u93 Z1262 93),(R u93 Z1262 93)⟩⟩,⟨⟨(R Z352 u79 79),Z1782,(R (R u126 (R Z3229 u94 94) 126) u128 128),(R Z352 u79 79)⟩,⟨Z671,Z2059,Z3847,Z671⟩,⟨(R u93 Z1057 93),(R u126 Z2367 126),(R u93 Z1057 93),(R u93 Z1057 93)⟩,⟨(R u82 Z1328 82),(R (R u117 Z2752 117) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1427,(R (R Z2880 u55 55) u64 64),(R u65 Z130 65)⟩,⟨(R u65 Z443 65),Z1905,Z3539,(R u65 Z443 65)⟩,⟨Z815,(R (R Z2191 u47 47) u59 59),(R (R Z3919 u15 15) u79 79),Z815⟩,⟨Z1182,Z2465,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z232 65),Z1446,(R (R (R u121 Z2960 121) u123 123) u125 125),(R u65 Z232 65)⟩,⟨Z528,Z1999,Z3618,Z528⟩,⟨(R u82 Z910 82),Z2223,(R (R Z3977 u15 15) u79 79),(R u82 Z910 82)⟩,⟨Z1224,(R Z2645 u123 123),Z1224,Z1224⟩⟩,⟨⟨Z319,(R (R Z1658 u94 94) u128 128),(R (R Z3096 u59 59) u64 64),Z319⟩,⟨Z590,Z2043,Z3763,Z590⟩,⟨(R u82 Z998 82),Z2261,Z4105,(R u82 Z998 82)⟩,⟨(R u93 Z1273 93),(R Z2699 u114 114),(R u93 Z1273 93),(R u93 Z1273 93)⟩⟩,⟨⟨Z377,(R Z1796 u97 97),Z3321,Z377⟩,⟨Z715,Z2064,Z3858,Z715⟩,⟨(R u117 (R u93 Z1069 93) 117),(R u126 Z2371 126),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u117 Z2783 117),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
