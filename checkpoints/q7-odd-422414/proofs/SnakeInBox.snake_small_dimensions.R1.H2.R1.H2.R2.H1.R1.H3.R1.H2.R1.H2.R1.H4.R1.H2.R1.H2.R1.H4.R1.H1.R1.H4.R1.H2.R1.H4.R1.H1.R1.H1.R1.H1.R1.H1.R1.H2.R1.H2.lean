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
private def s2573450 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1687630) (lf 155655) (lf 155655)) (lf 1053944579064430763) (lf 62127843434513) (lf 16040911023)) (node (node (lf 113809185431691) (lf 128658296356966) (lf 113809185431691) (lf 113809185431691)) (lf 8855301943827497320616) (lf 119311441649815) (lf 136905573990584)) (node (lf 118209782145159) (lf 136901614297257) (lf 68725987057693) (lf 3277107)) (node (lf 106113677893777) (lf 1035945575865442438) (lf 1908841) (lf 3441009))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 132506252353737) (lf 1085498367919390896)) (node (lf 88520417992841) (lf 133603213598867) (lf 53332287332377) (lf 8389369917)) (node (lf 101715631349909) (lf 12550815914) (lf 139103053717661) (lf 3178821)) (node (lf 1368103) (lf 8560262142083443769480) (lf 1117020816129196200) (lf 3244411))) (node (node (node (lf 1006739467) (lf 136351925076026) (lf 1006739467) (lf 1006739467)) (lf 1071953480082866318) (lf 16309199059) (lf 134156727763122)) (node (lf 10134659219) (lf 1499191) (lf 136903762026649) (lf 3350935)) (node (lf 10537361547) (lf 1441187618913386528) (lf 123710025179345) (lf 3211601)) (node (lf 1035927981531660455) (lf 6241787981) (lf 129207851638955) (lf 131951059927056))) (node (node (node (lf 9887797121271134789642) (lf 133054732320846) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 97318524526737) (lf 14832836821) (lf 139104664330421)) (node (lf 117108525703317) (lf 35737953558581) (lf 14832722075) (lf 3178789)) (node (lf 990878240020267148) (lf 56630687948871) (lf 57731273252903) (lf 3539297)) (node (lf 15637881001) (lf 1504246261309063182) (lf 139104127639725) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 1917034) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 123709085573325) (lf 62129722499121)) (node (node (lf 113811198697611) (lf 138553901154406) (lf 113811198697611) (lf 113811198697611)) (lf 8855301943827363070096) (lf 999917878962176150) (lf 1024107)) (node (lf 963870386017198214) (lf 136901614280857) (lf 16980386013) (lf 3424567)) (node (lf 123705863905425) (lf 7047159881) (lf 136905372803303) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 128655075131446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417102) (lf 8855446076609906966728) (lf 7852679267)) (node (lf 97317584773261) (lf 1482805) (lf 66526963769369) (lf 139104597410012)) (node (lf 119307817394313) (lf 102816283967642) (lf 15101321431) (lf 3293509)) (node (lf 10847144907794660253702) (lf 129206509478091) (lf 59930564976683) (lf 3383707))) (node (node (node (lf 5033287691) (lf 123158187999296) (lf 5033287691) (lf 5033287691)) (lf 35737416622125) (lf 133605092909203) (lf 68727597867123)) (node (lf 10403111059) (lf 1396146124410372118) (lf 136903761928345) (lf 3547567)) (node (lf 837755303000948874) (lf 12953518240) (lf 123709890896033) (lf 3359063)) (node (lf 3288670247) (lf 14027432139) (lf 1062978719843958954) (lf 1245208))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 14832803989) (lf 1135043461982617780)) (node (lf 1237015) (lf 66524816023607) (lf 14161633435) (lf 3309861)) (node (lf 35736342732825) (lf 113812943986823) (lf 1612345298024710182) (lf 3342691)) (node (lf 58827831894059) (lf 8781650092566125297862) (lf 139104127393965) (lf 113260167282716)))) (node (node (node (node (lf 2617434119) (lf 2064508) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 132505178595529) (lf 1657386792259289136)) (node (node (lf 927837190414786698) (lf 138554169589866) (lf 927837190414786698) (lf 927837190414786698)) (lf 100617462112403) (lf 53332287348821) (lf 876603)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 16980353229) (lf 3350935)) (node (lf 1008894837687255184) (lf 15638012103) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 105565599039546) (lf 92919001325703) (lf 92919001325703)) (lf 97318524510351) (lf 8855446076609906933904) (lf 7718330419)) (node (lf 7674566190327676371080) (lf 7852236853) (lf 123709622509769) (lf 139104597410012)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 14967038159) (lf 3162443)) (node (lf 100616656707719) (lf 13893197963) (lf 131407546245347) (lf 100065222246416))) (node (node (node (lf 11476770955) (lf 133053792796736) (lf 11476770955) (lf 11476770955)) (lf 35737416622097) (lf 6241820755) (lf 136905641320661)) (node (lf 14161240211) (lf 100617327796375) (lf 9150562459341049888920) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 696397) (lf 1013431976446263456) (lf 3539287)) (node (lf 11879653543) (lf 14832771277) (lf 68727060930637) (lf 113259898847256))) (node (node (node (lf 918828891648401546) (lf 136353804124246) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751766673) (lf 48934106488855) (lf 1693419988130136120)) (node (lf 47832446984211) (lf 66524816023577) (lf 122060556288154) (lf 3162411)) (node (lf 53330676293661) (lf 127008023109831) (lf 131407143526599) (lf 3457383)) (node (lf 102815948431499) (lf 8781650092566125265038) (lf 16175194347) (lf 128653330300956)))) (node (node (node (node (lf 11208302727) (lf 131953073193006) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 132505178595473) (lf 132507057856689)) (node (node (lf 44531361898505) (lf 136355683172466) (lf 44531361898505) (lf 44531361898505)) (lf 133602810945683) (lf 53332287348761) (lf 8389566557)) (node (lf 119307280507029) (lf 9150449853405299277976) (lf 123709890928797) (lf 3473729)) (node (lf 1417385) (lf 14027399305) (lf 132506789159081) (lf 3506553))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 131403384971431) (lf 1522279351851835410) (lf 134706483585203)) (node (lf 7674638256168252833928) (lf 12416622741) (lf 119311441666201) (lf 3227907)) (node (lf 1269787) (lf 1581121) (lf 1585320401323098144) (lf 3440975)) (node (lf 127005875364007) (lf 1679437) (lf 130307900137643) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 123159127523406) (lf 11476885643) (lf 11476885643)) (lf 35737416572945) (lf 14564368595) (lf 134706483601589)) (node (lf 10182981059645284720658) (lf 828762948696850582) (lf 14967087307) (lf 3490073)) (node (lf 720662262378037388) (lf 1745101) (lf 15705358563) (lf 3440993)) (node (lf 12416589993) (lf 14832738445) (lf 139104396091627) (lf 128653061865496))) (node (node (node (lf 43433863536651) (lf 131956428636256) (lf 43433863536651) (lf 43433863536651)) (lf 132504104607913) (lf 1540278906820018198) (lf 136905641107641)) (node (lf 100615582834823) (lf 106115288719529) (lf 68725987057749) (lf 3440943)) (node (lf 53330676293649) (lf 1035945575865450695) (lf 8781695141208057757862) (lf 3244397)) (node (lf 129205167055019) (lf 62127843434573) (lf 16040943847) (lf 1425454))))) (node (node (node (node (node (lf 155659) (lf 1753174) (lf 155659) (lf 155659)) (lf 1053937981860438154) (lf 62128917192777) (lf 16040714415)) (node (node (lf 96216999387271) (lf 131956831289446) (lf 96216999387271) (lf 96216999387271)) (lf 8855234388183685070992) (lf 122609976533143) (lf 136904768684216)) (node (lf 819738705199775878) (lf 136901614297241) (lf 12839492372788570325020) (lf 3309875)) (node (lf 123705863938193) (lf 1646665) (lf 66528037642343) (lf 3457393))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 26941189316623) (lf 123709085524113) (lf 1085498367650955440)) (node (lf 97317584773263) (lf 837769598330101906) (lf 66526426865689) (lf 68727329366077)) (node (lf 119307817394325) (lf 12550815898) (lf 139103053652125) (lf 3195205)) (node (lf 56628003282983) (lf 1663051) (lf 1117024664621220008) (lf 3277179))) (node (node (node (lf 2885787659) (lf 138550948364346) (lf 2885787659) (lf 2885787659)) (lf 1071953480082833550) (lf 133604958691475) (lf 1099011914909499570)) (node (lf 10403094675) (lf 1396146674501828646) (lf 136904298930377) (lf 3449251)) (node (lf 12550643867) (lf 1441187618644951072) (lf 123710025179297) (lf 3162451)) (node (lf 1035923583082487942) (lf 5436448781) (lf 1071986469458690250) (lf 133050571571216))) (node (node (node (lf 86321394720907) (lf 136353267253326) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 16443449557) (lf 1135043461982863540)) (node (lf 954848893111279762) (lf 66524279136309) (lf 14967005387) (lf 3195173)) (node (lf 990879889489035404) (lf 12027736546106405347334) (lf 1612345848116297798) (lf 3228003)) (node (lf 15637749897) (lf 1504246261309030414) (lf 130307900154029) (lf 1277980)))) (node (node (node (node (lf 1204363) (lf 1966192) (lf 1204363) (lf 1204363)) (lf 3020251149) (lf 132505178595533) (lf 1657386792527921232)) (node (node (lf 113811198697607) (lf 131957099724906) (lf 113811198697607) (lf 113811198697607)) (lf 1466419) (lf 999917878962077846) (lf 1024059)) (node (lf 963870385950048390) (lf 106115288604825) (lf 15101304989) (lf 3473719)) (node (lf 123708011454617) (lf 5973286921) (lf 132506789404873) (lf 3309941))) (node (node (node (lf 9740205152083657170950) (lf 131953610063926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360113478899384334) (lf 8265082710607389065360) (lf 7852679251)) (node (lf 114910844559501) (lf 3557187605) (lf 123709622509781) (lf 16980541676)) (node (lf 119309428072601) (lf 35738222026781) (lf 15101321423) (lf 3342661)) (node (lf 100617059377319) (lf 15772262603) (lf 7181459531) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 126456722931776) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 16309182611) (lf 68727597867061)) (node (lf 12013723795) (lf 101717107957927) (lf 9150593986187843240136) (lf 3227913)) (node (lf 1286173) (lf 12953452704) (lf 1013431976714764496) (lf 3424599)) (node (lf 2751782921) (lf 14832738507) (lf 1071985919098699946) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 128657222615126) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 16443416725) (lf 2039929)) (node (lf 30238247673875) (lf 66524279136297) (lf 122060556353738) (lf 3326245)) (node (lf 53328528777241) (lf 127008023060679) (lf 131407277777123) (lf 3359079)) (node (lf 10994736881380184383498) (lf 8191291231262545068174) (lf 1080994218401956012) (lf 117658213859356)))) (node (node (node (node (lf 4764917767) (lf 105564793733166) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 114912858284177) (lf 132507192107185)) (node (node (lf 927837190414786694) (lf 133057014022256) (lf 927837190414786694) (lf 927837190414786694)) (lf 133602945179827) (lf 66526426882133) (lf 1702428836518248506)) (node (lf 84628054252200188107210760) (lf 7084382990303170461848) (lf 14832738461) (lf 3375425)) (node (lf 1008911880453062808) (lf 13490512009) (lf 128108608430249) (lf 3424633))) (node (node (node (lf 110511187370119) (lf 113262180548666) (lf 110511187370119) (lf 110511187370119)) (lf 131403519221931) (lf 8855446076609772716176) (lf 7718199347)) (node (lf 7674638247921714299016) (lf 12416622771) (lf 136904298930391) (lf 1958111)) (node (lf 7969822186296669536392) (lf 35738221912093) (lf 1843297) (lf 3244363)) (node (lf 127005875314855) (lf 129206509461643) (lf 131407546245323) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 136352327729216) (lf 10403045515) (lf 10403045515)) (lf 62126769446959) (lf 7852433491) (lf 136905641320629)) (node (lf 14161436819) (lf 828762948696850582) (lf 9150593986187843141784) (lf 3490065)) (node (lf 85837127663781805736280076) (lf 178126521466952) (lf 1859683) (lf 3244381)) (node (lf 12416524455) (lf 15906513101) (lf 68727060930605) (lf 117657945423896))) (node (node (node (lf 918828892453707914) (lf 138552827412566) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607917) (lf 1540279456911474758) (lf 1693419987324829752)) (node (lf 47832446984199) (lf 106115288719541) (lf 120960373571738) (lf 3309867)) (node (lf 35736342700049) (lf 118211393151111) (lf 131407143526567) (lf 3506535)) (node (lf 129205167038635) (lf 8781650092016033906830) (lf 16175194343) (lf 131951865233436)))) (node (node (node (node (lf 13355786375) (lf 136351119769646) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 132506252353741) (lf 132507057660081)) (node (node (lf 44533509398537) (lf 138554706460786) (lf 44533509398537) (lf 44533509398537)) (lf 102816619585683) (lf 66526426882121) (lf 8389566525)) (node (lf 101715631349911) (lf 1531963) (lf 139103322218701) (lf 3506497)) (node (lf 1482921) (lf 15638143177) (lf 136904835670185) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 128655343566906) (lf 110512261243017) (lf 110512261243017)) (lf 131403384971407) (lf 14430150867) (lf 133605898215603)) (node (lf 3422724115) (lf 16443187381) (lf 136903762043033) (lf 3285391)) (node (lf 102814874558611) (lf 35737953509409) (lf 1585320401323032608) (lf 3457359)) (node (lf 127005338427527) (lf 6241755211) (lf 131407411962059) (lf 123154966773776))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 62126769446953) (lf 14832804051) (lf 139104933028053)) (node (lf 86321931657363) (lf 101167352037526) (lf 14967087259) (lf 3522841)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 16242229475) (lf 3473761)) (node (lf 11879653513) (lf 15906480269) (lf 132507057873101) (lf 131951596797976))) (node (node (node (lf 43433863536647) (lf 133055940280416) (lf 43433863536647) (lf 43433863536647)) (lf 132503030800529) (lf 122610110882003) (lf 136904835801273)) (node (lf 118207768879239) (lf 106115288719513) (lf 53332555767837) (lf 3457327)) (node (lf 88521223381137) (lf 963883583378350214) (lf 1044962122311188646) (lf 3342701)) (node (lf 129204361715851) (lf 53331750412361) (lf 16040943823) (lf 1490998))))) (node (node (node (node (node (lf 141838208024582) (lf 1835104) (lf 141838208024582) (lf 141838208024582)) (lf 1053944578930204810) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 113809185431687) (lf 133056342933606) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497320592) (lf 999917878962176198) (lf 1121530463204868280)) (node (lf 963853893275631750) (lf 106115288703129) (lf 15101305045) (lf 3326259)) (node (lf 123708011454621) (lf 7047028807) (lf 66528037642281) (lf 3482023))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 11142049619144025096206) (lf 132505178546321) (lf 1085497268139327664)) (node (lf 114909770817679) (lf 1089971177462849682) (lf 66526963769417) (lf 14020088509751603462204)) (node (lf 119309428007061) (lf 12550750362) (lf 9298167940976408625308) (lf 3227973)) (node (lf 56628540203047) (lf 1486246156249423882) (lf 1925227) (lf 3391869))) (node (node (node (lf 5033271307) (lf 113262583201856) (lf 5033271307) (lf 5033271307)) (lf 1071952929991475342) (lf 16309215443) (lf 133605831098546)) (node (lf 12013707411) (lf 1396146674501828630) (lf 123709622395033) (lf 3482023)) (node (lf 12550627475) (lf 106115288670369) (lf 123709890961617) (lf 3293523)) (node (lf 1035927981128999046) (lf 7315628109) (lf 1071986469458690218) (lf 136349106503696))) (node (node (node (lf 95118293049483) (lf 138552290541646) (lf 95118293049483) (lf 95118293049483)) (lf 106114751783081) (lf 14564368533) (lf 1117027414004367540)) (node (lf 954862087250813074) (lf 35737953558569) (lf 14967005339) (lf 3227941)) (node (lf 1318945) (lf 118211393167559) (lf 1612345848116297766) (lf 3260771)) (node (lf 8560118009301034123400) (lf 1504245711217672206) (lf 139104396091597) (lf 102265050841116)))) (node (node (node (node (lf 9799024774) (lf 1982578) (lf 9799024774) (lf 9799024774)) (lf 7315234859) (lf 114912858316945) (lf 1657386792527921200)) (node (node (lf 783705509597364358) (lf 133056611369066) (lf 783705509597364358) (lf 783705509597364358)) (lf 11289920815357093109778) (lf 999917328870719638) (lf 942187)) (node (lf 1253401) (lf 136902151184553) (lf 16980353237) (lf 3506487)) (node (lf 123708011454609) (lf 14027399367) (lf 132506789404841) (lf 3342709))) (node (node (node (lf 84122371432583) (lf 136351656640566) (lf 84122371432583) (lf 84122371432583)) (lf 1360112928808026126) (lf 8855378520966094717072) (lf 7852679219)) (node (lf 114910844690577) (lf 7852171315) (lf 136903762043093) (lf 16980541660)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 1827031) (lf 3162439)) (node (lf 96218610196615) (lf 13758980235) (lf 7181459499) (lf 1179664))) (node (node (node (lf 9597722763) (lf 128655746220096) (lf 9597722763) (lf 9597722763)) (lf 35737416622121) (lf 1089988771796639890) (lf 13724936101522781667380)) (node (lf 14161207443) (lf 101717107957911) (lf 8265118743802991411352) (lf 3244301)) (node (lf 51131384569877) (lf 106115221553312) (lf 1013431976714764448) (lf 3473751)) (node (lf 7046832169) (lf 15906480331) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 9003002018649834406036) (lf 1693419988130267224)) (node (lf 30238247673863) (lf 66524279136281) (lf 999920077649821850) (lf 3162407)) (node (lf 35736342732817) (lf 118210990497927) (lf 128108608643239) (lf 3408231)) (node (lf 102816082665643) (lf 8781587041621250719886) (lf 1135037413930401964) (lf 123155772080156)))) (node (node (node (node (lf 9597689991) (lf 113261375242286) (lf 9597689991) (lf 9597689991)) (lf 11611234445) (lf 132506252353743) (lf 132507191877809)) (node (node (lf 927837190347636870) (lf 136355548954736) (lf 927837190347636870) (lf 927837190347636870)) (lf 102816485367955) (lf 53332287348809) (lf 2072701)) (node (lf 88520954929301) (lf 9150449853405433594024) (lf 16980353181) (lf 3408193)) (node (lf 1008911880453062800) (lf 14564335817) (lf 136905372803273) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 131403519221927) (lf 1728595) (lf 134706483716307)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 123709622509721) (lf 1949918)) (node (lf 7969822190145161576584) (lf 68723839311917) (lf 1585320401323098192) (lf 3342667)) (node (lf 127004935774343) (lf 15772246155) (lf 131407546245291) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 138551351017536) (lf 11476787339) (lf 11476787339)) (lf 62125695688721) (lf 7852499029) (lf 139104664576213)) (node (lf 7748434236364146507923) (lf 101167352135846) (lf 9150593986187708924056) (lf 3522833)) (node (lf 121506840682651) (lf 1679561) (lf 194621209395299) (lf 3318163)) (node (lf 11342766217) (lf 14027432077) (lf 13429734148749316948012) (lf 123155503644696))) (node (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 132503030833297) (lf 1540279456911474710) (lf 136905641238745)) (node (lf 100615582834835) (lf 101717107974297) (lf 122059885199514) (lf 3326251)) (node (lf 53328528744465) (lf 127007486173319) (lf 1071984270166999238) (lf 3539303)) (node (lf 129204227498123) (lf 1712209) (lf 16175194319) (lf 136349911810076)))) (node (node (node (node (lf 10134610055) (lf 102266795671606) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 123709085556881) (lf 1085498367919587536)) (node (node (lf 82209907429036952849072140) (lf 138555109113976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133603213631667) (lf 66526426882073) (lf 8389501021)) (node (lf 119307817394327) (lf 4094124075) (lf 123709890863261) (lf 3522881)) (node (lf 1482925) (lf 14564270217) (lf 1117024664621465768) (lf 3187075))) (node (node (node (lf 756688309946753158) (lf 131953878499386) (lf 756688309946753158) (lf 756688309946753158)) (lf 792729753094504590) (lf 133605092925651) (lf 134156727894226)) (node (lf 3422740499) (lf 16443154581) (lf 136904298930389) (lf 3293443)) (node (lf 10537361555) (lf 1441187618913452080) (lf 1585320401054597152) (lf 3490127)) (node (lf 127005875298439) (lf 7315497035) (lf 131407411962027) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 62126769446929) (lf 16443416787) (lf 139104933028021)) (node (lf 117108257235091) (lf 100617260679318) (lf 14832787659) (lf 3391773)) (node (lf 990879889489084564) (lf 1630279) (lf 16242262243) (lf 3490145)) (node (lf 15637815465) (lf 1695823) (lf 132507057873069) (lf 133051108442136))) (node (node (node (lf 9961593089371192508422) (lf 136354475212896) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132504104607889) (lf 119311441748167) (lf 136905574121688)) (node (lf 118209782161559) (lf 136902151184567) (lf 68725987057741) (lf 3506479)) (node (lf 106113677893785) (lf 1035941177416278150) (lf 1071984270166769830) (lf 3285391)) (node (lf 129205167022219) (lf 62128917192783) (lf 16040943791) (lf 1523770))))) (node (node (node (node (node (lf 1138823) (lf 1884262) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 8855301943827497287824) (lf 8191327264458147414166) (lf 1024115)) (node (lf 963870386017198226) (lf 136902151184565) (lf 15101305037) (lf 3359031)) (node (lf 106113677861009) (lf 7047094345) (lf 13282196222757367775272) (lf 3506545))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417126) (lf 132506252353681) (lf 1990771)) (node (lf 97316510998665) (lf 1089973376486105234) (lf 53332287234073) (lf 139104664527069)) (node (lf 101715631349897) (lf 102816283967642) (lf 1843423) (lf 3260741)) (node (lf 56628003266567) (lf 13893214411) (lf 7315742763) (lf 3416479))) (node (node (node (lf 2885804043) (lf 117660629778496) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 14430134419) (lf 2007157)) (node (lf 14161191059) (lf 1396146674501730326) (lf 136904298930329) (lf 3514795)) (node (lf 12550627467) (lf 12953518256) (lf 123709890961569) (lf 3342675)) (node (lf 1384489) (lf 6241755149) (lf 1071986469458493610) (lf 138548129792016))) (node (node (node (lf 112710479093899) (lf 123159664394326) (lf 112710479093899) (lf 112710479093899)) (lf 97318524493969) (lf 16443482325) (lf 1135041812513849524)) (node (lf 954862087519248530) (lf 35737953558553) (lf 14966939803) (lf 3260709)) (node (lf 18143888220177) (lf 127007486189767) (lf 1612345848116068390) (lf 3309923)) (node (lf 1400875) (lf 131405532684431) (lf 139104396091565) (lf 105563585773596)))) (node (node (node (node (lf 1543626759) (lf 2031736) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 123709085573321) (lf 1657386792527724592)) (node (node (lf 927820697673220230) (lf 136355146301546) (lf 927820697673220230) (lf 927820697673220230)) (lf 102816619602099) (lf 1777753) (lf 942139)) (node (lf 48932092846089) (lf 136902151184537) (lf 14832803997) (lf 3522871)) (node (lf 864779649611399312) (lf 14564270279) (lf 136904835915977) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 138550679928886) (lf 110510650499207) (lf 110510650499207)) (lf 97318524510375) (lf 8855446076609906966672) (lf 64329148424243)) (node (lf 6493974569610265067656) (lf 7852204085) (lf 119311441764505) (lf 16980476124)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 1827023) (lf 3342663)) (node (lf 127005338443943) (lf 15772278987) (lf 7181262891) (lf 95667175669776))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (lf 62125695688745) (lf 1744981) (lf 139104933028083)) (node (lf 12013756563) (lf 101717107859607) (lf 9150593986187843240088) (lf 3293453)) (node (lf 51131384569869) (lf 106115221553312) (lf 1013431976714698912) (lf 3490135)) (node (lf 7046766601) (lf 13758980237) (lf 68727060930667) (lf 105563317338136))) (node (node (node (lf 918820095555379338) (lf 133055269191766) (lf 918820095555379338) (lf 918820095555379338)) (lf 132503030849681) (lf 1761367) (lf 1693419988130267192)) (node (lf 47832447000599) (lf 35737953542169) (lf 122060556353690) (lf 3211559)) (node (lf 53328528777233) (lf 127007083520135) (lf 131407277777063) (lf 3424615)) (node (lf 129204361732267) (lf 8781650092566125297806) (lf 1135039063399170220) (lf 126454307012636)))) (node (node (node (node (lf 10134560903) (lf 123156980039726) (lf 10134560903) (lf 10134560903)) (lf 15906218155) (lf 123709085573265) (lf 132507057856721)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 133603213615283) (lf 66526963769431) (lf 8389566573)) (node (lf 101715094462613) (lf 9150418326558640242840) (lf 139103322218709) (lf 3440961)) (node (lf 160532187676712) (lf 15638077641) (lf 136905372803241) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 96218744414351) (lf 47834460741651) (lf 134706483716275)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 136903762043081) (lf 3162371)) (node (lf 7969822190145161560200) (lf 68723839311901) (lf 12986944727638820388896) (lf 3359055)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 130307900334251) (lf 113259361976336))) (node (node (node (lf 13624270987) (lf 117661569302606) (lf 13624270987) (lf 13624270987)) (lf 62126769446957) (lf 7852433429) (lf 139104664576181)) (node (lf 29139004497941) (lf 101167352135830) (lf 14967087315) (lf 3277077)) (node (lf 121506840682645) (lf 1745097) (lf 133606435250403) (lf 3375457)) (node (lf 15637749927) (lf 15906611405) (lf 13429788191944845393964) (lf 126454038577176))) (node (node (node (lf 43433863553039) (lf 128657893703776) (lf 43433863553039) (lf 43433863553039)) (lf 106114751733905) (lf 1540279456911376406) (lf 136905641238713)) (node (lf 118207768879251) (lf 136901614297269) (lf 1810525) (lf 3359023)) (node (lf 53330676293657) (lf 127008023044231) (lf 1071984270166999206) (lf 3342697)) (node (lf 102816082649227) (lf 53331750412365) (lf 16175194287) (lf 138548935098396)))) (node (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 1062946280693907596) (lf 132505178579089) (lf 1085498367919587504)) (node (lf 82209907429036952849072136) (lf 133602945163411) (lf 66526963769429) (lf 8389500989)) (node (lf 101715094462601) (lf 102816351084699) (lf 139103322218653) (lf 3547567)) (node (lf 12081004712) (lf 15638012041) (lf 1080992019110232232) (lf 3219847))) (node (node (node (lf 900812294115631238) (lf 133053390143546) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082866342) (lf 118211795902611) (lf 134156727894194)) (node (lf 5570224147) (lf 1098979476296319124) (lf 123709622493337) (lf 3326211)) (node (lf 102814874558603) (lf 1441187618913452064) (lf 123710025212065) (lf 3539279)) (node (lf 819750800968704134) (lf 5167996941) (lf 131407411765419) (lf 128652524994576))) (node (node (node (lf 9887797121270329483274) (lf 131955220676686) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 106114751783085) (lf 14295916693) (lf 136905641074869)) (node (lf 99516339658901) (lf 1515577) (lf 14832787611) (lf 3522845)) (node (lf 990879889489084556) (lf 47834058006599) (lf 1892455) (lf 3514795)) (node (lf 12416524425) (lf 1504246261309063238) (lf 139104127639757) (lf 136349643374616))) (node (node (node (lf 96216999387275) (lf 138553498501216) (lf 96216999387275) (lf 96216999387275)) (lf 7084346957107568115856) (lf 122610110881943) (lf 136905574121656)) (node (lf 118209782145171) (lf 101717107875993) (lf 53332555702301) (lf 3522863)) (node (lf 123705863938201) (lf 1035945575462789254) (lf 1071983720075411622) (lf 3375473)) (node (lf 837765199746654346) (lf 53331750412305) (lf 16040911055) (lf 1572928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205a44fc4450909 0x204a450c7bb04aa 0x1ed2409c25504ba 0x1ebe40987af04a6) (w 0xd6a409c3fd07bd 0xe341f748a3872a 0x3ec00648a587e6 0x22a63d78610914f)) (q (w 0x1c4c455c7a90ed5 0x22be3ca86f8915b 0x22c643a858310f9 0x232459c7a90e25) (w 0x7f400648b580aa 0x22e620683ee916f 0x1dc433786c50f2d 0x1c76364871c8f2f))) (q (q (w 0x12a43e448bb8686 0x203a45fc80f117b 0x1e543c948c18b06 0x19bc462c7171187) (w 0x1e02464c343118f 0x1352465c7930f2a 0x155c2ba48cd872a 0x2346224800c919f)) (q (w 0x1bda469c4b906b5 0x1e543ac48d58f52 0x14f446cc79311af 0x19b246ec67111b7) (w 0x1ea43c848df8b06 0x1b0c3c9867091c3 0x1e4e45587908d87 0x238e40584050f59)))) (q (q (q (w 0x65c39487550dd1 0x1b143b848e586a6 0x1bde45986f68ee3 0x13aa459c8e10e0d) (w 0x1e5c2b248e1875e 0x239e0eb85a28f2f 0xfc4474c3c91145 0x23b63d4877e91d7)) (q (w 0x1036206841306b5 0x19c2477c29f05ad 0xd542d148f191b2 0x1c943c7877891e7) (w 0x1b4a47ac3530bae 0x912369c7870ebe 0x69411348f783f2 0x23ee0f3832491f3))) (q (q (w 0x23f607c81b705b5 0x23fe27586350b85 0xd0a480c8d50efd 0xcac3f9490384a6) (w 0x1fe40fc87fc920b 0x242607d848a920f 0x22a2475c8eb07e5 0x7a411448a98b06)) (q (w 0x32485c7f90ffa 0xba4161490d8542 0x244615d8668921f 0x93e12785850c19) (w 0x16161c683950915 0x18323b5c8ed0ed5 0x171a489c6731196 0xa8a48ac24100ae))))) (q (q (q (q (w 0x85c35549178566 0x246e2ec861c9233 0x23a248ec5d90b8d 0x15342a7891f88b2) (w 0x248629384f109de 0x1902491c4bb0d05 0xc140cf49258c9e 0x24a617f812c924f)) (q (w 0x1c6c495c75f0eb9 0x1cea497c53b125b 0x9e41a6473b8f0a 0x24c621085508f0b) (w 0x1bf439ec75f0e79 0x4f40a0800c9267 0x4ec09f800c926b 0x24e6207835a926f))) (q (q (w 0x15342a8851b0a2e 0x24f61b883e89277 0x153a49cc5071271 0x12fc1ad851b0812) (w 0x24fe295893b098a 0x250628d851706b5 0x250e357821b0695 0x13c24a2c30b124d)) (q (w 0x234a4a3c511074e 0x6e411f48d3895e 0x252e49683409293 0xed44a6c44b0019) (w 0x1bee36286fa929f 0xd6a4a8c7190456 0x1ea438349538812 0x255645982c68e0f)))) (q (q (q (w 0x1c4a4abc8c50ce1 0x256e16389598e0e 0x1d2a363c6c70e19 0x1ea43a4495d8f2a) (w 0x1bfa4afc7910e93 0x1bfe11586c98d92 0xd6a4b0c25f0695 0x125c40749638a22)) (q (w 0x1d5a4b3c80512cb 0x1e9c3d249698e92 0x25ae0eb819e8f4b 0x209442482e910f9) (w 0x25be12f819e92db 0x1b9c14686bb0e01 0x1b9e39083528d77 0x1b060cb86c10dd5))) (q (q (w 0xc92375c64f0d01 0x9944b74701828e 0xd1c10983208e43 0x1a0c329896a92df) (w 0x164190496b8d02 0x23543ab49718646 0x324bac22b12e7 0x111c244497783ee)) (q (w 0x25ee0fc823e92f3 0x1ad24bec1f90b8d 0x9b41a3497f8c06 0x260e1d8800c9303) (w 0x324c2c64f0c7d 0x155c2e2498780b2 0x262e4a883409313 0x1cda4c6c52b0d69)))))) (q (q (q (q (q (w 0x263e3ab87a98f52 0x123c23b499187c6 0x202c21089409327 0x193c33e49959022) (w 0x26662f28620932f 0xd2a384c8af0e11 0x62c1a448af84e6 0x13aa4cec2fb1337)) (q (w 0x18042be499f8762 0x6e412249a18372 0x203414e87fc9347 0x269640886870d16) (w 0xcb6196832b0fed 0x1fde41c832b0fdd 0x39a4d3c5830acd 0x7dc12049a9856a))) (q (q (w 0x187c1cb85a09357 0xa3c19049ad8c42 0x3d414d82d6935f 0xe541cd86229363) (w 0x26d636287829367 0x26de02d85c70ab9 0x19ca4dcc3d30bdd 0x67418b49bb9196)) (q (w 0x33c15249bd8332 0x270619089bf864a 0x17b24e1c9010c19 0x2716311861f07a6) (w 0x271e0cc819d0629 0x324e4c1d30381 0x273604289cb8102 0xfca4e7c6211015)))) (q (q (q (w 0x7841d049d186e6 0x2756159832293a7 0x67a4ebc213033d 0x1c2411649d983b2) (w 0x1b843ce86b693b7 0x203a35bc197000a 0xd02324c8110c92 0xdfa37bc2290dee)) (q (w 0x22cc33949dd871a 0x27741f749df858e 0x84c10249dd87e6 0x14924f0c2450486) (w 0xba43ef49e388b6 0x173c40549e585ce 0x27a6208835a93cf 0x19c24f5c0c90019))) (q (q (w 0x6942b449ed85da 0x16402d85ca93df 0x27ce1d783f293e3 0x187c31083970855) (w 0x15402b85ca93eb 0x27e6174834293ef 0x27ee20282550c21 0x17124fec5830ce5)) (q (w 0x23b439b49ff8bb2 0x1e0c36287188e6f 0x1ab23c1c3430d8b 0x176435448ed8c8e) (w 0x280e17487fe9403 0x13ac4b1c50d12c5 0x281e4e18228940b 0x28260a2844709e9))))) (q (q (q (q (w 0xb12505c4630cc9 0x283e19f8a0d92b2 0x121e46980f7090d 0x23b2508c4df0649) (w 0x5142774a1389ee 0x285e0e88240942b 0x113250cc6470d55 0xbe41a34a1b88ba)) (q (w 0x287e30d85ea943b 0x1872510c5cd0d5d 0x24041144a238b16 0x289e0d282c2944b) (w 0x1d0a514c4670d5d 0x1e7439847438f3a 0x24e628289388e63 0x206640c82510f81))) (q (q (w 0x2062515c22104a6 0x1d243bf48198f5e 0x28be1768852945b 0x28c625883650915) (w 0x183a519c44509e9 0x1e543b745cf8b9e 0x1e564e1822a8edf 0x270e2ff837107e5)) (q (w 0xd6a49ec5ff1279 0x25543374a358a0e 0x8c013848c92ab 0x28e6230835a946f) (w 0x28ee1e885850912 0x168248fc91f0915 0x168630e862103ba 0x28f6231839d06b5)))) (q (q (q (w 0x28fe25584b106b5 0x89a520c3730919 0x130c1ad4a438e12 0x291e0cc8318948b) (w 0x19c2524c5051469 0x6641424a4b893a 0x16043414285850e 0x1a040f0859e850f)) (q (w 0x7743414a4d8cfa 0x103e2078952949f 0x70a4a9ca250c1d 0x294616b8a2583a6) (w 0x17f42ac4a5385ba 0x1940ac4a558c02 0x296652a863e94af 0xd2c1a481d9062d))) (q (q (w 0x2976210835a94b7 0x153252fc29d05b9 0x1344530c55107a2 0xca2531c35506b2) (w 0xe542a64a65853a 0x118c3544a678a9e 0x29ae2cd867c94d3 0xdea01cc03906b5)) (q (w 0x252c29c4a6d871e 0x29be202853c9297 0x67a538c75f0f0d 0x11142444a7383a6) (w 0x14441d584f094eb 0x2426469890894ef 0x13bc53cc4670c79 0xebc1f44a7b8882))))))) (q (q (q (q (q (q (w 0x126429c4a7d8bf6 0x2a0628486ac94ff 0x2a0e33e81e10d01 0x2a16246838f0911) (w 0x65a543c9590685 0xab431686bb8d76 0xf441ec80b29513 0x26262fc89889517)) (q (w 0x2a3607f81010019 0x13ba547c4630cd1 0x19121e5c4f50796 0xa4416b4a91853a) (w 0x63420e854e9527 0xe5c1c6857c952b 0x13ac02d83b6952f 0xcdc19f4a9989de))) (q (q (w 0xadc31c86649537 0x255e4ab833e953b 0x152c2a681830859 0x14f254fc35906ae) (w 0xd22550c47712d2 0x12fc1ad4aa382fa 0x12f45224aa5898a 0x297620d8a5c948b)) (q (w 0xc82553c05d076d 0x236c3394aa9856e 0x123246dc5830952 0x912555c53106e2) (w 0xfba50bc603142e 0x170a556c05b00a6 0x29c43ae4aaf8bbe 0x67c2f086688ebb)))) (q (q (q (w 0x14f44c783de94e3 0x1b1e363874e9563 0x17740cf4ab3858a 0x2ade186819e956b) (w 0x1d2e3a588d70a71 0x299246bc3fd0c15 0x16342bb4ab983fa 0x2af61fd853c9577)) (q (w 0x70a55fc2770699 0x85c0ff4ac183a2 0x2b1616f89569587 0x2b1e0d882ff05b5) (w 0x2aea395c72b06a5 0x2aee0cf85ef036a 0x172a564c18b127d 0x2a82565c5ef042e))) (q (q (w 0x158a566c0ef02ee 0x160c1fe860b0ed6 0x1d3e3af874e959f 0x2a6a568c1fd1219) (w 0x1c3a569c7610e3a 0x94244470f8e3e 0x841f44ad5890a 0x741f94ad787de)) (q (w 0x14d256cca4106e6 0x182a56dc60b0eba 0x2b761fe88130e6e 0x2b7e56a837d0909) (w 0x2b861f48ad706fd 0x70a571c3fd0c1d 0x2b9616a82d70046 0x182c516ca2d08e5))))) (q (q (q (q (w 0x1932573c3fd06c2 0xf4c2a542af855e 0xc040cf4ae987ae 0x2bb60ec82da95d7) (w 0x2bbe3ac895d08e9 0x1a0a578c2f905a9 0x2bce2c8857703a6 0x2bd61ad85e3033d)) (q (w 0x15da57bc2b3033d 0x18fa57cc5910366 0xd4a57dc6530526 0x9c1bd47258e4a) (w 0x2bfe2ba8afd8aee 0x239e2ba88e70afd 0x1aa2580c5890cf9 0xe8c2e34b038c9e))) (q (q (w 0x141c2754b0583ce 0x75c2cf4b078756 0x194c14986409613 0x11dc4b485349617) (w 0x1ca63948352961b 0x19a2587c3ab09d5 0x2c4631e8645056e 0x19b247ac21111e9)) (q (w 0x107c3104b1391b2 0x2c5e0a384f4962b 0x11b258cc5f10b41 0x1434354446d81c2) (w 0x2b4e56985389637 0x2c7633988c5067d 0x2c7e32a85170d51 0x2c862a784610aa1)))) (q (q (q (w 0x1aa2591c4f70a69 0xd844094b259282 0x2ca6065800c964f 0x1872595c3710909) (w 0xb9c1a14b2d8b12 0xb5c01182d4965f 0x2cce17e86809663 0x251a4d4c0c51351)) (q (w 0x14b451949478a5e 0x24f6298893c9467 0x267a40cc3391031 0x14c4520499f8a5e) (w 0x28c62948a309483 0x2382563c0f9158d 0x14ac49d48e18a5e 0x2a7e28c8a9e9277))) (q (q (w 0x12566c4991599 0x1afc00246bd8d7a 0x1635c80048d7f 0x65a35cc6e1032d) (w 0x1b940cb46e18dc6 0x65e37481968dc7 0xd4a372c72306a5 0x1e8434943538e4e)) (q (w 0x1a4e3d186928dd3 0x1b6236ec7a70db9 0x1c7c36a46d98ebe 0x1b6e38f86da8dab) (w 0x1cb236fc71f0dbd 0x1e74376471f8f3a 0x1bc63ce86f08ddb 0x1b92370c79f0dc1)))))) (q (q (q (q (q (w 0x1e3c3b146e58f3e 0x1b2e3c786ca8e47 0x1b8a002c78f0009 0x1e3c39246e38f1e) (w 0x1c9e3be87648e4b 0x1b3a1a9c77d06a5 0x1d543a246cf8eaa 0x1af63aa86bc8e5b)) (q (w 0x1bd2394c7550e51 0x1c4438246f58e22 0x1afe38886be8e0b 0x287a388c45d1539) (w 0x1644db474587a6 0x1d7e0de82a28eab 0x18823b1c32b067d 0x164101476587ae))) (q (q (w 0x240668a528efb 0x1e7606883228f1f 0xd043cfc6c50c1d 0x1e8e13c819e8f43) (w 0x1e9e338895f08e9 0x2b824dbc2730f45 0x17942d04a1f874e 0x29e622d8a788b43)) (q (w 0x2a7631f845d0c89 0x17b2570c5f30d69 0x17b630e86230436 0x1da219ac3350d81) (w 0x60c2a747698d7e 0x2cde28e841d166b 0xd0c462c8c50ce5 0x187412385811673)))) (q (q (q (w 0x6f40064b3b8c42 0x2cfe2f286ae967b 0x32546ca8d0919 0x74416a4b4186ee) (w 0x2d1614e83229687 0x2ada3d3c0ef0f4d 0x1cdc1ef4ab7860e 0x17342e14b478c16)) (q (w 0x2d2e22e86ac9693 0x170a5a6c2170bdd 0x3bc23a4b4f9596 0x2d4e00f800c96a3) (w 0x19c23d3c2ed0f4d 0x1d245aac79111da 0x2d6607c800c96af 0x14ac5adc5fb0d69))) (q (q (w 0x2d7e32d86ac96bb 0x13aa5b0c65b0d51 0x2d3a5b1c4350746 0x1b143084b4f875e) (w 0x34c3c746c58686 0x2d9614583228f1f 0x12325b3c2fb1545 0x5c44a54b698042)) (q (w 0x2db64b4847296d7 0x2dbe290852306b5 0x67a534c46114d1 0x17525b8c27b04ea) (w 0x162c2ba45d58ef2 0x2dce15b83228ef3 0x15d25bac27d0695 0xe3430e4b778aba))))) (q (q (q (q (w 0xe5c30f4b798722 0x1cb43b34b7b8c42 0x233e2fc88ce8e5b 0x170a5bec5571621) (w 0x2e062fc8b7f8aae 0x18f2157c2af0ce5 0x19b25c1c655087a 0x195c31f42af855e)) (q (w 0x12400786be970b 0x10e25c3c3e307be 0x2e262398477017e 0x2fc21c8b870e8d) (w 0xeda05fc47308ee 0xa4c0cf4b8b879a 0x1c943a98502971b 0x176c1d585c28a07))) (q (q (w 0xddc07d848c8ea7 0xf7c02483a4971f 0xf3c0584b9187c6 0x246e2f8891a879f) (w 0x182c30883c511e9 0x1b043bb43c58b06 0x23d649685388eef 0x5045194b93867e)) (q (w 0x51c1da84f2972b 0x2e664d48132972f 0x2e6e2bf83910aed 0x2e7635686390645) (w 0xc8a577caef0a71 0xcac5b54b9f8286 0x2e8e5bc84849743 0x2e961ca839b1235)))) (q (q (q (w 0x2e8e2f885d91746 0x7f45d3c13f0649 0x3ec07b800c9753 0x13c4068844c9757) (w 0x141c1d58b07175b 0x153a5d7c52706b2 0xd842394bb194ba 0x2ed621a84729767)) (q (w 0x17ba3cec0d30f39 0x2ede2e585c303e6 0x325dcc1f30649 0xedc2784bbb86da) (w 0x2a64226800b01a2 0x2efe14e82d4977b 0x4d409b80c101cd 0x2a9e55383289783))) (q (q (w 0xd6a5e1c5010a75 0x2d325e2c5130a1e 0x2d362e185cb07ae 0x2e44398c7310dcd) (w 0x2f261b6848a978f 0xd1a5e5c7370c1d 0x9f43104bcd85fa 0x15d401381be979f)) (q (w 0xacc1534bd18aee 0x1ad25e9c2dd05b6 0x176c2e14bd58bf2 0x12dc256835a97af) (w 0x13e42488534895b 0x15d41c78afe97b3 0x1324260835a97b7 0x2f7e2f886b497bb)))))))) (q (q (q (q (q (q (q (w 0x228a5f0c30f0699 0x1872451c46107a2 0x199c3404be38bb6 0x2eb65d684ea97cb) (w 0xd6a5f3c311033d 0xc3c3414be98bbe 0x2fb609e84ee97d7 0x2fbe32e82f70cfd)) (q (w 0x1aba557c3ab155d 0x19743564bf18bc2 0x2fd60a2800c97e7 0x27025fbc5df0d5d) (w 0x17e42ad4bf98b6a 0x2ff635f873497f7 0xb725a4c3a31691 0xbdc3404bff8536))) (q (q (w 0x300e14783229803 0x1a0a602caf3033d 0x7643414c078602 0x17642f885970c3e) (w 0x302e01a81349813 0x160448d4c0d8622 0x304652e891a981f 0x6cc609c28f033d)) (q (w 0x29b260ac2db05ae 0x29745f14c17804a 0x30063298c0097c7 0x2f4260cca83033d) (w 0x112c3224c1b95e6 0x307e4b18b02983b 0x13aa610c2750c49 0x2c0a611c3d7079a)))) (q (q (q (w 0x308c2564c258a22 0xd6a613c4450a5a 0xa5c3204c2987a2 0x309c6124c2b8ca6) (w 0x2ff41d24c25895a 0x1240078351086e 0x204c1f180bf08e6 0x2c343ab87a90e92)) (q (w 0x2ba007c3fd0a6a 0x193c355404980d2 0x2ff62f386aa961b 0x40a613c29d15c9) (w 0xd645d64c2d800e 0x167a617cb4f169a 0x176c1ad4c3183ba 0x30d622c88e09867))) (q (q (w 0x293261bc3a71759 0xd6a61cc3570cb6 0x17843554c3b8cb6 0x177413a8620987b) (w 0x1d2e3a58472987f 0x3106233845d11c1 0xd6a5a8c49916a1 0x2d841ad4b5f96be)) (q (w 0xebc6174b6192c6 0x2f9e1848be6985f 0xd8a621c75d0c1d 0x4e23a84730026) (w 0xfba1b1cbf706b5 0x17ec1d985cb00aa 0x30d62308c34988b 0x2f5a623c7110d61))))) (q (q (q (q (w 0x3525ebc5fb0752 0x236429c40dd81ba 0x312e0c383489893 0x95e12b825b0d81) (w 0x32317c62f0589 0x313e0a28c4d828e 0xd22628c44306b5 0xbf41a44c538302)) (q (w 0xd2c138894498ab 0x51c55c4c578692 0x112407f848898b3 0x112c0a284f498b7) (w 0x22e61d488b898bb 0xd6a205c40b13d1 0x27a62ec8ba514d2 0x190262fc8bb0ec1))) (q (q (w 0xa841944c618c8e 0x319632a86ac98c7 0x14f2633c7290f15 0x31ae3058c698eba) (w 0x2fb2636c4970a79 0x3345954bed8896 0x31be1b885310916 0x31c62ba839b11cd)) (q (w 0x67a589cb130a79 0xc443414c738576 0xf4c1ad4c758b22 0x31e61ac85ea98ef) (w 0x29bc63dc75d0c21 0x3bc1634c7d880a 0x11141b2848498ff 0xd8e4a083629903)))) (q (q (q (w 0x1a02641cab70691 0x228c33e4c858cba 0x322632b86ac990f 0x2ada645c6570d55) (w 0x34c2264c8d8bce 0x32462048a44991f 0x199a649c21b0d55 0x325e33f8c9588c6)) (q (w 0x29be2028c4314dd 0x9dc64cc271033d 0x32761d18b269937 0x1562473c55711cd) (w 0x327e0fc82430376 0xc92650c3730915 0x7dc1924ca383fa 0x329e0f38228994b))) (q (q (w 0x32a61d7844b09e9 0x252a569c50115a5 0x20b2655c3370a02 0x7e41944cad85e2) (w 0x32c62ab85ca995f 0xdcc245845911d5 0xbc45c94cb39482 0x14641ad4cb58952)) (q (w 0x107c4cc4cb78a3a 0x32e60a183249333 0x32ee23184590c79 0xc9265ec0830485) (w 0x155c65d4cbf83f2 0x330e04483f29983 0x285e50b81c50489 0x28d2662c0270489)))))) (q (q (q (q (q (w 0x3442754a3588c2 0x2f8c5224cc789e2 0x6bc2bb44bd897a 0x332e27b85389993) (w 0xc82666ca6709a1 0x263c1f04ccf852e 0x133c1ab84d299a3 0xabe63382ae899f)) (q (w 0xd32269c4170a9d 0xd22633c2770616 0x9c41a54cd3860a 0x335e150832299ab) (w 0x2ce266cc13b02b9 0x159a59cc2530b06 0x237a3c9c6730f26 0x1d6434b8cdb9186))) (q (q (w 0x1a5e2c1853515b6 0x2b2e5bf85571595 0x2f6c66ec39b06b5 0x337e2ab85f91982) (w 0x338614b86530c7d 0xc82671c1af047d 0xd6a672c325019e 0x182a673c94706ce)) (q (w 0x1cf41fc83df077a 0xef6455877f0ee6 0x1f8a1fcc5f50d69 0x2141f54ce982de) (w 0x258c2774ceb86e6 0x33be322880c99db 0xa92678c0c909e9 0x1dac2b24cf3856e)))) (q (q (q (w 0x33d64bf87f88ed7 0x26b267bc9eb0911 0x8a267cc19904c6 0x33f60f38cfb8d92) (w 0x13ba67fc3c90855 0xd0a680c35b08c2 0x116c614495b92b6 0xa8a614c4f509e2)) (q (w 0x340e322863d056e 0xdf248fc91f07e1 0x1234244837d871e 0x341e22286449a0b) (w 0x111431e82b70c89 0x342415186449a13 0xf2c6804d09888a 0x342e0dc82da9a03))) (q (q (w 0x6fa4adc2e712b5 0x34362ba857f03ae 0xdcc52084590915 0x34461eb85ee9a1f) (w 0x2b0e2e58ac30b85 0xfcc1f7838d1851 0x34561b5835a9a27 0xb5a68bc3af0b95)) (q (w 0x70c0cd81d3054e 0x17342e34d1997a6 0x1bc637886b89a37 0x2aaa597c253165d) (w 0x247e1b889c3123e 0x122a4e1c273068d 0xb0a68ec39b0722 0x2b0a68fc7130e0e))))) (q (q (q (q (w 0x841be4d218be2 0x15fa1bec48d0912 0x3402691c01f0042 0x3406246848906d6) (w 0x1d8237bc2530ded 0x116c2784cfd99fa 0x17aa692cb17089a 0x116c2264d278436)) (q (w 0x34ae0d288749a53 0x34b61ad844119d9 0xd5c2868b4b19d9 0x34be2f486ae9697) (w 0xdfa619c9b31865 0xe3c1bf4d318722 0x245c66e867e9a67 0x34d62ef86aa99bb))) (q (q (w 0x1ab2508ca110d59 0x16d435a8d3789ae 0x19fc48b86ab1422 0x34c69a835b0736) (w 0x32ec327863f0c7a 0x34d661e819e9423 0x28443408a830566 0x172a508c64f0c7e)) (q (w 0xdea69cc5c5079a 0x7ec6228d0d08fa 0x94c503447d800e 0x2114573884a940f) (w 0x34ee50388471092 0x34f605980751016 0x200469fc0770f59 0x34f44058d3b1a83)))) (q (q (q (w 0xf6c3fc85270a5e 0x1ad42e1847b0b9a 0xd6c2c0848f086a 0x7740f1863d1976) (w 0x13c269ec39b0b3e 0x2a2e03a8d411516 0x1bda6a1c2530ffd 0x21fc3f68849066e)) (q (w 0x35161b083e28def 0x182442388451096 0x1b243d4822904a6 0x1bdc29c87610eae) (w 0xf6469d80b902ca 0x13c427b85070a26 0x160424784351466 0x167c0f181dd1516))) (q (q (w 0x18f465d839b06b6 0x10141fe87b68c13 0xde401446f78c22 0x211e26384b3020e) (w 0x1eec69dc4010c21 0x1dfc37b884710b2 0x2443d7822911aa 0x160431f80d30c12)) (q (w 0x7743fc8a8b1612 0xe6c1ad859f03c6 0x17ec405863d1976 0xd1c1d58d3d0d66) (w 0x7e40fe831f15a2 0xd6c33d8a1103ce 0x66c15181dd1976 0x18f4069839b0b3e))))))) (q (q (q (q (q (q (w 0xff463546098c7e 0x211e69588248def 0x2a2e1fe8cd10a79 0x66c635c3250545) (w 0xe6c31f80d30b3e 0x1bdc4004cd18c7a 0x256a695c8051016 0x3bc1298d3d834a)) (q (w 0x200c3ff88070f92 0x131c6a3c80b0ff6 0x17242e687f91a56 0x18f424783ab088a) (w 0xd1c69c85fb0bfa 0x167c0ee86090cf6 0x16041cd8cbb06b6 0x200457388049a93))) (q (q (w 0x17344058803100e 0x111426f85c90a9e 0x10d46a481650756 0x17ec3598581091e) (w 0xd6c3048d3919a2 0x182631e8cbb0736 0x149c1d5850709e1 0x67c1868d4695cf)) (q (w 0xc7c0b285c90bc6 0x28d41d58ae70a9e 0x1ad42fe87f9148a 0xacc2618527098e) (w 0x34c304867f122e 0x2b9e31e84450c7e 0x67c2f181f30b91 0xd541d584cd0622)))) (q (q (q (w 0x245c1ad8cd18566 0x41c0144d4981a6 0x1d3439d83e500ea 0x200c247836108e6) (w 0x3bc5598b509a97 0x21d441387d71567 0x1b1c5a84d4d90d2 0x215c3e881a50586)) (q (w 0x352c42c88151042 0x342fe89c91a9a 0x138c1da83af0d6a 0xb7c21a828b0746) (w 0x2acc3e8481581a6 0x208442b8b5b10b2 0x289e51387f89567 0x3c5ec84fd178d))) (q (q (w 0x20ac412882f07fa 0x1c3c39d8757144e 0x11cc3a8874d0e92 0x2acc401848f06c2) (w 0x1acc2fe85fb1a9a 0x13241ce8815176e 0x33446a48383071e 0x189c2d2844515ce)) (q (w 0x32ec21a828b1422 0x182433f891705be 0x182631f863d01a6 0x7fc0038a6d1a19) (w 0x1d6c4da860c8e9b 0x289e2808538902b 0x1bdc43287e9102a 0x5942c088051016))))) (q (q (q (q (w 0x91c012801b025a 0x348c0dd82430afe 0x5843a681fb001a 0x13340cf8297056a) (w 0x178c1aa867b0b22 0x172c5ed85cd07b6 0x149c2978b811596 0x11ec27184e509ae)) (q (w 0x34c5088bd50bf2 0x32ec247863f0c7a 0x170c1e9842888f7 0x1acc2a084e30a5e) (w 0xa8a2a0c3950c7a 0x30a42e4819b063e 0x19fc1d583d30b3e 0xe540698d490852))) (q (q (w 0xa8c0ce81fe8cf7 0x13c42e48059063e 0x151452288e907a6 0x18f406984450cf6) (w 0x17f45ad8cbb0c7e 0x11ec30485410d6a 0x26cc0ec867e88f7 0x7cc0cf835b0b36)) (q (w 0x138c66e85cb19c2 0x11ec5ef85f10ea6 0x18fc31e80d31976 0x17c42ee85c488f7) (w 0x1826220835a8a83 0xacc0cf81f31a72 0x34c34089171506 0x19ee31e847b0c7e)))) (q (q (q (w 0x2004402836115b9 0x152c401880b100e 0x18f42718b4f09ba 0xe5c22285cd0746) (w 0x172c2e2867b0b1e 0x15042c08a111a72 0xacc0cf891703e6 0x11ec33e8a830d02)) (q (w 0x19ee31f863d01a6 0xc923a6c4450c79 0x8742e4881589d2 0xff41f04add83e6) (w 0x67c0f9881495cf 0x205606989170566 0x18341fe82531089 0x2a6c3f14bdb8c16))) (q (q (w 0x1e2438e88110ffe 0x1f8a5edc80b17b6 0x33763ff8cd182e2 0x200a5edc80517b6) (w 0x1dfc3d483e306c2 0x201440583fd11ae 0x2f6c1878d4d1566 0x3502559c7f905be)) (q (w 0x1fe455980750166 0xc9426f81430a96 0x20542e485cd0436 0xe7c1cb874d15ba) (w 0x17f42fd85f9149a 0x7cc2a0867b0d66 0x245c1598581033e 0x11ec3408a830cfa)))))) (q (q (q (q (q (w 0x34c21a828b1422 0x13c223dc63f0c7a 0x205602e8059169a 0xe8c2e68bcb1025) (w 0x2ace1fe85cb0b8a 0x2b762fe81fb0489 0x2f2e2e684f70d5d 0x7c0298ce50019)) (q (w 0x2a625edc241047e 0x14c5a94d498bd2 0xc926a5c241047e 0x353e0f68d4d97b6) (w 0x7b40cf4d51833e 0x1aac23386649aa7 0xb726abc6af1aab 0x24426acc1b701f2))) (q (q (w 0x8fa6adc63f153a 0x31243384d5d8bee 0x357e06984f49893 0x15da6b0cb9b06f5) (w 0x74c11f4d638aae 0x35545f84d6583b2 0x22ac2b24d558bc2 0x28a651486649acf)) (q (w 0x17aa6b4c033025d 0x1aac10183d70bee 0x27826b5c9190d5a 0x33e26b6c24503de) (w 0x35be2f38cf98bee 0x7bc6b8c5e10b89 0xacc1904d738bfa 0x198e51486629aeb)))) (q (q (q (w 0x28a61ff840510bd 0x187a6bbc5f31365 0x11246824d798bb2 0x13d41e583b69af7) (w 0x35fe2fc857c9afb 0xc8a6c0c307033d 0x67a6c1c9d5054a 0x361e17c8d8585e6)) (q (w 0x36262f885f30ab1 0x7e46c5c3d70bd5 0x35d46c6c6ad0d56 0x74c1214d8f8576) (w 0x23de2fe88f69b23 0x67a6c9c1f90b95 0x7e46b24d959aca 0x3666186834c9b2f))) (q (q (w 0x1ab26cdc5290d69 0xd226c5c6ab1b16 0x14043f14d8f9b1e 0x122456a81029b3b) (w 0x348c0dd82429b3f 0x368e0d68cbc9b43 0x7b40fb800d033e 0x20c03f800c9b4b)) (q (w 0x36966d282411b4f 0x20326d4c5c71011 0x108c1ad4b039606 0x8c121441d883a) (w 0x36b63598dab803a 0x2ca26d7c217033d 0x36c616d82d51b5a 0x36ce1348263033d))))) (q (q (q (q (w 0x85c6dac9630d5d 0x20240f987fc9b6f 0x353a6dcc6890d16 0x15026ddc21b0bfa) (w 0xe6c5844dbd83de 0x1a0a6dfc67f0d02 0x199c23183571612 0xd542184dc19b7e)) (q (w 0x125c46e442f885e 0x2aa402c83228863 0x86c11f4dc3856e 0x14ea6e2c6b3042e) (w 0x1541024dc787fa 0x160c3064dc98486 0x4ba6e6c2531b97 0x28843074dcf806e))) (q (q (w 0x374629e875b136a 0x1d4c14b8a9d06b5 0x1a2c404880d0ffa 0x1aba6e9c6890d0e) (w 0x32244064dd58bb2 0x3754404868d1913 0x288a6e9cdd31022 0x17cc30f4a238be6)) (q (w 0x227c4014dd78b12 0xf8c3468361101a 0x350429d87570f52 0x17cc3fc8809100e) (w 0x2dec35985f70be2 0x1eb43f1816f1002 0x16bc6d44dd9900a 0x1ea411483e10746)))) (q (q (q (w 0x14ec3b087570d92 0x84c30a87f91a82 0x5bc6ec824704c6 0x1abc27b85150fc6) (w 0xe341ca83f50bce 0x10444008421100a 0x2032210c4250f5a 0x149c54c46158d1e)) (q (w 0x376634888089b53 0x36d26edc05b0291 0x1aaa210c5e70842 0x1df44ea4ddd8cba) (w 0x188c2fb867f1aea 0x377c2ca89629bbf 0x37742ec8bf30cba 0x185e30b8c869bbf))) (q (q (w 0x1ffc0bb8c5f0a71 0x2f7416f83070f92 0x197433e867f091e 0x130c33e4c5f89ee) (w 0x186462f88051282 0xf5c30b8ddf048e 0x185e32e8bf31bba 0x1a0c35381d90c49)) (q (w 0x25044ca84c314d6 0x130e2cb86070d2a 0x193c303c68d1019 0x30245418809132b) (w 0x6943878c7e94d7 0x1fe440387611006 0x17dc2f98539095a 0x189431181770bca))))))))) (q (q (q (q (q (q (q (q (w 0x7643ff87c90ff6 0xb7c18683110602 0x130c40284f70b2e 0x19fa261c8a3091e) (w 0x246c40484c3132a 0x130e2cb8a6b1146 0x152a4cac30d068d 0x2b343e44a6b94ba)) (q (w 0x317e34688089813 0x193c357880d0bb2 0x2032261c4c30d5a 0x130c0cf4c7f98be) (w 0x193c30a44c38c2e 0x185e54184c30ffa 0x1ab2643c65d0cf9 0x165432e8ddf92c6))) (q (q (w 0x378e2ec86aa9bc3 0x185c0cf8de1190d 0x19d45008dd88c2f 0x378631e880c990f) (w 0x1ff42ca8963190d 0x3762643c6170986 0x36d26f2c7fd1236 0x186e6f2861b072a)) (q (w 0x19fa6f2cdd90ff9 0x35e46f24de7861a 0x17c46ec461b8c36 0x185c26187fd0c36) (w 0x190c40644c3990e 0x186e212835a8c2f 0x13ba321c2471175 0xe3c46748bb8286)))) (q (q (q (w 0x2c5614c878736 0x67c0d981af0546 0x18f4322865315a2 0x20526f4c5570bf2) (w 0x2056069800d0a5e 0x17e4006852f08f9 0x194c0cf81b30896 0x34e46f488150c7e)) (q (w 0x178c1e985570bf2 0xd6c1d48b810bbe 0x205431f447d9982 0x11f42bb48158c7a) (w 0x2e042ef88150cea 0x33041ad8bd70752 0xd9c1ba85570bf2 0x17e43298c0488fb))) (q (q (w 0x14bc62246758aae 0x2e042ab83d3102b 0x2be40cf4c458766 0x31145658a110526) (w 0x2c04069800d0766 0x17e423e86750c7e 0x314223ec3750aae 0x7d45bf800d0752)) (q (w 0xdd42fc847d042e 0x110c006447d86ce 0x172c69c83b306b6 0xdd42ab85f908fa) (w 0x16442bb444386ce 0x2e042f18de9033e 0x194c1ad8d390752 0x17e4221863d0ca2))))) (q (q (q (q (w 0x110e1b383750aae 0x2c4422588150019 0xea45c083d30bbe 0x34821d4c55706b2) (w 0x6cc0d782a30016 0x2b440cf858d0aee 0x2e042e58acb042e 0x90a23ec5570bf2)) (q (w 0x238233ac57703ba 0xea41ad8a790882 0x155c1ba83670886 0xdec2968d008753) (w 0x7fc0d78b9b0887 0xea42ab85f9033e 0xe44221481580ba 0x20540cc81ef17a2))) (q (q (w 0xa6414f80cf0196 0x155c2fc800901a6 0x269415148158752 0x110431e86590caa) (w 0x341b783ab06b6 0x205602e8557102a 0x4cc3ff83fd1811 0x149c2358347100a)) (q (w 0x337c2208a7b0c7a 0xd742ab83ab06b6 0x202c1d488031002 0x2bfc2c681e103ba) (w 0xdbc00d8025033e 0xc7c0f987fb06ee 0x205414b829d121a 0x1741d485570bf2)))) (q (q (q (w 0x23461bb88d0902b 0x253253dc3ab06b5 0x191454e8a7b06de 0x20562ab805d102a) (w 0x8aa4a6c3b50019 0x16c6354c099266 0x94c5594c458016 0x149c1a388050ffe)) (q (w 0x311400680cf09de 0x7440d981af0ff2 0x1a9c405819f03a6 0x2c4415b85d90bc2) (w 0x2e6c4a7863d0c8a 0x20041ae835706de 0x17e440a85c50752 0x32c2214ab38aae))) (q (q (w 0x168a221c009019e 0x2aec57f81990a82 0x1954221800d06ee 0xed4220863d0cb2) (w 0xd6c54e85c50752 0x17e440a8d391566 0x196423e44438aae 0x2a7421e8b830c7a)) (q (w 0x2c4223ec55706b2 0xddc468847d17d2 0x11f62218b810aae 0x18f432c86551575) (w 0x1c9240ac3590882 0x11cc39984930936 0x1dfc3d487491722 0x2cc3d684010c16)))))) (q (q (q (q (q (w 0x168c58881dd086a 0xf6c1e985df1016 0x20541ad83b90ea6 0xdec2c08d230036) (w 0xd742d2880315fe 0x173440783a91002 0x110c2e58b81042e 0x11f21dcc5570bf2)) (q (w 0x172c1dc8a3300b2 0xee62ab85f90886 0x89c6a082470165 0x188c405447d845a) (w 0x1eb469f83e30802 0x1a2c40844938166 0xa4c31f86570937 0x124c0e8819f17a2))) (q (q (w 0x1ff423e86fd0e7a 0x7ec0fe80510ff2 0x85c400835d13ee 0x110c2e581e71702) (w 0xea41c98391071a 0x17e41dc8b9b0342 0x1a9c27947338aae 0x18f43228b11019e)) (q (w 0x12743d348158896 0x1ccc40a800c8f4f 0x2e041dc835706de 0x30121dcc5570886) (w 0x253c5c085cb042e 0x155c2fc838f06de 0x36ba221c3b90ca6 0x2bfc69c8b810b22)))) (q (q (q (w 0x2344221835b14f6 0x19441d485570bf2 0x37a2221c3b90ca6 0x67c2c88577004e) (w 0x155c2fc8b81042e 0xd6c69c83ab0772 0xee432986510bf2 0x1a2c3fe47338aae)) (q (w 0x1914399836f121a 0x110e40885570886 0x18fc2fc82930cf5 0x138c56147338aae) (w 0x18f42fc8d6d17aa 0xa7423d48158aae 0x1644399819f102a 0xdbc691802715fe))) (q (q (w 0x18fc46880d3001a 0x155c2fc84430c7a 0x2622221c3b90752 0x2be40cf85e11232) (w 0x193c508863f0526 0x172a399c5570bf2 0x7d42fc8815876a 0x155c1dc87330886)) (q (w 0xee41498af9033e 0x67a468c5570bf2 0x163c5798c1b1b76 0x171469c835b071e) (w 0x194432982a315a2 0x2c00385570bf2 0x23441dc87330886 0x155c2fc88d10cf6))))) (q (q (q (q (w 0x24cc23e467b8772 0x1fe40e881d50926 0x7ec028819f1372 0x68440081e7042e) (w 0x17e44a785ca88fb 0xee43998443000e 0x124e2ab867b0c8a 0x27dc1d4835d08f9)) (q (w 0x16442bb805d1702 0x110c24981f5033e 0x19ec31f86530e66 0xea62fc85570772) (w 0x176c1ad89b315e5 0x16442bb81d10752 0x1740fa8b81033e 0x18fc54e86530926))) (q (q (w 0xee439984430cf6 0xd6a1d4c5570bf2 0x2b2a1dcc5db0b16 0x195c1dc85a306aa) (w 0x18fc54e86530887 0x2e04686819f0526 0x1c02e81fb03ea 0x155c2fc857f03ae)) (q (w 0x320fac3a9119e 0x18fc0ff80d30376 0x11f63298ce10c7a 0xa5c00681bb03fd) (w 0x124e31e863f01a6 0x11f424986590885 0x75c10b85b9033e 0x233c2ab85f90afe)))) (q (q (q (w 0xc8a221c1f50752 0x110c5bf81ff09d2 0xadc32b86591622 0x7d40ce847d0926) (w 0x155c2fc83a90afe 0x884345890688fb 0x124c32b881108fa 0xea42ab857f033a)) (q (w 0x3223ec5f903ea 0x36e40cf44938ebe 0x17e42bf81d708fa 0x19ee1d488cf0aae) (w 0x124c004829f1a19 0x7bc60e84938afe 0x11f40cf81f303ea 0x155c2fc857f03ae))) (q (q (w 0x18823afc3a9119e 0x2b2440248d18842 0x101440087c90ffe 0x184469d82ed05d2) (w 0x2354461877f0cde 0x1eb412a82270df2 0x348c0de80b30ff6 0x1d7c1cb839f001a)) (q (w 0x203c468880b0b46 0x191c33d88110c9e 0x7cc3fc84930c7e 0x67c109821503de) (w 0x79c0fa844308fa 0x15fc0eb81a10b02 0xea446785570bf2 0x128c3c6864c83eb))))))) (q (q (q (q (q (q (w 0x19cc337824b0d82 0x26d43c8860d049e 0xbb4161870b0e0e 0x343401181330f92) (w 0x1fec2bf81a10442 0x1fe40dd894e8497 0xa4c15982b50496 0x195c31e863f0516)) (q (w 0x31c40cf839f0552 0x1784407880b0b46 0x189c34a87330bb2 0x233c2bf81d70b02) (w 0x17142e685cb0752 0x92e2fc855703ea 0x6740dc8dbb0545 0x350412a8794849f))) (q (q (w 0x27dc1d980b30f5a 0x68446785810926 0x17342e583a90afe 0x17e42ab81f50b8a) (w 0xbac37844438ff2 0xb0c02381eb05c6 0x1b2438782270456 0x1eb412a860d0f12)) (q (w 0x1fec6868d230166 0x1fe4221831b053a 0x19a431f828b049e 0x168c1ab8397073e) (w 0x6842c085a5101e 0xea4467857f03ae 0x81c0ce880b0b9a 0x34e42f7821d0436)))) (q (q (q (w 0x155c0fa85c50496 0x110431e424b8bf2 0x92c2c7835b0ca2 0x7d469c83a9119e) (w 0x374a125c5570bf2 0x15041dc819f14f2 0x15fc0eb824b0b16 0x7d42e283a9119e)) (q (w 0x2a72125c5f90aae 0x15041dc819f0532 0xea4467857f03ae 0x17e42ab81f50b8a) (w 0x1944473424f8496 0xd6a1dcc5f906ae 0x17841dc8b110b1e 0x34c14c863d033e))) (q (q (w 0xea4467857f03ae 0x17e40fa8d390b8a 0x92e127824b0aae 0x29c40ce86570bdd) (w 0x18fc54e835b0b1e 0x171469c824f0496 0x233c2bf81d703ea 0x7d62fc85570752)) (q (w 0x1ad2125c3af07dd 0x126c3fe424f8bfe 0xfac35983ec8753 0x125c341880e8773) (w 0x17d431143eb891e 0x210424e87cc87db 0x20b424e87ca8887 0x124e17e868288fb))))) (q (q (q (q (w 0x128e24b849d0fa9 0x128c3ef849910f9 0x219c25487d28947 0xd5c1ac842c8cf7) (w 0x128c33d88708e67 0x1d7e15b82d48cf7 0x1ad23cac6011345 0x25fc40047d38c02)) (q (w 0x12141c88ade929f 0x268e12f83469313 0x14c435a49b9833e 0x29e602a823e94e3) (w 0xb6c16a80cb054d 0x2ace0d5819e94f7 0x2f0a55dc5fd0d69 0x5f43d687e3080a))) (q (q (w 0x200a564c165030e 0x7ec48a4acb81fa 0x29e653c8242922b 0x13c568c3db00e1) (w 0x2bce0ae81630d5e 0x2be61aa8aa51261 0x8a41f08b051011 0x20046a083ff1216)) (q (w 0x2032485c7f90f5a 0x118c6194aff83ea 0x2c1634189c50cfe 0x2dfe0ee81d70485) (w 0x2f0e24786830cf5 0x2fa62ac81af033d 0x1dfc29a869d0c1d 0x14d2602c7a90eae)))) (q (q (q (w 0x1bd439a4c1b8d3a 0x1a2c02583a503d6 0x306c3b086c90452 0x174630785d10ba6) (w 0x12c27e87310749 0x24ac1148bd90a6a 0x17443c487870d92 0x30141f083e306be)) (q (w 0xc3c1a443a587fa 0x174e1c9803e8ba3 0x1bd63d681791009 0xd6a398c1f91551) (w 0x142c490465f8cbe 0x301651f85509243 0xc2460dc0df026d 0x12c451a4c3397ba))) (q (q (w 0xd541ac84cc946b 0x1d1610d8744988b 0x1d4a44fc52d113d 0x17f44be47538be2) (w 0x2cb62f98b2c92fb 0x334a37ac6f50ffd 0x61c6334c5182fa 0x2cae2988b2a98d7)) (q (w 0x33aa58dc6551635 0x14bc5ad4ceb8a62 0x343e2988d0e9a03 0x35e2671c60119c5) (w 0x14c456c4d218be2 0x32062988c8095b3 0x24526aac19d1aa9 0x17c425e49158bfa)))))) (q (q (q (q (q (w 0x285e3018a16897b 0x363a48fc531123d 0x5c46554d79833a 0x287e1aa8a1e9957) (w 0x327a5f1c5f117c5 0x17ec6174c9f94aa 0x363e2868c64985f 0x24a689c52f1a25)) (q (w 0x422048c091000e 0x2c1a049c1070012 0x14bc53e41078a4e 0x29f62fd8b4e8213) (w 0x247a583c51117ed 0x14bc50f491f8bfe 0x2d3e0bb8cb4943f 0x30ba473c5f911cd))) (q (q (w 0x14c46594bf78a5e 0x32ce10b85ea985f 0xd841ff807707c5 0x374e4de8346996b) (w 0x37a654e86690c7d 0x5225b4c01d16d1 0x2bf20a4c0070012 0xd1a467c8cf0aae)) (q (w 0xffc3e34afd85e6 0xffc3f44deb90ca 0x2bf40cf4ded8f56 0x2cce5228b329bdf) (w 0x159a6f8c5f70d69 0x240e14df386c2 0x7416d4df5854e 0xb6c0dc8dbe9bef)))) (q (q (q (w 0x37ee02c8d4a9bf3 0x2e6e2bb8b9b0b45 0x20146fec18d0f59 0x38061fe84011bff) (w 0x380e44485831139 0x7fa702c52b12fd 0x381e2e285c300ba 0xd222c3c7770b0d)) (q (w 0x100442c47779b0e 0x2240064e098f76 0x230646088069c17 0x203a706c29105a9) (w 0x383e2c085830cfe 0x34e62e28d390bdd 0x27726b0cd610afd 0x13d2708c0070766))) (q (q (w 0x3532709c55d0c76 0x179c4684e1583f2 0x385e22e848891a3 0x357270cc0c90205) (w 0xf6c0394d5d83de 0x38761398bcc9c37 0xc8a70fc0c90645 0x6744d78e218efa)) (q (w 0x389628486ae9c47 0xb5a713c2791439 0x16dc30f4e2981fa 0x38b617c819e9c57) (w 0x1aba6adc29d1ab5 0x14b435a4e2f8bce 0x179c3318bfc9c63 0x38ce29786b48cc7))))) (q (q (q (q (w 0x28fa71ac2170641 0x7445df4e378a3a 0x1bc10f4e39984e 0x8f416583209c77) (w 0x1b4e369809e9c7b 0x67a71fc9af033d 0x8bc1a34e419552 0x9941a34e43935e)) (q (w 0x208a723c30d1c8b 0x160c337447d88fa 0x5146af83229047 0x7e42fe8d4c9abf) (w 0x392e14b880c9c93 0x2012726c1bb0ab5 0x3443224e4f831a 0x394e29784f49ca3))) (q (q (w 0x13c272ac44515a9 0x19044064e578286 0x2c5e1da8b169cb3 0x396e4d888fd0019) (w 0x172272ec0830489 0x304a5fdc5c717f6 0xc8272fc27104ee 0x3241944e61853a)) (q (w 0x84c6c34e6385ae 0x67c109834a9ccb 0x2efc01182d69ccf 0x304c16b4e69853a) (w 0x67a735c0230362 0x36ac0064e6d92de 0xaec31f4dab8196 0x1c4426f86ac9cdf)))) (q (q (q (w 0x12341c78a389ce3 0x39846aa4e738912 0x17fc54c4e7583e6 0x24de49b87e29cef) (w 0x362c6ab8c790cc9 0x1a0273cc2bb18f3 0x4ca73dc65b08c2 0x7c6fb4e7d81f2)) (q (w 0xe5c1ca86829bef 0x12cc26381049cff 0xa7414786668967 0x3a060db82448ccf) (w 0x398a527ca4f047d 0x17f42e54e638536 0x3a1607e87c89d07 0x3a1e63c821b1aad))) (q (q (w 0x3a2669c821b0b89 0xc8a745c2550f59 0xb5a746c00d0536 0x6e416a4e8f81fe) (w 0x3a4e1478c789d23 0x6cc6b04e95853a 0x47423f81049d2f 0x7740e8849305b6)) (q (w 0xc8c5e683491826 0x3a6e34488089d33 0x201274ec6871019 0x3a862808e9f8a4e) (w 0x165c64bcc970925 0x3a961b088009d47 0x200a05fc361017d 0x159c1ae8361113e)))))))) (q (q (q (q (q (q (q (w 0x2022753c6830b02 0x1a1c344880d03ea 0x19fc64a86829d53 0x127407789de9d57) (w 0x17fc4c64ead85da 0x36566ba8d94931b 0x360633f8de71b01 0x80a575c2f715d5)) (q (w 0x379e10b86010b6a 0x3abe296852f06f5 0x3ac602c805d1465 0x3682759c9510679) (w 0x6ac16d4da18d66 0x7b46724eb585fe 0xd1c13984c29d6f 0x3aee327867e9d73))) (q (q (w 0x3ae275ec41f06b5 0x17c44ff4c8d991a 0x3afe55b8eb893ff 0x1aac33b84210c49) (w 0x323475f82731d72 0x1a3c346883a8843 0x20ee4b982288cef 0x24ce114893307c1)) (q (w 0x323641681a5110d 0x13ba75fc41907d9 0x14b422283cb1ce6 0xe441cd889e9d83) (w 0xe341ca889e9d87 0x3b1e3018aac9d8b 0x3732764c0f91651 0x15923c1c2530f06)))) (q (q (q (w 0x2e122b2c66f0c52 0x7b44ec4629852e 0x35c60f98d709b9b 0xd02765c1f31cc1) (w 0xbf416a4ecd84a6 0x370c70f800c9d9f 0xaec16a82d70046 0x1c143c64dc3856e)) (q (w 0x28ac3d7884e8e0b 0x1ebe0ec82808f1b 0x2d405881db0501 0x304c72182d48503) (w 0xd1c4d18265033e 0x3b46135834a9457 0x3b4e19082cb047d 0x2cba76ac1f11cc1))) (q (q (w 0x122276bc2e7141a 0x118c2684ed98196 0x29542de82029db7 0x291e0ce8a469dbb) (w 0x2f3e2f885d9179d 0x92e2fd852f0495 0x1ca276fc1b91b89 0xcc419a4ee189f2)) (q (w 0xcd60fc8cb88663 0x3b8e6098ac70019 0x67a772c04703d5 0x1caa773c26104ce) (w 0x8aa27cc4fd09f2 0x2af2772c2271dca 0x13f47704abd894a 0x4600881a89dc3))))) (q (q (q (q (w 0x2e6a764c3b51d91 0x1b025bfc57716fe 0xc8a774c2eb05c6 0x1a8c3064eeb8276) (w 0xbfc0cf46a38cde 0x2ea40064eed85ea 0x183c34e853a9ddf 0x1c6c4958719136a)) (q (w 0x3bc60fe87008d3b 0x112c50a4ef3801a 0x3bde0fd82409deb 0x35824d5c07f1355) (w 0x14043f54ef99a46 0x22c0db82429df7 0x3bfe1d78ad69dfb 0xfba780c541033d))) (q (q (w 0x19fa781c0810762 0x131c3404f058b12 0x175637185d49e0f 0x1b8e29584170aa1) (w 0x15442a685190839 0x3c2e12e8d3a9e13 0x287a786cdc919c5 0x141c61b4a1f8812)) (q (w 0x1a0261bc52706b2 0x2a92787c653060e 0xacc4c044098812 0x3c4e2c68d209e23) (w 0x24ac3078bcb0a75 0x3c5638c871b136a 0x42a78bc21902b1 0xf4c5524f1981b6)))) (q (q (q (w 0x3c76207854a9e37 0x1a0a35cc6ed0d71 0xc442f2859717ba 0x3c7e29384ee8ddb) (w 0x15342a784bf0839 0x3c8e348886a9e43 0x266a792c64f0d59 0x1a3c4374f27860a)) (q (w 0x26cc1eb835a9e53 0x9f475f49b38c42 0x3cae2838a449d7f 0x1542796c3070691) (w 0x146428e840f148a 0x154428e8a448a33 0x155c508451d8a9e 0x290e521890e9e5f))) (q (q (w 0x3cc62f98a971445 0x18845bd8b1b1d79 0xa8a75ec5d90be2 0x17c43104f3381a6) (w 0x6342694f358bb2 0x26ce23089b29e6f 0x153c2a68f1b0d5d 0x25042a64f1b8a12)) (q (w 0x3cee1878f069e73 0x35fe6bf855d0af5 0x358279ec5df1489 0x1646894f3f8aae) (w 0x171a4fbc5cb13ee 0x186a7a0c2130436 0x29e46d5441f883e 0x186e0dc8d0b05aa)))))) (q (q (q (q (q (w 0x342e6df82b71b81 0x36c26d5c2bb0d55 0x2dec6da4db194f2 0x3d0e3a98b609b83) (w 0x30c27a2c0f50019 0x30c63758ebb0736 0x3aec792839b16dd 0xe6c3404f478dd6)) (q (w 0x3d265f7865d0b3e 0x2802143c48f050d 0xa4c5c24f4b89ee 0x3d3e07481329e9b) (w 0x3d462c584250c45 0x1600286d100f9 0xc0c2c784c90d05 0x1b462858b3480fb))) (q (q (w 0xd6a59acaa50a95 0xa7c60e4f538b32 0x3d56522854c983b 0x2eb2790c1891e41) (w 0x306a7abc65b0b66 0x2c1430f4f5985ea 0x16241368ae4960b 0x33540cf4f5b85fa)) (q (w 0x94403b82289ebb 0x3d8634488289ebf 0x1a644ab4f63905e 0x3d8665f8f609ecb) (w 0xc9470a81ed1389 0x19cc12e85811016 0x1ffc70ac2e90686 0x1d6438e88c31ec2)))) (q (q (q (w 0xffc4004f618ec2 0x14bc7b08f678a7a 0x3d8640781431022 0x3d82568cad102c1) (w 0x3d860ca816512ca 0x1ffc4fcc25113f1 0x1c6c4958f669ed3 0x3da62978f691ecf)) (q (w 0x1fe44b2880f0ff6 0xd0a7b0c1651ec2 0x14bc3ff82e91ece 0x259440782470ff6) (w 0x201a7b0c1651ec2 0x1d5c3d48d451d52 0x14bc40083ff0a7a 0x9040db89769ed7))) (q (q (w 0x1d46a087f90486 0x20444d8852f1ed6 0x2e9e0fb8ba69ed7 0x84c1924e5b9cb6) (w 0xb527b7c27f1edb 0x50c7b781d1134a 0x3d844b28f6b1cb6 0x396e3d68165032a)) (q (w 0x5827b0cf610f59 0x218a7b5c325042a 0x14e429d849707fe 0x3dae0a18f6a9edf) (w 0xbfc17a819f032a 0x396e72d81211ec2 0x1fea7b0cad30fc5 0x204424b8f6105d2))))) (q (q (q (q (w 0x5ec0b287ff101e 0x98471f4f719cb6 0x1fc12282410356 0x23f44d8800d03ee) (w 0x2b1c651800c9ee7 0x15b476482da9eeb 0x15045fd89ad0c3e 0x3dd460985dd03e6)) (q (w 0x26c414e8893111a 0x340fe88088c3f 0x187c16b832901f2 0x39a4006461f9362) (w 0x187c40681471d93 0x91c12986870d12 0x1fe44d887e31956 0xc9230fc4971ee6))) (q (q (w 0x187c4084f73842e 0x3dc43ff817b101e 0xb7c7b0461f9cb6 0x203c40887ff092e) (w 0x59472d817b0c3e 0x396e04582428c3f 0xd0230fc61f1009 0x1134279469d8d3a)) (q (w 0xb9412c83429ec3 0x1dfc785880a84b3 0xf7c1ad87a90b2a 0x18e427983a30756) (w 0xfac34085810ca2 0x14bc40083ff091e 0x1d245da84f29e17 0x14f455887570746)))) (q (q (q (w 0x3dc478583229ee3 0x14bc40083ff06c2 0x202440688070286 0x1eb434486871d52) (w 0x3c2e0bd861f02ca 0xc440908f6b033d 0x204430f8f0b0612 0x4cc32889a88243)) (q (w 0x1a1c4464f0b8d02 0xd844f74f6b8d12 0x3c2ed880a9ee3 0x18dc340848f17ba) (w 0x189c18f85cb0b8e 0xf0c2ea4f779012 0x371c35282e10492 0x2a6c1a081530a76))) (q (q (w 0x1c7436f892b0f4a 0x15a43ba87730eda 0x241c0cf81a5038e 0x154c323832103e6) (w 0xd847bb86450c82 0x1a247548809100e 0x3a8409c831b1856 0x200440887e3066e)) (q (w 0x14bc27384e51d3a 0xf9440041c79022 0xaac507852f08e2 0xc020804501b2) (w 0xd4c36686d700be 0x54c29d83c30e4a 0x1ea436e892b02a2 0x1c4c38a871b040e))))))) (q (q (q (q (q (q (w 0x2a6c0cf84950922 0xb7c184831115a6 0x3a843fd8337038e 0x65404b88110fc6) (w 0x187c08681650272 0x7e472e40038242 0x1162cd86828083 0xeac5ee805f86b6)) (q (w 0x366328863909e6 0x123c2cb800f1015 0x67c06c86810cfe 0x202419183251b72) (w 0xd84343880d0d12 0x3aa4403852f1002 0x10d4247874a81b3 0x3643298c2b0d02))) (q (q (w 0x201c297880106c2 0x5943438ea9101a 0x1fe206cc0030c3e 0x6840d2800d0082) (w 0xb0c4038ca30542 0x1c1c7548809101a 0x1f8c54d81950e26 0xc8c14586890d0e)) (q (w 0x4840b280d905be 0x4846ce87fb0006 0x12541fd8aa08007 0xc40840d986be) (w 0x340168e7c8007 0x26c4340866708d6 0x16473041398606 0x13045638af482a3)))) (q (q (q (w 0x22340068bfb0992 0xa74147831f0272 0xb5a09cc3031362 0x51c273813916b2) (w 0x1a2418189b1032a 0x2ee460941398d0e 0x2d14191888d1eea 0x26c434486870272)) (q (w 0x48400188110606 0x912001c7ff0c3e 0x8453641218116 0xe00188048273) (w 0x3dbc29c84970f89 0x1fd46f68c6c82a7 0x22746f58c6c8557 0x54e0a982ab0a02))) (q (q (w 0x9b4788830b1aa1 0x14bc40042ab9302 0xfe1cf803e86a7 0x28a43db83fd0f81) (w 0xc847bb832486bf 0x32d41ef89070746 0xd8429d87570f52 0x2034297880107fe)) (q (w 0x1a2434388071012 0x20446ce87ad1d52 0x5f40b2831b061e 0xaac19043c3830e) (w 0x1a5c3fc89071016 0x20043d483ff196a 0x202429c852f0eae 0x3aa43448497100e))))) (q (q (q (q (w 0x20444078d9d0f5a 0x5f40b2831b0786 0x3db41a342ab830e 0xe15580028787) (w 0x14e420284971129 0xc40243e58a76 0x11c62c8857c8007 0xa5c0cf8bdd0089)) (q (w 0x36e44068513178a 0x6540aa83250d0e 0x264c75345d59022 0x1c2c38687710e9e) (w 0x14bc40083610592 0xf5c12389ce8c3f 0x228c5ee8cab001e 0x187c0748f0b091e))) (q (q (w 0x34483802d034a 0xd8415083251946 0x2004404880d100e 0x14bc34486871d52) (w 0x17540bd81c70fc6 0xc27b81650636 0x1fec3ff88110516 0x91c70a87f8838f)) (q (w 0x5541a187ad1ed2 0x1f8c38e88c302f6 0x14e456987610eb2 0x71c407849705d2) (w 0x59440887ff0ff6 0x20420e3c00309ee 0x187e40685d58d0e 0x71c352c4db0645)))) (q (q (q (w 0x230c70a41c78006 0x1fe43b087590e3a 0x203c24b8f690a72 0x36e40cf831103b2) (w 0x5ec0aa83250f5a 0x1ffc40884f702ca 0x1a242ee88088daf 0x202c0cf82750c42)) (q (w 0x14ec6e3831107ea 0x1c6c24b892b101e 0x14bc54d8ad31002 0x1fec36b81950fc6) (w 0x1a9415988110ffe 0x13dc0b281c705be 0x119c33341c78006 0x1a944d281c68daf))) (q (q (w 0xe40282ab0006 0x11840e3c39b0999 0xd6a155c6810cfe 0x9ec31146dd8b36) (w 0x98412046df8b2e 0x1f2a392c1ed0e2b 0x1f3a3a5c9e5195a 0x1f223b6c9e5145e)) (q (w 0x7cc2a047a581de 0x99c0d582428a83 0x197418486808f83 0x1c74481880a8f97) (w 0x5842ef80708feb 0x85c00580db0406 0x264e79286af054a 0xa944d480cb0265)))))) (q (q (q (q (q (w 0xc4454186eb0cb6 0x1f2c0cf87cb006a 0x283e3278c18939f 0x25c659889710019) (w 0x14e2514cd670ead 0x230c49586711426 0x1aaa509c7170e36 0x3bb416b4a2f9b86)) (q (w 0x191c27b8c4895eb 0x32b63558ca38d5e 0x2bd465ac0f91e89 0x329e65383209acf) (w 0x50c5f989930645 0x264e0ca8cb90a2a 0x13246e1c9631e49 0x136c1924deb8dd6))) (q (q (w 0x385610b86ad1bdb 0x26fe0ce8217137d 0xa94005820319c9 0x39764df8d8b0cba) (w 0x39f642e868d10c1 0x1aba710ce210641 0x4ac6f546a58d4a 0x5ec3278e15139e)) (q (w 0x2f742ef8e5c9d43 0x3a844df89cf0986 0x2ee462f49bf82f6 0x94c1fe8dd09cbb) (w 0x132440589631d43 0x39744e784c3091e 0x2c34152880d028a 0x5ec0b289bf1bba)))) (q (q (q (w 0x23924dfc8010ff2 0xccc24a849109fe 0x14f46e382e105ca 0x1c7449589030682) (w 0xff430787890f0e 0x38d4261880b04a6 0x26fc35288e58b9a 0x1ffc3fd88010fc6)) (q (w 0x5944c9817b100a 0x1fe435980030a5e 0x1f2c26489629327 0xba43d849bf97e6) (w 0x16e410149cf8f8a 0x1c447b984f300ba 0x50c35683230d5e 0x202a72eccb90a2a))) (q (q (w 0x240a776c4971d42 0x3c2e12983fd1e2a 0x203c3fd82e91016 0xd6c2cc86229ed3) (w 0xa9446e865507ea 0x2aa40cf864716e2 0x136c0a2831f0d5a 0x13ca2ccc4970d66)) (q (w 0x2ca7b6c6ad0e22 0xdc21287610c86 0x3db427b89630a72 0x80c02e805100aa) (w 0x125c1748599064a 0x188a2ccc7fb1c42 0x1664407464396e2 0x3da42f385d90bca))))) (q (q (q (q (w 0x23d27b4c7f91002 0xba4776833f09ee 0xba46564eed892e 0x3da440787fb092e) (w 0x65440287ff02ca 0xc29789931cba 0x16e45c549938d66 0x286c2798b8b80ba)) (q (w 0x50c3568f250d5e 0x31fa656ccb90a2a 0x178410b8f699cc2 0x2b8e1298ae29edf) (w 0x1a040cf859b1875 0x30ee5ee87cb0d06 0x3dbc6f58c7f0bbe 0x7c45944deb8606))) (q (q (w 0x166c0998c1301f2 0x2f741ad8683006e 0x119c19280e70606 0x1aac35284db0a22) (w 0xc0c4d88cad0d5e 0x171a7b7cddd08de 0xa1c29e4f75876a 0x1c6c4da892b0c22)) (q (w 0x94c1fe83410e32 0x6546f58f6e850f 0x264c18189b1195a 0x14bc359800308de) (w 0xa747b98d569bd7 0x2ca7b7c323033e 0x10a4006802d1bee 0x86c730866506ae)))) (q (q (q (w 0x85c717821d0bd2 0x1abc35689b1033a 0xb6c735800c9eef 0x136c0a38f7716b2) (w 0x22dc63c4f779362 0x258c21280b2916f 0x3db413d805100aa 0x22dc2ec820300ba)) (q (w 0x3dbc7b98035158e 0xc8c14e828f1aae 0x1464d88f77064a 0xa45bc1fd18fd) (w 0x65429786b300a2 0x1acc0018deb1cba 0x1e0c42d40519326 0x3db6422886310be))) (q (q (w 0x3dce449868d1115 0xff4785843110a5 0x1e0c43a44319ee6 0x10c4424887d10f2) (w 0xb2c2ae8b9b1eda 0x173410b8e351cc2 0x1abc7178bf10c8e 0x3dbc0cf84db0d5a)) (q (w 0xbfc17a82df0d66 0x1fe44c98deb00a2 0x1acc001852f02ca 0xc940fe8c7880a3) (w 0x2b8c3ae8dc68863 0x371c3ae88d68f07 0xff463d8dc68ebb 0x37ae29688029327)))))))))) (q (q (q (q (w 0x11ac4d4405180a2 0x18841e8842a9e17 0x24b44814f6d96f6 0x1acc6e04f739b8e) (w 0x13fc27d872a9b83 0x3de627b853a9eef 0x203257acc1315e9 0x1a2c43f4f7b8c9e)) (q (w 0x3dfe792880c9efb 0x1ff40ca85150d1e 0x35127c0c0510752 0x130a604c1a51812) (w 0x91c129880b11a2 0x154c7b84f838d66 0x22ac7978a11100e 0x1a3c4048713101a))) (q (q (w 0xcac7c186910682 0x1ff43fd87e31002 0x5ec3fc81650752 0x144401852f1f02) (w 0x125c7b389f89f0b 0x59440787ad100a 0x200c3fc852f0ff6 0xba45c94f679f0a)) (q (w 0x3d2c4044b93892e 0x3bb449586910a72 0x255c408871b0c8e 0x125c1748ad3067e) (w 0x1fec40087fd0656 0x14bc3f1880f100a 0x5947c28f6702f6 0x1ffc02888030ff2)))) (q (q (q (w 0x3bb602887fc95a7 0x23427a5c6eb1019 0xa1c40584c304ea 0x5ec3f188010656) (w 0x3bb4297849b1f02 0xc0c3fc81650d66 0x29ea569c80515a6 0x17644854eed8366)) (q (w 0x202c40486c90f52 0x374434887610eae 0x125c1ff85150a7a 0x1acc40787ad0936) (w 0x1ff40ca880102ca 0x1444018ad30a5e 0xabc1fa8c0e9ba3 0x3a8455e853d1016))) (q (q (w 0x13fc27d88c31256 0x1a3c38b871b09ee 0xd044a588091022 0xcac34884970d16) (w 0x37440bd87e3101e 0x14bc3fe880102ca 0x1443fc880315a6 0x203475e8808855f)) (q (w 0x1a2c408868f0d22 0x94c12887ad1016 0x1fe43fe82af048e 0x1463ff880500a2) (w 0x171c79a8b7b19fd 0x157c6b30bb2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,623993719151244479538979348567),(2,2877773149089082458118),(7,2312474501305282226789636700233798),(8,10847144907794660253719),(9,846849518089030855946956030024),(28,954875282531164297),(31,1049431081818857606),(32,71939757079054428111249543),(34,1121515067961442473),(36,53199119357155448965939336),(40,67708074110151993295380633),(47,9187451442788792991913),(62,1121523314298642585),(72,113261375783055),(73,117659959230615),(95,6937411062853300203674309803769935),(108,3579060206902842753046),(110,64383048328715367900954771),(131,129207717478605),(132,129206576603334),(144,8781582520427289559175),(156,977398780709625999),(164,102265051635847),(168,1094477526070419595),(169,7140032177226189398194071995605024),(203,222104838832168),(227,8597191663976556691608),(250,16309379303),(293,129206576603278),(295,15503966415),(299,1842034374364004401),(300,11806208971389213605905),(320,4868293345967603203088656224075916),(322,1080969475564880016),(323,5050775587399456383787711003484192),(341,75264635291046463315312792),(343,5132046387855465218671620260184208),(406,1134992872366907451),(408,1842040971433844776),(410,129205167055005),(425,1826894),(431,1080977169931051089),(433,1139539913442230472),(446,69521425950599287017750671),(466,20771479608897131179524977966769889294),(468,2064570),(476,936862535504150670),(478,13245271208861257801798),(481,869297544769151130),(482,61147003124512628533347499552801423432),(485,122059885224090),(487,62871706699349633019265160),(498,871584749912597875665628561425),(501,1044936275129999447),(502,1085495067505451184),(508,16175055055),(516,1013429227197423769),(517,132505379938511),(518,116562259992721),(519,123709286916303),(526,123709286916241),(527,132505379938449),(528,139104932995265),(535,1080987069898670224),(536,5132063721132225531987548104245387),(545,9150422813659485626426),(566,73752592536779443454320793),(568,9187550532425552830630),(573,9187577560622870315190),(574,9150548930945954291766),(579,67103316034431699526033555),(585,1121523865061171383),(589,2064443),(593,1117015863091470423),(598,136903762043084),(601,9187491977930661314694),(606,9187564045425740357849),(609,139104932995244),(615,1117015867454570648),(617,8302034753246746378385),(636,1837537373954220104),(641,4575211411229903487004),(652,75263934305764462627651741),(654,9187491980683265704093),(672,1085496717980688557),(690,931039112868091513011654033446),(706,999917328803635350),(707,36271648864101102147436584),(716,104090618497910110695773452148402214051203877646307494880334061600),(720,626472622171621152804904214728),(743,13577366650333239574576),(744,136902150979737),(745,896308694488260742),(746,2064499),(758,76171219038350535755956428),(771,1982571),(772,133604824416456),(778,1982523),(779,1099002567986659442),(781,8781690611767021273263),(783,2064626),(788,1139544311555645621),(791,93696068076206599713513494),(801,8892402627796626997393),(804,138555109056627),(815,1121531011081502901),(817,9335169527061702672557),(819,9298262511619103187123),(826,71939609680742224103784590),(827,15704998003),(829,1117015867252736089),(841,1801508028320399418),(843,309521583996816496009782427728),(846,309519165554777856006963986464),(849,7627097172625338603273428251639856),(850,1139540463063621810),(859,1918659564040838266886),(860,162181455118376),(861,34456525915544702910005266),(862,222652312666118),(863,224851335921670),(864,224853617901608),(865,1896081971361808440),(866,34155991687204313848217632),(867,2810167),(868,3547439),(869,3252489),(871,3318029),(872,1013431975908974737),(873,111526358554691710335696904),(874,3547409),(875,9298262516566905512115),(876,3514649),(877,3547417),(878,1121524414548639913),(879,9187564047073396727953),(880,216057524879400),(881,1013428677307007121),(882,216059672625224),(883,213310893555784),(884,1783493629810917434),(885,1139547611231617208),(886,9335174030111305703577),(888,164380478373928),(890,123158188392481),(891,34156139369260888915304480),(893,3481903),(895,1950085030084919310),(896,12550750347),(898,3055923),(899,3383607),(900,2548015),(903,3547447),(904,136355885244595),(906,8781438404139701903502),(910,3547457),(911,3187015),(912,106114953126063),(913,3252579),(914,8781492448434943303822),(915,3285347),(916,222656742391880),(917,224306009833544),(918,2908499),(920,1103511113872875695),(921,1080981022584717456),(923,3023183),(925,3481935),(926,3514703),(929,3187027),(930,130307833077937),(932,3383639),(933,1116992773347090489),(934,134156727894231),(935,3514711),(937,132506923581645),(938,8929296118144344219787),(942,34156139369260889183739936),(943,1103483076057931942),(945,11806208973589243494429),(946,8892402621749313249456),(948,195164521971718),(949,1661885444017373222),(950,1116998270905163831),(951,3449191),(952,3481959),(955,106115154411680),(956,8892402627248079315142),(958,1053937981860438171),(961,279807093454708262015361998880),(962,1085473625417785504),(966,8855301942176215605295),(967,1035943925054292115),(969,36573843430029008950460454),(970,1040432130981970062),(971,36574286156398625823326246),(974,14161502355),(975,1445717610041311280),(976,34156139261156903793066016),(977,1085473625149415596),(978,83568722632727),(979,4464634531228745654297),(980,3383631),(983,8855301948225745174700),(992,8781474434036165386382),(997,1139547609419391129),(1001,15503966383),(1018,15975961267480927002656),(1019,8486340029205837258813),(1033,12322934001327489499206),(1034,1071985919098437771),(1036,1080959577744744497),(1041,13872496542763753201720),(1053,1589797059895312398),(1059,8486511180284925698087),(1103,133605160050886),(1104,8264925050529462878257),(1105,14832836817),(1106,8781650092016033931406),(1107,968358042658816138),(1108,911181903773496907051444265040),(1109,3383655),(1110,2941249),(1111,132504104575136),(1112,9150621011627119288416),(1113,3088695),(1114,783720353071489158),(1115,133053457719435),(1116,71939757236698009872507022),(1117,999920077649698973),(1118,83571004678233),(1119,136349643186265),(1120,136354877808745),(1121,3449209),(1122,1445722007819452472),(1123,1445722008624889912),(1124,36574286156377732283760672),(1125,3088753),(1126,9150593986187708997784),(1127,601710798849976560801864597704),(1128,1139543212849234093),(1129,119311441690777),(1130,3383599),(1131,13577312604388730871887),(1132,3088737),(1133,299615645461932312132019552281),(1134,36574286124865180886564896),(1135,13872496542763753201752),(1136,129207381934287),(1137,131951059804241),(1138,23112771405690877612637119500729578486654566662173),(1139,74962367014719950362837190),(1140,119311240405195),(1141,71939277598836844201033870),(1142,16980344949),(1143,1094475876802936979),(1144,1589837196700614712),(1145,1117024664621260968),(1146,1445708812874612768),(1147,1058448728514674830),(1148,11142297321521979711530),(1149,12550619179),(1150,828762948495417479),(1151,606664070275091081228256510154),(1152,3023151),(1153,11806425149669892284448),(1154,8855139778499468304443),(1155,129204092354606),(1156,8191322754810400415879),(1157,55501394701051333422296574376085823536),(1158,1094477525801844870),(1159,11437526296992653131814),(1160,1135043461982617785),(1161,36574175493949131160223792),(1162,1062978716488294539),(1163,837771247731761298),(1164,139104596893867),(1165,1139543212648366288),(1166,9335137999664885350570),(1167,1040449725315334286),(1168,123705796829338),(1169,1121523864993988761),(1170,1139547611231568050),(1171,869296444452176025),(1172,55314591967526261657600136),(1173,3514721),(1174,2892097),(1175,1445708812874547232),(1176,8892344075504450085024),(1177,24181431311148993462222862),(1178,10537361542),(1179,102814740168732),(1180,123709890896079),(1181,1139534415280070816),(1182,1040449725382910154),(1183,1139534414675706009),(1184,139103322218696),(1185,1139531664957218976),(1186,106115288629401),(1187,139102114128026),(1188,8781690611216795689130),(1189,29319845722916825407553568),(1190,129206240559238),(1191,14899601486),(1192,1445681871819423758),(1193,34156139261147557071765518),(1194,36574286156372784414244886),(1195,36574286084320138514333728),(1196,2629943),(1197,19647073926779507122053142),(1198,3449175),(1199,3088727),(1200,106114617548960),(1201,16980353224),(1202,136345952133207),(1203,136354474958935),(1204,2892119),(1205,9187573042176412975271),(1206,9150593972441799458873),(1207,869297544769192109),(1208,842274297670418578),(1209,2892079),(1210,1589797059895279630),(1211,842269349062525062),(1212,999917878961684627),(1213,8781708627814328426662),(1214,1062978718233223343),(1215,14899863727),(1216,132504104665263),(1217,113813077770374),(1218,1139547611231699122),(1219,94018647244934),(1220,70428415494743934782554318),(1221,19647258394225192422604814),(1222,15503990991),(1223,2892111),(1224,1589814654229069838),(1225,34155991763780352463994912),(1226,136902151110825),(1227,1139547611231748312),(1228,9335137999662871871633),(1229,123708011643033),(1230,123708011634841),(1231,120960373612683),(1232,1044962120432017583),(1233,106115221545133),(1234,16912933043),(1235,13208413754460270542886),(1236,116560246309013),(1237,8781492448984833335435),(1238,74962293218737005958398120),(1239,102816619602090),(1240,842274297670213779),(1241,8892402621749917253808),(1242,3481969),(1243,132504104632497),(1244,869295895233290408),(1245,1661894789933236280),(1246,1116994424628682904),(1247,139104932503705),(1248,1089973926376145066),(1249,132504104665261),(1250,76171219038350535755694252),(1251,1116998273120780461),(1252,1035929631336022183),(1253,932325396946477190),(1254,113809252556943),(1255,9150404794861318774800),(1256,71939277589826895831220359),(1257,65289669010057027776749704),(1258,102816753819802),(1259,98967926169768),(1260,101716906614956),(1261,1400645325454360590),(1262,589328980125787104889837568134),(1263,36573843362457421347078166),(1264,71939720181062681064751242),(1265,9298167940976341516444),(1266,1116976274834137143),(1267,131949784834155),(1268,1139543212648243404),(1269,85222285721734),(1270,13872496542762075086873),(1271,13208332681418425950255),(1272,1071985919098314891),(1273,8781708647057862475918),(1274,596759038729692485308101558416),(1275,8781708649256885764235),(1276,96718529974000387191210001),(1277,13577312602189237444625),(1278,13872496541113814548536),(1279,1139543212648317098),(1280,1139544862318485724),(1281,105561236906039),(1282,1139532765609935048),(1283,34156139369243293977493518),(1284,999917328333758611),(1285,1117027414004408500),(1286,1445686270402904086),(1287,9335174031209408135340),(1288,9335174031210683580598),(1289,97025631621564175435104288),(1290,999920077649698963),(1291,69520872399639044158505094),(1292,16980476021),(1293,1103514963975757970),(1294,106115154444457),(1295,8781686130709462900941),(1296,16980344941),(1297,1085497268072218825),(1298,1035929630799093894),(1299,12987070831177165439005),(1300,1589827849979445286),(1301,869297544769233071),(1302,1661876646850478150),(1303,1139540460647669941),(1304,1013428127551529110),(1305,133605092835482),(1306,123709890961623),(1307,999917328870465671),(1308,121510599164104),(1309,8191349782456284356758),(1310,134704738697353),(1311,123709622509772),(1312,968389382498336903),(1313,299601136580997818730529767462),(1314,136904298930380),(1315,1116998273120706712),(1316,15101305032),(1317,13872496542762007986201),(1318,9187577558973267247304),(1319,616566078620208645728298672294),(1320,69519986937908557633470598),(1321,8486326530506415587462),(1322,16040878255),(1323,6383294111765882896523),(1324,1099011915781652655),(1325,9150454355355659141272),(1326,132506252378321),(1327,1094477526070509718),(1328,1013431976446238880),(1329,74961702850856956909060248),(1330,1094477526070542490),(1331,1013431976714641568),(1332,139104060383445),(1333,8892344075504718643412),(1334,977398780709625990),(1335,34156139337730741036646417),(1336,15973671119),(1337,101716906573991),(1338,1094496769738989718),(1339,1139539913240846490),(1340,1071953480082833547),(1341,8929061902373466046630),(1342,9298240006267967496396),(1343,12986944727638752886809),(1344,16980541665),(1345,136905573990569),(1346,999917328870744214),(1347,1400655221998616608),(1348,4316799350066922192914),(1349,34155733468823776722681870),(1350,8191322758108935544970),(1351,1135043461982658740),(1352,1094498968359362743),(1353,828762948898046099),(1354,8302034753246612430993),(1355,1071983718934585510),(1356,8634076146573720010956),(1357,11806479192865420607517),(1358,133605831123122),(1359,72543851211628798608523421),(1360,29319698144468883111936022),(1361,106115221397657),(1362,123709622419609),(1363,70729761424860112020193434),(1364,134702725243050),(1365,1040449725517127830),(1366,8781650092566124912779),(1367,1139541563380875469),(1368,29319698112943136233275424),(1369,824257699600760999),(1370,1085497818096238760),(1371,136902151184556),(1372,8966176068551893532811),(1373,15772401839),(1375,869295894494970001),(1376,1035925232752582790),(1377,71939757254709658328088714),(1378,55917283791708376690819104),(1379,100616656593031),(1380,106392593294463480296775777),(1381,100615582834774),(1382,29319661219450040407744537),(1383,299615645646426784365235789894),(1384,586850075887736166076705276042),(1386,999917878962176135),(1387,8781650092566125297799),(1388,8781618568468245332103),(1389,34156139369260889183813712),(1390,1058442130840731787),(1391,69521425955105635693084872),(1392,16175128798),(1393,111225344855148633803726895),(1394,8486331036855090659496),(1395,12322934001327489499150),(1396,1067476821644869837),(1397,136901614297260),(1398,824256049930616982),(1399,29319845722928921511723030),(1400,869295345343209638),(1401,76472675432724834878128272),(1402,6899906536868456636566),(1403,101716839465128),(1404,8892344075503443116185),(1405,1121529913046130869),(1406,106115154485424),(1407,15772475506),(1408,1121530463808970968),(1409,1139547610761887858),(1410,623997044324505297010300420268),(1411,16980467917),(1412,1080992019110232231),(1413,1121529911972389045),(1414,139104933011692),(1415,1058467972988420301),(1416,9298276039463033012434),(1417,36574286156395326617550880),(1418,8892402629995448893585),(1419,1058467972317143179),(1420,74962293209729256948105416),(1421,139104530301141),(1422,36573843362462369485094944),(1423,1139544312227045589),(1424,1013431976244936864),(1425,1585388571379564624),(1426,1139544861982859464),(1427,100949475365906288218857546),(1428,98416425255046),(1429,1040450275608510671),(1430,1121528814205984976),(1431,96718234826095207838384153),(1432,101167352135815),(1433,9187577550725185020087),(1434,8302034753246813847705),(1435,1013431975707648145),(1436,299615645461891771489036132384),(1437,4888650045273050160963861810184224),(1438,1040432130444902538),(1439,139104395952333),(1440,1040449724778430602),(1441,828762948696940713),(1442,133603213631642),(1443,34156139369251542462447686),(1444,1071985919097937995),(1445,139103120826522),(1446,76171182144862937690120394),(1447,4464548965583463874585),(1448,12618009843415447429145),(1449,91819019985034),(1450,15201256648396795215928),(1451,12655605966224877092920),(1452,824242854582960266),(1453,15772401871),(1454,15772426447),(1455,1139547609688015048),(1456,1139547610761756872),(1457,122060555313227),(1458,12550619187),(1459,106115154288793),(1460,999917328870269063),(1461,29319845722916825407553565),(1462,1589819052812550214),(1463,139103053611165),(1464,132503232192657),(1465,134702725243034),(1466,132504104468625),(1467,8929296117045168758982),(1468,1085498367919333575),(1469,1085498367919333552),(1470,76171477315286115515269330),(1471,614090803816416128956676489358),(1472,1094504467595583690),(1473,1139544311555875029),(1474,1139544311555596466),(1475,123624987840968476690931730),(1476,103375628089503363965288518),(1477,130305953980587),(1478,1094475326778867880),(1479,8523395679382683197575),(1480,100957481266335730660638790),(1481,299610809352780439751368302624),(1482,1094492920508293259),(1483,1058466872805515403),(1484,534854176828931903333271257224),(1485,74962256325246109491724454),(1486,9335146996966924705946),(1487,12550815901),(1488,29319845722916825340444701),(1489,76473450479736795956920521),(1490,1139543212648243401),(1491,102816082534539),(1492,129205166907531),(1493,118207768879242),(1494,8929224051753341321418),(1495,1090000317541171405),(1496,8892344075504718610592),(1497,12618036865563303231567),(1498,1540347076943732806),(1499,623994324130717185556325417147),(1500,129205167038618),(1501,968384434159108234),(1502,599233709365916787164931801292),(1503,1094477526137757862),(1504,534854176828936409132123234440),(1505,8560298174177856389209),(1506,14832697501),(1507,826975985876267147094949167174),(1508,8191327264457543041159),(1509,16979435613),(1510,136902151168176),(1511,9335137998013805895825),(1512,71939646596776408078729384),(1513,8929061901822569136274),(1514,15772475614),(1515,1085496717980852429),(1516,12987070831177098764368),(1517,8781492448984833540251),(1518,136903761952921),(1519,16175161566),(1520,1121502421899804825),(1521,8892389116998885998797),(1522,76171514204260216671240372),(1523,136901614207129),(1524,8634098642579275219111),(1525,1121523865061171353),(1526,1094496770006950035),(1527,1139547610493149365),(1528,139103993299117),(1529,139104932823221),(1530,102814740201606),(1531,76171255940846431783010511),(1532,73148830697834615089316020),(1533,1090000867967975594),(1534,139104597450925),(1535,842273746773524627),(1536,1121529912375042229),(1537,102816619602074),(1538,8302034750498034778272),(1539,1121523865061089449),(1540,255041945181199821217651351566),(1541,65288783422205408773849233),(1542,75263602025646816876478609),(1544,9335137998015416770772),(1545,842273747646120104),(1546,8523238036351483216022),(1547,977398780709626007),(1548,1121530462130831532),(1549,65288783476248604570755208),(1550,133605830877331),(1551,1139547611231781064),(1552,8892393620597372199057),(1553,130307027779789),(1554,1139547611231625431),(1555,73450729886136926427529384),(1556,999914029798981786),(1557,1121529911972421813),(1558,819738705199775883),(1559,8781618566815152193671),(1560,76473745663680668939780273),(1561,75263159357832243644145800),(1562,129207180632271),(1563,1089994819244777677),(1564,9335174029561080512725),(1565,9335174009766783844505),(1566,139104597401773),(1567,8892402629445894381713),(1568,134705946730703),(1569,1589832798117167152),(1570,1008925627905581208),(1571,9335169523761758757043),(1572,36574286124867380446691360),(1573,106115221364881),(1574,102814740267142),(1575,12550627462),(1576,106115020071065),(1577,106115221397649),(1578,136902151168160),(1579,106113610752145),(1580,1094503914618151051),(1581,8966117537701804040339),(1582,1094496768799236243),(1583,1917043),(1584,133604757094517),(1585,1094477525197996179),(1586,139104530170069),(1587,869287647553724561),(1588,1661881594719895584),(1589,106114214731921),(1590,12987052816778589241376),(1591,1040450275608486035),(1592,74962256325246109492125894),(1593,134702590951592),(1594,1121523315305160857),(1595,130306356682952),(1596,76473708765688922161709228),(1597,1589832797848731696),(1598,34155991763778151360233489),(1599,1982698),(1600,1094493471136932041),(1601,136902151078048),(1602,1139547609419415733),(1603,1094503917571219657),(1604,139102986346610),(1605,139104530301109),(1606,9150620988537844391975),(1607,1089988771796639923),(1608,1121520016837714127),(1609,139104596926637),(1610,1135041812513890484),(1611,623997044361371742119478616244),(1612,869293696008650897),(1613,106114953126033),(1614,100952795824878851417890895),(1615,68613440138143526198296711),(1616,8191327264457945694343),(1617,626471715292262006813947789344),(1618,102816082509963),(1619,11142675691510643941390),(1620,8966176087794957631635),(1621,4612122915974116933661),(1622,76473745533057585162461330),(1623,1058448728716075162),(1624,8966189605742276329642),(1625,1080994218401956011),(1626,100615582834826),(1627,123709890822301),(1628,12550750365),(1629,133605831155925),(1630,8781442908838572466311),(1631,129205167055002),(1632,1094503917571219669),(1633,71939277553795349765021835),(1634,8781546491630270398599),(1635,122060556288147),(1636,8781695141208057569449),(1637,1585388571379564576),(1638,5030594721826793219665755435696280),(1639,133603213615274),(1640,85768417058849),(1641,106115020095641),(1642,106114483224721),(1643,133603213394067),(1644,8117409653533988520083),(1645,15532703509397612847192),(1646,105563586043937),(1647,73450914551754191149842636),(1648,1121529913046163637),(1649,1040428282691272873),(1650,12550750355),(1651,9335092949373081411738),(1652,85768416796689),(1653,7933036814230610911367),(1654,1139532765609918618),(1655,124258908258418),(1656,999914579554394259),(1657,1103514961828012178),(1658,14899863598),(1659,67103352950441140731068550),(1660,9150670557827942441133),(1661,1950085030084952078),(1662,1589864679927570446),(1663,8265082710607321956496),(1664,1925327),(1665,8966135548799832473746),(1666,69521425950599287017750662),(1667,133605831139506),(1668,8966135551548611543186),(1669,623997044361407791257462661287),(1670,71939609680754869359984774),(1671,968391031765778567),(1672,1135039063399309484),(1673,1071970524324905102),(1674,1040449725651321031),(1675,1071985919098740906),(1676,599232499111764944048062873734),(1677,1071985917487825005),(1678,1049460773398061206),(1679,1445686270402904102),(1680,1139543212648366256),(1681,1071983720074961031),(1682,599230082293228958457462407307),(1683,1080994218401956017),(1684,1089992620221554834),(1685,72543814246023676207759392),(1686,9335146998065966678170),(1687,139102986543277),(1688,1049465171377447046),(1689,1035947225669755014),(1690,1139544861915381928),(1691,139104597303507),(1692,76171182144862937689718954),(1693,13577312602188029493265),(1694,255035295166715121084143968278),(1695,79170139185167),(1696,113259361722383),(1697,105560699969583),(1698,12322888959833724805134),(1699,594280739987681627871027519520),(1700,626469297367290732451278209197),(1701,8781442908838840983698),(1702,1071959527463968938),(1703,1071959527463968941),(1704,8781492451183923945640),(1705,842272098110234792),(1706,1139547061408850093),(1707,1139547061408858292),(1708,824256600088977543),(1709,76171477315281164759933111),(1710,8892389086209204658342),(1711,122059348205715),(1712,71939609680763667063554182),(1713,8966189605742343676070),(1714,1071958427885191337),(1715,824256599887650954),(1716,65289410570967669760229511),(1717,9335151511013455913098),(1718,71937949244090909535092874),(1719,9335169526511208620205),(1720,9335124487216131694765),(1721,1139539913509036205),(1722,102816753819818),(1723,1085494518353567920),(1724,76473413397078220452782240),(1725,601708380518645410685210747014),(1726,8634076141075893010570),(1727,1089998668676251814),(1728,1121530463204679852),(1729,8929066406522781909138),(1730,869296445190406312),(1731,106115288719532),(1732,16175194339),(1733,1139544862251368620),(1734,76473561182699992212930731),(1735,16980533461),(1736,8781483441785578791054),(1737,8781708649256550097071),(1738,8781492453932635881642),(1739,8781708627814932406441),(1740,1121502421899878560),(1741,15973753047),(1742,85770296369245),(1743,67103352950441142543122578),(1744,8523413698176957669511),(1745,8781442908838773792903),(1746,71937986160098704962502801),(1747,96217066512527),(1748,8634089657372602122444),(1749,139104060121269),(1750,1004399485672153223),(1751,130304208887976),(1752,71939314343690258917744806),(1753,132503232192687),(1754,16980476104),(1755,139101644103851),(1756,11611234429),(1757,1067482316853862573),(1758,1085496717980590253),(1759,9187577558973266985127),(1760,1139543212715401392),(1761,139104933011656),(1762,1067475718978773158),(1763,12987016787981905813536),(1764,589330187723269991831885406374),(1765,13577348635934797389872),(1766,6899915548466362048683),(1767,65289410570967669760229521),(1769,9150454355355390812312),(1770,139104396075228),(1771,1121528814205984944),(1772,1916987),(1773,914332989407846546),(1774,139104932954293),(1775,16980541640),(1776,134155586912370),(1777,139104597450987),(1778,1917114),(1779,1076490618572988554),(1780,9298276039463032750258),(1781,1826902),(1782,122610379088042),(1783,869295345209016488),(1784,16175055023),(1785,13208337187767973437478),(1786,599232499111751435999570624679),(1787,101167351849095),(1788,75264635363083714307678358),(1789,8781442908837834277003),(1790,123708011454480),(1791,106113677393936),(1792,869283246352506959),(1793,9298276032309361516649),(1794,15101190319),(1795,71939794188743396533059756),(1796,8265069165717538734161),(1797,932341339932188806),(1798,828762948898177171),(1799,1098979471732318311),(1800,589330491578245561001303982219),(1801,8634098665670831399066),(1802,9335151509913206218925),(1803,9039904513996642492566),(1804,819740354534367366),(1805,1067447680156934282),(1806,1121528811319910573),(1807,102816283811987),(1808,1053945129088696492),(1809,8633918500243850543278),(1810,16980476129),(1811,132504104657065),(1812,968375087236792473),(1813,72846562340433964538658987),(1814,869296445190471852),(1815,139104395952301),(1816,1949911),(1817,1949903),(1818,130304678707373),(1819,1013431426757615773),(1820,73450729886136926427553966),(1821,584369360253532965990552436874),(1822,56524108186546687029100686),(1823,842273747176341672),(1824,1103484724587085992),(1825,58337570707452373950128295),(1826,106115221545129),(1827,136902151102633),(1828,129205167063215),(1829,102816485367922),(1830,1089995916138832007),(1831,106113677795424),(1832,1094498966211616915),(1833,115462614106266),(1834,1094496769738989703),(1835,999920077112828061),(1836,134154512908402),(1837,8781582520977380917383),(1838,1139547057717362845),(1839,7121285486199533084817),(1840,133603213631658),(1841,842274297670353043),(1842,869296445190447275),(1843,869293695605997728),(1844,1094477526137757831),(1845,6899911046515666509959),(1846,7121285486749356015784),(1847,1094498966681591986),(1848,1139547059328016539),(1849,8191349782456284315798),(1850,9335169523209788121261),(1851,72241951838654163737788620),(1852,626472622319213125292392915116),(1853,1139547609755197624),(1854,133056612122702),(1855,136903225057464),(1856,8781474434036232470663),(1857,1058470170803429546),(1858,118209782145048),(1859,76473708765688922161709233),(1860,76171182144862937689759914),(1861,79172420902959),(1862,842273745968119942),(1863,968375087236792467),(1864,1040432681274720431),(1865,5132063721132225743660579619758252),(1866,626472622134709626617797697708),(1867,589329282504815960585776996486),(1868,41376744824048500102085377438501716102),(1869,1917053),(1870,1982589),(1871,1826912),(1873,5111783787408689352836095596200105),(1874,113256610586695),(1875,886440332726693785998235131942),(1876,1892477),(1877,9298280542513306992820),(1878,4464580488031405129753),(1879,122608969900166),(1880,133605092581515),(1881,19647258430254539801411598),(1882,824254950418882710),(1883,102816082665619),(1884,1139547611097211064),(1885,1139547611231748280),(1887,1085495067438227601),(1888,133605092442262),(1889,133606300901577),(1890,133605092892873),(1891,8191291231260732776587),(1892,8965959894120512241802),(1893,1094503914618151085),(1894,11806425149670160719904),(1895,1121502422369714342),(1896,106114617442449),(1897,71937986182620551457398954),(1898,1094477526070567051),(1899,279794095952431733781381193750),(1900,8191327264458147258515),(1901,9150688561780017922200),(1902,1076485117055426698),(1903,8744797145060078903469),(1904,1824026575072108616),(1905,56524034381553793181565066),(1906,747805852612901954708832616486),(1907,98967926202513),(1908,1842038771873669164),(1909,102816283861139),(1910,73148535320217816925634729),(1911,1058448727306551430),(1912,15772115083),(1913,129205166817414),(1914,1094496770007195795),(1915,8781708621766947094667),(1916,71939609680763667063554191),(1917,7895909093815544946774),(1918,8781582524825738797191),(1919,8781708647057929658503),(1920,8892389113697330872488),(1921,8781650092566124830859),(1922,1121530463808970936),(1923,1121530462734844057),(1924,8302034751044568981649),(1925,134702188167317),(1926,4827792911429812183138106617438374),(1927,1121529912375124149),(1928,1085473625216540847),(1929,9335137998015349260457),(1930,97025631585535377879203872),(1931,6530926612800183943316),(1932,64684246671374755394920582),(1933,1139534415682338969),(1934,8302034753247350784207),(1935,123709823795354),(1936,1013431976714248337),(1937,128657222451259),(1938,139104933011676),(1939,123708011618457),(1940,133055268962363),(1941,136904298963161),(1942,136902151151776),(1943,9335174031210683621558),(1944,1085497268072161446),(1945,950361788171845811),(1946,1139543212648169648),(1947,8302034753246746648721),(1948,9335065933273479315616),(1949,1121530462734917785),(1950,9335174027912148689113),(1951,601710798849972047855851192454),(1952,1071985917487882413),(1953,76473745654671270997672136),(1954,824242854582894726),(1955,1139547611231355037),(1956,626472924366146514227314466984),(1957,1139547609419415666),(1958,1139544311555612853),(1959,7969822186296535220247),(1960,8892402627246401388689),(1961,1085495617529675945),(1962,9187491980684071370912),(1963,42041886293353041827052630464945422550),(1964,65288746582760457151651976),(1965,616566985941803192001534238888),(1966,869293695404605585),(1967,11142189240628413808657),(1968,73148129617964379319517330),(1969,138554170064950),(1970,309521583258879161472656015392),(1972,128655411306666),(1973,16242262141),(1974,596759038729692493554572984464),(1975,76473708517959602950963354),(1976,108202661326189092844003375),(1977,279803768724178326555694850080),(1978,1071986469458231435),(1979,1837521980522823709),(1980,1585388571379499040),(1981,139104933027954),(1982,138553498271803),(1983,139104932823154),(1985,9335174020204157345839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573450,get4 s2573450 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573450 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a27fc6cb0d99 0x8ac1a181a105be 0x14629680508d97 0x67a366c5890d05) (w 0xa5c7104abd9c6a 0x1a041ec8bdc95a7 0xc245b9815d02b2 0xb40574b7381be)) (q (w 0x335c0f88213001a 0x3d92607c069064a 0xf5436e46a18d42 0x77432880b7015e) (w 0xa0236ec6830d02 0x17a41ed85e507a6 0x1bac2648bdd183e 0xf6e0f883248503))) (q (q (w 0x26a26e8cc1315c9 0x119609a812d08ca 0x2432750cc130645 0x67a75ec3231752) (w 0x642324f65856e 0x119607c8b3105b6 0x2f7401b865f0d01 0x148c356465f9866)) (q (w 0x197e184865d0cbe 0x1a0a619c68f10c1 0x37c0964f678b2e 0x2b9416881349f03) (w 0x196c1ad807d073e 0xc0c5ee86830d02 0x3e162918d2e80fb 0x29ea61dc3031875)))) (q (q (q (w 0x3e1e34186eb03ae 0x67a579c0df15e5 0x75c75d4f879f0e 0x46416b82db054e) (w 0x2b1c006806702b6 0x148c1818f87033e 0xb6c0ea812c854f 0xa9c06d80f5033e)) (q (w 0x1f47a38a7a854f 0xc0c0ce81991f0a 0x67c00c8f8080fb 0x6607c8ac705b6) (w 0x2bca153c303054d 0x6449a82a70cbe 0x1454181807d1876 0x1f627b8dd48033))) (q (q (w 0x302a153ca130685 0x1784586465f85fe 0x2bce06f81309427 0x3baa4ccc6b31331) (w 0x1acc61f4c0b8536 0x276e4ed82c89877 0x3a5a61fc0630161 0x87a775c6b30aae)) (q (w 0x3d1e03481f30bba 0x15da7c3c6670d01 0x3e2635981e103a6 0x1a760b883370d39) (w 0x1cf44958bd9017d 0x1be437e848f12ba 0x67c11383110dba 0xc94607802d03ce))))) (q (q (q (q (w 0x1f8c0a18ebd16e6 0x20341a983fd0d3a 0x201c34488090d0e 0x2c1234ec8111d52) (w 0x2dc40cf85970622 0x1acc0a18b73181e 0xc241888f008dbb 0x15a475381e70aa6)) (q (w 0x1c4c46a88ab044e 0x32ac19b848f0682 0x202c36e87e302e2 0x201c0d283610d3a) (w 0x1a24754880d1012 0x1fec4088d410d0e 0xd4c29788030ffa 0x694521469d80ea))) (q (q (w 0xa2c0f38ea9100e 0x1f8c0a18323064a 0x204440784971956 0x1a7440187fd0ff6) (w 0x160467086428d3b 0x1dbc2b485670aa6 0xff437c87ad1016 0x302411583f507fe)) (q (w 0x203440381a506c2 0x1fec40886871d52 0xd4c35988030ffa 0x190e02887f90d3a) (w 0x3acc37c869b0d85 0x125c40381a50456 0x204440782e91d52 0x1a7432188030ff6)))) (q (q (q (w 0x3be2321c0510ff2 0xa94472469d8d66 0x1f8c79286af02e2 0x1b0e0a184db028a) (w 0x38546c586ed033d 0x1b764df864f161a 0xba43f18171054d 0xa9e4078e5d092e)) (q (w 0xa9c40486dd0c0d 0x32c09646dd9006 0xd414082a5018a 0x1b745dc819f0622) (w 0xa9c4df86c30646 0x14bc3fc88031a82 0x2c2140c07506a6 0x14414043d987b2))) (q (q (w 0xfac59186ae8503 0x184457185810b9a 0x23541fe892b0efe 0x8a440583110dfa) (w 0x2ee40f384c3033e 0xa9c4df86c3064a 0x1fec1a988030dba 0x16be2d783e0854f)) (q (w 0x1fe43fd8281054d 0x5c40bc87aa8503 0x2f743e58c1882f3 0x193c58685e10bbe) (w 0x190c14087fc854f 0x190e74d88108503 0x25c2361c29d1019 0x1b7618189b1134a)))))) (q (q (q (q (q (w 0xc9414d81f31dc5 0x190c5d481430646 0x203c24b8cab0fc6 0x1b7636e88031022) (w 0x1a92376c29d0c0d 0x181c14e8e211c6a 0x119477947cb9012 0xc0c4d8852f195a)) (q (w 0xa740fe8d6688cb 0x355a472ce611d96 0x5c429e49bf945e 0x39743c387e31256) (w 0x202c1a983fd15c6 0x23944df85cd0bb2 0x1f2c232880f092e 0x1562232c6dd1006))) (q (q (w 0x11943fc46dd967a 0xa0614087fd00a2 0xa02232c1a5100d 0x1a2440842818a5a) (w 0x166472e8cd08f97 0x3e0c4688999101e 0x202c12386b30c86 0x200c12887ad04a6)) (q (w 0xc9427385c68b33 0x26663598db90bba 0x1a02521c3111ecd 0x67c582c3090ca6) (w 0x176c58a4a439486 0x290c40645db8d66 0x176c5ee86871332 0x1d2405f49999022)))) (q (q (q (w 0x1a643384a438f52 0x290c3ab87910a6a 0xfd4212835b089e 0x6943c985810c46) (w 0x3aa41a9880706c2 0x203c17484970d0e 0x200c35988111332 0x1eb42cc85db0ff6)) (q (w 0x1fe4129880b04a2 0x10946da444f848e 0x16642278f350bb2 0x91c3fe880b0f5a) (w 0x1fe4140825104a6 0x16660d28df2889f 0x176e44b86891115 0x222e17484970ce5))) (q (q (w 0x36d24ccc2970645 0x348479a85d9072e 0x190c4728e9c962b 0x2c8e22787fd1022) (w 0x1bb640486ed1c41 0x1bb447285d9137d 0x1ff44058f8311a2 0x2c8c12982470d66)) (q (w 0x14b414087f9089e 0x35041ff8c088503 0xba4431444f8f5a 0xa9c40646ed9042) (w 0x1a44404868f054f 0x19c44658ae291a3 0x1ab435786470b9a 0x125c17483530a2a))))) (q (q (q (q (w 0x239628a86ae9197 0x1a4440489bf8bb2 0x232e3fd88cb1016 0x200a591c5d91b81) (w 0x1ab2465c80f1196 0x1c6c323892b1996 0x5c4195833f12ae 0xba424b88cb0fc6)) (q (w 0x1fec24d88d1101e 0x232e14088030ff2 0xa02468c1710fd1 0x17644054b3d8936) (w 0xd4c4068287161a 0xcac348868f1012 0xc0c00c87e302e2 0x114423940198636))) (q (q (w 0x18443bf87491486 0x125c1fe8583001e 0x2e843f1400f86c2 0x176435784f70a2a) (w 0xd4c24b800f1016 0x202440681f5100e 0x94c591880a850f 0x1a3c4048287048e)) (q (w 0x1fe400c880f0d22 0x232c140880300a2 0x2dec1ad4019967a 0x18f4799863e80a3) (w 0xa1e2a986168503 0x3c1200cc52d0031 0x6440246178ca6 0x17e61c805e8033)))) (q (q (q (w 0x239a465c6530cfd 0xe8c1ae8bb706aa 0xff42ab8ae707c6 0x6600c87fe91cf) (w 0x170c573c4d90d5d 0x35144034b238d66 0x1a444464b3d9002 0x200a33bc677107e)) (q (w 0xffc3d6488d967a 0x200c227880696e7 0x33f41924bb78ff6 0x2f6627b84db0a72) (w 0x21aa3d1c7a318f1 0x2242435c86f0d1a 0x26dc1a548918d1a 0x30661a48305181f))) (q (q (w 0x32b60ee81d10aed 0x223e4208691111d 0x37b267ec19d1b15 0xd2c4a289430426) (w 0x2b4c4db4d678692 0x3db47174ad384e6 0x2b4c1a389450bce 0x2edc1a94ad38d66)) (q (w 0xd1c12387f90a5a 0x646f28d67030e 0xa0c31b8cac9b83 0x32b63598e211b16) (w 0xf0c10d84db0d5d 0x2b4c1a38dc1195a 0x31fc6f28d67030e 0x2af43524cad8032))))))) (q (q (q (q (q (q (w 0x1d5c3d4888c957b 0x3706745880a911b 0x2ede2968801176e 0x8b26f6ce150d55) (w 0x13dc0f3853b12e6 0x8aa4b9c6af043e 0x22526f9c6c91b82 0x1e243cd860b0cde)) (q (w 0x1bc4b985cd1be6 0x6840df8355000e 0x2f445cd85810b46 0x2af46f686470c6e) (w 0xc141a28945176e 0x32b416f830f0616 0x61c6a08ad306be 0x1acc6b3816502fa))) (q (q (w 0x646f28c7f0ff2 0x1a44344884280df 0x1a4441445a39012 0x1bc321481d903a) (w 0x2e64714406f900a 0x674141482981fa 0x3de435748958336 0x2b4e67487ac92e7)) (q (w 0x9cc4db828f1c41 0x2ede17d83469733 0x379400c806f1732 0x51c1ed8e989733) (w 0x26c44b880f91652 0xa747434b2985f6 0xd1c4d889711652 0x371c405497185f6)))) (q (q (q (w 0x24ac35784f71002 0x8ac60986fd0436 0xb5c16d81a103a2 0x61c44a8d4112e2) (w 0xd1c1a4824702ca 0x6403782fb0ff2 0x312a4b8cb991bca 0x36744084b2985f6)) (q (w 0x8ac37e892b0a76 0xc56582db0342 0x2b4c5db82470692 0x25c4594835f1a82) (w 0x1acc6f28aa31732 0x6403782fb0ff2 0xd2400c406f900a 0x201c0fa861492e3))) (q (q (w 0xff4405444f889e 0x1c0df8a969733 0x171c2ad81ff1446 0x67c26c89630cae) (w 0x9e413986af0d56 0x176459186b3068e 0x2f4600c806f0752 0x1fec3fe8dc1089d)) (q (w 0x1bc227c8031002 0x25c40c38bd10ff2 0x113a4b8c52d0032 0x25c4402444f8a5a) (w 0xabc5bd8db692e3 0x30640c38345033e 0xc1418586b30bb2 0x2f460c38b74855f))))) (q (q (q (q (w 0x3066347868b1135 0x30644218687107d 0x26b467f8b81107f 0x67c2ee862116f6) (w 0x2f44182830b0d66 0x1bc4b882af061e 0x25c418289b70032 0x61c1a542af8032)) (q (w 0x113c40248438032 0xabc3fc806f1086 0x210e26c8942889f 0xea25c0cf7d106d) (w 0x326c1418f411086 0xc14157844f068a 0x1bc35989710616 0x22bc0cf42af8032))) (q (q (w 0x210e6338cd3089f 0x139c4e08cb11359 0x67c5dc81f30bba 0xc3c18583050d66) (w 0xadc3524971868e 0x9cc2ec86ab033e 0x1bc157897104f2 0x1b246534c198032)) (q (w 0x14ec4378761052e 0x219c28083ff0d0e 0x21cc3f588570f72 0xc0cf8d410a5a) (w 0x2a8c60c834902ca 0x9e413982470d66 0x1bc1578bd112e2 0x9cc4a280190ff2)))) (q (q (q (w 0xabc00c806f12e2 0x2ee42738f4092e3 0xd241a381870506 0xabc00c806f0d66) (w 0xd745674bd192e2 0x215c438886710d2 0xc048802910da 0x17340c3811b024e)) (q (w 0xd2c4e48553001a 0x3d0465885cb0b8e 0x136c273814717e2 0x7cc4e08ce50a5a) (w 0xc3c18289271772 0x6403786b317a2 0x223208dc971055e 0x132464a853d119e))) (q (q (w 0x7745f5867f091e 0xd7c6a0819b0d66 0x31ac1858aa315a6 0x4a40d081e4911b) (w 0x16043648beb0456 0x95429d89930ec2 0x21cc42b87b90a02 0xd34001886d0fd6)) (q (w 0xd7c6a086b3111a 0x31ac1858aa315a6 0x1ea447388688253 0x1ee643787570b06) (w 0x21be0f385cd12a5 0x123c0f3883b0a79 0x59475d8beb1382 0x20ee1a382470692)))))) (q (q (q (q (q (w 0x125c5378bd91441 0x202c40787ad1006 0xd240b2883b0a5a 0x91c3fc8d4106be) (w 0x1a1c3dc483b868e 0x21c4280853b1326 0x21b43f5887310ae 0xd7c41d80030252)) (q (w 0x3504551819b0d66 0x14b4123834902ca 0xc2c635834703ba 0x1fe415789710236) (w 0x46e402801900de 0x2b94094cea91021 0xf844c78ac8855f 0xd7c40088111016))) (q (q (w 0x20140c38d41030e 0x1bf4495853a8f73 0x288c0d0822507ea 0x171c2ad82d503ce) (w 0x258c4028657056e 0x1aac0cf84f709b2 0x1acc2ec8b230d5e 0x91c1a481650ff2)) (q (w 0xabc112c34704e6 0x1fe41a481871a82 0x64037811b05f6 0x61c6a08225134a) (w 0x1bc08d82fb0692 0x1ee2112c7f90032 0x3d041d184d90d5e 0x61c11282830436)))) (q (q (q (w 0x1acc3fc8349068e 0x6408d82fb00de 0x2cc46278322844b 0x203c24b8c7c855f) (w 0x370440587ad1006 0x201c007880e8f73 0x3e400880b1006 0x3bac5f588050b4a)) (q (w 0x29ec07e811d0c4e 0x9e40ee81d105b6 0x1bc1a48347048e 0x894563819b05f6) (w 0xd1a037c0190236 0x51c21847eb83a2 0xc5654431801a 0xb6c08e8beb0862))) (q (q (w 0x9e40ee81d1177e 0x1bc4d88349068e 0x8940cd8199158e 0x64359811b05f6) (w 0x195c6c540038a5e 0x47416d4019833a 0x46e15586ac80df 0x5dc42742258cba)) (q (w 0x5dc3e444318fb6 0x9c413b8d848fb7 0x1f240b587e29077 0xd1c13e819090af) (w 0x397c157486d8692 0x12a443142af868e 0xa7463f48718fa2 0xbf455e8e75111b))))) (q (q (q (q (w 0x233e17c82f3033e 0x191c29c88d91495 0x178435786ab09ee 0xb7c40188cf1bca) (w 0x12a417c82f3033e 0x14b43e482fd101e 0x236630a87fc919f 0x17343558a2f0cae)) (q (w 0x14f43ad89b50c1e 0x14cc00187c90952 0x203c296822491cf 0x9c413b819f11ce) (w 0x202c0c882471c02 0xc4368349068e 0x88c2b342258a66 0x2cf400783610b06))) (q (q (w 0x22ac40681f5100e 0x3794348868f0f52 0x202c1fe853d0eae 0x200c40787fd1002) (w 0x20044678224801f 0x215c29982210006 0x88e29982210006 0x27d2112c18119a9)) (q (w 0x3e1411285e704e6 0x55435748e78d66 0xd240cf821b0786 0xd7c4b94927868e) (w 0x239e29988e70436 0x14cc1108003119d 0x1b243d4890a919f 0x86c47387610eae)))) (q (q (q (w 0x604359819f124e 0x239e1a382470692 0x12a4485c58318f9 0x1a0c2be880f100e) (w 0xb6c359847f0906 0x14545108a6e8907 0x7440ee84831786 0x1f244db880b11ce)) (q (w 0xd1c12385330006 0x120e1a481810f5a 0xefc03086cf032d 0xf84025820b0396) (w 0x8ac114809f013a 0x1d5c36486d50f52 0x203c254853d0ec2 0x120c15488950842))) (q (q (w 0x91c6a087ad07fe 0x233c1a483470302 0xc3e482230296 0x12e40085330442) (w 0xd241a5883b0f59 0x1f24025816502ea 0x12e29982210006 0x1ffa0a5c2f71909)) (q (w 0x19ea025c52f0096 0x21ca0cbc5330a5a 0x21920e5c52d1df6 0x1f22105c7e90a02) (w 0x3a82111c8030932 0xc0c881430786 0x14cc1a482af0442 0x20346dc8e608553)))))))) (q (q (q (q (q (q (q (w 0xbcc0cf88110d0e 0x23ea154c3a90552 0x1d8436482290286 0x88400181970a7a) (w 0x14bc6a0835f0a66 0x7740c88bbf192e 0x91c13b827903a2 0x66c17c8349068e)) (q (w 0x14cc11080030552 0x9c43d642a98752 0xbe43e4819f02ea 0x5941a4834b05e6) (w 0x14cc11080030552 0x9dc0c08d988553 0x5d60ba87c8855f 0xbe43c243bf8f5a))) (q (q (w 0x12c15487fe8787 0xaa64f388088097 0x1332241c18116e9 0x3aec3758cbb0b36) (w 0x4140648b448d9f 0xa7473482d70f0b 0x233e4e1819e9077 0x9c410d88e50321)) (q (w 0x198a473c349068e 0x17647034663833a 0x7452f48fb8be2 0x3dac448889a924f) (w 0x226e72f8ae49123 0x21b2473c8e71ba1 0x388c6ea834902aa 0x304c191819f05e6)))) (q (q (q (w 0x33c2436c4210cc6 0xb5c0d881050f1e 0x2d324a9c2f915e2 0x25c627884f50c76) (w 0x19140d8844b0209 0x25ce17c8af105ae 0x220641c86911101 0x22ec1918b4b191d)) (q (w 0x34124c7c1430a2a 0x272616d848d004e 0x254a4f3ccbb1621 0x24424a9c9730b76) (w 0xd1478b49739882 0x18ec638848a93eb 0x582555caab06e2 0xd6426a406580ca))) (q (q (w 0x2f4c0138d18959f 0x66c7764b118f1e 0xbf470e8dd09647 0x2dd61478e22967b) (w 0x167c1ab839b17c9 0xbf4572828f192e 0xbe40cd8ea29787 0xdc61b8848a97a3)) (q (w 0x20d25e9c1fd0b95 0x328c5fe4bd99e46 0x233c0cf82df0bce 0x21b6713886c919f) (w 0x13525f2cc931b15 0x3066244848d071e 0x2b92633c64f1b7d 0x2a623f5c2d50fd6))))) (q (q (q (q (w 0x1abc33285e908ba 0x385c332445d8d5a 0xbe47644c719416 0x3d34548819f0f1e) (w 0x1643028ecb0b7a 0x16f6730829d0646 0x1ab2647c4df0d5d 0x226a649cc711ce6)) (q (w 0x5545dc489b84ee 0x397c609819117e2 0x315424981dd15ca 0x304a64ac2fd179a) (w 0xd1c16b82db03a2 0x329e0c08c549947 0x1eb2656c4451019 0x329e42b8175194e))) (q (q (w 0xce40258bd51bc9 0x1bdc2e68c1e9977 0x156461286ce99d3 0x167c674880116b6) (w 0x1bac707848f0736 0x329c299864f1d76 0x201c17e8eb91016 0xce40258cbb0c2a)) (q (w 0x18561d487fd021a 0x1eb2367c1650691 0x5d642b8175044a 0x2862653cbdf1bc9) (w 0xff437b8b130b9a 0x12a46f28b5b1002 0xea4653880b0b06 0x32ec40383390096)))) (q (q (q (w 0x28663678615101e 0xff4674cb5b1001 0x233c40588db1bca 0xbe40cf81750952) (w 0x12c50c82df05e6 0x203c1d4810d0672 0x5d665d88070c2a 0xc8416b80c9130d)) (q (w 0xa7430ace690646 0x5d44c3c61f119f 0x2cf65e88b3c9433 0x203476585591ab5) (w 0xbe40cf81290d0e 0x204450c82f305fa 0x2f5462f4a1982ea 0x203419c804b19e3))) (q (q (w 0x64268cc175119e 0x9dc256898f931e 0x20244738b07192a 0x20341a483470d1a) (w 0x1eb2473c533119e 0x203c2c18c7d1136 0x91c19c804b11ce 0x202c1a48165068e)) (q (w 0x5d450c88cf10da 0x201c1108533021a 0x325462f486d9a32 0x21b424784a9101e) (w 0x884467880d1a32 0x28640ba810d0a66 0xd2c0b288dc821b 0x39846b582130c8e)))))) (q (q (q (q (q (w 0x1ad473a880f1daa 0x202c127880107fa 0x39d4404860715c2 0xc8c10b8c8e90db) (w 0x239e14e8e611522 0x202443685590c0e 0x203c0cf84a91cea 0xb7c17982fd05f2)) (q (w 0x12c0ba8a19021a 0x1204536410d8672 0x86c1414175804a 0x21b607a8a928c0f) (w 0x2f3250cc5890925 0x160c4fd4a6d912a 0x2a4e1b981c293f7 0x20a264ac0270385))) (q (q (w 0x122416d843d03aa 0x37d453d482981fa 0x2d9c3e44d1995ca 0x4343e44b67821a) (w 0x319c0378be09acf 0x1be17d86eb1862 0x3aec037858f1b85 0x11144e4406f85f6)) (q (w 0x31f24e4c2fb01fa 0x2a4c2454c6784aa 0x20a607e82db1052 0x1be17d8eb900dd) (w 0x125c40188291391 0x203c17d8221091e 0x2d6c4e4800e9053 0x1bc65388291bca)))) (q (q (q (w 0x2d9c1d483390096 0x2002037ccbb1ace 0x1bc46c482987f2 0x27264fd880e80df) (w 0xbec6258ad300dd 0x2eb2037cb671ace 0x27ee1ac83ab169a 0x3742549c17d069d)) (q (w 0xbec4c34b4d9386 0x261e037810d0f92 0xd1c57082791699 0x2eb6678880c96cf) (w 0x4343e482fb119e 0x312e19c804b00de 0xc942708bfb18bd 0x67c30382130d5e))) (q (q (w 0x328a63ec895101a 0xbec1a48493023a 0x1ee407e8ca2994f 0x774653880f0b06) (w 0x312c4038c7d0332 0x2a8c5698b671016 0x233c5948987068e 0x43403787c905f6)) (q (w 0x1be19c804b0442 0x218a086ca6d192d 0x386a3dcc7c500ee 0x14ac40048cf843a) (w 0x2ca62968e54930f 0x32c23c6c2210f19 0x4fc1ed4b678bf2 0x27ce29789f287b7))))) (q (q (q (q (w 0x3cda625c5f31ea1 0x17ec45c4c7d8a56 0x48630181209173 0x387a653c4210cc5) (w 0x17ec7084cb18196 0x33c652a8d949977 0x3d6a30dc6010c35 0x1acc6d84d678b2e)) (q (w 0x367613a8f469b2b 0x1ab25e8c42117a1 0x14ac28c4db18a2e 0x325e17e8c968a33) (w 0x3c6a6dbc4e10649 0x155c31e4db98a4e 0x27ce2fd89f29b87 0x36c2020c5fd0081))) (q (q (w 0xbcc7214db18caa 0x2aae2988aaa9ba3 0x35124fdc75313f5 0x9544854df587fe) (w 0x20f441c88410f66 0x383e44a8afc9c0f 0xd22708c2130405 0x1cdc6a24e1785e6)) (q (w 0x1dc711c6111c37 0x216470488751162 0x1a4443b8b5b17aa 0x22863dd82211142) (w 0x1f22458c06f1009 0xd740844e35893a 0x395675288069c87 0x361c5724e7587f2)))) (q (q (q (w 0x1ad43fe89531d96 0x190c34589a51d52 0x62c30f82211022 0x191c54049539162) (w 0x355c2e68dca9d17 0x8847078dc11016 0x3a2c46f4e99901e 0x202c74c87811186)) (q (w 0x203c5ea880717be 0x237e0378805031a 0x31fa745c68f0ff9 0x1f2424e895311be) (w 0x203c03788050316 0x350467d48df9006 0x292c6e0898d0f36 0x239c16f8d890ab2))) (q (q (w 0x35ac101864712de 0x398419181e700b2 0x1bc4028221053a 0x63440788031bca) (w 0x1bc402818b0f92 0x292e4a988df0d6a 0x160c7008e1b1a75 0x370440588011a82)) (q (w 0x7d45ef8b5d100e 0x6343d688df1496 0x1bc4018805101e 0x85c3d18a1c91bf) (w 0x1e8e6ab83251b5e 0x19942a58c410e65 0x1cce2848a811416 0x1f0e3e1868f0f65))))))) (q (q (q (q (q (q (w 0x1f763ee868f0f99 0x16410182171c49 0x287614e8e610646 0x1f363ec86910f99) (w 0x13bc275829f1bb5 0x1b5c2a54a4b8c8a 0x34045228b33085a 0x166c7678891175e)) (q (w 0x2cf40868bc303ae 0x237c0c682fd0442 0x2242086c83f1162 0x2862086c10d17aa) (w 0x173471244bd897a 0x35143d4877f0c1e 0x2d744008d411c02 0x6346e0880b18fe))) (q (q (w 0x1aba36bc803100e 0x2cce2848c371a4e 0x22c446f84210dad 0x20ea086cbad021a) (w 0x3cf46f246d785fa 0x1bac32785470d52 0xbf408686d712a6 0x43645888df133a)) (q (w 0x1b5e2a88b2109a1 0x361241dcaa50aa1 0x237e1a4834b04e6 0x254e2a684bf1761) (w 0x26760cd81dd192d 0x38fa590c10d0691 0x355c74385e11b5e 0x21ec3478836967b)))) (q (q (q (w 0x153450586ac975b 0x67c6aa8be4986f 0x2eb461b85170cca 0x2c8417c834b167a) (w 0x43430f8e1700de 0x22bc1e1819e8a2f 0x43470b85170787 0xd2228bc10d18aa)) (q (w 0x3982332c10d05f2 0x26ec69d4b219cca 0x20e441985831377 0x210441e84430f66) (w 0x12744dd4443906a 0x1f843e38e0310ca 0x22763458873113a 0x110c44e868b112d))) (q (q (w 0x9c42d18bd516b6 0xbec59082471b0a 0x4341a5834905be 0x199446f85170cca) (w 0x1a4441b4443821a 0x399c730489d90ee 0x9c445048df9c2e 0x219c43c8837033e)) (q (w 0x2286284894290cf 0x237c1a58867033e 0x1bc28b8e170cca 0x10b2221c10d0886) (w 0x14242a74517960e 0x385c1e184428ccb 0x17f44bd410d821a 0xa6c00643c38356))))) (q (q (q (q (w 0x3404181908887 0x38f419281470286 0x2e6a433c1ed1d6e 0x38fa4ddc1b90c02) (w 0x125c41b4b2183f2 0x2aec4484835906a 0x336a61bc10d0ff2 0x2b4c4024c97892e)) (q (w 0x349e2fe85c499b7 0x2efa6c2c10d0ff1 0x29546ad8de91ba2 0x376e35a829d0ff2) (w 0x168a701c7210ff1 0x125c4394e1b9576 0x386c3fc4e3f90fe 0x30de61b810d1bb6))) (q (q (w 0x27c337810f0cd9 0x1e243c086d51186 0x37a26edc4011a76 0x386e14e855916ea) (w 0x39a47478c590019 0xa7470d8ecb1b0e 0x2aca61bcc370c3e 0x268c16b82db051e)) (q (w 0x376e2c18dda9b0f 0x2efc11c89af1bd1 0x22446ad86b5053a 0x30de61b8abb0ab2) (w 0x346270dc8b10ff1 0x1ff2732ca7b03a2 0x22547324c37986e 0x20443458c369ccb)))) (q (q (q (w 0x41c51f8ade986f 0x2f5474d4e67888a 0x2c8a61bc811186e 0x11142754b2385f2) (w 0x3a6634488769d1f 0x324a750cbdf0b45 0x36bc19082cd1ce2 0x3a1c0cc83470bd2)) (q (w 0x2dd43d18c791aae 0x1ccc77781908bd3 0x40407f889b1c1e 0x35541a28ca301fa) (w 0x1cce61b8d850bd2 0x226e1a38afd1c59 0x36142f48d550e66 0xbe459e4733986e))) (q (q (w 0x1ccc1a58e170692 0x239c1014733986e 0x1645ad855911cf 0xa7473085bd0646) (w 0x16f661b87330d6a 0x198c0cf82f31699 0x16447347339c4e 0xa7473085590646)) (q (w 0x30dc2de873317be 0x3a1c11989ae8b7b 0x2d64135898e8e67 0xb4c06489af03ee) (w 0x3a1c19183451ba2 0x16f4132825f1826 0x308c35748e7986e 0x2ccc2848bbd131f)))))) (q (q (q (q (q (w 0xb4c0648a1b11ce 0x304c1918dd10cc2 0x97c1328e8717ca 0xb4e61b85bd068a) (w 0x180c433850908b9 0xbec17c819f0d6a 0x30dc169834715fa 0x9941e142d38b7a)) (q (w 0xdf21e1cd551642 0xc8471e82cd1ce2 0xbe46ab87a31b5e 0x180c399834715fa) (w 0x3a1a1bec3c30d6a 0xdf4169834b1c2e 0xb4e61b85bd0786 0x389c1368d6f1bdd))) (q (q (w 0x7b4578819e86fb 0x39842ac8b850472 0xb4c55d86b5053a 0xb4e61b85bd06fa) (w 0x1bc1a28e4f1cc9 0xb4c33b437d8ff2 0x35541be889a8787 0x1ddc61b82d30786)) (q (w 0xdf661b83c31aaa 0x2b921e1c5091495 0x11141e1445d9686 0x16f61698de48787) (w 0x1f243d68ddb1001 0x1cce405880f100e 0x63454086471a82 0xd1c12388b10316)))) (q (q (q (w 0x16f45ad8165186e 0x370439947778ff2 0x34d432387339a82 0xbec17c8805031a) (w 0x16f45ad877705e6 0x59461b87f900de 0x12c44a0854e8b7b 0x20145c1893b081e)) (q (w 0x43403785590c0a 0x16f41be86b50ff2 0x59c3d64777986e 0xd220b3c7c90fc6) (w 0x326439947a38b7a 0x107430347338ff2 0x219e28f86af0a9e 0x219c3998c9902cd))) (q (q (w 0x34d43238655100a 0x2d6c70b806f0696 0x1e8c17c82fb0eee 0x30dc3fc837d0b7a) (w 0x16f66e4823e86fb 0x67a399c26b068d 0x242c3d647778f82 0x20f23d1c80f100a)) (q (w 0x2102433c8930d1e 0x20d2449c8990d1e 0x2eb444984971e52 0xd841fe8aa09133) (w 0x239e41b88331137 0x1a4442e889b10ed 0x20d4420489b91ce 0x210655d8de4906b))))) (q (q (q (q (w 0x203a1bec2d306fa 0x9941a648e79c6a 0x2b9670b8c0e9497 0x6141e18bdf0ced) (w 0x30dc0868bdf0ab2 0x386c16987f906fa 0xdf46f8837d15ca 0x3a1c17c88de85a7)) (q (w 0xdf670b834b0692 0x2f5450e85e91b09 0x17a670d8c3705a6 0x17a41698bd50ced) (w 0x111428484ea91bf 0x38046e089330746 0x6346a0880b1002 0x15c402d8a8c9267))) (q (q (w 0x14241e184ef09d6 0x7a449943c3888a 0x237c4c687fd1012 0x2f542f487f9021a) (w 0x7a670d8c3705a6 0x1fe408683c30d69 0xb4c5ea81e906fa 0x43661b88df1c36)) (q (w 0x153c1a587450d5d 0x386c0f4810d0a3e 0x1f4c61b82d317aa 0x4361698ae105a6) (w 0x30620f4c07f1ded 0xa7c07f864108c6 0x25e2169c44918b6 0xff46a2437d81fe)))) (q (q (q (w 0x17a61788b388787 0x70a3a2c7db0ffd 0x8e455447db83aa 0x29646ad8de9177e) (w 0x37a211cc29d14aa 0xa7455c85591806 0xa745288a5e91bf 0x1ad411c87851267)) (q (w 0x294a3c2c3a90c3e 0x22424bcc29b01fe 0x1e144bc800d1de2 0x237a448c8911576) (w 0xb4c46fc00d028e 0x22463c285331122 0x1f243ff832d169d 0x13ac0a084f70ffa))) (q (q (w 0xb4c00683b51466 0x43429985a3088a 0xb4e4488785107e 0x2ffa196c4670c81) (w 0x237c07a89b1144a 0xb4c30f86b50472 0xb4e1d78cc68473 0xea230fc0811975)) (q (w 0x302c00642398472 0x4343ff4785974e 0x2ce417887c89123 0x1ac24d8c80711bf) (w 0x26c43fc4a1d8b9a 0x251c1ad49b19122 0x22f44d84a2586ca 0x26c60868745117b))))))))) (q (q (q (q (q (q (q (q (w 0x39f41fe83611561 0xe8c1da83b110d6 0x3f45a2800b1a4a 0x3a4a435c8071362) (w 0xc9419181fd03e2 0x8e44358a519266 0x2fd40a3886b9d1a 0x2b2c528486b90d6)) (q (w 0x21ac24b89b10472 0x25e440149b19d1a 0x125c4d88147001a 0x7c474a486b90d6) (w 0xc941918e8d03fa 0x21ac0b889370472 0x37920f8c80b1122 0x14cc3d1800f0c3e))) (q (q (w 0x14545d087aa801f 0x1edc1d884f109ee 0x13dc577461f8f66 0x1eae27a84f1086a) (w 0x220424b85331135 0x125c3d583b50762 0x3a445e80fd1006 0x31a4308486b83e2)) (q (w 0xecc2fd83ee9137 0x2db440148bd8102 0x13dc1ae8a330a72 0x13c41dc8677086a) (w 0xec404088bd1ca6 0x14545d087e8917b 0x21741da84f109ee 0x187c45e88330d22)))) (q (q (q (w 0x319c44d83f507fa 0x20ca30fc58304a6 0x111458847e99866 0x200c45ec4890916) (w 0x1fe430f848f092e 0x43443587ff100e 0x379230fc1f10472 0x1f8c28a84f1076a)) (q (w 0x43430f87ff02e2 0x4b230fc1f10472 0x1f32435c0db02f6 0x343e887dd1952) (w 0xebc2fd8ac28fbb 0x23be477855b0cee 0x2b041d08123016d 0x35401b81c303ae))) (q (q (w 0x112c69682d90702 0x218453b8ec1053e 0x1edc348868f10ba 0x3447780951066) (w 0xfd41fe87dd1e8a 0x319c44d82df05e2 0x1fe42c182531672 0x200c1be800c812b)) (q (w 0x201c04a848f092e 0x224430f81f10472 0x236428a8bec812b 0x2540b8800d0fc6) (w 0x7c411c861f1122 0x237c07e800e812b 0x92c400400f84a6 0x92c3df40d59bca))))) (q (q (q (q (w 0x48e70387b70d22 0xb6c56087db0165 0xfd41fe800f0246 0x2ce4633889b05be) (w 0x14c02782530b06 0x4343fc81f10ffe 0x22f2007c807012a 0x125c25488031d0a)) (q (w 0x3e0f8800f091e 0x123c24b84891005 0x33c0648a528247 0x3e0078095001a) (w 0x1f8a0e1c1410fc5 0x5c40e1800d027a 0x43404a87ff001e 0x7ec40a400f9016))) (q (q (w 0x3c6528840812b 0xff4763885a8387 0x180c1f941d787ea 0x8e621e864083e3) (w 0x183216cc5fd1bc9 0x3a0c2e685530ed6 0x91c0d08de50b8e 0x160c16c8d4b048a)) (q (w 0x164029805b0016 0xb6600781c3028e 0x17343fb82470f41 0x17f42e381411a96) (w 0xb64425888103ae 0x70c02d8059028e 0x70e007810d0016 0x75e2ac8c1d0ced)))) (q (q (q (w 0x17343e1840515b5 0x27742e184f7010e 0x156c2fe83af198e 0x1bdc5a48ab0810f) (w 0x21c3f483fd06c2 0x75a043c5fd0ab6 0x3c0068e8d1576 0x154c3cb42d98386)) (q (w 0x191432381a105be 0xdf632082dd05ae 0x21e33b80871005 0x19dc0438d011a09) (w 0x21e091858306fa 0x190416b86471589 0x1a3c09e88850fee 0x48c043884b1072))) (q (q (w 0x33c06480d1028a 0x4340e182d9001a 0x1e1466e4087801e 0x70e28a84ee8247) (w 0x43404381231081 0x3e407880b001e 0x3a043c5fd03d1 0x16841ad412397be)) (q (w 0xb662ee8cf883d3 0x1ab21bec3f50c49 0xe4c099443d856e 0x2f7c63f45a1871e) (w 0x379237bc00f0c3f 0xfa23b5c6f7168a 0x2f7c3b547858816 0x16841bf476b801e)))))) (q (q (q (q (q (w 0x170c27086ae8b43 0x39423cbc5f10bb2 0x31343b547a1819e 0x1bdc2ac87a11bca) (w 0x2142091c1230ed6 0xd6a37bc8310d1e 0x5bc3da476b88b2 0x3c0a0b7c1790fce)) (q (w 0x2d7a0bcc5f50832 0x17ec68947bf928e 0x2a0453e47db875e 0x1f9e46f880a8fbb) (w 0x1fa61218dcd0489 0x2c923fbc14302c1 0xca240ac3550bbe 0x195411c484183ee))) (q (q (w 0x1e44351833c8473 0x1dd4455871d0efe 0x2c0a38d248d47 0x21861d684ea90a3) (w 0x22061d6814709e1 0x22161d88aad09e1 0x2246481825312a1 0x285245ecc6f0019)) (q (w 0x218454c48df888e 0x1836129860c90c3 0x28fc477c3d30d5d 0x254621d840e926f) (w 0x28fa4d8c1f90ff1 0x33dc27749dd874e 0x29461d88850942b 0x1eb2529c6030ff1)))) (q (q (q (w 0x1e944014a5984ba 0x2a366d8840e94fb 0x2a62255c4ab06c5 0x1ca556c3590882) (w 0x2c405b8ab18432 0x2b0e68a889e9573 0x285a562ccb70a99 0xe342424acb83ee)) (q (w 0x4d415c80e695b7 0x1db440f4ae5825e 0x8400e848a95df 0x2c4607e818e95e3) (w 0x20120b9c1730f91 0x9e46cc43bf877e 0x18842cb8ab49643 0x1d9255ac5f10c46))) (q (q (w 0x3cb40cf476587a2 0x2cce2cb8c06964b 0x1fe259ec1850a39 0x2aec3fc4b438bfa) (w 0xc2c5254b4980de 0x25845a6c19f1497 0xc5acc17d18a2 0x2db6211855096bf)) (q (w 0x2ef621181890aa1 0x20125dfc36d1211 0x9bc6254bff99ba 0x36c07b812e9807) (w 0x17642f88b7a9817 0x30ce2f881e8981f 0x2f225cccb991001 0x94c19e4bc98202))))) (q (q (q (q (w 0x30de3a28804867b 0x2db2625c2730c49 0x31ac0cf4b6d831a 0x316e6698961189b) (w 0x319e0b28ed1077d 0x2112634c1811da1 0x241442748d191a2 0x31be3a58342920b)) (q (w 0x10c2625c5e71895 0x9dc6cc443187fa 0x1f240b487e29927 0xa5c6a94c998ffe) (w 0x32a676c8d9e994b 0xc8a196c45b0659 0x32f2652c325194a 0x1a41014cbd8376))) (q (q (w 0x6bc2384cf780c6 0x23d459744718c02 0x217c41087d102ee 0x2a4a47ac859108a) (w 0x91c6a64a938616 0x34566a0822899f3 0x34963f1816d0f59 0xd0a696c5d91b69)) (q (w 0x234442c4cf999f2 0x28a62a98a2891a3 0x34d66c58be51ba5 0x2d126a2c1d91861) (w 0x74122415182a2 0x354e14d82d1001a 0x11da6adc01d1d01 0x29f43fd4d6f8e9e)))) (q (q (q (w 0x276e0d289da94fb 0x1a026c2c01f0389 0xc1c4e04db18a86 0x2adc1a34db5868e) (w 0x24f26dacdb503da 0x129c3954dc9874e 0xaec18944a18942 0xbdc3af8680894f)) (q (w 0x35840f7855c8e57 0x18041308cbd047e 0x1d7e2ae857e84c3 0x328629881011941) (w 0x58a04fc405013d 0x8740b04cbd96de 0x374678a83429b9b 0x4124ecc21313b1))) (q (q (w 0x34126edc0070016 0x375a3c7c0090f1e 0x14c41b845dd8bba 0x1c7436486ca86e3) (w 0x37be2c0888a8d97 0x381e09788a30171 0x2fea055c0ab02c5 0x20461f4e0f87a6)) (q (w 0x37ee0058dfa9c4f 0x14f271ac6610d51 0x2b8a4c8c3fd1322 0x14f43ad89b5143a) (w 0x1c141464a1d87fa 0xcdc76647058c9a 0x38f6254853895c7 0x393e1ca838f0211))))))) (q (q (q (q (q (q (w 0x6ac16a8d5305b5 0x3d026a9c5fd03f2 0x394635985e115ce 0x382a732c1b711ed) (w 0x356c08241218242 0x5140668d7c9ab7 0x2ba62688ae89c17 0xee2738c30105ad)) (q (w 0xb5a73ec54909c2 0x16346194e8185ea 0xd541ac841b17c6 0x30467a98c1097c7) (w 0x2702619c4c3101d 0x29f423c4e859aea 0x3a4e1cd867e9d0f 0x2146101805d10a1))) (q (q (w 0x4ba577c74b15dd 0x262433e4e9581ce 0x3ce2751cb011313 0x36440cf49319262) (w 0x80642882009b23 0x3c62428c5d91e85 0x79409b81350046 0x9ec18880351246)) (q (w 0x63a13dc5971666 0x1d8c3f64b3384ea 0x353a41bc849106e 0x1a026a7c5f704c6) (w 0x163c6ef4ea59aea 0x3ace0d58d949d4f 0x1bb44224eb98602 0x3af612e860e8ddb)))) (q (q (q (w 0x1acc5cd869d0ce9 0x1a760f787148ceb 0x1c5635987210485 0x3932722c2f91c89) (w 0x1a0a726c041052e 0x394a60bc2db182e 0xb405b4e53875e 0x32dc4a94ec78106)) (q (w 0x3e44944ec995f2 0xc2c55149298062 0x16342f986229dab 0x3b8e16f8f729db3) (w 0x3a52775c46901cd 0x353274ac357072a 0x232a776c1ed04be 0x841bd48cb860e))) (q (q (w 0x3bbe2ff8e3286f7 0x129e33e84a70d05 0x1912779c18b0005 0x3bde14b832309ca) (w 0x36161208d85047d 0xa9277ccbdd0dd5 0x101429d4efb81a6 0x13162628bbc9e03)) (q (w 0x2ef679089419282 0x3c0e4a2818719a9 0x84c10d8b0d1d09 0x7e42fe8cf89e2b) (w 0x3c5e1fe853c99f3 0x25f62ef83ab12f9 0x10147808bcb0c1d 0x2ab4533835a880b))))) (q (q (q (q (w 0x2ab663e818d152a 0x2f2e0ce865d1b15 0x1aaa090c1210489 0x36ac6ab4c7d9552) (w 0x15e41c6837a9e33 0x16340d78ed90486 0x2f74342437b8bee 0x3b260bf8ec8871b)) (q (w 0x187412385811191 0x17643be48c98c42 0x1df66d58d7513aa 0x329476cc4df0c81) (w 0x3a5278dc19b052e 0x191274ac399032a 0x3882791c32309be 0x3ca614b819d0be2))) (q (q (w 0x2d4a799ca490a99 0x30a427a8a970896 0x1904233840c96a7 0x137c00680cf011a) (w 0x17fc1f483f316a6 0x2b842194b538a5e 0x21400f8939152e 0xfa41e883f316a6)) (q (w 0x37925a9c5ff0a5e 0x34345b38e130652 0x2d4c003805500a6 0xfce29785ff07e6) (w 0x27f641689fd104d 0x11cc229862b1711 0x111415247478e8e 0x27641a44b53888e)))) (q (q (q (w 0x2e1c39a49d98696 0x11cc1a884371722 0x1a443d487491486 0x10de1b0853d0eae) (w 0x29e01b80a71979 0xa22255c4b10955 0xa2653c824500fe 0x26b214cc2991019)) (q (w 0x2e7265ec1990bce 0x343628a88bb0286 0x642709c253044d 0x3cde35385151502) (w 0x28aa79cc26919c5 0x7b47694f3d85e6 0x3b4e35989a304be 0x3a0a7a1c509107d))) (q (q (w 0x28021d9c3b303f6 0x104420589631882 0x2e402680729d07 0xebc4fb4f45816e) (w 0xf3e1e483ce93ef 0x2c0a2879d1af9 0xce01981328f3b 0x10a26e7c17b1b9d)) (q (w 0x77448d4a9f953e 0x31c0994f479e6a 0xc44491844d019a 0xd5c1aa803b17ba) (w 0x17ec452403b8b36 0x5fc2a74311875e 0x2a1c48749238a3e 0x191c46e4a8785d2)))))) (q (q (q (q (q (w 0x7e46b28d529e9b 0xacc4ec4d538bfa 0xe7451c4f518692 0x4c251cc12d0262) (w 0x562050c1330142 0x18ac23a41318276 0x310e621853a9ea7 0x18b631686330f4d)) (q (w 0x2d42319c3fd11b5 0x2b405547a78e92 0x19742ef838c8157 0x15921c6c3091bba) (w 0x13d22b2c7750f36 0x26ca4f1c4f113c6 0xe6c7c349b39146 0xa74755859f06ae))) (q (q (w 0x17f46c9459f851e 0xa7447b8c7e96a3 0xb342218df705a2 0x14540a1815c9b27) (w 0x1fda558c0b11562 0x2ac40c980a90a2a 0x1bc14240a984ee 0x1fe463f88051236)) (q (w 0xd546fb81e50152 0x31fa054c39b1cfe 0x2a40cf81e59ae2 0xe6c6bf8eab0ab6) (w 0x9400b82d1053a 0x3941668d930d66 0xa6c22180f906ae 0x156c0f240a9851e)))) (q (q (q (w 0x199c2cd858f033e 0xa7405486810d06 0xa3c1ab82cd0d66 0x1e3468a40a98a4e) (w 0x202c69d87ac83cb 0x30dc72f834c850b 0x202a3fbc165077e 0x30e432d848f143a)) (q (w 0x2044557896306b6 0x214435988050096 0x1fe43438c7f1022 0x1fdc0548d93101a) (w 0x156c16680f90a4e 0x12e1a9829d0886 0x67c4d2896317e1 0x15fc6bf85910aba))) (q (q (w 0xa7435980a90096 0x110c01282d1051e 0x286c2d986a88097 0x13d2054c4ef09e2) (w 0x39ec22683250b7e 0x13845fd40a98152 0x1fde15586a709c3 0x1fdc3578f570d59)) (q (w 0x269463f80a9063e 0xb3414d829d0d6a 0x110c025810101f2 0x21ec34688768153) (w 0x2cdc0c18f548d1b 0x85410147f7996e 0x146c69742158166 0x39fc284854a8a37))))) (q (q (q (q (w 0x2ebc5228c3906b6 0x21ee1e48e0e90a3 0x269250dcd431015 0xa744468bd510a2) (w 0xb34054804b0202 0xa74025861f0886 0x225c12988548097 0x12c14e88b68153)) (q (w 0x21e2025c04b0e02 0x31fa166c35f1c12 0x165c755461f96b6 0x305468545978602) (w 0x67c180859705b6 0x165e025828f053a 0x1fe2428ced31c35 0x349a446c8b11456))) (q (q (w 0x38b444648b783f2 0x2aca428c851051e 0x32c4006488d9e7a 0x26bc5ba81fd1457) (w 0x1faa4d7c88d033e 0xb5c59889af0366 0x214416a896f111a 0xbcc769819e90a3)) (q (w 0x21464288e1b05f2 0x8bc2ad85c50ced 0x2bf415b82d51d22 0x1aac35986571b56) (w 0x2ac63598e30845f 0x26e416f86471891 0xbec558867b18ce 0x1abc27b822f1372)))) (q (q (q (w 0x8be4288e450d56 0x36524dcc4d70c79 0x6ae13281ab05f2 0x3e479b42f9833e) (w 0x385c16d8afd04d6 0xbcc16a843d045e 0x2ace1af8c429563 0x2ac40068add0112)) (q (w 0x9ac12381650b9a 0x33f470b8e0d15fa 0x13dc1178981056e 0x202c17982d5087a) (w 0x2b42558c2f31302 0x32406082bf0d4e 0xa4443682d70322 0x6433b40c1801a))) (q (q (w 0x67c17989810bbe 0xa4611788511c8a 0x1ab432b855b0129 0x4540c8486d8d66) (w 0x21b435382bf02ae 0xecc559411585ae 0xa4c21e855b09ee 0x59414885eb022a)) (q (w 0x260406081b9048e 0x2bf41358ab1036e 0x39140cf8e1705e6 0x2604405822f0b9a) (w 0x306722819f05e6 0x2a7435380e500c9 0x2c6fd86770c7e 0x6442f08559033a)))))))) (q (q (q (q (q (q (q (w 0x1964b086b304be 0x904032852f011d 0x196359825f042e 0x19403f81d70019) (w 0xbec16581b70482 0x371476f85e1042e 0x8bc06089a304be 0x19640788510d66)) (q (w 0x37a2060c2931d01 0x1a3c2b4880d0aa6 0x14e43ab88ab06c2 0x2582072c19d100e) (w 0x7bc2d1411582ca 0x75e3598157847e 0x268c16580e506a5 0x97c24b81d70342))) (q (q (w 0x2144032880f022a 0x394345887281cb 0x21443fe80650a5a 0x3940dc815681cb) (w 0x2144032825f0d66 0x13cc1ac83b681cb 0xb7432080c91222 0xd7a064c44b053e)) (q (w 0x1d6429e83f50c42 0x26842c086731186 0x365416f80830042 0x9820abc1b90d66) (w 0x34047852d0192 0x29e476f84f702ae 0x1acc11f81ef1b2a 0x6740dc871504be)))) (q (q (q (w 0xbec0cb81150a5e 0x3260dc825f1b2a 0xe842f1860909e5 0xf46fd891500ae) (w 0xf6359808f085e 0x23720abca8b1015 0x191c1a382df1732 0x3414f844b0c82)) (q (w 0x65c267803d00fe 0x16742ad84f7022a 0x6dc1c081ab05b2 0x1acc2ac81ef047e) (w 0x394064852d04be 0x97c5db8065101e 0x214403285a2807b 0x8fc0db808e8193))) (q (q (w 0x1acc06481ef012a 0x55a064c03d04be 0xf424b85cb0746 0x45407281cb0416) (w 0x89403a8065101e 0x7bc11f81b905b2 0x324402825f0d66 0x1acc2d181ef0482)) (q (w 0x14bc428806504be 0xfd43108b98807b 0xbf44d140c98d66 0x26ea01ec805007a) (w 0x1cac56e82930aba 0x39617981b91d22 0xa4c6fc8065107d 0x214416b8f11056e))))) (q (q (q (q (w 0x222208ac2f3100a 0x1f1a0abc8390d16 0x65e71f88971216 0x20f43d988351215) (w 0x14b40ab81970d16 0x20144288065101e 0x55e135826d048e 0x14b4220811d038d)) (q (w 0x20fc5858c011196 0x59408a815710a2 0x11fc08e811a832f 0x55c0cb814b0cba) (w 0xd1c0b2811505e6 0xf5c7b0411b85e6 0x15742e385ef06b2 0x1944dd823100ae))) (q (q (w 0x3439580e500a6 0xf447e80fd023a 0x383408a819b100a 0x6e4359861b04da) (w 0xbcc08d8e910526 0x16dc355883e80cb 0x37dc01289e10afe 0x21440828ddb1ab6)) (q (w 0x3a4414982b71c1a 0x6e4359811500ca 0xd2429682f30236 0xf417c406585e6) (w 0x19670d803d80ca 0x3960e88d4514f5 0x67a07ec40107c5 0x185a08ac1d313aa)))) (q (q (q (w 0x348c6b6411b85ee 0x6e43008d61000e 0x55e07784768297 0xf435a41978932) (w 0x36dc21e403d9c0a 0x180c01e41ab8642 0x1abc6fb8e7c807b 0xc945e18ac1192a)) (q (w 0xd1c0cc8c55049e 0xf440041c785fa 0x72e3278be4807b 0x1bc4028b5d1bc9) (w 0xf601e88010ff2 0xbf44d18bcb033d 0x82e20a866483af 0x21445ba8bd508b9))) (q (q (w 0x8be57e828f05e6 0x2aec0868e4703ad 0x1a320ebc03d10a2 0x216412785fb1c72) (w 0x43403782fd179a 0x1fe401e88510d6a 0x26742cf41d783ae 0xbf45e687eb1c72)) (q (w 0x21445ad8e988463 0x21643fc806f10fe 0xf40eb87f900de 0x8fe44682d480df) (w 0xbf403789a30b2e 0xf442881d7021a 0x361c025823e80df 0x4340ebc2fd1346)))))) (q (q (q (q (q (w 0x8fe0378987007a 0x93e03789870219 0x3b3c130c04b05b5 0x71c400428f85fa) (w 0x328c1a3821b0426 0xbf411f89870096 0xf4127828f00de 0x20045ad8e208097)) (q (w 0x8fc4c3804b12de 0xf4127806f05fa 0x25ac70f84b28097 0xa74734896f05ae) (w 0x93c17e828f0096 0x2172025c03d00de 0x17d42f888650d12 0x2142037c04b0842))) (q (q (w 0x25ac03786b50a86 0x38741478c5505fa 0x26ba037c03d0096 0x39ac16b806f17a2) (w 0x10841478e1d0b2e 0x434025803d05fa 0x12c4c388508097 0xd745da403d807a)) (q (w 0x9c0128a5e8097 0x7e00f8926804f 0x1ad42b98ce90ab1 0x32aa037c29d05ba) (w 0x1abc32141c78932 0x3b2c6d78a9109be 0x74c5a2819f1cc2 0xb5c31f82bb05ba)))) (q (q (q (w 0x200a037c06f053a 0x1f8c40287c9038e 0x103c3c688110ffe 0x40427483b9081a) (w 0xa7454e8027003e 0x1aba0e3c5591522 0x3b746f485b51e46 0x66c0cc83011c42)) (q (w 0x8fe7308151053a 0x291c18c8edd1cdd 0x17fc0a181c6849f 0x85c586880101f2) (w 0x93c17b819f1d96 0x3e44a787f9047e 0x5447308a2b1cd2 0x20a435a806f168a))) (q (q (w 0x1ffa037c03d053a 0x7cc63f41c78fea 0x384413b8e40847f 0x93e13e8be504e2) (w 0x2702147c8c71205 0x4046874291833a 0x89e2d382268597 0x377a16ccd1f1205)) (q (w 0x14e216ec3570cb6 0x98416a42f3892e 0xbe63a48f5284c3 0x2ef217dc3611769) (w 0x53419f435f8a4e 0xc04130414d8222 0xb40c943818362 0x1e1205ac0b50166))))) (q (q (q (q (w 0x54451543b38bea 0xede30a8c7e82a3 0xbf4086852710a1 0x186447985ea882b) (w 0x3c6c64f89a10d62 0x2e1417b82030ab2 0xedc0cd819d0cae 0x31fc00f8027000e)) (q (w 0x8ce11987e8804f 0x100412e8dd11009 0x152c05a87ff0f5a 0x17ac1aa83d309a2) (w 0x202c3578c99119e 0x1bc08684df0286 0x36b45488a9d0bee 0x80c1198c9f0486))) (q (q (w 0x1c1db82cf05be 0x9c07c8c7f003e 0x7e7b481010c86 0xedc00f8415148d) (w 0x36bc586401f81f2 0x190c013801f0702 0x31fc5a28f6918fe 0x1aba00fcc7f02a2)) (q (w 0x18a426f8e611b5e 0x51c0a286dd1522 0x7c52f81d3168a 0x7e32183b718fe) (w 0x9e41886911099 0x2d632a84410c81 0x8ce2938e910005 0x1992167c1c317fd)))) (q (q (q (w 0xede284854b023a 0x1fc200fc01f1bc9 0x388220ac7e50d22 0x336c5ff8ed119aa) (w 0x11fe0b28665173e 0x2ffc768824f0695 0x594191814719b6 0x11fe23f8de4849f)) (q (w 0x150e2938b9f049d 0x31da2aecd250ffd 0x299c54086af0caa 0x31fc5cf824f0a12) (w 0x37942a1847f02ca 0x17f404a424f8c86 0x5e62978178812b 0x18f223fc52d1d1d))) (q (q (w 0x17e46b145438c9e 0x15fe2fb8f288ae7 0x25e22cec52d11bd 0x180c661459f8012) (w 0x17be2888b3e8bc7 0x3322304c5270cc9 0x149c1db46158c02 0x185e2978884876f)) (q (w 0x294230cc99f10c1 0xd545df463f8a5e 0x19de0058e0a8ccb 0x82a346cdbb116d) (w 0x17fc555420b8a56 0x1cae55789fa8dbb 0x1df23c2c5291809 0x17ec4fb477d833a))))))) (q (q (q (q (w 0x9ee0bd827a8f67 0x2a7a1bdc26906f5 0x5a40a647c786ae 0x1f962948e66829b) (w 0x1fae0fc85fd0481 0x3d223f8c66b0245 0x3fc3c747f585ee 0xd661ac87c681ff)) (q (w 0x2ab22a2c545126d 0x12d4594478f8a4e 0x204e1d188128f8f 0x1c12414c7571995) (w 0xb1415684570176 0x3bc17689ed0222 0x1d4438786db093a 0x11d205dc7490f22))) (q (q (w 0x160c756445796ae 0x9b467e4705834a 0x84c4ec8e210cae 0x31fc6f283210696) (w 0x3b6435648318c86 0x1d9402848358646 0x3122028c9b71b12 0xe844b14765892e)) (q (w 0x61c0958127085e 0x15ac2b889bd0316 0x1f4c35a8e210bfe 0x20c400f834709b6) (w 0x1442ac864f0646 0x20d432b86550d4e 0x3842028c64318fe 0x845fa41278e42)))) (q (q (q (w 0x78435a87150afa 0x36bc6f38e2103a6 0xd1c02886af042e 0xc8c02c8559024e) (w 0x31fc41a86570642 0x24c01440518c86 0xd544a281df06f2 0x8ec0d685eb068e)) (q (w 0x38842fb86030e42 0x1ad410b8daf1bce 0x1e8427286af001a 0x7c02886451e46) (w 0x195c190832300b2 0x31fc321846f106a 0x20143b2880e80a3 0x1460288de4824f))) (w 0x137c1eb8cb3064d 0x15642c486ad161a 0x31fc4c2864f132e 0x95cde50c86))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,2877773149089082458118),(7,74962256289212361784475745),(8,10847144907794660253719),(9,846849518089030855946956030024),(12,1139544312495554741),(15,15704973490),(19,128655746875456),(25,65289410679054060817121415),(28,954875282531164297),(29,9187568535829147361433),(30,12953509966),(31,1049431081818857606),(32,8670811983992216232071),(34,1121515067961442473),(36,53199119357155448965939336),(37,1540347084392824919),(40,128655813918807),(47,626472924366146531820909822121),(50,123160269168823),(55,1094496767792570446),(62,139104396075101),(67,1058442681200550027),(72,113261375783055),(73,117659959230615),(74,129207784300683),(79,673473537104535523494402834440),(80,65288783350142316842197135),(83,626451160749585619291064115337),(84,9298239982621621100591),(85,8117508742071639507089),(90,139104530112690),(93,6957173539756478022558477596229657),(95,6937411062853300203674309803769935),(96,1094475326912929942),(100,8707867618769321599057),(106,114361692700750),(108,3579060206902842753046),(110,64383048328715367900954771),(114,42041886280970012701146392644845707433),(126,12322933991431280402446),(127,69521425950597086451187859),(131,129207717478605),(132,129206576603334),(134,136354341593271),(138,842274846687944858),(141,9187573055923462529205),(144,8781582520427289559186),(145,9150621010532305518689),(147,74961665479920170859692064),(148,2064615),(149,1121524964572946610),(152,6899802945829347680396),(156,977398780709625999),(164,102265051635847),(165,571996610354788220889556443309),(166,6491064347701306574378929165115414),(168,1094477526070386822),(169,7140032177226189398194071995605024),(171,12617969311017995788313),(179,85772108693537),(183,864776900026572833),(185,83567246057489),(186,119310837670039),(188,132505043869835),(203,12618009843414642122777),(213,1139522318705795242),(225,1139532765609566362),(227,15975961337299915366432),(229,9335174031211019190449),(235,1121502422638190767),(242,91282754745906969293742122),(244,626472622171621152805172674760),(248,8191286724913870004366),(250,16309379303),(256,73148646162828337838653611),(261,1139543211977072800),(266,4746598883509989897574609851596936),(273,117657945514073),(274,106114483200145),(275,11142324371707046256678),(279,8265010642566581231790),(280,623997044287575758625586995374),(281,8523400165938068603033),(284,1139544310817661106),(287,133053457735851),(293,129206576603278),(295,15704932385),(299,1842034374364004401),(300,11806208971389213605905),(304,1121499123901980838),(317,75264524574524632911257745),(320,9003105606937009897652),(322,13577884581332616077360),(323,1098993769745629283),(324,4868367622369997219398796692471947),(327,299616552525263421529146122272),(328,1089973926376087722),(332,99517816004722),(339,1139547610694230130),(340,131957099831405),(341,75264635291046463315312792),(343,1121502421430018193),(357,968391031766048903),(358,1080987069696835665),(359,76472823231884896062619681),(361,1058467972988395667),(364,279794095989347741577211330592),(366,16980582613),(377,12987052816778924843040),(380,15237537589268316872726),(381,12618523262569463603279),(392,1058467972115931278),(406,133605495578802),(408,1842040971433844776),(410,129205167055005),(414,11806425149670160793647),(425,1826894),(428,72543740504141109051113629),(431,139103321661585),(433,1139539913442230472),(440,1040450275608486038),(445,72846304045474638944657577),(446,1085497268139065425),(448,1121499123834757255),(454,9335174026812435374233),(466,20771479608897131179524977966769889294),(468,2064570),(473,8892330559207405863110),(475,1139534414742757527),(476,936862535504150670),(478,13245271208861257801798),(479,123155504037921),(481,100949475365906288218857486),(482,61147003124512628533347499552801423432),(485,122059885224090),(487,7564079388915934544008),(492,66800826302568819349110920),(493,102815948316811),(498,871584749912597875665628561425),(501,1044936275129999447),(502,1085495067505451184),(505,601708682713170795202264613038),(508,16175055055),(514,911230263720727431077590990865),(516,1013429227197423769),(517,132505379938511),(518,116562259992721),(519,123709286916303),(522,128655343976476),(526,123709286916241),(527,132505379938449),(528,139104932995265),(535,1080987069898670224),(536,72542633411202530060918817),(539,18943588268311194510422012578471608343),(542,139102986346675),(545,842273747645841542),(551,1085473625149341856),(555,626464155262989654142744985622),(558,8486331036855090684078),(562,126447528566823),(566,73752592536779443454320793),(568,1121523314097250473),(573,9187577560622870315190),(574,9150548930945954291766),(575,133605428486346),(577,132504104444049),(579,67103316034431699526033555),(585,1121523865061171383),(589,2064443),(592,1837521980254421017),(593,1117015863091470423),(595,75264192533143952200892568),(597,1139539913442271447),(598,136903762043084),(601,9187491977930661314694),(606,616566986015765835073273209015),(609,139104932995244),(610,1013431975439179921),(615,1117015867454570648),(617,8302034753246746378385),(624,8929287110394931134619),(636,1837537373954220104),(639,2203913),(641,4575211411229903487004),(651,76473413586241501108174992),(652,9187491980133442781341),(653,139103322087597),(654,9187491980683265704093),(672,1085496717980688557),(673,1139547611231699154),(674,1139534415347245265),(686,105563586428961),(690,130568453148416927244681254),(697,1094503917638443174),(703,1094507216642728117),(706,999917328803635350),(707,36271648864101102147436584),(715,9298280512273448853676),(716,108202698242195238399959087),(718,120960708993171),(719,8486470650642897944723),(720,569517102945257196904988704902),(721,16913350842),(727,12322906970383876186126),(734,71939720181063231424790694),(743,13577366650333239574576),(744,136902150979737),(745,896308694488260742),(746,2064499),(749,138554573144176),(750,9187564045425672847533),(753,8191286724913870004363),(756,299615645461891771488432029721),(758,76171219038350535755956428),(759,16980517069),(771,8855504605810728960144),(772,139103322112160),(774,13577312604388730609711),(778,1044962122311000233),(779,1071977671553573003),(780,1053964373361049739),(781,1040432681274704047),(783,16242163919),(788,1139544311555645621),(790,4464630027627306311705),(791,93696068076206599713513494),(793,299615645461932311582263738393),(799,1089988771460898955),(801,2064618),(804,138555109056627),(815,65288746528717261354746001),(817,1139547061408899245),(818,999917328266371207),(819,9298262511619103187123),(826,5030631862748276263157399928823974),(827,8634076138875594662035),(829,1117015867252736089),(838,1058470169796796589),(841,1801508028320399418),(843,309521583996816496009782427728),(846,8781708621217057087630),(848,37783396393906147640672288),(849,888878731603387024313852297264),(850,1139540463063621810),(859,1918659564040838266886),(860,162181455118376),(861,34456525915544702910005266),(862,222652312666118),(863,224851335921670),(864,224853617901608),(865,102816619585650),(866,34155991687204313848217632),(867,2810167),(868,3547439),(869,1072111387911702669827462397966),(870,1121528813870317752),(871,12953518113),(872,1013431975908974737),(873,111526358554691710335696904),(874,3547409),(875,614086269754220192650973413528),(876,3514649),(877,3547417),(878,614091710584567810178229362838),(879,9187564047073396727953),(880,216057524879400),(881,1013428677307007121),(882,216059672625224),(883,213310893555784),(884,1783493629810917434),(885,1139547611231617208),(886,9150512907648506642489),(888,164380478373928),(890,123158188392481),(891,133053793386560),(893,3481903),(895,1950085030084919310),(896,12550750347),(898,36574175471421784959868953),(899,3383607),(900,2548015),(903,3547447),(904,136355885244595),(910,3547457),(911,3187015),(912,106114953126063),(913,3252579),(914,8781492448434943303822),(915,3285347),(916,222656742391880),(917,73148793795334322962219213),(918,2908499),(920,1103511113872875695),(921,106115221545105),(923,3023183),(925,3481935),(926,3514703),(929,3187027),(930,105563317608481),(931,15054083459546891345990),(932,3383639),(933,1116992773347090489),(934,134156727894231),(935,3514711),(937,132506923581645),(938,8929296118144344219787),(942,34156139369260889183739936),(943,8929296117045101379750),(945,11806208973589243494429),(946,36574286124867380379582496),(948,195164521971718),(949,119311173255368),(950,1116998270905163831),(951,3449191),(952,3481959),(955,71937838586145565328941198),(956,8892402627248079315142),(958,9335137971623983227054),(961,279807093454708262015361998880),(962,1013428127618662560),(966,1080969473349263407),(967,8966171585845470437521),(969,36573843430029008950460454),(970,1040432130981970062),(971,1139543212648317083),(974,1053964372421337235),(975,1445717610041311280),(976,133605830647955),(977,614085964644618292200747696160),(978,83568722632727),(979,15237447501882203758617),(980,3383631),(981,549706433878633453079281008662),(983,8855301948225745174700),(985,129207784562827),(988,9150512881256066572303),(991,9335174018564420599962),(992,8781474434036165386382),(993,133053390389264),(995,1094498418938814599),(997,2064491),(998,128655343943704),(1001,15503966383),(1005,129206509060238),(1006,73753330492117932589048012),(1010,73450914547254989636092104),(1011,594257162502703872842423197728),(1012,71937986182618902122774670),(1013,1058448728581857422),(1016,8486502173637977514081),(1018,76473745650164369345388712),(1019,9187491980682728808593),(1033,12323339334091253866566),(1034,1139544861915750605),(1036,1080959577744744497),(1038,128655344189494),(1041,13872496542763753201720),(1044,1855604549021794336),(1050,1139544862452310194),(1051,792349332072929274772731658272),(1053,8302034746649475285145),(1055,16913416378),(1056,842270998598467723),(1057,1085473623807041681),(1059,8486511180284925698087),(1064,1008928925031030967),(1067,85772108308513),(1075,133057014612080),(1077,55616380669045303061651592),(1079,71635164107590728847581198),(1080,9150512885652569923662),(1085,1090000316467355818),(1088,999920077314154635),(1093,113643491624268673533354039),(1094,7121285486199264608423),(1095,136355146842232),(1096,34154552733070276633559054),(1097,136355683713144),(1098,1080963428250927248),(1100,9150675054829426393177),(1101,34155991763778153507848224),(1102,128657894359136),(1103,133605160050886),(1104,1139534413736288416),(1105,14832836817),(1106,8781650092016033931406),(1107,968358042658816138),(1108,911181903773496907051444265040),(1109,3383655),(1110,2941249),(1111,132504104575136),(1112,123158255820847),(1113,3088695),(1114,783720353071489158),(1116,8670969627573977489550),(1117,999920077649698973),(1118,8523368657784717525126),(1119,136349643186265),(1120,136354877808745),(1121,3449209),(1122,1445722007819452472),(1124,4888650045273050160979254972973088),(1125,1121529913448865973),(1126,9150593986187708997784),(1127,130302598029450),(1128,8265069192108703334433),(1129,119311441690777),(1130,3383599),(1131,13577312604388730871887),(1132,1982650),(1133,299615645461932312132019552281),(1134,36574286124865180886564896),(1136,129207381934287),(1137,131951059804241),(1138,16980476061),(1139,136349643120727),(1140,119311240405195),(1141,71939277598836844201033870),(1142,16980344949),(1143,139102986576077),(1144,1589837196700614712),(1146,39881383643388025501506792008601681967),(1147,1058448728514674830),(1148,11142297321521979711530),(1149,76473450479738993033724076),(1151,606664070275091081228256510154),(1152,3023151),(1153,11806425149669892284448),(1154,8855301932278463569979),(1155,129204092354606),(1156,8191322754810400415879),(1158,1094477525801844870),(1159,11437526296992653131814),(1161,36574175493949131160223792),(1163,837771247731761298),(1164,139104596893867),(1165,1139543212648366288),(1166,9335137999664885350570),(1167,1040449725315334286),(1168,123705796829338),(1169,9335065933272942092441),(1170,1139547611231568050),(1172,6752269527285920596103),(1173,3514721),(1174,2892097),(1175,1445708812874547232),(1176,9335137992517187469472),(1177,73450729886136376067539078),(1178,10537361542),(1180,123709890896079),(1181,1139534415280070816),(1182,1040449725382910154),(1183,1139534414675706009),(1184,9335065933273814474897),(1185,1139531664957218976),(1186,106115288629401),(1187,139102114128026),(1188,8781690611216795689130),(1189,29319845722916825407553568),(1190,129206240559238),(1192,1013428127820030159),(1193,8892344075504718184601),(1194,36574286156372784414244886),(1195,36574286084320138514333728),(1196,2629943),(1197,19647073926779507122053142),(1198,3449175),(1199,3088727),(1200,106114617548960),(1201,16980353224),(1202,136345952133207),(1203,136354474958935),(1204,2892119),(1205,9187573042176412975271),(1206,9150593972441799458873),(1207,869297544769192109),(1208,5111768931523644527173116307595418),(1209,9298276040563148579001),(1210,1589797059895279630),(1211,842269349062525062),(1213,8781708627814328426662),(1214,1139539912099848367),(1215,14899863727),(1216,132504104665263),(1217,113813077770374),(1218,1139547611231699122),(1220,616567892525618061064776859854),(1221,19647258394225192422604814),(1222,15503990991),(1223,1139532766281089229),(1224,34155733468823776454246414),(1225,34155991763780352463994912),(1226,136902151110825),(1227,1139547611231748312),(1228,133603213615258),(1229,123708011643033),(1232,1044962120432017583),(1233,106115221545133),(1234,16912933043),(1235,13208413754460270542886),(1236,116560246309013),(1237,8781492448984833335435),(1238,74962293218737005958398120),(1240,129205167022126),(1241,1085498366912831664),(1242,3481969),(1243,132504104632497),(1244,1099011914909606109),(1246,1116994424628682904),(1247,139104396075165),(1248,1089973926376145066),(1249,132504104665261),(1250,76171219038350535755694252),(1251,1116998273120780461),(1252,111230325498569833262211089),(1253,932325396946477190),(1254,113809252556943),(1255,9150404794861318774800),(1256,71939277589826895831220359),(1257,65289669010057027776749704),(1258,102816753819802),(1259,98967926169768),(1260,106114953076896),(1261,31131869222130632009891854),(1262,1013429227600077003),(1263,36573843362457421347078166),(1264,71939720181062681064751242),(1265,76170591776977940905164954),(1266,1116976274834137143),(1267,9298276039463033053394),(1268,1139543212648243404),(1269,85222285721734),(1270,13872496542762075086873),(1271,13208332681418425950255),(1272,1071985919098314891),(1273,129206509420686),(1274,58337496888945382551404692),(1276,96718529974000387191210001),(1278,931005871429744064899861381174),(1279,1139543212648317098),(1280,1139544862318485724),(1281,105561236906039),(1282,1139532765609935048),(1283,34156139369243293977493518),(1284,999917328333758611),(1285,1117027414004408500),(1286,1445686270402904086),(1287,9335174031209408135340),(1288,9335174031210683580598),(1289,1139547611231772845),(1290,67103500528900082504908934),(1291,69520872399639044158505094),(1292,9187564043225643098295),(1293,131954280636463),(1294,42041784819369028507202486142413168672),(1295,8781686130709462900941),(1296,16980344941),(1297,1085497268072218825),(1298,9335020891779043483802),(1299,12987070831177165439005),(1300,1589895470011703334),(1302,1661876646850478150),(1303,1139540460647669941),(1304,1013428127551529110),(1305,133605092835482),(1306,123709890961623),(1307,999917328870465671),(1308,66800678634040638034854036),(1309,8191349782456284356758),(1310,134704738697353),(1311,123709622509772),(1312,968389382498336903),(1313,1022572930636008767783925579855),(1314,136904298930380),(1316,15101305032),(1317,869290946692645017),(1318,9187577558973267247304),(1319,616566078620208645728298672294),(1321,16040714286),(1322,16040878255),(1323,6383294111765882896523),(1324,79172421034033),(1325,9150454355355659141272),(1326,132506252378321),(1327,1094477526070509718),(1328,1013431976446238880),(1329,74961702850856956909060248),(1330,1094477526070542490),(1331,1013431976714641568),(1332,139104060383445),(1333,8892344075504718643412),(1334,75264487577461392254812304),(1335,34156139337730741036646417),(1336,15973671119),(1337,101716906573991),(1338,1094496769738989718),(1339,1139539913240846490),(1342,117659959230487),(1343,12986944727638752886809),(1344,16980541665),(1345,136905573990569),(1346,999917328870744214),(1347,36572404367797585294180384),(1348,4316799350066922192914),(1350,1139544311488717007),(1351,1135043461982658740),(1353,869291496448434329),(1354,8302034753246612430993),(1355,1071983718934585510),(1356,8634076146573720010956),(1357,11806479192865420607517),(1360,29319698144468883111936022),(1361,106115221397657),(1362,123709622419609),(1363,70729761424860112020193434),(1364,134702725243050),(1367,1139541563380875469),(1370,9187564045424129376432),(1371,136902151184556),(1372,515044717463179285298995609736),(1373,15772401839),(1374,9335056906830354989224),(1375,869295894494970001),(1377,8966158070098450612428),(1378,8302034751047253360797),(1379,100616656593031),(1380,106392593294463480296775777),(1381,569514986882342018429739950214),(1382,29319661219450040407744537),(1383,9150593986187239162008),(1385,85771571437601),(1386,999917878962176135),(1387,8781650092566125297799),(1388,8781618568468245332103),(1389,8191327264458147504329),(1391,69521425955105635693084872),(1392,16175128798),(1393,96718677764131256539545629),(1394,534854175943384603354314457224),(1395,139104060432587),(1396,5030624433294504206967720870740120),(1397,136901614297260),(1398,824256049930616982),(1399,1116998272919207993),(1400,999917878961627271),(1401,65288783476248604570755222),(1402,6899906536868456636566),(1403,101716839465128),(1404,8892344075503443116185),(1405,1121529913046130869),(1407,15772475506),(1408,1121530463808970968),(1409,1139547610761887858),(1410,1121529912375025817),(1411,16980467917),(1412,1080992019110232231),(1413,1121529911972389045),(1414,139104933011692),(1415,1058467972988420301),(1416,64986847178257875573334160),(1417,36574286156395326617550880),(1418,139104396075184),(1419,1058467972317143179),(1420,74962293209729256948105416),(1421,139104530301141),(1422,36573843362462369485094944),(1423,1139544312227045589),(1424,1121528811319795872),(1425,8929264569304701395113),(1426,1121502421631434912),(1427,100949475365906288218857546),(1428,133605160050823),(1429,1040450275608510671),(1430,1121528814205984976),(1431,96718234826095207838384153),(1433,72844864978737964850053272),(1434,8302034753246813847705),(1435,1013431975707648145),(1436,299615645461891771489036132384),(1437,4888650045273050160963861810184224),(1438,9187491980683265974429),(1439,139104395952333),(1440,1040449724778430602),(1441,16040943662),(1442,133603213631642),(1443,34156139369251542462447686),(1444,1058467971176259681),(1445,139103120826522),(1446,7121253956603625078937),(1447,4464548965583463874585),(1448,1058470170803527855),(1449,968389930576674995),(1450,15201256648396795215928),(1452,106114617417881),(1453,15772401871),(1454,15772426447),(1455,1008928925030785177),(1456,1139547610761756872),(1457,122060555313227),(1458,12550619187),(1459,1094503917571096746),(1460,999917328870269063),(1461,29319845722916825407553565),(1462,8302034751047320739985),(1463,139103053611165),(1464,132503232192657),(1465,79171347423311),(1467,8929296117045168758982),(1468,1085498367919333575),(1469,1085498367919333552),(1470,76171477315286115515269330),(1471,614090803816416128956676489358),(1472,138553499009120),(1473,1139544311555875029),(1475,123624987840968476690931730),(1476,103375628089503363965288518),(1477,130305953980587),(1478,1094475326778867880),(1479,8523395679382683197575),(1480,100957481266335730660638790),(1481,299610809352780439751368302624),(1482,1094492920508293259),(1483,1058466872805515403),(1484,131955220553809),(1485,74962256325246109491724454),(1486,9335146996966924705946),(1487,12550815901),(1488,29319845722916825340444701),(1489,76473450479736795956920521),(1490,1139543212648243401),(1491,102816082534539),(1492,129205166907531),(1493,118207768879242),(1494,133055940870240),(1496,8892344075504718610592),(1497,12618036865563303231567),(1500,129205167038618),(1501,968384434159108234),(1502,1139534415682281617),(1504,534854176828936409132123234440),(1506,14832697501),(1507,826975985876267147094949167174),(1508,8191327264457543311495),(1509,1139547611030438069),(1510,136902151168176),(1511,9335137998013805895825),(1513,8781708649256550097035),(1514,15772475614),(1515,1085496717980852429),(1516,128657223270486),(1517,8781492448984833540251),(1518,136903761952921),(1519,16175161566),(1520,1121502421899804825),(1521,76473708761182573151494313),(1523,136901614207129),(1524,8634098642579275219111),(1525,1121523865061171353),(1526,1094496770006950035),(1527,1139547610493149365),(1528,139103993299117),(1529,139104932823221),(1531,76171255940846431783010511),(1532,73148830697834615089316020),(1533,1090000867967975594),(1534,139104597450925),(1535,123158188490785),(1536,1121529912375042229),(1537,1085494517279613073),(1539,1121523865061089449),(1540,255041945181199821217651351566),(1541,65289927079803932852248712),(1542,75263602025646816876478609),(1543,1139543212648112304),(1544,76473450479738445022986409),(1545,842273747646120104),(1546,8523238036351483216022),(1547,616564265157791339876579729574),(1548,614085967522769794793001386134),(1549,65288783476248604570755208),(1550,133605830877331),(1551,1139547611231781064),(1552,8892393620597372199057),(1553,130307027779789),(1554,1139547611231625431),(1555,73450729886136926427529384),(1556,999914029798981786),(1557,1121529911972421813),(1558,819738705199775883),(1559,8781618566815152193671),(1560,76473745663680668939780273),(1561,139104395559032),(1562,129207180632271),(1563,123158188458017),(1565,8892389112049942503569),(1566,139104597401773),(1567,62870046285209169762017416),(1568,134705946730703),(1570,1008925627905581208),(1571,9335169523761758757043),(1572,36574286124867380446691360),(1573,9335137996364538454189),(1574,869293695672983697),(1575,12550627462),(1576,106115020071065),(1577,106115221397649),(1578,136902151168160),(1579,106113610752145),(1580,1094503914618151051),(1581,869290946088607889),(1582,1094496768799236243),(1583,1917043),(1584,133604757094517),(1585,1094477525197996179),(1586,139104530170069),(1588,106114617417873),(1589,106114214731921),(1590,12987052816778589241376),(1591,96723215973969593341706272),(1592,74962440810696296556298390),(1593,134702590951592),(1594,1121523315305160857),(1595,130306356682952),(1596,76473708765688922161709228),(1597,1589832797848731696),(1598,1139540460647653546),(1599,1982698),(1600,1094493471136932041),(1601,136902151078048),(1602,1139547609419415733),(1603,1094503917571219657),(1604,139102986346610),(1605,139104530301109),(1606,9150620988537844391975),(1607,139104060334235),(1608,1121520016837714127),(1609,1121502421430042769),(1611,127243907148985244444270679),(1612,105563586494497),(1613,106114953126033),(1614,100952795824878851417890895),(1616,972895730905047175),(1618,1094477525533655194),(1619,1139543762806513837),(1620,67103352950441142543343768),(1622,14430134386),(1623,1058448728716075162),(1626,100615582834826),(1628,12550750365),(1629,71032878404550149320851595),(1630,76473708761184222754242733),(1631,129205167055002),(1632,1094503917571219669),(1634,8781546491630270398599),(1635,122060556288147),(1638,5030594721826793219665755435696280),(1639,133603213615274),(1640,85768417058849),(1641,106115020095641),(1642,106114483224721),(1643,133603213394067),(1644,8117409653533988520083),(1645,123155772473377),(1646,105563586043937),(1647,73450914551754191149842636),(1648,1121529913046163637),(1649,1040428282691272873),(1650,12550750355),(1651,9335092949373081411738),(1653,7933036814230610911367),(1654,1139532765609918618),(1655,124258908258418),(1656,8375664084311025746090),(1657,1103514961828012178),(1658,14899863598),(1659,8633859946850014077069),(1660,96722736381154319414001696),(1661,1950085030084952078),(1662,1139544862251368629),(1663,8265082710607321956496),(1664,1925327),(1665,8966135548799832473746),(1666,69521425950599287017750662),(1667,133605831139506),(1668,8966135551548611543186),(1670,1139544311287210141),(1671,968391031765778567),(1672,1135039063399309484),(1673,1071970524324905102),(1674,11142761241211866308650),(1675,1071985919098740906),(1676,599232499111769452597506064552),(1677,1071985917487825005),(1678,1049460773398061206),(1680,1139543212648366256),(1681,1071983720074961031),(1682,85771571175457),(1684,1089992620221554834),(1685,72543814246023676207759392),(1686,139104396075208),(1688,1049465171377447046),(1689,1035947225669755014),(1690,626472622282310626644432699544),(1691,139104597303507),(1692,76171182144862937689718954),(1693,13577312602188029493265),(1694,255035295166715121084143968278),(1695,79170139185167),(1696,113259361722383),(1698,76473745663680668939722921),(1699,594280739987681627871027519520),(1700,626469297367290732451278209197),(1701,8781442908838840983698),(1702,1071959527463968938),(1703,132503701938349),(1704,8781492451183923945640),(1705,8670811988390866919562),(1706,1139547061408850093),(1707,1139547061408858292),(1708,824256600088977543),(1710,8892389086209204658342),(1711,122059348205715),(1714,1071958427885191337),(1715,75264524651099022461124785),(1716,65289410570967669760229511),(1717,9335151511013455913098),(1719,1932092624492609558),(1720,9335124487216131694765),(1721,1139539913509036205),(1722,102816753819818),(1723,1085494518353567920),(1724,76473413397078220452782240),(1725,601708380518645410685210747014),(1726,8634076141075893010570),(1728,1121530463204679852),(1729,8929066406522781909138),(1730,71939572589096243238879400),(1732,16175194339),(1733,1139544862251368620),(1734,76473561182699992212930731),(1735,16980533461),(1736,71937912373122410124509326),(1739,8781708627814932406441),(1740,1121502421899878560),(1741,15973753047),(1742,8892389092256384262289),(1743,67103352950441142543122578),(1744,8523413698176957669511),(1745,8781442908838773792903),(1746,71937986160098704962502801),(1747,96217066512527),(1748,8634089657372602122444),(1749,139104060121269),(1751,130304208887976),(1752,9187577550726460014753),(1753,132503232192687),(1754,75264561364439886183399599),(1755,121509659500714),(1756,139103321718937),(1758,1085496717980590253),(1759,9187577558973266985127),(1760,131951059410991),(1761,1099011915513651410),(1763,12987016787981905813536),(1764,1040449725382910157),(1765,13577348635934797389872),(1766,8744747577974642131092),(1767,65289410557456870878118033),(1769,9150454355355390812312),(1770,139104396075228),(1771,1121528814205984944),(1772,1916987),(1774,139104932954293),(1775,16980541640),(1776,134155586912370),(1777,139104597450987),(1778,1917114),(1781,1826902),(1782,1139544861110132909),(1783,113647623771502378138214455),(1784,16175055023),(1785,15975961310911032246286),(1786,100949106403997718168084494),(1790,123708011454480),(1791,106113677393936),(1792,869283246352506959),(1793,106114953125934),(1795,4482848325663525781442146834940040),(1800,1053939631262097546),(1801,11142342363015744405542),(1802,9335151509913206218925),(1803,106115154485408),(1804,819740354534367366),(1805,123158255820974),(1808,1053945129088696492),(1809,279805884750227058823260405774),(1810,16980476129),(1811,62871780292669494613074056),(1812,968375087236792473),(1813,72846562340433964538658987),(1815,139104395952301),(1816,1949911),(1817,1949903),(1818,1139540462862508213),(1819,1013431426757615773),(1820,73450729886136926427553966),(1821,584369360253532965990552436874),(1822,12987052816778924392473),(1825,129206576603207),(1827,136902151102633),(1828,129205167063215),(1829,102816485367922),(1830,581900431904289392926215250055),(1831,129207180583113),(1832,1139539913307725997),(1833,129206710821018),(1834,126457662332999),(1835,999920077112828061),(1836,134154512908402),(1837,8781582520977380917383),(1838,1139547057717362845),(1840,133603213631658),(1841,842274297670353043),(1842,8670811988390866698375),(1844,1094477526137757831),(1845,6899911046515666509959),(1846,7121285486749356015784),(1848,1121496924475957398),(1849,8191349782456284315798),(1850,1085493968932364359),(1851,72241951838654163737788620),(1852,626472622319213125292392915116),(1855,136903225057464),(1857,1139543212648177871),(1858,1089973926577488042),(1859,103371053603253043029753926),(1860,76171182144862937689759914),(1861,1523827),(1862,842273745968119942),(1865,1121530462198112440),(1866,37222623403294738514020087573217689744),(1867,589329282504815960585776996486),(1869,1917053),(1870,1982589),(1871,1826912),(1872,138554640154810),(1873,616567892931446430686386995406),(1874,9187577545776241746090),(1875,1139547611298865383),(1876,1892477),(1878,4464580488031405129753),(1879,122608969900166),(1880,133605092581515),(1881,8228076619823022727337),(1882,824254950418882710),(1883,102816082665619),(1884,9187482952041386860713),(1885,1139547611231748280),(1886,13577312604387119996945),(1887,1085495067438227601),(1888,133605092442262),(1889,133606300901577),(1890,133605092892873),(1891,62870636662092568835793031),(1892,1085491220153868441),(1893,1094503914618151085),(1894,11806425149670160719904),(1895,1121502422369714342),(1896,106114617442449),(1898,106114214764697),(1899,279794095952431733781381193750),(1901,9150688561780017922200),(1903,8744797145060078903469),(1904,1824026575072108616),(1905,458071970269077539887304269856),(1906,747805852612901954708832616486),(1907,98967926202513),(1908,1842038771873669164),(1909,995394484165582994),(1910,1071962826737049773),(1911,1892559),(1912,15772115083),(1913,1004408831453962393),(1914,1094496770007195795),(1915,1094498969231777973),(1916,9335174031208602861721),(1917,1089987120515678387),(1918,8781582524825738797191),(1919,8781708647057929658503),(1920,12987016787981905428497),(1921,106115288473745),(1922,1121530463808970936),(1923,1121530462734844057),(1924,8302034751044568981649),(1925,134702188167317),(1926,4827792911429812183138106617438374),(1927,1121529912375124149),(1929,9335137998015349260457),(1930,76473745411448850015985837),(1931,12987016787981637378080),(1932,1139547061408858297),(1934,8302034753247350784207),(1935,123709823795354),(1936,1013431976714248337),(1938,139104933011676),(1939,123708011618457),(1941,136904298963161),(1942,136902151151776),(1943,9335174031210683621558),(1944,1085497268072161446),(1945,1013431976446197920),(1946,1139543212648169648),(1948,1085494515534741673),(1949,1121530462734917785),(1951,601710798849972047855851192454),(1952,1071985917487882413),(1953,133056008265914),(1954,515044718053547161499015979144),(1955,1139543212648169641),(1957,1139547609419415666),(1958,74051171000359422397972512),(1959,7969822186296535220247),(1960,106114885968032),(1964,65288746582760457151651976),(1966,869293695404605585),(1967,11142189240628413808657),(1969,138554170064950),(1970,134702188298408),(1975,76473708517959602950963354),(1976,108202661326189092844003375),(1977,279803768724178326555694850080),(1978,1071986469458231435),(1979,1837521980522823709),(1981,139104933027954),(1983,139104932823154),(1984,55617266144289887205113992),(1988,1040455773703315625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573450 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203a0efc1471081 0x377a10bc48f0256 0x2a04402423b8992 0x1b6c3ab814d14fe) (w 0x11d43a887490e3a 0xb7c11d8a7d0f92 0x3a9c75d414d88de 0x1ffc5cf87e3029a)) (q (w 0x3794028824f003e 0x4ac3278217086a 0x31fc40789850ab2 0xf5c586412b8c86) (w 0x193c2c7835b0d5a 0x85e3598e76829b 0x203a11dcaa709e5 0x31fc0958379924a))) (q (q (w 0x1d94402412b8c86 0x162627b85090ad7 0xedc01880910051 0x15c42a584d11e42) (w 0x3435a83c9036a 0x5141aa84eb033e 0x149c28d87d3028e 0x2462ac8f1f1b52)) (q (w 0x19541ad86b3131d 0x6d663f86410c86 0x7c1dbca030ff5 0x2cea28dc12b00a2) (w 0x23741fa8b990bca 0x146c3ff8805092e 0x144127835b036a 0x195432280910c8e)))) (q (q (q (w 0x19ac1ee86410cae 0x190c2378de50256 0x300c71041b598fe 0x2e641ff8e2f0f5a) (w 0x93c402849711ba 0xf740958de50c86 0x195c32a80910c8e 0x11bc095866b0c82)) (q (w 0x15646f283dd0c86 0x146e0da8c7f0c8a 0x6ec2be85931579 0xdbc28d8aef0006) (w 0x8ec0a38145001a 0x6d41aa8a99042e 0x3794028801f0122 0x190432a865707ba))) (q (q (w 0x190c095866b08de 0x24663f86450ab2 0x191c04883b70b11 0x93c00f8c7f0c82) (w 0x24609580510c86 0x201419f892d05e5 0xc8c6f241b58ffe 0x237210bc09109be)) (q (w 0xdbe1fe823b91da 0x79228dc52714d5 0x1fe42008d410b5e 0x3a7c5de87d30f5a) (w 0xf74405836f100a 0xdbe5aa87a911aa 0x162628d8b3f1549 0x162c2ba86350d59))))) (q (q (q (q (w 0x107c59d85e506b6 0xffc11d45758be6 0x162440285750f5a 0x11cc1ae8e5506de) (w 0x115c3d28b550e92 0x1ffc220843507ba 0x169c0f287f886df 0x26d4403860f0fa6)) (q (w 0x1c4c38c858311aa 0xfd412e83430d8a 0x2ef42a5880b0f5a 0x1f2440285270a36) (w 0xdbc247849d092e 0x7c3fd87ff1012 0x4ac0288643049e 0x31fc048844107ba))) (q (q (w 0x14400f83b7042e 0x2a342a540918256 0x190c05a8c7e83cb 0xcfc4ac890e816b) (w 0x4c19782ad0ac2 0x1e2c21a8b890c9a 0x140c320871f0e86 0xe1c32386e70e52)) (q (w 0x19cc33883c108aa 0x1d843cd82f30a7a 0x93c63f86270ea2 0x1fec04886430d2a) (w 0x7c02883b70ffe 0x101a10bc12b092e 0x95c360874104b2 0x13ec1e08f770dca)))) (q (q (q (w 0x17d457081e884af 0x95c1c184031016 0x19ac179853d07ea 0x243a0f4c4971002) (w 0x4c07885611512 0x1d1c21a838508ea 0x191c36086410e5e 0x230c3398671039a)) (q (w 0x7a43ab87590e92 0xc6c3218c7f065e 0xd4c3fd80b51bca 0x83c38784970122) (w 0x85c38e833f0686 0x14409583b70ffe 0x23aa009c24f003e 0xd6c0c7838f139a))) (q (q (w 0x202a0c7ca1f154a 0x180c2fa87f91672 0x18244c68807031e 0x7942078ef5091e) (w 0x1f8c00988050a12 0xedc4008353173e 0x31fc04880b50ffe 0x11bc321824f003e)) (q (w 0x4e0958de500a2 0xcac4ab844518c1 0x31fc0098803049e 0x28141d689ea80a3) (w 0x15641b58ac319da 0x341c594889f0912 0x190c11c852d088a 0x24663f80131006)))))) (q (q (q (q (q (w 0x22042ce8b8f0019 0x156425c88d312c6 0x14b42228d070122 0x190c57782e9103a) (w 0x31fc00f80131006 0x2d0205ac3390cd6 0x14b4760848d028e 0x362435a412b888a)) (q (w 0x437781a9038e 0xb140e486bb0dc2 0x1c3c2968339058e 0x3b040a2812a8003) (w 0x189c3fd800101d2 0xd0c6f2855f1a0e 0x1e6c19783330e3a 0x191c028867112ae))) (q (q (w 0x2443208559091e 0x200c12784451a0e 0x2d463f801f0026 0x37945cf87e28003) (w 0x5f44ec40018002 0x26f44b7405198a2 0x38844ec848d023a 0x1ad43e983210ae2)) (q (w 0x341c2ac80910a5a 0x200c22286410cae 0x190c63f801f0026 0x3794000866b0ffe) (w 0x200c22283788003 0x463f86430026 0x229463b83ee8003 0x2460c2854c803f)))) (q (q (q (w 0x36a205ac0650219 0x2ec420d845913d2 0x43208ec6090a4e 0x269a05ac0b50a4e) (w 0x203c40588071caa 0xbf4072410d9006 0x2c8a072c19b016a 0x2d417e85911d76)) (q (w 0x385c0cf80e581ca 0x4ae05a82fd069a 0xa4c0ba86010ebd 0xf740cd8c850fea) (w 0xbf416d8ecf007a 0x315405a418f816a 0x39b20e3cdfd0353 0x124c2318a6d0cce))) (q (q (w 0x9840dc81b30cfe 0x202a0e4c0b505fa 0x8ac46a877f1a76 0x7242c081c70342) (w 0x9840dc87f91a82 0x63405a82fd0752 0x6a601e83dd0352 0x6a20e3cbcd0169)) (q (w 0x8c20d4c1c7048e 0x6a41d480b503ae 0x67c4d18d188353 0xbf461880e50fea) (w 0x86c71241c9816a 0x36fc0e8865d033e 0xbf40e381c904c2 0x1a0a0e6c0b50352))))) (q (q (q (q (w 0x14fc2a386b50ade 0x6e40c686070d5e 0xbf41308c5503a2 0x75e0e681a9016a) (w 0x6343038b0d11b1 0x75c0d480e5016a 0x79605a82fd0692 0x19740c78db117a9)) (q (w 0x268c0dc812b033e 0xbf40eb80e503ca 0x2f340e681a9016a 0x72c63f40e5816a) (w 0x2d40e4806517aa 0x1c02095c1c701ca 0x1ad411a822f13ae 0x9840e880e510a2))) (q (q (w 0x4ac0e380b505fa 0x275c67281bd001a 0x214435a8235045e 0xbf413081d101ca) (w 0x63e09581c7016a 0x1abc0c784e10c09 0x67c1928e610436 0x1ad411a822f13ae)) (q (w 0x4ac130885103a2 0xbf401e83dd038e 0x386a095c0e5016a 0x2d245c0418f81ca) (w 0x4ac07285a300ca 0x63c4d1888c81cb 0x2d417e80e504c2 0x46c0ba8b7681cb)))) (q (q (q (w 0x11746b385f31432 0xbf401e83dd05ae 0x9cc13c819f016a 0x9e45c6403d81ca) (w 0x37c208dc0e504e6 0x39445887f900ca 0x359c25e803c80cb 0x19405a82fd08ba)) (q (w 0x20fa01ec0e504da 0x9cc01e811b0b2e 0x2f3407280b50842 0x3954239403d816a) (w 0x201471e880e80cb 0x39601e87fa816b 0x90208dc43d033d 0x5f44b0412b9d12))) (q (q (w 0x18540ee8ce282eb 0x5946cc8744831f 0x7bc6c241a9900a 0x71e1c0819e837b) (w 0x72622482a10c89 0x23a0e5c1d115d9 0xefa0e6c0090016 0x57c5ff41d78006)) (q (w 0xedc40741e582ca 0x83e411880e83d3 0x213a10bc2f111b5 0x212c42987cf0c66) (w 0x2f02117c849108a 0x1f9c4074231832a 0x25840eb4235900e 0x202a0ebc165044a))))))) (q (q (q (q (q (q (w 0x1acc6d1423994b2 0x3dc435424f84ce 0xab64698c0a84af 0xbf60b28745006a) (w 0x1f4443188710bd1 0x3c32197c85b10be 0x664359855917d2 0xdbe17686328673)) (q (w 0x243c174870716a9 0x13c469484f486f3 0xe166288cda8703 0xe1e2e18daf0b95) (w 0xeb6386835d1add 0xf0616486c708f1 0x20cc41c82fb0c79 0x26cc1f68d771b12))) (q (q (w 0x1d241a18763048e 0x10543b087570e3a 0x2f6428a817714fe 0x12dc013889d0f9a) (w 0x123c45189e90992 0x1084284899705be 0x13dc46c8ebb0c9e 0xea40bbc59506aa)) (q (w 0xbec4b18ea085f7 0xfb657b892485f7 0x158c3b9874f1d0d 0x5c43ae440386c2) (w 0x220c42588750fde 0x200450885530806 0x67c78782f70612 0xfb44018109086a)))) (q (q (q (w 0x3b0c2c783970722 0x265c3758a830b02 0x1eaa201c8d90c9e 0x216441087d101de) (w 0x10c429a440791a2 0x5a441b441b8a72 0x106c3f688490faa 0x1d443a4871d0eae)) (q (w 0x209c07787d682d3 0x101c0b48bb308ea 0xfb421a84dd09be 0x23640cd88cb17de) (w 0xb7c28482fb09ee 0x28442d886b482d3 0xaac0b4819f0602 0x12dc1cd8e4f1006))) (q (q (w 0x100c2478c870992 0x193c17d84f70bc2 0x14242e6896311b2 0x145446c8b0d1bca) (w 0x21240b687ba82d3 0xea20b6c16f0fda 0xed45ca416982d2 0x1bac54183ec82df)) (q (w 0x2e843f942fb8c9e 0x1ffc3c688051ee6 0x2e46b287f911ea 0x2c58688cf0b6e) (w 0x245c6a281a90326 0xb7c1f6830d15d6 0x228c5ee839d0556 0x155c50982fb091e))))) (q (q (q (q (w 0x1ff429686b309ee 0x1454284864f1372 0x258c0bb852f0a22 0x23640b484d7124a) (w 0x1bd205cc3a91bca 0x11ea0b4c1651496 0x2eca0bbc65315f6 0x28520d4cb2716c6)) (q (w 0x11fc2228ad5076a 0xeec5e342fb8a5a 0x3c941d4430d87be 0x190205cc8d90172) (w 0x67c32b843d0ed6 0xed638e8ecc873b 0xff442d8dcb10c5 0x25a45d943bb8c1e))) (q (q (w 0x7ec14443ed9e2e 0x100e04583108513 0x14e429e83fb09f1 0x1f24178880e87f7) (w 0x106e16f8e29080f 0x1ada218c2691d65 0xbae17580f301e2 0x2302224ce691265)) (q (w 0x379446c80b903ea 0x125c594880288ab 0x21406a445d891e 0x1e8c58983fd1732) (w 0x1f2400187f108ba 0x1ffc129828f05e2 0x201c05c880f007a 0x1fe46f288d903ea)))) (q (q (q (w 0x356402880b08aa 0x11544058db31a41 0xa3e1d48de50b02 0x20145898169077d) (w 0x26b41fa841f14ba 0x203c6d985d91e6a 0x36441a641698bfa 0x3b14401445599aa)) (q (w 0x2004127835b0352 0x2bc206819f07aa 0xb4763851517e2 0x1d2422a874519ba) (w 0x5a43c8880b0f52 0x59422e80830cda 0x201c05c880f0bfa 0x19543238de503ea))) (q (q (w 0x23641d48657051e 0x200c64e84f282d3 0x112c09e82fd0f52 0x202c400800d0f22) (w 0x103403183d50cde 0x2dc05781e9083e 0x203c2fe81650f82 0x37940fa88070172)) (q (w 0x195c14786550c8e 0xea466e851511b2 0x5720d4c745006a 0x1fc00680db027a) (w 0x14545f8819f0352 0x37940b2874519ba 0x5a446c83a90cae 0x195c77381651da2)))))) (q (q (q (q (q (w 0x19040b4c8d90752 0x2364225886b0196 0x5a42e0863c8353 0x4f40d484f31aca) (w 0x21c6d1800d0896 0xd46f285fd11b2 0x30dc5ff83a90a2a 0x59476888051dce)) (q (w 0x6a62938aba82d3 0x22ea0b4cde502d2 0x149c2848a810c72 0x3b4463f80011932) (w 0x190a0fac1651c92 0x6a677381f50352 0x20346d28bdb18c5 0x190c34389070bfa))) (q (q (w 0xc6c77382211022 0x5a47738e48851f 0x292c6868bfe85fb 0xd7c1508da50d66) (w 0x59417e8c7f0002 0xa3e0b4828f1dce 0xa3c0d48ed1186d 0x24820b4c16502d2)) (q (w 0x145466c41a98286 0x66c0b4428f81b6 0x147421187f682d3 0x3b440fa8c3685fb) (w 0x31fa0fac1650c86 0x40fa8ee7052e 0x3b4464c41f5866a 0x190a0fac16503ea)))) (q (q (q (w 0x3b445ff8e4906be 0x153a211c16503ea 0x115629384c51492 0x241c19082971d39) (w 0xc6c11088110c86 0x2ffc2118ee706be 0x108e0b281f51da2 0xc840068e4d1d11)) (q (w 0x2ea4672826f1dce 0x88448385fd1c92 0x118e21186430636 0x31fa098c0db0261) (w 0x102237c143194a 0x35d4006812d0046 0xc6c110890719ca 0x37c5d380a708de))) (q (q (w 0x392415b80008083 0x29e724819d1b16 0x3b1c1478bab0215 0x107c01b8dcf1eb2) (w 0x37c2908b6f1366 0x107c763428f8bee 0x1ab466c8661001a 0x37c02080a7051e)) (q (w 0xb40244041974e 0x3adc00680a78106 0x2e9c0208ee7033e 0x7d40b4842308c6) (w 0x109c1ac404182ca 0x1e1451f8417083a 0x36cc55a4169966e 0xd662fd8a70851f))))) (q (q (q (q (w 0x1f22211c4c70dc5 0xb7c0f482ed1336 0x3c1a231c80f0ff6 0x160c711446f8606) (w 0x1ef460487b688f3 0x11f44fe44938f62 0x1dc12a8c0888fb 0x12f6586880c896f)) (q (w 0xae609a82b9025d 0xe613b80391e89 0x200c24e80bb08ed 0x13863fd8a7d0f92) (w 0x227cc64f1505 0xf452d44fb8516 0x176458f8c108a07 0x15862008ebc8a7f))) (q (q (w 0x1ab22b1c2530c1d 0x14b46bd456f8576 0x3ad457a45718012 0xc9414b89d88aeb) (w 0x18bc23a45898646 0x223ac7490e0e 0x18422c5cc7f052e 0xe261c4838b0da6)) (q (w 0xd6a1c5c52118c9 0x148672785fb155e 0x164e61a8e4f06b5 0x2da22cbc08b0ff1) (w 0x29222d7c52d088a 0x24743c645c1898a 0x15c02a80810bf6 0x67c6a289948bcb)))) (q (q (q (w 0x291415545e9999e 0x18be3278ef90dd6 0x19162e1886f0b95 0x53c01584ff00c1) (w 0xe2408783c70086 0x1eb4104809f013a 0xd0c1a0853d0a76 0x1e1c49586d50e3a)) (q (w 0x1b2411581a3034e 0x14cc37a80750f12 0xfe0f1803e8057 0x10e6608c8706b5) (w 0x10ac67f83d109d5 0x2432030cec5088a 0x31fc2c5819f1b46 0x26ac3f587250002))) (q (q (w 0x27e01e87fe813b 0x2382087c03d186d 0x1f6c2208149178a 0x22c732414f86ae) (w 0xf74297806f18fe 0x14bc0378c7e8347 0x31043ee41a787ba 0x1d4188801f0866)) (q (w 0x2044741880b0c8a 0x1eb440682510d0e 0x3bbc2ad872b0b86 0x17ec1d78ad707ea) (w 0x27c0d187f9034e 0x68e1ee852f00de 0x258c0d3cc410d59 0x10642e18bf7003e)))))))) (q (q (q (q (q (q (q (w 0x3bbc12583110ab6 0x14bc03785fb075e 0x8520f1c08507ba 0x78c63f42159c22) (w 0x68c1ee852f00de 0x78e01e86f48347 0xd0628c8c910a99 0x21a44438c6d10e9)) (q (w 0x5ce0b987ac8713 0x2e21e3c3cd0d5d 0x1bc30f43cd8346 0xf741e685310172) (w 0xd0c123821e879b 0x10341e78cea843f 0x2141b985311212 0x3e46878165005a))) (q (q (w 0x10ae17a8f808833 0x38409784610155 0x12403480b1081a 0x3841b484ca8093) (w 0x6c4494865f0052 0x2ffc2158049033e 0x78c042802d0832 0x3e41e6803d02ca)) (q (w 0x1263018efc8053 0x238c405802b1151 0x2064402880f100e 0xbcc407402b8ff2) (w 0x2ae11486fd1256 0x125c4a5831d0ff9 0x30ba0d8c0ab101e 0x1bc6f241e38b5e)))) (q (q (q (w 0x10661ee8c7f0a5e 0x1104470850f0291 0x30a416581a3107e 0x2b5c2088e830816) (w 0x5262fa852f075e 0x1062165c29d1bc9 0xb2c00041498292 0x78c26542cb98fe)) (q (w 0x29020f1c5fb186a 0x233426784590202 0x3e40f14411879a 0xf341ca8b5d0822) (w 0xa408741e38596 0xf3422e880e8053 0x7fc68d8562821f 0x12c50244118ff2))) (q (q (w 0x1044045840303e2 0x1d5c3ad8749136a 0x27c2fd810f0a7a 0x14bc0148803000e) (w 0xfd40f18ca1075e 0x524402880b0596 0x22e47f86b08097 0x104c03a88190361)) (q (w 0x22c27b89630622 0x3d042f080490ff2 0x14bc1d788050096 0x17ec0a483cd0052) (w 0x3284401809f0596 0x1524632402983c6 0x78c014893b081e 0x3d0c0d3840e8053))))) (q (q (q (q (w 0xa601488d88093 0x12e2fd852f1dfd 0x240a014c2cb0052 0x22e178849d118a) (w 0x1bc777855b0a41 0x14c465081011a1e 0xb2c1ee80290346 0xea41ac81a28053)) (q (w 0x1ba014c2cb0052 0x18fa087c3dd0a5e 0xa474685fb1c62 0xa4627810f18fe) (w 0x97437f87f8821f 0x1f0c4d081a10ec2 0x10341cb8a970a6a 0xecc084886707ea))) (q (q (w 0x1d445e83671132 0x2eb41888e4f0fe2 0x13dc2868f4312c6 0x14bc1d7800d198e) (w 0x20fc44986f70bf6 0x2e4014803d18fe 0x32f406a4149821e 0x7fc45a8f41081a)) (q (w 0x142455d831117fe 0x2e4014803d140a 0x30742ab85fb021e 0x14bc1d78cc708ce) (w 0x191c0008e53027a 0x52414f844b0c82 0x68e4b982d681ab 0x2e4225864101aa)))) (q (q (q (w 0x52414f8001021e 0x345a06ac029001a 0x1a9c0d141498bf6 0xebc47086410b8e) (w 0x42fd80b90896 0x43c06a800d053e 0x103404641a38052 0xd9c00f8abb0212)) (q (w 0x331c2ad850d12c6 0x14bc1d78bfb0b96 0x68c63f883f0bf6 0x43c01480d5001a) (w 0x14c1b88380811b 0x14bc00583111c9e 0x226451640d58762 0xd743fc80490ac6))) (q (q (w 0x1e542e688671006 0xfd4741891f13e6 0x185c02c80530eaa 0x28144b1843509e2) (w 0x17ec3d9855b01aa 0xf463f883f0dee 0xec4297810f0172 0x2d9c65d4049811a)) (q (w 0x13c402c80531bca 0xec4297810f08fe 0x20640d8880281ab 0x1d404086dd0ff2) (w 0xd9c45283b30bc6 0x22740b887f10bfe 0x258c28a8509082a 0x9c2d1888f0a1a)))))) (q (q (q (q (q (w 0x2e4014803d0002 0x13dc1d8852f021e 0x9e046804901aa 0x3494402802b0155) (w 0x145428485e50bb2 0x20403a84f70172 0x1542e380890ff2 0xea440185fb0762)) (q (w 0x155c02987ff1d82 0x137c51d402b8f66 0xac3ed83ef1976 0x9c2fd87b30aae) (w 0x14bc087803d01aa 0x9e024808d0762 0x17fc1b38a9707d1 0x258c284889d0fe2))) (q (q (w 0x223c2d1852f01aa 0x260c168810f0172 0x414f8029004e 0xa7c0068d0118fe) (w 0xa46808c7f0002 0x1c0448aca804f 0x149c2628f328053 0x1264f38ad48057)) (q (w 0x22669181bb16fd 0x2362bb81e11735 0x3c5a055c107147d 0x34e206ac903125a) (w 0x10242a641078d1a 0x2b6c56f410f8a9e 0x4ac667855a8347 0x17f43f5826d0e42)))) (q (q (q (w 0x1cdc69d41a783f2 0x1f54756887c8363 0x31ec29d41e3904a 0x5a60c1816883ff) (w 0x41e0fc85fd020d 0x3c0212ec497144d 0x291214fc25512ea 0x2762168c54d152a)) (q (w 0x29244a943679e5a 0x395a1e6c52715f2 0x6ac4e043e98a2a 0x6ae01e81f916a2) (w 0xfbe011801d11ed 0x55a201c2ed058d 0x62c0874157893a 0xc0c16b44098a56))) (q (q (w 0x3ce42c68e2a8607 0x104613486b306f6 0x1fc2209c46b1b99 0x14f20dbc1b70372) (w 0x20ea04dc1130136 0x6c407e44158316 0x6c62fc8f3e81fb 0x292220cc03d1a69)) (q (w 0x147c2a644339d8a 0x19bc19d8610888b 0x2e9453484d08677 0xf453e44618bb2) (w 0x155c3a98cde88cf 0x133e508880c8997 0x2032268c51502bd 0x89459244ff9a0e))))) (q (q (q (q (w 0x1d5c2024225855e 0x5540c844058efe 0x148673c8d8a8a1f 0x14c62f5835515d1) (w 0x39246a6831f0001 0x11dc2be8e548a93 0x1274162870d0e9e 0x843e4880f0ff6)) (q (w 0xa2c48681e11cb6 0x8dc2a48323194a 0x200c6a681f705be 0x29f41a38eed156e) (w 0x20d2010ce31007a 0x74c18f819f0cae 0x841214115822a 0xd1c7768d4d022a))) (q (q (w 0xd84270880e8043 0xc6c40388011006 0x180430181650c4e 0x1a544a28d8b0c9e) (w 0x17dc724834b068e 0x137c2a14115807a 0x18e435642379e4a 0x352435744e189be)) (q (w 0x1a9c2888e3a8a93 0x138431e81470a92 0x8dc4de8f0302fa 0x4540f683250642) (w 0xf4359860314aa 0x456724834b068e 0x45477689450041 0x195c6c64021868e)))) (q (q (q (w 0x99412f819f199e 0x32fa010c02104da 0x29bc4024115828e 0x4cc24787ad1016) (w 0x23dc00a85090322 0x45400683ef0376 0x339415a81ab0ab6 0x32fc0fc81550642)) (q (w 0x1aac3568d8b0b9a 0x59413582470042 0x9940cf8d79068a 0x1cc4000401584da) (w 0x9940cf8015056e 0x14842fb8e32802b 0xf46da8e8503f2 0x4560108015068e))) (q (q (w 0x6ae4ea84db0add 0x6440e681431b05 0x74c3118243014a 0x149c0d5819f03c2) (w 0x14842fb81151be2 0x36d4742894503f2 0xf400a83470696 0x7b414840158042)) (q (w 0x5601e8021002a 0x1fea010c73f07c5 0x8fc14840a593b6 0x193c6e94115807a) (w 0x6ae01e89190426 0xd241a58f1514b5 0x374a11bc19d007a 0xf43578f250c0e))))))) (q (q (q (q (q (q (w 0x634284823f8332 0x90e08a8015046e 0x270a136c18b1141 0x9b41218421137a) (w 0x23c429a4243807a 0x203c40288e3092e 0x86c27b86ab0c8e 0x33544a182df061e)) (q (w 0x200c1a4834b115e 0x38bc471426d8486 0x49c24b84f711ba 0x5941218803100a) (w 0xc3c16f826d030e 0xd16537880a824f 0x201424b8dc10f5a 0x191c3558bfd0b9a))) (q (q (w 0x1fe41218803024e 0x9b40c38165002a 0x21f2093c30f101e 0x34521f2c7c507ca) (w 0x235440385a70bfe 0x125c202858314de 0x203c471880903fe 0x1ad43d6880b100a)) (q (w 0x13dc6db86370b92 0x86c35786ab161a 0xd1c4e182470426 0x5940c3812712de) (w 0x200c00187f904da 0x49e1218115002a 0x270c138850f047d 0x8dc1218015068e)))) (q (q (q (w 0x45409381ab064a 0x35c0e7858683ff 0x44408988d70fc6 0x1d6c36d89b51016) (w 0x14e43e488010ec2 0x5341c1867d091e 0x81c28689631dde 0x2c342e684f70cd6)) (q (w 0x15640aa8a7d0abe 0x13842a1864f187a 0x67418b84211e4a 0x7fc16f83250332) (w 0x6ac190823702ca 0x201401e8115024e 0x16dc2f440d78486 0x2c346c58f2f1422))) (q (q (w 0x108406b803d0c9e 0x151c28a81908223 0x9dc0ee81d90d06 0x276406b819f132a) (w 0x456088803d1382 0x63415541278cba 0xacc1a383490c0e 0x1aac00a81150336)) (q (w 0x38a08ac421024e 0xafa061c4690186 0x151c0c840e3860e 0x7640ee82770d0a) (w 0x30c071819f132a 0xc8c190836702aa 0x30e06b8127022a 0x1f24405849914dd))))) (q (q (q (q (w 0x149c35a40e38f5a 0x1abc2e680e3100a 0x2fcc4e089d902ca 0x38842da8421007a) (w 0x270435780151006 0x9dc1238111007a 0x30c5f9819f132a 0x12dc42c40e381ae)) (q (w 0x21d441287bb10f2 0x29208ac2cd102e 0x3c7453e88071a82 0x64429387f9148a) (w 0x16dc038857702c2 0x31410185b50bbe 0xa2c679831f0016 0x7440f3827701c6))) (q (q (w 0x27044ec899503ba 0x1abc5f9865b033e 0xf408880c30d5a 0x2aa2052c0d7002a) (w 0x1ab43578bf90b6a 0x1c1440340c3807a 0x1f243fd880b101e 0x29400a88030ff2)) (q (w 0x39d423b40e3807a 0x694163870d0e9e 0x30cc4038463093a 0x1fe453e87c90ff6) (w 0x29406b80151006 0x49e0718527007a 0x362c2da84db0d69 0x36ac6ba89d50d5a)))) (q (q (q (w 0xd2452d877d0576 0x29406b8015007a 0x195c14b8834829b 0x21e42c181e282ab) (w 0x6ae43e884710ea 0x1eb20e7c1271009 0x69475685811d7e 0x5440180e30ff2)) (q (w 0x7843be819e83c7 0x7fe13e8ebf068e 0x7fc3e281e30f79 0x38c05280d7002a) (w 0x26c11541e39002 0x1c3437d86d91256 0x30cc17682c70e16 0x26429e409b834a))) (q (q (w 0x1c3436c892b0226 0x26c61982ed058e 0x35c0f18807034a 0x53407187f902ca) (w 0x5409380a50cf6 0x30ca04cc1cf08ce 0x1d4438782c705da 0x201c0d2836108ee)) (q (w 0x38c3fc80d70132 0x200c09380a50cf6 0x1fec3e48467002a 0xffc5504099807a) (w 0xadc6c5409b86c2 0x15f2071ce2118f2 0x1c343a7847706ba 0x3c4c710828b058a)))))) (q (q (q (q (q (w 0xeb42bd41138be6 0x14841458637058a 0x49e16f8e211b16 0xb143e4862d101d) (w 0xd7423b87510e1e 0x3a1478c85b70af2 0x49c2fc8573101a 0xb7c0e981e10226)) (q (w 0x44e01e8277068e 0x1c343e4892b0169 0x6840464127858e 0x1ab42db84f7024e) (w 0xb7c15d8d751b56 0x17e40c6819f02ca 0x14f423a8756811b 0xbb41258b9911ba))) (q (q (w 0x2b43e4880f100a 0x38c04683470146 0x44c0cf8155101a 0x5940c6867b14fa) (w 0x54052809901ca 0x23606b803d1006 0x23413e877d068d 0x19ec53e8113033e)) (q (w 0x35c00a8803031a 0x39404c803d014a 0x5472e8190811b 0x1ab2046c0a5011a) (w 0x28e32384751052 0x264046852715c1 0x19542988e24815b 0x29406b8d8b01c6)))) (q (q (q (w 0x2f5400a8527015a 0x23604685270132 0x1f8c0b580a31891 0x29f43e4880f100a) (w 0xb7c07288031cba 0x1ab427b8155101a 0xf452d867b0576 0x540468349014a)) (q (w 0x296c15d8a808133 0x2940468349007a 0x2b84141408d8132 0xd1c01e81d10382) (w 0x25141a48ef3030e 0x266046801501ae 0x25141a48ef30d69 0x28e046801501ae))) (q (q (w 0xd6c1d0848f0689 0x45431e84930caa 0x177c166842f1a82 0x1fe42fc85fb0b62) (w 0x308c2f540a58b9a 0x1e8a052c803014a 0x201c405880507d6 0x1aac31b857b015b)) (q (w 0x5941238803014a 0x77405180991de6 0xc84270828303b6 0x225401e89c10222) (w 0x62c0c38347002a 0x23406b89450692 0xd1c12380ac8133 0x2642052c34902ca))))) (q (q (q (q (w 0x202c402880107d6 0xd7405285ff1a82 0x200c4e081110132 0x62c0b2803d0ff2) (w 0xa0c0ee88950146 0xd1c00a8349030e 0x26606b808d128a 0x13dc3b083eb0a6d)) (q (w 0xb346a0811519f6 0x17e42da85fb0d5e 0x2640f380591c22 0x1fe4401828303ba) (w 0xd1c1238015007a 0xd240c3818b02ca 0x28c04680d7128a 0x388418f8c7c8133))) (q (q (w 0x9e42f88613033e 0x25141a380a30132 0x266046801501ae 0x23e46a085ff100d) (w 0x201420288d50452 0xf43fd87ad1016 0x79c12387f90d6a 0x378c10040a3864a)) (q (w 0x28c4db8155056e 0x3bcc04c83250646 0xd240b2818b030e 0x35c0468945068e) (w 0x34c78f4015802a 0x142421e82a3019e 0x474498408d8002 0x26628485270416)))) (q (q (q (w 0x218c3dc8c09110d 0x142478f40a3905a 0x2b62968bde814b 0x321202fc4ad00bd) (w 0x100425b40d3895a 0x44868c7e81af 0x2032071c00b0012 0x59401540e58ae2)) (q (w 0xae5ff8c990aba 0x15740b2841d08a9 0x32645ff802b097e 0x190c70a8c1e8057) (w 0x26e479241138172 0x1a243f0411d8c9e 0x47432141278fb2 0x15f41c78dde823b))) (q (q (w 0x1acc001831303a6 0x1fa20a6c67f0a4e 0x4e60d784710272 0x53409c8ded033d) (w 0x1acc33f86430222 0x2e414e858b0a5a 0x14bc000811d0c6e 0x163c089819e8223)) (q (w 0x162c08885910227 0x408e86370172 0x19f454181128223 0x18dc05c858b0222) (w 0x472088c001023a 0x3bb2088c1110ab2 0x7d41df41138d66 0x4e602086f4823b))))))))) (q (q (q (q (q (q (q (q (w 0x59442b8225077d 0x9ac5f0414d8a66 0x706359894882ab 0x370a0e7c2a91021) (w 0x35720e9cb7d0cb2 0xbfc21841e184c6 0x5de2ab817683c7 0x377400a85df01a5)) (q (w 0x1754069c3071796 0x203413e868f0ffa 0x14b45ea41f59a82 0x236463f8649002a) (w 0x12a417688dd100e 0x203c3e48b9906de 0x1fec40688011016 0x6340c38805007a))) (q (q (w 0x350413e81f502ca 0x7fe149880c83eb 0x2032100c6531019 0x155c406420b8cae) (w 0x8a6486880c844b 0x203211bc6371019 0x18d4406423f8c76 0x92e31382a48487)) (q (w 0x2032136c6551019 0x189c22642798882 0xa4e225880c8507 0x203214bc6391019) (w 0xa84406429d8ca2 0xa964b5880c8543 0x156a154ca331019 0x189c50542bf8c4e)))) (q (q (q (w 0xd1652f880c862f 0x20321b3cb0b1019 0x2e0c4064383963e 0xeb658d880c871f) (w 0x20321f5cc251019 0x309c40644059802 0x10c662e880c885f 0x2032220cb9d1019)) (q (w 0x363c406444b9902 0x11565f6880c889b 0x2032231cd091019 0x3384406446788f6) (w 0x11d666b880c88d3 0x203223dc6271aa9 0x2ca44064493930a 0x12fe3a6880c896f))) (q (q (w 0x198a270ce391019 0x39a4406450f8c4e 0x14c63138d568a43 0x203229bcc2b1019) (w 0x3ac440645479a06 0x155e60f880c8a93 0x20322adcecb1019 0x3b0440645639d8a)) (q (w 0x15ce314880c8ae3 0x20322bbc62717f5 0x3cbc40645799d86 0x169e5b3880c8b0f) (w 0x2032140c2811019 0x189c63840198032 0x172e6e1880c8b93 0x20322f1c7e51019))))) (q (q (q (q (w 0x189c65345e592e2 0x184e499880c8bd3 0x203230bcc1d1019 0x11fc406461f8f42) (w 0x18a6509880c88ff 0x2032316cd451019 0x189c4e0463594ca 0x150e2a1880c8c6f)) (q (w 0x203231cc9971019 0x1e3c406463b9dee 0x18fe465880c8c7b 0x20321f9c3f31019) (w 0x189c01d457f8afe 0x1be037880c8077 0x2032320c9b91019 0x5444064649968a))) (q (q (w 0x1936313887a82a3 0xe02148c6270521 0x283c40643818c4e 0xbee17d880c8c9f) (w 0x203229fc53f1019 0x13e440645898b12 0x117622e880c89f3 0x20320b7c16f1019)) (q (w 0xe7440641c98392 0x1126224880c873b 0x20321c5c38b1019 0x2664406462f8c5e) (w 0x194e667880c8ca3 0x2032021c0431019 0x316440646558f8e 0x196653a880c8caf)))) (q (q (q (w 0x3bea030c0611019 0x124406465b8c4e 0x53e0a7880c8093 0x20322d7c5af1019) (w 0xcb440641b18362 0x10ce219880c865b 0x30a265c4cb1019 0x322c40640c38c4e)) (q (w 0x1986582880c8cbf 0x2032060c0c11019 0x74c40641118222 0x5de0bb880c83a7) (w 0x1ed20fac62703e9 0x17047904627939e 0x199e293854c8cc7 0xc92335c9051079))) (q (q (w 0x35f223ac47512ee 0x238c307466d995a 0x642337c80b100a 0xc1e79683070e66) (w 0xd3a342c355159d 0x60c784434f928a 0x1ade1d5847e8d63 0x14ac0c283411679)) (q (w 0x149c4778922830b 0x1aee1d58e568683 0x1622369c225020d 0x17d453845898302) (w 0x15e42b1861c8dab 0x1bb41ff86268db3 0x189e24b87651626 0x189c424896d1191)))))) (q (q (q (q (q (w 0x28a30ec61d0b02 0x21f43e2886307fe 0x288c2ac81090c3a 0x36245bd824716f2) (w 0x189e11280128c3b 0x8c43b640a38146 0xe22118c16d0eca 0x1c6c604892b0c4e)) (q (w 0x1eec42c821f00ee 0x28c118884912da 0xfd420588a30732 0x8dc36c88030c3a) (w 0x5b43fc86ab0c8e 0x98c4eb8219062a 0x2dec123827504e6 0x6640ce82c11b12))) (q (q (w 0x145427b85e7075a 0x1d92051c9630a12 0x191c40788051406 0x9d4139816d0d56) (w 0x142428a84f70bce 0xffc1288c08843f 0x8c643187c50f72 0xa2c4d48f4f0591)) (q (w 0x1d3c0cb80130fbe 0x16643ba87730e1e 0x18942c0839b073e 0xc544298231084a) (w 0x8c643183610582 0x32341188015111d 0x67443e881b110e 0x303c16088030332)))) (q (q (q (w 0x2dec2f985f70bea 0x191c2b542318bce 0x270c0b286ab05be 0x9ce40185e7115e) (w 0x16ac2c0837d07bd 0x1cec3b88f710ace 0x4c14582c30e16 0x2164423887506c2)) (q (w 0xc56160896d10ee 0x24ac31283f50a69 0x243c3c9870d0b02 0x16b4426437d85d2) (w 0x3dc41758079045a 0x1c3c45582e30592 0x1d843ab87650d92 0x337435582f30c8e))) (q (q (w 0x81c009828b06fa 0x125c607851509ee 0x2dec2fb87f9034a 0xb8e1b089630bce) (w 0xbae3b2864717f9 0xbaa1bec6ed11a2 0x1fbc42582e902e2 0x1fe418a837d05c6)) (q (w 0x17dc2f9823104e6 0x87c5bd8c0f0bea 0x179c1d682c11006 0x258c284851509ee) (w 0x27945068c6e82e3 0x51c3ff800d0cca 0x9d44eb832502da 0x18941458547048e))))) (q (q (q (q (w 0x13fc07480cb1896 0x32b473985790ac6 0x258c05181710a5a 0x179c0cc819d0582) (w 0x1abc28885090a2a 0x28e2f384bd0bce 0x2e20b6c4251841 0x28c15f8c5f0a82)) (q (w 0x240118e9482e3 0x228c13184a7037e 0x5c45968dd71e62 0x5b40cc819d0582) (w 0x14242f389630b2a 0x38bc05185e90a2a 0x1212051c0a30a1e 0x2de43bc416d8a5a))) (q (q (w 0xb1400882c282e3 0x6fe14c8e588023 0x9f4402834f10ad 0x1fec051816519b6) (w 0x87e28a8bff007a 0x1424118c8571009 0x142466d42738a2a 0x9cc293894084eb)) (q (w 0x315c5ff427d84ea 0x9d4139816504fa 0xa6605282ce84eb 0x3c2c07380c719dd) (w 0x2eca063c46b057a 0x1d241fe8a4308a6 0x187c0658570857b 0xb8e23182cf89fe)))) (q (q (q (w 0x17641d6817106b5 0xc5a0b8c2250ea6 0x31412542eb8cf2 0x316191815d056a) (w 0x2c02018c0310259 0x9a413186cd18e6 0xc56174833e84c7 0x182a0f5c20d03d5)) (q (w 0x149c368431787ea 0x157420a8166869f 0xe264e586f486fb 0xee21cfc95f0ce5) (w 0x43a205c081081a 0x1096297810f8a16 0xee426e83a71669 0x317c13c44638a5e))) (q (q (w 0x27cc231840f08d7 0x42c00e80250126 0x1032049c027019a 0xc942d1446388d6) (w 0x317c00082970d5a 0xee410a84e909ba 0x118c30189f3000e 0x7401289f3002e)) (q (w 0x9c71980cd0216 0x1bec113866e88c7 0xa2c164870b136a 0x201c6e081a50002) (w 0x1fe423187fb1012 0x38cc30185ff0bea 0x9407489f30126 0x9c066810b003a))))))) (q (q (q (q (q (q (w 0x32b2049c359003b 0x76049801d18be 0x222442a8d3d0fc1 0x3b5c4264093905e) (w 0x3d8c34481270516 0x24a066c0010bb6 0xa8a054c0cd0152 0x49e00085a3087a)) (q (w 0x562028c0510649 0x504469806702fa 0x1c081810b0232 0x76c1a64067807a) (w 0x76e11e87f88233 0x1c081811f1545 0x295c4a2411f807a 0x40c0be811f026e))) (q (q (w 0x19e033803d000e 0x40c03381171545 0x19e0a0803d000e 0x3bc2014117914e) (w 0x47e297897e81df 0x238a071c0e31bc9 0x14f429c881100fa 0x320a09bc49704ba)) (q (w 0x9760c882279dda 0xafc6c0856d0241 0x41c398865319ca 0x26d42e78809120e) (w 0x34c4088ac90eb6 0x67c123880b11c6 0x391c1a38981030e 0x88418789a3044e)))) (q (q (q (w 0x41e40287fd0c06 0x14ec32184f71efd 0x684161870d1256 0x369c5cc828b047a) (w 0x3adc30186370642 0x2adc6a88d4f03da 0xd1c724830705be 0xf43fd826b18d2)) (q (w 0x476723811d100a 0x2adc0c881ed1971 0x48608e83470696 0x1a240cf80d31021) (w 0x17f4404812104be 0x2022090ce470bee 0x34c4088689066a 0x97455b819f1302))) (q (q (w 0x48408e8e471dda 0x1604343863e823b 0x34c40885011326 0x67c12381651016) (w 0x391c1a383491302 0x41c4d187e31002 0x1ff408e830f16b2 0x14b455d4107900a)) (q (w 0xbdc7358260823b 0x741b84121833a 0x8f625682279656 0x185212ec5b71f11) (w 0x17cc2c68ce31c56 0xd0c1238b148547 0x2f5c02142e985d2 0x393c2254043844a))))) (q (q (q (q (w 0xbde65683af140a 0x15cc6b8818f033d 0x89430086d303f2 0x14245d28a6a831f) (w 0x132a183c3570a4e 0x228c49e40438086 0x18ac5894227844e 0xd5e1fe858307da)) (q (w 0x10b2090c121038d 0x24fc1a0854f1d92 0x147c2938a6706be 0xd0620f8620838f) (w 0x67a1b8c52902d1 0x10441ad89631c6a 0x17bc5708f31023a 0x6e401381e10bb2))) (q (q (w 0x17ec4e8411d98be 0x175c774877a83c3 0x100e26e8e7287db 0x12b45b08bbb0915) (w 0x167463e86a90b92 0x1ad420185bf0b66 0xeac74585d50a5a 0x7d40cf440398be)) (q (w 0x2ae4059819304ee 0x7d603980751a82 0x345a881bb057d 0x10ec50241bb91ee) (w 0x11ec0fa427786b6 0xbc1d08a3f095a 0x161468e866506da 0x78458382771a82)))) (q (q (q (w 0x1d450481bb0ff2 0x3a2c20183e918be 0x2824006852d0baa 0xbe2968e8b0806) (w 0xca20ddc8bf0469 0x51450480cb0b7e 0x317c7458e31001a 0xb2211ac02f0a5a)) (q (w 0x1c3c40381a516ca 0x7d41fa853b0ec2 0x13dc2848275100a 0x7cc2df83e909e2) (w 0x3ec00b80e9064a 0x27cc1f787f90ff6 0x8d40808075004a 0x14b458385f9005e))) (q (q (w 0x367a13bc5d518be 0x142426f81f51146 0x7cc2da86af0653 0x3ec00b81010012) (w 0x1fe403a802513e6 0x2c1c017823507de 0x50c2ea8c5f0a5a 0x50c19443a184ee)) (q (w 0x1ebc34181ba8653 0x10a40578397072a 0x1d440281f50326 0x32643ff80731a82) (w 0x152c21d841c8377 0x30c0dd84ab02da 0x50c1d082910652 0x17c42fc8b0704ee)))))) (q (q (q (q (q (w 0x40400485d50a5a 0x1fe46a080fb002e 0x8d401289f307de 0x38c403a8c5f005e) (w 0x3a2a00bc68f0ffa 0x5e62f80171de2 0x30dc64c816902e5 0xbe21f80dc804b)) (q (w 0x6f2061c0b50f91 0x1acc6cb40dd8332 0x5b6359897a82d3 0x29f20b9c1730ffd) (w 0x15f20ddc0e905b6 0x1acc18081b3182e 0xa9452741b38b22 0x664359816903f2))) (q (q (w 0x32b405582fa837b 0x16c50285a28157 0x33c1bb800d028e 0x32b42b88a85091a) (w 0x16e57f852d0002 0x33e0e9820b0b95 0x3d042738cbf0171 0xc08886b301ba)) (q (w 0x6f40cf41d38a66 0x19840e981110172 0x6f624785330006 0x3d940f78d730255) (w 0x341498de119de 0x8940448095011e 0x26a095c52f0d66 0x1eb457f8807086e)))) (q (q (q (w 0x125c7458de50ffa 0x203c74f852719b6 0x3a7c5b9852d1006 0x17740cf41d386a6) (w 0x7d636682630612 0x14f20e9c0b903a5 0x61c0aa42358932 0x98e07b8e7282ab)) (q (w 0x43a077c1a501dd 0x14ac269410f82fe 0x1074207842c82ff 0x15445308e7f053a) (w 0x62c263830f1e76 0xa4607b848884ef 0xf62152c1430c69 0xa2c16242db87a2))) (q (q (w 0xbae15d82ea8653 0xc421d0c52714cd 0x14b432c43118a5e 0x19e005806687b3) (w 0x1a721f7c5271261 0x149c33144038bfa 0x10a62968a088823 0x3c720cdc19b0671)) (q (w 0x17f406e43398a56 0x226300808881bb 0x19b2030c52d00c1 0x17f4144442d8a5a) (w 0xe60cc80388513 0x190a1d2c6890749 0x28c4524443f8fb6 0x7a40da880e8897))))) (q (q (q (q (w 0x204457187e2836b 0x142432144638ffe 0xec429784f108d7 0x16141dc44858fb6) (w 0x13d422d801d144a 0x1eaa253c52f09e2 0x132e53e81ab0946 0xe4c269c63915ca)) (q (w 0x13d422d8d331a62 0xe0440184f10a2a 0xe641cb84d289d3 0xe0427483b9072a) (w 0x258c0ca84a71006 0x17fc00e845b0a2a 0x10fc68984f509e2 0xec400580070a5e))) (q (q (w 0x1bd408f87f9004e 0x17d46894395890a 0x317a1cac3b1072a 0x228c1dc443f8fb6) (w 0xe4433e44859a66 0xfd41f283b9149a 0x25921f2c53b05e6 0xd7469884730cfa)) (q (w 0x272440344a79006 0x19f4269c80b0f5a 0x129c1dc8c29072e 0x1d5c3ad8749136a) (w 0x2014009829707ca 0x10fc6568803090a 0x1f6c08f87f9000e 0x13c427b84350bea)))) (q (q (q (w 0x14bc27a8d130bfe 0x1442d143978762 0xe5c1df8cdb0a2a 0x14bc27883950fb6) (w 0x14bc278846b0762 0x13c2028c7db0762 0x278a1cac3b10a5e 0x13c424286e31c4e)) (q (w 0xdfc1c98355081a 0x344c2ff82a9000e 0x14bc27a82790816 0xe5e1d88051087e) (w 0x29f412380cd0125 0x18c0c0817b0166 0x29f4054409382ca 0x24c29284c516da))) (q (q (w 0x5e43fc839702ca 0x1214013811f0fb6 0xe4c1aa840d09e2 0x17fc154800706fe) (w 0x13d413c840b1a26 0xec4028843f0a5e 0x16844e38d8a8127 0x64c00982971352)) (q (w 0x61c26540139006 0x13d413c84e90026 0x1424154837f1006 0x8c2009c4f10a2a) (w 0x18e4009816515ca 0xe4c04985090a2a 0x1214205837f1a62 0x13c42ff801d04f2)))))))) (q (q (q (q (q (q (w 0x10fc1548d1309ea 0x14bc3ed805102f2 0x9c1d8800b000e 0xea2009c11f0ff2) (w 0x336c2688055064a 0x594009804d0102 0x61422f8ccc80a3 0x5cc276815b0122)) (q (w 0xec429784250a16 0x594009804d0102 0x141c20a404d80a2 0x15740b384091272) (w 0x2042978051009a 0x141c1be404d8026 0x246297850b1272 0x24427689510a9d))) (q (q (w 0x14bc0b2804d00a2 0x13600980810762 0x142449c81090c85 0x17941934051872a) (w 0x142402a86430752 0xf9c00585050506 0x14bc1d8801300a2 0x2d742f64091872a)) (q (w 0x1441f383910122 0x142428389391492 0x14bc27a8013072a 0x7422540518762) (w 0x14bc1ca805109ea 0x1ecc62f40518762 0xaa42788227057e 0x2012048c52f0762)))) (q (q (q (w 0x2b9453e84a30f56 0x34c469983930c72 0x200c028804d19ce 0xe0401380070216) (w 0x13d422d80910016 0xec4278851512c6 0x69414f40938a5e 0x1fec40587ad100e)) (q (w 0xecc1f988050153 0x145400a81950126 0x20403a811f0ff2 0x9c028804d0026) (w 0x13dc048800b0702 0x14bc27a84f108b6 0x24e3218de50762 0x15a43b9874f094d))) (q (q (w 0x2a40d283b306ba 0x1fe43fd8805100e 0x154c12183d70b26 0x17ec3d985c70b4e) (w 0x10d427b845b0126 0x24427a84f10702 0x20402a804d00a2 0x1c297801300ea)) (q (w 0x47c01383b10016 0x11fc28683a88027 0x171c65d82bf003e 0xec429785fb0f66) (w 0x4c0a3805300b2 0x7e00981471bca 0x13600981471d15 0x16402685a71bc9))))) (q (q (q (q (w 0xec4009801f028e 0x14bc169800c8027 0x317c088401f8026 0x14665684ee809b) (w 0xf3a029c1c905c5 0x54416b4055805a 0x7a02cc6c30a42 0x21c006401f8096)) (q (w 0x2461378d208103 0xa8a049c06902c5 0x7ec7ba40a984d2 0x47e35986de819b) (w 0xd2c1358b5915a5 0xb415c417982ca 0x50c062418181f6 0x1a1c40882731d16))) (q (q (w 0x31601e885702ca 0x59428a8c890a05 0x16220c9c0c510ae 0x64c0cac3a90286) (w 0x31442b8533077e 0xacc72c40c5829a 0x314402414d8576 0xb1a0c9c371018b)) (q (w 0x2a520e4c8f90e12 0x14b42588a3f1492 0x15345b68a4883f7 0x8c429681fb044f) (w 0x59a0c9c1650326 0x7ee0c983bf0a16 0x17543218ea90bc5 0x15142ea847e84d7)))) (q (q (q (w 0x15342a78a3f0792 0x14b40c983bf03f6 0x19c006419382ca 0x12d4285854c80cf) (w 0x9f42ea41fb8a5a 0x7ec29684b50a9a 0x1532139c1650326 0x14b425a85510866)) (q (w 0x5940c9827304fb 0x36c049819e84e7 0x5941858f5c8127 0x9c41a6429f8326) (w 0x67a138c29f02ca 0xa7c1388165157e 0x9c418286ce84e3 0x9cc40242718326))) (q (q (w 0x19e07b8066853f 0x64c13982710709 0x2514018819e8547 0x19c0c9403181f6) (w 0x19e139827119b6 0xc601882190695 0x46618581190259 0x1b415685d3090d)) (q (w 0x340688119033e 0x58c027803100ce 0x64c0b2852d02ba 0xa8c139827119b6) (w 0x13e49a8cda8063 0x1b625c80fb1ad1 0x28e41a589f51289 0x144c0368067009e)))))) (q (q (q (q (w 0x336c0c98165178a 0xc6018827304e2 0xa8c4db81650695 0x122c00d803e809f) (w 0x2fac08b852d026a 0x36c0b284bb061e 0x9c466d81930062 0x3ec033401b84e6)) (q (w 0x2a8c66d403f8326 0x19e0c9827304e2 0x17543218bc50d6d 0x1b666d835b0d2a) (w 0xf8c3d4877f09a5 0xdac1668d411002 0x122c1ae806d06ca 0xfc00d80e10a5a))) (q (q (w 0x5d43fc804f024a 0xc4033830b033e 0x9c466d82a30326 0x6e139880504e6) (w 0xd2c185860711c9 0x5e402781650692 0x6c4088cdb053e 0x6e0c9827304e2)) (q (w 0xc605b83d5015d 0x12d401fc37102e5 0x13e00d802b096e 0x30dc37a805511a5) (w 0x6c0b2847f009e 0x30da027c5af096e 0x13c71b8bc50972 0x13e00d802b096e)))) (q (q (w 0x30dc5ff86651789 0x154202ac01b0a5a 0x5942968055146a 0x594296854e80ab) (w 0x3a2c027406780aa 0x6c0338bff0286 0x594469806b02be 0x30dc37a8bff00aa)) (q (w 0x274a027c01b00ce 0x1a41ad819f06da 0x2bc4058405580d6 0x4bc09a80e100aa) (w 0x3ec016804f0302 0x19c61b8bff0dea 0x13e00d81650a5a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,123160269013145),(2,2877773149089082458118),(7,74962256289212361784475745),(8,767611684168065468537604784168),(9,1695883),(10,139102583791803),(11,14429347855),(12,1139542662825025650),(13,14429986849),(14,14161666199),(15,129207381917903),(16,1945599024791339022),(18,8191322748210242920481),(19,1695927),(20,8486434621845811880075),(21,12886179873),(23,64987621918987124745617555),(24,7563957791725995540616),(25,65289410679054060817121415),(28,524949448326762066995364200593),(29,9187428918740993122419),(30,1581239),(31,8302003212652836487201),(32,102816082436129),(33,8892389116448593330290),(34,1121515067961442473),(36,623996741539576004203577925746),(37,129206576603271),(38,16712024287),(39,118211459735585),(40,999920077984972914),(41,1017931725500735602),(44,102816686727282),(45,127008022642802),(47,626472924366146531271154008233),(48,8265109733854554488946),(50,12618608887587232473170),(55,999901933895303246),(62,139104396075101),(64,8670762444394972979334),(67,1058442681200550027),(68,9150666051479267565703),(69,299615645498780756036223762457),(70,1139539363686203574),(72,9335137998015416361105),(73,544748025146276650297196699793),(74,129207784300683),(76,139104395993248),(77,255044967790932804960025493521),(78,8781492448984833335438),(79,1499200),(80,65288783350142316842197135),(81,139104395567159),(82,139103322128538),(83,435807790716356108556700885127),(84,1085496718316134569),(85,1058469622255902834),(86,16175161559),(90,12987624843750588809241),(92,2039994),(93,6957173539756478022558477596229657),(95,6937411062853300203674309803769935),(96,824258247879999602),(97,12987624843754615832608),(98,123158255566881),(99,1103506163989913714),(100,8707867618769321599057),(102,1071986469458272395),(103,9150643533480057020530),(105,9335174029558597247157),(106,279803768576604373966018437152),(107,34155954825249060334985233),(108,3579060206902842753046),(110,8671005642625155195053),(113,1917075),(114,8486470661086043594866),(119,93696215596118192817561625),(126,34155991682703462462791694),(127,69521425950597086451187859),(131,1121519465471008826),(132,129206576603334),(134,108208011521560239842902054),(135,1013431975841865881),(136,136904902959218),(137,1004408832326492333),(138,4868347825001918953402195382108247),(141,1139531664017686696),(142,9335137995813104771187),(143,9187564038827059519633),(144,1121499123834781831),(145,9150621010532305518689),(147,1053963271567491218),(148,2064615),(149,5030631863957386550191323171913842),(152,6899802945829683224716),(155,871580817362017355108412817437),(156,1008911882198048801),(164,129207784562858),(165,571996610354788220889556443309),(166,115461137539186),(167,71032251147682251260616818),(168,842273745766760562),(169,7140032177226189398194071995605024),(170,1121502421832638609),(171,12618117929805699014681),(179,85772108693537),(180,8670974120177146650793),(182,8670974120176542671014),(183,1058464120469282930),(184,9335137999664885588082),(185,105563317993505),(187,1121525515335147634),(191,1013430876330262673),(192,65289927174381174294454407),(194,1121520016166494365),(199,8855495628299160641650),(202,1135013219506724978),(203,12618009843414642122777),(205,70730536273670254154342569),(209,69521425955105635693109454),(211,76170997641370311213834382),(212,123707608793245),(213,5030631862445970836595770831593519),(216,71032915262005098922950770),(217,75264155671193098412023977),(218,614085966415816465603772252192),(219,8191178623677325320289),(221,963871486468358167),(222,616563661026814814204241649753),(223,1098993769947226226),(224,8523400165387843002538),(225,1139532765609566362),(227,1139534411521564825),(228,255032575083620988169172074518),(229,100617193595030),(230,113259563843727),(231,138554573144173),(233,122608030023824),(235,8265145753853265944609),(237,792727004046802990),(239,102816284008587),(240,71032583225115923950190727),(241,8892335046861966876825),(242,8265132242503352811553),(244,136352328237113),(245,10994750418568285085706),(248,8191286724913870004366),(250,616566986015761323223952982169),(253,1013428124397052057),(255,100617462112370),(256,136905640812658),(261,139104664068210),(263,13873068499916429254712),(266,579418808948415062281202778248),(267,299615645461932312132623532057),(271,1139543211910078497),(273,117657945514073),(274,129208120270962),(275,8302034751046783598737),(276,842271545871089778),(279,41210936217157393979016444960349552672),(280,123155772538913),(281,8523400165938068603033),(282,12986944724889504055321),(283,134705409581170),(284,131951059542065),(285,626464155263030187089012916256),(286,1121523315238363340),(287,124808731189362),(289,134705409843314),(293,819754100241612915),(295,1004398935513636999),(299,64986551913254707258335368),(300,11806208971389213605905),(302,71637525822335543976222889),(304,1121499123901980838),(305,67103537417881881115041939),(309,9298172441277098426493),(310,139104664330354),(314,139103053250593),(315,75264487721598021612544114),(316,14295916658),(317,75264524574524632911257745),(318,1013428124397019250),(320,9003029023752843591794),(321,963886882650996851),(322,13577884581332616077360),(323,1098993769745629283),(324,594282250333222840224126910603),(327,9187564045424129376431),(328,8191327264458147045523),(329,14161174642),(331,134704335839346),(332,9335052415875916447777),(334,136905641074802),(336,102816350888050),(338,842273747042017394),(339,1139547610694230130),(340,118211057238130),(341,75264635291046463315312792),(342,64987289796530653948436616),(343,1121502421430018193),(348,7969808679346279465096),(350,8376924878735887951176224853385295),(351,15436898419),(357,1917111),(358,1080987069696835665),(359,124259243548786),(360,75263934305763911932313745),(364,279794095989347741577211330592),(365,8154384206473894936712),(366,16980582613),(369,1017931725769457778),(372,792358098593123057195991621664),(373,134704738541683),(377,12987052816778924843040),(379,9335110969269685969010),(380,15237537589268316872726),(381,1058466873208397938),(382,9187491980680044454033),(385,1121496924475826326),(387,1139543212648308937),(390,826975986208326555370187718726),(392,129206509445262),(394,11806461178467179749408),(395,1657439569421631592),(404,1396214294534086678),(406,121510330515570),(407,41210936217151951820151936521968410656),(408,1842040971433844776),(410,129205167055005),(412,1013430876934668495),(413,7627097171416228316218063256559649),(414,11806425149670160793647),(416,8892402629995918655633),(418,842273746773524594),(423,123709018054801),(425,1826894),(427,2454456322406842629050850762940448),(428,15772344527),(431,139103321661585),(433,1139539913442230472),(435,1121511768218574962),(439,299615645461932311582196629529),(440,123709487816849),(444,626464155262989642046305091622),(445,72846304045474638944657577),(449,1139540463198052466),(451,8781708649256550039720),(452,67707483715237151939543073),(453,139102516387954),(454,9335174026812435374233),(455,1139534964968824946),(462,626464158805286995980201558130),(463,1544801199621603384),(464,123709823721632),(466,2535581004225035443403865492676622),(468,2064570),(470,139104060350578),(474,15975389310328519385120),(475,105565331071033),(476,936862535504150670),(477,911198830801286066893874798640),(478,13245271208861257801798),(479,123155504037921),(480,26297162157928486757777430),(481,100949475365906288218857486),(482,61147003124512628533347499552801423432),(483,139102986543307),(485,122059885224090),(486,132506251952281),(492,118761685434482),(493,102815948316811),(500,1139532765072941213),(501,1139547609486778482),(502,307045703770685282121968705580),(503,1139543211977146528),(508,16175055055),(509,123323420671523352985853984),(513,1058442131310518414),(514,1121515066753458290),(515,136349642924089),(519,123709286916303),(520,15100747921),(521,74055451198996002899206298),(524,76473708774696121416556696),(525,9150553435097082110009),(526,123709286916241),(527,132505379938449),(528,139104932995265),(529,9187491972433707212945),(532,118211057508499),(533,55315034689386229911437448),(534,8634044613675988369522),(535,69520134538887693346340978),(536,999910180501217394),(539,18943588268311194510422012578471608343),(542,139102986346675),(544,9335043409226081976434),(545,842273747645841542),(546,9335065933273478987933),(548,69520134538887693346193522),(550,16980287602),(551,1085473625149341856),(554,999920074092601458),(555,626464155262989654142744985622),(558,608052477799702617),(560,76473708761182572614697112),(561,96723363592960381536296992),(562,126447528566823),(563,9187577556224219463794),(564,1121520564580032626),(566,73752592536779443454320793),(567,1121530462734835865),(568,1121523314097250473),(570,842269347921576050),(572,299615645461887276137289482254),(573,1139547060938580083),(574,7626800098753644282063944331755574),(575,120960709116018),(577,132504104444049),(585,1139547610090455154),(589,2064443),(592,1837521980254421017),(597,1139539913442271447),(598,136903762043084),(601,9187491977930661314694),(603,118761685311602),(606,139104932954226),(607,134155586953330),(609,139104932995244),(615,9335174026812032729202),(624,69520134538887693547716722),(636,1139547609419292786),(637,1916979),(639,124259243802738),(641,1116998822540869784),(651,76473413586241501108174992),(652,9187491980133442781341),(653,1085491220020134100),(654,9187491980683265704093),(656,842274297670066290),(664,1139547061005746291),(667,1121511768487010418),(671,76473450479738444485828722),(673,1139547610090717298),(676,118208976740466),(683,1139547610761724018),(685,1058448729051603058),(686,105563586428961),(688,13577312604387052888081),(689,118211527385202),(690,130568453148416927244681254),(695,139102986379445),(696,118207835979890),(697,1139534963089514610),(698,6899906538517992513686),(699,1062978718233084019),(703,1085498914386649202),(706,999917328803635350),(707,9335174026812368273522),(709,15705006261),(713,129207180583116),(715,113809051148334),(716,108202698242195238399959087),(719,8486470650642897944723),(721,16913350842),(727,118207097659506),(734,71939720181063231424790694),(736,1013431976781357201),(744,136902150979737),(746,2064499),(753,71032878418061497892143218),(772,139103322112160),(774,13577312604388730609711),(777,69520134534379144305754226),(779,124257096065138),(780,1053964373361049739),(781,1040432681274704047),(788,1139547610694393970),(790,76473745650164368942637170),(791,76473745564587181741637746),(793,299615645461932311582263738393),(795,842273197957398643),(796,1139547610493419634),(797,1017936123883069554),(798,8634089657371460771954),(800,1099002568859426930),(801,2064618),(802,4827795385799323491411717003796494),(804,102816619380850),(806,1058460825155879027),(807,9335174016363585175666),(808,102816485163122),(809,102816485294194),(810,1013428123927109746),(811,1058448729051324530),(813,950359589014364275),(815,139104060088434),(816,1121515066619011186),(818,999917328266371207),(819,123709823844512),(821,8855301948774091194429),(826,5030631862748276263157399928823974),(827,8634076138875594662035),(829,1117015867252736089),(834,1117015867454496920),(838,1058470169796796589),(841,1801508028320399418),(843,309521583996816496009782427728),(848,37783396393906147640672288),(849,888878731603387024313852297264),(850,1139540463063621810),(856,1013431976445845649),(860,162181455118376),(861,8670969634720803414173),(862,222652312666118),(863,224851335921670),(864,224853617901608),(865,102816619585650),(866,34155991687204313848217632),(867,2810167),(868,3547439),(869,1072111387911702669827462397966),(874,16174997711),(875,614086269754220192650973413528),(884,1783493629810917434),(886,9150512907648506642489),(888,164380478373928),(890,123158188392481),(898,36574175471421784959868953),(899,3383607),(903,3547447),(904,136355885244595),(910,3547457),(913,3252579),(915,3285347),(918,2908499),(920,1103511113872875695),(925,3481935),(926,3514703),(932,3383639),(933,1116992773347090489),(935,3514711),(937,132506923581645),(946,36574286124867380379582496),(948,195164521971718),(951,3449191),(952,3481959),(955,71937838586145565328941198),(961,279807093454708262015361998880),(966,1080969473349263407),(969,36573843430029008950460454),(971,1139543212648317083),(974,1053964372421337235),(975,1445717610041311280),(977,614085964644618292200747696160),(979,15237447501882203758617),(980,3383631),(981,549706433878633453079281008662),(991,9335174018564420599962),(997,2064491),(1001,15503966383),(1005,129206509060238),(1016,8486502173637977514081),(1033,12323339334091253866566),(1034,1139544861915750605),(1041,13872496542763753201720),(1057,1085473623807041681),(1093,113643491624268673533354039),(1096,34154552733070276633559054),(1101,34155991763778153507848224),(1105,14832836817),(1109,3383655),(1110,2941249),(1113,3088695),(1116,8670969627573977489550),(1119,136349643186265),(1121,3449209),(1126,9150593986187708997784),(1129,119311441690777),(1130,3383599),(1131,13577312604388730871887),(1134,36574286124865180886564896),(1138,16980476061),(1139,136349643120727),(1140,119311240405195),(1148,11142297321521979711530),(1149,76473450479738993033724076),(1152,3023151),(1153,11806425149669892284448),(1155,129204092354606),(1159,11437526296992653131814),(1161,36574175493949131160223792),(1165,1139543212648366288),(1173,3514721),(1174,2892097),(1175,1445708812874547232),(1181,1139534415280070816),(1187,139102114128026),(1189,29319845722916825407553568),(1190,129206240559238),(1194,36574286156372784414244886),(1197,19647073926779507122053142),(1198,3449175),(1201,16980353224),(1203,136354474958935),(1211,842269349062525062),(1214,1139539912099848367),(1220,616567892525618061064776859854),(1221,19647258394225192422604814),(1222,15503990991),(1234,16912933043),(1235,13208413754460270542886),(1238,74962293218737005958398120),(1240,129205167022126),(1241,1085498366912831664),(1242,3481969),(1247,139104396075165),(1250,76171219038350535755694252),(1251,1116998273120780461),(1254,113809252556943),(1258,102816753819802),(1259,98967926169768),(1262,1013429227600077003),(1263,36573843362457421347078166),(1264,71939720181062681064751242),(1268,1139543212648243404),(1270,13872496542762075086873),(1271,13208332681418425950255),(1272,1071985919098314891),(1273,129206509420686),(1276,96718529974000387191210001),(1279,1139543212648317098),(1280,1139544862318485724),(1282,1139532765609935048),(1283,34156139369243293977493518),(1286,1445686270402904086),(1291,69520872399639044158505094),(1293,131954280636463),(1294,42041784819369028507202486142413168672),(1295,8781686130709462900941),(1296,16980344941),(1300,1589895470011703334),(1303,1139540460647669941),(1307,999917328870465671),(1310,134704738697353),(1312,968389382498336903),(1313,1022572930636008767783925579855),(1314,136904298930380),(1321,16040714286),(1329,74961702850856956909060248),(1331,1013431976714641568),(1333,8892344075504718643412),(1337,101716906573991),(1339,1139539913240846490),(1342,117659959230487),(1343,12986944727638752886809),(1344,16980541665),(1346,999917328870744214),(1347,36572404367797585294180384),(1351,1135043461982658740),(1353,869291496448434329),(1356,8634076146573720010956),(1357,11806479192865420607517),(1360,29319698144468883111936022),(1370,9187564045424129376432),(1373,15772401839),(1378,8302034751047253360797),(1379,100616656593031),(1382,29319661219450040407744537),(1385,85771571437601),(1386,999917878962176135),(1388,8781618568468245332103),(1392,16175128798),(1395,139104060432587),(1399,1116998272919207993),(1400,999917878961627271),(1401,65288783476248604570755222),(1407,15772475506),(1409,1139547610761887858),(1411,16980467917),(1412,1080992019110232231),(1415,1058467972988420301),(1416,64986847178257875573334160),(1418,139104396075184),(1419,1058467972317143179),(1420,74962293209729256948105416),(1422,36573843362462369485094944),(1424,1121528811319795872),(1426,1121502421631434912),(1427,100949475365906288218857546),(1431,96718234826095207838384153),(1433,72844864978737964850053272),(1435,1013431975707648145),(1436,299615645461891771489036132384),(1437,4888650045273050160963861810184224),(1441,16040943662),(1443,34156139369251542462447686),(1445,139103120826522),(1446,7121253956603625078937),(1447,4464548965583463874585),(1448,1058470170803527855),(1449,968389930576674995),(1450,15201256648396795215928),(1452,106114617417881),(1453,15772401871),(1454,15772426447),(1455,1008928925030785177),(1461,29319845722916825407553565),(1464,132503232192657),(1468,1085498367919333575),(1475,123624987840968476690931730),(1477,130305953980587),(1480,100957481266335730660638790),(1481,299610809352780439751368302624),(1483,1058466872805515403),(1484,131955220553809),(1487,12550815901),(1489,76473450479736795956920521),(1493,118207768879242),(1497,12618036865563303231567),(1500,129205167038618),(1506,14832697501),(1508,8191327264457543311495),(1509,1139547611030438069),(1511,9335137998013805895825),(1513,8781708649256550097035),(1514,15772475614),(1517,8781492448984833540251),(1518,136903761952921),(1519,16175161566),(1521,76473708761182573151494313),(1523,136901614207129),(1527,1139547610493149365),(1528,139103993299117),(1529,139104932823221),(1535,123158188490785),(1537,1085494517279613073),(1539,1121523865061089449),(1540,255041945181199821217651351566),(1542,75263602025646816876478609),(1545,842273747646120104),(1546,8523238036351483216022),(1548,614085967522769794793001386134),(1549,65288783476248604570755208),(1553,130307027779789),(1558,819738705199775883),(1563,123158188458017),(1565,8892389112049942503569),(1567,62870046285209169762017416),(1568,134705946730703),(1570,1008925627905581208),(1571,9335169523761758757043),(1572,36574286124867380446691360),(1574,869293695672983697),(1577,106115221397649),(1581,869290946088607889),(1583,1917043),(1589,106114214731921),(1590,12987052816778589241376),(1594,1121523315305160857),(1604,139102986346610),(1607,139104060334235),(1609,1121502421430042769),(1611,127243907148985244444270679),(1612,105563586494497),(1613,106114953126033),(1620,67103352950441142543343768),(1622,14430134386),(1623,1058448728716075162),(1626,100615582834826),(1628,12550750365),(1631,129205167055002),(1634,8781546491630270398599),(1640,85768417058849),(1641,106115020095641),(1642,106114483224721),(1645,123155772473377),(1655,124258908258418),(1656,8375664084311025746090),(1658,14899863598),(1659,8633859946850014077069),(1660,96722736381154319414001696),(1662,1139544862251368629),(1664,1925327),(1666,69521425950599287017750662),(1672,1135039063399309484),(1682,85771571175457),(1685,72543814246023676207759392),(1686,139104396075208),(1691,139104597303507),(1695,79170139185167),(1696,113259361722383),(1699,594280739987681627871027519520),(1701,8781442908838840983698),(1705,8670811988390866919562),(1708,824256600088977543),(1711,122059348205715),(1714,1071958427885191337),(1717,9335151511013455913098),(1721,1139539913509036205),(1726,8634076141075893010570),(1730,71939572589096243238879400),(1733,1139544862251368620),(1741,15973753047),(1742,8892389092256384262289),(1743,67103352950441142543122578),(1744,8523413698176957669511),(1747,96217066512527),(1751,130304208887976),(1755,121509659500714),(1756,139103321718937),(1758,1085496717980590253),(1760,131951059410991),(1763,12987016787981905813536),(1764,1040449725382910157),(1765,13577348635934797389872),(1767,65289410557456870878118033),(1770,139104396075228),(1772,1916987),(1774,139104932954293),(1777,139104597450987),(1778,1917114),(1781,1826902),(1783,113647623771502378138214455),(1784,16175055023),(1785,15975961310911032246286),(1786,100949106403997718168084494),(1791,106113677393936),(1792,869283246352506959),(1793,106114953125934),(1795,4482848325663525781442146834940040),(1800,1053939631262097546),(1801,11142342363015744405542),(1804,819740354534367366),(1808,1053945129088696492),(1815,139104395952301),(1816,1949911),(1825,129206576603207),(1829,102816485367922),(1832,1139539913307725997),(1833,129206710821018),(1834,126457662332999),(1835,999920077112828061),(1836,134154512908402),(1841,842274297670353043),(1845,6899911046515666509959),(1848,1121496924475957398),(1857,1139543212648177871),(1861,1523827),(1865,1121530462198112440),(1867,589329282504815960585776996486),(1869,1917053),(1873,616567892931446430686386995406),(1874,9187577545776241746090),(1876,1892477),(1879,122608969900166),(1882,824254950418882710),(1884,9187482952041386860713),(1892,1085491220153868441),(1894,11806425149670160719904),(1898,106114214764697),(1899,279794095952431733781381193750),(1901,9150688561780017922200),(1903,8744797145060078903469),(1904,1824026575072108616),(1905,458071970269077539887304269856),(1906,747805852612901954708832616486),(1907,98967926202513),(1909,995394484165582994),(1911,1892559),(1922,1121530463808970936),(1931,12987016787981637378080),(1935,123709823795354),(1939,123708011618457),(1941,136904298963161),(1942,136902151151776),(1955,1139543212648169641),(1957,1139547609419415666),(1958,74051171000359422397972512),(1960,106114885968032),(1966,869293695404605585),(1967,11142189240628413808657),(1975,76473708517959602950963354),(1976,108202661326189092844003375),(1977,279803768724178326555694850080),(1981,139104933027954),(1983,139104932823154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573450 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30dc01fc03f1931 0x157425a8ac480ab 0x59429681730dea 0x19e02783990036) (w 0xb461b83711931 0xfa033c01b00ce 0x5940fd803f8036 0x1b4775854c80db)) (q (w 0x3ec25a82b9025e 0x240b2852d007e 0x193425b403f80ce 0x1abc40886891012) (w 0x4d40ec89d707a6 0x19941ad80310302 0x3ec09780e115e2 0x13c5ff8c3700ce))) (q (q (w 0x59400d86f50a5a 0x19941ad8513007e 0x3ec09780e10a5a 0x2ffc61b806702ca) (w 0x395a018c01b007e 0x228c257852d11d2 0x30dc0188bff009e 0x11fa033c01b007e)) (q (w 0x12bc47480671d16 0xfc61b80311146 0x2042018c01b009e 0x14b4223813d0532) (w 0xd6a01fc01b17fe 0x1232027c52d150a 0x6c3ff40678a5a 0x15600d805480db)))) (q (q (q (w 0x392057cda70ff1 0x3b9c3fc40b181ee 0x168c28582fa816f 0x594296802b088a) (w 0x15602a84b50036 0xfc404816f0019 0x1543fe868b0d22 0xc400d8e8b0056)) (q (w 0x158c02b8c3e807f 0x98c5e2800d006e 0x32b402882a90796 0xc40b2852d0286) (w 0x6c37a8bff186e 0x37c0ac4051807e 0x4c41ed800c80ab 0xfc018816500d2))) (q (q (w 0x6c37a8bff186e 0x4fc192803e80af 0x1a601f801b17fe 0xfc03481fd18bd) (w 0x764703405180a2 0x56c0cf803504ae 0x4ec07b80db00aa 0xc40b28051001a)) (q (w 0x1bd45ff8c37007e 0xba028c0570036 0xd41ad819f052a 0x4ec07b80db1b9e) (w 0x1ac00688d3055a 0x1bd402b805100c6 0x6c0b28c3717fe 0x1572017c03f0062))))) (q (q (q (q (w 0x9425a854d0b82 0x594296801b00da 0xfc0b281a9005e 0x177c581401b805e) (w 0x7440ee857c804b 0xc61e28dc6805f 0x41a01ac4f705e5 0x24ac11a403f8636)) (q (w 0xca472c405187ea 0x1d943b086470e1e 0x1a644f640558a72 0x18e5f8804c80af) (w 0x1a02034c1ed0ff1 0x14dc10084e513aa 0x2014296822280d7 0x18e42c7896280db))) (q (q (w 0x11c43fc40d19efe 0x7e43988ea481c3 0x1b6293806c81cb 0x3dbc355825d0649) (w 0x136c62489d50c8e 0x1d5a07bc2f109ee 0x41e53f876505f2 0x18ac46e8dd51731)) (q (w 0x1b408384f708ae 0x1a1c4088c5f0a5e 0x203c083c80505e2 0x3d3450e409f813e) (w 0x2c543fc880b1732 0x15bc18c81cb02d2 0x14bc0368c1501ee 0x1ffc203880f06a6)))) (q (q (q (w 0x14c207bc47b007a 0xd5c40585d9145e 0xd4c40780f7100e 0x27c07487fd100a) (w 0x317c343868f1022 0x1ffa04fc06d1bd6 0x203c7458015020e 0x200c53e86871022)) (q (w 0x1ff204fc52d013e 0x1a1c3478811002a 0x14b404f8c3701ef 0x41e1fa8b3a813f) (w 0xba459d80510e35 0xba028c6b30bb2 0x10dc550411786ba 0x191c28a8a008233))) (q (q (w 0xfd420f88dd03a6 0x1acc2ec83ad1676 0x2e6410b8806824b 0x1b417881251016) (w 0x27c297880f15fe 0x1d92092c03d0ffe 0x1a845a7812d8d36 0x20443ff812f85e2)) (q (w 0x203c01e806d024a 0x176435241259bd6 0x2bfc40386331016 0xbc409788111002) (w 0x4943ff86c30a5e 0x203c01e809f00da 0x1b0c6f241259bd6 0x201404f81250002)))))) (q (q (q (q (q (w 0x1e9a092c03d186e 0x14e402a8757086a 0x2d5438382c480ab 0x1fea098c4f70516) (w 0x544084135824a 0x39545cc8aa08277 0x4bc408805115fe 0x27c036874b101e)) (q (w 0x14b453e852f1006 0x1eb2028c135024a 0x26c1fa8b99179e 0x39543ff88071542) (w 0xea4297835315fe 0x29f4401806d00a2 0x3794092809f0a5a 0x276773809c80a3))) (q (q (w 0x1d5c3c880570a71 0x39540cb87490176 0x27c036880f15fe 0xc6c296852f1006) (w 0x190a028c13500a2 0xbb402a80010262 0x1b409a8051101e 0x14b453e8803013e)) (q (w 0x140a028c805024a 0x65462985150ade 0x27c3f18c37077e 0x2014028816b02ca) (w 0x33c433a40518a4e 0x14b408e81b903f2 0x25345e9405588f6 0x39ac14d82bf0886)))) (q (q (q (w 0x1acc0dd82d7182a 0x15e2968a7d01d2 0x2ee2028c0510f91 0x18e026806309b6) (w 0x197426d89d50555 0x149c028852d17e6 0x135c1cd839c813f 0x10141b38bef188a)) (q (w 0x149c028852d033e 0x13344ea8e92824b 0x1ac29b845909ca 0x149c028852d0402) (w 0x4be05c805080d7 0x27e097809f0ba9 0x18e34380631021 0xd74070413180a2))) (q (q (w 0x2e644058acd01aa 0xb9c34388110986 0x4c40cf81b30ff6 0x1b40978527100a) (w 0x2004296880300a2 0x3863ff852f013e 0x2a8453e830100ad 0x20440cf84c31732)) (q (w 0x13405c868700c6 0x149c40288031caa 0x384028806d013e 0x13202bc52f0a5a) (w 0x27e02b805115fe 0x202c3fc82ab1439 0x130c3168eb90602 0x1b42968f7b024a))))) (q (q (q (q (w 0x149c402835300a2 0x16dc0648aa081c3 0x185c73184e101d2 0x346a983011ce2) (w 0x1ac32b8121033e 0x38408880b9134a 0x149c402805100da 0x32629688031caa)) (q (w 0x324088855b0171 0x27c02b80510ffe 0x47c61d819e8193 0x44405c87ad00d6) (w 0x2b3404d83f51732 0x1ffc4038e5514fa 0x149c1a987fb100a 0x1b429680c91006))) (q (q (w 0x14bc04f805700a2 0x2e202bc527186e 0x14b404fc051002a 0x27c02b40c98baa) (w 0x4ea04fc1290a5a 0x326c55a40e18d0e 0x2a843d683f51732 0xd4c4038e550136)) (q (w 0x1b408880b900d6 0x14b453e880300a2 0x27c29780c9007a 0x1ae293880500ae) (w 0x3962036c25f01b9 0xabc592409b84f2 0x14411883bf03ae 0x146035816500ae)))) (q (q (q (w 0x14202bc03d00d9 0x2d443fc40518a4e 0x14602887c880d7 0x2a82036c9671bd5) (w 0x2e640748c13022e 0x1542ba81c105aa 0x14435981b9023a 0x1a3c11089070a5e)) (q (w 0x204462f8e8b08f6 0x24440540558d0e 0x222c78b81370b02 0x1c5c38d88c31256) (w 0x1540f487fb19f2 0x200474583350fc6 0x37ac40787ff100a 0x317c343852f1022))) (q (q (w 0x156028800300da 0x1b60288c7503e9 0x2f7463a80e5033d 0x1a1c031881112fa) (w 0xc02a804d0172 0xc24579404d80a2 0x1a3c19a87fc80ab 0xc0268bff18be)) (q (w 0x139c65f404d80a2 0x1440018e8b16a2 0x149c62f804d057e 0x18e5ac8050809b) (w 0x74c048c18718b5 0xc0268b59013f 0x13429680e100a2 0x804782404d8a4e))))))) (q (q (q (q (q (q (w 0x32602680510612 0x1aba070c1e300a1 0x66c1bd40e59dbe 0x1ab208bc52d04d2) (w 0x476026820b0c82 0xd0208fc20b1bc5 0x3682092c6b304de 0xa4c006808904de)) (q (w 0x13411280cf012a 0x26a094c0510006 0x258c105841f0236 0x13435989c50c46) (w 0x4742d1409b833a 0x9bc2de809b0ada 0xc0ce86b31806 0x26e02881d30252))) (q (q (w 0x4a404d80190b45 0x34aa00cc1d3009a 0x155c0e7409b8b02 0x132433f809b0b9a) (w 0x8040648309091e 0x14bc00c81770cc2 0x66026802b00a2 0x3467780cb0141)) (q (w 0x271c6b980c7151e 0x25404484e30806 0x67c0a58dbd0502 0x14b43598225070e) (w 0x74c2978003009a 0xeb4092408980a2 0x640448de48137 0x6c42de40198172)))) (q (q (q (w 0x6640d78267049e 0xc026852d0d66 0x64044c52f00a2 0x1d4c038401983a6) (w 0x139426b812b02c2 0x8940678129012a 0x37c0ce8003009a 0x1454644407180a2)) (q (w 0x642d1804d0143 0x1c605c801900e2 0x139c26c84130cd1 0x52c1408d730b8a) (w 0x1acc112838703de 0x144001804d0a5a 0x392063c52f033e 0x168c02880030a2a))) (q (q (w 0x6403880c7033e 0x14bc0e681268193 0x24c6a5815e819f 0x36bc02886b302f6) (w 0x87412080cf0d5e 0x14543578daf0436 0x168c02880030d66 0x1c4063819f0192)) (q (w 0x1aa2038c0b90032 0xd542f585a30a2a 0x6c411b802f1d5e 0x38474b82330c36) (w 0x13435982ff158e 0x6bc0cc852d0a5e 0x19d2017c0510006 0x13429682250152))))) (q (q (q (q (w 0x14400181af0a5e 0x13cc12186ac8127 0x2784122814100ba 0xbc0268515019e) (w 0x45c33a80190112 0x6bc049852f0a5a 0x1c435980510006 0x2e403880930c86)) (q (w 0x82c69b8e588033 0x171a017c04d03fe 0x67c0f785e115ce 0x14400186b3005e) (w 0xc1338080805f 0x125c3d1405d80a2 0x203c403880b0472 0x17440286f50ffe))) (q (q (w 0x3ad456380e101ea 0x200c0288003005e 0xbe1d480190a5a 0x14400182691629) (w 0x14546448bf1033e 0x8ea02ec04d03a6 0x1c640781e9092e 0x1bd4017852d1006)) (q (w 0x17416681d30a2a 0x26a02ec8050a5e 0x144001804d0bb2 0x3414981be8103) (w 0x1340ce820b0512 0x372044c0510006 0x26e02880031ca2 0x26c0cf81c50111)))) (q (q (q (w 0x19ac4da83ba8113 0x123c29c894b0eb6 0x91412380230066 0xad42e685b71b0a) (w 0x258c0a68e590cbe 0x82c35984f709ae 0x20c04d819f023a 0xac02880030112)) (q (w 0xbc02e80810ffe 0x8e2978019009a 0x26c0cf804d1911 0x22401188048113) (w 0x67c0508019005e 0x64017809b009a 0x371c17988628047 0x201c2c1888a8113))) (q (q (w 0x1d64461880f0ff6 0x1c204dc52d1006 0x26c04484f71732 0x202c297852d1006) (w 0x1ffc015805d0102 0x664028019005e 0x4f406d817b02b9 0x93c1338087001a)) (q (w 0x1454028800300ba 0x2e41d480190046 0x51432440199bca 0x77c6ac800d0047) (w 0x144001804d0d86 0x1a3431d819e805f 0xc02682250126 0x1acc04e405d80a2)))))) (q (q (q (q (q (w 0x20c03f82288103 0x2d5203fc04d0102 0x1ae4008408189ee 0x1c3c158833304b2) (w 0x1d845c987e30e3a 0x31b446e84f70a2a 0x1fc3d683ff00e2 0x162c32180010516)) (q (w 0x1fec0f48353092e 0xc11087ff101e 0x14b4401855f00a2 0x201400c805d005e) (w 0x63c021806c8023 0x144001804d0a5a 0x64008804d0222 0xc942728e588023))) (q (q (w 0x7e40268e4b0e62 0x2042021c0510006 0x1a641fa8b991236 0x19c463682f30b02) (w 0x1c6c461892b0ce6 0x1440018cf90e2e 0x14b440184970a5e 0x1c4323864080db)) (q (w 0x1fc3d683ff11ba 0x15642c586430002 0x7a41a9849700da 0xc02687ff101e) (w 0x14b4008880300a2 0x1b64028019005e 0x1c61fa828f1731 0x2e1c1a887351721)))) (q (q (q (w 0x1d5c07887a91486 0x10c038853d1542 0x13402880030b4a 0x200c72a88070ff6) (w 0xd4c297852d005e 0x13402881bd0222 0x1b400c802f0022 0xc00c8139100a)) (q (w 0x27c001401180a2 0xa00cc01100a2 0xbe00880510122 0x6400a805d0c85) (w 0x14b4028800300c6 0xfc0e9405d8022 0xc031805d02aa 0x14201fc01100a2))) (q (q (w 0x6600c801116be 0x3bac68889b30265 0x254066823f172e 0x754657808f0216) (w 0x7340b68bdb035a 0x69c6b28ed504ca 0x1acc02181f9033e 0xfc01e852f009a)) (q (w 0x44089852d002a 0x6401780510006 0x6400a88111d36 0x1552001c52d0022) (w 0x149c00140118ed2 0x67a00ccbdf0007 0x2b82017ce2f1912 0xc55d403f8006))))) (q (q (q (q (w 0x13f429d40438ff2 0x12841fd404d87ee 0x13417786c100a3 0x3a0c4b1801e80bb) (w 0xce46208a8080c7 0x145424d406d8a12 0x1864006407197fe 0x20e00187d280ff)) (q (w 0x5ca043c9dd08fd 0xc0b2810f02fe 0x23e2e683168113 0x34b2036c59300d9) (w 0x23c2a54091860e 0x19cc323848f0d52 0x1c6446189b51046 0xc2c1833f0e2e))) (q (q (w 0x24e0018ec8811f 0x1b5a04acbe30a7d 0xdc40c1841d0742 0x26e001851f06be) (w 0xc204ec0031be1 0x127c25289b51256 0xc5458e87190e36 0x2c52018c3fd0b06)) (q (w 0x2e8c58c409f84de 0x2aa050c0030bb2 0xc03f40a98a12 0x18603080a080ff) (w 0x28624784f705f5 0xbda055cf171b8e 0xfd400f40c78006 0x7e1798c6d09ee)))) (q (q (q (w 0x1b62fd8a1f00d9 0x182064c38314d5 0x2a142f14061995a 0x107a066c003195a) (w 0x33e2ec8f47075a 0x1dfc35486470675 0x1ce43d485cd1186 0x13ac1d183df168e)) (q (w 0x200413c858306c2 0x26c40583f5101e 0x6c40181650c12 0x376001802b0a16) (w 0x1dfc3c082bd192d 0xc35a40df892e 0xb9412d834281c3 0x3d6201877681cb))) (q (q (w 0x281a085c00317a9 0xfac06841119442 0x23ec1098b1481a3 0x17f407a411393fe) (w 0x3dec1f58ea281eb 0x262208bc003195a 0xc6568f7b07d6 0x23604685a28237)) (q (w 0x476001818d044d 0xf32092c003161d 0x145413a41278316 0x47479582d08253) (w 0x331450b411d8006 0x4ae001860303e2 0x27cc1ad814f06fd 0xe7c0ab412f8622)))))))) (q (q (q (q (q (q (q (w 0x299c76d8a808263 0x4ce00185090a9a 0x14242ec84610191 0x287c2c940c98006) (w 0x4e60018cf4826b 0x37241d383d108fd 0x17645bc81088277 0xc32031ce8300c6)) (q (w 0x12441fe8dc706c2 0x111c1484109892a 0x15c5a6413d8006 0x2ac51482e280af) (w 0x395424b8118827f 0x203a09fc13f1006 0x1b1c0ab41418172 0x160c09f414b81de))) (q (q (w 0x201c01e88010ffa 0x5045cc880b15fe 0x201457f8807034a 0x4661b08118827f) (w 0x2aec3fc8b5b027d 0x2f7c6f280031d16 0x122a09fcde50006 0xc2a541418006)) (q (w 0x55600183f0829f 0x13c20acc0030b09 0xc27a415b8006 0x586001848882bf) (w 0x298a0b1c003146d 0xc53b41698006 0x5b60018a9882d7 0x2cda0b7c00315a9)))) (q (q (q (w 0xc21841758006 0x5e60018c2282ef 0xfe20bdc00308a9 0xc502417f8006) (w 0x6360018b4a8303 0x34120c7c0031b3d 0xc6be41938006 0x6660018b16832b)) (q (w 0x22e20cdc0031abd 0xc28e41a78006 0x6be0018c18835b 0x3a0d8c0030fe1) (w 0xc3d5400f8006 0x6e600181c28367 0x2f220ddc0031951 0xc33241bd8006))) (q (q (w 0x48e0018122837f 0x19da07fc00301fd 0xc3ce41c18006 0x1be001806e8387) (w 0x68a0e2c00305f9 0xc02441a38006 0x6de00181b68093 0x1ac20e5c0030531)) (q (w 0xc35d41cd8006 0x74600181e0839f 0x2a120e9c00307d1 0xc08741d58006) (w 0x75e0018276821f 0x4d2001c0030889 0x17ec49d8e8b0152 0x1fe47938056826b))))) (q (q (q (q (w 0x1eb413e880301ae 0x4ca02bc80706be 0x200474580570152 0x4c202bc80b026a) (w 0x2a4401849d1caa 0x1f241768e8b1a02 0x201c2c180570316 0xf4046880f1016)) (q (w 0x2367458afe80af 0x9fa098c2210405 0x7dc3fc41338442 0x7661108604826b) (w 0x1fe20eec221085d 0x88430940838106 0x786110859e83bf 0x1fe2089c2210225))) (q (q (w 0x88467b409d813a 0x3fe11080fe83c7 0x38420f6c2211c41 0x1043fc41ef8442) (w 0x29e05387f88083 0x1fe20f8c2210891 0x88410a40298052 0x456110811483eb)) (q (w 0x1fe20dbc1b70ff1 0x316c3fc41f792ee 0x7ee23a87f883f3 0x1fe207ac0f50ff1) (w 0x4ac3fc409f813e 0x7fe00d88028257 0x16643c983bd07d9 0x8c456981f9034a)))) (q (q (q (w 0x18442e6821111ca 0x39545cc80df11ae 0x59434a8d011002 0x160c0ff84970b4a) (w 0x3a2c403880f1016 0x7e61d4813f100a 0x8062ec821f0d5d 0x2e40fc83a9027e)) (q (w 0x379408587fd1bb2 0x15a09fc03d0ff6 0xea4046813f0032 0xf43fd8de50172) (w 0x27340d3812e80af 0x334437a807102f6 0x222c3cc892b003e 0x20143fe80c71006))) (q (q (w 0x201c2c180570ffe 0x7e407880b1d16 0x7fc05f84511765 0x1d244958f170a6a) (w 0x19cc3c887990f52 0x14543f140718b06 0x200c01882fb0656 0x1c4247849703fe)) (q (w 0x3a2c00f88011732 0x20143fe85a51016 0x7a43ff8807101e 0x7e34a82c100ae) (w 0xd02018c5f100c5 0x17c437a811f16e2 0x4dc40140638bb2 0x24ac402809f00c2)))))) (q (q (q (q (q (w 0x26fc3f182e90e36 0xc42ec83ad00c6 0x203c3ff801f1d16 0x3dc4401408d80ae) (w 0x2340898e310aa6 0x18c17487131156 0x17642f887ff075a 0x7c74580311002)) (q (w 0xea402b880f100e 0x125c0838c6c803f 0xd7407480668063 0x1c1c45582c713de) (w 0x1cb421c4063834a 0x19c42aa80f108a6 0x1e447b8847708e6 0x1c3438387710e9e))) (q (q (w 0x1004362408d8e16 0x9b404d87ad0472 0x23c1958a810fc6 0x23e284880b0b06) (w 0xe0b280030055 0x1b41d080dd0a2d 0xea428480990c12 0x2660b2801b1d16)) (q (w 0x1b44008091011d 0x7c1d48e8b0152 0xb040f487ff0ffa 0x1ffc04c8057100e) (w 0x7e00f8057100e 0x160c481871d0ac9 0x7e00f880e80db 0x26631486610c9d)))) (q (q (q (w 0x3204fc0570ffd 0x30340cf40bf8b2e 0x148c012405580aa 0x3262012c09917ba) (w 0x131c522817302ea 0x2e400f40038006 0x2660c181c4803f 0x2260b285190111)) (q (w 0x11b2063c0a30985 0xa7413c84c1065a 0xba44968030820f 0x7e085801e8063) (w 0xa0a089c9630f7d 0x6e40ae845f01b6 0x17343c140db8a2a 0x47e7bf84bd09ee))) (q (q (w 0x1dc20085a907c1 0x379203bcf5f0ac2 0x47c400401f803e 0x47e3ff88051016) (w 0x9c097c01f0ff5 0x4fe04987e2826f 0x46622e81191005 0x3c2c1845d1135)) (q (w 0x4dc40083fd101e 0x126a0aec8071016 0x2bfc129815d023e 0x27c3fe880b100a) (w 0x15c0218e8b025e 0x8204fcde5026e 0x10c6f240218d96 0x1e2418e83b4825f))))) (q (q (q (q (w 0xd7c6a082850222 0x94c284808f080e 0x2004405849b0b06 0x203c40387fd0ffe) (w 0x4bc09b809f00ae 0x3792047c0b91d16 0x23c04fce8b15fe 0x3f607e87ac811f)) (q (w 0x29c07a820503b5 0x1c05780b7036e 0x3e4016842b0012 0x29e0b2801f0ff6) (w 0x94c3088e8b01bd 0x1bd45cc800f014e 0x7fc4028c3717fe 0x1ffc047801f0ff6))) (q (q (w 0x201c2c181371002 0x23a007c057101e 0x201c3ff813701ba 0xea4745800f00ae) (w 0x20046a080fc801f 0x4bc129800f014f 0x7fc72a88070b06 0x1ffc09b880f011e)) (q (w 0x3e405809f00ae 0x3a047cb271009 0x1604306400f8172 0xea458a8de4815f) (w 0x376213834e816f 0x379428a80cf005d 0xbe0078e8b0752 0x3a2c6f280610231)))) (q (q (q (w 0x3c40283ff0362 0x200400f87fb101e 0x1eb43458811100e 0x322030c7fd026e) (w 0x24c7458de50152 0x3c345881100c2 0xbe04f802f0ffa 0x2daa030c1890799)) (q (w 0x20140d8845d00fa 0x379458a8091048e 0x203c0078e8b0752 0x1f8c195801f0ff6) (w 0x15c3fe87ff005e 0x2dc405b402f813e 0x6c407c802d0856 0x3c5ff86f5100a))) (q (q (w 0x59400f87fb101e 0x349200fc057005e 0x3c00f809300c2 0x7e01780570ffe) (w 0x30dc0b980dd1931 0x15c017800f003e 0x134028400f813e 0x3e05c800e803f)) (q (w 0x5dc05f402f8636 0x26c401483af0256 0x1ac15f806f001e 0xa600783dd075e) (w 0x14540dc8b8b188d 0x3c0a181d3173e 0x14665c800e809b 0x3a02bc325001d))))))) (q (q (q (q (q (q (w 0x7cc007406b9c96 0x2460fe800e80fb 0x3a04fc9b1001d 0x51c00740b78452) (w 0x2fe0a2800e8173 0x3a064c143001d 0xc8400740cf863e 0x37e193800e81bb)) (q (w 0xa3207ac323001d 0x1b0c00740fd805e 0x1a6034800e8223 0x3a08cc135001d) (w 0xd14007412b8542 0x4d601786e8825f 0x3a09bc02f0d25 0x5dc007414383ba))) (q (q (w 0x51e5dc800e828b 0x3a0aec441001d 0x2754007417588d2 0x5ee0cc800e82ef) (w 0x3b920c1c19b001d 0x14dc0074189805e 0x66e2ad800e8333 0x3a0d3c573001d)) (q (w 0x36dc00741b19b3a 0x6e60ef800e836f 0x3a0e9c1e1001d 0x70400741dd8c6e) (w 0x77e0f6800e8383 0x3a0e1c1c3001d 0x1bc00741e18afe 0x7b6130800e80df)))) (q (q (q (w 0x2ea0a8c151001d 0x10400740bb805e 0x7ce2c5800e8083 0x3a0d4c1a9001d) (w 0x194400741f183e2 0x7f6329800e83f3 0x3a101c657001d 0x540074205973e)) (q (w 0x34e069800e802b 0x3a108c521001d 0xbc0f541f783ee 0x7ae0fd800e805f) (w 0x3a0e7c1cf001d 0x48400741fb8886 0x84e152800e8243 0x3a10ac429001d))) (q (q (w 0x16400740238046 0x1660218c5e801f 0x7dc05b829319dd 0x65414b8d8a83ef) (w 0x4e40348001019e 0x190c02180590232 0x12400640698086 0xd1a024ccad00a6)) (q (w 0x208c16f86ed1c06 0x76a029c85b10c6 0x2e405b85af02c6 0x76e65680571c06) (w 0x1d5c3c88f1700a5 0x258c1e3818080a7 0xb12027c1d5009e 0x13c07480fb15de))))) (q (q (q (q (w 0x12dc24780530e0e 0x32b43fd828b016e 0x12fc323811b071e 0x7aa029c1db0ab2) (w 0x20120eac0070172 0x16440581d500a6 0x40f9813900d2 0x125c03840538086)) (q (w 0x201c4078b9903d2 0x2014401880b1002 0x75626f8f7e80e3 0x54038854300ae) (w 0x164021855900a6 0x10c321813900d2 0x10602086f480a7 0x202400d80150f95))) (q (q (w 0xb2c02980430082 0x3c5a020c09d0086 0x27c62f40538212 0xda40aa406980ae) (w 0x3c7a04ec40f06b6 0x27204fc50504f2 0x366c0fb8a1f0b2e 0x4c01480570ab2)) (q (w 0xa6020809f14a6 0x1ab204ec11903ed 0x190c28480a50e22 0x10c2ac809d01be) (w 0x57204ec04100d2 0x10432181950a12 0xa4021809d000e 0xacc1a3400780d2)))) (q (q (q (w 0xd7c3d640298496 0x2762c186a280d3 0x1c02180cf0001 0xa5c0bc816c800f) (w 0x27e2848a810d5e 0x10c003864301ba 0x1e02080590272 0x2a02021c1d50a85)) (q (w 0x1140cf40cf9ef6 0x33c5a18642808b 0x104003805901c2 0x4740eb8166800f) (w 0x1060b281a90056 0x16664c809902e5 0x200a04cc47d1055 0x20c00340cf8836))) (q (q (w 0x35ac1758346800f 0x5840c985fb03de 0x32c004800b01c2 0x3d400a824b0cb6) (w 0x2602b85d5000e 0x60c7298b8b0a61 0x317c07a824b0cb6 0x243ff400b8baa)) (q (w 0xedc0d2806c8107 0x20c40387fb101e 0x1b640580070012 0x1b40e5865b01bd) (w 0x2e2ea800b0012 0x1b610486f10311 0x57c40083a3011d 0xec4018e53014a)))))) (q (q (q (q (q (w 0xd6c16f87c900be 0x1c4c0c68903165e 0x67c37e88d50e7a 0x2c0f3807d11f2) (w 0x20c1298c5f02d6 0xee00387fb100e 0x1c4c31888ab13dd 0x17e0d2890305b2)) (q (w 0xbe10686f1005d 0x1754405803b00ad 0x2ffc06d8c368077 0x204400d81650006) (w 0x24005803b0d0e 0x2e00c8c5e8013 0xadc67e40098012 0xd1a01dc19d03be))) (q (q (w 0xadc07a408382ee 0x1a1c62f88111bc6 0x372c2e686aa811f 0x34c07a880f056e) (w 0x173405740a59016 0x7a43e48ddd071a 0x2943ff8891165e 0x8ac46a87130efe)) (q (w 0x2964058007034a 0x13dc28487831009 0x7a46ee8bf30b9a 0x200472a87ff00be) (w 0x5c3ed8803002a 0x202c40880a500ea 0x1a1c4038007011e 0x286a03ac00918be)))) (q (q (q (w 0x91c4088083162a 0x317c004800700ea 0x37a03ac7fb0d0e 0x56c21e86af0b72) (w 0x1d400485d50252 0x744006400998be 0x17ec4f880bf075e 0x79c01480dc80eb)) (q (w 0xa6115822d048e 0x7740b785b5191d 0x20e00a80d3095a 0x27341fa8dc10c89) (w 0x17ec1d780750096 0x202c05c80bf001a 0x91c700861080eb 0x159416f83470692))) (q (q (w 0x20c070408f8b06 0x1d4400808f101e 0x202c46a86c90efe 0x1e5c583800d0052) (w 0x5400b80bf0172 0x6942ea8009057e 0x3b32014c007100e 0x94c0728e1300da)) (q (w 0x23e4480860e80db 0x170c0f383f50b9a 0x17ec1d781490096 0x35c03488048097) (w 0x200a034c0070786 0x2c1c1ad8069037e 0xb9c39e82dd0f92 0x8ac44886fd03d2))))) (q (q (q (q (w 0x94c0258801034a 0x1e7a034c0070ffe 0x94c709806d005e 0x1cf44958052805f) (w 0x2e6401786fd00a7 0xb843e4835f100a 0x395402f82e505ce 0x5c6a080791006)) (q (w 0x94c025880100d2 0x2e43cb800d1016 0x69401487ff017e 0x2415f8007100e) (w 0x317c3fd85d50b4a 0x240858c5e8013 0xa602680508013 0xbe04880b900ad))) (q (q (w 0x301c0f6859b1611 0x2c440ac404b8602 0x68c21d8363083a 0x12ac284814f0cce) (w 0x15da026c03d0052 0x1f42f08bf1036e 0x1a624b835680bf 0xd7478b848f0281)) (q (w 0x40436580210ec2 0x94c0e98017001a 0x3d200bc03d0ffe 0x48400681fb017e) (w 0x203a010c02f00be 0x5c401802100d2 0x201c0038009005e 0x2e6440588010216)))) (q (q (q (w 0x104405340178baa 0x200c0458e550f92 0x84407804d0b06 0x202c129810b100e) (w 0x1c004803d0ffe 0x317c2ea8017100a 0x174198833e802f 0x1d5c00f8249049a)) (q (w 0x2c00b40218e26 0x5e24781cc8017 0xbe01e81231091 0x2600480270015) (w 0x3262005c0c901b5 0x59400a8db90352 0x30da013c0090036 0x5940138bff0016))) (q (q (w 0x336a005c0090036 0x142013c1651eba 0x37a026c2051ea2 0x108c2ae405d80fa) (w 0x17e0b280891932 0x3dc343800b1021 0x2a82004c0090036 0xebc10a400b8932)) (q (w 0x1c61b811e80d3 0x4140dc406d8012 0x66c011811b0242 0x1d600480070216) (w 0x6642db84df01bd 0x3dfc18986ab00d6 0x133c7bd8f4b09f2 0x1b462289e88107))))))))) (q (q (q (q (q (q (q (q (w 0x1d42c3811b0106 0x2054522406d8012 0x3dec03a808300da 0x22fc06a406d8012) (w 0x1554031880680eb 0x32b43fd81350e46 0x240c3898009000e 0x244058aff045e)) (q (w 0x1b457786950b4a 0x202a041c007186e 0x8bc0d5832f01aa 0x19ec57f8c3715de) (w 0x2400380831006 0x240b8408380da 0x2ec0cb40898be2 0x20143fd8e55101e))) (q (q (w 0x224045c6950f92 0x30dc04180ad1006 0x2a2041c06d0012 0x203a044c0830012) (w 0x239c40588071672 0x26a047caef0ffe 0x2401581730716 0x147c599819e8137)) (q (w 0x26b41f7851b0cbe 0x176404a84610706 0x200c04d808f0be2 0x1c041810b0112) (w 0x842041c06d0012 0xbe017822f05be 0x1bc03ac0751009 0x202c20380070012)))) (q (q (q (w 0xbe0048c37005e 0x2400c810b0152 0x2ce2044c06d0106 0x200c473880f080e) (w 0x2243ff880b100e 0x64085802f0136 0xbe003806d0106 0x1b63e482e70ff5)) (q (w 0x256c16387070041 0x18c2a984fe8107 0x1c1c1618cad0516 0x69440880090042) (w 0x1e435f4021800e 0x2354495822b003e 0x841a187130e36 0x69404180eb01da))) (q (q (w 0x20143fd88071022 0x1b400387c91002 0xbc08587ff186e 0x20440d28082803f) (w 0x200440287fb100e 0x29f403680070f92 0xbc61b87ff003e 0xd3c3f1401f8216)) (q (w 0x1eb438984271536 0x94c12887071016 0x2044003895b058e 0x3a40668a7c8043) (w 0x1fec40381a50042 0x1c01780090f92 0x1b4085801f0ffe 0x5c23b406d8ffe))))) (q (q (q (q (w 0xd84163870d0e9e 0x7145778807034a 0x1fec0b9880114fa 0x59400d81ff0056) (w 0x1c085801f00da 0x35400c880a802f 0x1c004806f0932 0x3dcc05080d4803f)) (q (w 0x7c40180191016 0x1f24004806f000e 0xb7c007401f900a 0x2461b87ff003e) (w 0x12c40de400f802e 0x1c07f826b001a 0x1e4008401f9022 0x340cd812080db))) (q (q (w 0x20e00482030046 0x20c40788e71671 0x1c101801f1006 0x64405810b100e) (w 0x8c259401f8012 0x50c0f882110096 0x1ffc00f82df080e 0x64017810b000e)) (q (w 0x5e0048017001e 0x1e6c34f871d0679 0x94c2c186731226 0x201c405840711ce) (w 0x5cc0e2880f0ffe 0x5c0b281ff0056 0x2044085800f0032 0x3b5a007c007005e)))) (q (q (q (w 0x24068401789f6 0x10b40e08c2c803f 0x1d4405402f8ae2 0x24003803f023e) (w 0x1fec1738801186e 0x30a025c7c90ffe 0x24ac40788bf0102 0x202c3868707022e)) (q (w 0xb9c0048017058e 0x1c3e488050c86 0x2d4c08d81ae80eb 0x15640d3838f0002) (w 0x69403a80e90012 0x3c321804b100e 0x1ffc3fd8c37000e 0x130c01f808a8097))) (q (q (w 0x5c321880b0146 0x1fec025880314fa 0x2461b87ff0f92 0x2025c007001e) (w 0x190c03ac009013e 0x3c165800f0096 0x214a025cd01001f 0x207c427884b0e0a)) (q (w 0x119416340818f9e 0x1c5c38388c30132 0x20453e89030e26 0x206405880315de) (w 0x1fec4028031101d 0x3bbc00740318bb2 0x15647bd84be8113 0x22e004804b0112)))))) (q (q (q (q (q (w 0x1c1c0d780e90589 0x1c4c14587fb195a 0x1c3ff89030002 0x3c1ee806f15de) (w 0x21c0dd408f8012 0x23c0008cad0a12 0x2242ac838f0116 0x3c1ee806f1016)) (q (w 0x3c36a80090096 0x123c0d98804810f 0x18bc26e831309f2 0x10c4a386ad0a12) (w 0x200c5e58f7b0a86 0x224025855914fa 0x2400783dd00de 0x1c0448081010e))) (q (q (w 0x3c1ee806f010e 0x5fc007404b8012 0xc04d404b8096 0x8f2001c04b186e) (w 0x12e004800f0276 0x1f243fd80171015 0x20653e80178ffe 0x12c53e810b002d)) (q (w 0x3c1ee806f000e 0x2b6200bc03f0012 0x5140068d47195a 0xf7403785fb075e) (w 0x1c00780130012 0x228c23f404b802e 0xdcc2d783a70772 0x13fc0c780b7095a)))) (q (q (q (w 0xf740378cad059e 0x204043c0130012 0x1bc003804b0ab2 0x5c004800f07ba) (w 0x2d200bc00f02fe 0x1c34254892b0d42 0x203c01082c7100a 0x290400640219022)) (q (w 0x190c0098cad00d2 0x69401080e914fa 0x2243e487fb100e 0x1c00b8aef0ffe) (w 0x2400783dd00de 0x390c32140178006 0x3bc386874f02ae 0x1f244088ea9100e))) (q (q (w 0x5cc02c880f082e 0x5c0ff8c370ff6 0xf7403780070006 0xd22001c009001e) (w 0x12fa007c503029a 0x5407086ab0b62 0x18c3c8820e802f 0xb7c64d83468043)) (q (w 0x5c323820b0042 0x15540078191100e 0xa465681370e4e 0x202c2d28695000e) (w 0x17e400a811b0032 0x1fec001800901c2 0x52007c003007a 0x3c00480030152))))) (q (q (q (q (w 0x15ec11b80dc801f 0x40c2d7816303ea 0x23342408a3d0736 0x6440d7868509aa) (w 0xa465680b9031e 0x140c01e802f0386 0x106413680070076 0x3842f98015003e)) (q (w 0x5e00780090006 0x28f403985af0165 0x2dc405b841f0d0a 0x2e40c8818f0146) (w 0x32b43fd84bf09fe 0xb3c01e802f0052 0x10842818015071e 0x2400180e103c2))) (q (q (w 0x1c00b81d90ab2 0x3c03a800f01c2 0xaa42dd82ce801f 0xf6425b818f1c32) (w 0x246568003007a 0xd1c64d8190802f 0x154c233401f8692 0x7c16f867900c6)) (q (w 0x200440280ab0eae 0x202c4038199007a 0x144c003810b0032 0x38400b84ad024a) (w 0x1fec0048cad0006 0x201200fc003007a 0x2004403880f06de 0x64405810b0f92)))) (q (q (q (w 0xc01e87fb003e 0x20145cc800a803f 0x200c00c87c91caa 0xc01e801f14fa) (w 0x12c400b400b8216 0x42c0048d9b0bc6 0x37fc08e40178016 0x201c40580d70f5a)) (q (w 0x14cc08580071002 0x6400b88030016 0xc01e87fb0006 0x201c0a5880e8017) (w 0x42c00387c91caa 0x1fec00580171006 0x190a005c003007a 0x3d72005c00b001e))) (q (q (w 0x2a007cc931e5a 0x156404340179dde 0xc00a80e10bf6 0x27b445982c4803f) (w 0x123c3e4880f05da 0xa2c027818f01d2 0xb3c1c78001195a 0x191c01e80150ab2)) (q (w 0x17d400b801f0832 0x2c00480e10bf6 0xc01e87fb0006 0x2e0058d010c86) (w 0x2a00bc1fd033d 0x10200fc003018a 0x2400f800b0032 0x2c01f80408043))))))) (q (q (q (q (q (q (w 0x113a014c009003e 0x5940018f2d1642 0x6140b3402f8016 0xa401781d9001e) (w 0x59400380e10042 0x3e001801f0016 0x5a420e8039033d 0x59c66a801b001e)) (q (w 0x7c0058165009a 0x3c28140218006 0x3e001800b02ca 0x91c0f382df0391) (w 0x241a581fd0692 0x69400d8a7d02ca 0xc01e800b0ff6 0x2bfc403800f000e))) (q (q (w 0x1ac0ef400f8012 0x335431e85050042 0x24003804d02ce 0xc00f800b02ca) (w 0x241534003801e 0x5ec5d5400b8006 0xc25d8cad07b2 0x22b44f7400f8012)) (q (w 0x1404497401f88c6 0x20443f184631732 0x2c00388051016 0xa602987728043) (w 0x1d9c3418ee11dc5 0x3dc42cc85550b02 0x201c40080d90052 0x169440287ff1022)))) (q (q (q (w 0x3c40180070012 0x3dc2017c10b0016 0x94c0148c0900da 0x1ffc40288011732) (w 0xbc40380f101e6 0x42c00385a50012 0x73a017c00f1006 0xbc40540398a26)) (q (w 0xc010803917ba 0x32010cd010ff6 0x64010402f82f6 0x2eac1ec40218106) (w 0x24656817b0006 0x19c1ae801e8077 0x124006855301f6 0x12e41d580390302))) (q (q (w 0x5ec403803b11a6 0x24656880b0162 0x42c00380210006 0x84085800900e2) (w 0x125c59c401f8ff6 0x2014403880b101e 0xd6440187ff03d2 0x840858007003e)) (q (w 0x1a8409681b4803f 0x203c01884971022 0x17c43ff81e9100a 0x8400f80ad1006) (w 0xbd40cd819e803f 0x8c0068211158e 0xc004801f0406 0x234c2888124803f))))) (q (q (q (q (w 0xc0048cad0076 0xc0c07c81508043 0x8e00481110006 0x176404a81331359) (w 0xd7c00480070be2 0xba018c10b0006 0x195425a8cad027a 0x4fa017c0030012)) (q (w 0x35c4c5880b066e 0x69400188011a82 0x10600387ad04a2 0x2fc406b80311015) (w 0x14243d6800b1006 0xc003835f0152 0x2457f88070ff6 0x200a005cb5d1002))) (q (q (w 0xc00784110082 0x2457f88070ff6 0x94c04e403196ba 0x104030880b021a) (w 0x7a4407802f1006 0x2d7400588110062 0x6943ff801f0006 0x1fec0048aff100e)) (q (w 0x3dec237400b800e 0x1b12018c0030012 0x203c2c18479019e 0x202c3d684010062) (w 0x34fc3c687ff100e 0x444001835f0216 0x2c037801f0032 0x269a018c0070012)))) (q (q (q (w 0x39540d082df0d46 0x32d4401812f05ae 0x4440018203005e 0x94c408806f07ba) (w 0x202c4078583000e 0x42c40380090032 0x2c01880230ffe 0x24012400b803e)) (q (w 0x11c002401f8006 0xd84364822b11f2 0x1e4c3cd80f301e2 0x6942c1888b13be) (w 0x201c0f48253092e 0x202c3ff8aff100a 0x1c00f880f0402 0x1bd404b80090056))) (q (q (w 0x1600581ff0ff6 0x1f6c0a280850711 0x2401580c9075e 0x11200fc00b0dea) (w 0x1741ad80371836 0xe45ee80c9020e 0x57a011c0090006 0x1c2c21a873b1026)) (q (w 0x8a012c2c90782 0x94145805d17ce 0x1c40381a50006 0x2457f8e550192) (w 0x1dd436481888047 0x1af41038f710de6 0x3a407880550022 0x302403c807b0046)))))) (q (q (q (q (q (w 0x16944058b9904a6 0x6943ff81ff02ca 0x1c3fd8aff100e 0x2c015803917ba) (w 0x67a011c0030012 0x8c0d8827b0cc2 0xe400f8bdd1002 0x1bd4004802b0006)) (q (w 0x37a011c8050016 0x1c0d2822d03ce 0x10d414340258516 0x19c40328f710c8e) (w 0x1c461895d0ede 0x192c338402f8012 0x1c0c45580fd0f22 0x1c00886bd1ee2))) (q (q (w 0x1e401240118012 0x3cc01786f90022 0x243c163828b017a 0x7c4008e55011a) (w 0x204401585a50192 0x201c0d287ff000a 0x1c3fd800915fe 0x8c407849703d2)) (q (w 0x16402800b03fe 0x29ca008ccb50005 0x4409782d70182 0x444109809100fa) (w 0x201a008c0030012 0x34fc3c683f51812 0x42c0e281ad1002 0x7fc0b2800700be)))) (q (q (q (w 0x4400280930ff6 0x7e005802b0006 0x160c351810f0219 0x202c40781a504a6) (w 0x2bfc403881103d2 0x24c0e3801f0ffe 0xac00887fb000a 0x1c00581650036)) (q (w 0xd0a002c0030012 0x14547bf400b941a 0x1c777811e8023 0xfc00286430012) (w 0xcc16f82d88037 0x3407381130992 0x10c145812b003a 0x150c00982dd0022))) (q (q (w 0x1ffc001811f0926 0x24002855902ea 0x202c0038807034a 0x190a008c0050c86) (w 0x1fec00d8011018e 0x94c0054011800a 0x6e35386248017 0x2a00ec03506f1)) (q (w 0xfc02d880b01d2 0x2e3fd8009000e 0x200406a803f1015 0x15f200fc497000e) (w 0x1c5c0d088c31bde 0x202a011c90305b2 0x341ba802302fe 0x200c00f85ff0026))))) (q (q (q (q (w 0xa2c3fd80070016 0x1fc2c0801a8017 0x191c07480fb12aa 0xc65684bf009e) (w 0x72009c009089a 0x107c0098803092e 0x202c49587ad089a 0xb64386824704a2)) (q (w 0x201c0d2890f150e 0x38c145800b0ab2 0x1fec00480070002 0x203c0f487ff000a) (w 0x2c00286428017 0x141658011100a 0x7940f180508017 0x1bd400280070a2a))) (q (q (w 0x190c005802b0192 0x247bf400b800a 0x200403b880a8023 0x1ea44da898d007e) (w 0x1c4c38c880711aa 0x203c54389f9034a 0x14243d6801104a2 0x1fec404864306be)) (q (w 0x1c000828b0ffe 0x600580050006 0x59401581c70c85 0x2c00280030002) (w 0x15a000c0050596 0x5400480b90a92 0xddc03340058002 0x32b4002800d01f6)))) (q (q (q (w 0x2408580030386 0x52005c001002a 0x2da008c0010042 0x1427f804f01f6) (w 0x241c78003195a 0x162ac8001002a 0x12005c00b0022 0x160058d011dde)) (q (w 0xc00081870ba1 0x2e40fc819e8017 0x4c400b40118012 0x1c6358cd50022) (w 0xc00081870012 0x42c00286428023 0x234c16d81248027 0x3401d85af005a))) (q (q (w 0x2465680b102f6 0xc00081870026 0x51c0fc8c4c802f 0x6e00080030012) (w 0x6942c180290acd 0x201c407880b1caa 0x1c3fd88051002 0x1694000803d0026)) (q (w 0x5c401800b003b 0x400181871086 0x203c24b8696803f 0x20145cc8501100e) (w 0x334c01340218fc6 0xc000818718d6 0x2044010880a8047 0x2c002801b0192)))))))) (q (q (q (q (w 0x2e00b88030026 0x7c00584830045 0x202a005c0110002 0x1eb4400880701ae) (w 0x3c40187fb0023 0x4c000803d0032 0x27ba007c0070016 0x19c1ae8df30eea)) (q (w 0x340d2855301f6 0x2c40bd88070092 0xc00487fb195a 0x1c0058d41000a) (w 0x401e8013001e 0x200c007801c801b 0x91c5494017801a 0xe94035807d033e))) (q (q (w 0x200424b820500a2 0x20444078cdb1016 0x344018115002e 0x350400280030012) (w 0x4c00780070016 0x201a006c001007a 0x1ea43d688011bea 0x5f402640178eae)) (q (w 0x54a00cc0010006 0x35040028805002e 0x2b440180070016 0x3400c800f0026) (w 0x190c005801919b6 0x3404321400b800a 0x11e2002c00b000a 0x20b4413840104aa)))) (q (q (w 0x1c41087b11056 0x9f4401812703ae 0x24002818b0822 0x44000803d0006) (w 0x4c3218b5d1a82 0x200c00a8127000e 0x140c5841104fa 0x80030012)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h94 h95 h109 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573450 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3969 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1071 u81 81),Z2021,(R u127 Z2850 127)⟩,⟨⟨Z330,Z4153,Z330,Z330⟩,Z1230,Z2205,(R (R Z3120 u123 123) u128 128)⟩,⟨Z558,Z1429,Z2345,Z3559⟩,⟨Z817,(R Z1798 u97 97),Z2647,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z2054,(R Z2909 u128 128)⟩,⟨Z384,Z1280,Z2236,(R u61 Z3187 61)⟩,⟨Z603,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2374,Z3632⟩,⟨Z917,Z1850,(R Z2697 u114 114),Z3869⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4063,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1179 u95 95),(R u109 Z2096 109),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z434 65),Z1341,Z2265,Z3328⟩,⟨(R u109 Z653 109),(R (R Z1630 u31 31) u64 64),Z2466,Z3690⟩,⟨(R Z965 u81 81),(R u34 Z1916 34),Z2745,Z3914⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4111,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1211,(R u98 Z2154 98),Z3010⟩,⟨Z498,Z1395,(R u109 Z2311 109),Z3488⟩,⟨(R Z722 u94 94),Z1763,Z2604,Z3764⟩,⟨(R u82 Z1011 82),(R (R Z1982 u47 47) u55 55),Z2788,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3976 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),Z2039,Z2875⟩,⟨⟨Z342,Z4157,Z342,Z342⟩,Z1234,(R Z2219 u123 123),(R u63 (R u61 Z3126 61) 63)⟩,⟨(R Z563 u79 79),Z1436,(R u109 Z2358 109),Z3575⟩,⟨Z821,(R u34 Z1813 34),Z2678,Z3832⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R (R Z1153 u31 31) u55 55),Z2058,(R u61 Z2917 61)⟩,⟨Z393,Z1288,Z2242,(R (R Z3224 u125 125) u128 128)⟩,⟨Z609,(R (R Z1499 u95 95) u125 125),(R u127 Z2414 127),Z3639⟩,⟨(R Z940 u17 17),Z1881,Z2710,Z3881⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4070,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1184,Z2106,Z2966⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),Z2269,Z3339⟩,⟨(R Z665 u79 79),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2476,Z3716⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R Z2751 u125 125),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,Z1215,(R u98 Z2161 98),(R Z3017 u114 114)⟩,⟨Z512,Z1401,(R u109 Z2320 109),Z3495⟩,⟨Z789,Z1779,(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨Z1038,Z2005,Z2799,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3980 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z2043,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z350 u79 79),Z4161,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1264,Z2224,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z588,Z1440,(R u109 Z2363 109),Z3613⟩,⟨(R Z825 u79 79),(R u98 Z1828 98),Z2682,Z3858⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,Z1158,Z2062,(R u61 Z2930 61)⟩,⟨Z401,(R u18 Z1306 18),Z2254,(R (R Z3228 u94 94) u125 125)⟩,⟨Z614,Z1513,(R u127 Z2425 127),Z3661⟩,⟨Z951,(R u109 Z1893 109),Z2727,Z3901⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4076,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1190,(R u34 Z2122 34),Z2994⟩,⟨(R u65 Z450 65),Z1381,Z2273,Z3385⟩,⟨Z694,(R u34 Z1723 34),(R Z2486 u128 128),Z3724⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2767,Z3928⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4122,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1222,Z2179,(R (R Z3094 u59 59) u64 64)⟩,⟨Z528,Z1413,(R (R u109 Z2326 109) u125 125),Z3517⟩,⟨Z793,Z1789,Z2632,Z3789⟩,⟨Z1057,Z2009,(R u127 Z2834 127),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),Z2047,Z2898⟩,⟨⟨Z360,Z4165,Z360,Z360⟩,Z1271,Z2230,(R u61 Z3183 61)⟩,⟨Z595,Z1446,Z2368,Z3617⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2692,Z3863⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,Z1168,(R (R Z2089 u33 33) u45 45),Z2948⟩,⟨Z405,(R u82 Z1328 82),Z2258,Z3321⟩,⟨Z618,Z1606,(R (R Z2458 u47 47) u64 64),Z3683⟩,⟨Z961,Z1905,Z2736,Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4105,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1199,(R u98 Z2145 98),Z3001⟩,⟨(R Z483 u2 2),(R Z1391 u123 123),(R u109 Z2304 109),Z3437⟩,⟨(R Z718 u94 94),(R u98 Z1739 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3760⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),Z2781,Z3935⟩⟩,⟨⟨⟨Z316,Z4137,Z316,Z316⟩,Z1226,(R (R Z2196 u47 47) u59 59),Z3113⟩,⟨Z546,Z1425,Z2341,Z3539⟩,⟨Z797,(R Z1793 u97 97),Z2643,Z3813⟩,⟨Z1064,Z2014,(R u127 Z2843 127),(R (R Z3963 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3970 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1072 u81 81),Z2028,(R u127 Z2852 127)⟩,⟨⟨Z332,Z4154,Z332,Z332⟩,Z1231,Z2214,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z559 u79 79),Z1430,(R Z2354 u45 45),Z3560⟩,⟨Z818,Z1799,Z2652,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1135,Z2055,(R Z2910 u128 128)⟩,⟨Z387,(R Z1282 u81 81),Z2239,Z3195⟩,⟨Z604,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2375,Z3633⟩,⟨Z924,Z1852,(R Z2699 u114 114),Z3870⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4064,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1180 u95 95),Z2100,(R Z2963 u125 125)⟩,⟨(R u65 Z437 65),(R (R Z1363 u31 31) u59 59),Z2266,Z3333⟩,⟨(R u109 Z654 109),(R (R Z1631 u31 31) u64 64),Z2468,Z3697⟩,⟨(R Z966 u81 81),(R u34 Z1918 34),(R Z2747 u125 125),Z3915⟩⟩,⟨⟨⟨Z275,Z4112,Z275,Z275⟩,Z1212,(R u98 Z2157 98),(R Z3013 u114 114)⟩,⟨(R Z507 u66 66),Z1398,(R u109 Z2313 109),Z3489⟩,⟨(R Z723 u94 94),(R Z1769 u33 33),(R (R Z2615 u55 55) u59 59),Z3769⟩,⟨(R u82 Z1012 82),(R (R Z1983 u47 47) u55 55),Z2789,(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3977 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1082 18),Z2040,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z345,Z4158,Z345,Z345⟩,Z1235,(R Z2221 u123 123),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R Z564 u79 79),Z1437,(R u109 Z2359 109),Z3577⟩,⟨Z822,(R u34 Z1814 34),Z2679,Z3848⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4046,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2059,(R u61 Z2918 61)⟩,⟨Z395,(R u18 Z1296 18),Z2250,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z610,Z1503,(R u127 Z2416 127),Z3641⟩,⟨Z948,(R u109 Z1886 109),(R u61 Z2717 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4073,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,(R u109 Z2109 109),Z2978⟩,⟨(R u65 Z446 65),Z1369,Z2270,Z3353⟩,⟨Z671,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2482 u128 128),Z3719⟩,⟨(R u18 Z973 18),(R u98 Z1936 98),(R Z2752 u125 125),Z3923⟩⟩,⟨⟨⟨Z288,Z4119,Z288,Z288⟩,Z1216,(R u98 Z2163 98),Z3071⟩,⟨Z515,Z1403,(R (R u109 Z2323 109) u125 125),Z3496⟩,⟨Z790,Z1780,Z2621,Z3784⟩,⟨(R Z1048 u17 17),Z2006,(R Z2802 u114 114),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4019,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),Z2044,Z2889⟩,⟨⟨(R Z351 u79 79),Z4162,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1265,Z2226,(R u61 (R Z3149 u45 45) 61)⟩,⟨Z590,Z1441,(R u109 Z2364 109),Z3614⟩,⟨(R Z826 u79 79),(R u98 Z1829 98),Z2683,Z3860⟩⟩,⟨⟨⟨Z176,Z4053,Z176,Z176⟩,Z1159,Z2063,(R u61 Z2931 61)⟩,⟨Z402,(R u82 Z1316 82),Z2255,(R u127 Z3260 127)⟩,⟨Z615,Z1514,Z2435,Z3665⟩,⟨Z952,Z1894,Z2729,Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4077,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1191,(R u34 Z2125 34),Z2995⟩,⟨(R u65 Z452 65),(R Z1388 u95 95),Z2274,Z3397⟩,⟨Z695,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2488,Z3745⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2768,Z3929⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4123,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1223,(R (R Z2191 u47 47) u59 59),(R (R Z3096 u59 59) u64 64)⟩,⟨Z532,Z1421,(R (R u109 Z2327 109) u125 125),Z3524⟩,⟨Z794,Z1790,Z2633,Z3791⟩,⟨Z1058,Z2010,(R u127 Z2837 127),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),Z2051,Z2901⟩,⟨⟨Z372,Z4166,Z372,Z372⟩,Z1273,Z2231,(R u61 Z3184 61)⟩,⟨Z597,Z1447,Z2369,Z3618⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2693,Z3864⟩⟩,⟨⟨⟨Z187,Z4060,Z187,Z187⟩,Z1171,(R u109 Z2091 109),Z2958⟩,⟨(R u1 Z414 1),(R u82 Z1329 82),Z2259,Z3324⟩,⟨Z650,Z1623,(R (R Z2459 u47 47) u64 64),Z3684⟩,⟨Z962,(R u34 Z1910 34),Z2738,Z3909⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1200,(R u98 Z2148 98),Z3003⟩,⟨Z486,(R (R Z1392 u95 95) u123 123),(R u109 Z2306 109),Z3439⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3761⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z2782,Z3936⟩⟩,⟨⟨⟨Z319,Z4138,Z319,Z319⟩,Z1227,Z2197,Z3117⟩,⟨Z547,Z1426,Z2342,Z3540⟩,⟨Z814,(R Z1794 u97 97),(R Z2644 u123 123),Z3817⟩,⟨Z1065,Z2016,(R u127 Z2846 127),(R (R Z3964 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3972 u15 15) u79 79),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1074 u81 81),Z2031,Z2855⟩,⟨⟨Z333,Z4155,Z333,Z333⟩,Z1232,(R Z2217 u123 123),(R Z3123 u128 128)⟩,⟨(R Z560 u79 79),Z1432,(R u109 Z2356 109),Z3561⟩,⟨Z819,(R u34 Z1802 34),Z2665,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1150 u31 31),Z2056,(R Z2911 u128 128)⟩,⟨Z388,(R Z1285 u81 81),Z2240,(R Z3203 u64 64)⟩,⟨Z607,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2381,Z3635⟩,⟨Z935,(R (R Z1877 u33 33) u45 45),Z2700,Z3874⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4067,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1181 u95 95),(R u109 Z2102 109),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z440 65),(R (R Z1364 u31 31) u59 59),Z2267,Z3335⟩,⟨(R u109 Z663 109),Z1649,Z2472,Z3704⟩,⟨(R Z967 u81 81),(R u34 Z1922 34),(R Z2748 u125 125),Z3916⟩⟩,⟨⟨⟨Z281,Z4113,Z281,Z281⟩,Z1213,(R u98 Z2158 98),(R Z3015 u114 114)⟩,⟨(R Z509 u66 66),Z1399,(R u109 Z2315 109),Z3491⟩,⟨Z777,Z1777,(R (R Z2616 u55 55) u59 59),Z3771⟩,⟨Z1021,(R (R Z1984 u47 47) u55 55),Z2793,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3978 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1083 18),Z2041,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4159,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1260 u17 17),(R Z2222 u123 123),(R u63 (R u61 Z3135 61) 63)⟩,⟨Z565,Z1438,(R u109 Z2361 109),Z3578⟩,⟨Z823,(R u98 Z1826 98),Z2680,Z3849⟩⟩,⟨⟨⟨Z172,Z4048,Z172,Z172⟩,(R (R Z1155 u31 31) u55 55),Z2060,(R u61 Z2919 61)⟩,⟨Z399,(R u18 Z1297 18),Z2252,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z612,Z1504,(R u127 (R u109 Z2420 109) 127),Z3642⟩,⟨Z949,(R u109 Z1887 109),(R u61 Z2718 61),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4074,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1187,(R Z2114 u97 97),(R Z2990 u50 50)⟩,⟨(R u65 Z447 65),Z1370,Z2271,Z3375⟩,⟨Z690,(R (R Z1657 u95 95) u128 128),(R Z2484 u128 128),Z3721⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z2753,Z3924⟩⟩,⟨⟨⟨Z293,Z4120,Z293,Z293⟩,Z1217,Z2166,(R (R Z3092 u59 59) u64 64)⟩,⟨Z520,Z1404,(R u109 Z2324 109),Z3498⟩,⟨Z791,Z1781,Z2624,Z3786⟩,⟨Z1051,Z2007,(R Z2804 u114 114),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4022,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1108 82),Z2045,Z2895⟩,⟨⟨(R Z352 u79 79),Z4163,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1267,Z2228,Z3177⟩,⟨Z592,Z1442,(R u109 Z2365 109),Z3615⟩,⟨(R Z827 u79 79),(R u98 Z1836 98),Z2690,Z3861⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,Z1162,Z2064,Z2946⟩,⟨Z403,(R u82 Z1322 82),Z2256,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z616,Z1515,(R (R Z2456 u47 47) u64 64),Z3670⟩,⟨Z953,(R u109 Z1898 109),Z2730,Z3903⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4078,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1192,(R u34 Z2134 34),Z2997⟩,⟨Z455,(R (R Z1389 u95 95) u123 123),Z2275,Z3399⟩,⟨Z701,(R u98 Z1735 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3756⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R Z2776 u50 50),Z3931⟩⟩,⟨⟨⟨Z300,Z4135,Z300,Z300⟩,Z1224,(R (R Z2193 u47 47) u59 59),Z3111⟩,⟨Z541,Z1423,(R (R u109 Z2328 109) u125 125),Z3525⟩,⟨Z795,Z1791,(R Z2641 u123 123),Z3792⟩,⟨Z1059,Z2011,(R u127 Z2840 127),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1121 82),Z2052,(R Z2906 u128 128)⟩,⟨⟨Z377,Z4167,Z377,Z377⟩,Z1274,Z2233,(R u61 Z3185 61)⟩,⟨Z598,(R u61 Z1456 61),Z2370,Z3619⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R Z2695 u114 114),Z3866⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4061,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1176 u95 95),Z2093,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z420 1),(R u82 Z1334 82),Z2261,Z3325⟩,⟨(R u109 Z651 109),(R (R Z1628 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3686⟩,⟨Z963,(R u34 Z1911 34),Z2739,Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1202,(R u98 Z2151 98),Z3004⟩,⟨Z489,(R (R Z1393 u95 95) u123 123),(R u109 Z2307 109),Z3452⟩,⟨(R Z720 u94 94),Z1746,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u82 Z1009 82),Z1958,Z2783,Z3937⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4139,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1228,Z2198,(R (R Z3118 u123 123) u128 128)⟩,⟨Z548,Z1427,Z2343,Z3542⟩,⟨Z815,(R Z1795 u97 97),(R Z2645 u123 123),Z3823⟩,⟨Z1069,Z2019,(R u127 Z2847 127),(R (R Z3965 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3975 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,Z2034,Z2859⟩,⟨⟨Z336,Z4156,Z336,Z336⟩,Z1233,Z2218,(R u63 (R u61 Z3125 61) 63)⟩,⟨(R Z561 u79 79),Z1433,(R u109 Z2357 109),Z3572⟩,⟨Z820,(R u34 Z1811 34),(R Z2671 u50 50),Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1151 u31 31) u55 55),Z2057,Z2912⟩,⟨Z391,(R Z1286 u81 81),Z2241,Z3220⟩,⟨Z608,(R (R Z1498 u94 94) u125 125),(R u127 (R u109 Z2411 109) 127),Z3637⟩,⟨Z936,(R u109 Z1880 109),(R u61 Z2709 61),Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4068,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,(R u109 Z2103 109),Z2965⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),Z2268,Z3337⟩,⟨(R u109 Z664 109),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2474,Z3706⟩,⟨Z970,(R u34 Z1923 34),(R Z2750 u125 125),Z3917⟩⟩,⟨⟨⟨Z282,Z4115,Z282,Z282⟩,Z1214,(R u98 Z2160 98),(R Z3016 u114 114)⟩,⟨(R Z510 u66 66),Z1400,(R u109 Z2317 109),Z3493⟩,⟨Z788,Z1778,(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨Z1023,Z2003,Z2794,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3979 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),Z2042,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z348 u79 79),Z4160,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1262,Z2223,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z585,Z1439,(R u109 Z2362 109),Z3579⟩,⟨(R Z824 u79 79),(R u98 Z1827 98),Z2681,Z3854⟩⟩,⟨⟨⟨Z174,Z4049,Z174,Z174⟩,Z1156,Z2061,Z2922⟩,⟨Z400,(R u18 Z1303 18),Z2253,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z613,Z1512,(R u127 (R u109 Z2422 109) 127),Z3651⟩,⟨Z950,(R u109 Z1892 109),(R u61 Z2720 61),Z3900⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4075,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1189,Z2117,Z2992⟩,⟨(R u65 Z449 65),Z1375,Z2272,Z3378⟩,⟨Z691,(R (R Z1658 u94 94) u128 128),(R Z2485 u128 128),Z3722⟩,⟨(R u18 Z986 18),(R u98 Z1938 98),Z2755,Z3925⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4121,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1218,Z2170,(R (R Z3093 u59 59) u64 64)⟩,⟨Z522,Z1406,(R (R u109 Z2325 109) u125 125),Z3500⟩,⟨Z792,Z1782,Z2627,Z3787⟩,⟨Z1053,Z2008,(R Z2805 u114 114),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1109 82),Z2046,Z2897⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,Z1268,Z2229,(R u61 Z3182 61)⟩,⟨Z594,Z1444,Z2367,Z3616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1837 98),Z2691,Z3862⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,Z1167,Z2068,Z2947⟩,⟨Z404,(R u82 Z1323 82),Z2257,Z3317⟩,⟨Z617,Z1516,(R Z2457 u47 47),Z3680⟩,⟨Z960,(R Z1901 u97 97),Z2733,Z3906⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4103,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1197,(R u34 Z2137 34),Z2998⟩,⟨Z471,(R (R Z1390 u95 95) u123 123),(R u109 Z2303 109),Z3417⟩,⟨Z710,(R u98 Z1736 98),Z2525,Z3758⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R Z2778 u50 50),Z3934⟩⟩,⟨⟨⟨Z310,Z4136,Z310,Z310⟩,Z1225,(R (R Z2195 u47 47) u59 59),Z3112⟩,⟨Z542,Z1424,Z2329,Z3536⟩,⟨Z796,Z1792,(R Z2642 u123 123),Z3800⟩,⟨Z1063,Z2013,(R u127 Z2841 127),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1126 u94 94),Z2053,(R Z2907 u128 128)⟩,⟨Z378,Z1277,Z2235,(R u61 Z3186 61)⟩,⟨Z599,Z1490,Z2371,Z3620⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1841 98),(R Z2696 u114 114),Z3868⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4062,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1177 u95 95),Z2094,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z421 1),(R Z1337 u94 94),Z2262,Z3327⟩,⟨Z652,(R (R Z1629 u31 31) u64 64),Z2465,Z3688⟩,⟨(R Z964 u81 81),(R u34 Z1912 34),Z2742,Z3913⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4110,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1210,(R u98 Z2152 98),Z3007⟩,⟨Z497,Z1394,(R u109 Z2309 109),Z3458⟩,⟨(R Z721 u94 94),Z1751,Z2594,Z3763⟩,⟨(R u82 Z1010 82),(R (R Z1979 u47 47) u55 55),Z2787,Z3938⟩⟩,⟨⟨⟨Z329,Z4140,Z329,Z329⟩,Z1229,Z2203,(R (R Z3119 u123 123) u128 128)⟩,⟨Z554,Z1428,Z2344,Z3543⟩,⟨Z816,(R Z1796 u97 97),(R Z2646 u123 123),Z3826⟩,⟨(R Z1070 u81 81),Z2020,(R u127 Z2849 127),(R (R Z3966 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
