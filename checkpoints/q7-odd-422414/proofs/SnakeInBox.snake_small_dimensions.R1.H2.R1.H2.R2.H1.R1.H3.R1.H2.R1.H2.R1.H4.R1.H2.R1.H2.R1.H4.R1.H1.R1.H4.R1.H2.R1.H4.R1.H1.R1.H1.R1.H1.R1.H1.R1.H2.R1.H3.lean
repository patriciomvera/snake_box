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
private def s2573715 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 128653330300956) (lf 155659) (lf 155659)) (lf 26941189349415) (lf 132505178595533) (lf 139104127639757)) (node (node (lf 96216999387271) (lf 123159664394326) (lf 96216999387271) (lf 96216999387271)) (lf 11363716797751741530132) (lf 119311441649815) (lf 1117027414004367540)) (node (lf 963870386017198226) (lf 12953542829) (lf 999920078253801626) (lf 3244331)) (node (lf 1008911880453062800) (lf 14564270217) (lf 57731273252903) (lf 3424615))) (node (node (node (lf 11208417415) (lf 2031736) (lf 11208417415) (lf 11208417415)) (lf 62125695688749) (lf 8265082710607389065360) (lf 16040911055)) (node (node (lf 97317584773257) (lf 131956428636256) (lf 97317584773257) (lf 97317584773257)) (lf 101717107957927) (lf 53332287348761) (lf 136904768684216)) (node (lf 7969822186296669536392) (lf 1135012671697354924) (lf 139103053766869) (lf 3522871)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 1908841) (lf 3424633))) (node (node (node (lf 5033271307) (lf 138550679928886) (lf 5033271307) (lf 5033271307)) (lf 106114751766673) (lf 133605361344659) (lf 1085498367919390896)) (node (node (lf 10403111059) (lf 136355683172466) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 136903762043081) (lf 1711436585663037532)) (node (lf 10805813403) (lf 1679561) (lf 9298167940976408625308) (lf 3162443)) (node (lf 12416524425) (lf 15906480269) (lf 1117024664621465768) (lf 105562780467216))) (node (node (node (lf 86321394720907) (lf 126456722931776) (lf 86321394720907) (lf 86321394720907)) (lf 102816619602099) (lf 16443449557) (lf 133605831098546)) (node (lf 1237015) (lf 136902151184553) (lf 1794139) (lf 3482023)) (node (lf 53328528744465) (lf 127007486173319) (lf 123710025179345) (lf 3539287)) (node (lf 837765199746654346) (lf 8781650092566125297862) (lf 131407411765419) (lf 117657945423896)))) (node (node (node (node (lf 1204363) (lf 1425454) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 114912858284177) (lf 139104396091565)) (node (node (lf 113811198697607) (lf 133055269191766) (lf 113811198697607) (lf 113811198697607)) (lf 16443154611) (lf 999917878962176198) (lf 66528306077785)) (node (lf 48932092846089) (lf 16980074677) (lf 68725987057755) (lf 3440943)) (node (lf 1482921) (lf 58829979639883) (lf 1612345298024710182) (lf 3244397))) (node (node (node (lf 1122313) (lf 131953073193006) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 47834460741651) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 128658296356966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 828762948696850582) (lf 66526963769429) (lf 1024059)) (node (lf 102814874558611) (lf 35737953509409) (lf 139103053766813) (lf 3408193)) (node (lf 819750800968704134) (lf 6241787981) (lf 66528037642281) (lf 3539321))) (node (node (node (lf 9597722763) (lf 119859250413626) (lf 9597722763) (lf 9597722763)) (lf 132504104607913) (lf 1089990970954113170) (lf 7852679267)) (node (lf 14161240211) (lf 101717107974297) (lf 123709622493337) (lf 16980484317)) (node (lf 121506572181645) (lf 1630279) (lf 14967070935) (lf 3440975)) (node (lf 1400875) (lf 1504246261309063182) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 95118293082253) (lf 136352327729216) (lf 95118293082253) (lf 95118293082253)) (lf 133602810945683) (lf 16443416725) (lf 68727597867061)) (node (lf 47832447000599) (lf 9150449853405433594024) (lf 122610379350219) (lf 3457297)) (node (lf 106113677893785) (lf 1035945575462789254) (lf 123709622460577) (lf 3408225)) (node (lf 7315234859) (lf 8781650092566125265038) (lf 1071986469458493610) (lf 128653061865496)))) (node (node (node (node (lf 4764917767) (lf 1687630) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 132506252353741) (lf 1135039063399170220)) (node (node (lf 927837190414786694) (lf 126458467762266) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482901) (lf 999917878962077846) (lf 1693419987324829752)) (node (lf 88520954929289) (lf 12953493661) (lf 53332555767837) (lf 3277107)) (node (lf 56628003282983) (lf 129207314784459) (lf 131407143526599) (lf 3457393))) (node (node (node (lf 92919001325703) (lf 113261912113206) (lf 92919001325703) (lf 92919001325703)) (lf 97318524526737) (lf 120410953392339) (lf 1657386792527724592)) (node (node (lf 3422724115) (lf 138553901154406) (lf 3422724115) (lf 3422724115)) (lf 101167352037526) (lf 53332287234073) (lf 876635)) (node (lf 120409073885339) (lf 1441187618644951072) (lf 123709890863261) (lf 3522881)) (node (lf 1384489) (lf 14832738507) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 8855301943827497320616) (lf 7852499029) (lf 134706483716307)) (node (lf 46731190542357) (lf 136902151184567) (lf 136904298930329) (lf 3162371)) (node (lf 1318945) (lf 118211393167559) (lf 1843297) (lf 3162451)) (node (lf 129204361732267) (lf 114912858300559) (lf 7181262891) (lf 136349106503696))) (node (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (lf 133603213598867) (lf 1540279456911474758) (lf 136905641320629)) (node (lf 118207768879251) (lf 3959840811) (lf 121510733373595) (lf 3391773)) (node (lf 123708011454621) (lf 14027399367) (lf 1013431976446263456) (lf 3514795)) (node (lf 11611234445) (lf 62127843434573) (lf 68727060930667) (lf 138548666662936)))) (node (node (node (node (lf 13355786375) (lf 1884262) (lf 13355786375) (lf 13355786375)) (lf 1071953480082833550) (lf 123709085524113) (lf 16175194287)) (node (node (lf 88520417992841) (lf 136354072559706) (lf 88520417992841) (lf 88520417992841)) (lf 1396146674501828646) (lf 66526426882133) (lf 136904835801273)) (node (lf 119307817394325) (lf 16980123805) (lf 123709890978005) (lf 3359031)) (node (lf 127005338443943) (lf 120410416439435) (lf 8781695141208057757862) (lf 3309941))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 133604958691475) (lf 132507057660081)) (node (node (lf 10134659219) (lf 138554169589866) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 119311441764505) (lf 2072701)) (node (lf 981870491076804746) (lf 106115288670369) (lf 8265136760400524181660) (lf 3260741)) (node (lf 15637749927) (lf 15906513101) (lf 136905372803241) (lf 1179664))) (node (node (node (lf 13624369291) (lf 113262583201856) (lf 13624369291) (lf 13624369291)) (lf 8855301943827363070096) (lf 14832804051) (lf 134156727894226)) (node (lf 117108525703317) (lf 106115288703129) (lf 9150593986187843240088) (lf 3293443)) (node (lf 35736342732817) (lf 118210990497927) (lf 1585320401054597152) (lf 3359063)) (node (lf 102816082649227) (lf 131405666967695) (lf 130307900334251) (lf 100065759117336))) (node (node (node (lf 43433863536651) (lf 133054732320846) (lf 43433863536651) (lf 43433863536651)) (lf 1482805) (lf 122610110882003) (lf 139104933028053)) (node (lf 118209782145171) (lf 12550758555) (lf 120410684874907) (lf 3260709)) (node (lf 123708011454609) (lf 14564335817) (lf 133606435250403) (lf 3309923)) (node (lf 15906250925) (lf 53331750412305) (lf 13429788191944845393964) (lf 105563585773596))))) (node (node (node (node (node (lf 141838208024582) (lf 133051376877596) (lf 141838208024582) (lf 141838208024582)) (lf 26941189316623) (lf 114912858316945) (lf 139104127639725)) (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 12416622771) (lf 122609976631495) (lf 1135041812513849524)) (node (lf 963870386017198214) (lf 12953542813) (lf 990912328639266970) (lf 3309867)) (node (lf 434221) (lf 15638012041) (lf 1612345848116297798) (lf 3457383))) (node (node (node (lf 13355901063) (lf 2064508) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 8855378520966094717072) (lf 16040911023)) (node (node (lf 114910844690577) (lf 133055940280416) (lf 114910844690577) (lf 114910844690577)) (lf 101717107957911) (lf 66526426882121) (lf 1024115)) (node (lf 7969822190145161576584) (lf 1135009372759752860) (lf 121510733455517) (lf 3522875)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 2885804043) (lf 105565599039546) (lf 2885804043) (lf 2885804043)) (lf 132504104607917) (lf 981902380739747986) (lf 1085498367650955440)) (node (node (lf 12013723795) (lf 138554706460786) (lf 12013723795) (lf 12013723795)) (lf 35737953542169) (lf 119311441666201) (lf 139104664527069)) (node (lf 10537361557) (lf 1745097) (lf 15101321435) (lf 3244363)) (node (lf 15637881001) (lf 1695823) (lf 1080992019110232232) (lf 113259361976336))) (node (node (node (lf 95117487743115) (lf 128655746220096) (lf 95117487743115) (lf 95117487743115)) (lf 100617462112403) (lf 14564368533) (lf 2007157)) (node (lf 30238247673875) (lf 136902151184537) (lf 6241869899) (lf 3514795)) (node (lf 53330676293657) (lf 127008023044231) (lf 123710025179297) (lf 3359067)) (node (lf 1053937981860438154) (lf 8191291231262545068174) (lf 129207851638955) (lf 119856968712216)))) (node (node (node (node (lf 9799024774) (lf 1490998) (lf 9799024774) (lf 9799024774)) (lf 1360112928808026126) (lf 132506252353743) (lf 139104127393965)) (node (node (lf 783705509597364358) (lf 136353804124246) (lf 783705509597364358) (lf 783705509597364358)) (lf 1515701) (lf 8191327264458147414166) (lf 1693419988130267224)) (node (lf 84628054252200188107210772) (lf 12550774941) (lf 53332555816989) (lf 3457327)) (node (lf 1482925) (lf 12175328519691929477130) (lf 131407277777123) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 136351119769646) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688721) (lf 63228026216531) (lf 62129722695729)) (node (node (lf 7674638256168252850316) (lf 131956831289446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101167352135846) (lf 53332287332377) (lf 942187)) (node (lf 120407060603027) (lf 175926222979120) (lf 139103322218709) (lf 3440961)) (node (lf 1035927981531660455) (lf 5436448781) (lf 136905372803303) (lf 3187075))) (node (node (node (lf 10403029131) (lf 123157785346106) (lf 10403029131) (lf 10403029131)) (lf 132503030800529) (lf 1744981) (lf 7852679251)) (node (lf 14161436819) (lf 136901614297269) (lf 136903762026649) (lf 139104597410012)) (node (lf 14832345237) (lf 47834058006599) (lf 14967070927) (lf 3457359)) (node (lf 58827831894059) (lf 1504246261309030414) (lf 7315742763) (lf 128652524994576))) (node (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 102816619585683) (lf 9003002018649834406036) (lf 13724936101522781667380)) (node (lf 47832446984211) (lf 9150418326558640242840) (lf 122610379350171) (lf 3522833)) (node (lf 123705863938201) (lf 1035945575865442438) (lf 1013431976714764496) (lf 3440993)) (node (lf 7315267629) (lf 8781650092016033906830) (lf 1062978719843958954) (lf 131951596797976)))) (node (node (node (node (lf 9597689991) (lf 1753174) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 123709085556881) (lf 16175194347)) (node (node (lf 927837190347636870) (lf 128657491050586) (lf 927837190347636870) (lf 927837190347636870)) (lf 2007221) (lf 999917328870719638) (lf 136905641238745)) (node (lf 101715631349911) (lf 16980123829) (lf 68725987057741) (lf 3309875)) (node (lf 56628540203047) (lf 120410282221707) (lf 131407143526567) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 117659958689846) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849709) (lf 133605092925651) (lf 1657386792259289136)) (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 66526963769369) (lf 876603)) (node (lf 120409073868947) (lf 12953526449) (lf 139103322218653) (lf 3547567)) (node (lf 11879653543) (lf 15906480331) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 8855234388183685070992) (lf 7852433429) (lf 134706483716275)) (node (lf 10182981059645284720658) (lf 101717107875993) (lf 136903761928345) (lf 3227907)) (node (lf 18143888220177) (lf 127007486189767) (lf 1585320401323098192) (lf 3293523)) (node (lf 102815948431499) (lf 122609573945543) (lf 131407546245347) (lf 138548129792016))) (node (node (node (lf 25839664226315) (lf 126457662455886) (lf 25839664226315) (lf 25839664226315)) (lf 837769598330101906) (lf 1540279456911474710) (lf 139104664576213)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 122610245066955) (lf 3522845)) (node (lf 106113677861009) (lf 14564270279) (lf 1013430876934635680) (lf 3539297)) (node (lf 15906218155) (lf 53331750412361) (lf 68727060930637) (lf 1277980)))) (node (node (node (node (lf 10134610055) (lf 1917034) (lf 10134610055) (lf 10134610055)) (lf 1071952929991475342) (lf 132505178546321) (lf 16040943847)) (node (node (lf 114909770817679) (lf 138553095848026) (lf 114909770817679) (lf 114909770817679)) (lf 1396146674501828630) (lf 48934106603545) (lf 136905574121688)) (node (lf 6789122479188201341064) (lf 16980025501) (lf 123709890977997) (lf 3424567)) (node (lf 100616656707719) (lf 129206509461643) (lf 1044962122311188646) (lf 3342709))) (node (node (node (lf 110512261243017) (lf 128655075131446) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783057) (lf 133605361377491) (lf 132506789224625)) (node (node (lf 10403094675) (lf 133057014022256) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 123709622509769) (lf 8389566573)) (node (lf 981886983751221386) (lf 106115221553312) (lf 9298167940976811344028) (lf 3293509)) (node (lf 12416589993) (lf 14027432077) (lf 132506789159081) (lf 95667175669776))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 16443416787) (lf 134156727894194)) (node (lf 810733705035423890) (lf 136902151184565) (lf 9150562459341049888920) (lf 3326211)) (node (lf 53328528777233) (lf 127007083520135) (lf 123710025212121) (lf 3424599)) (node (lf 129205167055019) (lf 122609439694991) (lf 130307900137643) (lf 102264782405656))) (node (node (node (lf 43433863536647) (lf 136353267253326) (lf 43433863536647) (lf 43433863536647)) (lf 3557187605) (lf 119311441748167) (lf 139104933028021)) (node (lf 118209782145159) (lf 102816351084699) (lf 999920078253867210) (lf 3309861)) (node (lf 864779649611399312) (lf 15638077641) (lf 15705358563) (lf 3342691)) (node (lf 1417357) (lf 62127843434513) (lf 139104396091627) (lf 113260167282716))))) (node (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 123709085573321) (lf 130307900154029)) (node (node (lf 113811198713999) (lf 128657222615126) (lf 113811198713999) (lf 113811198713999)) (lf 1482931) (lf 122609976631447) (lf 1135043461982617780)) (node (lf 963870385950048390) (lf 16980123835) (lf 999919527894007962) (lf 3326251)) (node (lf 160532187676712) (lf 8560262142083443769480) (lf 1612345848116297766) (lf 3506535))) (node (node (node (lf 13356032135) (lf 105564793733166) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 8855446076609772716176) (lf 16040714415)) (node (node (lf 6493974569610265067656) (lf 136354475212896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107859607) (lf 48934106505241) (lf 1024107)) (node (lf 7969822190145161560200) (lf 1135012671294636188) (lf 139103053766861) (lf 3350935)) (node (lf 127005338427527) (lf 1679437) (lf 62129454243913) (lf 3473785))) (node (node (node (lf 5033287691) (lf 113262180548666) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 1089988771796639890) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 66524816023577) (lf 136903762043033) (lf 16980549869)) (node (lf 10537361549) (lf 1745101) (lf 15101321431) (lf 3342667)) (node (lf 15637749897) (lf 44535523139655) (lf 1117020816129196200) (lf 119856431841296))) (node (node (node (lf 112710479093899) (lf 131954281152576) (lf 112710479093899) (lf 112710479093899)) (lf 133602945179827) (lf 16443482325) (lf 68727597867123)) (node (lf 47830433718291) (lf 136901614182553) (lf 12765561280206010400794) (lf 3547567)) (node (lf 53330676293649) (lf 963883583378350214) (lf 123709890961617) (lf 3318163)) (node (lf 1053944578930204810) (lf 8781587041621250719886) (lf 1071986469458690250) (lf 123155503644696)))) (node (node (node (node (lf 1105927) (lf 1523770) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 123709085573265) (lf 1080994218401956012)) (node (node (lf 927820697673220230) (lf 138552827412566) (lf 927820697673220230) (lf 927820697673220230)) (lf 12416622741) (lf 999917878962176150) (lf 1693419988130267192)) (node (lf 101715094462613) (lf 16980074669) (lf 68725718605853) (lf 3506479)) (node (lf 12081004712) (lf 120410416455883) (lf 128108608643239) (lf 3375473))) (node (node (node (lf 92918464454791) (lf 102266795671606) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446929) (lf 12470512453668838203410) (lf 1657386792527921232)) (node (node (lf 7674638256168252850312) (lf 133056342933606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167352135830) (lf 66526426865689) (lf 942171)) (node (lf 102814874558603) (lf 175926222979104) (lf 123709890928797) (lf 3473729)) (node (lf 1035923583082487942) (lf 7315628109) (lf 132506789404873) (lf 3244411))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 132504104607889) (lf 6241820755) (lf 7852679219)) (node (lf 7748434236364146507923) (lf 106115288719529) (lf 136904298930377) (lf 1958111)) (node (lf 14832345229) (lf 56630687948871) (lf 14967038159) (lf 3490127)) (node (lf 10994736881380184383498) (lf 1504245711217672206) (lf 59930564976683) (lf 131951059927056))) (node (node (node (lf 918828891648401546) (lf 117661569302606) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213631667) (lf 1761367) (lf 139104933028083)) (node (lf 47832446984199) (lf 9150449853405299277976) (lf 121510733439179) (lf 3277077)) (node (lf 106113677893777) (lf 1646665) (lf 1013431976714764448) (lf 3473761)) (node (lf 11879686315) (lf 1712209) (lf 1071985919098699946) (lf 133051108442136)))) (node (node (node (node (lf 10134560903) (lf 1785946) (lf 10134560903) (lf 10134560903)) (lf 1071953480082866342) (lf 132505178579089) (lf 16175194343)) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 16443154581) (lf 1777753) (lf 136905641238713)) (node (lf 119307817394327) (lf 12953428125) (lf 53332555702301) (lf 3326259)) (node (lf 100617059377319) (lf 129206375243915) (lf 1071984270166999238) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 119858981978166) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783081) (lf 118211795902611) (lf 132507057856721)) (node (node (lf 5570224147) (lf 133056611369066) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 123709622509781) (lf 745531)) (node (lf 120409073868939) (lf 12953526433) (lf 139103053717661) (lf 3178821)) (node (lf 12416524455) (lf 13758980237) (lf 128108608430249) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 8855301943827497320592) (lf 102762974726248130400632852) (lf 134706483585203)) (node (lf 86321931657363) (lf 136901614297257) (lf 9150593986187843240136) (lf 3260675)) (node (lf 35736342732825) (lf 113812943986823) (lf 1585320401323098144) (lf 3342675)) (node (lf 129205167038635) (lf 131405666967751) (lf 131407546245323) (lf 85772107743256))) (node (node (node (lf 25839664226311) (lf 128656685744206) (lf 25839664226311) (lf 25839664226311)) (lf 1089971177462849682) (lf 1540279456911376406) (lf 139104664576181)) (node (lf 118207768879239) (lf 12550824107) (lf 122610245066907) (lf 3178789)) (node (lf 123705863905425) (lf 15638012103) (lf 1859683) (lf 3162467)) (node (lf 1450157) (lf 62127843434569) (lf 68727060930605) (lf 100066027552796)))) (node (node (node (node (lf 11208351879) (lf 1966192) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 132506252353681) (lf 16040943823)) (node (node (lf 97316510998665) (lf 126458870415456) (lf 97316510998665) (lf 97316510998665)) (lf 1396146674501730326) (lf 53332287348809) (lf 136905574121656)) (node (lf 7969714099905612644488) (lf 16979959965) (lf 139103322218715) (lf 3473719)) (node (lf 127005875314855) (lf 129207314768011) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 131953610063926) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607919) (lf 120410953375891) (lf 1085498367919587536)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 136904298930391) (lf 8389566557)) (node (lf 10478164982626875818004) (lf 696397) (lf 9298167940976811278492) (lf 3342661)) (node (lf 11879653513) (lf 15906611405) (lf 136904835670185) (lf 100065222246416))) (node (node (node (lf 7453250302387237781643) (lf 119859653066816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30240126951443) (lf 14295916693) (lf 134156727763122)) (node (lf 954862087250813074) (lf 136901614280857) (lf 9150593986187843141784) (lf 3350935)) (node (lf 53330676293661) (lf 127008023109831) (lf 123710025212113) (lf 3473751)) (node (lf 129204361715851) (lf 122609439662223) (lf 131407411962059) (lf 105563317338136))) (node (node (node (lf 96216999387275) (lf 138552290541646) (lf 96216999387275) (lf 96216999387275)) (lf 7852171315) (lf 119311441748119) (lf 136905641074869)) (node (lf 819738705199775878) (lf 102816283967642) (lf 8191345281055680184474) (lf 3326245)) (node (lf 1008894837687255184) (lf 14027399305) (lf 16242229475) (lf 3359079)) (node (lf 1941677) (lf 62128917192721) (lf 132507057873101) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 1360113478899417102) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 113811198697611) (lf 131955757547606) (lf 113811198697611) (lf 113811198697611)) (lf 12148170901) (lf 118211661586583) (lf 2039929)) (node (lf 1253401) (lf 12550840477) (lf 1810525) (lf 3359023)) (node (lf 1417385) (lf 1663051) (lf 1612345848116068390) (lf 3539303))) (node (node (node (lf 7305658333200028598407) (lf 113261375242286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 1728595) (lf 8855513644349823500462)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 100617327796375) (lf 66526426882073) (lf 1024091)) (node (lf 1269787) (lf 1581121) (lf 121510733389981) (lf 3375425)) (node (lf 127005875298439) (lf 6241755211) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 5033517067) (lf 117660227125306) (lf 5033517067) (lf 5033517067)) (lf 106114751733905) (lf 1089990970819895442) (lf 1990771)) (node (lf 12013756563) (lf 106115288719541) (lf 136904298930389) (lf 16980549853)) (node (lf 14832378013) (lf 14228750536) (lf 15101321423) (lf 3359055)) (node (lf 8560118009301034123400) (lf 1504246261309063238) (lf 1117024664621220008) (lf 123154966773776))) (node (node (node (lf 112711552835723) (lf 133053792796736) (lf 112711552835723) (lf 112711552835723)) (lf 133603213615283) (lf 14832803989) (lf 68727597867093)) (node (lf 30238247673863) (lf 7084382990303170461848) (lf 122610379350227) (lf 3244301)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 123709890961569) (lf 3375457)) (node (lf 1417261) (lf 8781650092566125297806) (lf 1071986469458690218) (lf 126454038577176)))) (node (node (node (node (lf 1543626759) (lf 1572928) (lf 1543626759) (lf 1543626759)) (lf 131403519221931) (lf 132505178595473) (lf 1135037413930401964)) (node (node (lf 927837190414786698) (lf 123159932829786) (lf 927837190414786698) (lf 927837190414786698)) (lf 16443187381) (lf 972895731106496662) (lf 1693419988130136120)) (node (lf 119307280507029) (lf 16980074653) (lf 68725987057749) (lf 3522863)) (node (lf 1368103) (lf 129206509478091) (lf 128108608413863) (lf 3441009))) (node (node (node (lf 110510650499207) (lf 105565330604086) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783085) (lf 12470512453668972421138) (lf 1657386792527921200)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828762948696850582) (lf 66526963769417) (lf 942139)) (node (lf 120407060603019) (lf 175926222913568) (lf 139103322218701) (lf 3506497)) (node (lf 1035927981128999046) (lf 14027432139) (lf 132506789404841) (lf 3391869))) (node (node (node (lf 13624254603) (lf 128655343566906) (lf 13624254603) (lf 13624254603)) (lf 7084346957107568115856) (lf 7852433491) (lf 7718330419)) (node (lf 29139004497941) (lf 106115288719513) (lf 123709622395033) (lf 1949918)) (node (lf 8117288054694580748428) (lf 12027736546106405347334) (lf 1008928926708973774) (lf 3539279)) (node (lf 102816082665643) (lf 122609573945547) (lf 7181459531) (lf 133050571571216))) (node (node (node (lf 918828892453707914) (lf 119860592590926) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945163411) (lf 48934106488855) (lf 136905641320661)) (node (lf 100615582834835) (lf 1531963) (lf 121510733439131) (lf 3522841)) (node (lf 123705863938193) (lf 7047094345) (lf 1013431976714698912) (lf 3490145)) (node (lf 1417387) (lf 53331750412365) (lf 1941613) (lf 136349643374616)))) (node (node (node (node (lf 11208302727) (lf 1835104) (lf 11208302727) (lf 11208302727)) (lf 1071953480082866318) (lf 132506252353737) (lf 16175194319)) (node (node (lf 82209907429036952849072136) (lf 133055537627226) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1499191) (lf 53332287348821) (lf 136905641107641)) (node (lf 101715094462601) (lf 16980123821) (lf 68725987057693) (lf 3424565)) (node (lf 96218610196615) (lf 129207314800843) (lf 1071984270166999206) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 97318524493969) (lf 133605361361107) (lf 132507057856689)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 136903762043093) (lf 13946297028757492023354)) (node (lf 837755303000948874) (lf 12953460897) (lf 139103053652125) (lf 3227973)) (node (lf 11342766217) (lf 14832771277) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 8855301943827497287824) (lf 14564368595) (lf 133605898215603)) (node (lf 99516339658901) (lf 136901614297241) (lf 8265118743802991411352) (lf 3285391)) (node (lf 53328528777241) (lf 127008023060679) (lf 1585320401323032608) (lf 3391829)) (node (lf 129204227498123) (lf 122609573945487) (lf 130307900334283) (lf 1245208))) (node (node (node (lf 43433863553039) (lf 131955220676686) (lf 43433863553039) (lf 43433863553039)) (lf 1089973376486105234) (lf 1540278906820018198) (lf 134706483601589)) (node (lf 118209782161559) (lf 12550824091) (lf 122610245001371) (lf 3227941)) (node (lf 123708011454617) (lf 13490512009) (lf 194621209395299) (lf 3228003)) (node (lf 11879686285) (lf 62128917192783) (lf 13429734148749316948012) (lf 102265050841116)))) (node (node (node (node (lf 13355835527) (lf 1982578) (lf 13355835527) (lf 13355835527)) (lf 35737416622125) (lf 8855446076609906966728) (lf 16040943791)) (node (node (lf 114910844559501) (lf 128657893703776) (lf 114910844559501) (lf 114910844559501)) (lf 1396146124410372118) (lf 66526963769431) (lf 136905573990584)) (node (lf 7969822190145161576596) (lf 864793395117523100) (lf 123709890977949) (lf 3506487)) (node (lf 127004935774343) (lf 981897982156300426) (lf 1071983720075411622) (lf 3375481))) (node (node (node (lf 1006739467) (lf 136351656640566) (lf 1006739467) (lf 1006739467)) (lf 132503030849681) (lf 133605092909203) (lf 1085498367919587504)) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (lf 66524816023607) (lf 123709622509721) (lf 8389501021)) (node (lf 10478164982626875817996) (lf 178126521466952) (lf 9298154428528259072156) (lf 3162439)) (node (lf 15637815465) (lf 14832738445) (lf 1117024664621465800) (lf 102264245534736))) (node (node (node (lf 9887797121270329483274) (lf 123158187999296) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11289920815357093109778) (lf 14832836821) (lf 1099011914909499570)) (node (lf 954862087519248530) (lf 106115288604825) (lf 9150593986187708924056) (lf 3449251)) (node (lf 35736342700049) (lf 118211393151111) (lf 123710025212065) (lf 3490135)) (node (lf 129205167022219) (lf 131405532684431) (lf 131407411962027) (lf 113259898847256))) (node (node (node (lf 113809185431691) (lf 119861129461846) (lf 113809185431691) (lf 113809185431691)) (lf 7852204085) (lf 122610110881943) (lf 139104664330421)) (node (lf 963853893275631750) (lf 12953542837) (lf 999920078253867162) (lf 3162411)) (node (lf 1008911880453062808) (lf 15638143177) (lf 16242262243) (lf 3408231)) (node (lf 1433647) (lf 123709085573325) (lf 132507057873069) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2092463c43b0911 0x1f02412c22b045a 0x1eee41287bb0452 0xd1a412c3f7078d) (w 0xdc41f348c986f2 0x3d400548cb87d6 0x233e3dd8632919b 0x1c9c468c7b30ef9)) (q (w 0x22742d188a491a7 0x168c25987e691ab 0x23663d9872691af 0xf9a46dc0530115) (w 0x1b843d248dd8806 0x1cc246fc7830d1a 0x12cc3eb47318dca 0x2082471c82111c3))) (q (q (w 0x1e8c3d048e58b46 0x1a34474c72b11cf 0x1e843d1878e91d7 0x137a477c63311db) (w 0x15e42ca48f186f2 0x23d621f800a91e7 0x1c1a47bc4c3068d 0x1e8c3b548f98f66)) (q (w 0x15643d0c7a111f7 0x1a2a47fc68f11fb 0x1ecc3cf49018b46 0x24163d987669207) (w 0x160c483c8d10f3d 0x1ee2484c5a31202 0x1bea485c81d07fa 0xcfc0c2873b0eca)))) (q (q (q (w 0x1e0e37087828df7 0x243615981b50559 0x1c62383c8d90e0d 0xe5c27d48d99206) (w 0x237e46f8584921f 0x171a488c37b0b8d 0xebc46449138372 0x1e3248bc3e9122b)) (q (w 0x10241a349198f66 0x9bc15644038806 0x1cdc3ce87888813 0x86a48dc33f0bf2) (w 0x64c102491d83b6 0x3cc0d082b0923f 0x248e32885e49243 0xcc2492c8f90f19))) (q (q (w 0x1ad440a49278452 0x2032495c80d1253 0x1242496c80903b6 0x1acc424492f81ea) (w 0x245c1f549318d62 0x233e2d188ce922f 0xa62499c2710015 0xa3c3424935857e)) (q (w 0x8942d4862e926f 0xdc41bc8490844b 0x24e648c877c8b53 0x17fc10b80550bd1) (w 0x9ca49dc1d10466 0x1474435493d8506 0x18f249fc85d10be 0x115c48a49418bf6))))) (q (q (q (q (w 0x13fc2b6856f1287 0x1a824a2c5430a02 0x19b432e4947898a 0x252e16c818c9293) (w 0x1dba4a6c2d30235 0x2546397894f8ee2 0x1e4c3a549538aae 0x2556124833a8e97)) (q (w 0x1d324abc4170ae1 0x2566386874d8ee2 0x2a36fc6df0e35 0x2a38dc12b025e) (w 0x1d8a094c129025a 0x1a9c42b47638f66 0x1c6c424495b9092 0x10141a3495d8252))) (q (q (w 0x15c4297852b12bf 0xd741f049618ada 0x257e28d895e92c7 0xd1c29783ff0add) (w 0x151c4b084cf0992 0x14bc295834692cb 0x252e16f894a92cf 0x25a6292838d0a01)) (q (w 0x85247bc4b911ed 0x2544197496b8346 0x25be220800a92db 0x1b843854971873a) (w 0x25ce39682090e17 0x1c624bac3ff068d 0x23a434749778f66 0x25ee4bb872692f3)))) (q (q (q (w 0x1b8c38f497d853a 0x15bc48a84fa8dc7 0x1d6a4bfc5430a3a 0x1ecc3ac49818f46) (w 0x1e5a4c2c79f1307 0x1c3a4c3c6330dca 0x262e10489898dca 0x11d44c6c9810e91)) (q (w 0x68c159498f8796 0x264e29283469323 0x205c4cac49f1041 0x26664c18766932f) (w 0x6323d7c7b10f5d 0x6fc34e499b8372 0x217c15f88a4933b 0x8bc0c6499f906e))) (q (q (w 0x97c36b87109343 0x1cd419f46d78df2 0x268e16f818c8df3 0x1b760c286dd0df9) (w 0x140237ec75908e9 0x19b434f47598732 0x268611a89a0934b 0x1a7c35086711335)) (q (w 0x82447c87669337 0x26a60ec800a934f 0x8524d5c43d0919 0x76c2f449ad83b6) (w 0x26c631286ce935f 0x196a4d9c3990015 0x15e42f349b58cda 0x26e64b9832e936f)))))) (q (q (q (q (q (w 0x1d1a4ddc5470d9d 0x26fe3b389bd8f66 0x259a4e0c49508e9 0x270e411881d082e) (w 0x19024e2c66d0d35 0x16bc2ce49c78c0e 0x6fc0c649c98332 0x7d434f86a10526)) (q (w 0xb3c0bb833b09a2 0x119c0a580de9397 0x1ad444949cd8522 0x2732498c931109e) (w 0x263c40849cf8172 0xe6427d498f9026 0x68c311859c93a3 0x27560d1821a93a7))) (q (q (w 0x1aa440f826d1019 0x161a4ebc8230d46 0xa1c06f49d98b46 0x2776293814e93b7) (w 0x21c4efc1d9042d 0x12e421a848c93c3 0x18fc1bd85c4886b 0x8d410c49e38c82)) (q (w 0x9ac15649e5832a 0xdfc32149e781de 0x1b843c849e986f2 0x1642f4857e93d7) (w 0x229c286888e93db 0x7f42f449ef8ffe 0xee430849f183de 0xd0c1a2842493e7)))) (q (q (q (w 0x23b6476869093eb 0xbaa4fbc36107d1 0xcc2175c1870316 0x14c05249f9844e) (w 0xee430749fb809a 0xba24fec6430c7e 0x93a4ffc1870316 0x6d40d54a018376)) (q (w 0x280e03f800a8357 0x190440e4a058106 0x28261af83ea940f 0xc8a505c1c30709) (w 0x7b40c64a0d8516 0x28460dd818c941f 0xbf4509c1ef03c5 0x1b463d586d0942b))) (q (q (w 0x208250bc4b30d1d 0x118c06f46658cca 0x2866393832e88c7 0xcba332c6651045) (w 0xda250dc2070e0e 0x8c1f44a1d86e2 0xa7446c8690943f 0xfac50e83e691b3)) (q (w 0x8640f681e4943b 0x11642a04a218436 0xaf415f87ee9447 0x289e2f8881c944b) (w 0x2a514c407068d 0x1b943914a2b8182 0x1c8e160868e8dcb 0x162250bc2c1142d))))) (q (q (q (q (w 0x1642f64a2d8326 0xe5c1f54a2f80ae 0x14c02a85ec9463 0x28d615f83309467) (w 0x28de1fe822b0c65 0x179a51cc5a30d21 0x24643a34a3b8bf6 0x1cb251ec6331233)) (q (w 0x198c36546e18dc2 0x1b863708790947f 0x203a3c8c5fb0d95 0x91c0c64a41857e) (w 0x264a522c3131487 0x291e27d89938a42 0x2926099843d0a09 0xa6a525c4610d01))) (q (q (w 0x293e1968a4d92f6 0x13fa51fc5ef147d 0xa4c3654a518266 0x7bc0fa821694a7) (w 0x295e0d9821694ab 0x296636582930d01 0x111252dc28504e5 0x18e43064a5d88b6)) (q (w 0x29862d6863c94bf 0x1d42531c1930531 0x1eac3a047518f56 0x257e28c895e8e83) (w 0x2ba532c40b0ad5 0x89c3e64a678702 0x7fc11488299052 0x20a63dd882894d3)))) (q (q (q (w 0x21a2535c9830f19 0x10ec2824a6d8582 0x1e063d1878094df 0x29c6310835d07d5) (w 0xd1a4b1c62112c5 0x117c1a34a738a36 0xedc2d4848d14eb 0x1d1e481874694ef)) (q (w 0x1712481c9430921 0x250e31e8641037e 0x29e625a84bb068d 0x124a53dc1f5063d) (w 0x13341a34a7d86be 0x2a060c382ec94ff 0xd1a541c9070b09 0xa3c3414a8588b2))) (q (q (w 0x29ca543c69b0d42 0x61c12a4a898a32 0x1684350425584ae 0x1a7c0e185c284af) (w 0x6fc3504a8b8d36 0x25d62028974951b 0x6b2387c9870e1d 0x2a3e1568987836a)) (q (w 0xf542444a918566 0xa2c19d43d58ae2 0xc36887349527 0x187c2bd46d1867e) (w 0xa4c3424a958c46 0x196a54cc6c7152f 0xc0c29f4a9b952a 0x105c1a34a9d860a))))))) (q (q (q (q (q (q (w 0x2a862ba865a953f 0x15b2551c26d0565 0x136c552c571076e 0xbf2553c341068a) (w 0x7d419d4aa984da 0x15bc1bc856c9557 0x2abe23086ca955b 0x1a6a558c1930fcd)) (q (w 0xa4c1924ab38b7a 0xdcc1b24ab58d8e 0x2ae64b68554956f 0x14ee29d83450a79) (w 0x1e5229ec3fd0ab1 0x6d40c64abb8ee2 0x2afe21d848c957b 0x2b0629283910a01))) (q (q (w 0x1962497c8f7125d 0x10dc27f8ac388ca 0x18741cb83e0958b 0x2b262508554958f) (w 0x2b2e2de84c10d35 0x2b3634d81c30d3d 0x2b3e24983730919 0x612568c97b0661)) (q (w 0x1b5e13e864d0dae 0x1ad445d843b1129 0xefc0544ad38d5e 0x186c4db4ad5876e) (w 0x3e407d800a936f 0x2b66230868495af 0x2b6e28283b109fd 0x2b7606382f7026d)))) (q (q (q (w 0xab256fc26d0cc1 0x104c2b7426384c6 0xdc42ce4ae182f2 0x1641d04ae386f6) (w 0x632572c4ff09f6 0x19543404ae783fa 0x25e41964ae98512 0x15b40b7842295d7)) (q (w 0x2bb61a283430ad6 0x11d4577c9990ab1 0x133c264834695e3 0x29fe2638a7e95e7) (w 0xe8254fc411153d 0x23f43484af580b6 0xf247ec5a30966 0x2bde05780ab0026))) (q (q (w 0x2be62a6835d0925 0x295e3128a570435 0x2bee02c805107cd 0x1dba57ec6010bc9) (w 0x9b432d476f9576 0x15644df83c69577 0x1b8e371875e95ff 0x17fc0c64b018536)) (q (w 0x2c16170818c9607 0x1d6e3ad88fb0aa9 0x2aa247dc3f70c59 0x16bc2cb4b0783be) (w 0x1562585c19d1613 0x91c19d4b0d87e6 0x2c460d981ac961f 0x1bf2589c1f303c1))))) (q (q (q (q (w 0xad457546fd8f66 0x66c16982b08f67 0x1cf639e833e962b 0x2c2258bc02b0235) (w 0x2c260c68611033e 0x259238cc9050e31 0x7cc2f64b1982ee 0x58c5784b1b8c22)) (q (w 0x1dc43af4b1d81d2 0x1dc60ef89328ebf 0x1dcc58fc7310659 0x1c8639987209643) (w 0x2c8e24480230919 0x2c961f3801f07c1 0x29f41af801b07d5 0x18b43b78552964f))) (q (q (w 0x209448c862c9653 0x1c8414f4b2b87ee 0x2c8c1b38488965b 0xf845928368965f) (w 0x15341b483e49663 0x12f42b54b338d9a 0x2cde01081ac966b 0x2cda59cc2ab055a)) (q (w 0x2cde15582ad0312 0x19aa535ca6b08e1 0x1874598427f84fe 0x2cf622d8a8a9677) (w 0xcfc3ba87ab0e69 0xb540c647358aee 0x2cfe2d185828eeb 0x11ca5a0c1bb0561)))) (q (q (q (w 0xaaa5a1c76b1302 0x6d43504b45859a 0x6325a3c5b30b2e 0x6325a4c3470c0a) (w 0x6742cb4b4b8506 0x99432d4b4d8b66 0x1cdc19f4b4f8ce2 0x165c01283648e6f)) (q (w 0x167a5a9c59516a3 0x244c2cf4b5586c2 0xbd413949138b2a 0x2d662d5869a96af) (w 0x19825adc66d0d95 0x146c27d4b5d8bbe 0x6e42e14b5f8722 0x11d44cc855296c3))) (q (q (w 0x1cee39d833e96c7 0x196433082890d09 0x7ae0f5891a96cb 0x1a1248dc7a10d15) (w 0x190259bc937166e 0x12f45974b67882a 0x2dae0f681e096d3 0x1412271c4e30791)) (q (w 0x184c4a14b6d826a 0x2dc606c846a96df 0x15525b9c5210d95 0x16c1cf4b759642) (w 0xcb25bbc5e70bca 0x2dee3488b7991d2 0x19cc5bec52b0d95 0x1df6482877c96ff)))))) (q (q (q (q (q (w 0x18ca482c2430319 0x117c2b84b8187da 0x14644874b838ade 0x2e1e2d0863e970b) (w 0x20925c4c9670d95 0x7bc0f04b8b869a 0x151c5324b8d85ea 0x2e3e061800a94cb)) (q (w 0x11c25c8c35d0911 0xb145754b93930a 0x2e5e15e8330972b 0x2e6615680210555) (w 0x276a5cdc2d10d3d 0x152c4b440bd817a 0x276e2a48a6e92d3 0x20a24b1c54d12c5))) (q (q (w 0x119454c4829864e 0x2a662a28b3494df 0x278221ac0f10869 0x152c4e849e18c4a) (w 0x29f62a68a7c93a3 0x243a58ac0f31629 0x186449d490f8a96 0x25862a389609277)) (q (w 0x2c72576c52d15d9 0x1b640014b1d8942 0x1b6e36d80028db3 0xa369c6d30005) (w 0x1bd40c240038daa 0x61637b81848dab 0xcfa140c7170501 0x1d5c22a433f8e72)))) (q (q (q (w 0x1ade3d686b688ab 0x1152378c7b10de1 0x1e8c14044558f62 0x1ba63c986e88503) (w 0x1bba375c7330dd5 0x1ccc37946ef8e66 0x1bd63d5873e8de7 0x1dda37bc7ab0dfd)) (q (w 0x1e7436946ff8f3a 0x6163ce81848da7 0xa38bc79d0e6d 0x1e2c19f40038f16) (w 0x1cce3b28752867f 0x1cea36cc7650db1 0x1c9438247378eca 0x1c5639287148e0b))) (q (q (w 0x2ba236dc7250db5 0xee452f472588b6 0x1cee02b89ec8e73 0x9ca39fcb931201) (w 0xd8c2214753834e 0x6b23abc0cb0016 0x7c1b34017802e 0x1dde0fa818c8ecb)) (q (w 0x1e2e00380c51521 0x1e4e00480c91429 0xcbc3cec6e10c61 0x1eae124818c8f47) (w 0x1eb6347898508e5 0x2cc23d5c2430f55 0x26341e647b1871a 0x250e3038942931b))))) (q (q (q (q (w 0x19824f6c4591585 0x1b3a52fc65b08b6 0x1541d14ac38c2a 0x183a574c3e907c2) (w 0x183e31e864303f2 0x2df459ac1fd0c19 0x2e4e062844296fb 0x19725cec0cb0885)) (q (w 0x1b6c3bd4b9f8d0a 0x2e860b7856e8ef7 0x1a425d1c5310826 0x2e9e1988ba591d2) (w 0x190431e821d0b42 0x2a8612d8aa09753 0x93a5d5c1a70015 0x18f432085af03ea))) (q (q (w 0x124a5d6c6150c0e 0x6cc1554baf95ae 0x284e5098aa89763 0xf1a3d6c0e90f59) (w 0x17925d9c62d1232 0x7cc3084bb58bde 0x2ee60748472976f 0x1eb25ddc01d0015)) (q (w 0x17ec5bb47ad8582 0x2efe58f8760977b 0xf1a5e0c0f30015 0xc440c64bc38e9a) (w 0x17d42f986fa978b 0xcec0fa82528df7 0x2f1e30e86ce84a7 0xa2c0c64bc98a8e)))) (q (q (q (w 0x2cd659a86ca9797 0x19e43654bcd8cf2 0x109c1c384fa979f 0x2f4e2ff863e97a3) (w 0x2f5619886e10c65 0x1e2a5ebc34d0b05 0x7c249478b8196 0x2f6e1d885e497b3)) (q (w 0x11c25eec15d1571 0x14dc1a34bdf9332 0x1cc43a745378a6a 0x117c5574be1865a) (w 0x92c122818c955f 0x2f965578a5897c7 0x111a5f3c1630659 0x2fa62488489018a))) (q (q (w 0x16522fbc7890bed 0x15fc2ca4beb8b5a 0xdd41b8863c97db 0x19041bd863e97df) (w 0x2fce399877897e3 0x2d92479c61b11e5 0x15e42f24bf58af2 0x1a425fcc61b17ef)) (q (w 0x10cc32c427f84fe 0x9fc3454bfb8ce6 0x2ff633a865a84ff 0x2b925ffc19d0561) (w 0x1b6a600c6cd0c26 0xf2c1e38045001e 0x11d405a842c9807 0x300c3aa4c0588e2)))))))) (q (q (q (q (q (q (q (w 0x11c423a80b5085a 0x1d56132818c816b 0x1792603c1b30319 0x124a604c5fd0722) (w 0x30361b18c0b81ea 0xf2c1e380450715 0x30461da80a6981f 0x7aa4a0c6131281)) (q (w 0x168c3168633075a 0xeb64a8855483d7 0x1402609c12f13b5 0x71a60ac135073a) (w 0xe742814c17806a 0x2f40904c19826a 0x167c1ba85969837 0xbf418681e2983b))) (q (q (w 0x3086363865c983f 0x1e42611cb430aa9 0x248e30985fb1246 0x15e45fb83b116ed) (w 0xbf41428274984b 0x30a65f78488984f 0x30ae1bc837f1281 0x30a630985fb1852)) (q (w 0x30b607a80f10015 0x1112617c0d50199 0x2d7c618c5010192 0x150c1a2851b0722) (w 0x30d654f856e9867 0x30de1cf80090885 0x11c261cc34d08e1 0x32c3c94c3b884e)))) (q (q (q (w 0x17940ea86108f27 0x273c0924c3d8bda 0x17cc31649cf8246 0xdc45f44c3f87e2) (w 0xd640054c418686 0x311613682aa9887 0x2e406f4c47831e 0x632624c123024a)) (q (w 0x2bd417e4c4b861a 0x313628b855695eb 0x313e2938523068d 0x2eda628c24d0675) (w 0x2ede2f285ed077a 0x303c3a0c7410df1 0x31561ac849098a7 0x6a262bc24d0c81))) (q (q (w 0x31662cb8595004a 0xacc158828304ed 0x317624a869e98b7 0x179262fc61b0d9d) (w 0x12dc1a34c618bfa 0x15c0f04c638982 0x143c24b855298cb 0x16541b98b5298cf)) (q (w 0x134c265834698d3 0x31b630986ce98d7 0x2322637c2e30675 0x2cba464c45f076e) (w 0x52c0924a85950a 0x31ce2fe863c98e3 0x13ea63ac1f51421 0xb940c64c319862))))) (q (q (q (q (w 0x31e6300834698ef 0x13fa63dc2e30d41 0xb2c34e4c7d8256 0xe4457e4c7f8cf6) (w 0x3206099800a95fb 0x2b0430082f90bd5 0x320e57e86cd0722 0x1b3c642c61b0af9)) (q (w 0xdec5434c879906 0x1b6c3a24c898686 0x2ed61c38bb49917 0x1a7a646c26b0565) (w 0xa4c3414c8f8596 0x324e5a3818c9923 0x16cc64ac2d50d41 0x18fc0dd86a0992f))) (q (q (w 0x32662fd86130b72 0xb9464dc0350245 0x327e2d08940993b 0x32862e181890d05) (w 0x632651ca9f1281 0xab40ce8ca584c2 0x8c55b4ca78562 0x10ae2158c389953)) (q (w 0x323a639ca9f18e5 0x2b340c64cab8ce2 0x32be2208660995b 0x13ea658c99316b5) (w 0x2d6a659c3bd0766 0xc545e24cb58a4a 0x32de1d08502978b 0x10ec2a48cb318c5)))) (q (q (q (w 0x32e61db83469967 0x32ee33882670cb9 0x32ce6318cb31969 0xcf42148c8b0715) (w 0x2d42388045001e 0x26f44c188250796 0xfdc2a98b630ece 0x11603480a4801f)) (q (w 0x2d8e5ad830f0a71 0x196a645c28b1895 0x2ce25cec659173a 0x9741404cb584da) (w 0xa0600280fc84bb 0xd1a65ec1bf0b85 0x115c4874cbf8bfa 0x19f633e869e9983))) (q (q (w 0x330e1a186791515 0x6b2662c45b068d 0x1902663c5b90b56 0x11c2664c5ff048a) (w 0x116c487475b8eb6 0x12845dc4ccb88ca 0x2f365e683469773 0x2f3e4c98bcf068d)) (q (w 0x31da666c3090319 0x313c2804c7785ba 0x11c4008834e999f 0x180452c401188e6) (w 0x14c1f3434f868e 0x334630e839b0bda 0x17ec6158aaf09a9 0x330622f8cc099a7)))))) (q (q (q (q (q (w 0x318630e838f18c1 0x6323d0c7a10aa9 0x9045224cd58626 0xc5c66a4a458676) (w 0x33661a1853899af 0x2a66dc1731489 0x337e0998cdd826a 0x29d2670c439068d)) (q (w 0x4d45834ce38762 0x10fc07c848c99cb 0x1104099850499cf 0x23761c788dc99d3) (w 0x2cea514c4011451 0xd1a59dc341071e 0x33ae2fd8c2b155e 0x33b61a0834509a9))) (q (q (w 0x1e62677c27105f9 0x1dbc2ac4cf18e6e 0x156267ac62d19e7 0x110463e4cf7893e) (w 0x69c1b0859c98fb 0x33ee22b844699f3 0x153424880c51721 0x11845c84cfd86ba)) (q (w 0xdfc4894cff88b6 0x246c2ac49138b2a 0x3406147818c9237 0x340e1a2860714b1) (w 0x16cc682c2e50d41 0x34261dc83469a0f 0x14f43b7c76f0c65 0x3a414e4d0b87fa)))) (q (q (q (w 0x10ec1a884889a1b 0xd3e4b3834e9a1f 0xd041b98c2b15d1 0x232434d4ae98c2e) (w 0x13344b34d118d96 0x1b2a689c5710ade 0xffc53f4d158c02 0x1b2c349863c9a2f)) (q (w 0xbfc0c64d198c0e 0x347623086829a37 0x9040c64d1f8d3a 0xe1c5c54d21848e) (w 0x34964cf868c9a47 0x84693c0c50015 0x8640d2857a9a53 0xd7c2484d2b83b6))) (q (q (w 0x210418787f49a5b 0x20ea3fac5090a16 0x11042824d2f8d62 0x145c5ba4d31872e) (w 0x34d628b8ab89a67 0xbf269bc2c5107d 0x26f41e54d3983b6 0x14244a9832e9a77)) (q (w 0x34fe2bc85ec9a7b 0xd7c2488457122d 0xb145ba4d4194fa 0xc1c0c64d438966) (w 0xd1a6a3c30b1a8b 0x271a6a4c5310a5a 0xa1417e49c7882a 0x118422b86589a97))))) (q (q (q (q (w 0x353e04082189a9b 0x76c4d78639042d 0x354e2bc8d4c9aa3 0xfaa6aac233042d) (w 0x115c2214d57810e 0x295c0d7821a9ab3 0x3576012821a9ab7 0x13ea539c45f14e5)) (q (w 0x29fa6afc5010192 0x165a6b0c4c718e6 0x115c5c94d638332 0x359655684da9727) (w 0x10ae1a6898d0855 0x17b42f383b3073d 0x359e4df83c8931b 0x136626c834309b9))) (q (q (w 0x15ba13fccf104fd 0xb7c19d44dd881a 0x168c5d34cf1848e 0x241c2c34ba78452) (w 0xe0c57b49078d22 0x6ba6b4c0af038a 0x239c4804d6b8372 0x2ca43b586bb1adb)) (q (w 0x2c6a6b7c5a30aa6 0xd1a58dcbf70af2 0x354c6348d7186fe 0x196a6b9c5790c36) (w 0x8526bac2670ce2 0xc0468d4d778332 0x35ee0fa86409af3 0x1b60a781fb00d9)))) (q (q (q (w 0x35f64b48353068d 0x1e6412f86a90cd5 0x2a6bfc27d0e26 0x1f926c0c0c100a2) (w 0x360e15e899f098a 0x203a6c2c6170d9d 0x56c3f94d87865e 0x362e2328a8a9b13)) (q (w 0x36361af808307c5 0x207a6c7c99309fd 0x3042824d918cc2 0x2a1c6508a8a9b27) (w 0x21c044800a950f 0x24e649c85849943 0x12326cac9b11011 0x63c46c4d979456))) (q (q (w 0x36662ca859f0b42 0x366e0c3823313c5 0x8226cecaeb101d 0xebc210470f8e1e) (w 0xd1c22f84fe9b3f 0x368e14283249b43 0x12424bec97d0661 0x116465c4cfb99f6)) (q (w 0x9ca65cc5050a02 0x369633086590512 0xd9a481c90307d1 0x369e249848d06e6) (w 0x19826d4c43b0cc1 0x36ae21d86590512 0x10ec6d582730cc1 0x36b60ec8c269b57))))))) (q (q (q (q (q (q (w 0xac26d0cadb1b41 0xaf44be4daf8346 0x167c0dc81a892fb 0x360c41b41a98b2a) (w 0x29f422b84908b2b 0x18844fb4d8386be 0x36c61de861093ef 0x2c4e2f68b130bc9)) (q (w 0x1a726d9c37f0b39 0xdc465c4db58b86 0xd1a6dbc3eb07ce 0xe5c2f64db986ae) (w 0x6d413b82ac9b77 0x36f662d81ad0312 0x17a26dfc22b0f7d 0x1bdc36a4dc18bde))) (q (q (w 0x1bde1148b968dab 0xd74538890315f1 0x1c1e38382049207 0x29c61bf83750921) (w 0x2e5e39389770531 0xb9a6e1c6131625 0x1a7c566828b066a 0x32463638c909b8b)) (q (w 0x17aa6e3c32d101d 0x37261c88501077a 0x167a6e5c1fd0c21 0x36826e6c01d003e) (w 0x373e249848d06ae 0x18c26e8c5290a01 0x14026e9c5ef07da 0x37565b6844508b2)))) (q (q (q (w 0x22726ebc4590889 0x10dc6c74dd98326 0x63c1024ddb868e 0x15c429689749bbb) (w 0x32fe4f48cbe9bbf 0xda26f0c37506d1 0x19b455d4de386e6 0x379e2db863c9bcb)) (q (w 0x35c649e8d710d39 0xec41428b570bd5 0x17aa6f4c6010d96 0x37ae36584ed05ea) (w 0x37b62f686cd0a01 0x37be2ea84f30d9d 0xbd436482f71bd9 0x1a7449e8deb1bde))) (q (q (w 0xd1c631837f173a 0x196c32c80cb1bd2 0x312a6f4cd4d0cda 0x1a7c566893d0506) (w 0x196c32c80cb1bd2 0xecc2f64de98cda 0x11ec1b24deb8bce 0x140ee8cd10352)) (q (w 0x37be03b87b89bdb 0x1a9c4374df19022 0x8a44074df390fa 0x37de1a683ca9beb) (w 0x2d5a6fcc3fb0c65 0x32c1bf85c30312 0x33d25abc65b0cb2 0x1a9c44a4cf587ee))))) (q (q (q (q (w 0x33d440b4dfb917e 0x37fe6f98dfb1bfb 0x38060a7833b0649 0xf0470081511bfd) (w 0x20da6ffc5ef077a 0x359c2ac4dd99bb2 0x1a9c4474d6787ee 0x37ec6b38e03914e)) (q (w 0x9c03884951be6 0xe54700800b02a2 0x17ac1c383b1076a 0x11f423d80dd1bfe) (w 0x37245ce84bd098a 0x1a642d084951bd2 0x6fc0e2818716c2 0x196c06585c30312))) (q (q (w 0xd1c6f5861d0d9a 0x37632c8d4d06fe 0x205c40e8cf51021 0x38060c9897c9bff) (w 0x20643eb80e90452 0x20744058813101e 0x224435388b09c0b 0x9cc17b80dc9c0f)) (q (w 0x170c32d80cb0312 0x37632c837f16ae 0x150c1c8851b0a01 0x6341708e0496af) (w 0xbec0a885eb0c0a 0x29cc1c88b570ade 0x1b3c30f880914fe 0xa0c266854309a2)))) (q (q (q (w 0x32c06e869d127a 0x2d5e32c843b0cb6 0x63430281d50bd5 0xd041c884d705ca) (w 0x24f41a38e098506 0x4040134e0b8196 0x1d743a583cd00e2 0x204c24a834d08e2)) (q (w 0x3a45808bb89c1b 0x227441c87e71603 0x1b8c5dc47e79106 0x21b43ef81930532) (w 0x383443888271062 0x2c30f81ab0fce 0x13cc1ce83970d9e 0xad4213825b070e))) (q (q (w 0x2c043ef41ab8196 0x20c44368bc710e2 0x21b65318808904f 0x3c633851318a5) (w 0x20f441b884107ee 0x1c843a5876710da 0x11c43b0875d1306 0x209c4098495069a)) (q (w 0x1b3430f861d0fce 0x134c1c081ab187a 0x3824705836d06e6 0x1724270843b16ae) (w 0x109c12d8de90c8e 0x1a7449e82b51a9a 0x196c32c80cb01ba 0x205428488228357)))))) (q (q (q (q (q (w 0x37ec1fb855306db 0x1c7c4a78e031be6 0x2c123f3c49510da 0x2102413c2830602) (w 0x381a436c8350d4e 0x2f1c30f886d0fce 0x2e7425e84790d9e 0x37434e82b50356)) (q (w 0x196c32c825b1bd2 0x27ac31740dd9a9a 0x1f9e28b85548357 0x16cc436c2850319) (w 0x2fe458d8c690c0a 0x11e45ce84f30a96 0x19646f48c5f0c36 0x107a441cd4d0cb6))) (q (q (w 0x13cc2a585e50772 0x1b3423c8561173a 0x15861bc8d4d0cb2 0x17ac0c482fb04e5) (w 0xe441dc85c31972 0x32c705841f0d3a 0x62c0f04a6386f2 0x17ac02b82fb04e6)) (q (w 0x29fc48a83b90a02 0x32c21d8a630aca 0x2f1c6a6865b0cb2 0x3742b086cf0c3e) (w 0xbd432d45659106 0x107c1dc83af0bd6 0x35342b28b9d097a 0x3741bc8561178e)))) (q (q (q (w 0x6246da45619106 0xde42b08273127a 0x1964065888301ba 0x6ec34e40dd8cb6) (w 0xd1c2de89e90ac3 0x17b46ba81d5031a 0x2e7460484f31ae2 0x374636861308f2)) (q (w 0x196c32c80cb1a9a 0x184c2ff85e681bb 0x220e35388148acb 0x2c066f48a639046) (w 0x204440b834d1655 0x2c16409881d1032 0x754595c1fd0bcd 0x1a7c141818d127a))) (q (q (w 0x196406580dd159a 0x10ec5804b578cb6 0x1eec51e4b018cb2 0x204440b8b8b07ee) (w 0x2a4409881d1032 0x2f845c54a3d8036 0x207440c8811101e 0x5445f0c8171026)) (q (w 0x7d405e8a3d023a 0x15ac00582e70616 0xe1c276839d104e 0xa0c0c685a1056a) (w 0x2162413c0cb127a 0x18b431783f70452 0x35c60ae87f2947b 0x7f42f54db5901e))))) (q (q (q (q (w 0x2c045ce81fb104e 0x2a2c1a1838306f6 0x1b3430f861d0c36 0x6340ea856516ae) (w 0x2b3434d893d0506 0x196406580dd0d3e 0xd145ce40dd8cb6 0x2edc2f285010c22)) (q (w 0x2eea413c05b00ae 0x2c0610b821500a2 0x37ce2778459088d 0xaca703c65b103d) (w 0x24da704c1a101e6 0x852705c65b14be 0x1e843474e0d8c32 0x383e0f782fc8f43))) (q (q (w 0x6d414182a105d1 0x384e60e83649c23 0x216a70ac5790b3d 0x85242dc861069a) (w 0x161270bc1bb036a 0x11642214e1991a2 0x3876019811c9c37 0x288270fc1fd0d95)) (q (w 0x366a710c21b03a2 0x38963048e238c32 0x744713c6030bcd 0x6d41094e298c3e) (w 0xff443b4e2b8376 0x142c4034e2d87f2 0x12cc3f148078a12 0x2a7c3214e2f9132)))) (q (q (q (w 0x5841fe88fc9c63 0x38d62fd863e9c67 0xe8271bc43f1b4d 0x263271cc50515b6) (w 0x186c2ce4e3b8c3e 0x38fe163818c9c7b 0x145c44d4e41859a 0x15ea403c8070ffa)) (q (w 0x1ba721c6130c2a 0x391605280ad0776 0x118e09184630235 0x862723c0bb0235) (w 0x76c71d4e49836a 0x247630f891c9c77 0x632725c1db0bd9 0xd0c29f4e4d9c2e))) (q (q (w 0x201c4f74e4f8682 0x27be7278aac900f 0xcea728c1db1c2d 0x15143674e5385c2) (w 0x18640ed89fc9cab 0x15142214e579c1a 0x151440b4e598a86 0x397628b87f29cb7)) (q (w 0x397e2468b2301f9 0x39866e681a50431 0x634731c1971a9d 0x39960e781d90016) (w 0x204733c07d0015 0x399673282171cd3 0x207a735cb970655 0x10641a34e6d96b6))))))))) (q (q (q (q (q (q (q (q (w 0x18d420f44138826 0x862737c3b906f6 0x1b34738c01b0042 0x39d60f9818c9ce7) (w 0xac41558e73171d 0x39e6119818c9cef 0x7544064e7b8472 0x39f635286a91036)) (q (w 0x159273fc61f1aa9 0xdfc5b04e8183a2 0x1a82741c69d0d3e 0x1a0c230834316c2) (w 0x4bc2804e859d06 0xd142104e87873a 0x3a2e1fb85569d13 0x208c3538a891029))) (q (q (w 0x14c0f24e8d92ce 0x61c70b8e8f8432 0x18ba748c1bb036a 0x3a561148e938b46) (w 0xcba74bc6530af9 0x25b42ac4e998e62 0x3a6e356881492db 0x153467f4e9d903e)) (q (w 0x297c1a34cff9452 0x203440a8c0904ce 0x1aa4353881b103e 0x1e4274fc6a50d46) (w 0xc244064ea18526 0x208c750881b0d66 0x18545304e9f9d3e 0x16ac30a863e94c3)))) (q (q (q (w 0x3a96358881a9d47 0x37c411381cb1435 0x186430988091036 0x1fcc5f8880f02b6) (w 0xc740fa8317101a 0x205c2038609061a 0x105e20d87b9082e 0x72c40d861313e1)) (q (w 0xc344068d9f1436 0x37c418e87f302b2 0xc5c40787b9044e 0x1abc40f4ea7882e) (w 0x2a7c36586731d53 0xc344068ea712ce 0x3832753c609082e 0x18fc0f785650b1a))) (q (q (w 0x2a7c33c8d9b03ea 0x186420b89670d96 0x366e3048ea71012 0x3a6c755c54315c9) (w 0x19cc22d881f1b36 0x259c54f84110d96 0x206a6cdc609082e 0x367c4f88ead8d66)) (q (w 0x3a9c40486191b36 0x366e20b830d101a 0x33fc409849f1235 0x1b2c41089e30cc6) (w 0x10041f68521179e 0x168420588171452 0x366c49486170c7e 0x7d40c387b902b2))))) (q (q (q (q (w 0x2034407831d0fe6 0x182420b8317061a 0x33fe02c81368803 0x152421a84fb1b1e) (w 0x127c25988130fae 0x208431f85a11236 0x1484365845b0cc6 0x2f3c365845b1802)) (q (w 0x57435a88150a42 0x103c20a8817068e 0x1fcc4078401083a 0xc740fa8317101a) (w 0x18241f68417061a 0x191430a85c48803 0xa2c34e44178c82 0x30067528814886b))) (q (q (w 0x1a8436181bb0c89 0x259c4e184cd1566 0x18a62dc86290d72 0x270e33686ab103d) (w 0x2ace64c8acd1036 0x204c0c987211a19 0x318c40488190ee6 0x181c30c86150aaa)) (q (w 0x202c322864302c6 0xb540dd880f0fae 0x16e415a82e105ca 0x125431488170a0e) (w 0x270c34e46299192 0x23244a0881b0c52 0x15aa314c5b91566 0x185c57249c3953e)))) (q (q (q (w 0x142c32188150d9a 0x15642aa842707da 0x1cbc4c1894f1772 0x204c0b1832d0e4e) (w 0x203c3eb880b0fe6 0xb540dd830f18c6 0x181c15a82e105ca 0x16e436587910d3a)) (q (w 0x1aac40d4bb9892a 0x343640f85fb1933 0x15641f689411931 0x32626cdc72f129e) (w 0xcbc10e863f0c26 0x3a9e18787f302ba 0x3a9c1878d711b35 0x19b440f84951a1a))) (q (q (w 0x2ee62dc86291772 0x2ee65dc8305101d 0x1b34187817b1a25 0x191468c830517c6) (w 0x29fc26884110c0e 0x18a42dc8bb9102e 0x2ee664c881e8c53 0xc240c686291565)) (q (w 0x20343368ea88c53 0x24a2559cacd0c52 0xa2c34f4d0d9326 0x6346cdc67b1a33) (w 0x1e447564ab39566 0x196440f4ea78d26 0x16dc6868ea69d5f 0x34365598629101a)))))) (q (q (q (q (q (w 0x3a9e40689411d59 0x2a7c40b816512d9 0x203c1f68495155e 0x2f8c12486390f72) (w 0x203231ccea7043a 0x18e471a8ea79d5a 0x18e43098eac8c73 0x2acc314880d031a)) (q (w 0x19ec21a46299a1a 0x207a21acd0d0c52 0x106c1a346298cbe 0x197e2a28b688c73) (w 0x111c5f4800706cd 0x2da66318d589567 0x15545f4c5091029 0xb7c0ab87d69a1b))) (q (q (w 0xdcc4794ead8fe6 0x245894eb186fe 0x6340ce819904e6 0x196433086710ee2) (w 0x209a759c5790c36 0x19546ac800b0a96 0x152c6f648278196 0x37b630d8d590016)) (q (w 0x37b475ac4411105 0x196c338818d033a 0x186c6f58eb3104e 0x208c30283b90af2) (w 0xd1c1c78bf90c02 0x209c32d4ded9aa6 0x37b42cb48278cb2 0x2fe430088270d26)))) (q (q (q (w 0x354c1a38c61071e 0xd841ae85790c36 0x19c4649469386a6 0x3342413c5790c36) (w 0xee45ce8ded8a96 0xe6c5fc8579068a 0x9945a6818c9d6f 0xe6c75b8b1b1bd2)) (q (w 0x196c5ac80cb0016 0x15e430d8693104e 0x3382349c36106ba 0x75c5fb800b071e) (w 0xd8430d869303e6 0x10e4005469386a6 0x17b46f5839b068e 0xd842bc861b0d26))) (q (q (w 0x16cc2cb469386a6 0x1814759818d104f 0xd1c6f5838f17f2 0x1a4c32c866f0ce2) (w 0xd4c1b085790c36 0x2c6f684428c0b 0x18044118b651d6a 0xd141c78bf90772)) (q (w 0x1ad440646938af2 0x2c1cd85ed0ee2 0x186c21b8439102a 0x370a21cc57914be) (w 0x6740cc82730012 0x1dc40c685af0b2e 0x2fe42f68b1b03e6 0x208a5fbc5790c36))))) (q (q (q (q (w 0x6fc10c4ce18d4e 0x19cc5314dc38b2e 0x27b421c8659121e 0xd4c3028693068e) (w 0x10e62bc835d06c2 0x2054302c5491b9d 0x66460e83650d6a 0x15e430d818d03c2)) (q (w 0x7bc406805b0872 0x32c13480c70186 0x1ddc3204693800e 0x70c1584dcf8b5e) (w 0x9cc6e785c71bdb 0x1d5c5b28b9d0cea 0x176c1cf8345075e 0xd8c5a98023004a))) (q (q (w 0x16c349800b06b6 0x1d5e30d85790872 0x19dc33989d704e5 0xe441a384370cb2) (w 0x1a4c005835b0eae 0x1a4e17a805b0af2 0x1d5e1b280070885 0x1d5a47ac36311e9)) (q (w 0x2dda6e7c3470722 0x373c1a0835b12de 0x1a4c3308a5f11ea 0x15e430d85db00b6) (w 0xe7400546938872 0x30de4b88c3692df 0x2d9275ac9590411 0xd6c61b86590d8a)))) (q (q (q (w 0x179c21c834306ae 0x15e430d86931bd6 0x30c30283649d6f 0x171a302c007018e) (w 0x2c245a981870aca 0x19cc302800b06c6 0xe7421b86590cee 0xd1c52f85e70872)) (q (w 0x186c3498deb1d6e 0x2fec67046058af2 0x20541cf800506ca 0x37ac75b83470c0a) (w 0x10e42bc861b0d26 0x196433b8bf68c0b 0xd1452f843317f6 0x382c15646938af2))) (q (q (w 0x6242e38c5904ca 0x6746f6859697ef 0x1a140c6865b04e6 0x18045b2848717ee) (w 0xd9434983470bfa 0x1400481dd03be 0x17b45fc81f30872 0x2fde2bc861b0c0a)) (q (w 0x23d43498c7916c9 0x18145fc857906c6 0x1d5c3008b648d27 0x7823abc579068e) (w 0x2c2431b82670432 0x17b45fc81f31636 0x297c1a2861b1b9a 0xfc413f46378af2))))))) (q (q (q (q (q (q (w 0x27ac3cf862d07ea 0x129c238875d1306 0x109c22e81210fae 0x20742e386590386) (w 0x18dc35c85fb0ce6 0x8c3ab844b1aa6 0xd942d0858f0032 0x2fdc349881316a6)) (q (w 0xd242bc861b0c8e 0x17bc41084391022 0x2c221fac60517f2 0x10dc32c86770ce6) (w 0x128c38b458f868a 0x303c23887430932 0x18b43c689bd1306 0x109c05487b907f6))) (q (q (w 0x20742e38b65037e 0x30241e083b90c02 0x642c78347074a 0x2d4c1b285a11b9a) (w 0x20441a485c91026 0x7cc2f788210872 0x186c30285ed17f2 0x12661fa84e10af2)) (q (w 0x12644ed80570d25 0x186c30285ed07ea 0x87405443f58af2 0x126610582051be2) (w 0xf2c1fd86431039 0x128e05487b91bde 0x19d42c7c6a91045 0x63462c82650cb6)))) (q (q (q (w 0x1c343a684a30366 0x134404880d0932 0xd2451981dd03be 0x7245fc81f31022) (w 0xdd41b886050bda 0x30740c7843906ee 0x18de2bc861b07ea 0x2d9406386c30a05)) (q (w 0x1a4e22086590cc2 0x4843eb84a70f59 0x19842138d29017e 0x6644058b1304e2) (w 0x19d40c681b5033a 0x186c2f68bf903e6 0x202a3a1c6630af2 0x1f5c25387ad055a))) (q (q (w 0x32c69480bf0242 0x1d0c5b28937084e 0x2c3498b9d0cc6 0xddc60e88130c6e) (w 0xd0c1b9835706b6 0x20843028bf907ea 0x324a1fac5790c36 0x30dc5fc85ed03e6)) (q (w 0x186c1a0837306b6 0x19c433784390af2 0x16cc73a460587ea 0x373c5a98deb17f2) (w 0x186c47a8605068e 0x19c433784390af2 0x94759460587ea 0x7cc0c685b30b2e))))) (q (q (q (q (w 0xfd42bc861b17f2 0x18dc1c888828c6f 0x19bc30d83471bd6 0x18de2bc83f50ce2) (w 0x24cc349c6a91019 0x1814330863706b6 0x2d5a302c8230af2 0x15e432d861b04ca)) (q (w 0x13cc1a2839e8c6f 0x388462f8b131b9e 0x1d0e2bc86590c36 0x6343a1826d01b9) (w 0x945a985b30c6e 0x32c005835b1b9a 0x181432c865b11ea 0xfd421c85790c36))) (q (q (w 0x180c0f789b68c0b 0x196c1328b4d031a 0x15e430d866d1bd2 0x120c2d883648c6f) (w 0x19645b48c5f0d36 0xe746f58009000a 0x18140eb861b0bda 0x10e42bc83f50c6e)) (q (w 0x307415086a08907 0x19bc1a383730b62 0x6340eb8deb0906 0x18dc3028265169a) (w 0x120e2bc861b07ea 0xd1c1b98b4715cd 0x9cc3b885e71bd6 0x15e430d866f0ce2)))) (q (q (q (w 0x18dc3028009000a 0x120c5ab848307ea 0x120e1fa85790c36 0x6dc25189590931) (w 0x6344f988090366 0x7240f981dd009a 0x30da24cc18f1022 0x17b46f5834706ae)) (q (w 0x181400284390c36 0x297c33083f50c6e 0x1262251c5790906 0x2fe451984390692) (w 0x6342d9859700b6 0x18dc30284a303ae 0xfd4241865b0ce2 0x2d1a21cc61b0af2))) (q (q (w 0x10e42fe834713d2 0x6342d985970366 0x128c02d81d717f2 0x120c32d8a5f0ce2) (w 0x186c1fa86370c0a 0x16b41a343f58af2 0xd0458d44398bfa 0x120e33a84390b8e)) (q (w 0x99432d8a5f0ce2 0x75c5fc81a9031a 0x6e4002805b03ba 0x23cc2bc861b0b3e) (w 0x69400541d787ea 0x196432d81e10196 0x78224cc6711aea 0x32c133800b034a)))))) (q (q (q (q (q (w 0x120a251c6590cb6 0x63424c84a30cee 0x167c0dc81f30bb6 0xfd447985790c36) (w 0xa4c25141f383ae 0xfd42cf81d70316 0x2a241c5790c36 0x39f40c644998ea6)) (q (w 0x186c2cf81b90906 0x128e1fa88f30af2 0x1264003826f0351 0x110449444998b3e) (w 0x75c0e884990cc2 0x120c0c681d5101a 0x15e430d859f0372 0x19022edc3f511e6))) (q (q (w 0x2c6440b44018802 0xff440887d7101e 0x18cc6fc82c1057e 0x23e4473878d0d1a) (w 0x1ee411582050e12 0x37340d380a91016 0x176c1bd83830016 0x2084200881d0b8e)) (q (w 0x198c25188230cda 0x75440484990cb6 0x6340f681f103a2 0x7240eb81f30906) (w 0x167c0dc818f0b42 0xfd447985790c36 0x12b43cd866a83af 0x1a4434682210dba)))) (q (q (q (w 0x27ac3cf862f044a 0xb0414c871d12ee 0x6a401081210fae 0x202c2cf818f03fe) (w 0x6944b8892883e3 0xa1c40681f11012 0x96c13282670506 0x9e433a86590cb6)) (q (w 0x171c489818d0706 0x17ec3018821103a 0x168432386b90c6e 0xfd4479859f0372) (w 0x75c2f385ef0bda 0x372a0f8c61b0af2 0x75c2f381f11bd6 0x3a7a0f8c61b0af2))) (q (q (w 0x159421c818d13da 0x167c0dc81f10b5a 0x75c2f383f511e6 0xf9a0ebc61b0af2) (w 0x188436741f1872e 0x8862c7880c83e7 0x9e617f82258626 0xa1e1f186cd07c9)) (q (w 0x125424f86a11041 0xf9630b864287c7 0xfd642a84a70fb5 0x10e641f84a70fb1) (w 0x1f92241c2d10d41 0x229224cc49f094e 0x128e24c87ef0942 0x12b644084b30fc1))))) (q (q (q (q (w 0x8d42edc2cd0675 0x18de06582768c0b 0x108a3a1c2890caa 0x15ac3a9c343068a) (w 0x128c256888a8eaf 0x1eb631189d48ee3 0x2cba3f0c6230d9d 0x63247ac48906ea)) (q (w 0x1534367497194aa 0x2c26029821493ab 0xac415580c304ed 0x2d1e0ca818c9637) (w 0x31325a6c61f0d9d 0x5a43dc87f307fa 0x204a5a9c15102e6 0x2c2410c4b5781ee))) (q (q (w 0xd0457989569613 0x2fde0eb881e96d3 0x118465f4c379032 0x313635089fd0d3a) (w 0x31660df81b90431 0x632649c34d15e1 0x373e2bd8cbf8332 0x1e342a986bf0c61)) (q (w 0x154a6f6c9bd0ece 0x1c143a24e9f8d7e 0x1aa4023838b039a 0x1dcc4c482070d4e) (w 0x18c42f985f51d3e 0x144c3a0838a8be7 0x1a9c6338553008e 0x1e544c4894f040e)))) (q (q (q (w 0xf2c1a585f30f2e 0x11e1fb8ded0792 0xe2e3dc8165102d 0x25d22f9c51f1289) (w 0x15c2382c56f096a 0x35c092474194f2 0x29ce25d8a728f2b 0x319e1a0834509ad)) (q (w 0x2e4a39cc1f90e71 0x11946484b9388fa 0x37b60648df29923 0x3022463c549118d) (w 0x187c4d74c098c26 0x37ce1c5880e935f 0x12b2678c17319e1 0x15345c844998932))) (q (q (w 0x2dce3398b72895b 0x36324e4c6151391 0x19346bf4b918a9a 0x35fe2a58bc68c9b) (w 0x35da6c1c54d1b05 0x74473f4d778c46 0x38d63098e349b1b 0x2c9a1eac54d07a9)) (q (w 0xde46204b278a9a 0x2ba61bc8ae89883 0x1652687c54d1a1d 0x184c6b04595864e) (w 0x35463098d509ac3 0x240a6adc6251ab5 0x57469a49038a9a 0x1ec61a087b09a6b)))))))) (q (q (q (q (q (q (q (w 0x34aa639c61318e5 0x152c6db4d2b952a 0x23c00280909b6f 0x4040038102811f) (w 0x4062a18b5e8123 0x2e12081c54b158d 0x18844814ac78a8e 0x2d7e0048dac9207)) (q (w 0x30923d8c54b0f61 0x58c6a14b858c36 0x35062a68d40984b 0x350e18282ff0d09) (w 0x1a1652f86850cb5 0x4da5ecc01b17b1 0x2d4209bc005000e 0x632479c8f30af2))) (q (q (w 0xfe43e94b5198b2 0xfe43fd4dad90fa 0x29fc5cd4e7f8f6e 0x3ace30c86ce9d3f) (w 0xab275bc34d0b0d 0x1c0d64eb9850a 0x6c1584ebb84ee 0x3afe18b818c9d7b)) (q (w 0x3b062cb8c1d0b8d 0x3b0e40b81790f71 0x2312762c3f707f6 0x15aa763c8b10b46) (w 0xd0c1a284590846 0x3b2e2a389b09d93 0x782766c54b1029 0x3b3e2f385e500b6)))) (q (q (q (w 0x26dc5fc805b16d5 0x3b462c9865a96d7 0x1a72769c1b31635 0xfec4384ed58526) (w 0x21c0054ed78f8e 0x239647288189db3 0x16842d1869d1041 0x179c6f586109db7)) (q (w 0x384e709859e9dbb 0x3b7e002839b1439 0x3b862bf86570a09 0x207a37ec6fd0f19) (w 0x18242004ee38d0a 0x3b9622d848c8803 0x3f2773c0c10271 0x7447064ee98182))) (q (q (w 0x3bb62a185009dd7 0x2a2777c3c100dd 0x3dc1564ef1810a 0x3bd62ec863e9de7) (w 0x382a77bc2cd0319 0x6742bd4ef984da 0x9b46228efb8d0a 0x3bfe2a486ce9dfb)) (q (w 0x29e2780c54b0d9d 0x6cc6224f038a62 0x116c3414f05996a 0x10e621c88329e0f) (w 0x1a32419c465150d 0x99c40f4f098b46 0x3c3606486609e17 0x1962787c54b0a09))))) (q (q (q (q (w 0x10ec5914f118876 0x3c5609885009e27 0xcec18082ff1485 0x5440ad87b91e2f) (w 0x3c6e32e881e9e33 0x3c660ae8f19101d 0x205278ec39d16d9 0x24840054f1f826a)) (q (w 0xbf41858ca49e43 0x3c96040821a9e47 0x32162f48c850bd5 0x3c9e12082471949) (w 0xab4794c0c105f9 0x3cb601182b09e57 0x9b462280210559 0x66c65282ac9e5f))) (q (q (w 0x26bc2bf4f318042 0x3cd6180818c9e67 0x2a6c0c01b1b01 0x205a79bc0c31ce2) (w 0x129c25988131caa 0x155440b4f398fae 0x124c1b98a749e77 0x18845724a75891a)) (q (w 0x3cfe31088109e7b 0x3d0633c845f0d3d 0x3af27a1c0f30241 0xde43504ebd803a) (w 0xd541434f4586f6 0x3d2626880fe9e8f 0x9843414f4b897a 0x68410d468384da)))) (q (q (q (w 0x3d3e0fa8b089e9b 0x3caa7a8ca8d0429 0xc246254f2b84d6 0x3d5606082ac9ea7) (w 0x28ca7abc61f0bd9 0x1f5a7acc91d0c3e 0x8ac3dc4f5b81ee 0x3d7e2a188149ebb)) (q (w 0xaaa7b0c0f90559 0x2a0c4804f638346 0x3d960ce8e129507 0x20542a085e30a05) (w 0x1a9c1a081e30cc2 0x3fc26b8009018a 0x454411847f0ac6 0x34a45ae81e29ecf))) (q (q (w 0x15ec23e8ade96bb 0x2d7400481df01fe 0x45468e8f670d9e 0xc0c241869d08c2) (w 0x6e40ca819b060a 0xcec17c82ad033a 0xbfc0c682cd0366 0x1a9440d4f678602)) (q (w 0x3dae41181df1ed3 0x2d747b6c6a3103d 0x6340ca88231ed6 0x3d7c40b4b5d855a) (w 0x2a0a286c5170a1a 0x197479c85a30cc6 0x18fc69480ef103a 0x15d42ec8b070016)))))) (q (q (q (q (q (w 0x1a8c40f86851dfa 0x208c7b3882116ba 0x6cc0cd818f060a 0xab40ce88190372) (w 0xc0417f818d059a 0x4d44414a8385f2 0x2a0c17e80c10016 0xb341828823055a)) (q (w 0xc0417f818d0336 0xbfc0c682cd0556 0x347c2414a838602 0x275a77ec5b916bb) (w 0x2a0e5418f39860a 0x35da7b3cd1f192d 0xb7c3eb4f6b846a 0xc0c3f981571e32))) (q (q (w 0x3c6618082ff031a 0x161440985751e21 0x1a263318689093e 0x17b451983d10119) (w 0x3dbe0998b0087a3 0x204c7b8c34d1021 0x3dbc67789db1942 0xf442ba85d70b12)) (q (w 0x63c0cb833b0136 0x24b472b82171c2e 0x206431f82ef1012 0x63412489fd03ae) (w 0x26e182830105fe 0x15d42c48d7f1ee1 0x2d21e8c1d71032 0x152c65c40b5869a)))) (q (q (q (w 0x101c1cb85ed05f2 0x199c34480b51022 0x204c1e880dd1042 0x206404d81931dfe) (w 0x198c40f881503ae 0x17bc36086a30d4e 0x2a0c405863f13fa 0xc0417f818d0492)) (q (w 0x1d9c4688983137a 0xfb42ab87690f5e 0x208c40b85171e32 0x26e18187f3060a) (w 0xe5c65c82f90bd1 0x199c05a88110a96 0x3bfc409849f0d16 0x1a94353881b102a))) (q (q (w 0x18d441088190d46 0x16842dd85b90b5e 0x26f44c188e70136 0xfb42ab87670ed6) (w 0x145c18082ff031a 0xc0c3f983051046 0x2cc204dc8171e32 0x2d21e8c54b072e)) (q (w 0x1ee41e8881107f2 0x199c16087d702e6 0x239c40d86c10d22 0x1a944de89830f5e) (w 0x15543b387690ed6 0x138477f8813093e 0x208444186a31032 0x16e42d785ef0676))))) (q (q (q (q (w 0x19042d081c30b76 0x2a0c405809b0c86 0x1fcc18288230a2e 0xbfc0c682490606) (w 0x26e40b8f190602 0x208c04d86131ed1 0x187440d409b860a 0xd34463881287a3)) (q (w 0x1a842d085870692 0x1bec2d285848c6b 0x4f46d480cf0aea 0x1f5c6d0812705ee) (w 0x204c21d84c50982 0x204440a881f016a 0xae412e45a5892a 0x1f5c0c286d301a2))) (q (q (w 0x73478b81730e02 0x8140218df100f6 0x97640882ef0412 0x115409e80b7085d) (w 0x1f5c3bc80d10e66 0x161c0b98577069a 0x18ac72987b90b0a 0x169412e821d0456)) (q (w 0x1b340d886bb0bea 0x26243b5876907ee 0x260c4de87730de6 0x6341708635092a) (w 0x1d9c468830105fe 0x187c40481931d16 0x1a9440d861d1022 0x1a8c40f86a7102a)))) (q (q (q (w 0x145c04d881d1e32 0x208c40b83030fe6 0x2de541880b060a 0x33d436086631db5) (w 0xb8431a8495016e 0x207c18082ff031a 0x64c35388150d46 0x1d9c468861f1012)) (q (w 0x204474587690f5e 0x202c352881b0c3a 0x26c40e8f191506 0x1fcc18288230a2e) (w 0x1cd205bc8170606 0x30fc2c284af0952 0x2dc41085a31ade 0x1d9c3b688d113d6))) (q (q (w 0x20440c983f71d16 0x206c30f861d1012 0x145c78c86a30d4a 0x1fcc1828823102e) (w 0x202c04d881d0606 0x168461f40b79506 0x20843eb8c5318f6 0x127c2508497093a)) (q (w 0x204c1a6800f092a 0x26f44f588151dfe 0x1db435186a50d4e 0x3461fb8e8b0ece) (w 0x20443538f011029 0x205c28b8f1901a2 0xc0c3f983051046 0x206405b809b103a))))))) (q (q (q (q (q (q (w 0x2de0eb881a8137 0x34635186a5103e 0x26e18288230136 0x97634e8d1d0d41) (w 0xcec2b681bd139d 0x76c7b542b982ee 0x129c07488d8885f 0x18844dd44558582)) (q (w 0x17d61458e4c8b4b 0x2aea315c2cb0ee9 0x152c1b246898526 0x16c4ed46bb8a92) (w 0x25cc195473380ae 0x23663668e608ed3 0x26ee16981950561 0xab44e7c28b1579))) (q (q (w 0x64c4184a838566 0xc5c21a4b3190e6 0x3286336869c987f 0x28ea6b7c415068d) (w 0x18644044a3b8c26 0x1abc355884e9c9b 0x56c0ab87b4909f 0x81c4ac83c89caf)) (q (w 0x9241218cd49cc3 0x20fc0c988ae9e2f 0xf9620783e49e33 0x10ec56d8a7509fd) (w 0xdfc4634f6b8a92 0xde44634f7386ea 0x189457d4f7586e2 0x3de60798b8e9eef)))) (q (q (q (w 0xcaa7bdc1b30435 0x19242c24f7d8e0e 0x198c55046498d1a 0x1e0434689350b0a) (w 0x2ff2550c8e70dbe 0x73c5084f7f84ce 0x389e0ea8e269f03 0xac27c1c229065d)) (q (w 0xf043084f859e62 0x3e2616882aa9f0f 0x219238ac7150f35 0x9423cdca690f76) (w 0x2413947bb8376 0x198433a82f5171a 0x6f41284a6996ca 0x31927c5c0ab014e))) (q (q (w 0x17942f58c830c3e 0x320e136865c98cb 0x3e3615e8a4d0ded 0x136a7c7c0c30919) (w 0x177c0f14f9188c2 0x76c45b4f93952a 0x3e5635a86b110aa 0x315a540c18b1501)) (q (w 0x7c262bc6130bf6 0x8620f8c61d0a96 0x143c39b4f97832e 0x3e6e1628be69f33) (w 0x23a634888e90655 0x6327cec0430399 0x1cf27cfc231046e 0x17b2287c5130a1e))))) (q (q (q (q (w 0x3e741044fa1873a 0x12bc5864f9d840a 0x3e662898f98961b 0x3de27d1c6471635) (w 0x31647604f79873a 0x10dc1a345978b2e 0x3e9e169818c9f4b 0x1afc2ab4fa98592)) (q (w 0x253c39689eb0c62 0x110452846bf8e5e 0x3eb60ee82169f57 0x384a4efc07d13bd) (w 0x1d640054faf9b9a 0x2240d082188eb3 0x3ece1cb8b249f63 0x3ed603f839907cd))) (q (q (w 0x1a7a7dbc5ab0d39 0x6644134fb989a2 0x17da413c61f0af2 0x10342b84185830a) (w 0x14b420945f78a8e 0x37e27ddc5710ada 0x297c2214fbd845a 0xc544d14fbf8cc2)) (q (w 0x3f067478d769347 0x2bca3d8c3ff0f61 0x16bc71a4fc387fe 0x3f1e06a81049f8b) (w 0x2bca6b5c01d1ad5 0x150c27f4fc98772 0x38c62db8e309f97 0x104a7e6c6630f21)))) (q (q (q (w 0x3f3e2b6856f0992 0x3a427e8c6b31109 0x3a460e186191c6a 0xf927e9c6af1111) (w 0xef41a34fd58b42 0x29fa4f4c64113d2 0x29fc2b84fd78a36 0x14b6296853112ea)) (q (w 0x15bc2b8853114fd 0x31ac3008cb09fb3 0x15e46f44fdb89a6 0x18545718a609fbb) (w 0x2fc45b98d6e94c3 0x35be2fd86130c82 0x19027efc0cb04e5 0x3f8e2fd8fe18c26))) (q (q (w 0x2f927f2c45f13d1 0x14742b7856d1f92 0x3f264b3856c97cb 0x9ca7f3c2e31f71) (w 0x166a7f4c6590882 0x29fa2cdce3d0afe 0x15e47094feb8c02 0x28cc02b8db69fdb)) (q (w 0x7e42f44fef8bda 0x105431c4ff183da 0xaac5848f36882b 0x3d9a31cc1a31b5e) (w 0x9443dd8189037e 0xa247424f379fe2 0x8e474842899d06 0x39de5848e769d23)))))) (q (q (q (q (q (w 0x2a7b3cc09179d 0xdfc65e4ff381de 0x1a7a65ec9a51942 0x31fc33d85c306fe) (w 0x95e24a82569feb 0x2ff27fbc5070f21 0x4825fec57904ca 0x106c3214ff981c2)) (q (w 0xad459045ad8b5a 0xa1414582aa9ff7 0x3ffe0e1863e9ffb 0x15c25d0c51f1741) (w 0x27a62b78b8313d2 0xd1a800caf30ad5 0x9bc65750038b76 0x40160ca8b1a995f))) (q (q (w 0x3f3a803ca7f0ad9 0x7d47c54fcf82ea 0x3136626863ea013 0xb442d5823d1671) (w 0x89c03b8206a017 0x22dc35288c4a01b 0x8b415f883ca01f 0x1dcc3988ab9065a)) (q (w 0x1a9c44950118aaa 0x1a8c44b50138d4a 0x40445a889fca02b 0x85c0e781db060e) (w 0x4046352883a93fb 0x21024fec9fd101d 0x1af45755017a022 0x406e393832ca033)))) (q (q (q (w 0x407e49a901d92ee 0x218a810c2bf2031 0x85c0ed90210d4a 0x76c80b89fd1046) (w 0x85c0ed900f042e 0x27f60c0899502a2 0x202c807c2bf0659 0x203c2aa87730e62)) (q (w 0x6646a34be997d2 0x37dc0ed8839042a 0x4046418901107f2 0x26f4808900f101d) (w 0x40463b987670e62 0x40862ac83f91021 0x1c45f4854b2022 0x27f44ca88211046))) (q (q (w 0x34324fec18102a2 0x28d25f4c72f129e 0x40464078d0d844e 0x253c810502397d2) (w 0x152c80890218e5e 0x2084411880b2046 0x5444fe8809132a 0xafc5f4833093fb)) (q (w 0x40841984be9901e 0x2fa42a5880f057e 0x2084411821d1016 0x27f60a889fd132a) (w 0x26f46fb80d11031 0x20441fc85590ece 0x6844d44be98a96 0x37c44048219042e))))) (q (q (q (q (w 0x220c2a58be900e2 0x3c8a5f4c82313ce 0x3824155895d041a 0x22541198239194a) (w 0xbbc2aa853d0a12 0x8cc11c8d44841b 0x8341fc854b10ee 0x361a106c53d0ab2)) (q (w 0x8343b985098e62 0x3c8a106c823043a 0xaaa127c24f03da 0x93c29ec1b313ae) (w 0x2fa410688830262 0x6044fe89951046 0x1ee2106c7b902a2 0xfe443d424f93fa))) (q (q (w 0x25762aa8557093e 0xb240c6830b0301 0x836106824f05a6 0x202a127cd330fe5) (w 0xc924fec24f057e 0x27f25f4c2fd03de 0x203c4108823093e 0x27f6106816702a2)) (q (w 0xbf409a88071571 0x65410e8231194a 0x76403e821b042e 0x24844f3849f0016) (w 0x61c1924d459042 0x153c7bc82b09b0f 0x278c31f83cf0b1a 0x7542b28c850c82)))) (q (q (q (w 0x22d46c38ca50bfe 0x3de613682611176 0x3cc00581df1035 0x11b47bc82ad05fa) (w 0x3cbc0054f7993ce 0x220c40f81352023 0x8a435186a51ef2 0x279c3f98d35043a)) (q (w 0x351624f8d451012 0x27c41ce839b0a9d 0x35144114f79864a 0x59c0a888211a8b) (w 0x8344fe880f2047 0x127c15a824e93fb 0xa2c5f4424f901e 0x20841278822a04b))) (q (q (w 0x544106816713fa 0x16e441e420d902e 0x1afc197424f831a 0x27f61138a1a8d7f) (w 0x16dc3c68fbd1039 0xe441e38347137a 0x19bc32a8503070e 0x12541f1869f0b42)) (q (w 0x409e2a5881107f2 0xe1c4c18c3b0a05 0x40a62ac8aff0ece 0x7244968df113f9) (w 0xd34814902705fa 0x4c42a5881107f2 0x206c40a881f1032 0x1a9435386a301a2)))))))))) (q (q (q (q (q (w 0x8340a882ef0f72 0x4c444149fd82ce 0x40ae185818ca04f 0x8344fe82dd05ca) (w 0x21c52b49fd9046 0x48433780bca05b 0x1a9c80a502f8d3e 0x1a9435188b4a02b)) (q (w 0x40ce1a68a2ca063 0x207281ac0350241 0x1254635800f0bfa 0x17b42f486530d3e) (w 0x40de40d864705f6 0x40e62f481fd0649 0xadc10f83ab0309 0x4fc2ab8e8b0d82))) (q (q (w 0x253c3d7832d065e 0x1e143bf87310de6 0x64c0d885890f0e 0x40e40ea892d031a) (w 0x198432e85750cc6 0x206c40c834d206e 0xbbc65d86a501a2 0x208c3f9850d024e)) (q (w 0x13dc27a8f6d1022 0x208c44184e10a96 0x11bc1e68810830b 0x9ec40a8a4f0a96) (w 0xfc02080d30d4e 0x1b9c376805f0002 0x155c1d58717067e 0x1bc44a7813d027e)))) (q (q (q (w 0x1ca439781e7137a 0x63424e84970e4e 0xb741728d33065a 0x14344058185056a) (w 0x60404a88230fe6 0x8340838151024e 0x1254611400193fa 0x19c465d869f084e)) (q (w 0x1060ed8f24807f 0xe443298c6b0d3d 0xc940fe89f10bce 0x16f4350405f97d2) (w 0xe446358347012b 0x34e33786550a06 0x12542dc800f1039 0x634069869f0d3a))) (q (q (w 0x206c5f4805f1cfa 0xd34351881f0d4a 0x1a9c40a854b1022 0x1d6a069c0d11032) (w 0x32ec34f8427092a 0x20441a680d30ce2 0x205440f88190a96 0x54435386a301a2)) (q (w 0x34e00089fd041a 0x64c00580411011 0x20647bc8271031e 0x34440d881f0532) (w 0xcb40c0872712ee 0x2fa412d86a50d46 0x11b406982b505ba 0x44fe820d02a2))))) (q (w 0x64fe8e5d1016 0x34e0fe81f51d45 0xd2c24e83f315e1 0x6c61c88c6a827f) (w 0x32aa000c0011045 0x9b45f482ad022a 0x27b85ae 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23021304881570403560010784961347230879629678665793),(1,220453289410566),(7,18943791114692872001869711597862772806),(8,846849518089030855946956030024),(11,1035923583082487945),(31,41377150457384385858636764117683404822),(32,71939757079054428111249543),(34,53199119357155448965939336),(35,20771479608897131179524977966769889294),(47,188591534584077909780270921126004389473378248137326745),(54,544755278406032920444406988938),(71,113261375783055),(72,117659959230615),(74,1121515067961442473),(77,15033966779),(90,56831271426894235342291427456484769871),(91,16309346410),(94,116560246309013),(104,1892477),(105,136905372786861),(110,9187577560622870315190),(128,1058469622188753101),(129,1058466322915647686),(148,102814874558598),(155,102265051635847),(159,3579060206902842753046),(194,1544941850855879661131199059531421673905281440506442080288),(212,71939609680754869359984774),(213,1914091971288039472),(216,9187537015030876299417),(235,16309379303),(245,61147003124512628533347499552801423432),(248,1058466322915647630),(249,15503966415),(262,41875712494133722384587142220974596183),(272,2064570),(274,12953534645),(295,75264229273503114548084790),(297,72542670448848202592682128),(298,1080969475564880016),(299,136901546549337),(302,9298280542513306992820),(305,828762948898046099),(316,1581237),(317,41875732788913053694348331886098727065),(319,7626493056676983223126425174900808),(320,819738705199775883),(323,936862535504150670),(324,623997044361407791257462661287),(348,68010268680575252851663001),(373,1116994424628682904),(423,76473708765686172778922184),(438,138553095626845),(453,123154966519841),(470,1445708812874612768),(488,16040714346),(490,72241619729702993593491616),(497,1044936275129999447),(498,1085495067438088337),(506,9150422813659485626426),(512,1139543212849234093),(513,116562259992721),(516,1094475876802936979),(521,123709286916241),(522,132505379938449),(523,74962293209714411527602344),(533,284757342233196325944452268046),(535,8671010152272834715817),(538,139104932995244),(540,9150548930945954291766),(554,4464580488031405129753),(561,455616342022563348727372857480),(577,1121523865061171383),(588,1008923974476701785),(593,1117015863091470423),(598,1040450275608510671),(620,1117015867454570648),(622,8302034753246746378385),(625,12322843926036474355726),(644,238057152708640),(646,122603935866909),(647,1837537373954220104),(662,75263934305764462627651741),(667,139103053611165),(669,1135030266232520860),(670,1135008273449492649),(688,1121530463204548777),(690,1085496717980573866),(711,2064443),(714,67707852753721205614714937),(715,614090803816416128956676489358),(717,1089998668676251814),(722,15503990991),(724,999917328803635350),(726,8892402627246401388689),(749,869295345208991904),(761,1013430323420307610),(762,1071958427885207722),(763,1013428677307007121),(770,869295345141883040),(775,76171219038350535755956428),(788,1099002567986659442),(789,136901614297260),(794,7261719205697186319521704365908006),(795,1089987120784113843),(796,8781690611767021273263),(804,931039112868091513011654033446),(806,1819518576525467666),(815,75264118786712700272099528),(818,138555109056627),(830,1121515068766748853),(833,9298262511619103187123),(834,9298276039463032750258),(836,1094498966815826101),(841,1523837),(859,14610379815411035881530),(861,1004423126850265222),(863,37783101264010968750751776),(872,3099395317538511470598),(873,218254266155014),(874,164380478373928),(875,4316799350066922192914),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,3023169),(881,2810167),(882,3547451),(884,3481873),(885,3547409),(887,3547417),(888,3416349),(890,3187015),(891,96718234826095207838384153),(892,213310893555784),(893,37783101318056363772248104),(894,1661876646850379798),(895,3252579),(898,68010268698602847581364384),(899,1445681871819456550),(901,3481903),(903,34155991687194967395319822),(906,3055923),(908,2892087),(909,120407060603014),(912,3547447),(913,13872496542762075086873),(914,136355885244595),(920,3547457),(921,1094495120404078731),(922,4206335084797742383176),(923,222656742391880),(924,130307833077937),(925,8929296118144344219787),(926,224306009833544),(927,299616552525258930575983132742),(928,8302034750498034778272),(929,134704335896755),(931,3088719),(933,3481935),(934,3514703),(936,3187027),(937,1080981022584717456),(938,1094475326778867880),(939,594279229125681134249270952080),(940,67103500542406479582478470),(943,3514711),(945,3383643),(946,1035941177416278159),(948,2398328957552807952398),(951,1589832797848731696),(952,1117015867252736089),(954,1121498024323219628),(955,12081045672),(957,195164521971718),(958,2941281),(960,3449191),(961,3481959),(965,1035943925054292115),(968,1139544862318485724),(969,1053958323832209555),(970,65288783476248604570755208),(973,8855301942176215605295),(974,1445717610041311280),(976,36574286124867380446691360),(977,4169450593402942259232),(981,132504104632497),(982,1040432130981970062),(983,3416445),(984,71939572782774669333356749),(985,6825840306605026451488),(989,8855301948225745174700),(1008,15503966383),(1011,12987070831177165439005),(1018,6899901992032109551670),(1027,1135030266030686301),(1042,12322934001327489499206),(1043,9187573052624927580329),(1044,1080959577744744497),(1049,5111783788315420822729688700616904),(1063,15704998003),(1069,8486466149785069477952),(1078,12013895848),(1089,1785981),(1123,1094495120471548102),(1124,14832836817),(1125,8781650092016033931406),(1126,968358042658816138),(1127,911181903773496907051444265040),(1128,3383655),(1129,2941249),(1130,9150621011627119288416),(1131,69518842983037269615321177),(1132,8523413698176957669511),(1133,783720353071489158),(1134,71939757236698009872507022),(1135,36574286156398625823326246),(1136,83571004678233),(1137,136349643186265),(1138,136354877808745),(1139,3449209),(1140,4464580488581832179760),(1141,1445722008624889912),(1142,1661894789933236280),(1143,1697919188905623600),(1144,9150593986187708997784),(1145,601710798849976560801864597704),(1146,70428415494743934782554318),(1147,119311441690777),(1148,3383599),(1149,13577312604388730871887),(1150,299615645461932312132019552281),(1151,36574286124865180886564896),(1152,13872496542763753201752),(1153,1040449725315334286),(1154,1085473625149415592),(1155,36573843430029008950460454),(1156,36574286196931022469922886),(1157,131951059804241),(1158,100617260703894),(1159,1058466873409683663),(1160,1117024664621293736),(1161,74962256325246109492125894),(1162,119311240405195),(1163,71939277598836844201033870),(1164,3023183),(1165,36574286156395326617550880),(1166,1058448728514674830),(1167,11142297321521979711530),(1168,828762948495417479),(1169,76473524293741835720483018),(1170,3023151),(1171,11806425149669892284448),(1172,1785915),(1173,1786042),(1174,129204092354606),(1175,8191322754810400415879),(1176,15705260218),(1177,1094477525801844870),(1178,11437526296992653131814),(1179,1135043461982617785),(1180,1661885444017373222),(1181,1085496714558021771),(1182,837771247731761298),(1183,8154325639884241059904),(1184,1139543212648366288),(1185,626472622171621152804904214728),(1186,1013430877135569050),(1187,1121523864993988761),(1188,1139547611231568050),(1189,106115288629401),(1190,55314591967526261657600136),(1191,3514721),(1192,2892097),(1193,1445708812874547232),(1194,1085473625417785504),(1195,8892344075504450085024),(1196,2744623),(1197,138553096355898),(1198,871584748658219278653379051537),(1199,1013431426891784399),(1200,1139534415280070816),(1201,1040449725382910154),(1202,1139534414675706009),(1203,139103322218696),(1204,1139531116141191322),(1205,8781690611216795689130),(1206,3579064711051689197600),(1207,1058466322579603590),(1208,1071955679106105486),(1209,1445681871819423758),(1210,123709286916303),(1211,3383607),(1212,1445722008624758840),(1213,2629943),(1214,19647073926779507122053142),(1215,76472860111866094232944800),(1216,3449175),(1217,3383639),(1218,3088727),(1219,1035929630799093894),(1220,3547439),(1221,1950085030084919310),(1222,71939757254718455763255434),(1223,64685131804301781553561614),(1224,1040432131183337622),(1225,139103053766856),(1226,136345952133207),(1227,136354474958935),(1228,2892119),(1229,9187573042176412975271),(1230,1121530459983323305),(1231,9150593972441799458873),(1232,106114953126063),(1233,869296444988956825),(1234,1139547611231617208),(1235,1589797059895279630),(1236,842269349062525062),(1237,8191340775807120490643),(1238,8781708627814328426662),(1239,1062978718233223343),(1240,14899863727),(1241,986402131471908998),(1242,1139547611231699122),(1243,1094504467595583658),(1244,2398292928205429145614),(1245,824254950418882710),(1246,3383631),(1247,2892111),(1248,1540350375411367958),(1249,8892344075504718643412),(1250,1139547611231748312),(1251,9335137999662871871633),(1252,1085494517078286505),(1253,1121520015226888345),(1254,14832279698),(1255,12416549031),(1256,990912328639307915),(1257,1044962120432017583),(1258,15973671119),(1259,16912933043),(1260,13208413754460270542886),(1261,1094495120404332698),(1262,66196252509633430609363084),(1263,8781492448984833335435),(1264,932347939015483531),(1265,74962293218737005958398120),(1266,8781519474430888452238),(1267,842274297670213779),(1268,72846562295392469431746720),(1269,3481969),(1270,133605831188693),(1271,76170628670473784838586524),(1272,130857655943341),(1273,1135039063399211180),(1274,1080987070167130256),(1275,8523395675534191083655),(1276,11806208971939372072977),(1277,6494024117452704669832),(1278,23021304881570403560010784960572449614135368015937),(1279,1116998273120780461),(1280,7084382987553988771984),(1281,932325396946477190),(1282,113809252556943),(1283,1071986467646341232),(1284,71939277589826895831220359),(1285,65289669010057027776749704),(1286,1135009373095297180),(1287,98967926169768),(1288,101716906614956),(1289,73450877460088965743984778),(1290,8633918497494601515146),(1291,13872496542762679066649),(1292,226503757791264),(1293,2398292928205697581070),(1294,589328980125787104889837568134),(1295,71939277558301695017074823),(1296,71939720181062681064751242),(1297,9298167940976341516444),(1298,1116976274834137143),(1299,131949784834155),(1300,132505379938511),(1301,85222285721734),(1302,13208332681418425950255),(1303,1071985919098314891),(1304,71939757236704607076925582),(1305,1071985919098216587),(1306,11806461178466844147744),(1307,13577312602189237444625),(1308,13872496541113814548536),(1309,1139543212648317098),(1310,911186135677808726171221499951),(1311,139102985822317),(1312,105561236906039),(1313,869293696008683665),(1314,1139516820946157713),(1315,9335052420824927125704),(1316,8191340775256492564627),(1317,1117027414004408500),(1318,1445686270402904086),(1319,2398328961401299927062),(1320,8191345281055680061587),(1321,139104060407989),(1322,130853629173902),(1323,932341341543014542),(1324,9335169527061367455956),(1325,102266796662930),(1326,1103514963975757970),(1327,133605831123122),(1328,1085497268072161446),(1329,2064602),(1330,1085491220020134095),(1331,65591900464948588764602508),(1332,5030644245775446526262239909232811),(1333,1661876646850478150),(1334,9150449786876590481433),(1335,16645005533),(1336,1049460773398061206),(1337,1013431426891849943),(1338,8191349782456284315798),(1339,8191349782456284356758),(1340,123709622509772),(1341,864793395117564060),(1342,968389382498336903),(1343,136904298930380),(1344,1116998273120706712),(1345,100617260728470),(1346,569519521608697314683253260488),(1347,623997044361407791259610415304),(1348,123709890977992),(1349,9187577558973267247304),(1350,1121515066820534441),(1351,69519986937908557633470598),(1352,8486326530506415587462),(1353,106115020226720),(1354,16040878255),(1355,138555110105300),(1356,1121520017039089872),(1357,1099011915781652655),(1358,8154442781860312916155),(1359,132506252378321),(1360,8539496118570289373311757392994342),(1361,1094477526070509718),(1362,1013431976446238880),(1363,74961702850856956909060248),(1364,1094477526070542490),(1365,106115221528736),(1366,1013431976714641568),(1367,139104060383445),(1368,8486186851289478258712),(1369,40213812376413816909377341111314006216),(1370,1103503417626951836),(1371,977398780709625990),(1372,3579082729848245190688),(1373,1099011914909311159),(1374,101716906573991),(1375,8966117539351138853014),(1376,9335110969269954388122),(1377,16175128798),(1378,8966135555399117086874),(1379,8670983144970466771151),(1380,12986944727638752886809),(1381,1121530462063894697),(1382,136905573990569),(1383,999917328870744214),(1384,1400655221998616608),(1385,1080982122229792827),(1386,8154384215269987958920),(1387,118209782145162),(1388,1135043461982658740),(1389,999919527894032538),(1390,98416760938634),(1391,1094498968359362743),(1392,8302034753246612430993),(1393,1071983718934585510),(1394,70730351792736862400528588),(1395,15906275496),(1396,76473450421187801912041673),(1397,4464634531777360625696),(1398,72543851211628798608523421),(1399,1544788004408262688),(1400,29319698144468883111936022),(1401,123709622419609),(1402,70729761424860112020193434),(1403,515043509127709532471063355532),(1404,1040449725517127830),(1405,8781650092566124912779),(1406,9335124487216131956941),(1407,29319698112943136233275424),(1408,8781442908838840983698),(1409,1085497818096238760),(1410,594280740356715601728207913034),(1411,8966176068551893532811),(1412,1071953480082833547),(1413,8892402627248079167657),(1414,12987052816778052313120),(1415,869295894494970001),(1416,1035925232752582790),(1417,71939757254709658328088714),(1418,100616656593031),(1419,55616491349509745386070151),(1420,1139534414675976345),(1421,8929061902373466046630),(1422,29319661219450040407744537),(1423,238048629948448),(1424,194068164837408),(1425,999917878962176135),(1426,8781650092566125297799),(1427,8781618568468245332103),(1428,34156139369260889183813712),(1429,1071985919098462378),(1430,1950088878576943126),(1431,69521425955105635693084872),(1432,8486430115490425069607),(1433,569519823360496332880223518854),(1434,9335151511563212128460),(1435,623996742240588306150480822446),(1436,8486331036855090659496),(1437,71032878404550149388493005),(1438,75264487744112722557165768),(1439,13208413754460270772294),(1440,824256049930616982),(1441,1589819052812550166),(1442,869295345343209638),(1443,824257699600760999),(1444,8744815153412415324328),(1445,101716839465128),(1446,15772401839),(1447,1121529913046130869),(1448,8781699616766715854990),(1449,106392593294463480296775777),(1450,8781690634858375987335),(1451,100615582834774),(1452,1121530463808970968),(1453,1139547611231781084),(1454,623997044361371742119478616244),(1455,8929066404873044705419),(1456,1080992019110232231),(1457,5132066197314388150353245138157755),(1458,9298276039463033012434),(1459,8892402629995448893585),(1460,8892344075503443116185),(1461,73450951463264431780536494),(1462,8191340772507713495179),(1463,74962293209729256948105416),(1464,73752592536779443454320793),(1465,1139544312226996437),(1466,3579082729848245256224),(1467,71939794188743398680805580),(1468,207262304370720),(1469,4464580488581832179744),(1470,76473561182725834091962572),(1471,1139544312227045589),(1472,1657439569421598768),(1473,1013431976244936864),(1474,73450951463264434129682638),(1475,1085498367919128681),(1476,1139544861982859464),(1477,100949475365906288218857546),(1478,98417969029258),(1479,98416425255046),(1480,7933036814230610911367),(1481,119861331779735),(1482,4464634531777360429081),(1483,1445686270402904102),(1484,101167352135815),(1485,1121530462130938039),(1486,9003105606939157643476),(1487,76171477315273469722001586),(1488,8302034752697057648785),(1489,1013431975707648145),(1490,1445722007819452472),(1491,299615645461891771489036132384),(1492,4888650045273050160963861810184224),(1493,1040432130444902538),(1494,626470506182366823995866988688),(1495,8191322758108935544970),(1496,828762948696940713),(1497,34156139369251542462447686),(1498,1071985919097937995),(1499,76171182144862937690120394),(1500,1982698),(1501,91819019985034),(1502,626470506440742849764356899020),(1503,188570606698528),(1504,824242854582960266),(1505,1932088225909260358),(1506,12953387165),(1507,15772401871),(1508,15772426447),(1509,12416549032),(1510,76473745650166570851860680),(1511,9335174027361318961352),(1512,999920078252826699),(1513,8892402629447505019053),(1514,34155991687204313848217632),(1515,13208337187768711700559),(1516,999917328870269063),(1517,8781713157805590683853),(1518,3579082729848245190685),(1519,1589819052812550214),(1520,4868347825002214209403656698527776),(1521,132503232192657),(1522,626472622208456089759858819225),(1523,1441205211435040793),(1524,76169411027718040785748122),(1525,8892402627248079315142),(1526,8929296117045168758982),(1527,1085498367919333575),(1528,1085498367919333552),(1529,2908499),(1530,76171477315286115515269330),(1531,15772475506),(1532,1094504467595583690),(1533,1139544311555875029),(1534,9335147005214604058805),(1535,1040432681274646678),(1536,1917146),(1537,123624987840968476690931730),(1538,846853145309220565352855535686),(1539,98967926177959),(1540,1085496717980950733),(1541,8191322758108935299207),(1542,8523395679382683197575),(1543,827043686533867342118183862342),(1544,62871706699349633019265160),(1545,8966104026352293486731),(1546,8670969634721742938251),(1547,70124486732194071539032209),(1548,8670960626972128403595),(1549,534854176828931903333271257224),(1550,1071983720075436198),(1551,76473192009122789901680778),(1552,1139544311220289714),(1553,29319845722928921511723030),(1554,544988887400325145),(1555,8929066404872709161106),(1556,76473450479736795956920521),(1557,1139543212648243401),(1558,118207768879242),(1559,63475173277808086433841299),(1560,73148203431966121018425546),(1561,8929282601297611768013),(1562,8892344075504718610592),(1563,15771517030),(1564,12618036865563303231567),(1565,1540347076943732806),(1566,623994324130717185556325417147),(1567,139104932995265),(1568,8929224050653896777929),(1569,968384434159108234),(1570,1094477526137757862),(1571,1094477526137757735),(1572,534854176828936409132123234440),(1573,139100771745960),(1574,623997044324505297010300420268),(1575,121510733349021),(1576,1085473625417711761),(1577,6774587278111916776881606179225670),(1578,8191327264457543041159),(1579,9335137998013805895825),(1580,1071984816164249742),(1581,8929061901822569136274),(1582,136905573728345),(1583,15772475614),(1584,1085496717980852429),(1585,136903762043084),(1586,5132034008455146133830219586699419),(1587,1008925627905581208),(1588,71939646596776410427867342),(1589,136903761952921),(1590,16175161566),(1591,1121502421899804825),(1592,66801121355898407332552840),(1593,8892389116998885998797),(1594,12416614577),(1595,136901614207129),(1596,1139541013624946888),(1597,1121523865061171353),(1598,8966117539901095518355),(1599,1139547610493149365),(1600,986391133134340230),(1601,1099011913835569335),(1602,1090000867967975594),(1603,76473487373224943644418235),(1604,9298280542512233455817),(1605,139100771786920),(1606,842273746773524627),(1607,1121530462130856117),(1608,16443654365),(1609,255044967790932805512935505942),(1610,1121523865061089449),(1611,1121523315305275561),(1612,1917043),(1613,65288783422205408773849233),(1614,75263602025646816876478609),(1615,1139543212648169577),(1616,1139547611231748280),(1617,9335137998015416770772),(1618,842273747646120104),(1619,8523238036351483216022),(1620,977398780709626007),(1621,1121529912375042229),(1622,1121530462130831532),(1623,1094498968963309715),(1624,9335174031210750632136),(1625,9335174031209609765079),(1626,73450729886136926427529384),(1627,579422437386256546727319519370),(1628,8191340771957957787802),(1629,1121529911972421813),(1630,76473745663680668939780273),(1631,1040430481714544807),(1632,1058466323519676623),(1633,9335174029561080512725),(1634,134704336044232),(1635,9187564044322335940742),(1636,8892402629445894381713),(1637,1103511116020621519),(1638,139100771680424),(1639,8191340768109532520602),(1640,8670987650219026014347),(1641,76473708761182573084483798),(1642,139101174333608),(1643,16980123816),(1644,8265136760399987286172),(1645,1139516820946100369),(1646,986391133134405766),(1647,120409073868934),(1648,2064475),(1649,121510599155912),(1650,8966176086144348250251),(1651,8966117537701804040339),(1652,8966117539350199099539),(1653,1139543212648243404),(1654,1117015867454570701),(1655,1094477525197996179),(1656,106114214731921),(1657,1661881594719895584),(1658,34156139369260888915304480),(1659,12987052816778589241376),(1660,8781695141206782566535),(1661,599230082440861471039386992786),(1662,1040450275608486035),(1663,914332989407846546),(1664,134702590951592),(1665,9335169527061703000269),(1666,1121523865060974745),(1667,1121523315305160857),(1668,130306356682952),(1669,34155991763778151360233489),(1670,96718529974000387191210001),(1671,8966104026902922125513),(1672,9335174031760506552529),(1673,9335174021314206367904),(1674,1139544861915709645),(1675,1121520016837714127),(1676,136905573990581),(1677,106115422847144),(1678,1135041812513890484),(1679,76171514204269013099806900),(1680,106114953126033),(1681,100952795824878851417890895),(1682,7626800096939443895885715120914528),(1683,116008611299462),(1684,116009685147786),(1685,68613440138143526198296711),(1686,8191327264457945694343),(1687,128655075008566),(1688,73450914511222893544947859),(1689,37782510927659966457446429),(1690,4612122915974116933661),(1691,9150404751430072582169),(1692,1058448728716075162),(1693,1860030631871299598),(1694,37782510941179012280877088),(1695,8966189605742276329642),(1696,8781618566815152193671),(1697,1117027411990945979),(1698,103679242340182379806327104858662814994980342373905300398197448736),(1699,12550733981),(1700,123709890822301),(1701,102816485294234),(1702,133605831155925),(1703,8781442908838572466311),(1704,72846451542859436610936974),(1705,1094503917571219669),(1706,8892402596458196713614),(1707,71939277553795349765021835),(1708,981904030141407378),(1709,69520872399639044158505094),(1710,8781546491630270398599),(1711,999920078253801619),(1712,9187564045425740357849),(1713,8781695141208057569449),(1714,5030594721826793219665755435696280),(1715,34155733468823776722681870),(1716,70427603630808318149271692),(1717,1049465169229701263),(1718,15532703509397612847192),(1719,76473524293741835653087377),(1720,85768417058849),(1721,73450914551754191149842636),(1722,1121529913046163637),(1723,1040428282691272873),(1724,12953542824),(1725,1085498367919390893),(1726,76473081472792229632860314),(1727,15772377295),(1728,10403111055),(1729,968391031765778567),(1730,16175055055),(1731,1135012671294611612),(1732,85768416796689),(1733,75264487744115471537578184),(1734,1085496714558021774),(1735,9335052420824927109274),(1736,124258908258418),(1737,8191340772507713200275),(1738,14899863598),(1739,67103352950441140731068550),(1740,4827785482278861670450123736801302),(1741,139104932790453),(1742,7084094723636960100384),(1743,8265082710607321956496),(1744,8191340776356541169818),(1745,1135012671227527324),(1746,8966135548799832473746),(1747,69521425950599287017750662),(1748,1094498968963571890),(1749,73450582456316567458594962),(1750,9298086833846011830353),(1751,1040432681274695830),(1752,1135039063399309484),(1753,8781690629910171271334),(1754,105563586043937),(1755,8781636581217151434894),(1756,1040449725651321031),(1757,8781708649257691111594),(1758,599232499111764944048062873734),(1759,6862837375892594237487),(1760,1071985917487825005),(1761,71939609680742224103784590),(1762,9187577545775906037912),(1763,175934745804832),(1764,71032730830600308289519770),(1765,138554573168844),(1766,1071983720074961031),(1767,8634098642579275219111),(1768,9335052420824389886106),(1769,1657454969026912304),(1770,4908892835657731691631724427624587),(1771,1089992620221554834),(1772,8486511180284925698087),(1773,76473524208164645633589402),(1774,1360178899908419626),(1775,68010268703105896915665053),(1776,1049465171377447046),(1777,1035947225669755014),(1778,9335174031210079281335),(1779,9187564047075276095689),(1780,9335174031210683580598),(1781,1071985919098724522),(1782,133055739748507),(1783,79170139185167),(1784,113259361722383),(1785,123158188392481),(1786,105560699969583),(1787,12322888959833724805134),(1788,13577312602188029493265),(1789,138554573013104),(1790,67704015349025832409096224),(1791,72543814246023676207759392),(1792,255035295166715121084143968278),(1793,138553499271264),(1794,594280739987681627871027519520),(1795,134155586650226),(1796,824256600088977543),(1797,9298276039463032791218),(1798,1085464278964977830),(1799,102816283992218),(1800,1116998273120755879),(1801,71939609680763667063554182),(1802,8966189605742276296870),(1803,1071958427885191337),(1804,1860043827621675046),(1805,995415378779332754),(1806,65289410570967669760229511),(1807,139104597278893),(1808,71937949244090909535092874),(1809,9150670557827942441133),(1810,9335169526511208620205),(1811,9335124487216131694765),(1812,1139539913509036205),(1813,833262149740863630),(1814,1080977166776803345),(1815,9150566928848098377817),(1816,75264524673634614730367152),(1817,36574175471427282584936465),(1818,1139543212648366256),(1819,601708380518645410685210747014),(1820,70730351788228314701971594),(1821,71032730812578761746538634),(1822,1058473471284658342),(1823,869296445190406312),(1824,106115288719532),(1825,16175194339),(1826,435806883542358030672054009992),(1827,55616491358518594042486920),(1828,8781483441785578791054),(1829,8781708649256550097071),(1830,16175194158),(1831,1135028616763613340),(1832,8781708627814932406441),(1833,1121502421899878560),(1834,15973753047),(1835,684626314707345437),(1836,1013432525933666450),(1837,14967038048),(1839,67103352950441142543122578),(1840,24181431311148993462222862),(1841,8781442908838773792903),(1842,71937986160098704962502801),(1843,788210208870621318),(1844,96217066512527),(1845,2398328961401300058150),(1846,1139547610761887858),(1847,1067481219825541326),(1848,1071953480082710663),(1849,1004399485672153223),(1850,130304208887976),(1851,71939314343690258917744806),(1852,1085466478122492072),(1853,132503232192687),(1854,11611234429),(1855,7600761199081552486428),(1856,1085496717980590253),(1857,9187577558973266985127),(1858,623997044361407791257462669479),(1859,8670969634721742692491),(1860,8265100726655300206736),(1861,12987016787981905813536),(1862,15101305032),(1863,589330187723269991831885406374),(1864,9335137971074227364009),(1865,13577348635934797389872),(1866,111225640025577860217970735),(1867,134705611301043),(1868,238048629882912),(1869,1785971),(1870,1982682),(1871,9187577550725185020087),(1872,1139543212648267957),(1873,1121528814205984944),(1874,1917019),(1875,1917114),(1876,1982523),(1877,70730462473201304657838284),(1878,7121276471302152790049),(1879,134155586912370),(1880,1094503917571219657),(1881,16175055023),(1882,1508732266602610702),(1883,13208337187767973437478),(1884,101167352160406),(1885,599232499111751435999570624679),(1886,101167351849095),(1887,139101174399144),(1888,74962256325246109491724454),(1889,106113677393936),(1890,869283246352506959),(1891,9298276032309361516649),(1892,594279229125663118201359810704),(1893,15101190319),(1894,14966972506),(1895,71939794188743396533059756),(1896,9003105614086855344295),(1897,73146875104243433854083241),(1898,136904768422069),(1899,8265069165717538734161),(1900,932341339932188806),(1901,1098979471732318311),(1902,76171182144862937689718954),(1903,589330491578245561001303982219),(1904,70730536269184798213693594),(1905,9298276030114096889970),(1906,9039904513996642492566),(1907,981870491076845706),(1908,819740354534367366),(1909,8892389086209204658342),(1910,1013430877135913114),(1911,1067447680156934282),(1912,62871780364736984255660168),(1913,968375087236792473),(1914,72846562340433964538658987),(1915,869296445190471852),(1916,76171477315281164759933111),(1917,5111781311830583937523975525310631),(1918,5111783787408689352836095596200105),(1919,15973703895),(1920,15973703887),(1921,1013431426757615773),(1922,73450729886136926427553966),(1923,1135041812513841332),(1924,13872496542763753201720),(1925,102816485367922),(1926,1094498966211616915),(1927,986403781008244890),(1928,1099011914909573335),(1929,8966117539351138852999),(1930,8191345281055143190685),(1931,139104395731121),(1932,9150620988537844391975),(1933,134154512908402),(1934,8670969634171383144587),(1935,102814740209754),(1936,6789226074074460078218),(1937,6899906535768945041562),(1939,7121285486199533084817),(1940,842270998262898835),(1941,842274297670353043),(1942,896317493198766215),(1943,1094477526137757831),(1944,6899911046515666509959),(1945,8929287105995609694383),(1946,106115422912680),(1947,2810232856466327010672183194753571564618653870),(1948,106115422937267),(1949,1585390220311461920),(1950,591806069462254909340568404172),(1951,16040910926),(1952,1139547609755197624),(1953,65288783485251954930679943),(1954,136903225057464),(1955,7674777890850203615367),(1956,75263934283242612441890950),(1957,9187491977930661314694),(1958,8781474434036232470663),(1959,1071952930192801931),(1960,616566078620208645728298672294),(1961,16980074664),(1962,828762948696760467),(1963,1058470170803429546),(1964,8670987630975357599883),(1965,118209782145048),(1966,79172420902959),(1967,15101321306),(1968,968375087236792467),(1969,1040432681274720431),(1970,589329282504815960585776996486),(1971,626472924403067052012930293960),(1972,1917053),(1973,1094495120403939478),(1974,1982589),(1975,71939166783244619765596315),(1976,113256610586695),(1977,1094502817254269129),(1978,1094495120404390089),(1979,8191291231260732776587),(1980,41875509662610045632269703040923304075),(1981,8781447412438468468878),(1982,2398328957552807985190),(1983,1139544311555645621),(1984,6899915548466362048683),(1985,1441214007527989280),(1986,6899911046515666370695),(1987,1135039063398908045),(1988,1121502422369714342),(1989,4868293345967603203088656224075916),(1990,279794095952431733781381193750),(1991,8191327264458147258515),(1992,9150688561780017922200),(1993,1076485117055426698),(1994,1116988926331912283),(1995,8781442908838773768327),(1996,1824026575072108616),(1997,1441218407722131481),(1998,747805852612901954708832616486),(1999,98967926202513),(2000,8781708649257690808459),(2001,6863017558368784269427),(2002,1094495120135913672),(2003,833266548458487961),(2004,101717107900569),(2005,8966117539901095764115),(2006,8781708621766947094667),(2007,71939609680763667063554191),(2008,8781582524825738797191),(2009,71939757236704607144108167),(2010,71939277607841844432085131),(2011,1121530463808970936),(2012,1121530462734844057),(2013,8302034751044568981649),(2014,13577312602188029632529),(2015,8966135553199758000274),(2016,4827792911429812183138106617438374),(2017,1013429227197423769),(2018,9335137998015349260457),(2019,64684246671374755394920582),(2020,9335065933273479315616),(2021,1013430877135978650),(2022,1139543212648267893),(2023,1013431976714248337),(2024,128657222451259),(2025,133055268962363),(2026,1085481321462112361),(2027,1121520017106231513),(2028,9187491980683265704093),(2029,76473745663677919422783641),(2030,9335174031210683621558),(2031,950361788171845811),(2032,1085497268340654256),(2033,1139543212648169648),(2034,8892402621749917253808),(2035,1121530462734917785),(2036,604188189753721874775044161715),(2037,9335174027912148689113),(2038,601710798849972047855851192454),(2039,71939757254719005586440331),(2040,1071985917487882413),(2041,824242854582894726),(2042,626472924366146514227314466984),(2043,1139544862318485597),(2044,7969822186296535220247),(2045,194076217974816),(2046,12282405030),(2047,8892402629994106716329),(2048,8302034753246813847705),(2049,1085495617529675945),(2050,73146875104243433854066857),(2051,9187491980684071370912),(2052,4868293345967713892560297736126604),(2053,616566985941803192001534238888),(2054,11142189240628413808657),(2055,1441218405574565920),(2056,8965959894120512241802),(2057,15705260157),(2058,16242131069),(2059,138554170064950),(2060,37783396393906147640672288),(2061,226503757856800),(2062,170978420654112),(2063,36572404372303933834838048),(2064,11843737490176990248977),(2065,1544941102567052540277348531166655048837657910088464785473),(2066,76169411027720789564817562),(2067,102814874558589),(2068,36558212113103238018719132158387601440),(2069,102816418168989),(2070,932341341543014539),(2071,5050921695457142097615672568889480),(2072,16242262141),(2073,108202661326189092844003375),(2074,65288783422201560281809041),(2076,623993719556978276318468980892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573715,get4 s2573715 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573715 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a4005802b1e85 0xb5c4f3869f0d06 0xa4c08a869e867f 0xd2e16b8be9055a) (w 0xab481c80e1007d 0x225c02b805904da 0xfe40381391126 0x134c2658b151691)) (q (w 0xcfc45a800b190a 0x279c136826105f6 0x2f0415643ab85ae 0xfc09a84f70756) (w 0xb5c4f381510302 0xfe35186a70d4a 0x3de419f81b113e1 0x9846c38ca50302))) (q (q (w 0x9ec1a588b5112e 0x1a9435386a3007e 0x4411803f88da 0x6407820d13fa) (w 0x86a0d8c2930319 0x7c55b420d8112 0x6000881684f7 0x25742aa849f0fa1)) (q (w 0x201473f8cf6867f 0x23146d68cf68697 0xcfe19f834b0a2e 0x1f321a5c54b1021) (w 0xeae71687c307ee 0x405444d86ad1185 0x604d800088df 0x15541fe849f1179)))) (q (q (q (w 0x16cc2ce46e78aae 0x1bce38c829a8ddb 0x18d238bc1470301 0x1c7c3c1875f1382) (w 0x20441a6829f0e3a 0x87450346358a96 0x31ac69a800f077a 0x38481784951192)) (q (w 0x24b401581930c6a 0x9c402f8f790016 0x207c40c834d04ce 0x1a8c06888111036) (w 0x1fcc270854b0d4a 0x1c5c0b381850a76 0x141c0a882ef08da 0x203c411825b0002))) (q (q (w 0x1cc4807405f9016 0x127c2aa81858ee6 0x202c02f88210c6b 0x42838151101e) (w 0x1c5e351882280bf 0x2ad432e8719903e 0x139c2758be90316 0x402f81470a76)) (q (w 0x14ec275902480bf 0x17fc40d44eb828e 0x63412286410d4a 0x3a2c17283ed103a) (w 0x127c4a788210aae 0xcb469988110e5e 0x14ec0c087f30a96 0xa0c411880f028e))))) (q (q (q (q (w 0x54402f82b509d6 0x1a0a02fc0010a0e 0x275c02f428388ca 0x60401f90228eb7) (w 0x203c3ad814709d6 0x26c000805f1046 0xfe648869e8003 0x293a000c001102d)) (q (w 0x135a02fc2bd01d2 0x1a7c34e845f06fe 0x1d6e2de834689d7 0x1dfe2dc824b0c85) (w 0x8c410b47cd881e 0x1f624aec1cf100b 0x1f723ecca251a6e 0x1f5a4e0ca2514da))) (q (q (w 0x65410c49fd81d2 0xb7434f4a07846e 0x249c40e467b8cf6 0x29b63b98a258e62) (w 0x207a5a4c66d1739 0x8a440e4d378d5a 0x32b63368cac9b0f 0x36b635686b11169)) (q (w 0x20541868cad1a6d 0x38b624a867b0a96 0x207472ec2291571 0x1fcc21a8e7f8a16) (w 0x152c0a8880f102a 0x38b440b830d1012 0x38b63668001061e 0x9b4792c54b1d39)))) (q (q (q (w 0x3de61368e9c9e87 0x204a80acb990015 0x1d9a716c54d1c5a 0xc3c0004e199c32) (w 0x3f5440e50238d9a 0xcc44938691043a 0x1dcc3b5873111ce 0x127c15f850b0aaa)) (q (w 0x203c40588210fe6 0x54440a90230302 0x3f5671688090a96 0x3f52811c39b0bd1) (w 0x632812c54b1ef2 0x77c811502f8592 0x279c80a50238d9a 0xb4c1648c4aa06f))) (q (q (w 0x40de81190372073 0x1fca81dcfa90559 0x202475285fb1cfe 0x3cc7f94e7f893e) (w 0x1ac481b881aa07b 0x203c0a888211cfe 0x40947ea8ecd061e 0x205c36680011c5a)) (q (w 0x602716c54d1026 0x3a643cb4e7f861e 0x21d435588789d33 0x168463b869c9fab) (w 0xcbc39689eb147a 0xfdc4b64a3d8452 0x40de40e90258452 0xfdc3d1503f892a)))))) (q (q (q (q (q (w 0x16841f150418452 0x253c821c6330ab2 0xcbc396872f13d6 0x2074172822907ee) (w 0xc241868435031a 0x54440b880f1022 0x202436680011c5a 0x89c03b8a1aa08b)) (q (w 0x411e1f68fe29437 0x41262368e2d0a9d 0x412e3e882bf0f79 0x2084826c49f206d) (w 0xfb45f18642a09f 0x253c34885590b42 0xcb4395872f11ce 0x414624f86cd057e))) (q (q (w 0x16bc2bd8fa50cb1 0x41444054fa58b76 0x204482788210612 0x205c407880902a2) (w 0x38b4822830f0302 0x17a2827c6cd0002 0x95c2ac5053873a 0x1cbc4f5894f0c66)) (q (w 0x8a41fb832f0e5a 0x4156366905284af 0x3e1616b80f31f09 0x405282bcf310015) (w 0x2d0a80ac13505ee 0xfb456f8559084e 0x13402980a90af6 0x127c0d9819d03be)))) (q (q (q (w 0x2d0e43d818d0016 0x2a440c83ed1925 0x13402981b3033a 0x2084005818d093e) (w 0xbf407081111686 0x9b46228f2f055a 0x17b2026c9e702a2 0x6742be8bb912de)) (q (w 0x1b34158818d162a 0xbd4184830d13ce 0x41542fd90369687 0x2ee4410800b093e) (w 0xbd44088b4301e6 0x5444f386cd0002 0x2c0ef8bb89687 0x1345a18b9905fa))) (q (q (w 0x20241868309202a 0x203c4f386cd0002 0x411418781811c5a 0x413c82486cd0002) (w 0x48279039102e 0x37d4319404d8d9a 0x1dbc7454b4393d6 0x1524409476f87ee)) (q (w 0x1dba649c04d14c6 0x11a405e50398452 0x3a2c4a88926a08b 0x413e2a48a62a093) (w 0x138a73fce7f1925 0x34140c644e38e9e 0x1cb44f586330b42 0x34161fb8229065e))))) (q (q (q (q (w 0x251c2dc881d101e 0x2044186818d05ca 0x54440984c50cf6 0x411c40d5059902e) (w 0x253c5f186b10aae 0xcb4824872f103a 0x20543f982bf0a16 0xc24407880b1042)) (q (w 0x205c823c8090a92 0x59c82c88131022 0x5444048c931cfe 0x204a649c04d1c5a) (w 0x138c2ab404d809a 0xc3481d44e38ee6 0x40ea716c0f704da 0x38b469b4e7f994a))) (q (q (w 0x1342a4904f102a 0x324e495804d9926 0x19b440f4e2d8a96 0x416e35488a6a0b3) (w 0x10d42f78a3d1039 0x207c18e866d16b6 0x153c0c085290d5e 0x38b4110880d02a2)) (q (w 0x37da51ec04d1012 0x10d275ac1931d6a 0x874114881d0802 0x15d4819505d8d9a) (w 0x23447ee8de91032 0x1abc40d8727103e 0x204482e86b3065e 0x544110880d1016)))) (q (q (q (w 0x1344098e2d1012 0x41862a58a62a0bf 0x2034831c54b1251 0x127c8108d0ca0cb) (w 0x408641087b9102e 0x2024716880b02a2 0x18d2833d05f1026 0x205c40588150a16)) (q (w 0x204c2a587f31042 0x15547fb881a8c6b 0x198c826894f0d66 0xcb457588230e5e) (w 0x203424f82bf1a66 0x208440b880b1022 0x419c0b386350fe6 0x204c404815120be))) (q (q (w 0x203231ac80f009a 0x9142004ff7809a 0x204412b881d086a 0x3fdc831858f147a) (w 0xb5c40481510d9a 0x226a31ac8170c6a 0x67458d4a3d8d52 0x127c1fc896c9fef)) (q (w 0x20440a888210f72 0x25b640986351c5a 0x207413f83ed193d 0x253c8128b0d0ab2) (w 0x1cbc28a851111ce 0x206c41186af0e56 0x127c354832f1572 0x59c3f988210d66))))))) (q (q (q (q (q (q (w 0x2034408815112da 0x202440986351c5a 0x2dcc1a3427f809a 0x207c6b7881a8a23) (w 0x1aa441186af0d66 0x89c3dc854f103a 0x203413f821d0452 0x205c02688091c5a)) (q (w 0x9fe7ed89a4809b 0x367a026c04d101d 0x17ec2f48fe317e2 0xad415845158d9a) (w 0x18d61048331031e 0x13602685491925 0x31aa4b6c5ab0d41 0xeec3ad4b0d80d6))) (q (q (w 0x6fc33780ad014a 0x3e2a3adc6a10d3e 0x182c1e086070772 0x26942698c6b1962) (w 0xd40d980a48783 0x224c35588968c17 0x1c09c48939b5a 0x14c3054c93800a)) (q (w 0x311417e830b031a 0x182e030830704da 0x311417e81b313f5 0x367c3204c9f84da) (w 0x347c64a4d6f97e2 0x63401a89fb037e 0x2f4a4fdc2d703a6 0x1a7a5e9c6cd048a)))) (q (q (q (w 0x1abc43c46798cf2 0x36b62dc86a09a3f 0x2c6a716c0d70235 0x3e2e35089a50372) (w 0x28f27edc1b70561 0x141c7504a3d8d6a 0xd043018b62a04b 0x2b345458cc3031a)) (q (w 0x22cc33d866d1fba 0x326a33dc8bf1176 0x9947794b6385a6 0x35c08f4c9b8592) (w 0x271e36689c6a0bf 0x33225ffc2d317fd 0x1840534cc98d9a 0x17ec5f88510a0c7))) (q (q (w 0x15e47b24511938e 0x1a0c34f50678d9a 0x41ae7668810a0d3 0x313235fc15d0d7d) (w 0x1b347d7506d85ca 0x2636366898c9f5f 0x1eda2e8c5d10791 0x208a837c15d02ca)) (q (w 0x9b440f50719ed2 0x41d63588814a0e7 0x20625d5cbab0af5 0x31ac33e50778326) (w 0x6342fe834705ba 0x1f3466486410b6e 0xf96366840f07ca 0x35d45e9906d0319))))) (q (q (q (q (w 0x16242c385750b42 0x75c40c8193069a 0x19f61f288110d9a 0x1a7a3e6c2e51b59) (w 0x6345e9c2dd0ce2 0x17f45b34dad8f9a 0x260c05a4b678d9a 0x1af4347506d937a)) (q (w 0x41b43b3879f0aa6 0xfb420d83470896 0x64c48385a10c86 0x3448358819069a) (w 0xafc24f86a70d46 0x64c75b50799042 0x22fc35288b29d6f 0x226c35888b89167))) (q (q (w 0x127c348489ba026 0x320c40f5013857e 0x294586875aa0f7 0x1c46f882e5006a) (w 0xc2c1838eb5031a 0x3443f9881f1032 0x41ac1fb86bf0d46 0x208c53184e10a96)) (q (w 0x1a8c2d18c368d7f 0x1d6e15f849f11d2 0x402432889f30bc9 0xe4403580710a06) (w 0x34740988047189e 0xc941f184d318d6 0x6240df869d0d42 0x7d483582510f76)))) (q (q (q (w 0x298c35f84e104aa 0x1a9440d875b1042 0x208c40486cd103a 0x37c41fc8eb4808f) (w 0x35c419746bf8f72 0x1e1c6d687310616 0x1afc5b3867d18d6 0x1a8c068881f1032)) (q (w 0x220c270854b20d6 0x1d6e40990711046 0x2f8c69a83070fe5 0x20646d686bf092a) (w 0x41ac35180d1103e 0x1d6c0fa86a71d9a 0x202c02388231012 0x1b62023c04d1026))) (q (q (w 0x2cc32680ed0086 0x24d414e8f7d0ed2 0x207c0eb88190326 0x239c34786650cce) (w 0xcac393872b12ee 0x11c41082bf093e 0x202c411880920e2 0xfb45e140439026)) (q (w 0x27c46648785070e 0x20646d6867d069a 0x204435180d1103e 0x208c36683e518d6) (w 0x1ee45b388131016 0x8a440e9071044e 0x41e4021821d1012 0x41c440e87b916ce)))))) (q (q (q (q (q (w 0x10c10e8229044e 0x204c406880b1046 0x138a021c8090d9a 0x59403b832f0e62) (w 0x20c415f887a808f 0x208417289a487cb 0x1ab424a849f103e 0x1fcc0ae850b1572)) (q (w 0x138e7668813031a 0x27ac4a782e52085 0x4134396872f1042 0x20440ae83f7065e) (w 0x204c0c687f3103a 0x57465688028c9b 0x1ac435c867b1a0a 0x127c55c46678d5a))) (q (q (w 0xc24271864c8cf7 0x2082326c30d061e 0x574285867b8cf6 0x3b3440987f3086a) (w 0x1d6e18684348cfb 0x20840ae90512041 0x200e409880b0fe6 0x2024326867d0eb6)) (q (w 0x1936186830f0612 0x3b342078fe31d49 0x3bba33ec8030f72 0x190405780ad0092) (w 0x361c82e867c9007 0xc3c326821d044e 0x11a326c8090612 0x1934406404787f2)))) (q (q (q (w 0x10d433340438086 0x20442a48815098a 0x89c023464d8a9a 0x57432690470f72) (w 0xc24187830d0fe6 0x20442a48815209e 0x10c40688090a9a 0x275c0688b388087)) (q (w 0x2ba023c823030e 0x41542be8f3713e6 0x27ec0308edd073a 0xe2c40d80350c16) (w 0x1b3440e82570d4a 0x11c7c2800b1046 0xc1c02182d713ce 0x202483588151a8e))) (q (q (w 0x1a0c155438b809a 0x313434e84cb0366 0xb5c36685b90f9a 0x182c353838a8c17) (w 0x11c4118d47204e 0x31721c5c04305ae 0x1fcc1928d350526 0xb5c02388230716)) (q (w 0x331c155438b8086 0x20743058c4d194a 0x3e141c5821d0452 0xb5c40486cd008e) (w 0x2c1c7b640478086 0x2c41186a51036 0xb4c58a89e7204e 0x34d43f9838b9a8e))))) (q (q (q (q (w 0x204c410849f1046 0x34cc15a8d448c17 0x208c36687f302ba 0x1ee41c58821093e) (w 0x204c411860b044e 0x11e0218809008e 0x138c40e82571021 0x634169905d086a)) (q (w 0x200a12bc7f302ba 0x1ee440e824b006a 0x15641f683f907ee 0x1cbc285894f20d6) (w 0x574366832f1572 0x3f1440d438b8fe6 0x207c1a686ab1032 0x40544c98c9f2052))) (q (q (w 0x103c20d88110a9e 0x1ee401a880307da 0x8741148227103a 0x95c410849f0716) (w 0x2c540ae89e70016 0x204c0c687f305a6 0xc3418783090d9a 0x10c0268809008e)) (q (w 0x9b469b4047901a 0x2054827830d2076 0x11c2a480f7101a 0x11e2c780438086) (w 0x260c836844d08e1 0x168c00786330f1a 0x3e1a6849f07ee 0xf0200bc1b7002d)))) (q (q (q (w 0xcac10482b500e2 0x40cc3c387311312 0x20642ba81930d7e 0x205440f81d71bd2) (w 0x1abc40d8ecd20d6 0x204c40586b30d6a 0x2024023905d0086 0x9fc40f404d809a)) (q (w 0x1ad4357881b102a 0x11c02682d70d66 0x297c40f404d8086 0x3df41788e6a84af) (w 0x168c40e8e35043a 0x64c1a689070b42 0x41ac40f81d71032 0x1acc35a86af1036))) (q (q (w 0x208424f880b057e 0x140c077896e84ff 0x3a5c328871b055a 0x6343c882d3162a) (w 0xc7418d85291d9e 0xbc62fd81d70d9a 0xc7c1c5c1f50801 0x1fcc5ee85071d42)) (q (w 0x1b34007881d05e2 0x2054835849f05de 0x206c40f81d71032 0x207428887b885e3) (w 0xbc410e8229044e 0x1abc40d8815103e 0x208413f86b30d6a 0x204c40486cd009a)))))))) (q (q (q (q (q (q (q (w 0x3b3a023c0470086 0x13636685e703de 0x196432d80cb1279 0x19647ef865a84ff) (w 0xf0629a831e85e3 0x24a2271c5750c51 0x10c02385118a92 0x11e3388fb68087)) (q (w 0x205a29acfdb0245 0x19c434e40438086 0x10e021880e8c17 0x1fe2326c6530d39) (w 0x6fc50746678a16 0x20446fb88188cfb 0x214c35988b49007 0xfe43dc484f909e))) (q (q (w 0x222435588849107 0x22d635588b8910b 0x3afa45ccf170675 0x22e4474c2df05b2) (w 0x211435988749173 0x215435988b693e7 0x2c367ae881c93f7 0x3a9a5b3c9890412)) (q (w 0x30de0218bc3860a 0x317614282930cb5 0x327e2428479023d 0x206c35986a510ad) (w 0x20b4359883a9a0b 0x34de2a4892a9a67 0x3bca61bcc3720e1 0x314260dc0f71836)))) (q (q (q (w 0x36243dc4c5182e6 0x361e6df88509a8b 0x3aa2522ca450085 0x1afe35f881903ae) (w 0x87428888131016 0x2914408880d0676 0x205c0218809186e 0x256e51e895a8a23)) (q (w 0x88251ec3f71039 0x194428145118a22 0x7843c88d0300ae 0x178c0f789930842) (w 0x1b3428a8fe317e2 0x29162fd804d187e 0x27c219bc92b066e 0x35be36685ff1ade))) (q (q (w 0x14440b983370441 0x1afa19bc043186e 0x2044405880d161a 0x202461b86bf9026) (w 0x10c2888173066e 0x152435f43379a6e 0xcdc40b451192b6 0x6340f78514866f)) (q (w 0xb7c45c81730672 0xb644d1433985b2 0x278c2bc87188d7f 0x28342ff81ef0aca) (w 0x1b3416f82e30d7e 0x1aa4461424d849a 0x1a8c42945658d5e 0x2fe42b2c56510ae))))) (q (q (q (q (w 0x19045f889e31b3e 0xb7c366818d0bfe 0xce4171824d05b2 0x1eac0218c37066e) (w 0x936021833705b2 0x2941d78037083d 0xd0c5cf43398156 0xe7c20f857d09e6)) (q (w 0x2bc48883af1c7a 0x74009801f04e6 0xce402a8093000e 0x7f40fd89f1009a) (w 0x1b340b98cd7031a 0x93416c82df186e 0x4e021833705c6 0xb6602188e9066d))) (q (q (w 0x4c16c8511102d 0x4e1268809186e 0x4a126d05b1095 0x26c02183370666) (w 0x35bc0c640138086 0x208a16cc2850eee 0xce659c833781a2 0xb3c6288cd705b2)) (q (w 0xb660218c370026 0x63419cc2850671 0x10c00982cf19aa 0xb3c19c451183ea) (w 0xf244df8b528673 0xeac4088823103a 0x2e647f9477782e6 0xe1c3bb4857855a)))) (q (q (q (w 0x1b3419c818d13e2 0xcec0b98df105b2 0xb3c66b88090a22 0x205c0218c370026) (w 0xc6429e833a85b3 0x342a19cc2cf02d2 0x1ee44098821093e 0x71c2d08b0d103a)) (q (w 0xac408a81111f16 0x200a088c1510312 0x2c34409820912b2 0x4440c7819d1be2) (w 0x61c19185490756 0xcec52288170312 0xce41918cf1059e 0x30dc00988091256))) (q (q (w 0xb640c481870086 0x206400788208223 0x3e408881d1026 0x419c65088170b92) (w 0x6fc0d98b1b0c8e 0xc8c088821d0492 0x24ac27085490672 0x61c0c482cf186e)) (q (w 0x10c00982d9162a 0x367c1a18c1a8223 0x17b46f5864311ee 0x15f418282f51dba) (w 0x9b40d981b9036e 0x3dc77982b117fe 0xc0c67881870d9a 0x1a8c4444339859e)))))) (q (q (q (q (q (w 0x22340058135160e 0x1b34124833b0002 0x153c16789e7162a 0x172000c3050672) (w 0x4d40ef90551f0e 0x61c18280010016 0x279c19c854f12de 0x23c0888b15059e)) (q (w 0x30dc00982d919e2 0xc1483280018086 0x600090610086 0x24aa009c09b0645) (w 0x4541584043860a 0x1ab435a88528223 0x2124357889685b3 0x58c3eb42d985b2))) (q (q (w 0x1f8c35a87da8673 0x20d435a882c8a23 0x152c04d892a8a7b 0x55c3f947778aa2) (w 0x1ddc407482d8fae 0x6e47d28b1a8eef 0x19043218fe30d8a 0x92418983050d9a)) (q (w 0x15f433987909093 0x17ec0268993068e 0xd34455404d9f8a 0x1f7c259887a90a7) (w 0x225e1368bb89113 0x22e616682c71d7d 0x161a474cea91019 0x3c1a685a30406)))) (q (q (q (w 0x207c0eb88191006 0x1acc35789bd11a2 0xfdc2ac87671d4e 0x20844068811103a) (w 0x134753400f9026 0x5f44e388490836 0x138400787ab0676 0x335c189809b0a9e)) (q (w 0x1f5c41084b31172 0x34dc2a881ff0002 0x153a026c5510136 0xac42f7847f1962) (w 0x16840dc85bd11f6 0x1abc4f5881f1942 0x12541fb85590eda 0x13461f8f8b103a))) (q (q (w 0x26c1898cd7101a 0x20b42a888111172 0x1362a881ff0002 0x1323d5c5a31a15) (w 0x1363bb880f0632 0x395c3ea81610f6d 0x204c25087d68eef 0x200e6bc82208fab)) (q (w 0x2126123816d1ca5 0x2d724acc3030441 0x6240d981bf188a 0x256400949a3859a) (w 0x200c0c381890aa2 0x5860b087d68027 0xb344aa48038f72 0x26fe7fe8b1a92ab))))) (q (q (q (q (w 0x4e0268013101d 0x206a026cb4f0319 0x387c66a49c7944e 0x16f426b4a0d8cda) (w 0x289e65089a51a9a 0x32d418085930099 0x13636782d1188a 0x33bc56f85df1425)) (q (w 0x3fc004878b0182 0x1b3c156819d148b 0x2d4e1368c451e5e 0x2e7e30985fb1d9d) (w 0x1b3c65a8e431df1 0x6c5514bff9586 0x40c445a88c2986f 0x3fc3c58d92916b))) (q (q (w 0xb345a282ad0336 0x66c22080fe9187 0xb345a282ad0cc2 0x213435988a898a3) (w 0x124c0128da699ab 0x35345b24d6f8562 0x31442ee88c29b13 0x24de66589369187)) (q (w 0xd7432b89130921 0x3bec5a2491395f2 0x946de4af98312 0x3fda628c78b18b6) (w 0x62477e4c5b8312 0xd742484d93859a 0x36b60ef85ec86bb 0x19626dfcfd1108d)))) (q (q (q (w 0x38f633689a51726 0x137a569cad310a1 0x395e246849306e6 0x1a02735c66d1d05) (w 0x2f12525ca4b1dca 0x10ec40f48499092 0x58442487b89d2f 0x1d5459c4161905a)) (q (w 0x4c62f8ea69d4b 0x32c44954ecf864e 0x289a772ccf50bde 0x2f1c2bd8e3d1966) (w 0xac42e18ee51022 0x39ac76d849506fe 0x15443368ca1134a 0xb4461f881d02c2))) (q (q (w 0x4c7678ea91032 0x8844068107064e 0x3b6e18c882c82c3 0xbca772cc6d1d4d) (w 0x18cc09385850402 0x27ac282857504b6 0x196432e86e511a2 0x1dcc3b3876d12de)) (q (w 0x156407c80fb0cc6 0x10ec1fb8d6f1236 0x1ad45e3800f1022 0x12cc406892b1d4e) (w 0x4c772881d0b46 0x20847678819064e 0x8840838edb02c2 0x5865e38810820f))))))) (q (q (q (q (q (q (w 0x3aa411088b9020d 0x154404d4107901a 0xb3479a4107820e 0x2ada163c2c70403) (w 0x98a179c0230902 0x16ac241426381de 0x1b962d18a368903 0x306a51bc35f0359)) (q (w 0x12341588433036e 0x3aec58d4ab781ee 0xc641104ea99672 0x41e08387d69d77) (w 0x32f4735811118dd 0x2832088c2cf134a 0x132c2628b9d1326 0x4442d985b10b16))) (q (q (w 0xb3c65089a50cda 0x35bc21d892a8223 0x342a506c2cf01ee 0x28dc2484d0b8456) (w 0x28de07b82b1156e 0x44661f81110d9d 0x127c4098a371419 0x208416781ff092a)) (q (w 0x2f1c506800e946f 0x3b9451b8ea70d6a 0x88419380130222 0x3b3c40681071d76) (w 0x28366c288108223 0x2082088c11111d1 0x351408846e58dca 0x3aec08382cf19b6)))) (q (q (q (w 0x164c34241078442 0x9b462286cf05fe 0xe445db8c308223 0x26c0834a37868a) (w 0xdf401e41078aa2 0x21ea01ec0a50156 0x204255bc7d100ee 0x15247894bb78a8e)) (q (w 0x1e6e0ff879a9863 0x2c2a66dc543102d 0x186c69f4b0b8c2a 0x28c62a58a309a7f) (w 0x23722d6c6150b59 0x189410648dd8c3a 0x23ce30d88f2841b 0xae275dc61d1dbd))) (q (q (w 0x2a542fa42b985be 0x18e631186388beb 0x39da767c5b92015 0x30fc6c94e778d9a) (w 0x3ae61458eb89b27 0x2a0a764c4571d91 0xd0c7184a8383de 0x14b62a3852c9c63)) (q (w 0x2f925aec2d116b9 0x29a432c4be58a86 0x3b7e2bc865894d3 0x102518c61d1461) (w 0x19cc5be40418c3e 0x32261bc8c8896fb 0x244a632c60118c9 0x302451b49138a9a))))) (q (q (q (q (w 0x3b961fc8df6946f 0x3a22777c0551ba9 0x7c67d4e898686 0x8ac3d54cfb97b2) (w 0x214442688550f7e 0x3bf61a483849df7 0x35ba2edc2470bb5 0x18de77b82ad0c6e)) (q (w 0x18cc6b7c9191bed 0x205a789c0771bef 0x129c3eb4f17820e 0x3d761a481029e6f) (w 0x2ce27b6cf711031 0x203446183011c82 0x275c06886cf102a 0x208c35390710d52))) (q (q (w 0x3c5c0bb871903fe 0x3dc6357880c9187 0x207c4618f7d860a 0x2f0e5e188c29f0b) (w 0x3b146b7cd6f1bf1 0x20744088df10b46 0x31b45e48819161a 0x1ee47c28bc303ae)) (q (w 0x204c40b882102f2 0x1abc3df4bc3820e 0x1abc3ed47cf8f9e 0x317c44e4f878fda) (w 0x1acc3ed4f8b913e 0x9bc67f4fa58fd2 0x33fe33084ff09f6 0x1f163df86b50f89)))) (q (q (q (w 0x18bc40885f107a1 0x208c3dc8b0d1bf2 0x17c66b0848087a3 0x1361688b530099) (w 0x159c3658feb1d4d 0x13446189a50cda 0x272c16881ff1f0a 0x23ba026cf171786)) (q (w 0x136a461c69107da 0x108c477c5711706 0x1a8c4534b53954e 0x2bcc2b84b839146) (w 0x15b42648c349787 0xbfc4d1818c9ac3 0x3b3c34e49a383ea 0x3e1616882850526))) (q (q (w 0xc5c19d8ed30319 0x13438c8313060a 0x228c357884a9da7 0x1c6445c8ed29147) (w 0xc5c4aa818c9da7 0x129c4768df89fa3 0x1fc43e98ec710fa 0x23b6354888d118a)) (q (w 0x3c127edc6a9117d 0x1acc42541118222 0x4447534fdf913e 0x3fae0ff8ed30666) (w 0x35be03b83fb1add 0x1efc42688450b46 0x1efe423885510a2 0x3b1c4588d6f10f9)))))) (q (q (q (q (q (w 0x1efc354888d0fa6 0x317c5e3804d0bb6 0x3b4c19981111fd6 0x1efc7ed821d03fe) (w 0x44410e804d0bb6 0x317c5e381ff0666 0x317c7528ed31fd6 0x7fc19981f51fd6)) (q (w 0xb1c68243339da6 0x35be02683330676 0xfb45b28d4d0ae1 0x2cfc31984270aea) (w 0x260c46889eb08e2 0xd34348879f0f4a 0xfd442688450b46 0x1e96423884b10aa))) (q (q (w 0x299e2b88a6715ed 0x3b1c53384a71185 0x1aa4453888d0fe2 0x230c35488c49187) (w 0x38fc0fd87a511da 0xb3c16682b5020e 0x134199833b058e 0x3b4c6b78c5f178e)) (q (w 0x1e7c1018d3a8f4b 0x299c348890707da 0x361c0fd85a3069a 0x6341fa884d108a) (w 0x80e423884b10aa 0x1ad43cf844b20d9 0x299c34883ed0826 0x22c443e81fb094e)))) (q (q (q (w 0x6343e987f11d8e 0x191c35488a7111a 0xb3c16682b51526 0x8ac10188210676) (w 0xad454981070f4a 0xcec16382cf059a 0x317c5e3804d0666 0x2142101ced31ade)) (q (w 0xb1c10188bf0d52 0x80e02683330676 0x1344aa8bff1a09 0x3b4c1018c6d03fe) (w 0x14745378b9c8407 0x2a9c6a68347155a 0x15ec3138b1912c2 0x19544bf42c783fe))) (q (q (w 0x2ab439c87531712 0x24c428e856f0ada 0x176c36782c703e6 0xcec0d98b451fbe) (w 0x80c16683051da6 0xc4c75f8107009a 0x3c4c3e342c78406 0x3e2c46a88711dae)) (q (w 0x37e2167c8811142 0x129c2d1834d0dfa 0x226444a889110de 0x1f1428886b510fe) (w 0x1efc5a98aad0a3a 0x108c32b8c648667 0x25bc776856f148e 0x2c54267892b0a3a))))) (q (q (q (q (w 0x38416783330572 0x6cc5a282b104de 0xb342ed833b043a 0x17240268107030e) (w 0xb1c62f8bc7060a 0x15ba15cc2031da6 0xae475f42c78a3a 0xc4c7e882030626)) (q (w 0x26b2026c04d0406 0x2a101c1950c3e 0x127c42542b984d6 0x2d3445a42cf908e) (w 0x35b2199c04d1012 0x351440b43f5893e 0x1bf630f85e68897 0x2a5439cc2ff0d09))) (q (q (w 0x1e96367826d1012 0x1e944048b4d1a09 0x2ce2199c333009a 0x9b477c861915f2) (w 0x1e96636857b0d9e 0x1efe46086a31189 0x208440c85a307a1 0x42434543d1903a)) (q (w 0x1bac47380970d1a 0xfec6fc87970f1e 0x9b42bd87388213 0x2d9c3cb83d08dd7) (w 0x41c70181791be2 0xcec58381351012 0x4447b0800b031e 0xc047208f2f188a)))) (q (q (q (w 0x1b3c13686eb178e 0x2d1a088c3330e32 0xc0415682b104c2 0x4262d181088667) (w 0x15ec45a826d0e71 0x2022088c111169a 0x6cc75443d19e2e 0x44440646eb9636)) (q (w 0x2cba088c8230d52 0x1ce621d810114f2 0xac23e9c1892009 0x3da2423c0f7180e) (w 0x446411811118be 0x13ea43fc2cd18b5 0x31b468248818876 0x1c6408887a5111b))) (q (q (w 0x5f2088c1111586 0xb343e9417d9cce 0x1f4e18281108f4b 0x1e5c6e948c3909e) (w 0x2d9c52c822b0ad6 0x13ec7648ad308fa 0xb643e7851d12de 0x63c40b81791be2)) (q (w 0x18dc4df80fb01f2 0x2f1c18b8107066a 0x1f4c404804d1186 0xcea19ac1110626) (w 0xc4c19a8ef70dd6 0xcd63e98111062e 0x2ce231bc51d19fd 0x10ec31b46eb9762))))))))) (q (q (q (q (q (q (q (q (w 0x1ee408488108c6f 0x207441088190fae 0x213435a88908213 0x37c458681089187) (w 0x231631b89308213 0x134083857b102e 0x174c36548ed9012 0x198c495851d0c6e)) (q (w 0x25fe3678bc70212 0x23b440b817702f2 0x13408381510632 0x44419a87d31012) (w 0x12ec4b3856e91db 0x205c5fd896112ea 0x134083857b0c4e 0x23b419a86cf1012))) (q (q (w 0x290c4bf49bf8222 0x41c4238319102e 0xcd44df833b1556 0x13408888ed0626) (w 0x1ee24bfc7d31012 0x54e3eb87f302a6 0x25fc0a982471d49 0xcec5558319108e)) (q (w 0x13408888ed0626 0x44445c83351012 0x211e7478214866b 0x1ee245cca070319) (w 0x1eae41088170f56 0x22ee45d86af10a1 0x22f4443849f1141 0x23043578854910f)))) (q (q (q (w 0x127c7e982ce9183 0x2bc2167c8a31182 0x2114476c34d07ee 0x23b444f497f9096) (w 0x23b64bf86b310ea 0xcd44bfcb4d1d4d 0x3cdc41043358fa6 0x290e11a833a937f)) (q (w 0x335a555cb4d1261 0x31b44274ad392aa 0x31b42bd8171118a 0x202419a8111009a) (w 0x44456983d10fa6 0xcd619a8eb3066a 0x1f4c19a8c5f109d 0x10ec28e84fa918b))) (q (q (w 0x39841c38389102a 0x20744088ec5161a 0x2eba569c1791be2 0x13fc27d859100b2) (w 0x18de21d851d0c6e 0x203440d81cb15a5 0x202402688c50b4a 0x44419a8c5f0fa6)) (q (w 0x176c66b47d387a2 0xfec1c48e608bb7 0x20443dc8b0d102a 0x206c0e58df1103a) (w 0x134367880d0c6e 0x169462f83051012 0x44446283d1066a 0x4443e983190bb6))))) (q (q (q (q (w 0xcd456183350fc2 0x44603e8fac809b 0x3e432e84611cad 0x72e21f8ce704de) (w 0x2e9a19ac0f91355 0xce44074461858a 0x176e55c880e8673 0x81231bc1b70359)) (q (w 0x58c3ed47d39bea 0xa4c34248c59086 0x26ae1368a951536 0x2c1c2bd86890d09) (w 0x2a3c551468584da 0x26ac5228ad384da 0x189a522c7190d9e 0x88257bc39d0732))) (q (q (w 0x37246e54a45948a 0x4d457b81df190a 0x3e45484af78afa 0x2bdc3674af984d6) (w 0x2be4005846f116a 0x11be45a8b4d148a 0x1a1457bc13514c5 0x154423781cb0016)) (q (w 0x3094407446f948a 0xe7427d85070fae 0x341421d81cb0016 0x1594026855112b6) (w 0x19720e5c46f148a 0x261c646446f88ca 0x1a124c3c0ef13ce 0x57400587f3025a)))) (q (q (q (w 0x4d442e4a45901e 0x21ac00586a70d0a 0x4d44038dfb1cba 0x2c3428551025a) (w 0x20245228b57093e 0x1b3c4d58ad3130e 0x72e0e5804d0e32 0x3aea38cc3971abd)) (q (w 0x72c1104b1980fe 0x2a3e5478c8c8397 0x2aec7df86c70a01 0x2c1c17e857b00b6) (w 0x6547158c44968b 0xc241868051031a 0x2d4e13681d905fa 0x21725a2c26d1689))) (q (q (w 0xb4c81a4baf8d62 0x2ffe026880e9763 0x1f5a5a2c0091689 0x2064603cba7058a) (w 0xd1a62dcbff1012 0x316a1a8c35112d2 0x13419c88e191c2 0x240451f8e9498b7)) (q (w 0x1cb428388e713d6 0x20641978ab90e56 0x2ffc0e588090452 0x21e4356886e947f) (w 0x18cc1f683f719a2 0x224c39685a313d6 0x2b4c2be832f1032 0x20245ff822916ae)))))) (q (q (q (q (q (w 0x21be51f849f18b6 0x264c169803b1835 0x140421885291ea6 0x2402d8dd516da) (w 0x37541ce88849837 0x2ec40c04cd18012 0x2f47a982d30a6a 0xc3c668848d0862)) (q (w 0x2d5c5698c1b05fa 0x72c2a8804d10de 0x28fc24f849518b6 0xaa447c8ddc8a6b) (w 0x63419782d30e4e 0xbf4184830d0392 0x14d47f9800b04d6 0x20245ff82290396))) (q (q (w 0xbdc548453598b6 0x28fc24f853516ae 0xc3c3f9453598b6 0x2ffc29a815d0396) (w 0x1c1c1974535903a 0x3c58c8ea68e0f 0x1eda007c5510f56 0x1404283852917ba)) (q (w 0x308a3dbc7c30732 0x141428084270a0e 0x127c2a888ec90df 0x21bc1ce839919aa) (w 0x3dc409849f1256 0x238629a80e111c2 0xf9a476ccf30c65 0x28fe03f839b0c3a)))) (q (q (q (w 0x204a58cc5351255 0xd244ed855517be 0xa1c42784270a0e 0x1fc51f8f0f0a02) (w 0x2f743fd4a3f8732 0xe7428085070a52 0x28fc42286b310ea 0x23b41f683f70f6e)) (q (w 0x1ede2d182291a16 0x31423fdcd1f1089 0x28fe24684910876 0x1edc24a849f1026) (w 0x2c6440788191012 0x14d40e5804d11c2 0x14041ce8ea68f6f 0x203c0ae87f30a52))) (q (q (w 0x72c02687b71256 0x59c08d47b78a6a 0x34c47d248e181aa 0x2c6600587df1f0e) (w 0x213c1cb861d1625 0x2b2204c4090afa 0x6e458883850232 0xdac0668037035a)) (q (w 0x9bc2208ddb055e 0x21d443c8ac11ed6 0x21143e186b30d5e 0x3fcc00584090126) (w 0xfb41fb892b1632 0x342c47682b5058a 0x20242d18229174e 0xb64673800a819b))))) (q (q (q (q (w 0x46419a800a8233 0x33424a849f1026 0x1edc29a81cb1032 0x14a463e40cd97fe) (w 0x2c3f9892b11d2 0x1edc5ff80cd02ba 0x3a066c5350396 0x13841148c0701ee)) (q (w 0x3a9c0f88810801f 0x1acc0f887ca8233 0x2a20f8cefb0f86 0x7c41588b110c6e) (w 0xad41f683f7001e 0x168c5d38d0b11da 0x144495804b0452 0x1344048535101e))) (q (q (w 0x28fa007c819019a 0x127c25988131eb6 0x14d4495800f092a 0x127c2468812801f) (w 0x304548404b892a 0x3c066800b018e 0x24ac09787f2801f 0x2c09587f283e3)) (q (w 0x3c0ae81f11256 0x14d402680cd101e 0x1aac431400f903a 0x63443381951eb2) (w 0x76417e826d0afa 0x7c60ca8f52819b 0x3dc3da42af9eb2 0x84c03e8eef0562)))) (q (q (q (w 0xcbc15a821d045a 0x9b40048f9b065a 0x296219ac1d905fa 0x13fc1c984310c1a) (w 0x127c2838cd10a02 0x1cbc4a785591d16 0x40b47ea83f7066a 0xabc4498f53032a)) (q (w 0xc34136857d019a 0x1340ec82fd0612 0xabe0ee8fa0819b 0x3c0e580cd12fd) (w 0xfdc7bb8872819b 0x18941f5433587da 0x14d6219865c8813 0x2d4c449857d1ead))) (q (q (w 0x18de02b8059026a 0x18ba3dbc61f1d4d 0x3d5c2f785751272 0x8740c78ea70bd2) (w 0x168c3db8b010436 0x15c02880590012 0x72c00780cd0c6e 0x17bc10e87a28f6f)) (q (w 0xcd430f85e91602 0x18dc3db886119aa 0x24066805900ae 0x33600781cb009a) (w 0x76c19ac26b05f9 0x3145a38c8c8c6f 0x1aac43347b795be 0x1aac3f647c390c6))))))) (q (q (q (q (q (q (w 0x29442838c250fd2 0x2dea3e5c0ef018a 0x9ac3e582a9056a 0x6340ca87c3093e) (w 0xc343db8893110a 0x1f0e31b83090af6 0x1f2e42186b510b9 0x1fb62bd8caf109d)) (q (w 0x17bc3e783fd1651 0x28742f28507010a 0x15f430f83971abe 0x33d45da8afe908b) (w 0x21143fd83f7069a 0x1fb23fdc61f0afa 0x168c3e18aab169a 0x3e40f88c8c8f87))) (q (q (w 0x14141cb8da683e3 0x7c4555843d0fda 0x1edc45641f181f2 0x15ec454830d0d56) (w 0x33523f6c6370612 0x7c43e187ed169a 0x3c0e5804d0016 0x199c42e41f1819a)) (q (w 0x65470b82a88ccf 0x76c184830d031a 0x1b3a154c8930c3e 0x4cc1548adf152a) (w 0xaa606480c1018e 0x63c15a857511bd 0xacc15686610cc6 0x1fec40947c38cba)))) (q (q (q (w 0x369a3f6c84f05b2 0xb6442787ed1afe 0x1f0e02585a30f86 0x197415686630f65) (w 0x218442686af115a 0x324154804b0f86 0x7c400580c70182 0x3c0e5804d019a)) (q (w 0x3361878db48097 0x25fa0f8c52909fd 0x72c026804b019a 0x1ad444a400f801e) (w 0x2382066c8510097 0x3c40e41cb806a 0x187c088400f9042 0x1ece1358a8e8553))) (q (q (w 0xfaa31bc6370015 0x31b400747c38c2e 0x1fee4a183468fdb 0x28ea2ddc5bb0319) (w 0x852422cb9f03de 0x21e630c8239032a 0x224a442c5ff1c45 0x31b443148a998da)) (q (w 0x3dc61287e8915b 0x307c4008b450a16 0x22b46708c6d061e 0x1341368eb315a6) (w 0x24c2456c6b1001e 0x22b400788df98da 0x226a456c00f1152 0x38bc5ca493998da))))) (q (q (q (q (w 0x2d1433180f70fc6 0x31b47218c1f1576 0x3acc56989390d9e 0x2174454892b04da) (w 0x2176007804d115a 0x36f2454c3ed0c89 0x1a1400548ad8f16 0x216e42d88588d0b)) (q (w 0x31b460f87331689 0x2ee249cc26d1552 0x25fe007894398da 0x34145b284410d09) (w 0x24e475346858af6 0x21745628685001e 0x3c759857b12fe 0x217651483e08d0b))) (q (q (w 0x1a160078c6d0d09 0x24e643585170ff1 0x28ea4bfc7ed1169 0x3c449857d05f2) (w 0x1a1466f897f0d0a 0x213a50ec2d91127 0x4ac18f484f9126 0x388c278800b1d42)) (q (w 0x17ec4228a2f0bca 0x224c50e884f0c26 0x3c026857d12fe 0x31c78644f18d0a) (w 0x300466e8684909f 0x13c42bd884f1d4e 0x1ed2278c7ed0d0a 0x29120b2c16502c6)))) (q (q (q (w 0x36d419c8987061e 0x13c4026892b0d0b 0xc3c38b47b59d3a 0x23a46da881f0fdb) (w 0x219a449c04d09e2 0x3742433c8430d5e 0x36d47538221073a 0x9bc0778c2e92ff)) (q (w 0x1a144bf800b0882 0x1ed46da83391126 0x36d438d804d09e2 0x13c6278804d0f6a) (w 0x13c2342c457068d 0x1f02278c00f1d66 0x1c6e83787f902b6 0x1ed630b840f1f69))) (q (q (w 0x36da3fcc9691799 0x2d52449c3970c3a 0x3cba4bfc1a70c42 0xbe42f649879df2) (w 0x207250ec61d072e 0x3e0410d4a2f980e 0x942484a3f8432 0x296614582ec948b)) (q (w 0x2e22547c00719f5 0xbf2548c3410c02 0x16f464a4aab83b2 0x14d633985349583) (w 0x2b163c387310655 0x2c4600481351ba9 0x1402589c39309f5 0x140258cc393026a)))))) (q (q (q (q (q (w 0x25ca57dc39915f6 0x2a4b9c9270452 0x10f45284b2999fa 0x2c4e5898ae496ab) (w 0x2d5e572839d09f5 0x20225b2c43112e9 0xe3453c4b9f83b6 0x2ed66cb84fe9763)) (q (w 0x20225efc3991621 0x87410a4bff8c4a 0x306e11687b8980f 0x204a60fcecb1011) (w 0x2df44ba4c2393fa 0x20cc54543ff87fe 0x44c4d28e4e9067 0x64c49a4b7d82d6))) (q (q (w 0x29e421d8100985f 0x22aa25ac4b5069e 0x122a617c83d185e 0x7dc037448b86b2) (w 0x316e05380ad18a3 0x15b2668cdb9118d 0x7646ad4ce79a92 0x33d61b8848899e7)) (q (w 0x2b1a370c6e10655 0xa3406f4cfb886e 0x20ba67ec11d0246 0x6c2484cff9382) (w 0x37c44044d0b803e 0x34c607b817a9a3f 0x205a69dc15f0fad 0x57c3e348039006)))) (q (q (q (w 0x2c0a0afc1650fca 0x184c32186410b72 0xedc1de8b6e82cb 0x35b62dc8c949607) (w 0x3f626b7c2d71de5 0x2a347294d8782e2 0x187c4044a8d85c2 0x2f9e15a8be69b2f)) (q (w 0x20226dcc2291b2d 0x290a6e4c107169a 0x37460c68a4385be 0x374e0b48311062a) (w 0x10642b84dd58002 0x10640ba85709bb7 0x37d61ac892e9bbb 0x8626fdcdb5102d))) (q (q (w 0x3c408e4e03847e 0x184c5f840d581aa 0x2fec29c4e238bf6 0x38ae5c28579077a) (w 0x33623fdc6130ff5 0x28f44084cd98682 0x315607d8c54947b 0xcaa717c189063d)) (q (w 0x3b5c5ea432b8452 0x271fc85f1142 0xce440b4e41842a 0x124401081a89c9f) (w 0x186c2bc8357183a 0x376e0bc8dda983b 0x207459fcb3f1031 0x33c40c64e5d9042))))) (q (q (q (q (w 0x259a730c313062e 0x38ac5814e8f8976 0x91c7294ea599b2 0x1f5c0aa87f29ca7) (w 0x29e45424155901e 0x2b4a542c5451606 0x397a522caa3148a 0x11642374b039f1e)) (q (w 0x353e0d28d4e88df 0x1da2754c0fb1545 0x165471f4ec58fb2 0x664376459590be) (w 0xeb437b46ed8c46 0x20c43ef8163075b 0x1bde438885910ee 0x38fe1de83b1135d))) (q (q (w 0x2cba550c2bf1541 0x81a763c45908be 0x119464142079be2 0x3ac460e4ed388b2) (w 0x2cc25486d0983b 0x169c2aa807b00f2 0x253c1048935053a 0x1cbc47c89771542)) (q (w 0x64c19887270e56 0x34bc41a45a7857e 0x1f8460e83468da3 0x38ac5fd85450a5e) (w 0x328a41aca630af2 0x2a14184830d0b76 0x1caa2ddca630a56 0x20c459889271542)))) (q (q (q (w 0x15c2542c8730b46 0x2a840a8878f1702 0x168c1148b31150a 0x20c443b88731d1e) (w 0x151442c887b07ca 0x64c2d18aa09663 0xafc493872b1032 0x2d34404881d1042)) (q (w 0x20d449585bb0a8a 0x1dc3874b819802 0x21943e0879b07f6 0x202c5c0880e8e1f) (w 0x1fcc0ac87b88f83 0x3a3c2b884131703 0x544531852b0a8a 0x20bc0c9870e983b))) (q (q (w 0x3a3c2d185710826 0x3074430886910ca 0x202459887c102a2 0x2d3441a85bb0a56) (w 0x298c4958c010a8a 0xf9454288768b77 0x1cac19643e590f6 0x646858ad48e1f)) (q (w 0x1a3a00cc49106ce 0x2cc00c84950dae 0x1b7c617829d01c2 0x88c10f870f11ce) (w 0x64c2d3821d0f36 0x22f445588a1057e 0x661f283a50a0e 0x1cac1d2c1931541)))))))) (q (q (q (q (q (q (q (w 0x4124493889d11aa 0x6441085a7857e 0xf9466c89290a0e 0x20f42d190388033) (w 0x6441f88371072 0x14e44048ea507ca 0x298c2838ec7169a 0x16ec66c8c01106a)) (q (w 0xe7c11f81108033 0x17ec5b789af1d12 0x13c02a80a48223 0x17a40bf81c5073e) (w 0x63417a80011c6a 0xc3429a811117c6 0x2dbc29c8e890612 0x1b3466c85fb1d4a))) (q (q (w 0x1d94247404f94c6 0xa6c0c780e1123a 0xcb43938977126a 0x117c12d8821057e) (w 0x38fc29c84590a6a 0x2292088ccd914c6 0x270440e85a72092 0x141c08888090002)) (q (w 0x64408804f1016 0x16ec60088351256 0x1e2200cc5bb1bf6 0x13e2bb85f90dfe) (w 0x386200cc019101d 0x253c79d41118aea 0xc3c49543e58e5e 0x1f8a00cca630032)))) (q (q (q (w 0x622d3c7e90d62 0x66531892b060a 0x37122ddc1bb1979 0xdec5388d1316fa) (w 0x19b425e89670d36 0x16522fcca630032 0x21922cac85f02be 0x16543bb8ab90ede)) (q (w 0x165624a86f70f36 0x22740c9815f1371 0x1b5e3cd883710be 0x1b7e30985b90c79) (w 0x16562d08d690b29 0x1e6c6f885db0dad 0x165465081c1015e 0x37ec0bf86df0b76))) (q (q (w 0x6345668495098a 0xc2418683b7077e 0x336476385390d92 0x141c5a688090bf2) (w 0x300441a866d1256 0x25220e0ca630032 0x63417a8acd08f2 0xc2418683b10bd2)) (q (w 0x1b3433685390d92 0x2b3462545958a8a 0x165422c845f1976 0x19b44958c010382) (w 0x24ac1828a630032 0x298c495830f14c6 0x7065378aba8033 0x168c27283c50c65))))) (q (q (q (q (w 0x208440c88151cba 0x1cb43b188d113d6 0x20741148f830e4e 0x5542138811101e) (w 0x49c07b8c831012 0x3a3c5548a450d8e 0x317c5a685750bbe 0x31b428381c11caa)) (q (w 0x644958c0114c6 0xf1600788168383 0x137e26f8a4501f6 0x137c64d8fa71de5) (w 0x336471585391c7e 0xc34769826d0382 0x24ac6008a6318da 0x298c495830f0032))) (q (q (w 0x2a8c0cd8ad28383 0xc240ef818d15ae 0xef41d88e3f0bd2 0xc347698e2b0a72) (w 0x15143668a630032 0x300449581c1061e 0x706531804314c6 0x18ac4d28b930559)) (q (w 0x19b41368c83061a 0x298c00c81c11256 0x2cbc7638ab28033 0xa2c15641c18032) (w 0xac226fc18d194a 0x1b3426f81951c2e 0x6c4647818c89bf 0x32540df8b088363)))) (q (q (q (w 0x6c636681b1032a 0xa9c005801b0435 0x6c7a644e584d6 0x176e3668f4e8b2b) (w 0x1e1a0e0ca890381 0x308c40545df965a 0x1b5e0128f2c8bf3 0x1a6c35086711421)) (q (w 0x38c46f385b703f2 0x1bde1458cac8dbf 0x1b7a387c66f1599 0x390c54f896714fe) (w 0x14ac297851d173a 0x16dc4b346df8cda 0x19b436f84bd0d36 0x1d8e00e81ae8dbf))) (q (q (w 0x85a3b2c5630d3d 0x15aa3b7ce0d1ad6 0x3db41e6403f807e 0x1e261c68962879b) (w 0x1cf23e0c01b151d 0x15fa255c4ab0962 0x353c10a8e1303a2 0x384a258c6230462)) (q (w 0x165427280551e66 0x2c6c0f681f90f5a 0x188c6d786390556 0x3ec69641f98346) (w 0x16dc662473d8a9a 0x170a41ac6a10d3e 0x18646aa492994e2 0x28460f68a109383)))))) (q (q (q (q (q (w 0x2916002800901fd 0x305a542c6091af5 0x2a3e0ce85af05a6 0x1e2e003878b1b4d) (w 0xd72559c5ff1d45 0xc740c6435d8a9a 0x1cc44c486349573 0x2b562d090128c6b)) (q (w 0x1b2a56bc07f20c5 0x1c5412f467f8cfe 0x2bcc2b947158cd6 0x12cc2aa4b2d82ea) (w 0xde41b981029663 0xaac27282b096fb 0x139630f81db032a 0x2b062ad8ac112cd))) (q (q (w 0x11ca60bc1a11239 0x308e2138c1d9306 0x3ca2617c4271905 0x31471c4c8f84d6) (w 0x13c44344c9b8266 0x167e311859e998b 0x3efc19281470a01 0x2d16136857b168a)) (q (w 0x30be2398663185d 0x217a689c2d50559 0x32cc4d24d2d8026 0xb241564d2f9c7a) (w 0x35a6099854e9aab 0x1b342dc85610c85 0xa6c37184748ac3 0x16bc3fd4d6b8692)))) (q (q (q (w 0xd041a2841118e6 0x31ce8018ca28ff7 0x328e0fa81fb015d 0x6326bdc3b1073d) (w 0xdfc34e4d8d9b1a 0x1f74074882e9b4f 0x33fe3ec8cfe9b5f 0x3f226e2c8f50d35)) (q (w 0x39240c6495792ae 0x38662fd8f669bcf 0x49409180211f8d 0xb9401a8947038e) (w 0x251e2dc8d6d0496 0x217a6b6c6090869 0x57c42f4e2b865a 0xebc5bb47778eee))) (q (q (w 0x387c6664e3d8bca 0x16cc2d88ccd9326 0x39260ca8e769c7f 0x8a45ea4e5d85aa) (w 0x14ac3618b9c9d13 0x15142a18547170a 0x8b43184b858af2 0x295462e8cbe9d1f)) (q (w 0x34fc4c680551eb2 0x150c2a386cd0af2 0x3ebc6e1498d83b6 0x201265fc6cd1d82) (w 0x345453f480583a2 0x404268ac69f0ab6 0x19726e1c26d1eaa 0x2caa751c293050a))))) (q (q (q (q (w 0x232595c6cd03a2 0x27964f281951612 0x32a61588ca90d41 0x2b2752c3971e1d) (w 0x3582760c0810056 0x2532763cb691a92 0x190a4a6c03101e6 0x4122769c5af0c2a)) (q (w 0x119c06f4eef856a 0x3b561458ed488cf 0x9460c4818b04a1 0xd9216dc2db0c15) (w 0x1884780460b803e 0x3bee00084d69def 0x1d8e10b87630429 0x9d2786cc6b1349))) (q (q (w 0xff42ab4f138196 0x37762678ddc87fb 0x3cb67e78f2992ce 0x26ba799c3f70ab1) (w 0x28ea79bc6010722 0xdc43054f3b83b6 0x66476982190b32 0x3b1a2ccc6190b5e)) (q (w 0x34744b6460b82d6 0x2a242b64ec79f6e 0x2b8c2208bba9da7 0x100a5ddccb90a0a) (w 0x31c045865d08ca 0xfac5dd84ef0016 0x2eee2a5862107c2 0x257c5718ac30849)))) (q (q (q (w 0xfac5dd8083003a 0x18842a583e1076e 0x3b8417e8ea69777 0x14c02881a91a7e) (w 0x18841f58bbb000a 0x28e441c41a98a96 0x10ec13a4a39907e 0x300c3a24275887a)) (q (w 0x11c419e8429181e 0x1acc4de898320da 0xd342ac87670d6a 0x12d625d84b48853) (w 0x151454c84bd0381 0x8061008e768383 0x2c2410d807d04b1 0x1bb25ddc1d904b3))) (q (q (w 0x207a770cc9705e6 0x18244f1426984d2 0x8a41024f4d830e 0xb444d1833a9e9f) (w 0x3d5611c8d769347 0xb627abc3790849 0x1e4216cc5650a3a 0x101c51489931996)) (q (w 0x3d6e1cb8fee9997 0x38e2608c3af1821 0x1e4e00481330f26 0x107a7b0c0330241) (w 0x6fc4a04aed95da 0x18744654f679fc6 0x6cc48e4f77872e 0x3e060ed861f042e))))))) (q (q (q (w 0x2b4615f8ad11269 0x187c0ed8e1709c9 0x48404c811e89cb 0x3e1e1fb88fc8133) (w 0x19263c387a90c91 0xfcc1f787350b05 0x1cd63a587830796 0x288e2808a230a09)) (q (w 0x3fa7c5c8c91fc9 0x20427c7c4bd1f72 0x399c6f989c71bfa 0x399e24a801b1f1e) (w 0xc0c08a8f8f02f9 0x168468e8e670c0a 0x16e440e81bf0406 0x9740dc82b10036))) (q (q (w 0x1d4c2b5809a82fb 0x806100807d13c2 0x23c72a83d91531 0x6c0bb817901fe) (w 0x2a1c5c782010136 0x6fc2de83051066 0x9b46c98c97151a 0x6c153826104d6)) (w 0x8061308f350906 0xc1468e8f8f0135 0x6c10082a304c2 0x100c26d04d6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,220453289410566),(7,74962256289212361784475745),(8,846849518089030855946956030024),(9,1004403328727646255),(11,126455515504777),(12,1094496220117393614),(30,435805674616520401644369838214),(31,75264561508574317994705080),(32,8670811983992216232071),(33,16980328641),(34,53199119357155448965939336),(35,9187573055923462537397),(37,131956025983035),(38,136354341593271),(39,37480906756652950337716268),(47,3210026233041166532633),(54,544755278406032920444406988938),(71,113261375783055),(72,117659959230615),(74,1121515067961442473),(76,65288783350142316842197135),(77,15033966779),(90,56831271426894235342291427456484769871),(91,16309346410),(94,116560246309013),(102,131956026589296),(104,1892477),(105,136905372786861),(106,65289927079803932852248712),(110,9187577560622870315190),(128,1058469622188753101),(129,1058466322915647686),(131,106115153797167),(132,5030631862445306618696731761958944),(136,1589895470011703334),(140,986402680086839374),(148,102814874558598),(155,102265051635847),(159,3579060206902842753046),(169,85772108693537),(170,105563586494497),(175,1008889889078911009),(176,15772401742),(178,9187564045424129376432),(190,188591534572898948643083709088419012157992727496220797),(194,1589837193277792288),(212,4929197528786737898674918973161646),(213,1914091971288039472),(216,75263860491745677156909195),(224,75264118786712700137881800),(229,55616823408919120069157009),(235,16309379303),(245,61147003124512628533347499552801423432),(248,9335052420824926757018),(249,15503966415),(252,4908915117066986324986216219795629),(256,75262753556496865658331279),(257,8670811988390934077609),(259,11142761241211866308650),(262,932341341542989959),(272,2064570),(274,12953534645),(294,138553499009120),(295,75264229273503114548084790),(296,1080969475833340078),(297,72542670448848202592682128),(298,1080969475564880016),(299,124259109585010),(300,4868367622369997219398796692471947),(302,9298280542513306992820),(305,828762948898070675),(308,99517816004722),(314,8080642294215360282803),(316,1581237),(317,977398780709625999),(319,9003105606937009922230),(320,819738705199775883),(321,9298262516566905512115),(323,936862535504150670),(324,623997044361407791257462661287),(340,1058442681200550027),(343,8781708649257690849419),(348,842273747645841542),(355,9335065933273680707744),(359,9150675054829426393177),(364,133056008265914),(365,1121529913448865973),(373,1116994424628682904),(376,9003105606937009897652),(377,119310837670039),(405,1441214007528063023),(409,7121285486749557317782),(410,842273747041992851),(411,2064615),(412,105563317608481),(415,7140032177226189398194071995605024),(421,14967070798),(423,76473708765686172778922184),(424,76472638732920062094139546),(430,1040450275608486038),(438,138553095626845),(453,139104396099757),(466,1042418959786412277015595376687),(469,1080977169931051089),(470,2292152473388800892537029227970585),(480,76472712510878161151885484),(482,74962256289213463913750662),(486,100953792367884799778045966),(488,123158255820974),(490,72241619729702993593491616),(497,1044936275129999447),(498,1445778631862976544),(506,127243907148985244444270679),(510,12987016787981905428497),(511,76473524289237686672826575),(512,1139543212849234093),(513,116562259992721),(516,8191286724913870004366),(521,123709286916241),(522,132505379938449),(523,74962293209714411527602344),(532,18943588268311194510422012578471608343),(533,284757342233196325944452268046),(535,8671010152272834715817),(538,139104932995244),(540,9150548930945954291766),(549,123155772473377),(554,4464580488031405129753),(560,299615645461891771488432029721),(561,455616342022563348727372857480),(563,995394484165582994),(567,133605495578802),(576,9187564043225643098295),(577,1121523865061171383),(581,67103352950441143818174599),(588,1008923974476701785),(593,1117015863091470423),(597,1837521980254421017),(598,1040450275608510671),(600,599232802376341099175820443793),(602,76473708734155477426577623),(620,1117015867454570648),(622,8302034753246746378385),(623,67404514350054094482522262),(625,1098993769745629283),(626,8670811988390866919562),(629,75264635291046463315312792),(632,74961887318280646809296993),(644,238057152708640),(646,122603935866909),(647,1837537373954220104),(648,119859250921496),(650,5132046387855465218671620260184208),(662,9187491980133442781341),(666,1139544310817661106),(667,139103053611165),(669,1135030266232520860),(670,119859251167286),(688,9187577559522553233577),(690,16913416378),(711,2064443),(714,8781474434036232544391),(715,614090803816416128956676489358),(716,596756922740528242234702028969),(717,1089998668676251814),(719,1040455772025512102),(722,15503990991),(723,128657491427352),(724,999917328803635350),(726,1085494517279621265),(733,76473745663680668939722921),(744,12322906970383876186126),(749,1004398935782244491),(751,1616822506151526422),(760,616566986015765835073273209015),(761,1013430323420307610),(762,1022418831984132266),(763,1013428677307007121),(764,117659959230487),(773,1085491220153868441),(775,76171219038350535755956428),(788,1099002567986659442),(789,136901614297260),(794,1072111387911702669827462397966),(795,71031291808897980798419078),(796,1040432681274704047),(804,130568453148416927244681254),(806,9187573050975391776947),(815,75264118786712700272099528),(818,138555109056627),(819,8043645193034236928064),(828,1139547609419653304),(829,74956979898836307321159712),(830,128105185681579),(831,1139540462862508213),(833,9298262511619103187123),(834,119311173255368),(836,1094498966815826101),(841,1523837),(859,14610379815411035881530),(861,1004423126850265222),(863,106115288506521),(872,128657491673142),(873,218254266155014),(874,164380478373928),(875,109413756493959),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,9335174031211086225629),(880,202864257859632),(881,2810167),(882,111230325498569833262211089),(883,871584749912597875665628561425),(884,3481873),(885,8486331036855090684078),(886,1121523314097250473),(887,3547417),(888,3416349),(889,1589801458478759958),(890,3187015),(891,9335174031209408176300),(892,213310893555784),(893,37783101318056363772248104),(894,1062978719843737770),(895,3252579),(898,68010268698602847581364384),(899,2398292928205697630240),(901,3481903),(903,1121529912375287977),(906,307044495029234019142147137554),(907,2064499),(908,8670969634721743102099),(909,864776900026572833),(912,3547447),(913,13872496542762075086873),(914,136355885244595),(920,3547457),(921,1094495120404078731),(922,70617549733243196238719853234009718798),(923,222656742391880),(924,4929207435027356704342259724304584),(925,8929296118144344219787),(926,972895730905047175),(927,299616552525258930575983132742),(928,8302034750498034778272),(929,134704335896755),(931,3088719),(933,3481935),(934,3514703),(936,3187027),(937,1080981022584717456),(938,1094475326778867880),(939,594279229125681134249270952080),(940,67103500542406479582478470),(941,139104932995259),(943,3514711),(945,71939572589096243238879400),(946,9187577550726460014753),(948,2398328957552807952398),(951,596759038619039029267589882026),(952,1117015867252736089),(954,1121498024323219628),(955,8265006121922442952737),(957,195164521971718),(958,2941281),(959,9187564047073396727953),(960,3449191),(961,3481959),(964,8523382168583667310797),(965,569519521387291332208130965651),(968,1139544862318485724),(969,70730351788226114403811475),(970,65288783476248604570755208),(973,1080969473349263407),(974,1445717610041311280),(976,36574286124867380446691360),(977,4169450593402942259232),(978,8929093428670369226921),(981,614085964644618292200747696160),(982,1040432130981970062),(983,3416445),(984,71939572782774669333356749),(985,69520134534379144305860742),(986,8892330563055696093323),(987,601707170301409581416318337171),(989,8855301948225745174700),(991,138555110080632),(992,8929224050653896237191),(993,8892330556458291216526),(994,119859250855952),(997,119859653853248),(998,1121528812863299737),(999,133053390389264),(1001,11142698173774585741350),(1002,117657945514073),(1004,1116992773347090489),(1008,15503966383),(1011,12987070831177165439005),(1014,12550643827),(1018,6899901992032109551670),(1020,5132066196407619980652129329676442),(1021,76473708761182573151494313),(1025,123155504037921),(1026,8781708621217057087630),(1027,1135030266030686301),(1042,12322934001327489499206),(1043,9187573052624927580329),(1044,1080959577744744497),(1046,85772108308513),(1050,9187564034978970435768),(1058,9335137998015013798062),(1059,71939720181063231424790694),(1060,136902150955153),(1063,133605830647955),(1065,8855473044873370263623),(1067,828762948696744074),(1069,8486466157489234174016),(1070,72846562281876172924600518),(1075,133053793386560),(1078,12013895848),(1079,4503237210804313755287719671758870),(1084,1085468127255675049),(1087,8929264569304701395113),(1088,8966117539901095993546),(1089,79171347423311),(1090,9150670557278186627245),(1091,9150666047630171045977),(1092,9150512885652569923662),(1094,138554640154810),(1097,1058466322848104590),(1099,128655411306675),(1101,16913350874),(1105,133055940870240),(1108,1085497268139065425),(1110,599232500034115663481835536518),(1113,138554573144176),(1114,16913416426),(1116,71937838586145565328941198),(1117,133057014612080),(1120,136355683713144),(1121,126458468450406),(1122,7084387477404552478753),(1123,1094495120471548102),(1124,14832836817),(1125,8781650092016033931406),(1126,968358042658816138),(1127,911181903773496907051444265040),(1128,3383655),(1129,2941249),(1130,9150621011627119288416),(1131,69518842983037269615321177),(1132,8523413698176957669511),(1133,783720353071489158),(1134,8670969627573977489550),(1135,132506051100858),(1136,55616380669045303061651592),(1137,136349643186265),(1138,136354877808745),(1139,3449209),(1140,1982650),(1141,1445722008624889912),(1142,34155991763778153507848224),(1143,614086269754220192650973413528),(1144,9150593986187708997784),(1145,73450914556265487358607560),(1146,70428415494743934782554318),(1147,119311441690777),(1148,3383599),(1149,13577312604388730871887),(1150,299615645461932312132019552281),(1151,36574286124865180886564896),(1152,13872496542763753201752),(1153,1040449725315334286),(1154,1085473625149415592),(1155,36573843430029008950460454),(1156,36574286196931022469922886),(1157,131951059804241),(1158,100617260703894),(1159,1058466873409683663),(1160,1117024664621293736),(1161,5030639293109037827459080837816470),(1162,119311240405195),(1163,71939277598836844201033870),(1164,3023183),(1165,36574286156395326617550880),(1166,1058448728514674830),(1167,11142297321521979711530),(1168,828762948495417479),(1169,76473524293741835720483018),(1170,3023151),(1171,11806425149669892284448),(1172,72544146395566073649102998),(1173,1786042),(1174,129204092354606),(1175,8191322754810400415879),(1176,15705260218),(1177,1094477525801844870),(1178,11437526296992653131814),(1179,76171477324293313964662969),(1180,9298023790046486437952),(1181,1085496714558021771),(1182,837771247731761298),(1183,8154325639884241059904),(1184,1139543212648366288),(1185,16242319582),(1186,1013430877135569050),(1187,616566985314505794458559389841),(1188,1139547611231568050),(1189,106115288629401),(1190,6752269527285920596103),(1191,3514721),(1192,2892097),(1193,1445708812874547232),(1194,1085473625350676640),(1195,9335137992517187469472),(1196,16913014941),(1197,16913219770),(1198,8781492448434943303822),(1199,1013431426891784399),(1200,1139534415280070816),(1201,1040449725382910154),(1202,1139534414675706009),(1203,139103322218696),(1204,1139531116141191322),(1205,8781690611216795689130),(1206,1121528813870317752),(1207,1058466322579603590),(1208,1071955679106105486),(1209,34154552733070276633559054),(1210,123709286916303),(1211,3383607),(1212,1445722008624758840),(1213,2629943),(1214,19647073926779507122053142),(1215,1040455772629557383),(1216,3449175),(1217,3383639),(1218,3088727),(1219,76171477315281164759916679),(1220,3547439),(1221,1950085030084919310),(1222,73450914551758589800177839),(1223,64685131804301781553561614),(1224,1040432131183337622),(1225,139103053766856),(1226,136345952133207),(1227,136354474958935),(1228,2892119),(1229,9187573042176412975271),(1230,1121530459983323305),(1231,9150593972441799458873),(1232,106114953126063),(1233,9298280515572252205216),(1234,1139547611231617208),(1235,1589797059895279630),(1236,842269349062525062),(1237,76171477315288311585497263),(1238,8781708627814328426662),(1239,1062978718233223343),(1240,14899863727),(1241,986402131471908998),(1242,1139547611231699122),(1243,1094504467595583658),(1244,2398292928205429145614),(1245,824254950418882710),(1246,3383631),(1247,136349643120727),(1248,1085463729074946190),(1249,8892344075504718643412),(1250,1139547611231748312),(1251,131957099831405),(1252,1085494517078286505),(1253,1121520015226888345),(1254,14832279698),(1255,12416549031),(1256,990912328639307915),(1257,1044962120432017583),(1258,15973671119),(1259,16912933043),(1260,13208413754460270542886),(1261,1094495120404332698),(1262,66196252509633430609363084),(1263,8781492448984833335435),(1264,932347939015483531),(1265,74962293218737005958398120),(1266,4827723575302706235039292647932038),(1267,842274297670213779),(1268,72846562295392469431746720),(1269,3481969),(1270,133605831188693),(1271,76170628670473784838586524),(1272,130857655943341),(1273,128656686399566),(1274,1080987070167130256),(1275,8523395675534191083655),(1276,11806208971939372072977),(1277,136355146842232),(1278,83568722632727),(1279,1116998273120780461),(1280,7084382987553988771984),(1281,932325396946477190),(1282,113809252556943),(1283,8781474434036165386382),(1284,71939277589826895831220359),(1285,65289669010057027776749704),(1286,16175054926),(1287,98967926169768),(1288,101716906614955),(1289,73450877460088965743984778),(1290,8633918497494601515146),(1291,13872496542762679066649),(1292,226503757791264),(1293,2914878323463230324753),(1294,8670987648569691299995),(1295,71939277558301695017074823),(1296,71939720181062681064751242),(1297,623989487837070846992120512666),(1298,15975961267480927002656),(1299,5132066197314019215469570044534936),(1300,132505379938511),(1301,85222285721734),(1302,13208332681418425950255),(1303,594257162502703872842423197728),(1304,1058466322848465038),(1305,1071985919098216587),(1306,11806461178466844147744),(1307,5111766455038992325608414159487181),(1308,931005871429744064899861381174),(1309,1139543212648317098),(1310,131955220553809),(1311,71937986182618902122774670),(1312,105561236906039),(1313,869290946692645017),(1314,117657945956491),(1315,9335052420824927125704),(1316,8191340775256492564627),(1317,74962440810696296556298390),(1318,1445686270402904086),(1319,2398328961401299927062),(1320,8191345281055680061587),(1321,139104060407989),(1322,130853629173902),(1323,932341341543014542),(1324,1116998273120665752),(1325,102266796662930),(1326,1103514963975757970),(1327,133605831123122),(1328,1085497268072161446),(1329,2064602),(1330,1085491220020134095),(1331,4564091869069705184797558127599756),(1332,614091710067973404970985046187),(1333,1661876646850478150),(1334,13024482215687398744096),(1335,16645005533),(1336,1049460773398061206),(1337,1013431426891849943),(1338,8191349782456284315798),(1339,8191349782456284356758),(1340,123709622509772),(1341,864793395117564060),(1342,968389382498336903),(1343,136904298930380),(1344,1116998273120706712),(1345,100617260720278),(1346,1139543212849496237),(1347,623997044361407791259610415304),(1348,123709890977992),(1349,9187577558973267247304),(1350,1121515067424448672),(1351,72846303851798961763590289),(1352,1139544861915750605),(1353,106115020226720),(1354,16040878255),(1355,138555110105300),(1357,1099011915781652655),(1358,8154442781860312916155),(1359,132506252378321),(1360,1042418959786412277015595376678),(1361,1094477526070509718),(1362,1013431976446238880),(1363,74961702850856956909060248),(1364,1094477526070542490),(1365,842270998598467723),(1366,1013431976714641568),(1367,139104060383445),(1368,8486186851289478258712),(1369,9187564045425672847533),(1370,1103503417626951836),(1371,9150512881256066572303),(1372,139100301885597),(1373,1099011914909311159),(1374,101716906573991),(1375,8966117539351138853014),(1376,76473745582606529194287273),(1377,16175128798),(1378,197366699720752),(1379,8670983144970466771151),(1380,12986944727638752886809),(1381,1121530462063894697),(1382,136905573990569),(1383,999917328870744214),(1384,36572404367797585294180384),(1385,73450729886136376067539078),(1386,113647623771502378138214455),(1387,62871780292669494613074056),(1388,1135043461982658740),(1389,999919527894032538),(1390,98416760938634),(1391,1094498968359362743),(1392,8302034753246612430993),(1393,1071983718934585510),(1394,70730351792736862400528588),(1395,15906275496),(1396,76473450421187801912041673),(1397,4464634531777360625696),(1398,4868328015543697124120356732862621),(1399,1544788004408262688),(1400,29319698144468883111936022),(1401,123709622419609),(1402,70729761424860112020193434),(1403,138551015727243),(1404,69521167570066619963170950),(1405,71939277612351491441025163),(1406,9335124487216131956941),(1407,29319698112943136233275424),(1408,8781442908838840983698),(1409,67103352950441142543343768),(1410,594280740356715601728207913034),(1411,8966176068551893532811),(1412,1071953480082833547),(1413,1085494518957400233),(1414,131951059410991),(1415,869295894494970001),(1416,73148203427459771806474379),(1417,70730351792736862400528523),(1418,100616656593031),(1419,55616491349509745386070151),(1420,8191345281055344517259),(1421,8929061902373466046630),(1422,29319661219450040407744537),(1423,238048629948448),(1424,194068164837408),(1425,999917878962176135),(1426,8781650092566125297799),(1427,8781618568468245332103),(1428,8523368657784717525126),(1429,1058470172212715693),(1430,8302025739450220486801),(1431,69521425955105635693084872),(1432,12987052816778924392473),(1433,569519823360496332880223518854),(1434,9335151511563212128460),(1435,623996742240588306150480822446),(1436,8486331036855090659496),(1437,71032878404550149388493005),(1438,75264487744112722557165768),(1439,13208904651218371756102),(1440,824256049930616982),(1441,15680597215910960955439),(1442,1489760786321371021805176791711801175189054394437062508683),(1443,824257699600760999),(1444,76473745663672971553325268),(1445,101716839465128),(1446,15772401839),(1447,1121529913046130869),(1448,8781699616766715854990),(1449,9335146978823103701131),(1450,8191345281056015605907),(1451,67103500542408132340056203),(1452,1121530463808970968),(1453,1139547611231781084),(1454,76171514204269011489185972),(1455,8929066404873044705419),(1456,1080992019110232231),(1457,65288746528717261354746001),(1458,8302021239699354034383),(1459,15975961310911032246286),(1460,8892344075503443116185),(1461,73450951463264431780536494),(1462,8191340772507713495179),(1463,74962293209729256948105416),(1464,73752592536779443454320793),(1465,1139544312226996437),(1466,3579082729848245256224),(1467,71939794188743398680805580),(1468,207262304370720),(1469,4464580488581832179744),(1470,1058466323519627465),(1471,1139544312227045589),(1472,85771571175457),(1473,138554707279968),(1474,76473524266718039268647133),(1475,1085498367919128681),(1476,1139544861982859464),(1477,100949475365906288218857546),(1478,98417969029258),(1480,7933036814230610911367),(1481,119861331779735),(1482,4464634531777360429081),(1483,1445686270402904102),(1484,101167352135815),(1485,1121530462130938039),(1486,9003105606939157643476),(1487,129205167022126),(1488,8302034752697057648785),(1489,1013431975707648145),(1490,1445722007819452472),(1491,299615645461891771489036132384),(1492,4888650045273050160963861810184224),(1493,8634098644228005576842),(1494,626470506182366823995866988688),(1495,119859653206080),(1496,8302021240799134081227),(1497,34156139369251542462447686),(1498,549711876443434446675709608070),(1499,15101321294),(1500,1982698),(1501,4868367622370439954768464115449995),(1502,626470506440742849764356899020),(1503,188570606698528),(1504,824242854582960266),(1505,8302034746649475285145),(1506,12953387165),(1507,15772401871),(1508,15772426447),(1509,12416549032),(1510,76473745650166570851860680),(1511,9335174027361318961352),(1512,999920078252826699),(1513,1121529912375025817),(1514,34155991687204313848217632),(1515,13208337187768711700559),(1516,999917328870269063),(1517,8781713157805590683853),(1518,3579082729848245190685),(1519,73148203427459772142018699),(1520,4868347825002214209403656698527776),(1521,132503232192657),(1522,76473708765680674817704089),(1523,1441253592094220313),(1524,76169411027718040785748122),(1525,8892402627248079315142),(1526,8929296117045168758982),(1527,1085498367919333575),(1528,1085498367919333552),(1529,2908499),(1530,76171477315286115515269330),(1531,15772475506),(1532,1094504467595583690),(1533,1139544311555875029),(1534,9335147005214604058805),(1535,16040714286),(1536,1917146),(1537,123624987840968476690931730),(1538,846853145309220565352855535686),(1539,1071952929991475249),(1540,1085496717980950733),(1541,8191322758108935299207),(1542,8523395679382683197575),(1543,827043686533867342118183862342),(1544,7564079388915934544008),(1545,8966104026352293486731),(1546,8670969634721742938251),(1547,8670811988390866698375),(1548,8670960626972128403595),(1549,79172421034033),(1550,1860035030454779926),(1551,15101190190),(1552,1139544311220289714),(1553,1860102650487037974),(1554,544988887400325145),(1555,8929066404872709161106),(1556,76473450479736795956920521),(1557,1139543212648243401),(1558,118207768879242),(1559,846824436014648203379881992214),(1560,1094495120471548039),(1561,8929282601297611768013),(1562,8892344075504718610592),(1563,8965959893569615552647),(1564,12618036865563303231567),(1565,1540347076943732806),(1566,623994324130717185556325417147),(1567,139104932995265),(1568,8929224050653896777929),(1569,968384434159108234),(1570,1094477526137757862),(1571,1094477526137757735),(1572,534854176828936409132123234440),(1573,139100771745960),(1574,623997044324505297010300420268),(1575,121510733349021),(1576,918831641232777354),(1577,6774587278111916776881606179225670),(1578,8191327264457543311495),(1579,9335137998013805895825),(1580,1071984816164249742),(1581,515044717463179285298995609736),(1582,16309305525),(1583,15772475614),(1584,1085496717980852429),(1585,136903762043084),(1586,626468692609219500911581560987),(1587,1008925627905581208),(1588,71939646596776410427867342),(1589,136903761952921),(1590,16175161566),(1591,1121502421899804825),(1592,66801121355898407332552840),(1593,76473450479738445022986409),(1594,12416614577),(1595,136901614207129),(1596,1139541013624946888),(1597,1121523865061171353),(1598,8966117539901095518355),(1599,1139547610493149365),(1600,986391133134340230),(1601,1099011913835569335),(1602,1090000867967975594),(1603,76473487373224943644418235),(1604,1135044011537080521),(1605,139100771786920),(1606,842273746773524627),(1607,842273747041968275),(1608,16443654365),(1609,119857237680263),(1610,1121523865061089449),(1611,1121523315305275561),(1612,1917043),(1613,579423041849148329194480099466),(1614,75263602025646816876478609),(1615,67405547493827958780666004),(1616,1139547611231748280),(1617,936843840987472008),(1618,842273747646120104),(1619,8523238036351483216022),(1620,616564265157791339876579729574),(1621,1121529912375042229),(1622,9335174031209408135340),(1623,1094498968963309715),(1624,9335174031210750632136),(1625,9335174031209609765079),(1626,73450729886136926427529384),(1627,579422437386256546727319519370),(1628,8191340771957957787802),(1629,1121529911972421813),(1630,76473745663680668939780273),(1631,5030631862748276263157399928823974),(1632,1058466323519676623),(1633,9335174029561080512725),(1634,614087780911395617997314596928),(1635,9187564044322335940742),(1636,8892389112049942503569),(1637,9335137998014544224463),(1638,9335151500016058065064),(1639,8191340768109532520602),(1640,73450766923757856256327884),(1641,76473708761182573084483798),(1642,128658297012326),(1643,16980123816),(1644,1008927827197239452),(1645,14967070816),(1646,986391133134405766),(1647,120409073868934),(1648,2064475),(1649,121510599155912),(1650,8966176086144348250251),(1651,8302034751047253360797),(1652,8966117539350199099539),(1653,1139543212648243404),(1654,1117015867454570701),(1655,1094477525197996179),(1656,106114214731921),(1657,569514986882342018429739950214),(1658,8191327264458147504329),(1659,12987052816778589241376),(1660,8781695141206782566535),(1661,8966176089445030863055),(1662,534854175943384603354314457224),(1663,1116998272919207993),(1664,134702590951592),(1665,9335169527061703000269),(1666,16913350842),(1667,1121523315305160857),(1668,130306356682952),(1669,999917878961627271),(1670,96718529974000387191210001),(1671,8966104026902922125513),(1672,9335174031760506552529),(1673,1121496924475957398),(1674,76473745668181519452856504),(1675,1121520016837714127),(1676,136905573990581),(1677,106115422847144),(1678,1135041812513890484),(1679,113261375782927),(1680,106114953126033),(1681,100952795824878851417890895),(1682,7626800096939443895885715120914528),(1683,116008611299462),(1684,116009685147786),(1685,68613440138143526198296711),(1686,8265145753304180457519),(1687,76473745663672971351752855),(1688,64986847178257875573334160),(1689,128655344189494),(1690,4612122915974116933661),(1691,14967038138),(1692,1058448728716075162),(1693,83567246057489),(1694,37782510941179012280877088),(1695,1094503917571096746),(1696,8781618566815152193671),(1697,1117027411990945979),(1698,85771571437601),(1699,12550733981),(1700,123709890822301),(1701,102816485294234),(1702,133605831155925),(1703,8781690607368437637255),(1704,72846451542859436610936974),(1705,1094503917571219669),(1706,824258249557745814),(1707,71939277553795349765021835),(1708,981904030141407378),(1709,69520872399639044158505094),(1710,8781546491630270398599),(1711,999920078253801619),(1712,8892344075504718184601),(1713,8781695141208057569449),(1714,5030594721826793219665755435696280),(1715,34155733468823776722681870),(1716,67708074110159690749141139),(1717,60147306544628731920924694),(1718,139104932995309),(1719,1121514516997619865),(1720,85768417058849),(1721,73450914551754191149842636),(1722,1121529913046163637),(1723,1040428282691272873),(1724,12953542824),(1725,995415378242396298),(1726,76473081472792229632860314),(1727,15772377295),(1728,10403111055),(1729,968391031765778567),(1730,16175055055),(1731,9187491980683265974429),(1732,9298276039463033053394),(1733,75264487744115471537578184),(1734,8892389088408227872910),(1735,9335052420824927109274),(1736,124258908258418),(1737,9187568552321285021865),(1738,14899863598),(1739,16040943662),(1740,4827785482278861670450123736801302),(1741,139104932790453),(1742,7084094723636960100384),(1743,8265082710607321956496),(1744,8191340776356541169818),(1745,1135012671227527324),(1746,8966135548799832473746),(1747,1121530462198112440),(1748,1094498968963571890),(1749,73450582456316567458594962),(1750,8781708649256550097035),(1751,7084369463005371957271),(1752,1135039063399309484),(1753,8781690629910171271334),(1754,105563586043937),(1755,8781636581217151434894),(1756,1076489511141646385),(1757,8781708649257691111594),(1758,599232499111764944048062873734),(1759,128657223270486),(1760,1071985917487825005),(1761,8965959894120512315530),(1762,616567892525618061064776859854),(1763,175934745804832),(1764,1058467971176259681),(1765,138554573168844),(1766,1071983720074961031),(1767,8634098642579275219111),(1768,7121253956603625078937),(1769,106114617417881),(1770,1008928925030785177),(1771,1089992620221554834),(1772,8486511180284925698087),(1773,8302034751047320739985),(1774,1013431975439179921),(1775,68010268703105896915665053),(1776,1049465171377447046),(1777,1035947225669755014),(1778,9335174031210079281335),(1779,71937912373122410124509326),(1780,9335174031210683580598),(1781,1071985919098724522),(1782,133055739748507),(1783,79170139185167),(1784,113259361722383),(1785,123158188392481),(1786,8191322754810601742471),(1787,279805884750227058823260405774),(1788,13577312602188029493265),(1789,123158188490785),(1790,67704015349025832409096224),(1791,72543814246023676207759392),(1792,255035295166715121084143968278),(1793,8892402596457726746766),(1794,594280739987681627871027519520),(1795,134155586650226),(1796,824256600088977543),(1797,9298276039463032791218),(1798,1085464278964977830),(1799,102816283992218),(1800,1116998273120755879),(1801,71939609680763667063554182),(1802,8966189605742276296870),(1803,1071958427885191337),(1804,76473745654670720637821128),(1805,995415378779332754),(1806,65289410570967669760229511),(1807,139104597278893),(1808,71937949244090909535092874),(1809,1139543212648112304),(1810,9335169526511208620205),(1811,9335124487216131694765),(1812,1139539913509036205),(1813,11806925119050203201568),(1814,55617266144289887205113992),(1815,864793394580627612),(1816,9187564047074537840816),(1817,36574175471427282584936465),(1818,1139543212648366256),(1819,601708380518645410685210747014),(1820,70730351788228314701971594),(1821,71032730812578761746538634),(1822,71939794188743398680830158),(1823,76473745668180420343849147),(1824,71939351412814943110873241),(1825,16175194339),(1826,435806883542358030672054009992),(1827,55616491358518594042486920),(1828,8228076619823022727337),(1829,8781708649256550097071),(1830,16175194158),(1831,123158188458017),(1832,8781708627814932406441),(1833,1121502421430042769),(1834,15973753047),(1835,614085967522769794793001386134),(1836,1013432525933666450),(1837,14967038048),(1838,9187482952041386860713),(1839,67103352950441142543122578),(1840,139101174177937),(1841,8781442908838773792903),(1842,71937986160098704962502801),(1844,96217066512527),(1845,76473745663680668939780263),(1846,1139547610761887858),(1847,1067481219825541326),(1848,1071953480082710663),(1849,1004399485672153223),(1850,130304208887976),(1851,8228076619823022727334),(1852,1085466478122492072),(1853,132503232192687),(1854,11611234429),(1855,6899906536868456636566),(1856,1085496717980590253),(1857,9187577558973266985127),(1858,623997044361407791257462669479),(1859,8670969634721742692491),(1860,34155991687204313848209440),(1861,12987016787981905813536),(1862,15101305032),(1863,13577312604387119996945),(1864,9335137971074227364009),(1865,13577348635934797389872),(1866,111225640025577860217970735),(1867,120410953375858),(1868,202864257794080),(1869,1785971),(1870,1982682),(1871,9187577550725185020087),(1872,1139543212648267957),(1873,16309174453),(1874,1058466323049865370),(1875,1917114),(1876,8966085996559346221191),(1877,70730462473201304657838284),(1878,7121276471302152790049),(1879,134155586912370),(1880,1094503917571219657),(1881,16175055023),(1882,255041945181199821217651351566),(1883,108202698242195238399959087),(1884,12282405014),(1885,71032878404550149320851595),(1886,101167351849095),(1887,139101174399144),(1888,62870636662092568835793031),(1889,106113677393936),(1890,614073271218444040752331014158),(1891,76171514204273961841655988),(1892,72543851211627149206864016),(1893,15101190319),(1894,14966972506),(1895,75264524651099022461124785),(1896,9003105614086855344295),(1897,8302034752697594871968),(1898,16712007861),(1899,8265069165717538734161),(1900,932341339932188806),(1901,1139516818798157857),(1902,76171182144862937689718954),(1903,1099011915513651410),(1904,75264155594614860236005527),(1905,9298276030114096889970),(1906,100949106403997718168084494),(1907,981870491076845706),(1908,819740354534367366),(1909,8892389086209204658342),(1910,1013430877135913114),(1911,458071970269077539887304269856),(1912,62871780364736984255660168),(1913,968375087236792473),(1914,72846562340433964538658987),(1915,15503941839),(1916,76171477315281164759933111),(1917,67708074123674889355853998),(1918,8560262142083443261511),(1919,15973703895),(1920,15973703887),(1921,1013431426757615773),(1922,73450729886136926427553966),(1923,1135041812513841332),(1924,13872496542763753201720),(1925,102816485367922),(1926,9335174031208602861721),(1927,986403781008244890),(1928,1099011914909573335),(1929,1089987120515678387),(1930,8191345281055143190685),(1931,123158255820847),(1932,9150620988537844391975),(1933,134154512908402),(1934,8670969634171383144587),(1935,102814740209754),(1936,6789226074074460078218),(1937,6899906535768945041562),(1938,16242172111),(1939,7121285486199533084817),(1940,9335065933273814474897),(1941,842274297670353043),(1942,1139534415682281617),(1943,1094477526137757831),(1944,6899911046515666509959),(1945,12987016787981637378080),(1947,9335110967619747274927),(1948,106115422937267),(1949,9335137998015013806255),(1950,591806069462254909340568404172),(1951,16040910926),(1952,1139547609755197624),(1953,1004416528907952307),(1954,136903225057464),(1955,7674777890850203615367),(1956,75263934283242612441890950),(1957,9187491977930661314694),(1958,76473708761184222754242733),(1959,11142342363015744405542),(1960,616566078620208645728298672294),(1961,16980074664),(1962,1085494515534741673),(1963,8855446081008154804368),(1964,8670987630975357599883),(1965,8781708649257691111563),(1966,1058466322915647559),(1967,15101321306),(1968,65289410679054060817121415),(1969,1040432681274720431),(1970,589329282504815960585776996486),(1971,1139543212648169641),(1972,1917053),(1973,1094495120403939478),(1974,126457662332999),(1975,71939166783244619765596315),(1976,1523827),(1977,1094502817254269129),(1978,1094495120404390089),(1979,8670969634171181932686),(1980,119859318284467),(1981,8781447412438468468878),(1982,16980123763),(1983,1139544311555645621),(1984,1058448728514699406),(1985,1441214007527989280),(1986,9187564022332707479729),(1987,299615645461932311582263738393),(1988,1121502422369714342),(1989,1085498366912831664),(1990,279794095952431733781381193750),(1991,616567892341128084733062955142),(1992,9150688561780017922200),(1993,1076485117055426698),(1994,1116988926331912283),(1995,8781442908838773768327),(1996,1824026575072108616),(1997,1441218407722131481),(1998,747805852612901954708832616486),(1999,98967926202513),(2001,6863017558368784269427),(2002,128655343943704),(2003,833266548458487961),(2004,101717107900569),(2005,8966117539901095764115),(2007,69823805015486530030190735),(2008,8781582524825738797191),(2009,71939757236704607144108167),(2011,1121530463808970936),(2012,1121530462734844057),(2013,8302034751044568981649),(2014,13577312602188029632529),(2015,8966135553199758000274),(2016,4827792911429812183138106617438374),(2017,1013429227197423769),(2018,9335137998015349260457),(2021,1013430877135978650),(2022,1139543212648267893),(2023,1013431976714248337),(2027,1121520017106231513),(2028,9187491980683265704093),(2030,9335174031210683621558),(2031,128657894359136),(2032,1085497268340654256),(2033,1139543212648169648),(2035,1121530462734917785),(2036,604188189753721874775044161715),(2038,601710798849972047855851192454),(2040,1071985917487882413),(2042,626472924366146514227314466984),(2044,7969822186296535220247),(2045,194076217974816),(2046,12282405030),(2047,8892402629994106716329),(2048,8302034753246813847705),(2051,9187491980684071370912),(2054,11142189240628413808657),(2055,1441218405574565920),(2057,113643491624268673533354039),(2059,138554170064950),(2060,37783396393906147640672288),(2061,226503757856800),(2062,170978420654112),(2063,36572404372303933834838048),(2065,8707921671312779993227),(2066,1139543212647948381),(2069,102816418168989),(2070,932341341543014539),(2071,833266547921584281),(2073,108202661326189092844003375),(2075,72539128241588252415746080),(2078,100615582834826),(2079,72543555500698339354468384),(2080,34156139337725794375295008),(2082,134702188167317),(2084,279803768724178326555694850080),(2085,9150404794861318774800),(2087,16913260759),(2089,8781713157805120503947),(2090,8707921671313585160331),(2091,56524071293056340049674378),(2092,139104933027954),(2095,65288783476248604570755222),(2097,62870046285209169762017416),(2100,623997043402050974995499638963),(2101,14966014030),(2102,8376917447770257617167462351634511),(2104,2064618),(2105,102816619585650),(2106,1785963),(2107,126447528566823),(2109,1098993770350174322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573715 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac4f0817d1045 0x5f613682610546 0x5f45438753007d 0x9740df85bd1cba) (w 0x1f4151826104da 0xf660ec8879205a 0x206c40883891609 0x333c47a89c7102a)) (q (w 0x368c2d085bd1e0e 0x98412e869f1046 0x80402880550546 0x3d6404381d910f2) (w 0x6c413682a70afa 0x26740be41b1830e 0x98413681b11a3a 0x5f60438ee10546))) (q (q (w 0x18e476381f51775 0xdfc83441b18c46 0x9b412e85c30686 0x1816151838984c2) (w 0x18143a9ce791c19 0x984136817d0362 0x8040ec82a70546 0x98443c875282fb)) (q (w 0xa0c3ab86828363 0x176c0fc84bd0d3e 0x984136818d0712 0xa9c0ec82a30362) (w 0x6c477083d88363 0x5f603e808702fa 0x3bea0d8c61f1c95 0x3a720fcc47f1e92)))) (q (q (q (w 0x24745dc42018a86 0xae475e82a704da 0xc3c62842838546 0xc3c0bf43d9814e) (w 0x9521ecc24707b2 0x2ee440b8941020e 0x3af40e383d91012 0xf661bf8f450682)) (q (w 0x63423fce271771 0x166c12e857d07b2 0x54153826d06fe 0xa8c14186cd0046) (w 0xf6613082b901e6 0x16c40c6857d08fd 0x1a7c35086830b7a 0xa8c366826d07b2))) (q (q (w 0x9b410082610686 0x81e3cd820687b3 0x11fe40e8df90f71 0xcea2edc26d0401) (w 0x5444018e4f1e4e 0xd1c81f8cc28c0b 0x205c009882315fa 0x38641e1854f0d9a)) (q (w 0x2ee441183c30a9e 0xa0c40f88090d46 0x3cc2ed860507b2 0xae407d857d0546) (w 0x9b474e834b04da 0x63418689d68027 0x9b4009859b0b66 0xae401182a704c2))))) (q (q (q (q (w 0x29742ea86ca8027 0x13aa141c4ff0a02 0x2ee417b82830d8e 0x9ac13686cf13ae) (w 0x4c07d80f30546 0xa0e1368e9d0572 0x35245d1816f200d 0xf6613688b48697)) (q (w 0x1b0c6bd81d51909 0x16f42b5818d0a3a 0x1a8466183471e8a 0x3a722cdca7f0d3e) (w 0x2f1c4eb859b1866 0x984136889718be 0xa8c141801301f6 0x9b400989430572))) (q (q (w 0xa0e3ad89d68027 0x166e6318c6b01fd 0xe222edc12d1e45 0x5f43d68213037e) (w 0xa8c130826d04ba 0x4c0ec8283054e 0x15f47ac8bb882fb 0xa9c1368f531dc2)) (q (w 0xe26404817d0026 0x2072302c47d16d9 0x34747c746839bfa 0x22fc114886a8ea7) (w 0x14ec3028b108eaf 0x189c2d98f530bb6 0xef40fc8c850d9e 0x3e3c22f837f0762)))) (q (q (q (w 0x324434f869d0b36 0x152407f41f9800a 0x3d4c78343b18002 0x189c2cd8c970d3e) (w 0x1b3c58c8c1509fe 0x7e474e80050762 0xe240ff82f705ea 0x9ac13080130506)) (q (w 0x321229dc2a304da 0x3f2c74e4395872a 0x143a9869f1e0e 0xbd40fc853b04c2) (w 0x4c141838903fe 0xbdc136826b0546 0xa0e263867883f3 0x2ee21c4cf8f0d3d))) (q (q (w 0x1a842de8347072a 0xa0c1c486c51e96 0xbd429d81f91ea6 0x14151826b04da) (w 0xdb440b41f98026 0xeac76b88a086db 0xa0c4ba803e872b 0xfe00285471e96)) (q (w 0xa0e000854d01fd 0x14ee00281350eb1 0xa0c2edcbc71771 0x1417a8f53205a) (w 0xa8c00981f9007e 0xf6201fc26d04d6 0x181601f81f9178e 0x5f43028bb70505)))))) (q (q (q (q (q (w 0x140fc83c3007e 0xf2009c26b0026 0x6b201ec00500c6 0x97201fc2b11d8e) (w 0x22d2031c2d50b72 0x18c366818d13e2 0x5f602a826d04c2 0x1a5431f85ff1771)) (q (w 0x150c2ae844908d6 0x104454f8a7f0a8a 0xbdc02e41f98d9a 0xf42108d9f00ce) (w 0x32240fa81f902fe 0x36c0c681d302fa 0x9ac7a182d12056 0x14031803f05ae))) (q (q (w 0xf6130826d0026 0x7d436681fd0c81 0x984031818d007a 0x24ec1ec403d84da) (w 0x4c01e81d909be 0x9843ba82b0807b 0x329c144403f8026 0x9b401f82a100cf)) (q (w 0x7f482a403f8026 0xfc45a8e9d03a6 0xac201ec26d007a 0x63416a806300ce) (w 0xfe009826104da 0x2d1a031c1db0df9 0x275400c406785fe 0x2e7206dc6cd1dfe)))) (q (q (q (w 0x5f64f6865909ce 0x8d40ca82cd1ced 0x9946aa41d3831a 0x976751881e83f3) (w 0x28f2130cd671039 0xa2636683ed0c82 0x26c150c3170441 0xf6647e87da859b)) (q (w 0x74e13c82cd03a5 0x16ec58d42cd87a2 0x1ad4447446b8366 0x18161fd83ca8bff) (w 0x19e6622862b1041 0x3882023c2cb008d 0x188c70980051b9a 0x8ec19d46958346))) (q (q (w 0x3a423a46fd82f2 0x32323acc4a10ea7 0xc144d1475b833a 0x3b2c0e986ce8eeb) (w 0x14020e9c8110c4a 0x2f247534833826e 0x20444048107102e 0x2ba44b3489783a6)) (q (w 0x102c4b082c70ade 0xcec7c289048817 0x225a45ac2d112aa 0x19c15548bf8136) (w 0xb4418083330026 0x22fc5db804c8667 0x22fc5db86ce91eb 0x4e00982b0920b))))) (q (q (q (q (w 0x3a1249dc2d11f12 0x204431082ff060a 0x23d449d82d1120a 0x2f1c50a4905912e) (w 0x3d2c4088a450182 0xc04156899b097a 0x24ec482826d1e5e 0x74c47a82d11396)) (q (w 0x74e44b88bf176e 0x184c43e86a510e9 0x21d60e98c3f0c2e 0x21d436785630135) (w 0x24ec3ba82d11336 0x346a43ac8970602 0x225c18088751b26 0x26a0e9c04d03a6))) (q (q (w 0x74e44b81d3176e 0x2a8a43ac3491875 0x30da012c0250046 0x7bc647401d803a) (w 0x2aa40f789ce90fb 0x21f47c98ade912f 0x22fe0048c8f018a 0x9b415688970565)) (q (w 0x2a542c98ad2912f 0x22fc1598897109e 0x15ea45fc26d000e 0x1b3c2c9816182c2) (w 0x34d247ac26d0566 0x17ac83849058942 0x1a5c2488fbf09f2 0xbe418681fd130e)))) (q (q (q (w 0x9456f8897117e 0x6d432d828f031a 0x1b3c13682b3055a 0xacc79f8ad28567) (w 0x2042159c8f50d9e 0x1b3c15986978c4a 0x1f5c48288128567 0x208c40787f3102e)) (q (w 0xa1c20189750f36 0x7407d8c9309f2 0x2b7c1368a5f004a 0x2bdc00548f58af6) (w 0x2ce477c82d711ea 0x187431088090af6 0x61c45f88110c4a 0xc34136830b17d2))) (q (q (w 0x6b247ac1d30316 0xa4c7fe8a9b1da2 0x22fc00541ad8312 0x4d40b08fbe920b) (w 0x9b436788bf120a 0xa1c4ba8816920b 0x3c5a985eb0c4e 0x196c6f284870d8a)) (q (w 0xc9429a816115be 0x74c096805900a2 0x1b3c0d68a0d11ea 0xacc48282f904da) (w 0x58636788bf0016 0x63c62282d50789 0x1e6c401880f0e0e 0x121c143840312ea))))))) (q (q (q (q (q (q (w 0x166c09243c581fe 0x29bc55a89cd0a4e 0x3efc622853b002e 0xf1407b82d3168a) (w 0x2b7c32d8a5f031a 0x7642bd88090c4e 0x2c029805b160e 0x74c0b08aa90392)) (q (w 0x283415988f5117e 0x3cfc13686cf035a 0x11cc44541618d9e 0x203c5128aeb0ec2) (w 0xa1c16a89750ee2 0x4c427c818d02aa 0x297c7df84270cc6 0x15ec5098adf0cb6))) (q (q (w 0x2024408861d0c42 0x1445f826d03a6 0x3cbc15a801d004a 0x3cc07d828b0d2e) (w 0x283447a81611e5e 0x58615980e10d9e 0x249a0d6ca25101d 0x127c48042b391d6)) (q (w 0x3ec2188a7c878b 0x8162e58204890f 0x1e4a27ccb97124d 0x1864321453b8c42) (w 0x1a5e24f85548b37 0x166a009c0130555 0x150c796459b8b72 0x66c16a80128f27)))) (q (q (q (w 0x217630b885c9117 0x3fa475c5430761 0x23d65dc889b0876 0xec677683b10a01) (w 0x78a480c1311135 0x2c0d18c8f10fa 0x2ee46948adf0af6 0x6747a9882290fb)) (q (w 0x2ee4622881b0d4a 0x1a842b383b0920b 0xcec6a1889b114e 0x21f40048305020e) (w 0x20245dc8f2f188a 0x313c2698c708acf 0x2cdc47a83b1028e 0x7bc004889b064a))) (q (q (w 0x159c3448adf002e 0x196c52f8cb50372 0x16c48286eb0af6 0xbe4622887d03b2) (w 0x1a945dc82ad1e5e 0xec440a40179036 0x15ec32d80170d8e 0xbe40ec805b120a)) (q (w 0x21f4004881b0d62 0x2ee47978c45055a 0x5c78f8aa8802f 0x3cbc62282ad10fa) (w 0x5e40d86b11772 0x1a3a1d8ccdd1029 0x129c4c188e7185e 0xcb441087270e56))))) (q (q (q (q (w 0x634409880f05aa 0xc1418681550fae 0x5c5dc9071056a 0x159c18789008acf) (w 0x323c1d880fb01e6 0x1ac45dc8aa90516 0xec607080171036 0x6347cb82d51355)) (q (w 0x78e00e800503c6 0xec2107c20f147d 0x15ac5f0456785f2 0xe841a083af09b6) (w 0x5543638501070e 0x26d42cf86250c32 0xc3c32d8a5f1f7e 0x34ac10c8e73060a))) (q (q (w 0x28540f7820f03c6 0x3ec07985670516 0x140038025003a 0x5c15282b51772) (w 0x22fc36741e38762 0xe860ec800b041f 0xd942a78341196d 0x28fc0e189d307ba)) (q (w 0x3e42bd818d1842 0x2c36687b7018a 0xa2c15281d90742 0x78c0f782f9002e) (w 0x20522b3c3b11772 0x167e50a8a450e66 0xbe440d86b10ace 0x167a2b3cbb90762)))) (q (q (q (w 0x2ee417c881b0d62 0x3d7c1d0459f8762 0x206c35885670b3e 0xb4c5dc81e30762) (w 0xec414581ef031a 0x312a0f1d071002e 0x4d40998bab1efe 0x78c55181b5112e)) (q (w 0x205483880171772 0x218a00bc81b0d62 0x38aa0f1c8430d66 0x10dc32e43a19592) (w 0x3d8c00043b18ce6 0x7c46fd45678a86 0x15ac08a82c683e3 0x5c753459f8a3a))) (q (q (w 0x1fdc3598800802f 0x1a261828dfa8cb7 0x203a399c543061e 0x5547e787b79702) (w 0xc3c18286890a3a 0x41c46008ea70e66 0xabe30f82ae8d13 0x2202399c54b0f69)) (q (w 0x19b432c47b58a92 0x21f62a48b549003 0x98a0bec0db02f9 0x1c57c42638592) (w 0x229e3128d569103 0x353a47ac5251a05 0x92c54749018c46 0xb1e2a182c6920b)))))) (q (q (q (q (q (w 0x167a4a1c6231ac5 0x464495459f8a86 0x1ece00387b28233 0x2c4a4aac54b15f5) (w 0x27445ab498793a2 0x268e2a58bde933b 0x326a4d5c3411be9 0x7f403149cd8012)) (q (w 0xa0e2a38282939f 0x3192205c5470815 0x188448949d18722 0x278657e8a369227) (w 0x1d023b7c6190edd 0x18747ad47418a8a 0x251e0b38946941b 0x2bb22ccc2390b31))) (q (q (w 0x151439c4a138686 0x76c30f82168e73 0x13c634384f0942b 0x3fd2512c6131779) (w 0x12f425a4a378596 0x3e607c878a896b 0x27923c5c3451425 0x12fc61849e5846a)) (q (w 0x20961c388249427 0x3e5a2d5c5ab1899 0x218a52ec6250112 0x2c438a4a5f975e) (w 0x42c14d827d08a6 0x129c07482c10e46 0x1e7c3b087210dde 0x16cc2bd40b19306)))) (q (q (q (w 0x1c9c24a8c1c8217 0x1bbe5df847288a7 0x1c560c985a308a9 0x41c2543c49f0f41) (w 0x3d4a547cea7060a 0x41c45dc866d159a 0x4d45554a999d4e 0x125454c88209537)) (q (w 0x134c1728ccc9557 0x2ad42fc86ee956b 0x328255ac46d056a 0x1ac440a8ab51c7e) (w 0x1a2400b880f1036 0x2aac2138ea7151e 0x26d42bd8a990cda 0x1ac68388bb91042))) (q (q (w 0x3cf254cc5b31ea5 0x2bd42814aab8d9a 0x2ba64a48820956b 0x1ac68388bb90d62) (w 0x141c28e8a87102d 0xc40478026950f 0x15ac26d8fcf0b3e 0x1b3c1d7819f0b22)) (q (w 0xd0427d818d0016 0xc343f081350266 0x15ec7e58eab0a86 0xeac76b8886833f) (w 0x1d3c3d483c90d1e 0xc40e382b5035a 0x6b61e18df10d0e 0x33fc28487a90d1d))))) (q (q (q (q (w 0x9543cd81ad0946 0x6b6404868708da 0x156212ac49f102d 0x8742848773147a) (w 0x367415a899f038e 0x3d4c0d6802d04aa 0x13ec4c3800b070e 0x390c2c9858b0a76)) (q (w 0x1a2400b86cd152a 0x67c2bd8663151e 0x19cc75383c30cea 0x1a1c236865d20e2) (w 0xb65dc86610d62 0x5c0d6ca411015 0x2ea20e3c6b1151e 0x23fc1f68a3d0c0e))) (q (q (w 0x71c4078817093e 0x2a3c3448347005a 0x19cc330819f0cc6 0x1a1c1e1865d0cea) (w 0x41c42368ea70d62 0x127c575402d9772 0x2a3c344880f102e 0x19cc0cf86630d62)) (q (w 0x1ac4343865d0cea 0x3a9c1e1907108da 0x3d4a0e3cbb90cc2 0x40d2859d0b6a) (w 0x2c1ad81c719fe 0x2aac55a81350266 0x67c016834115ca 0xf0c7538a8f002e)))) (q (q (q (w 0x11b432e86730cea 0x15ec83886b10d0e 0x2a1a016cbb90cc2 0x1974331802d035a) (w 0x41c434480171772 0x1a5a016c6b1151e 0x203c40b832d12a2 0x2a3c3448507033f)) (q (w 0x6b4838851d0d62 0x71e3588a8f002e 0x270a12acb211e65 0x1744103435b8a86) (w 0x1ee440483fb1be2 0x205c66d8f2d0fc2 0x23e41e1881d04aa 0x956407901b137a))) (q (q (w 0x3cb47598bad15e5 0xeae2a18a9f06b6 0xd1c2d6824b1ea5 0x185420a8ba90c0e) (w 0xfe459085588a13 0xeac40b85090f72 0x260c2388f6d04aa 0xf0c37789fd2036)) (q (w 0x9564078437084e 0x1f842e582071011 0x23e44f588190c62 0x2f54393872d0b46) (w 0x1ee41f6822d0662 0xd6c796856b103a 0x127c3eb88170a86 0x206c12a8495094e)))))))) (q (q (q (q (q (q (q (w 0x1a2400b880b101e 0x1ac47538a8f20e2 0x2ee401684370786 0x2a3c00b81ad038e) (w 0xffc2b5402d8d62 0xec45dc41c794ca 0x25ec49a4255a0e2 0x9f42c0901e86b7)) (q (w 0x109c602866b0022 0x197437a87510f32 0xdbc33186f90e6e 0x1a4434783a908a2) (w 0x1dcc3d486970ab2 0x1a245dc86470ec2 0xb427090710d72 0x2a3c0d6880f1016))) (q (q (w 0x2c7c358849f002e 0x2a3c35881ad101e 0x245a008c689002e 0xd1c0bd8373140a) (w 0x207213ec7b115e6 0x189430b8809174e 0xb1c2d2881904fa 0x71c4ba8fab092a)) (q (w 0xc3c00888170a3a 0x203c0d6881120d6 0x2ee4270802d04aa 0x11b48388689002e) (w 0x30043588ea7151e 0x291c1c98a2a8023 0x15ec1ab8cd11b1e 0x36a461888c7091a)))) (q (q (q (w 0x41c429a85490876 0xb65dc80111026 0x2c6443e8c0d0015 0x15ec26188f71326) (w 0x152421d8da9005a 0x33fc15f8d330da2 0x5c008881320e2 0x71e19386871772)) (q (w 0x197424a866315d5 0x204c344843b005a 0x30040e38bb90022 0x197429a8d42805b) (w 0x2ee400888130876 0x1a1c600880f20e2 0x2ba2016cea7005a 0x41c400888130876))) (q (q (w 0xb60168c011772 0x71e4658d0907cd 0x13212ac1710ad9 0x150c636427d859a) (w 0x115c6758eaa864f 0xb1c2a18c350822 0x9f42a1804c86af 0x300213ec043009b)) (q (w 0x9f4670436f83ae 0x24c2026c04d102a 0x276200bc01704da 0x208440e88191eda) (w 0xc04150427d9026 0x11aa1c9c18d0543 0xea60c4804d05a2 0xeae2d98ca110fd))))) (q (q (q (q (w 0xb44182818d1032 0xb441d543ff809a 0xea61d483ab809a 0x114619d8313031a) (w 0x2a440f282130c4d 0x3a7c0028ebd0d9e 0x30c33683890eca 0xf0c7c482b11636)) (q (w 0x6341d582d103a6 0x11ae02683170626 0x114602682d108a1 0x4541bf8d2f09ad) (w 0x26946508d4d0562 0xeac3d281950af6 0xb4418b8b4d031a 0x34bc513446d809a))) (q (q (w 0x32c400c84ea8a13 0x189c28485d316b6 0x269465086cf06fe 0xf0c1588b1b0cda) (w 0xeac02682d103a6 0x2c6c0c689a5022a 0xc5c22882d10562 0x1592228c04d1276)) (q (w 0x3b54741858d169e 0x1dd40c68ffd0526 0x134168833b03ea 0x34140808a7e8a13) (w 0x6fc34e874312b6 0xb4419d81b31f12 0x1343ba8509151a 0x4c0ce8d788a13)))) (q (q (q (w 0x14ee02682d10442 0xab42b1820f1e95 0xfc74281b9192a 0xc0417f8d791e62) (w 0x142411080130a76 0x2052107c04d05a2 0xe1c1ff88130856 0x7840608da10bd6)) (q (w 0x29147a5881f1a52 0x1254362857d0336 0x5e44e58df1099a 0x189c73584bd1012) (w 0x6e464a85630d9e 0xc5c0c681951d06 0xc1419d846b0626 0xf0c02682d1041e))) (q (q (w 0x368474e43ff83a6 0xab46de88ad018e 0x66c266856307fe 0x39ac0dc8195192a) (w 0xc1418b846b031a 0x83c168833b0626 0x28dc75f43ff809a 0xffc182804d0752)) (q (w 0xeac0c643ff841e 0xffc1898305062e 0x39ac451420f841e 0xb344048451020e) (w 0xc5c0c683ab041e 0x13416883050626 0xc4c18282cd08da 0x83c02682d10676)))))) (q (q (q (q (q (w 0x41c1d48cd6820f 0x83c1e84107860a 0xb346e4824c8753 0x41e083820f1a0a) (w 0x4c1d4830100cd 0x19e02682d1020e 0x16aa083c3330099 0xbcc5f640d381a6)) (q (w 0x3b3c30a8481008e 0x74c1e182ad0dd6 0x9240c6804d05a2 0x1d52023c0670486) (w 0x83e03382430492 0x3c5c40482cd1d65 0x19bc5cd424980ce 0x7f43208569153e))) (q (q (w 0x9241428277031a 0x8f419d81070c32 0x41e02682d100ce 0x70432f84111069) (w 0x41c1568f4b01fe 0x18e44f2808d0012 0x186411e86fd1c62 0x272c03381d30786)) (q (w 0x1341688ebd0492 0x19c45a804c820f 0x3b3c2f880468383 0x92402682d10dd6) (w 0x1592023c067047a 0x90c023820f007e 0xfe033804d187e 0x7bc03381071381)))) (q (q (q (w 0x256c1938d04808f 0x19c1248c3f1e72 0x185406941d3809a 0xc8c45f864281a7) (w 0x3b545ae85691e96 0x5c40338c3f0906 0x8401f82490382 0xb440e982ad0556)) (q (w 0x31b40f2420f809a 0x85c3b283890012 0x63430c81070526 0x83c2dc8cc71af2) (w 0xfc12481c100ce 0x74c15682ab0042 0x2ce2083c04d05a2 0x34c0838187008e))) (q (q (w 0x19c61f803f03a6 0x11c201fc04d05a2 0x231442540479eda 0x205c5988820809b) (w 0x20746b68b5a80cf 0x19e40b8e8b00ce 0x16844078be71941 0x207440688fb060a)) (q (w 0x17bc0fe84350d6a 0x27ac3b9873116b6 0xdbc40c40d38eda 0x208440886830b46) (w 0xfc4054107903a 0x198c7cd8a17101e 0x17ec60041c18d96 0x12cc0e085ef020e))))) (q (q (q (q (w 0x1cc447380d31042 0x204403387730ed6 0x205440b87f30a16 0x153441680db19c2) (w 0x152440a8545102e 0x28cc7c040678fae 0x176470b40d39c76 0x19f431e41078c7e)) (q (w 0x37ac2fe8e3d0c82 0x1f6c16288548383 0x250c0df8d7683a7 0x8f62a4836e841f) (w 0x20544118d3d101d 0x9260e887628487 0x1982126c88b0319 0x2d0213bc43f04e2))) (q (q (w 0x2404642cd8366 0x3dc4dd42d1800e 0x2d6a07bc5450002 0x235469242f395ce) (w 0x2082193c8a1114a 0xafc45e4333835a 0x20821c4c83d10ca 0x20741d4c8191e12)) (q (w 0x22621e8c3330757 0x70451243ff9f2a 0x104616288fc8383 0x4e40288f7b1601) (w 0x34c600442b85fa 0x152469b85450002 0x2192228c6cd0a9a 0x218443487dd1f0e)))) (q (q (q (w 0x38ca235c85f10b2 0x1f5c40e87b90582 0x205c40c880b1042 0x1144187806688db) (w 0x2082228cd37209e 0x312a240c819145e 0x11468278d3708a2 0x413a11ec23d0af5)) (q (w 0x2d6a241c18d061a 0x28f412144b383fa 0x120e2418d368a13 0x2072118c2310551) (w 0x14ee407850b9836 0x1b3473145698486 0x76c69b4581846e 0x120c11b86cd042a))) (q (q (w 0x204413088168b17 0xd041b3848f092a 0x1b144d78387073e 0x33bc32e8dfb1dce) (w 0x76c4998071061e 0x6e471a8d37142a 0x15142a4854d0b16 0x1604005843f0af2)) (q (w 0x120c11b82a908a2 0x190c2ec876e84c3 0x3521b3c6cd1fc2 0x54419c803511ee) (w 0x12de25b870e873f 0x9862a4826114c5 0xccc41085a317a9 0x2b2c63c458b901e))))))) (q (q (q (q (q (q (w 0x12de3368b5b096e 0x20741168a630b16 0x203c40c87b9147a 0x36c2a4854d102e) (w 0x37cc22885790906 0x36c25b458d8a8a 0x9842c644b78906 0x80c0dd8c448b1b)) (q (w 0x6fc3264203832a 0x61c3158e5d0556 0x104444c4591832a 0x152435a88910fc6) (w 0x15146f984510af2 0x15141ca85490096 0xf64428404b8a9a 0x12c42a81d3109a))) (q (q (w 0x80c40b8591101e 0x15341ca858d01ee 0x37cc22885790906 0x3ffa025c54504c2) (w 0x65443c8e770bb2 0xffa07bc2390d9a 0x198c24784951236 0x15244ad87911246)) (q (w 0x76c2a28df301b6 0x39cc00f85a1102e 0x17642f1808d0c7e 0x1b347068b090432) (w 0x298a0e9c5450a9a 0x74c0dc83d99c6a 0x120c02582390a92 0x31320e9c26108a2)))) (q (q (q (w 0x1b342dc84b7020e 0x120c11c818708a2 0x41c1f681d2820f 0x12c11c80f706ce) (w 0x12e22885790906 0x1f22083c54907b1 0x1cac3de87d1074a 0x2044407832d1436)) (q (w 0x33fc72785150392 0x74c20a8f6683a7 0x168482787910ce6 0x120c06d854d020e) (w 0x151400084510af2 0x1e42083c04b1012 0x311415583210ca6 0x74e0c381b90386))) (q (q (w 0x2aa4094819b1d51 0x18fc19283210bb2 0x36c36681d31c6a 0x41c241818708a2) (w 0x194c3c88242820f 0x393c2bc86eb102e 0x74e0dd821d0002 0x203c40c81931d89)) (q (w 0x92c6f881d31016 0x15242a68107043a 0x11442bc848301b6 0x12c40485450002) (w 0x36c25b904e81b7 0x19040df863c81b7 0x3d9c82741078d9a 0x36e24180db07da))))) (q (q (q (q (w 0x1f7c43d888908c1 0x162a0e9c87310ee 0x206451e881d0452 0x12dc67f846b102e) (w 0x11442bc854d209e 0x12c0008e4f1012 0x2082130c0db0a8a 0x28f440e87d70822)) (q (w 0x153425b88171032 0x472784510af2 0x15141308d2d01b6 0x90a190c04b1012) (w 0x205c51e881d0452 0x151469685490a9a 0x393c06d82610642 0x151402580011012))) (q (q (w 0x118a025c451047a 0x152402140db8302 0x12e2a48a630096 0x1b342bd8dcf1f81) (w 0xc4c411423d830e 0x1ae482742438096 0xa4464f42438486 0xa14130c65d0516)) (q (w 0x19d428443218096 0x12c2a4854d0642 0x8741218dfb1cb6 0xd9e2a28001047e) (w 0x99c13082930095 0x11e4242812084c3 0xe96751804a84cf 0x12c1d2829104cd)))) (q (q (q (w 0xd9c050804b0516 0x2840c083208143 0x12c14982430a8a 0x256c130804a8143) (w 0x90c2a281810a92 0x98433a832084c3 0x90c02585450302 0x2c0ee8c008487)) (q (w 0x99c04c802b042e 0xa4423c8485087e 0x1b34142865d0516 0x1514000804b0a92) (w 0x12c14982430142 0xc6c827406780ce 0x1412025c04b00ce 0x112a033c5011bae))) (q (q (w 0x39d42f640a18622 0x1b8c23b42178bca 0x98c7904243853e 0x214c43b42618592) (w 0xc4601d8c4884cf 0x36fc0b18b211591 0x13040f18fdf1f4a 0x271415a8ceb09a6)) (q (w 0x23a46508c3f0dbe 0xc862db83410a0e 0x8821b3cc6b18f5 0x264c46f43218642) (w 0x1f12190c321111a 0x15540a8815b015e 0xefc2c28785129e 0x56e1a385a1038a)))))) (q (q (q (q (q (w 0x125422f88c91942 0x15d40c985bb05c2 0x20240c68a8b1186 0xc4c7ee8de90a7a) (w 0xc84283803f169a 0x1ff44b3888f1262 0x23a44c9866d0a6e 0x170c5fe8fdc874b)) (q (w 0xc7a1ecc1891daa 0x24c41ec8537074a 0xe9647483211326 0x338c5ee8db913e1) (w 0x26dc3e58a8b092a 0x1ff41d281ef062e 0x141c35a8895111e 0x259c29b89310642))) (q (q (w 0x1b24474866d1326 0x32847fd8554874b 0x2a2c2e1815d092a 0x7bc18b89b70f96) (w 0x24c4474866d030e 0x15d40c9815a87ff 0x3d0424a88c91186 0x14f44048ca1197a)) (q (w 0xb845668fdd1bd2 0xc7c0c6803f169a 0xe943fb884b07fe 0xc8428386c907b2) (w 0x264c4b385371262 0x25220adc8e90cda 0x308c32e43a59696 0x293c196825b0e4e)))) (q (q (q (w 0x1f2c05780e902be 0x51c0a685110a7a 0xb840dd831f0a52 0x23a4336818d05aa) (w 0xf920a3c28b056a 0x11d20a6c4cd092a 0x216c0afc3f70852 0x2df44c1886110b2)) (q (w 0x78c421876718be 0xcb471583a110ca 0xad44748647029a 0x130440984cd092a) (w 0x5446518776829b 0x1f745ba87e48743 0xc5c29c83a1029a 0xe044098147063a))) (q (q (w 0x134c1bc84cd0982 0xd041908507092a 0x53615a815b0686 0x2d3440890491011) (w 0x1f743f28fa50206 0xfc402743e58fd6 0x8a474485830c5e 0x2d344088809069a)) (q (w 0x228444e86b30206 0x253c564884b1fbe 0x1cb439788d113d6 0x1ae4323832d0e4e) (w 0x13e47489c50b42 0x204442d898302bd 0x2b2425081030ece 0x24fc0f1884310c2))))) (q (q (q (q (w 0xe841f2804f10ca 0x1ae419085070c8e 0xdd41bd85b1056a 0xc5c18e81e70706) (w 0xa2c3368acd031a 0x3dcc409851d09c2 0x23a40a689c502b6 0x3a2c3be8582809f)) (q (w 0x40c2ba881110b6 0x24fc0f188611bd2 0x168435c850710ca 0x57e27088e9138a) (w 0x22ac13380710e69 0x20441ca83f70152 0x3fa21d0c5c90206 0xf96474802d0af6))) (q (q (w 0x15542ab84970741 0xe845eb889c8743 0x1cb439788d1129e 0x191c0af832d0e4e) (w 0x14744e285a10a0e 0x23a46f485751026 0x1f1a0afc1031022 0x1c6c3ff885f02b2)) (q (w 0xf940af81511946 0x14747b9804f05ae 0xdec2d882b50642 0xc744e2838306ea) (w 0x63418b81fb03ea 0xa2c336814d159a 0x13e49588e902b6 0x32840a6c37f1349)))) (q (q (q (w 0x884474815b009e 0x5661ce8c12809f 0xe920adc45f1b15 0x57e33689a5159a) (w 0x31ac1c0814709d5 0x27c40af84951192 0x19b402588130d9a 0x264c27485250a3a)) (q (w 0x23a4027892b09ce 0x37ca027c2211d4e 0x166a0a3c1511486 0x2d3c06e415f8472) (w 0x2f4461c40dd8ce2 0xe745da41fb9716 0x12c3da843b1646 0xf1c1d38c528643))) (q (q (w 0xdfc2fd83d88703 0x366c1428ed5005a 0x177c2c243a196b6 0x230c29e80e90326) (w 0x9cc06385030a22 0x99c4c743a584b6 0xe543cd8df10f46 0x393c0a2801b0152)) (q (w 0x152c28188eb1cde 0xac418f80e11256 0xe9401f826f1a5a 0x17644a482151012) (w 0x289c22b85750bae 0x16cc0dc81c509ae 0x16841bf8699037e 0x12c40986cd0bde))))))))) (q (q (q (q (q (q (q (q (w 0x29fc63585fb092a 0x6345668b5b0c02 0x19b402784b30742 0x17a133c8e90442) (w 0x144429e87cb1c9e 0x96c49e80c70a06 0x31ac02588131292 0x19b4566860114fe)) (q (w 0xb546f485d705c2 0x6341338ca116b6 0x88402784b30742 0x1cc46e343a591d2) (w 0x393c2fc84730ec2 0xb541d283a7884e 0x99c65082b505c2 0x2d6c3008c6b14fe))) (q (q (w 0x2b3424a804b1026 0x13c25983a1031a 0x3a9c47482210cda 0xe861d384fa84cf) (w 0x14440b185ff0099 0x308c4a4404d8f96 0x17c196825b0e4e 0x14f43e580e9009a)) (q (w 0x37a42eb83a10a22 0x99c15a82e105aa 0x204c53f8c6b092a 0x3a9c3008acd18c6) (w 0x13c474866d16b6 0x13ec495404d8442 0xdfc2eb834708ae 0x29fc0268ca1144e)))) (q (q (q (w 0x19b45668c6b18c6 0x2d6c753860104ce 0x13602788e90442 0xa2c76a814d07b1) (w 0x3a9c2fd804d031a 0x13c11084b316b6 0x1a1432e404d91d2 0x13e0c68675050a)) (q (w 0x21ea0a6c7311f05 0x18c41fb88731d26 0x3ccc4cc8c3882c7 0x215435a889884cf) (w 0x77412c43a1809a 0xe960448f7684b3 0x15542ac83f30a1d 0x1f5c1628820874f))) (q (q (w 0xf9615a8ef307b3 0x2b4a1f8c2391c91 0x75c47243f39e5e 0xffe75388e9009a) (w 0x125424f8c311025 0x28f404181188823 0x10443d5891b07ee 0xb143eb800109e2)) (q (w 0xfc40782290566 0x206402688211256 0x202475388e903ae 0x46640b881d07fe) (w 0xffc40e8e7b1c69 0xffe1108ea70b42 0x246c0a3c1471005 0xfb420a8a9f102e))))) (q (q (q (q (w 0x39ec2fd8fe313c6 0xcea21fc61f1042 0x204a228c3171bce 0x16041a381fb1eea) (w 0x100c0c683bb1022 0x3b04294831d014a 0x114419c8db50056 0x1e7c40e89bd1306)) (q (w 0x1044040868b087e 0x208430f892b02a2 0x3a9c0eb8819009a 0x19d41ff86730cc6) (w 0x140a0fdc8e90442 0xe7c4de88131a46 0x2c3cf84410256 0xeec346881d1022))) (q (q (w 0xccc20a840300c2 0x54450380ad014a 0x206402688210c3e 0x19cc3318ea703ae) (w 0x14a4474867507fe 0xd4110892b1b6a 0x1d1c34541d78672 0xe1c24f82890792)) (q (w 0x12c28188130d8a 0x2c2208c7d0256 0x1c4042807d1022 0x14a418e818d03ae) (w 0x134410892b1b6a 0x88433a83ff0cc6 0x3ab20ebc1fb11d2 0xc5c19d818d0632)))) (q (q (q (w 0x88433a815103ae 0x88433a8f9f11d2 0x30c32e81d791d2 0x24ac474844111c2) (w 0x75c2f1865883f7 0x4ac0fd85031c2e 0xaa4731800b0882 0xd4753861f11d2)) (q (w 0x37ec110892b0a52 0x75e40b8f9f1c9e 0x205c0eb8a431db5 0x2d320ebc22102a2) (w 0x3a9c0eb81fb8a86 0xc3c0aa41d79256 0x7ec8384339860a 0x3dbc67741fb94c6))) (q (q (w 0x24b430f881f1cca 0x208c53190710d46 0xe7e1778f9f03fe 0x3a746778d811c8d) (w 0xc141878dfb0f26 0x24b430f8e171cca 0x3e7c0a881ff142a 0xd40eb839f05de)) (q (w 0x290c1878dfa87ff 0x5441ff8c010f26 0xe7c19c81d7073e 0x4c42f941d783ae) (w 0x46c17c8e1687ff 0x1b3401a80c10176 0x10fe17f839e8237 0x10fc0aa8307073d)))))) (q (q (q (q (q (w 0x6240eb43078672 0x3f6420c834a83af 0x10fe5218d788697 0xe7e0c6830d073d) (w 0x7ea228c54314c5 0x10fc6fd839f0612 0x15ba0fdc151060e 0xc1e2a18ddd1512)) (q (w 0x7ea1cfc30920e1 0xac02241fb83ae 0x351c0fd44618102 0x10743c541fb83ae) (w 0x1d0453c840d0826 0x39ec0b244639746 0x120e30e89d488f3 0x18e47b182651cf5))) (q (q (w 0x12de26885f6890b 0x37da260c2d71f71 0xc444b344cd8b46 0x14cc0c482df15e6) (w 0x28e2274c52f0a56 0x8ac75a44398872 0x28d445b450980ee 0x632287c8631076)) (q (w 0xa477e43118622 0x3ef404b86050b42 0xfec4f586e90e96 0xa3408e4029845a) (w 0x150c49540978246 0x124651806e851b 0xc4228ac0ad015e 0x7d4184818d0376)))) (q (q (q (w 0x14bc29585330a2a 0x3a342ad855f0aba 0x35ea188c5431256 0xa44624451580aa) (w 0x6ec645453d824a 0x14cc2a1892b0a7a 0x160e2ad855f0a56 0x207410c8d1f0051)) (q (w 0xcb432081b50e5a 0x14f415a86c91916 0x20443dc87b70d9a 0x151c746892b101e) (w 0x157c2ae852b0a86 0x160c29983110ab6 0x14f415182fc8053 0x2f432e8e9c8547))) (q (q (w 0x110c0928c49052a 0xc442a3802905a2 0x14cc295855f0ab6 0x24c229ec5450a86) (w 0xa947d482151fe2 0x14402982a30a7a 0x33f400d8105011a 0xa404782d10a2a)) (q (w 0x15142a386cd0622 0x157c29585330a86 0xec7a940298ab6 0xa6014828d1d1a) (w 0xa418984e91d7d 0x2a7449540298abe 0xee297852b0a86 0x2e144048a2f1031))))) (q (q (q (q (w 0x14bc2958c730406 0x2b04410892b094e 0xa40aa87d7101e 0x14cc01d85451026) (w 0x23e2a18c010a86 0x204c25380b108e9 0xa8e40585f90fae 0xa8a152c5bd1389)) (q (w 0xbbc6008b851eda 0xa94410808f1256 0xec0aa855b0d72 0x150c32385330052) (w 0x3a342a385451026 0x150c186892a8053 0xa61008029031a 0xb201dc66d1599))) (q (q (w 0x96c02f408f84b6 0x297c01686d10b4e 0xa3418480288547 0xa962098b2c8053) (w 0x41d2188ca9f020d 0xea274c81b0a86 0x3dc0c6451594fe 0x2d6c300851481ef)) (q (w 0x2dfc63945158052 0x32b474e452b8bf6 0x14be2a1828d0612 0xce474e85150545) (w 0x150c2a282d51026 0xa8e268828d060a 0x328468a8a990af5 0x150c2a2866d1692)))) (q (q (q (w 0x131c1518e9d051a 0xc240c6852f0a86 0x158c1c242a3851a 0xe620c8039014e) (w 0x300220cce951031 0xc240c682010a56 0xc42263c543051a 0x63426383450c0e)) (q (w 0xd92188c28d0612 0x70c2ce4365804a 0xeaa263c19d188a 0xad4196872b11ce) (w 0x1456468827c8757 0x14543938f831039 0xaac0c781951012 0x9b41b284c70756))) (q (q (w 0xd042a285470d9a 0x84408d82fc86cb 0x1604722800b1266 0x412c404817513be) (w 0xe2467f822d1f06 0xa8c366832d065e 0xc44182830f0402 0xc240c681b3036e)) (q (w 0x1454393411b851a 0x198c1b2818f0236 0xa4184818d0d96 0x151414682a30402) (w 0xe22108c3110a8e 0xf421c4c32d1f06 0xeae1c4872b11ce 0x854215823705a1))))))) (q (q (q (q (q (q (w 0x247403181db0ca6 0x8441d588091802 0x198c1b285470d9a 0x63418283110d96) (w 0xc3c2a180290612 0xdbc14682a30402 0x3042108c5430402 0x2fe42bc81b91f5e)) (q (w 0x544600834111e6 0xd960aa87b7006a 0x15d456f8a690bcd 0x206439f8909084e) (w 0xd14410881d1eda 0x151c36683651802 0x75c2a185451026 0x1edc2098573092a))) (q (q (w 0x804151821102a2 0xc14184818d061e 0x198c1a28311051a 0xc1440780290d96) (w 0x180460041d7851a 0x28620ebc54303ae 0x5440ba85151052 0x31140c781b7024a)) (q (w 0x324c22e80ff05a6 0x2e4c0628aa91cb2 0x243464185790bb2 0x151c1368abb0406) (w 0x1062108c5430a8a 0x27ac410881d016e 0x2cfa05bc3890e5a 0x234440e88211eda)))) (q (q (q (w 0xcbc08d8c0686cb 0x34c2ba83650e4e 0x2dc404898d03b6 0x151c2e485ef0d9a) (w 0x75c30682111026 0x63418283110d8a 0x80418785430612 0x2de2a2828d0546)) (q (w 0x24cc0918d290cb9 0x277c2c08e17042a 0x46e01a86cd03b6 0x20221b7c6e10c61) (w 0xdbc10e82290236 0x2cb41f6881d0666 0x5440aa87b715e6 0x1b143068211016e))) (q (q (w 0xc3c10082a30bde 0xc140148309031a 0x2de0eb8311051a 0x46e0aa82a50f6d) (w 0x740e180390211 0xeac58a8f2f004a 0x324c0378d391012 0x4262a38543000a)) (q (w 0xe439388f9040d 0x151c15a81c3065a 0x1c1c01c8828840f 0x81c622818f0372) (w 0x323c03780930392 0x243440480ff148a 0xe62a285470406 0x33fc19683650e4d))))) (q (q (q (q (w 0x4241b580391026 0x10aa01cc5470a8a 0x24e0ed8f8105a2 0x37c41698c471371) (w 0x24c40488290756 0x15e43298039054a 0xd1c2748b770aea 0x1b2c5bf86630236)) (q (w 0xa8c2a386cd016e 0xc240c6830f0402 0xa3418285430052 0xc1440781d70622) (w 0xfec7474029851a 0xa3418680288073 0x24e11486308053 0x38da05bc9db0031))) (q (q (w 0x39fa084c0070096 0x1bdc4d2411b9376 0x187457e834683af 0x2df41a3420196fa) (w 0x186c70a42079982 0xa3604488088423 0xa8e2a4843b17b1 0x2a22152c9331a71)) (q (w 0x12cc0eb43119bba 0x17ec5ed8a2483af 0x12c74e43658c26 0x29fc27543898a92) (w 0xeae3368f0d134a 0xf462a88df31d31 0x10666a98eb1068d 0x10846cf83b709f5)))) (q (q (q (w 0x24ca210cf750876 0x2ee41cf818d1cc6 0x277c50a895d005a 0x10ee3108cf88857) (w 0x393a274c03f101d 0x313c48744eb807e 0xd0c4498437026e 0xfc2a38d2c8a2b)) (q (w 0x14f60448c168a5f 0x19c77b857d1439 0xf0c2a58161072e 0x152c0b080071772) (w 0xfc6f9455b8786 0x14b468b856c8abb 0xf0c0b08e9c8abf 0x156c74e45638ab6))) (q (q (w 0x161669d87b88b07 0x156c00bc0171d39 0x3cbc2638a588b17 0xfc1b0897f0afe) (w 0x15fe2a380010d9a 0xd842c6c2111d39 0x16462c5855b034e 0x2a8c554830b1dcd)) (q (w 0xb2c0c681d51d3a 0x164e44580050026 0x225c165902b0271 0x222c00380051e5e) (w 0x164e2c98e9d0042 0x19e4409836d033d 0x166e15a803f061e 0x20242ec863f0901)))))) (q (q (q (q (q (w 0x166c09c459f8ee2 0xbb40cd859f1552 0x9b47df86cd000a 0x164c5408a01000e) (w 0xa2c797803f0002 0x162c29e85911e5e 0x156c2b185470aba 0x175c7a3459b89d2)) (q (w 0x17142e089e3080e 0x2a040e18a011f7e 0x74797826d0b36 0x42c885931d3a) (w 0x1b342a3858b0a7a 0x156c003803f0ac6 0x14f60e18a58803b 0x5040a287bb0155))) (q (q (w 0x175c554863d0272 0x1401f82870bc6 0x947978083000e 0x2ae1e181610d9a) (w 0x5164528ba71141 0x20640a28a6d0ab1 0x14f405583ed081e 0x3efc27587710af6)) (q (w 0x151c00082b51502 0xfc0b08f2f04da 0x742ad800709d2 0x156c74e83c31012) (w 0x24442638e9c8157 0x10ec310855b081e 0x51600e80ab06c2 0x5144fb858d0afd)))) (q (q (q (w 0x156c05581a706c2 0x5a055c01d0106 0x7405581a10082 0x3cbc2c1401d8ab6) (w 0x2ae2ad8f788083 0x1c707830b0271 0x634055855b000a 0x7444580410596)) (q (w 0x2f52055c04d0083 0x6c50f4145856a 0x1340b085da834f 0x2ae1e180ab0a9a) (w 0x24bc2018c111721 0xac041835f0a9a 0x131e0798d8302a2 0x11229ec2c91c59))) (q (q (w 0xd5426a404583ea 0x25345b1802701b2 0x14f4022818d0336 0x20c01584c71bf6) (w 0x2ac01f81510aba 0x18947d8402781e6 0x20741e888ce808b 0x205c41088191216)) (q (w 0xa8c6a0419b9052 0x152c0b08ea687a3 0x5e1e180171772 0x10dc4878523026d) (w 0x32e424380410aca 0x2c942038ccb1452 0x4de30b854b072e 0xb1428889210001))))) (q (q (q (q (w 0xf02203c3a1056a 0x194c514879103de 0x2e6436b828704ca 0x12c020803f1d7a) (w 0x185c2fd85e90bca 0x3de07b81e08783 0xa2c07b81ed1e99 0x17942f48bf90782)) (q (w 0x12c020895b0bf6 0x185c055800518da 0x2ea207bc1371d3a 0x3324000855d0ee2) (w 0x151c30b80ab110a 0x9945cc41ed89d2 0x2dac0f643c18516 0x3f8c1e0818d1b1a))) (q (q (w 0x3dc1ed83cf1ece 0x256c1d084070bf6 0x151c025804109d2 0x3de09b8e9d18da) (w 0x5a09bc26d1d4d 0x4dc016401781ee 0xcc1c240f79772 0x2594013403386aa)) (q (w 0x8a4476413782a2 0x33041e884d483db 0x11440443c18c3a 0x27ac31981ed043a) (w 0x29f2022c5590eda 0x23c426c845701f6 0x17fc42541ed8156 0x168c21d88c2879f)))) (q (q (q (w 0xf3c02283d18b42 0x13a41e080cd0742 0x2f240f680f3026e 0x5c055849506f2) (w 0x33209bc3ed01ee 0x7b61d0801707a2 0x112013c02709d5 0xe841e781ed093e)) (q (w 0x204c2748017019a 0x10444104045804e 0x4dc39e80450156 0x370404941ed87da) (w 0x291a1e0c80903c2 0x2241d2840910ea 0x1db44c189eb0782 0x18740f685590ece))) (q (q (w 0x9c409800509d2 0x1cf402283970a96 0x207407b83ed026e 0xe5c4f88017102e) (w 0xfb407b861d008a 0x332013c1370e7a 0x2dfc2f787a319f6 0x25d45a6882902a2)) (q (w 0x9c2a3840d12c2 0x3dc00b813709d2 0x5443d1401787da 0x8b436589610bde) (w 0x243c3e7845b1982 0xfb416c840d12ea 0x5c47440279d3a 0x18742a58fb2802f)))))))) (q (q (q (q (q (w 0x3dc00b892b008b 0x129c5d28926802f 0x15f410040cd858a 0x360c0b084471dee) (w 0x153439e80fb14fa 0x1c1e18017003a 0x7200bc0f70156 0x5c11080ab0906)) (q (w 0x31444b401781ee 0x2b7c7df801d8192 0x3a8c4b840ab84da 0xbf43d9890d0192) (w 0xf6c00585e3191e 0x15e436680170736 0x584025854b0156 0x4de136802d0786))) (q (q (w 0xa3c48689f10319 0x9b43668dc30182 0xf6457540c18012 0x2fa433687711042) (w 0x2e520f6ce4f0cc6 0xc3c53142018932 0x202429781ed051f 0x225c69c80ef1d46)) (q (w 0x151c01f8c830182 0x152c09b826d005a 0x741e181610096 0x30626f8ad2803b) (w 0xd145998d510c21 0x63475184430686 0x304141820316a6 0x77c58381fd00a2)))) (q (q (q (w 0x4dc00e800b2046 0x152c01680ab0af2 0xf0c0b0826d0096 0x3bfc4d1401d802e) (w 0x323c00540c18c3a 0xbe46938f0e826f 0xe5c00b80c1026e 0x4de00e8bb91d3a)) (q (w 0x7b600581330669 0x2e0a141c75b0af9 0x1efc585851f09e2 0x27843648c3d064a) (w 0x63468982830bca 0x2c21e80cb1d72 0x152c01f8f0f0a02 0x4dc06081ed03aa))) (q (q (w 0x5c74e861d072e 0x3a7466f801d1772 0x202200ec017003a 0x63c3b9822d1316) (w 0x2b8c2a987cf13a6 0x22ec1f6840306f6 0xd4c167885d0206 0x2df427880711652)) (q (w 0xb644c988a31eee 0x2c6af85070a42 0x219c30e854b072e 0x2ee42b28e9d1182) (w 0x740268017007e 0x100c7a681188183 0x37ec0f088db1fe2 0x291c28e8b4d1eee))))) (q (q (q (q (w 0x740268017007e 0x119465785790c3a 0x4ac2a583971abe 0x1974331802d1d4a) (w 0x466060826f0882 0x46409bc9370559 0x7402684410cba 0x306060826f005a)) (q (w 0x30408cc01d1255 0x36ea060c0170016 0x1b0c09b41e18c3a 0xe5c487865d0bd2) (w 0xb430e804d0882 0x74060800b04de 0x22a09bc119002e 0x71c5a681030806))) (q (q (w 0x15f4290899306a6 0xe5c64285ed1abe 0x159474e861d0a96 0x30400581371772) (w 0x19a045c01d002e 0x3ddc5be805106ba 0x3061cc854b0012 0x9c04982cf14d5)) (q (w 0x22ec40983491012 0x240c51887ad0bde 0x14439d83ed1996 0x109c280895500ae) (w 0x15f40608a471326 0x1594433861d141a 0x74026803f1772 0x9e04583990a96)))) (q (q (w 0x1447538d3f1d75 0x743da850100ae 0x204a049c3990a96 0x1fc48988290cf6) (w 0xd4c465885d114e 0x3f7c0ae84f10c42 0x264c294851d0cb6 0x78c68289fb0a42)) (w 0x13400b803f005a 0x141c1cc854b003a 0x30604580270126 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(1,220453289410566),(7,74962256289212361784475745),(8,15704932439),(9,1121499123901980838),(11,13893034119),(12,1094496220117393614),(14,13893066935),(18,1094484123408851079),(19,1089991520239935638),(20,16980386015),(22,1917106),(25,70125667467950870095929479),(28,13577312604387052888081),(29,1139547611231617193),(30,76171514118675878886400139),(31,1581239),(32,963884132261617799),(33,16980328641),(34,1058466322915647623),(35,12618608887587232473170),(37,16309280983),(38,2039994),(39,76473524185638400890863784),(47,3210026233041166532633),(49,1062978719843836079),(51,73148203427459771806204050),(54,544755278406032920444406988938),(69,113811735625866),(71,1916979),(72,117659959230615),(73,8966108532151279870091),(74,1121515067961442473),(75,7969808679346279465096),(76,65288783350142316842197135),(77,15033966779),(80,1008912431550955553),(85,8966135553199758074039),(88,6957173539756478022558477596229657),(90,56831271426894235342291427456484769871),(91,8966113033551817031834),(94,116560246309013),(96,1053962723220971670),(102,299615645498780756036223762457),(104,1892477),(105,589330491430653589613729669289),(106,65289927079803932852248712),(109,37222278560237887437003879249375002760),(110,1121529913650462901),(123,1917111),(124,69521425950597086451187859),(128,1058469622188753101),(129,1058466322915647686),(131,1085497267535347881),(132,8966153565948462940307),(133,1121524965713928361),(136,1589895470011703334),(140,14631428279),(141,6899906538517992513686),(148,102814874558598),(159,3579060206902842753046),(162,55916988589755603762937888),(163,1008902535140999201),(166,1950120765420855328),(169,85772108693537),(170,105563586494497),(172,8966176086146227085451),(173,9187559539076595622088),(175,1121528812326477993),(176,1094496767792570446),(177,911198830801286066893874798640),(178,9187564045424129376432),(190,1099011914909606109),(194,1589837193277792288),(205,614090803521236679888167108673),(207,67706929993129676537004064),(211,8781650092566124880007),(212,4929197528786737898674918973161646),(213,1914091971288039472),(214,105565331071033),(216,1058470170803527855),(224,626470506440742849764356898996),(227,71939831023677053624467598),(229,55616823408919120069157009),(233,41210936217151951820151936521968410656),(235,1139547611231650008),(240,1058470171944542378),(241,128655746875456),(245,61147003124512628533347499552801423432),(248,626465367915641610839782539297),(249,15503966415),(252,1094475326912929942),(253,102816082436129),(256,554661820739554943554306703385),(257,8966176068551893704873),(258,11142324371707046256678),(259,1058466323519627468),(262,932341341542989959),(263,1040455770481967273),(264,1094503917571063974),(267,8781708649256550039720),(272,2064570),(274,12953534645),(280,1058442131310518411),(286,579424553153906724231464738985),(289,26297162157928486757777430),(292,589330491578065396123341004968),(294,9187320822455069933703),(295,75264229273503114548084790),(296,1080969475833340078),(297,72542670448848202592682128),(298,8302034753247350628509),(299,124259109585010),(300,4868367635366576983066464839057547),(302,14094344306),(304,824258249356419210),(305,100617461899411),(307,279805582297415733729571758112),(308,99517816004722),(314,8080642294215360282803),(315,1094498968694907027),(316,1581237),(317,977398780709625999),(318,108208011521560239842902054),(319,9003105606937009922230),(320,819738705199775883),(323,936862535504150670),(324,8707867618769321599057),(326,113809051148334),(327,14631264413),(336,1581229),(337,1094495120403849351),(338,73450914353572713774268550),(340,1058442681200550027),(343,1058470171944280203),(345,299616552525263421529146122272),(348,842273747645841542),(355,1139534415481405600),(358,100617193595030),(360,113259563843727),(365,1121529913448865973),(373,1116994424628682904),(376,9003105606937009897652),(377,9335174031209676570792),(387,8302021235847640326289),(392,8302034753797307441297),(400,8966176086696251818199),(403,7626800101776549316084055187292256),(405,1441214007528063023),(409,136352328237113),(411,2064615),(412,139100771516449),(415,7140032177226189398194071995605024),(421,9187491980680044454033),(423,76473708765686172778922184),(424,76472638732920062094139546),(427,626470505961059946005140193440),(429,11843354666614263267366),(430,1040450275608486038),(434,76473450479738995382894798),(435,1121523864255864985),(438,138553499271261),(439,4169450593402942324784),(448,6774587279018832520536411041497158),(452,1827031),(453,139104396099757),(457,12953485480),(458,1080987069696835665),(463,15705006261),(464,14631256184),(467,123323420671523352985853984),(468,13873068562588793446456),(469,76473745663670222505738424),(470,2292152473388800892537029227970585),(472,1139544311086096562),(482,113643491678320666228826199),(486,100953792367884799778045966),(490,72241619729702993593491616),(492,136349642924089),(497,1044936275129999447),(498,9150553435097082110009),(504,8892335047412259610793),(505,73450729886136926427529366),(506,127243907148985244444270679),(510,12987016787981905428497),(511,1013430325232271517),(512,1139543212849234093),(513,116562259992721),(516,8191286724913870004366),(517,1139543211977072800),(520,8966103982366392066137),(521,123709286916241),(522,132505379938449),(523,74962293209714411527602344),(524,1094503917571219660),(528,601706567129934008091720401040),(532,18943588268311194510422012578471608343),(533,8781492448984833335438),(535,8671010152272834715817),(538,139104932995244),(540,7626800098753644282063944331755574),(543,869297544165064857),(549,123155772473377),(552,16913277151),(553,1445774783236685846),(554,4464580488031405129753),(560,435807790716356108556700885127),(561,8302034750494813167761),(563,995394484165582994),(565,41210936217157393979016444960349552672),(566,74962256289213461229142160),(567,133605495578802),(572,9187564045424129376431),(575,13577884581332616077360),(576,614090803520912363533076127776),(577,15772344527),(578,8966203114338980913327),(581,67103352950441143818174599),(593,1117015863091470423),(597,1837521980254421017),(598,1040450275608510671),(600,599232802376341099175820443793),(601,1139547611231649965),(602,9335110970919221928151),(603,9187491972433707212945),(608,1121530462734835865),(614,299615645461887276137289482254),(622,8302034753246746378385),(625,1098993769745629283),(626,8670811988390866919562),(628,1499200),(632,8486502173637977514081),(636,279794095989347741577211330592),(644,279805581928444819058503049233),(645,131951059542065),(646,122603935866909),(647,792356587177400500631468638240),(650,601709891565230457882338771079),(661,76473524293741836055969961),(662,9187491980133442781341),(666,1139544310817661106),(667,139103053611165),(669,131954281414705),(670,55315034689386229911437448),(687,75263934305757865557885085),(688,9187577559522553233577),(691,69823694316991195045576857),(692,623994323392653722736808034336),(704,1004398935513636999),(706,83572547919905),(711,2064443),(714,8781474434036232544391),(715,614090803816416128956676489358),(716,72846304045474638944657577),(722,15503990991),(723,128657491427352),(724,999917328803635350),(733,76473745663680668939722921),(761,1013430323420307610),(762,1022418831984132266),(763,1013428677307007121),(764,117659959230487),(770,12322933991431280402446),(773,1085491220153868441),(775,76171219038350535755956428),(788,1099002567986659442),(794,1072111387911702669827462397966),(795,71031291808897980798419078),(796,1040432681274704047),(804,130568453148416927244681254),(818,138555109056627),(819,8043645193034236928064),(831,1139540462862508213),(841,1523837),(842,571996610354788220889556443309),(843,12987052816778924843040),(859,14610379815411035881530),(861,1004423126850265222),(863,106115288506521),(872,128657491673142),(873,218254266155014),(874,164380478373928),(875,109413756493959),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,9335174031211086225629),(881,2810167),(882,111230325498569833262211089),(883,871584749912597875665628561425),(886,1121523314097250473),(887,26599578134321574636158998),(888,3416349),(889,1589801458478759958),(893,37783101318056363772248104),(895,3252579),(898,68010268698602847581364384),(899,2398292928205697630240),(901,3481903),(906,36574175471421784959868953),(907,2064499),(908,8670969634721743102099),(912,3547447),(913,13872496542762075086873),(914,136355885244595),(920,3547457),(921,1085487920612253835),(924,601709891971112877298493800648),(928,1013428127618662560),(931,3088719),(933,3481935),(934,3514703),(937,12617969311017995788313),(939,9298239982621621100591),(940,12618009843414642122777),(943,3514711),(945,71939572589096243238879400),(948,2398328957552807952398),(952,1117015867252736089),(957,195164521971718),(959,9187564047073396727953),(960,3449191),(961,3481959),(964,8523382168583667310797),(968,1139544862318485724),(970,65288783476248604570755208),(973,1080969473349263407),(974,1445717610041311280),(976,36574286124867380446691360),(981,614085964644618292200747696160),(983,3416445),(984,71939572782774669333356749),(985,8486344547653704138899),(986,1094495670428688586),(987,105563586428961),(989,8855301948225745174700),(992,8929224050653896237191),(993,8892330556458291216526),(997,119859653853248),(998,1121528812863299737),(1001,11142698173774585741350),(1002,117657945514073),(1004,1116992773347090489),(1008,15503966383),(1011,12987070831177165439005),(1014,12550643827),(1018,6899901992032109551670),(1020,5132066196407619980652129329676442),(1021,76473708761182573151494313),(1024,1139547611231699154),(1025,123155504037921),(1026,8781708621217057087630),(1027,1135030266030686301),(1042,12323339334091253866566),(1043,9187573052624927580329),(1046,85772108308513),(1049,67103500542403732950974599),(1058,9335137998015013798062),(1059,71939720181063231424790694),(1060,136902150955153),(1063,133605830647955),(1067,828762948696744074),(1070,8892330559207405863110),(1078,12013895848),(1079,4503237210804313755287719671758870),(1086,990912328974688403),(1088,8486470650642897944723),(1089,79171347423311),(1090,9150670557278186627245),(1097,1058466322848104590),(1099,1094477526070411414),(1101,16913350874),(1108,1085497268139065425),(1113,138554573144176),(1116,71937838586145565328941198),(1119,1094506113641406611),(1124,14832836817),(1126,968358042658816138),(1128,3383655),(1129,2941249),(1130,9150621011627119288416),(1131,69518842983037269615321177),(1132,8523413698176957669511),(1134,8670969627573977489550),(1137,136349643186265),(1139,3449209),(1142,34155991763778153507848224),(1143,614086269754220192650973413528),(1146,9335169527061702992077),(1147,119311441690777),(1148,3383599),(1152,1040428282691068039),(1154,8892371075658583056529),(1155,36573843430029008950460454),(1157,131951059804241),(1162,119311240405195),(1164,3023183),(1165,36574286156395326617550880),(1166,1058448728514674830),(1167,11142297321521979711530),(1168,828762948495417479),(1169,76473524293741835720483018),(1170,3023151),(1171,11806425149669892284448),(1172,72544146395566073649102998),(1173,1786042),(1174,129204092354606),(1176,15705260218),(1177,1094477525801844870),(1178,11437526296992653131814),(1180,9298023790046486437952),(1182,837771247731761298),(1184,1139543212648366288),(1185,1044962122311000233),(1186,1013430877135569050),(1187,75264524574524632911257745),(1188,1139547611231568050),(1189,106115288629401),(1191,3514721),(1192,2892097),(1193,1445708812874547232),(1195,9335137992517187469472),(1196,16913014941),(1197,16913219770),(1199,1013431426891784399),(1200,1139534415280070816),(1201,1040449725382910154),(1204,1139531116141191322),(1205,8781690611216795689130),(1206,1121528813870317752),(1207,1058466322579603590),(1208,1071955679106105486),(1209,34154552733070276633559054),(1210,123709286916303),(1211,3383607),(1212,1445722008624758840),(1214,19647073926779507122053142),(1216,3449175),(1217,3383639),(1218,3088727),(1219,8634076146574324023435),(1220,3547439),(1224,1040432131183337622),(1225,139103053766856),(1226,136345952133207),(1227,136354474958935),(1229,9187573042176412975271),(1230,8191345281055680200843),(1231,9150593972441799458873),(1232,106114953126063),(1235,1589797059895279630),(1236,842269349062525062),(1237,999917328266371207),(1238,8781708627814328426662),(1239,1062978718233223343),(1240,14899863727),(1241,986402131471908998),(1242,1139547611231699122),(1243,1094504467595583658),(1244,2398292928205429145614),(1245,824254950418882710),(1246,3383631),(1247,136349643120727),(1249,8892344075504718643412),(1250,1139547611231748312),(1251,131957099831405),(1252,1085494517078286505),(1254,70730351788226114403623059),(1255,1058470169796796589),(1256,76473229078273864857125019),(1258,15973671119),(1259,16912933043),(1260,13208413754460270542886),(1261,1094495120404332698),(1262,66196252509633430609363084),(1265,74962293218737005958398120),(1267,842274297670213779),(1268,72846562295392469431746720),(1269,3481969),(1270,133605831188693),(1271,76170628670473784838586524),(1272,130857655943341),(1273,128656686399566),(1274,1080987070167130256),(1276,11806208971939372072977),(1277,136355146842232),(1279,1116998273120780461),(1281,932325396946477190),(1282,113809252556943),(1284,71939277589826895831220359),(1285,65289669010057027776749704),(1286,1058470171944542347),(1287,98967926169768),(1288,101716906614955),(1289,8966131050149953347719),(1290,1058448728581857422),(1296,71939720181062681064751242),(1297,623989487837070846992120512666),(1299,5132066197314019215469570044534936),(1300,132505379938511),(1302,13208332681418425950255),(1304,1058466322848465038),(1307,76473745650164369345388712),(1309,1139543212648317098),(1310,131955220553809),(1311,71937986182618902122774670),(1313,869290946692645017),(1315,9335052420824927125704),(1316,8191340775256492564627),(1317,74962440810696296556298390),(1318,1445686270402904086),(1319,2398328961401299927062),(1320,8191345281055680061587),(1321,139104060407989),(1322,130853629173902),(1323,932341341543014542),(1325,102266796662930),(1326,932341891634372743),(1328,1085497268072161446),(1329,2064602),(1330,1085491220020134095),(1331,4564091869069705184797558127599756),(1335,16645005533),(1336,1049460773398061206),(1337,1013431426891849943),(1338,8191349782456284315798),(1339,8191349782456284356758),(1340,123709622509772),(1341,864793395117564060),(1342,968389382498336903),(1343,136904298930380),(1344,1116998273120706712),(1345,100617260720278),(1346,1139543212849496237),(1348,123709890977992),(1349,9187577558973267247304),(1350,1121515067424448672),(1351,1917121),(1352,1139544861915750605),(1353,106115020226720),(1354,16040878255),(1355,138555110105300),(1357,986391134678147211),(1359,132506252378321),(1360,1042418959786412277015595376678),(1361,1094477526070509718),(1362,1013431976446238880),(1363,74961702850856956909060248),(1364,1094477526070542490),(1366,1013431976714641568),(1367,139104060383445),(1368,8486186851289478258712),(1369,9187564045425672847533),(1371,9150512881256066572303),(1372,139100301885597),(1374,101716906573991),(1375,8966117539351138853014),(1377,16175128798),(1378,197366699720752),(1379,8670983144970466771151),(1380,12986944727638752886809),(1382,136905573990569),(1383,999917328870744214),(1384,36572404367797585294180384),(1385,73450729886136376067539078),(1386,113647623771502378138214455),(1387,62871780292669494613074056),(1388,1135043461982658740),(1389,999919527894032538),(1390,98416760938634),(1391,1094498968359362743),(1392,8302034753246612430993),(1393,1071983718934585510),(1399,1544788004408262688),(1400,29319698144468883111936022),(1407,29319698112943136233275424),(1409,67103352950441142543343768),(1410,594280740356715601728207913034),(1412,1071953480082833547),(1414,131951059410991),(1415,869295894494970001),(1418,100616656593031),(1419,55616491349509745386070151),(1420,8191345281055344517259),(1422,29319661219450040407744537),(1425,999917878962176135),(1426,8781650092566125297799),(1427,8781618568468245332103),(1429,1058470172212715693),(1431,69521425955105635693084872),(1433,569519823360496332880223518854),(1434,9335151511563212128460),(1436,8486331036855090659496),(1437,71032878404550149388493005),(1438,75264487744112722557165768),(1441,15680597215910960955439),(1444,76473745663672971553325268),(1446,15772401839),(1448,8781699616766715854990),(1452,1121530463808970968),(1455,8929066404873044705419),(1456,1080992019110232231),(1458,8302021239699354034383),(1459,15975961310911032246286),(1460,8892344075503443116185),(1463,74962293209729256948105416),(1464,73752592536779443454320793),(1465,1139544312226996437),(1468,207262304370720),(1469,4464580488581832179744),(1470,1058466323519627465),(1471,1139544312227045589),(1472,85771571175457),(1475,1085498367919128681),(1476,1139544861982859464),(1477,100949475365906288218857546),(1478,98417969029258),(1481,119861331779735),(1487,129205167022126),(1488,8302034752697057648785),(1489,1013431975707648145),(1491,299615645461891771489036132384),(1492,4888650045273050160963861810184224),(1496,8302021240799134081227),(1497,34156139369251542462447686),(1500,1982698),(1503,188570606698528),(1504,824242854582960266),(1505,8302034746649475285145),(1506,12953387165),(1507,15772401871),(1508,15772426447),(1509,12416549032),(1510,76473745650166570851860680),(1511,9335174027361318961352),(1513,1121529912375025817),(1514,34155991687204313848217632),(1518,3579082729848245190685),(1521,132503232192657),(1522,76473708765680674817704089),(1525,8892402627248079315142),(1527,1085498367919333575),(1528,1085498367919333552),(1529,2908499),(1530,76171477315286115515269330),(1531,15772475506),(1533,1139544311555875029),(1535,16040714286),(1536,1917146),(1537,123624987840968476690931730),(1540,1085496717980950733),(1541,8191322758108935299207),(1543,827043686533867342118183862342),(1544,7564079388915934544008),(1546,8670969634721742938251),(1548,8670960626972128403595),(1551,15101190190),(1554,544988887400325145),(1555,8929066404872709161106),(1556,76473450479736795956920521),(1557,1139543212648243401),(1558,118207768879242),(1560,1094495120471548039),(1564,12618036865563303231567),(1568,8929224050653896777929),(1569,968384434159108234),(1570,1094477526137757862),(1574,623997044324505297010300420268),(1575,121510733349021),(1576,918831641232777354),(1578,8191327264457543311495),(1579,9335137998013805895825),(1580,1071984816164249742),(1581,515044717463179285298995609736),(1582,16309305525),(1583,15772475614),(1584,1085496717980852429),(1585,136903762043084),(1587,1008925627905581208),(1588,71939646596776410427867342),(1589,136903761952921),(1590,16175161566),(1591,1121502421899804825),(1594,12416614577),(1595,136901614207129),(1598,8966117539901095518355),(1599,1139547610493149365),(1600,986391133134340230),(1602,1090000867967975594),(1603,76473487373224943644418235),(1608,16443654365),(1610,1121523865061089449),(1612,1917043),(1614,75263602025646816876478609),(1616,1139547611231748280),(1618,842273747646120104),(1619,8523238036351483216022),(1620,616564265157791339876579729574),(1621,1121529912375042229),(1622,9335174031209408135340),(1623,1094498968963309715),(1624,9335174031210750632136),(1625,9335174031209609765079),(1626,73450729886136926427529384),(1628,8191340771957957787802),(1629,1121529911972421813),(1631,5030631862748276263157399928823974),(1634,614087780911395617997314596928),(1636,8892389112049942503569),(1637,9335137998014544224463),(1641,76473708761182573084483798),(1642,128658297012326),(1644,1008927827197239452),(1645,14967070816),(1650,8966176086144348250251),(1651,8302034751047253360797),(1652,8966117539350199099539),(1653,1139543212648243404),(1654,1117015867454570701),(1655,1094477525197996179),(1656,106114214731921),(1657,569514986882342018429739950214),(1658,8191327264458147504329),(1659,12987052816778589241376),(1662,534854175943384603354314457224),(1663,1116998272919207993),(1664,134702590951592),(1666,16913350842),(1667,1121523315305160857),(1669,999917878961627271),(1670,96718529974000387191210001),(1671,8966104026902922125513),(1672,9335174031760506552529),(1673,1121496924475957398),(1676,136905573990581),(1680,106114953126033),(1684,116009685147786),(1688,64986847178257875573334160),(1692,1058448728716075162),(1695,1094503917571096746),(1698,85771571437601),(1699,12550733981),(1700,123709890822301),(1701,102816485294234),(1702,133605831155925),(1708,981904030141407378),(1709,69520872399639044158505094),(1710,8781546491630270398599),(1711,999920078253801619),(1712,8892344075504718184601),(1714,5030594721826793219665755435696280),(1716,67708074110159690749141139),(1717,60147306544628731920924694),(1719,1121514516997619865),(1720,85768417058849),(1721,73450914551754191149842636),(1722,1121529913046163637),(1723,1040428282691272873),(1726,76473081472792229632860314),(1727,15772377295),(1730,16175055055),(1731,9187491980683265974429),(1732,9298276039463033053394),(1736,124258908258418),(1738,14899863598),(1739,16040943662),(1740,4827785482278861670450123736801302),(1743,8265082710607321956496),(1744,8191340776356541169818),(1745,1135012671227527324),(1746,8966135548799832473746),(1747,1121530462198112440),(1748,1094498968963571890),(1749,73450582456316567458594962),(1750,8781708649256550097035),(1751,7084369463005371957271),(1752,1135039063399309484),(1753,8781690629910171271334),(1755,8781636581217151434894),(1762,616567892525618061064776859854),(1765,138554573168844),(1766,1071983720074961031),(1768,7121253956603625078937),(1769,106114617417881),(1770,1008928925030785177),(1772,8486511180284925698087),(1773,8302034751047320739985),(1774,1013431975439179921),(1775,68010268703105896915665053),(1776,1049465171377447046),(1777,1035947225669755014),(1782,133055739748507),(1783,79170139185167),(1784,113259361722383),(1785,123158188392481),(1788,13577312602188029493265),(1789,123158188490785),(1791,72543814246023676207759392),(1792,255035295166715121084143968278),(1793,8892402596457726746766),(1794,594280739987681627871027519520),(1795,134155586650226),(1796,824256600088977543),(1797,9298276039463032791218),(1798,1085464278964977830),(1800,1116998273120755879),(1803,1071958427885191337),(1805,995415378779332754),(1806,65289410570967669760229511),(1807,139104597278893),(1809,1139543212648112304),(1810,9335169526511208620205),(1811,9335124487216131694765),(1812,1139539913509036205),(1815,864793394580627612),(1818,1139543212648366256),(1820,70730351788228314701971594),(1824,71939351412814943110873241),(1825,16175194339),(1830,16175194158),(1831,123158188458017),(1832,8781708627814932406441),(1833,1121502421430042769),(1834,15973753047),(1835,614085967522769794793001386134),(1838,9187482952041386860713),(1839,67103352950441142543122578),(1840,139101174177937),(1844,96217066512527),(1845,76473745663680668939780263),(1846,1139547610761887858),(1848,1071953480082710663),(1849,1004399485672153223),(1853,132503232192687),(1854,11611234429),(1855,6899906536868456636566),(1856,1085496717980590253),(1859,8670969634721742692491),(1861,12987016787981905813536),(1862,15101305032),(1864,9335137971074227364009),(1867,120410953375858),(1869,1785971),(1872,1139543212648267957),(1875,1917114),(1879,134155586912370),(1881,16175055023),(1882,255041945181199821217651351566),(1883,108202698242195238399959087),(1885,71032878404550149320851595),(1886,101167351849095),(1889,106113677393936),(1892,72543851211627149206864016),(1894,14966972506),(1897,8302034752697594871968),(1900,932341339932188806),(1901,1139516818798157857),(1902,76171182144862937689718954),(1903,1099011915513651410),(1905,9298276030114096889970),(1906,100949106403997718168084494),(1907,981870491076845706),(1908,819740354534367366),(1909,8892389086209204658342),(1910,1013430877135913114),(1911,458071970269077539887304269856),(1912,62871780364736984255660168),(1914,72846562340433964538658987),(1920,15973703887),(1921,1013431426757615773),(1922,73450729886136926427553966),(1924,13872496542763753201720),(1925,102816485367922),(1928,1099011914909573335),(1929,1089987120515678387),(1930,8191345281055143190685),(1932,9150620988537844391975),(1933,134154512908402),(1934,8670969634171383144587),(1938,16242172111),(1940,9335065933273814474897),(1941,842274297670353043),(1942,1139534415682281617),(1943,1094477526137757831),(1944,6899911046515666509959),(1945,12987016787981637378080),(1947,9335110967619747274927),(1949,9335137998015013806255),(1954,136903225057464),(1955,7674777890850203615367),(1957,9187491977930661314694),(1958,76473708761184222754242733),(1959,11142342363015744405542),(1960,616566078620208645728298672294),(1961,16980074664),(1962,1085494515534741673),(1963,8855446081008154804368),(1966,1058466322915647559),(1968,65289410679054060817121415),(1970,589329282504815960585776996486),(1971,1139543212648169641),(1972,1917053),(1973,1094495120403939478),(1974,126457662332999),(1975,71939166783244619765596315),(1976,1523827),(1978,1094495120404390089),(1979,8670969634171181932686),(1982,16980123763),(1983,1139544311555645621),(1984,1058448728514699406),(1985,1441214007527989280),(1987,299615645461932311582263738393),(1989,1085498366912831664),(1990,279794095952431733781381193750),(1992,9150688561780017922200),(1996,1824026575072108616),(1997,1441218407722131481),(1998,747805852612901954708832616486),(1999,98967926202513),(2001,6863017558368784269427),(2003,833266548458487961),(2004,101717107900569),(2011,1121530463808970936),(2013,8302034751044568981649),(2017,1013429227197423769),(2018,9335137998015349260457),(2021,1013430877135978650),(2022,1139543212648267893),(2023,1013431976714248337),(2027,1121520017106231513),(2028,9187491980683265704093),(2030,9335174031210683621558),(2031,128657894359136),(2033,1139543212648169648),(2035,1121530462734917785),(2038,601710798849972047855851192454),(2044,7969822186296535220247),(2048,8302034753246813847705),(2054,11142189240628413808657),(2055,1441218405574565920),(2057,113643491624268673533354039),(2059,138554170064950),(2060,37783396393906147640672288),(2062,170978420654112),(2066,1139543212647948381),(2069,102816418168989),(2071,833266547921584281),(2073,108202661326189092844003375),(2075,72539128241588252415746080),(2078,100615582834826),(2080,34156139337725794375295008),(2082,134702188167317),(2084,279803768724178326555694850080),(2089,8781713157805120503947),(2091,56524071293056340049674378),(2092,139104933027954),(2095,65288783476248604570755222),(2097,62870046285209169762017416),(2101,14966014030),(2102,8376917447770257617167462351634511),(2104,2064618),(2105,102816619585650),(2107,126447528566823),(2109,1098993770350174322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573715 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13428e85fb0335 0x14c2f4808700fe 0x203c110861d0732 0x29da09bca0d0af2) (w 0x224c1f38ebb09de 0x18745068579026e 0x7401f80930182 0x9c04583990a96)) (q (w 0x462013c01d1256 0x2b8c1f0408b9afe 0x3f7c278862106a6 0x152c04989930a3a) (w 0x7402689fb1a0a 0x5c01389b3054e 0x2ee4016826f0232 0xb4137800b0116))) (q (q (w 0x5e00b808b1772 0x76002808719e5 0x9e2a18ddd1da5 0x34e2045c0291e59) (w 0x20cc00540939b46 0x362459140c19abe 0x37340d285968233 0x5760808a78826f)) (q (w 0x3cca0cdc40f034d 0x3b720f6c92712a2 0x3f0c2b6422d939e 0x12c36742838ade) (w 0xb3e67a8b2e854f 0xb6650a82ff1341 0x229219ac9191bf1 0xd4e41b87e508aa)))) (q (q (q (w 0x8b21cdc16f08c5 0x1f9a116c1db0c3e 0x150c00043a5893e 0x8ac4d383fc8783) (w 0x15b45708a7e879f 0x2da45448d6087a3 0x14a478a43e18a86 0xff630c8e0287cf)) (q (w 0x101e010801b1239 0x1d4a207c2c10539 0x5dc141443b894e 0xb5c15644558a8e) (w 0x3d542d78ef488c7 0x119611c86cd0b32 0x121e0d081a309e1 0x2a0224cc1771785))) (q (q (w 0xfc0f2800b01de 0xcd619a8604898f 0x2a2226cc61b1fd9 0x14cc2b644df9eea) (w 0x1a34194863289d7 0x137e26f80188653 0x17ec6158aaf09b5 0x15e46048d7289df)) (q (w 0x846108881e8a23 0xf2a291cda9103d 0x1b9c45243cb8e9e 0xa4367452f8fa2) (w 0x208438a88188a9b 0x156e3eb880b103a 0x227445085a306a5 0x2bc21a9c8a51bb2))))) (q (q (q (q (w 0x1eaa2aec34d07f2 0x206440e881707c6 0x31c0658fca8ac7 0xb428e828504e6) (w 0xd5c4ab40cb9262 0x9ce28e80290816 0xd5e650810b1001 0x207a205c51d1f95)) (q (w 0x252440f45659c16 0x160e2a48c6c8aff 0x25c2284c3fb0a11 0x76c6a5861f1f02) (w 0xb44998bb88b17 0x207a2c6c009000e 0x42440f459199de 0x22c0138a628213))) (q (q (w 0x37ec0aa87b702a2 0x104c1838a62804f 0x13243db81510116 0x9e0aa8dfb004e) (w 0xc1e04583e114c5 0x41c2228c02908a1 0x75a264c04d061a 0x19b45a4817d1a9a)) (q (w 0x31a22c9c04b1136 0x5f40eb82f30b66 0x165e02586cd0cda 0x166e3f486a50fe1) (w 0x164c2a5859720e1 0x11d22cbc04d073e 0x203c2ce8349177e 0x17e41738e4f036a)))) (q (q (q (w 0x150c40986cd0002 0x167e34e82b5092a 0x664376827b147d 0x41c4182859f1ea6) (w 0xe7c02586cd0d3a 0x165c329804d04da 0x63213dc54b005a 0x9ec2d984c98992)) (q (w 0x132213dc04d073e 0x1341cf827b159a 0x9ee01685970ca6 0x169c2ce80e91ad5) (w 0xb9424a82b5036a 0x3d4c01d83570b66 0x195c13d86d11136 0x204c12d86cd0b2e))) (q (q (w 0x12c016804d04da 0x289c0dc8e4084db 0xcbc15a821d1942 0x11c3b08731065a) (w 0xbd424a880f004e 0x109c0eb82f3061e 0xc14336880102fa 0x150c02588130d9a)) (q (w 0x15ec2c990710a96 0xb4026839f04da 0x6e60fd8df282fb 0x31ba136c8491005) (w 0x2142a7427b8476 0x1b344b542f38002 0x13264e3882286af 0x164e5fa86771dbd)))))) (q (q (q (q (q (w 0xfc22cbc2331dd5 0x26dc40f43f185a6 0x3762bc80dc8b3f 0x207a2d3c3130e2d) (w 0x19c440f426584ca 0x16b633a881e8b57 0x1a022bcc579103d 0x24cc40f45b18c8e)) (q (w 0x16e6329881e8b6b 0x207a2e2c657103d 0x191c22345cb8ca2 0x10ce219881e888f) (w 0x111221bc437103d 0x191c22444458c8e 0x1106220881e8893 0x207a2e8c655103d))) (q (q (w 0x9c440f45d38cde 0x9be137881e84e3 0x207a2edc99b103d 0x191c2be45df93b6) (w 0x179e56f881e8afb 0x207a2f5caa3103d 0x2fec40f45ed96fe 0x17f64f6881e8be3)) (q (w 0x207a2ffcb73103d 0x248c40f46059966 0x18463238c868c0f 0x207a313c6471881) (w 0x32d440f462b9956 0x18f6674881e8c5f 0x207a1a7c647069d 0x343c40f46439a9a)))) (q (q (q (w 0x194663e881e8c9b 0x207a329cdab103d 0x191c5af46559aea 0x19663238c908caf) (w 0x207a32dc6471bd9 0x30c440f465d936a 0x1986788881e8cbf 0x207a335cf05103d)) (q (w 0x311440f466d9e5e 0x19c6650881e8cdf 0x207a339ccbb103d 0x32c440f46759b4a) (w 0x19e67ba881e8cef 0x207a33dcf6b103d 0x191c642467d9efe 0x1a0e3238be48d03))) (q (q (w 0x207a342cfdd103d 0x209c40f46879a7e 0x1a2e3238f248d13 0x207a13fc27f103d) (w 0x317440f42f185e2 0x1ac63238a4a8d33 0x207a361cedf103d 0x289c40f46d18e72)) (q (w 0x1b9e735881e8dc3 0x207a374cad3103d 0x14d440f46eb995e 0x1bd632388f48a6b) (w 0x207a37bc6470f81 0x6440f46f9909e 0x1bf63da881e8033 0x207a387caa1103d))))) (q (q (q (q (w 0x2aa440f45bb8b76 0x1cd65a4881e8e37 0x207a39bc801103d 0x1b7c40f4739938a) (w 0x12c632384b08dbf 0x207a16dc2db103d 0x58440f41a98352 0x1cee44b881e82c3)) (q (w 0x207a39ec647184d 0xec440f473f917e 0x96012881e8763 0x207a033c64700cd) (w 0x32b440f44b38966 0xc86190881e8e87 0x207a295c52b103d 0xec40f40b7816e))) (q (q (w 0x12e025881e8077 0x207a208c411103d 0x9dc40f415982b2 0x13e027881e84ef) (w 0x207a1f9c3f3103d 0xa9c40f42038406 0xeae1d5881e854f 0x207a20cc419103d)) (q (w 0x75c40f474f9426 0xa96152881e83af 0x207a3a8cce5103d 0x108440f4753957e) (w 0x191e3238f128843 0x207a08cc119103d 0x145440f40ab8156 0xa8e151881e8a2b)))) (q (q (q (w 0x207a242c485103d 0x11bc40f44d989b2 0x137e26f881e88df 0x207a288c511103d) (w 0x7e440f475597a6 0x5f60be881e83f3 0x207a2c9c593103d 0xc447e740dd81ba)) (q (w 0x1d6e228856c8623 0x38e23b2cec9088d 0x1cf4152476b9d2e 0x242c318476f83b6) (w 0x28da3bac81d102e 0xfdc57f47778312 0x1e2e0dd8bca8efb 0x3eea3c9c28b05d1))) (q (q (w 0x1c1412a479982de 0x10143a0470582e2 0x5c43828d490a62 0x1c166ef875a880b) (w 0x151c0b8855f1b0d 0x157e28f801882e3 0x3c52267c4cf1a91 0x15e411647a38722)) (q (w 0x1eb630b89d48f4b 0x182472181f517e1 0x89c75a47b59326 0x21ec3e88ab707f2) (w 0x2f47fc829e8f7f 0x1d6400887ef04b6 0x1e1c3c287210ebe 0x16841bf83831d6e))))))) (q (q (q (q (q (q (w 0x21a43df841b0c8a 0x21ec1a6829705d2 0x2f418289fa817b 0x229441588af1e32) (w 0xa5c40981870316 0x185430c86171c46 0xf1a05ec60917e2 0x161c2e785a11152)) (q (w 0x1c743a587832066 0xd34008825b0532 0x227c4388dd9113a 0x154a174c297133e) (w 0x16844a7864507da 0xafc49a89070e3e 0xe0c18681e28707 0x388c283801104b6))) (q (q (w 0x18644048193093e 0xd344c9860917e2 0xe0e18689f283c7 0xe0c0f1830d19a9) (w 0x2f418b880905d2 0x388c30b86190c2a 0x17fc40981f517e2 0x264c28e85290c12)) (q (w 0x2f45378660817b 0x1be427f40bd8f6a 0x4440941e38cea 0x390c0f187251d2e) (w 0x387c7a686cd0c26 0x2f40fa8297061a 0x2f430a8400817b 0x344432240bd83ea)))) (q (q (q (w 0x14940fa8bcf0b6e 0x182405e84b320b2 0x78e186804c817b 0x15f471288451931) (w 0x2f605e81e3061a 0x2f605e86150715 0x3a6a174c5490911 0xc5c0134383817a)) (q (w 0x2fbc5f5438b863a 0xafc5bc868c8803 0x1f2c71a85a1057f 0xe2c05e83a11262) (w 0xe860fa82ef062e 0x106e05e86131801 0x21540fa8b87057d 0x106c1c58609061a))) (q (q (w 0xc34421438b8742 0x78c1d083170716 0x7bc2cf89308717 0x17f47218f4d061a) (w 0x61c20b83b70a72 0x1b2c0fa831d19b2 0xe2c33180bd0c12 0x12ca05ec1e30706)) (q (w 0x184c54241ef8dbe 0x17b454f830d0196 0xa5c1c180bd0c12 0x2860508df2817b) (w 0x380a134c2691e35 0x2ba1c1c00105e6 0x492122c24500d2 0x621c5c94b0056))))) (q (q (q (q (w 0x10a1d0c04b178e 0xdcc6d944178a52 0x14cc20b8e4e86e7 0x10a20dc155082f) (w 0x205a20dc41b0a3a 0x105c20d8489905a 0x112c28e8e9a882f 0x105c0148f288837)) (q (w 0x3df46fd44178836 0x102c0f8441b882e 0x37c05f8d9083e3 0x2fe2348295208a) (w 0x3e0c11481ab0e59 0x41b42278c388357 0x19ea14ac98307ee 0x194c29186f90186))) (q (q (w 0x17fc200834688d3 0x10062bc8c090bf6 0x8cc4b68d0116b1 0x7a40e642338472) (w 0x14961f6862c8967 0x2e8229cc5071d15 0x12640a945b78a86 0x280c6f945cf8f6e)) (q (w 0x18264c286908bfb 0x186603f8403050d 0x18b62a5851f0505 0x191620681750ae5) (w 0xa1c276838d2001 0x326421b46538a96 0x28c432989750ceb 0x41400d80230122)))) (q (q (q (w 0x11ca329c017018a 0x1b2346c49f15de 0x1b236fc34508b2 0x1b62a58501071a) (w 0xc0c1b3893d0ac9 0xa1c1bd8379024a 0x13b462785290a4e 0x1b636f844500da)) (q (w 0x296c18c8a8d1dc5 0x43c222830304a6 0x43606280d9021a 0x4c4129ca5b0059) (w 0x112c050810d00da 0x5400280911be6 0x15ec30b86250ca6 0x41400d80231462))) (q (q (w 0x5c7808621018a 0x19d4201406d82a2 0x4941c587ba821b 0xe2e22b845d06cf) (w 0xb43928b3520e1 0xe2c1a3836709a6 0x414048801502a2 0x6fc0194445818a)) (q (w 0x35c0878565831a 0x7dc1c58347088a 0x2b4276838d18a2 0x1b40868287014e) (w 0x54002809102a2 0x41400d80231462 0x3c043128617018a 0x35c2b2406d802e)))))) (q (q (q (q (q (w 0xe3462881f7068e 0x100c14380a7015a 0x8c002845d021e 0xd9a1c5c01b002a) (w 0x7de05380ad03ee 0xc0c43586a50a1d 0xb43928a5b166a 0x11cc3b08731065e)) (q (w 0x314410e849518d6 0x2b40fb84ed071a 0xe2c0868287014e 0x244409842701c2) (w 0x8c5188015000a 0x189406281050036 0x1b400b8f010c2e 0x17040c38da280db))) (q (q (w 0xd1c59a869f0066 0x326401684370ba2 0x28c414384ed071a 0x59c08686210c2e) (w 0x1b40b981150226 0x6c0118a310122 0x5c78080c5020a 0x1c2c10287748067)) (q (w 0x96c14f871d13d6 0x20645868193005a 0x2024019880b1036 0x3c0431286210c2e) (w 0x8c0708a310ca6 0x5c06281050036 0x187459a889a8067 0x151c4fa406d868a)))) (q (q (q (w 0xdba086c28707d6 0x2e2454585ef0666 0x2074407853b14c6 0x151c22a81a707da) (w 0x4341d182110686 0x356470d845b00da 0x110c1a2801b0122 0xcc2248021000a)) (q (w 0x5c06281050046 0x9fc05085628227 0x16fc10e85e305e2 0x2a2c738820d080e) (w 0x44c21281a70002 0x1b408683a30422 0x8400280911026 0x5c082801b0046))) (q (q (w 0xd0c2248e1b1ab2 0xcc221845b068a 0x1a34410410d818a 0x4562bd86988227) (w 0x8e431d8a0f0b3a 0xa1c0008e73041a 0x8400283a30f86 0x7de30b801b0046)) (q (w 0x29940fb879114c5 0x5c0828091021a 0xd142248e1b1ab2 0x314019844308b6) (w 0x185c1c1819a821b 0x2d0c404419b8042 0x11cc20383050eba 0x208424f85a31256))))) (q (q (q (q (w 0x2054353882303ae 0x38440c881d102e 0xe8c01180210422 0x109c0d383eb07da) (w 0x6c01180051026 0x66c22183450892 0x4346ac8e1b0c8a 0x31408280910066)) (q (w 0xa1412b41a7802e 0x44c0a7802683ef 0xa1c1f6809f0146 0x1d5411d81f70bc6) (w 0x205c32280011f3e 0x167408a84070276 0x8347cf87550b8e 0x69c0008e730b02))) (q (q (w 0x434322819b00da 0x11241a1845d08b6 0xcc6ac8e1b0886 0x1401080230036) (w 0x38408288130122 0x8600b80c5084e 0x326474b40338906 0xcc60080330042)) (q (w 0x15c422c89748043 0x2cf2019c17708aa 0x3145c984430686 0x2462768e1a80db) (w 0x22c44358e010fe1 0x3e3443140a39082 0x405c352859b04b6 0x28a086c02d1166)))) (q (q (q (w 0x3c6a089c10d0eae 0xfc18c8a5b152e 0x1314096812f1d36 0xc644ad41158972) (w 0x1940b4830313ba 0x11f4087811511ee 0xfc00280fd020a 0x43e0de833a80cb)) (q (w 0x43a08ac2131011 0x1407e811702d2 0x111c00c410f807e 0x43e0878bc4822f) (w 0x5a408786bf0249 0x19401f800501fa 0x43e2a2800080cb 0x43c0168e8712b5))) (q (q (w 0x41452183030632 0x296c00280fd02d2 0x52c5e2803f0606 0xc540c6406580ca) (w 0x19603288cc81fb 0x26c2074c0e9081d 0x1634753410f8a96 0x3a8473d8fe2825b)) (q (w 0x208c1f6890b0a0e 0x127c1d285590aaa 0x10e0218a628277 0x4a0a5c3891699) (w 0x5a60c582cb1e62 0x66e256802106b9 0x3bd44a141a798c6 0x6f630a85af1aee)))))))) (q (q (q (q (q (q (q (w 0x168429b8fcd057d 0x7de2fd863f1c46 0x8162bc8c610831 0x1932106c4bd0335) (w 0x3a5c1cb8a4716fa 0x389c107818c8423 0x188c3d281db0cfa 0x14845e6420f8af2)) (q (w 0x81610285108427 0xc9213fc2390431 0x23244b142bf8252 0x320431b42cb8336) (w 0x246a0d0c1a1055e 0xfdc2d182670c96 0x5a60b4824c84cf 0x7443b181fd0b3d))) (q (q (w 0x61c1758001045e 0x9fa0fec03f0a86 0x1902126c6230332 0x15141cd427f882a) (w 0xc56025854e85d7 0xa3a1aec02914c5 0x19fc0c643678262 0x52c23283471326)) (q (w 0x17ec37a8ac314c2 0x68c00b8e9b0b2e 0x3f147a9414b9932 0x77c0ea905686df) (w 0xe2e30e8a088707 0x12421d2c4ed14e9 0x1ac46318bcf1886 0x175443e83090d96)))) (q (q (q (w 0x1c5c1c486cf074a 0x326474d83911ee2 0x91c2d3818c874b 0x37c462d80a902fe) (w 0x15f21f5c06f00e2 0x247400581b1034a 0x103e1c486ce834b 0x10961a38431148d)) (q (w 0xe1453c830d07d5 0x29c44d58359005e 0x18442128df10b52 0x29240d288090716) (w 0xe941f38c9900e2 0x3a6c1c487171ee2 0x3dc41d28a490016 0x1202017c3891d36))) (q (q (w 0x178417e41a591c6 0x2c0998a490186 0x326474d8f71081e 0x1f4a1c5c02f0712) (w 0x207440c8193060a 0xfb42ab87731312 0x147420d881707d6 0x17841f385010a0e)) (q (w 0x1c39e81c903aa 0x202440580f5002a 0x1c40118a31080e 0x184c017838b01f6) (w 0xe2474d86110c36 0x397a1d2c7171932 0x147432d83eb1192 0x1a840d243e78262))))) (q (q (q (q (w 0x2941bd83790f76 0x205c1f5817f083e 0x203c0378df100e2 0x10c4209406f82aa) (w 0x1bc25a82e90ad6 0x4c418683e7060a 0x184c30d8611074a 0x3ec00387170712)) (q (w 0x20246f880f5002a 0xe2c0118a31080e 0x1c474d8c99005e 0x56357880d081e) (w 0x77c60a86c90d01 0x3a6c00a839d1ee2 0x5638b83891932 0x393c0aa839b0b09))) (q (q (w 0xbe0c382488047 0x26b2037c6cd1ca1 0xc0c026417f8d9a 0xb8419d824702a6) (w 0x161440741a582a2 0x6942288e4e848f 0xbcc2fe808c834b 0x458482191ce6)) (q (w 0x48c05c84510d9a 0x1a840e281bf024a 0x61c0258a8d0bb6 0x2e60d282e502a2) (w 0xd404284030159 0x54418a8147046e 0x2e426584d10002 0xed47784035834a)))) (q (q (q (w 0x2142018b3318d6 0xc8a05cc4d30996 0x51e0c381891ba6 0xfb40a38569102d) (w 0x2e4626838f1666 0x6dc0cb84d318d6 0x8647c086a10ce2 0xd40c386cd18b2)) (q (w 0x5f4344831505ca 0xafc15240b98002 0x205c4858568828f 0x12c1798043006a) (w 0xc5405c83d702be 0x10c18f41a58002 0x1cd42ec86cb0a6e 0x132c269821502fe))) (q (q (w 0x69401d90590dce 0x1b3405c83d702be 0x12c17281870312 0x40be8689062a) (w 0x22404381468173 0x8d42dd804d1f02 0x5f434480b90472 0x61c0c48001062a)) (q (w 0xac42fc408788a2 0x32a42ce40b981c2 0x16cc36682d5033a 0x1b840858670828f) (w 0x15841e9854e8217 0xdcc26b845f179a 0xec63386cd0b3a 0x42c0da81c320b2)))))) (q (q (q (q (q (w 0x42e025808706ba 0x57e02586430e69 0xec0af810b0af5 0x199c3798ac88217) (w 0x217c3ee8daf105e 0xa6402f8ab0833b 0x696196872712ee 0x69441b87f50aa9)) (q (w 0x674196872f129e 0x204c404804d061e 0x1b3415a82d51c2e 0x12540218035102a) (w 0x21c1ae8c670832 0x42c55785d90096 0x115c2bf825b02be 0x17c127419d8076))) (q (q (w 0x61c0c481ab0fd6 0x41cc409880f0b42 0x17bc0218035009a 0x2024338857f04b6) (w 0x1b340ce86e7042a 0x319c67584190b76 0x1764025808706ba 0x115c085815f155e)) (q (w 0x96c2bf405f8076 0x25dc239829b084e 0x12c40985f91306 0x203c49387271016) (w 0x1bc026415f903a 0xad416a815f1012 0x17c26b837f0ce2 0x1254633810b19d6)))) (q (q (q (w 0x21c01a804b0076 0xd6531804306ba 0x1bc0ed85db1ea1 0x34a021c1870d9a) (w 0x273c0c68f8107b6 0x17e34c86cd0362 0x21e74b815d0641 0x4d402c8a471a09)) (q (w 0x124c06383630016 0xb474b867b159e 0x12e5fb804b1802 0x28ea02cc3651d41) (w 0x16b436140c783be 0x7d401740d38b26 0x1544000817d0d9a 0x134021818c8217))) (q (q (w 0x43aa810b02fa 0x1572021c4950aa2 0x1ee45fb88190852 0x127c7b88ea7101a) (w 0x208466d85430896 0x336c44185491026 0x632085c4e120d6 0x25b411982dd1566)) (q (w 0x42e026810a82bb 0x9ea0afc4a10ab1 0x1640e0419d82e6 0x6960788a7480b3) (w 0xa0a074c19301d1 0x1cfc36741b5899e 0x5ac0da87048383 0x6d62a384dc82d7))))) (q (q (q (q (w 0x174c20989750845 0x3f9c2b88aa51e8a 0x70e0bb84d105c6 0x1c6a0e2c0f10919) (w 0xa4556421586ce 0x8ce2a58f768053 0x2012124c5490ea5 0x150c188424f8c3e)) (q (w 0xa0e2a2840484f7 0x292208bc1171c35 0x62411e42b18a92 0xbe30f802e847b) (w 0x108209bc623026d 0x15243b542bf8a92 0x96630f825885c3 0x2082171c89320e1))) (q (q (w 0x204c0cfc333033e 0xba67c1880e85cb 0x1404179c51d20e1 0xc4644983990a96) (w 0x841a885a9050d 0x152c280850508b2 0xd4c251886e8647 0x1ce467e83518bf2)) (q (w 0x378c6f0837706bb 0x1404294850508b2 0xd721b1c0671026 0xa1c1bc837d06f6) (w 0xc8c409806706c6 0x116429489930302 0x141428086210042 0x142a582e31b6e)))) (q (q (q (w 0x202400b83990012 0xb8e1888df3021e 0xe6417186171b6d 0xc464498c9885c7) (w 0xc8e6f188c9050d 0xa1c54583750d35 0x155c34b83ed0a5e 0x11c434d899486bb)) (q (w 0xd9640983491bc2 0x20743dc86e51031 0xa1c65c837b0d36 0x1db44c189eb06ca) (w 0x442e8835d0ece 0x3a5c4098323102e 0x43c40480050622 0x141c21386171126))) (q (q (w 0x14146db86210a02 0x3412008c3990a96 0x4422585290606 0x152c28082e31126) (w 0x152c28082f30732 0x1402008c8930732 0x288a171c3990a96 0x140419185f715ae)) (q (w 0xda41bb83410806 0x36dc31085df000a 0x152c28284370c32 0xbce1cc80110622) (w 0x17e410e810d0145 0x1840b681670152 0x17e4089406182a2 0x1842a08ddd1bb6))))))) (q (q (q (q (q (q (w 0x1ccc40482f302a2 0xc8c00b810f1126 0xddc1a084030a02 0x18842ef800506d2) (w 0x141421b86191b6e 0xe6400883110a96 0xb940b9835080c3 0xda4409850706c6)) (q (w 0x28e280851d0bbe 0x28c0a88cfd0911 0x18428e85290e72 0x18641b48de106ee) (w 0x188401084370646 0x177c6db85050a02 0x152c00887330622 0x5c1cc8009000a))) (q (q (w 0x2562008c10f1012 0x142fe80618632 0x4403f844b0012 0x5c422e8d648147) (w 0x91c27e814f04aa 0xe642a5862d0a3e 0x544008804900fe 0x146c24c40498146)) (q (w 0x1edc0a9845512be 0x1fc2a580a30092 0x146c2e740498022 0x2a62a5851f12be) (w 0x2a427e8b650add 0x152c0a880490146 0x126008807f0732 0x14744af810320e1)))) (q (q (q (w 0x372c2f440a385c6 0x147428d805320e2 0xe6400880a307be 0x2f2430740a985c6) (w 0x28c1ef83750152 0x147428d895f1512 0x3262051c01105c6 0x1404165857d141a)) (q (w 0x2a62a583990bbe 0x17e4251886f102d 0x378c1bb873919fa 0x28c0248d7d1bc2) (w 0x5c00281051026 0x1164054800900ce 0x140429489930a0a 0xf3a086c54b0732))) (q (q (w 0x20743dc88190326 0x6a440b81139016 0xc140c0810d10ba 0x1c408788090a52) (w 0x28c024801100fe 0x2a40048067002e 0x141428084590a0e 0x41c475383990a96)) (q (w 0x1e143af8364821b 0x64c42e83490b12 0x202c40b88190226 0x172c1de82071012) (w 0x28342f486870aea 0x141c22c810d0c3a 0x14142808067084e 0x14c02480a30152))))) (q (q (q (q (w 0x152c008807100fe 0x5c1cc8009000a 0x14841104009821e 0x3aec2be81c70dfa) (w 0x152c30e8a0d0bd2 0x4d402880570732 0x2409a8ea70012 0x2409a8f708023)) (q (w 0x1243438ea68093 0x24008813500ae 0x1c6400540098732 0x2a6a008c0090a96) (w 0x24844f3800b007a 0x5f201ec3c105ae 0x1f343b140499932 0x1b3411681db047e))) (q (q (w 0x14e74b84fe80a3 0x304202bc27708d1 0x150c74d40678056 0x28e04083fc80ff) (w 0x3a82054c3cd1021 0xec494410d8a3a 0x114008410f8e72 0x44e154800a8023)) (q (w 0x6f20a7c23f1c69 0x77482941678472 0x5c64bc833082db 0x25a0d4c6cd0efd) (w 0x25620dec0f50056 0xbac40b882d1db6 0x29e47468ae0838f 0x3a32116c3890976)))) (q (q (q (w 0xe24116856d1bb6 0x5440e38489045b 0x147c3138740838f 0xe242af8d490a62) (w 0x200c0a9828302a2 0x3443684255838e 0xb2e38b907114c6 0x1c5c35386fd1029)) (q (w 0x29e41d783191046 0x200c12a856d0ade 0x5441c481c702a6 0x1d94032848e82a7) (w 0x157c1b8837d01aa 0x15c4141860b1a92 0xe2425f856d0a3e 0x15b420b871680cb))) (q (q (w 0x54c0328389097e 0xf544ea406582a2 0x15c42b684df0066 0x194019c389097e) (w 0x544116815102a6 0x35607a8b1680cb 0x54e0a982df0725 0x54c0a882410675)) (q (w 0x544587818c838f 0x8940a9c153038e 0x38720a9c15305fe 0x1a4a0e3c4c301ea) (w 0x1940a9844b0606 0x208c18c844a844b 0x1960328153044a 0x29605683bb0149)))))) (q (q (q (q (q (w 0x12fc056c2eb048d 0x54e03280270cbe 0x393c6f9806711ed 0x1940a886fd02a6) (w 0x393a033c2a30cbe 0x19c7818c4f0986 0x19e03280270cbe 0x393c6fd89ab189d)) (q (w 0x15c20a9c0650712 0x5441c4815314e6 0x5441c4856e82a7 0xc3c838422582a6) (w 0x1946fd83890f46 0x54c03388f71ee2 0x19e03282251c9e 0x282a0a9cc75015d))) (q (q (w 0x1a41a3818d06b2 0x342c053406980d6 0x48c06c8069045b 0xac03381bd023a) (w 0x393c6fd8df301ea 0x1940a88389044a 0xe24015822c80cf 0x15c46f9422582a2)) (q (w 0x1940a88389044a 0x8b62b88e4e844b 0x1940a88389044a 0x5441c4822c844b) (w 0x5240e3422d80ca 0x1a20a4c5731a92 0x6f4091811d01b2 0x3d40a48df30056)))) (q (q (q (w 0x1940a88225045a 0x1a42b88dfa80d3 0x1a603281510712 0x35c29e879301a9) (w 0x3d4122824b031a 0x54401580af098a 0x37cc6fd88f700d6 0x3560328069097e)) (q (w 0x2bc12881531d79 0x1ac0a880a70102 0x1c2206bcdf31bf6 0x64c40782090e1e) (w 0x20620a4c0710b46 0x35c40581490096 0xe2437b80d5103a 0x131441080f500ce))) (q (q (w 0x20440480af043a 0x1ac0a8802b014e 0x1946f98dfb11ee 0x552033c069097e) (w 0x1ae7278069815a 0x339a033c06500ce 0x91c6f987b7097e 0xdf403281510712)) (q (w 0xbac0aa40a780ce 0x194053802b1c9e 0x1a60328068814f 0x2b610c8a110435) (w 0x147c6a481170915 0xe2406c89750ada 0x3d408e8067000e 0x29c0a88069097e))))) (q (q (q (q (w 0x2bc233856c815f 0x3d425f8097023a 0x1c0a8838900d2 0x31d40914069814e) (w 0x26ac1a380a5037a 0x3d408e80d91a16 0xe246fd8e4f014e 0x1a40a880651be6)) (q (w 0x296c7b88f1a812f 0x7d43c580070dae 0x54400f847b014a 0x393c04b88f7014e) (w 0x7e03280691be6 0x1940348c0b1c9d 0x3a5c4ad40a58712 0x7c05286cb1ee2))) (q (q (w 0x25c47b83b91192 0x1a403280671c9e 0x16c437e892a803f 0x1314464801f0526) (w 0x393c04b84b9122a 0x7e032806700d2 0x37ec00f8f15051d 0x25c25c89151192)) (q (w 0x19403380691c9e 0x7c4411401f8712 0x37ec1c4843d0256 0x189c6a4406780ca) (w 0x29e4382856d0032 0x13140eb40698712 0x2961c48492812f 0x1aa053c065101d)))) (q (q (q (w 0x39a4404406b80ca 0x3560788108815f 0x202206bcf9f1011 0x147c19040d9847e) (w 0x9c275895b1a0a 0x12fc03281510712 0x564005406b80d6 0x1aa435980671036)) (q (w 0x9c035880d1256 0x19e00f80651ee2 0xdc33c805520c5 0x2b6c0d28c4f0016) (w 0x4c474b80530bbe 0x393c00f81510712 0x19c0328df31bf6 0x19c0328dfb051e))) (q (q (w 0x19c0328dfb0fda 0x1edc6ee8e8c803f 0x29c01184bf0ada 0x7c0a8838900ca) (w 0x14c1ff806880a7 0x8c25f8571154a 0x19c03281510712 0x39b200fc0a7003e)) (q (w 0x6fc2ce40238c02 0x7ac74540538366 0xfb44a7815e80ab 0x19e35e872280cb) (w 0x204a034c1850ab1 0x16ac68c406b8712 0x3c61c487d4814f 0x205a084c3890a9d))))))))) (q (q (q (q (q (q (q (q (w 0x295440440f181e2 0x4763768808822f 0x3c2091c2931a31 0x2e3454140f188a2) (w 0x1bbc32582008293 0x54e16280f10712 0x20220acc4e91042 0x1bc1b78185a06e)) (q (w 0x329c14582ed059a 0x203c270906b01e2 0x28ea0d2c30d007e 0x20740638f3b0292) (w 0x6942be881904ce 0x203440b906b1042 0x1abc411815901c2 0x3c40358c990d46))) (q (q (w 0x203a063ce9b09c2 0x20847b8830502a6 0x204c2fc86a31046 0x2032063c389018e) (w 0x1a8c3578823060a 0x31e0638e4f0293 0x1cba0a9c3ed1751 0x17ec8078ba900ca)) (q (w 0x5c18a40658d9a 0xd240294159818e 0x6ce2148af0834b 0x57c3b987311f35) (w 0x57e2fd8ba907da 0x30920dec2c50d9a 0x20720dfc2c52032 0x2fdc40c8f8702be)))) (q (q (q (w 0xb140df88231022 0x3c4407854b0d9a 0x20840ac803f018e 0x41cc753415980d6) (w 0x205c0638159005a 0x36620acc03f1c9e 0x15e402c415f8af2 0x57e366815e80b3)) (q (w 0x20240428f9f1429 0xd240af855b08da 0x2c40de87590612 0x20840df880b1046) (w 0x31c07883150bf2 0x24ac17783891026 0x293a042c1590fb2 0x17e4405802d04b6))) (q (q (w 0x2140ac87d90712 0x57e0ac880a810b 0x24ac407830514c5 0xc144114085810a) (w 0x2160428816837b 0x2fdc7b68a3d15e1 0x20840df882300ca 0x204c06380f10fb2)) (q (w 0xe2404285f90a96 0x1ee2032c15f02b2 0x15741f68a3d18ae 0x3db4407881915e2) (w 0x152c270906b17ee 0x204c07880650442 0x31c1c480850bf2 0x10aa032cea702b2))))) (q (q (q (q (w 0x19c2aa41bf9f3e 0x260c05887670f3e 0x20845fb8f6d0eb2 0x152c40980c701e2) (w 0x1941778389010a 0x4074407406782be 0x41c412d83050536 0x19c41082c1005a)) (q (w 0xe242fc806502be 0x393a032c81702b2 0x1940ab87f300c2 0x32fa032c451102e) (w 0x52c0d181db0bea 0x36b2033c30d0712 0x9ac2be82b912de 0x2e41568ca71e62))) (q (q (w 0xe242fc80e10d9a 0x19603287d6810b 0x31fc633837f009d 0x1941c4818d0c56) (w 0xa2c6d3404f8a86 0x29c339845709ae 0x150c03283890b56 0x2e60268064814f)) (q (w 0x2e605c83090e2d 0x31e35181e31045 0xd2408e415780ca 0x28f440e8b1d03da) (w 0xaf43518823086a 0x55c0c681471016 0x3c474d8543102e 0x20441c4881300ca)))) (q (q (q (w 0x476407868b0172 0x2bc42fc82d50109 0x208c0c68435147a 0x12402686a3018e) (w 0x150c40b88131eda 0x19407880b91d36 0x2163458389023a 0x2140328bf70091)) (q (w 0xe24228854e8173 0x1947a9804c823b 0x16ec72e8184828f 0x194078804f086a) (w 0x150c40b84e120d6 0x17641448af0809f 0x1bac795866b01c2 0x2c27282d51a26))) (q (q (w 0x29c3a88169031a 0x13c0be804d13ae 0x150c40b806501e2 0x13e1c488131eda) (w 0x39f438d84f713e1 0x51c411817d009a 0x474407804f030e 0x2e404280650d9a)) (q (w 0x6a4664818c809f 0x5f402687b9014e 0x2c742ae83ed147a 0x203c40c8f6d0bf2) (w 0x150c835880b102e 0x13c409811d09c2 0x21403280f10712 0x51c411404f8172)))))) (q (q (q (q (q (w 0x152c01a8ecd0d4e 0x393c0278065010a 0xc14026404f88a2 0x2e638b808580ca) (w 0x47619b8085009d 0x298a0a3c6a30379 0x592042c04f010a 0x1ee41f68a3d1a42)) (q (w 0x20647b6855d15e2 0x5f402680a720d6 0x17e4409806501e2 0x152c05c803f0712) (w 0x214027811d09c2 0xba042c451102e 0x9b424440a7845e 0x13e042804f00ca))) (q (q (w 0x13a032c03f014d 0x6c4404404f88a2 0x13e02787d6810b 0x2bc2053c99700d5) (w 0x28f40708ca5034a 0x19c08d83570556 0x13c36681a30296 0x1abc0ff892d0a96)) (q (w 0x208c64c8f71061a 0x2072033ce9b0d46 0x3ccc09d85a1029e 0x1cbc473894f2026) (w 0xccc405832d0e56 0x3dc418787f300ce 0x208440788171022 0x1a8c2a5882300d6)))) (q (q (q (w 0x40538e9b1932 0x341c0ae4067809e 0x48c0c6406b809e 0x208c79b8c6b1a0e) (w 0x12402686a3018e 0x13c00080671d36 0x19e16e905e8093 0x1abc411830f1019)) (q (w 0x124053cdfb0d46 0x2e63008a528093 0x31e0278fa71f45 0x3c64f883db14a9) (w 0x31e0c68195018d 0x46c2ca808d1239 0x98406381db0342 0x31e157804f0d9a))) (q (q (w 0x13dc2c582d10e79 0x31c08dc1db0362 0x30c70881ca818f 0x34e4049876f0ec6) (w 0x5fc7b780810342 0x1b340ed8f3b142a 0x221411f82af009e 0xf4028811a8127)) (q (w 0x30240278f3b18d6 0x42406380930afa 0x13c0008e811ee2 0xf8a01ec0490afa) (w 0x21b42d0877d00de 0x205c409881d1eda 0x138469c8b0520d6 0x4241c384f70bde))))) (q (q (q (q (w 0x3dc44e781b100c6 0x13c0008389007a 0x326434580490afa 0x112a01ec07f014e) (w 0x54452180a101fa 0x14343d04049809e 0x199415a8823093e 0x67419d8e611042)) (q (w 0x1fcc085823b02e6 0x204c74d88171ba6 0x13c0008389007a 0x124730871680a3) (w 0x13c000803d00a2 0xf603f803d028e 0x68c16482650555 0x3eda024c03d009e))) (q (q (w 0xf402782dd0b56 0x18e1f8804e80a3 0x1be12683dd1391 0xe2411c823d0b31) (w 0x24e01e869880ff 0x286366823f04fd 0x17ac05680ef1db1 0x68c02480410cde)) (q (w 0xf402783890d9a 0x1260378f528083 0x9c1c4804105c9 0xf418a8049100e) (w 0x10602780011256 0x4495820f1801 0x10601e8041009e 0x1a6478585790059)))) (q (q (q (w 0x1bc815803d1256 0x4495803d062a 0x226a024c041009e 0x104024820f061e) (w 0x24ac0278001007a 0xf401a8f528083 0x106495804114c6 0x8409c8e7f0039)) (q (w 0xa4c69c8f1b0192 0x62c34c8f0b0af6 0x12601e804f0312 0x1b3405580f10af5) (w 0x1d8a037c03d0712 0x6340e7806f03ea 0x15ea037c0490d9a 0xf41c480ab0406))) (q (q (w 0x3243628f1a814f 0xa942da89af064a 0x3e0404483db0016 0x61c024803d0af6) (w 0x2ae03780a7003a 0x28a408386c51dc5 0x2c13882571c0e 0x29c00e823914ba)) (q (w 0x3d5c7a340ad807a 0x33b432184d50746 0x8475780bf024a 0xc40dd818101b6) (w 0x2c52e80890b02 0x24ac02f83150712 0x16340278001007a 0x74055805f015a))))))) (q (q (q (q (q (q (w 0xc54024806f014e 0x24ac0278001007a 0x1bc18a40318082 0x24ac0278001007a) (w 0xf4018803500df 0x24ac6a380318082 0x22409482a48157 0x3002044c57b1f02)) (q (w 0x29c00e808900be 0x10401883150156 0x13c000803d1256 0xc417f892a8063) (w 0x6342178c008083 0x13c00083010082 0x482020c92b0062 0x2ec0db8f1b15b2))) (q (q (w 0x34e40bf8ee70192 0x2c2da8ee30af6 0xd416f823514ba 0x10400e806f0092) (w 0xc1401f803d062a 0x449580310606 0x8fc46c4031809e 0xabc220800b026e)) (q (w 0x401e857901a6 0xb201ac031009e 0x42c01a8041850a 0x16846ff40358062) (w 0x17bc33b84c88093 0x1254269869d0092 0x1d542d5805105ba 0x13c2a5803501ba)))) (q (q (q (w 0xd6018803d004e 0x2c6c880c30131 0x27fc71480bf15b2 0xabc09b84f3049e) (w 0x63434a8e8105e2 0xe243668579042e 0x42c2a58001007a 0x2642024c031009e)) (q (w 0x14600584c704de 0x3a9a02fc5ff0141 0xd602680350092 0x8dc2c084d9108d) (w 0xe2436681870332 0x152c0278001007a 0x42c01a80498062 0x15e434c40358062))) (q (q (w 0xc6c682406f807a 0x2caa037c06f006a 0x13c000803d0af2 0xc746824089831a) (w 0xd40378089031a 0x152c168825280df 0x14a436540898062 0xd043068d050133)) (q (w 0x13642dc80530d76 0x18c7b285670c72 0xf436682d3162a 0x61c1c480310a96) (w 0x28602780010332 0xe242bc8167197d 0x664018854b007a 0x2cd2053c04f0002))))) (q (q (q (q (w 0x1aec28183410b96 0x86c002812f00b6 0xf429480891442 0x32fc01a80490142) (w 0xc42a5838900fe 0x61c053884700a6 0x1b3402780010332 0x1bc053907100de)) (q (w 0x8fc4f14035809a 0xcba024c6cd0bf6 0x27c04e838508a6 0x180410e805d068e) (w 0xaa40ee842709ea 0xdac1ce816d00fa 0x2c07083b11e36 0x7e413285ad1242))) (q (q (w 0xe2436682c904c6 0x152c0278001007a 0x26f405440538062 0x215c15a832d0e4e) (w 0x204005838704de 0x93c11885e900e2 0x14c0c681d10c06 0x9c40780490b82)) (q (w 0x401e86cd0216 0x204c018854b009e 0x2ae2024c0350712 0x12602480538636) (w 0x13c00082370225 0x142c24f87aa80b7 0x203c4108819103a 0x3bc02d88171be6)))) (q (q (q (w 0x1244dd8b1500c6 0xe24409804f0002 0x47a024c221006a 0x140c00d81410286) (w 0x367c5a88607011a 0x3d9c7118e3502da 0x334c11c8e910bf6 0x13c00083890d9a)) (q (w 0xc6c18e818d0a96 0xc401e810b0a52 0x202c24f80688037 0x204c02dc80f1042) (w 0xe546f980490712 0x205c018854b0036 0xf42fd805e8037 0x176018804f0002))) (q (q (w 0x964005844104d1 0x401e818b0b5a 0xba02fc031009e 0xbe027800103ea) (w 0xbc0c681af00bd 0x634273825c80bf 0xd401e8049005e 0x260c02340638062)) (q (w 0x3d8419784950e4e 0xd1c2138d29043a 0x3c6c14887630436 0xa2c14285d90762) (w 0x43668a530172 0xf42d6854b009e 0xc4017818d0126 0x9c4078063000a)))))) (q (q (q (q (q (w 0x17c04083891026 0x401a804900ba 0x63418d801b009e 0xbe01a8049005e) (w 0xe244098a3d00b5 0x9c00d805d0a96 0x17e40b80490062 0xf436285d705e1)) (q (w 0xf143a38b8a80c7 0x152c41088111032 0xd440e83891026 0x264331838700ba) (w 0x4ac220850300c6 0xf411b82a90016 0x13c000801b0b02 0x12401781890a52))) (q (q (w 0x88440b803100be 0x31ac30086768037 0x13400d402f89a6 0x35a439d401b9d4e) (w 0x2a6c704800b01de 0x401e838920e6 0xd6018854b009e 0x29c4e786990319)) (q (w 0x13c000803d0af2 0x17636681be8093 0x174040807d0b69 0xfe402d405d807a) (w 0xe7c016805d0f72 0x13c000906b00b7 0xe24409803109c2 0x205c00d8049006a)))) (q (q (q (w 0x83c102806a8093 0x13c000803d0712 0x12401e817d0062 0x13d478d40498036) (w 0xf478582931a96 0x13c00081db0062 0x28f44a0882280bb 0x1a5c2d086bd07da)) (q (w 0x253c348868f19ee 0xcb4395872f11ce 0x204c24f80310a96 0xccc835805b0712) (w 0x13c000880f1042 0xe24409803109c2 0x16e40b801b006a 0x17e1f684791479))) (q (q (w 0x300c19e8745181d 0x1d9c07589bd20da 0x17402f855915e2 0xf402780010b92) (w 0x204c7b688191016 0x41ac2a58389006a 0x10c0be803109c2 0xd4024803d009e)) (q (w 0x6e440b805b0036 0x6e02780010036 0x6340fe83171a09 0x33c40b98a930676) (w 0xf4366810b0476 0x6c018804f0002 0x40b9843e806b 0x13a021c01b009e))))) (q (q (q (q (w 0xd601a801b1baa 0xd40ce8dd30215 0x6c018804f0002 0x36c47c58120806b) (w 0x5b42e28c1908ce 0x34e40468105055e 0x5fc7b78197036e 0x385c181823505a2)) (q (w 0x1740ed818d05b2 0xc42a5803d0d9a 0xc041c48305007e 0x10c02780010036) (w 0xc144118f69006a 0x15da000c01b006a 0x1144000401b8ef6 0xc630a80588003))) (q (q (w 0x241431c84b1205d 0x14201ac23f0346 0x2c244808e0d17ee 0x8fc30a81a3090a) (w 0x10e0008c6c807b 0x2d32024c0011585 0x155a027c8090002 0xe9a028c3ef0a26)) (q (w 0xb0c36e80598956 0x264c008405b80a2 0x504060405d9996 0xe5c28e89611dda) (w 0x163a02fc0010012 0x2022031cdfb0a52 0x43f0403d807a 0x1ae5d886fc80d3)))) (q (q (q (w 0x5440b581b5048d 0x17bc292406f8002 0x17e103805e80e3 0x184c53d8f4d063d) (w 0x1c42b5407d821a 0x1a4433184950d96 0x1cb447389eb1e12 0x42d1832d0e56)) (q (w 0x1fe000860a80e3 0x23ba040c7fb0a55 0xbac0b784130052 0x22600085330116) (w 0x2cd2046c0011d65 0x172c42240938766 0x253c02a40998f22 0x1cbc25484af13d6))) (q (q (w 0x168c8078b7b0e5a 0x7dc717405587ee 0x2f42fd823f13c6 0x30a45b7409d8c3e) (w 0x21a04fc0010bf6 0x26427d40878a3a 0x9fc4c98a9f1b3e 0x17fc3098e231fc6)) (q (w 0x27a04cc0010bf6 0x141c190409f857e 0x2867998e8b092a 0x42053c0010421) (w 0x1a5c67b850707da 0x18743d8805e8023 0x2a62f689c280bf 0x1b4204fce97013d)))))))) (q (q (q (q (q (q (w 0x2ae0008e97159e 0x17ec7b385ff0829 0x1b2c3318328815b 0x26f42f788e70f1a) (w 0x2e61e38bb30e92 0x2ee54885cb13a1 0xd3427d83870171 0x208440884370b46)) (q (w 0xb1c044881d07da 0x147c00f881302a2 0xfd2044c001004e 0x127c3c6878f052a) (w 0x2ee05d81008173 0x25a05fc0010d9d 0x318c0eb40978032 0x93c45c40c18046))) (q (q (w 0x31e0008c5e8187 0x3712061c61f0185 0x474b90590c0a 0x15b46ed8a888193) (w 0x32e0658d0481a7 0x34e000817901a5 0x106a06dc17707c1 0x3f5c1e840dd8a52)) (q (w 0x356a069c00101a6 0x431284091aba 0xd1c28a836881e3 0x10ea07ec2331462) (w 0x175c31441018c12 0x10dc4ce84fb15ba 0x2ab47c884db1712 0x147455389450ada)))) (q (q (q (w 0x13bc05441058002 0x2a6000851d0bf6 0x3652083c7b1040d 0x45e341098002) (w 0x43600081f28217 0x1e241c683b70df9 0x17ec5f781028227 0xe0202ecccb00ba)) (q (w 0x125c1fb8e8b069a 0x10f40e24103893a 0x1946e8411b8002 0x284088846880cb) (w 0x3db424f81b28143 0x2082050c0a11026 0x1b8c21d4111809a 0x168c050411d81d2))) (q (q (w 0x206401f8811101a 0x44451e881d17ee 0x24ac5fb88190326 0xd340d940a1902e) (w 0x20245e380a08223 0x3a9c0008f71169a 0x286753800118da 0x15aa08fc0010921)) (q (w 0x41f441218002 0x49600085a88247 0x1412094c0010a01 0x427d412b8002) (w 0x4de0008b24825f 0x305209cc0011745 0x459d41418002 0x51e000863c8287))))) (q (q (q (q (w 0x19420a5c00114a1 0x46c2414f8002 0x5660008da082af 0x397a0aec001148d) (w 0x44f7415f8002 0x59e0008e3882cb 0x23720b6c0011e39 0x47e741738002)) (q (w 0x5f60008fd882f3 0x395a0bfc00114cd 0x427841818002 0x3e000800e830b) (w 0x261a0c5c00110dd 0x458c41958002 0x6660008b02832f 0x31520cec0011bb9))) (q (q (w 0x466241a18002 0x3e600080f88347 0x5820d2c0011399 0x41a541618002) (w 0x6be00082ce8353 0xf4208cc0010231 0x44f441b18002 0x6d600084868367)) (q (w 0x1e8a0dbc0010f31 0x40e041b98002 0x5ae000816a8377 0x43a0dec0010385) (w 0x4275410f8002 0x24ac04381068003 0x41e30e89611ee2 0x1424404831300c9)))) (q (q (q (w 0x22c3dc80331026 0x21c08240659032 0x3dc418c80651256 0x19640e81071022) (w 0x402082c0871255 0x41440984a71eda 0x1f5c1608f710216 0x20642d1806502ee)) (q (w 0xfc0658821103a 0x634120817e80cb 0x104c29f82db077e 0x394c0b2815b0b86) (w 0x32e0de81a90362 0x2022080cf7117ed 0x2a54404410583b2 0x56e52b8808820f))) (q (q (w 0x20220b2c1ff0c5d 0x39ec404417f8cae 0x1a603488088363 0x20220dfc1ff1671) (w 0x7fc37441c19ede 0x7160ff88808387 0x21120e3c1ff0f65 0x23440441cb83fe)) (q (w 0x3e60ff80f8811b 0x20220e7c1fb1011 0x7fc1f941d188c2 0x7600e880883b3) (w 0x20220dac1b51011 0x4ec40441db9352 0x28e05188088277 0x202204cc1ff0131)))))) (q (q (q (q (q (w 0x27440440c38186 0x3c60788808813b 0x204a01ac0351011 0x39846a241dd803e) (w 0x28440b83190912 0x28601f880b0442 0x404050804300c9 0x202c753804d0442)) (q (w 0x5cc07e4065807e 0x37cc031814f140a 0x1e9c4a780111ae2 0x203405388132026) (w 0x168c032880f102e 0x20747b8892b1032 0x113461c40119042 0x3ccc2a981dd016a))) (q (q (w 0x1e9c4de8983129e 0x18e2d186910f3e 0x18c24f81dd00a9 0x444088a3d0d6a) (w 0x20342e4881d1ee2 0x203c40c8821102e 0x1ae414b80650666 0xc6c0d881f68023)) (q (w 0x17449540558c26 0x2f8c13f405d8c26 0x205c6b88df30636 0x2862fd8613101e) (w 0x2f8c0c98df10ed1 0xc6c0fb8055043a 0x4ec40940558c26 0x253c40b809d013e)))) (q (q (q (w 0x1543f9900f0e5e 0x1742fd85ff0142 0xa5c19980111ee2 0x1944108819101e) (w 0x15d4819881280ab 0x234402a81cb054e 0x17fc050900f0e4e 0x20442fd8613101e)) (q (w 0x20640088f7100ba 0x88449580651042 0x127c0a98cf68023 0xd2407080a480ab) (w 0x25dc468829d145a 0x2fcc216405d8326 0x1a3c2bb80eb089e 0x1e7c819847508e2))) (q (q (w 0x1c7c4bb87830ebe 0x1c440e409d8e3a 0x401340a18a3a 0x2ec211400182a2) (w 0x17cc18e80290112 0x147413982c700be 0x3dc4110892b004e 0x1f2014c151003e)) (q (w 0x24ac050808100a6 0x203c00882211ee2 0x19440c82970666 0x19440c880f0052) (w 0x1cc432440118022 0x2082014c5a3124e 0x19440740118022 0x29e146800a80bf))))) (q (q (q (q (w 0x2d606080c90031 0x8e0a183b70045 0x19e0338c9d0319 0x29fc123813902a9) (w 0x42000c00109a2 0x5bc0d44011809a 0x544296806e8177 0x30605e843480df)) (q (w 0x10dc265846f16e1 0x254402a40fd8ba6 0x31c0084055a01e 0x4061a182128023) (w 0x39b209cc9930ff1 0x1cbc2f7894f0a72 0xf2209dcf832082 0xe403b83fb0b9a))) (q (q (w 0x447534039a01a 0x207409d88108023 0x6ca03bc80f102e 0x366726841d01b2) (w 0x202a09dc07f0f6d 0x8408741438022 0x4061a28100821f 0x75a0a7c0170285)) (q (w 0x204a0a9cd591c36 0x23b2088c4110222 0x3c2d1892b0822 0x53c40883f71042) (w 0x163a0b7c819103a 0x2fdc114816f00ee 0x17c406881d102e 0x1940278f710286)))) (q (q (q (w 0xf2a02fcea7029e 0x13440eb41438c6a 0x5ce0278ea682df 0x5e60ce8e8d02f1) (w 0x22c23f814d0f2d 0x168c11480a107b2 0x203c408881d0b1e 0x1944108819101a)) (q (w 0x1340b9814f00be 0x2fdc753405f9256 0x17e02f80a19ee2 0x4520a6c3350f71) (w 0x6d40e880c303ca 0x1c00280af01ae 0x202c079802b0a7a 0x2e2003c1510022))) (q (w 0x8a43198f710d6a 0x37cc51e800f000e 0x77440b8e4f1bf6 0x203402f80111016) (w 0x168c0a78811101e 0x1e03288211032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139547610023460897),(1,220453289410566),(3,9150666050929377624177),(4,14698537099),(7,9150666050926625734753),(8,1523767),(9,1121499123901980838),(10,14429347855),(11,1695927),(12,995415378846400626),(13,4206335084793312657414),(14,8486434621845811585070),(15,1761313),(16,14161666199),(17,626472924181679089984504176754),(18,896319142465953906),(19,12886179873),(20,2454456322406842484918067816349728),(22,1917106),(23,76473745627640326176055410),(24,76473450479741743960539250),(25,8302003213202793635954),(26,4888632707463334650042174317420590),(28,7464753769368126177029977337618449),(29,1139547609419292786),(30,614091105789413929957291081774),(31,1581239),(32,1917109),(33,1974507),(34,1058466322915647623),(35,12618608887587232473170),(36,1974503),(37,127008022642802),(38,2039994),(39,1925166),(40,12987070831176561827872),(41,16979919005),(42,40047821170850531896591118626793644064),(43,8338914727844826472562),(44,1010265462141119302712112185369),(45,58488567355921001171205125268318715929),(46,1022603459960624828984276213807),(47,16107651104),(48,1581213),(49,20106885910747251165523153251834912824),(50,1581242),(51,616559427904779190493594697873),(52,1892398),(53,68010194907122953115787378),(54,75264487744113822135902359),(55,9187491972435854729249),(56,5132006769236935738216188605825056),(59,5132066196407250982705410706104352),(62,42041866001037801908819393397038465180),(63,132506251927705),(64,76473708761182573151199346),(66,1058470170803527726),(67,9335110970919221911666),(68,2821381867603513356348325812969712722347827233),(69,139103321661585),(70,1974318),(71,1916979),(72,995413179554685074),(73,76473561182727483963441355),(74,1121515067961442473),(75,76473745551076932749303922),(76,5132046387855280674658694382633007),(77,15033966779),(78,28409287425890310251487321304264585782441577734191),(79,344406966280501673237011577233037413449842),(80,1892538),(81,1085458779393286190),(82,118211594469526),(83,932325396812218414),(84,5132063720829809780801382850429042),(85,581901340000777810079151997042),(86,76473450479735143601938546),(88,6957173539756478022558477596229657),(90,76473745627646373356224626),(91,8154429267762761384050),(93,136904298438801),(94,139104395567159),(95,238),(96,139104932995127),(99,1925351),(100,76473745605122327905419378),(101,41875732781496899656032582395201986674),(102,299615645498780756036223762457),(104,1892477),(105,9187491979032991629457),(106,8486470661086244921458),(108,1085491215993020462),(109,1085491219952836761),(110,1139532216457388065),(116,93696215596118192817561625),(120,69520872489714884996612142),(123,1917111),(124,8486470661088258187311),(126,75263712904279538611200114),(128,9335174029561348972757),(129,479173070185680136428511368532915827367968),(130,102815813951534),(131,16040878126),(132,1695790),(133,1925327),(134,1892559),(135,5132066196407472388682942389018738),(136,298122913010054252934185227397761233018912),(137,8523382168583600185458),(139,130853494702126),(140,76171477238713925323776114),(141,986407080079597715),(142,36573806464473370882072601),(143,118761685827734),(144,123709823844560),(145,1071971074416623758),(146,118211527385238),(148,120960977551514),(149,120410617757850),(150,1917075),(151,120960977617098),(155,1071971074416656519),(156,626472924366164547868888203418),(157,8892344059007547342881),(159,3579060206902842753046),(160,1058466873409495179),(161,30409132963114783496673342188215861262),(162,55916988589755603762937888),(163,986399381619105906),(164,1581171),(165,990912328639144083),(166,43525498938705105301929998),(167,1695930),(169,76473745551076383328977010),(170,105563586494497),(171,1974479),(172,986407629500252314),(173,932338592696614958),(174,1139531116342493384),(175,7969961829223346929810),(176,102816619053134),(177,911198830801286066893874798640),(178,69520134538887692943245359),(179,8634062630277010899082),(180,1121499123834781831),(181,123708950945945),(182,1058466323049701515),(183,9335174021314071699570),(184,36574286084320138245832736),(185,1523758),(188,15100747921),(190,1121520016233332893),(191,6899902023371278147630),(192,74961665925842512922214550),(194,1035928528602734689),(197,542278793642921171429886263318),(202,1053963273782313099),(203,990912328303599755),(204,7969961829223347151000),(205,127008090284239),(207,74961665822243220898897952),(208,972895730502393991),(209,74961887183172657987985472),(210,8634062628076712550547),(211,1121523315238363340),(212,1121520013012082833),(213,4169450606597081784352),(214,105565331071033),(215,8486475169637500330190),(216,132503232192558),(218,824250549150687278),(219,123709554925713),(220,8670960626971792859293),(221,102816619323506),(222,9187559536325937012850),(223,8486331036855090610223),(224,71939166783244619429929006),(225,69520134534365949092315183),(226,8486470650642897723439),(227,8486344547652093501487),(231,102814068359201),(233,41210936217151951820151936521968410656),(236,69520134538887691735285807),(237,842267148361449518),(238,704545),(240,1058470171944542378),(246,279803768576604373966018437152),(247,9335174030110500429938),(252,824258247879999602),(262,1121523315909517519),(266,842273747042017394),(272,2064570),(289,26297162157928486757777430),(291,105563317993505),(292,986407080079573106),(307,2454456322406842629050850762940448),(312,102816350888050),(314,8080642294215360282803),(315,1017931725836279922),(316,1581237),(317,123709756219537),(318,108208011521560239842902054),(320,819738705199775883),(323,936862535504150670),(326,113809051148334),(336,1581229),(337,986406525491798130),(339,15973671026),(344,986406529451647123),(345,299616552525263421529146122272),(357,9298172441277098426493),(368,70730241089747271422132338),(372,1441257441458511904),(387,1085491215993086097),(400,8670960626972531286130),(403,7626800101776549316084055187292256),(405,1441214007528063023),(409,136352328237113),(412,139100771516449),(415,7140032177226189398194071995605024),(423,76473708734155476956676211),(425,5030631862445970836595770831593519),(429,11843354666614263267366),(438,138553499271261),(449,71031291813405979613388946),(464,1058467423098429554),(468,13873068562588793446456),(469,76473745564587181741637746),(470,2292152473388800892537029227970585),(492,136349642924089),(498,9150553435097082110009),(511,1013430325232271517),(512,76473450493254742738428018),(517,1139534415481421978),(520,8080281956762583310425),(521,123709286916241),(537,118211795902578),(538,139104932995244),(539,120410819158130),(540,7626800098753644282063944331755574),(541,12618117929805699014681),(544,120410684416114),(549,123155772473377),(561,1121496924475826326),(565,41210936217157393979016444960349552672),(601,10994750418568285085706),(602,9335110970919221928151),(603,9187491972433707212945),(608,1121530462734835865),(614,299615645461887276137289482254),(625,1098993769745629283),(636,279794095989347741577211330592),(644,34155954825249060334985233),(657,1017933926738837618),(666,1139528917520367730),(670,55315034689386229911437448),(678,16980492513),(702,15436898419),(703,1139547609016713330),(705,132506923524311),(712,842266599142613106),(722,15503990991),(730,842271545871089778),(731,1013430326641533073),(755,1017928977057505394),(757,842273746773524594),(760,1139534964968824946),(764,117659959230487),(766,67707483715237151939543073),(794,1072111387911702669827462397966),(803,950359589014364275),(810,1121520564580032626),(812,16443482227),(814,1139547610090455154),(815,986407080079450226),(816,1099002568590942322),(822,842274297670066290),(823,842274297670320242),(829,986406526230118514),(830,1139534963089514610),(832,1062978718233084019),(833,76473708689116178658041971),(834,9335174026812368273522),(859,14610379815411035881530),(872,581901340000777810079152406642),(873,218254266155014),(874,164380478373928),(876,222652312666118),(877,224851335921670),(888,3416349),(893,37783101318056363772248104),(894,990912328974811250),(895,3252579),(899,2398292928205697630240),(903,1042382087290659613793833115686),(906,36574175471421784959868953),(907,2064499),(909,842273747041992818),(914,136355885244595),(920,3547457),(923,1139547610090717298),(925,842273745968218226),(929,9335174016363585175666),(933,3481935),(934,3514703),(935,8302021239695461113970),(936,8670956105778502656114),(938,1121515066619011186),(940,12618009843414642122777),(941,123709823844512),(943,3514711),(952,1117015867252736089),(955,9335174029561080242357),(960,3449191),(970,65288783476248604570755208),(973,1080969473349263407),(974,1445717610041311280),(982,16174997711),(983,3416445),(984,71939572782774669333356749),(987,105563586428961),(1042,12323339334091253866566),(1097,1058466322848104590),(1101,16913350874),(1124,14832836817),(1128,3383655),(1129,2941249),(1130,9150621011627119288416),(1131,69518842983037269615321177),(1137,136349643186265),(1139,3449209),(1147,119311441690777),(1148,3383599),(1167,11142297321521979711530),(1170,3023151),(1171,11806425149669892284448),(1173,1786042),(1178,11437526296992653131814),(1180,9298023790046486437952),(1186,1013430877135569050),(1187,75264524574524632911257745),(1191,3514721),(1193,1445708812874547232),(1204,1139531116141191322),(1209,34154552733070276633559054),(1210,123709286916303),(1211,3383607),(1214,19647073926779507122053142),(1216,3449175),(1217,3383639),(1220,3547439),(1244,2398292928205429145614),(1246,3383631),(1247,136349643120727),(1260,13208413754460270542886),(1269,3481969),(1276,11806208971939372072977),(1302,13208332681418425950255),(1309,1139543212648317098),(1310,131955220553809),(1318,1445686270402904086),(1329,2064602),(1340,123709622509772),(1342,968389382498336903),(1343,136904298930380),(1351,1917121),(1352,1139544861915750605),(1374,101716906573991),(1378,197366699720752),(1379,8670983144970466771151),(1382,136905573990569),(1384,36572404367797585294180384),(1386,113647623771502378138214455),(1390,98416760938634),(1418,100616656593031),(1427,8781618568468245332103),(1434,9335151511563212128460),(1456,1080992019110232231),(1459,15975961310911032246286),(1472,85771571175457),(1487,129205167022126),(1491,299615645461891771489036132384),(1504,824242854582960266),(1508,15772426447),(1514,34155991687204313848217632),(1518,3579082729848245190685),(1521,132503232192657),(1531,15772475506),(1535,16040714286),(1536,1917146),(1551,15101190190),(1558,118207768879242),(1585,136903762043084),(1587,1008925627905581208),(1589,136903761952921),(1595,136901614207129),(1610,1121523865061089449),(1612,1917043),(1653,1139543212648243404),(1656,106114214731921),(1663,1116998272919207993),(1670,96718529974000387191210001),(1688,64986847178257875573334160),(1701,102816485294234),(1719,1121514516997619865),(1736,124258908258418),(1739,16040943662),(1783,79170139185167),(1784,113259361722383),(1785,123158188392481),(1789,123158188490785),(1794,594280739987681627871027519520),(1830,16175194158),(1831,123158188458017),(1834,15973753047),(1846,1139547610761887858),(1861,12987016787981905813536),(1867,120410953375858),(1869,1785971),(1875,1917114),(1882,255041945181199821217651351566),(1883,108202698242195238399959087),(1889,106113677393936),(1906,100949106403997718168084494),(1908,819740354534367366),(1910,1013430877135913114),(1911,458071970269077539887304269856),(1925,102816485367922),(1945,12987016787981637378080),(1957,9187491977930661314694),(1959,11142342363015744405542),(1961,16980074664),(1966,1058466322915647559),(1968,65289410679054060817121415),(1974,126457662332999),(1976,1523827),(1985,1441214007527989280),(1990,279794095952431733781381193750),(1996,1824026575072108616),(1998,747805852612901954708832616486),(2004,101717107900569),(2021,1013430877135978650),(2055,1441218405574565920),(2060,37783396393906147640672288),(2062,170978420654112),(2066,1139543212647948381),(2073,108202661326189092844003375),(2078,100615582834826),(2080,34156139337725794375295008),(2084,279803768724178326555694850080),(2092,139104933027954),(2104,2064618),(2105,102816619585650),(2107,126447528566823),(2109,1098993770350174322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573715 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x53c02f80891255 0x1c0328819101e 0x532003c2211ee2 0x1c044c8111be2) (w 0x20642d181730452 0x208402f81dd1eda 0x284032880f029e 0x28a003c04d103a)) (q (w 0x264753405f836a 0x28e7b8892b0442 0x2be20e85b71255 0x88475380ad00a5) (w 0x14e0038f711256 0x24ac753809f0221 0x205c1fc81851ee2 0x444058821000e))) (q (q (w 0x1aa441188191022 0x27e406814f0f72 0x24ac75380870151 0x208c04f807f1ee2) (w 0x14c40680070d52 0x17c0c240538142 0x2a60ba830680bf 0x2f7202fc05f102e)) (q (w 0x6142088be3204a 0x1f410e8817013e 0x24ac1108ea70132 0x2084003814f1ee2) (w 0x14c3f980111016 0x2840b98065101e 0x1f609d8df280a7 0x202c410800700be)))) (q (q (q (w 0x17e029801100ca 0x19472780d9048d 0xf204cc151000e 0x1f4003814f006a) (w 0x202c003809900be 0x14c00f801100ca 0x14f45f180a2806b 0x205c0c280f30056)) (q (w 0x20840038dfb1be6 0x5440a780111016 0x46032803500a6 0x4403f80a91701) (w 0x14c032880f000e 0x91c05781548023 0x14c00380111c9e 0x10d2003c0a100ca))) (q (q (w 0x14402c401183de 0x1e02680068057 0x1a01ac1530e6d 0x51c053403d85de) (w 0x2e7c00e839701e2 0x2142be8161000e 0x7600383c3072e 0x59a026c30f000d)) (q (w 0x352c17e817f0c8e 0x3c2c0034051800e 0x166184800680a7 0x1a02fc1d5000d) (w 0x2e7c003406583be 0x2162da800680fb 0x1a04cc135000d 0x4c4003409f8266))))) (q (q (q (q (w 0x28e17d80068143 0x1a053c2f7000d 0xf40e640a985fa 0x2be01e825e815b) (w 0x1a05cd073000d 0xc1400340c3820a 0x366138800681af 0x1a078c2f5000d)) (q (w 0xc2c0034105861a 0x45617c80068223 0x1a098c5e7000d 0x50400341338bd6) (w 0x4ee01e86b6826b 0x1a0a0c165000d 0x52c0034147828e 0x5362c880068297))) (q (q (w 0x1a0a7c655000d 0x19bc003416582da 0x5ce01e8f9c82db 0x1a0bad07b000d) (w 0x19f4003409b8136 0x6760e0800682ff 0x1a0d9cf53000d 0x71400341b58386)) (q (w 0x70e0e380068383 0x1a0cbc197000d 0x69400341c58e36 0x5860b08006834b) (w 0x1a009c013000d 0xf405841c78e76 0x9601280068163 0x1a0e5c1cf000d)))) (q (q (q (w 0xce400341cd87fe 0x74613b8006839f 0x1a0eac1d9000d 0x352c00341d78ea2) (w 0x77e336800683b3 0x12ca0edc1db000d 0x6e4003403d807a 0x5a60b480068373)) (q (w 0x1a0f1c215000d 0xac400341e58706 0x1e0dd800683d7 0x45e08b815b0319) (w 0x36420adc04f1931 0x6ee0ed80850882 0x3c602780f10059 0x3a5c02b81190015))) (q (q (w 0x46605382e080af 0x198408c86c70329 0x4240ad857b1d2e 0x18a08cc04f005a) (w 0x208451e8333093e 0x18e40e88111032 0x65640b881309c2 0x141c73680930251)) (q (w 0x11c4c187670aaa 0x41640828743092a 0x205c2bd8737084e 0x204c06b8195014e) (w 0x13c020802d0232 0x13c838810902b6 0x2a3c0e58df28083 0x13c07b8041009e)))))) (q (q (q (q (q (w 0x42602780f68083 0x3002020c08d0081 0x1060208119809e 0x764005828d022d) (w 0x3cca08bcbff029a 0x2c421d41038206 0x65660f80408253 0x14203ec07d1931)) (q (w 0x1460ca807d009e 0x25d41a383550245 0x146421b8fca80fb 0x1ec4146807c8247) (w 0x45c2bd8e550376 0x48c5ff8009003a 0x30c0dd401d8082 0x1c947268b3480fb))) (q (q (w 0x1474205854d032e 0x2a40a6800b20e2 0x144027857b00fa 0x24c776407d8082) (w 0x23628e808d0d96 0x3c4054872520e2 0x13c03e800502ce 0x4640208051003a)) (q (w 0x76038880e800b 0x1402780a30059 0x1c60278a8e80a3 0x1f604c80a115b9) (w 0x208440e81ad0039 0x1c4838851d1032 0x6c200ec041009e 0x144016819d00a6)))) (q (q (q (w 0x56c002801d1c9a 0x760278c01009e 0x9c050804d1135 0x74027800500e2) (w 0x76053865c800b 0x41c6cb9059011a 0x2540c6404f817e 0x13c6cb907080a3)) (q (w 0x104002815b017e 0x1605f8d971802 0x1060aa80bb048d 0x12027c4391079) (w 0xf9440940058212 0x16034800480a7 0x562034c35b201d 0x196434e8acd0b7a))) (q (q (w 0x52440740718296 0x6b40c98028811b 0x23440c880b1042 0xa640e80050292) (w 0x37402689451bf5 0x5240148e9b02a2 0x72438340298e2e 0x64c04682290127)) (q (w 0x256002880b1032 0x28e00282291371 0x140c982290e0d 0x193c4688a2c814f) (w 0x64c49384f90e4e 0x7a436a803c8177 0x9ec40b9041007b 0xadc15d82bd0fae))))) (q (q (q (q (w 0x204c7b680a70176 0x28c00a8df100f2 0x64c04a81e11022 0x1aac04688191016) (w 0x142be8e9b1932 0x1346fd408d903a 0x208c000c001012b 0x524014808d0d46)) (q (w 0x2360218c988053 0x45451d40298052 0x247c49286308147 0x17940e483ed0bde) (w 0x18741cb81e1008a 0x8a40c989b8808b 0x1e72053c005101e 0x8a47a78f83007a))) (q (q (w 0x1d344a78102807b 0x28f401e870d0187 0xadc3eb808b102e 0x3db405d82bb057a) (w 0x546f880791026 0x8a40228811014e 0x264051800b103a 0x203c74d86ad013e)) (q (w 0x1440c81930292 0x1c5c2e480290afa 0x3262014cc991016 0x1a02014c029018e) (w 0x4d4364839d00ca 0x4c2de8b60807b 0x492022c2d5192a 0x10c41a784131a62)))) (q (q (q (w 0x1474090875b035e 0x26601f804d096a 0x47a051c49f04cd 0x1dcc1a48f33092a) (w 0x2c07d86350286 0x203c11481c1002a 0x3140384015807e 0x2c16a809f0386)) (q (w 0x1ddc0828169031a 0x2082038c03d000a 0x5440980710146 0x140148e9b007a) (w 0x207440880c71032 0x22200ac717147a 0x3347b687d702f2 0x208404c85a31026))) (q (q (w 0x8a4063881900e2 0xa401f880f103a 0x3a6c00a8817000a 0xcb200acc990e2e) (w 0x1d9c10f822300b6 0x23400a403d8e4e 0x16e24a81b6802b 0x1c601f81a310bd)) (q (w 0x5601480170029 0x35c34181cd02a9 0x5404a801502a2 0x4a000c0150002) (w 0x12dc3db401385ae 0x560a8806f02aa 0x1a8c74d80011045 0xe5c0f540018292))))))) (q (q (q (q (q (q (w 0x147278076802f 0x3fc0da40298002 0x41400380b502d2 0x1be0008005018e) (w 0x33aa044c03b0365 0x2d4044802918ce 0xa6000806f0d0a 0x2240148a9114fd)) (q (w 0x2352014c00120b2 0x1be11481ab02c6 0xc9c15988d702e1 0x1bc2f786cb0cc6) (w 0x238c0f6406f9042 0x239c114806e811b 0x249c39689eb0e56 0x147278cff08d6))) (q (q (w 0x17440c406f8032 0x202c09d86ff0aee 0x400284e11d2e 0x11ac493872700de) (w 0x1724000881d17ee 0x393c0148cff0d72 0x7b440e406f800a 0x33fc235835303a6)) (q (w 0x204c3b88bf71c9e 0xa4000800500de 0x430982a680df 0x42008030812b) (w 0x2c43ac40318c26 0x205c4058f6d1042 0xc404cc6b90fae 0x393c03780951026)))) (q (q (q (w 0xea2018c0290002 0x31c53c8a910cc6 0x7c493872b11ce 0x1340bd406f800a) (w 0x6bc21980958826 0x6403781210eb6 0x31c4078001010e 0x660148cff0062)) (q (w 0x2074037c0810365 0xc401480010032 0x20645d388208033 0x33fc40789bf103a) (w 0x6440981cf00de 0x40028031018e 0xad40ef40198052 0x205a018c07108d6))) (q (q (w 0x40b0806f811a 0xc440e83d9000a 0x482018c0011c9e 0x1a4424a875b012a) (w 0x239c40c88210b46 0x73c00289270e56 0x20741d0880f07b2 0xc405c80870a6a)) (q (w 0x640008043018e 0xf645d340198052 0x206440989bf1042 0x73c00c880f103a) (w 0x140148043018e 0x1f5c15e880a8033 0xa744bb803c8053 0x15d4291403192fa))))) (q (q (q (q (w 0xa6474b825b00ba 0x401e897714c6 0xf600281931046 0x82401580790db5) (w 0x1c9c39788f9129e 0x38c073803d0662 0x206441181930062 0x1f5c40888171016)) (q (w 0x203c7278029000a 0xc2015c019018e 0x202c40c88230326 0x143eb8811102e) (w 0x203c01585f90052 0xae06380191c9e 0x298a018d01d0539 0xc407085f90156))) (q (q (w 0x440588190326 0xac40780050032 0xa64078029018e 0x1c7c3af805b08e9) (w 0x20640c9834d053a 0x20442fc81a919fe 0x774013880b048e 0xac0148151003e)) (q (w 0x2072014c005018e 0x58425081ed0086 0xc82015c0050002 0x7b4283836d092a) (w 0x204c021881d2092 0x40b080050056 0x78a015c8170fae 0x207419282290126)))) (q (q (q (w 0x10c0c48187031e 0xac15a814102da 0x140008e4f101e 0xae00c8029018e) (w 0xb2c00584bb0341 0xf6411800501f2 0x1b0409e80cf0df5 0x162409781910a0e)) (q (w 0x5d42ba85dd0cc6 0x126c25284270262 0x260c002847508ee 0x1ebc378872711a2) (w 0x40b0834d0e52 0x17603c801a80b7 0x4cc0c789730b12 0x1fcc02d80e101ca))) (q (q (w 0x17c0e281e3024e 0x1c005800d02d2 0x1c9c46885c9017e 0x14021881d124e) (w 0x40b0834d03ae 0x20844df8ba6801b 0x75c01e8813001a 0x1f5c411800514c6)) (q (w 0x10c40e80c71032 0x1c7a5400d8002 0x5040ea81df008a 0x203c00682b507b2) (w 0x10c00c80c7000a 0x3600080290056 0x1a443d487310655 0x20741ec89bf0b46)))))) (q (q (q (q (q (w 0x6a4410880f1032 0x5440ee8027048e 0x31c0158043001a 0x23c7c6400d800a) (w 0xb840d282808033 0x1bc40e40298cf6 0x4002804900ee 0x202c15e88111c9e)) (q (w 0xc2015c7d7101e 0x60201ec7d7057a 0xb460082750192 0x42bd817f0be2) (w 0x20640c9803d01c2 0x1400690710056 0xae407880b1c9e 0x2f421a80490131))) (q (q (w 0x17e400c9071103a 0x1f5c405802b1026 0x340008e4f101e 0x1f4014402b800a) (w 0xa6000802d1802 0x20840248f6d0251 0x17e400c881d0022 0x435c80291026)) (q (w 0x41c440587d7000a 0x440e790708023 0x3dc006802b101e 0x46085800d801a) (w 0x2194430871510d1 0xa72014c7dd105e 0x25dc473804f20ee 0x17e449387270e56)))) (q (q (q (w 0x20744098cff0052 0x205c02a88208053 0x32015c5fb1016 0x1984600403d821a) (w 0x4401e857b20b2 0x38414d40458002 0x202c74b89770302 0xb4600872704b6)) (q (w 0x33fc002880f124e 0x400683c302c2 0x14740358198809f 0x13c0168c011d2e) (w 0xf42bd85f1008a 0x341e18161103a 0x343d680010022 0x12540c58816808b))) (q (q (w 0xeac04882e70076 0x744b48b350a3a 0x197439b80d902a6 0x17e4409805920b2) (w 0x58401e80110af6 0x114000800d0786 0x114002803d0052 0x400683c302c2)) (q (w 0x440ab800c8023 0xeb440b4011839e 0x203c3eb880b06da 0x66c40e8113092a) (w 0x584002820d034e 0x44000800d0786 0x202c00c881c8053 0x17e400cc80f0fae))))) (q (q (q (q (w 0x17e406380188077 0xf0c0b080050052 0x660248001001a 0x3814014ce97164d) (w 0x18741cb81470016 0x2400083c302c2 0x11600c8005001a 0xe3414388c90df9)) (q (w 0x214631835f0546 0x3a5c0e8852302be 0x2400083c302c2 0x14022857b0076) (w 0x400683c302c2 0x298c00681570032 0xa400540198022 0x5c53e800a8053))) (q (q (w 0x41c453180091d2e 0x64c01880e10bf2 0x203c01e880b1032 0x584002801919fe) (w 0x44000800d0786 0x41c47ae8a628033 0x3a438f875f0876 0x1f5c41180d11032)) (q (w 0x91c0208821081a 0x640ee8e4f1016 0xf0c0b080050022 0x35c006c001001a) (w 0x2dc2ee81d08023 0x197c190815f1dd2 0x3a5c006803f0492 0x26c00640198002)))) (q (q (q (w 0x1b4425d80188063 0x4453180011caa 0x32a00cc031018e 0x14243dc8ec301a6) (w 0x144088819103a 0xc42a880c70022 0x402180191026 0x3401f880b001a)) (q (w 0x206408e88208063 0x31c00287d71eda 0x202c01880191026 0x41c2006c00d007e) (w 0x3600680118022 0x36006810b0021 0x241cb80170051 0x632008c61d0002))) (q (q (w 0x4044401784f2 0x34000802f0033 0x9240b28c2c8053 0x400684c51d2e) (w 0xba44698a2c805f 0x28f428b89528063 0x207441187f305d2 0xee0148005102e)) (q (w 0x3bba01ec0c30f09 0x16843bc86a11f32 0xf48198eb70aee 0x208c40c8811027e) (w 0x13842e48817101e 0xbc40980050002 0x40ca014c0c70052 0x8a401e8eb500ba)))))))) (q (q (q (q (q (q (w 0x203c40b8811147a 0xa440c80eb01da 0x1427085c90002 0xa60178813018e) (w 0x2072020c5270371 0xec0208c6b0052 0xa6085880b001a 0x118c0eb80071781)) (q (w 0xee000800d0172 0xa2022c1650015 0x922014c03b0086 0x3a5c0b2800d185a) (w 0xd24018403b8002 0x2c2ba80f5014a 0x130c1c8815d00ae 0x59440c803b11ee))) (q (q (w 0x474b881d01aa 0x31c0028029001a 0x204c03188168063 0x31c27080010062) (w 0x2e9a018c80b0052 0x206440e8821093e 0x204c4078333102e 0x31c00280310022)) (q (w 0x40640cf40118052 0x2084015849f1046 0x184c4078333102e 0xa400885831026) (w 0x219449c8e8a8023 0x1c9c3b3832d10be 0x9f474b80a48057 0x284082802b11a2)))) (q (q (q (w 0x4cc0e3818d031e 0x3cc58a82b50592 0x42c005802503be 0x5840eb80070086) (w 0x406380290022 0x8c03b4007801a 0x1400c84c518d6 0x298c063800d0002)) (q (w 0x1c3c3954011800e 0x208449381930b46 0x203c40583331032 0x1406380110002) (w 0x1b42bf4011903a 0x342318d6f018e 0x612011c0010172 0x22f44508fa903be))) (q (q (w 0x77a012c00d0002 0x8a400785a3028a 0x205c40c8821147a 0x8c0638025101e) (w 0x5841e18007020a 0x3e00280010022 0x6240c381e30649 0x4c07781bf03ca)) (q (w 0x34002846305ae 0x4606380010172 0x10c003800f14c5 0x3e21b8ac6800f) (w 0x12fc74b811b0089 0x4e00680010e9e 0x89c0c98df11371 0x4da011c0050f72))))) (q (q (q (q (w 0x3c0a3800b12ea 0x430e83970012 0x3413d8022801f 0x45fb88191016) (w 0x3e4078007001e 0x6600684d10031 0x1c0405781830159 0x2cc00186d30e22)) (q (w 0x247c14e807500e6 0x1c9c47c89770412 0xccc41089f915a2 0x22c3dc82270032) (w 0x203c00385c9001a 0x45fb88190326 0x3c53180051016 0x482c84c08007))) (q (q (w 0x14c5ea400f801a 0x3c41085a3099a 0x206440e87b907f6 0x31c6f7879b101e) (w 0x10c05c800d0116 0x40018161000e 0x2b144ec400f800a 0xab47b6818f056a)) (q (w 0x4c81e88130266 0xf0c05c800d03ae 0x2084002822902c2 0x20640008043103a) (w 0x444078a63018e 0xe0038003001e 0xc003c04d004d 0x51c04185fc801f)))) (q (q (q (w 0x9c05083971126 0x460018df30002 0xd1c01b879500a1 0x10463580fd0222) (w 0x4aa009c001001a 0x1c74213874b104a 0x4a00cc29f0486 0x6412d811118ee)) (q (w 0x1440c8193001a 0x45fb8f6d0142 0x1e1c4c481728027 0x1b640f390330e06) (w 0x38407580670036 0x3ad403c807b0026 0x172440e8a3d0452 0x64c40781dd02a2))) (q (q (w 0x144058bf71032 0xc013804118d6 0x632009c00d0002 0x4c08889470eaa) (w 0x1040088c6b1022 0x37cc0008027001a 0x3c53188170006 0x82c0e480a88027)) (q (w 0x6612d80050326 0x40cc331842709c5 0x26043c0868f008e 0x8e000800511ce) (w 0x2bc3cf86690d1d 0x1b64819871311a2 0x6e00080050036 0x1c2400d80790031)))))) (q (q (q (q (q (w 0x96c05980ed0046 0x3db404e8935053a 0x138405080111022 0x3c41180270b92) (w 0x2fdc40c8193101e 0xccc002880b0002 0x7740098821093e 0x3c53188170006)) (q (w 0x4681e800c801f 0x4cc15681f91579 0x78c032805f0022 0x4600680010172) (w 0x1e6c1f68eb51031 0x6a40be88111bde 0x5440028015018e 0x3c03f880b03ba))) (q (q (w 0xc013800d0022 0x2b140b5827c8027 0xccc40e81930452 0x4c4078bf71032) (w 0x44405800f00fe 0x14001801f004e 0xcc2001c00d0002 0x43c04b400f949a)) (q (w 0x1cdc06c8035098a 0x4600680010cba 0x4002810d00ed 0x4e024800320e2) (w 0x134c7b082b509f1 0x8400580df0272 0x13400e825b01b2 0x197439b80090202)))) (q (q (q (w 0x203c00680770022 0x4001857b029e 0x207400288190326 0x41c2008c00320e2) (w 0x202c00980110182 0x8a400740118006 0x124025881d01c2 0x3e4058001000a)) (q (w 0x20440f680491039 0x1672009c49f000a 0x1cac0c788e715aa 0x207200ac92709f2) (w 0x2c1b0801502ae 0x204c00986210012 0x96c4058005001e 0x20640c980688013))) (q (q (w 0xb4096825b0012 0x203c001880b000a 0x205c60088210666 0xc07b80030022) (w 0x1e0019071000e 0x26006800102dd 0x12440880391039 0x23e44de89eb0b4a)) (q (w 0x64c393872d1032 0x89c4108ad11a1a 0x22c28e87b90012 0x202c40d90711802) (w 0x14016825b101e 0x1e0038003001a 0x1c013804d20e1 0xe00180f70006))))) (q (q (q (q (w 0xa8400b400781ae 0x26006800319e2 0x3e063800720e1 0x64c2d1803d0b0d) (w 0x2064410881d1eda 0x138440588171022 0xc01f800f000a 0x142440e40118b92)) (q (w 0x4e3dc88111032 0x10c01788131016 0x240078003007e 0x1e1c5164015800a) (w 0x3d4052834916ce 0x15c00581930aea 0x3a5c06a81651032 0x1c00680011016))) (q (q (w 0x5400280091be2 0x2e001803f001e 0x2c40980150021 0x2c030844a8017) (w 0x2062005c0030012 0x26f43dc88111dca 0x18400140118ece 0x205c008833e802f)) (q (w 0x140048df1000e 0x5400785831026 0x5c225800b002e 0x2600390710012) (w 0x26004800714c5 0x24003810b20e1 0xfec11584cc800f 0x1ef441e883f1072)))) (q (q (w 0x36c0de80051062 0x5dc13d80331026 0xfc0068001000e 0x2f246f880130006) (w 0x36c002800f20e2 0x9ec019881301ae 0x34000800702ee 0xc06b8a630006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h94 h95 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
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
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573715 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3956,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1130,Z2040,Z2787⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,(R Z1311 u30 30),Z2205,(R Z3015 u114 114)⟩,⟨(R Z561 u79 79),(R u94 Z1528 94),(R Z2326 u125 125),Z3521⟩,⟨(R Z827 u79 79),(R u98 Z1840 98),Z2604,Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3979 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1186,Z2059,(R u127 Z2849 127)⟩,⟨⟨Z396,Z4137,Z396,Z396⟩,Z1369,Z2230,(R (R Z3122 u123 123) u128 128)⟩,⟨Z615,(R u94 Z1548 94),Z2361,Z3579⟩,⟨Z960,(R Z1901 u97 97),Z2647,Z3860⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4049,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1222,Z2109,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4165,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1404,Z2257,(R (R Z3203 u30 30) u64 64)⟩,⟨(R u94 Z700 94),(R u98 Z1735 98),Z2381,Z3661⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),(R Z2695 u114 114),Z3903⟩⟩,⟨⟨⟨Z275,Z4073,Z275,Z275⟩,Z1262,(R u98 Z2157 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z512,Z1438,Z2276,Z3335⟩,⟨Z795,Z1791,Z2466,Z3724⟩,⟨(R Z1070 u81 81),Z2005,Z2742,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3963 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),Z2044,Z2794⟩,⟨⟨Z345,Z4121,Z345,Z345⟩,(R u82 Z1323 82),(R Z2217 u123 123),Z3085⟩,⟨Z585,(R u94 Z1533 94),Z2332,Z3539⟩,⟨(R u82 Z907 82),Z1866,(R (R Z2620 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,Z1191,Z2068,Z2859⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,(R Z1388 u95 95),Z2235,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z650,Z1623,Z2365,Z3615⟩,⟨(R Z964 u81 81),(R u34 Z1916 34),Z2665,Z3864⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4055,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1226,(R Z2116 u97 97),(R u61 Z2917 61)⟩,⟨(R u65 Z450 65),Z1423,Z2262,(R u94 Z3223 94)⟩,⟨Z715,Z1746,(R u127 Z2420 127),Z3683⟩,⟨Z1023,(R (R Z1982 u47 47) u55 55),Z2700,Z3912⟩⟩,⟨⟨⟨Z287,Z4077,Z287,Z287⟩,Z1271,(R u98 Z2163 98),Z2978⟩,⟨Z522,Z1442,Z2304,Z3395⟩,⟨Z815,(R Z1796 u97 97),Z2479,Z3759⟩,⟨(R u18 Z1083 18),Z2009,(R Z2750 u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3969 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,Z2051,(R Z2805 u114 114)⟩,⟨⟨(R Z351 u79 79),Z4127,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u94 (R u82 Z1331 82) 94),(R Z2221 u123 123),(R (R Z3096 u59 59) u64 64)⟩,⟨Z596,(R u94 Z1538 94),Z2342,Z3559⟩,⟨Z924,Z1886,Z2632,Z3829⟩⟩,⟨⟨⟨Z175,Z4038,Z175,Z175⟩,Z1211,Z2091,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4157,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1392 u95 95) u123 123),Z2241,(R u63 (R u61 Z3138 61) 63)⟩,⟨Z654,(R (R Z1631 u31 31) u64 64),Z2370,Z3619⟩,⟨Z970,(R u98 Z1936 98),Z2681,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1230,(R u34 Z2134 34),Z2946⟩,⟨Z472,Z1427,Z2268,Z3317⟩,⟨Z777,Z1777,Z2435,Z3697⟩,⟨Z1053,Z1988,(R u61 Z2720 61),Z3916⟩⟩,⟨⟨⟨Z300,Z4105,Z300,Z300⟩,Z1280,(R (R Z2191 u47 47) u59 59),Z2995⟩,⟨Z542,(R u61 Z1465 61),Z2311,Z3452⟩,⟨Z819,(R u98 Z1826 98),(R Z2486 u128 128),Z3763⟩,⟨(R u82 Z1108 82),Z2014,Z2755,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3975 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1180 u95 95),Z2055,(R u127 Z2841 127)⟩,⟨⟨Z384,Z4131,Z384,Z384⟩,(R (R Z1363 u31 31) u59 59),Z2226,Z3117⟩,⟨Z604,(R u94 Z1542 94),Z2356,Z3572⟩,⟨Z950,Z1893,Z2643,Z3848⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z1215,Z2100,Z2901⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,Z2253,Z3177⟩,⟨(R Z666 u79 79),Z1649,Z2377,Z3637⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z2691,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4067,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1234,(R u98 Z2148 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z498,Z1432,Z2272,Z3325⟩,⟨Z791,Z1781,(R (R Z2460 u47 47) u64 64),Z3716⟩,⟨Z1063,Z1994,Z2733,Z3923⟩⟩,⟨⟨⟨Z316,Z4111,Z316,Z316⟩,Z1288,Z2197,Z3003⟩,⟨Z554,(R u94 Z1481 94),Z2320,Z3493⟩,⟨Z823,(R u98 Z1836 98),Z2525,Z3773⟩,⟨(R u82 Z1115 82),Z2020,(R Z2778 u50 50),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3958,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1135,Z2041,Z2788⟩,⟨⟨Z333,Z4118,Z333,Z333⟩,(R u82 Z1316 82),Z2207,(R Z3016 u114 114)⟩,⟨(R Z563 u79 79),(R u94 Z1529 94),(R Z2327 u125 125),Z3524⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),(R (R Z2615 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3980 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,Z2060,(R u127 Z2850 127)⟩,⟨⟨Z399,Z4138,Z399,Z399⟩,Z1370,Z2231,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z616,(R u94 Z1551 94),Z2362,Z3596⟩,⟨Z961,(R Z1903 u97 97),Z2652,Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4050,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1223,(R Z2112 u97 97),(R Z2910 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1406,Z2258,Z3220⟩,⟨(R u94 Z703 94),(R u98 Z1736 98),(R u127 Z2411 127),Z3665⟩,⟨(R u82 Z1011 82),Z1958,(R Z2696 u114 114),Z3906⟩⟩,⟨⟨⟨Z276,Z4074,Z276,Z276⟩,Z1264,(R u98 Z2158 98),Z2965⟩,⟨Z515,Z1439,(R u61 Z2284 61),Z3337⟩,⟨Z796,Z1792,Z2468,Z3733⟩,⟨(R Z1072 u81 81),Z2006,Z2745,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3964 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1155 u31 31) u55 55),Z2045,Z2799⟩,⟨⟨(R Z347 u79 79),Z4122,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u94 (R u82 Z1325 82) 94),Z2218,(R (R Z3092 u59 59) u64 64)⟩,⟨Z588,(R u94 Z1534 94),Z2333,Z3540⟩,⟨(R u82 Z910 82),(R Z1877 u33 33),Z2621,Z3823⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,Z1192,Z2076,Z2872⟩,⟨⟨Z403,Z4154,Z403,Z403⟩,(R (R Z1389 u95 95) u123 123),Z2236,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z651,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2367,Z3616⟩,⟨(R Z965 u81 81),(R u34 Z1918 34),Z2678,Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4056,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1227,Z2117,(R u61 Z2918 61)⟩,⟨(R u65 Z452 65),Z1424,Z2265,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u94 Z716 94),Z1751,(R u127 Z2422 127),Z3684⟩,⟨Z1038,(R (R Z1983 u47 47) u55 55),(R u61 Z2709 61),Z3913⟩⟩,⟨⟨⟨Z288,Z4078,Z288,Z288⟩,Z1273,Z2166,(R Z2990 u50 50)⟩,⟨Z528,Z1444,Z2306,Z3399⟩,⟨Z816,(R Z1798 u97 97),(R Z2482 u128 128),Z3760⟩,⟨(R u18 Z1089 18),Z2010,(R Z2751 u125 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3970 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1176 u95 95),Z2052,(R u127 Z2834 127)⟩,⟨⟨(R Z352 u79 79),Z4128,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u94 (R u82 Z1332 82) 94),(R Z2222 u123 123),Z3111⟩,⟨Z597,(R u94 Z1539 94),Z2343,Z3560⟩,⟨Z935,Z1887,Z2633,Z3830⟩⟩,⟨⟨⟨Z176,Z4039,Z176,Z176⟩,Z1212,Z2093,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1393 u95 95) u123 123),Z2242,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z663,(R u94 Z1643 94),Z2371,Z3620⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z2682,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1231,(R u34 Z2137 34),Z2947⟩,⟨(R Z483 u2 2),Z1428,Z2269,Z3321⟩,⟨Z788,Z1778,(R (R Z2456 u47 47) u64 64),Z3704⟩,⟨Z1057,Z1989,Z2727,Z3917⟩⟩,⟨⟨⟨Z303,Z4108,Z303,Z303⟩,(R Z1282 u81 81),(R (R Z2193 u47 47) u59 59),Z2997⟩,⟨Z546,(R (R Z1468 u30 30) u31 31),Z2313,Z3458⟩,⟨Z820,(R u98 Z1827 98),(R Z2487 u128 128),Z3764⟩,⟨(R u82 Z1109 82),Z2016,Z2767,(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z3976 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1181 u95 95),Z2056,(R u127 Z2843 127)⟩,⟨⟨Z388,Z4132,Z388,Z388⟩,(R (R Z1364 u31 31) u59 59),Z2227,(R (R Z3118 u123 123) u128 128)⟩,⟨Z612,(R u94 Z1545 94),Z2357,Z3575⟩,⟨Z951,Z1894,(R Z2644 u123 123),Z3849⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,Z1216,Z2102,Z2904⟩,⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1399,Z2254,(R u61 Z3182 61)⟩,⟨(R Z670 u79 79),(R (R Z1657 u95 95) u128 128),Z2378,Z3639⟩,⟨(R u82 Z1007 82),(R u98 Z1944 98),Z2692,Z3900⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4068,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R u98 Z2151 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R Z506 u66 66),Z1433,Z2273,Z3327⟩,⟨Z792,Z1782,Z2462,Z3719⟩,⟨Z1064,Z1999,Z2736,Z3924⟩⟩,⟨⟨⟨Z319,Z4112,Z319,Z319⟩,(R u18 Z1296 18),Z2198,Z3004⟩,⟨Z558,Z1490,(R Z2323 u125 125),Z3495⟩,⟨(R Z824 u79 79),(R u98 Z1837 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2021,Z2781,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3959,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),Z2042,Z2789⟩,⟨⟨Z336,Z4119,Z336,Z336⟩,(R u94 (R u82 Z1319 82) 94),Z2209,(R Z3017 u114 114)⟩,⟨(R Z564 u79 79),(R u94 Z1530 94),(R Z2328 u125 125),Z3525⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1850,(R (R Z2616 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4019,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2063,(R u127 Z2852 127)⟩,⟨⟨Z400,Z4139,Z400,Z400⟩,Z1375,Z2232,(R u63 (R u61 Z3126 61) 63)⟩,⟨Z617,(R u94 Z1552 94),Z2363,Z3613⟩,⟨Z962,Z1905,Z2653,Z3862⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4053,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,(R Z2114 u97 97),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1413,Z2259,(R u94 Z3221 94)⟩,⟨(R u94 Z705 94),(R u98 Z1739 98),(R u127 Z2414 127),Z3670⟩,⟨(R u82 Z1012 82),Z1959,(R Z2697 u114 114),Z3908⟩⟩,⟨⟨⟨Z282,Z4075,Z282,Z282⟩,Z1265,(R u98 Z2160 98),Z2966⟩,⟨Z516,Z1440,(R Z2298 u47 47),Z3339⟩,⟨Z797,(R Z1794 u97 97),Z2472,Z3756⟩,⟨(R Z1074 u81 81),Z2007,(R Z2747 u125 125),Z3931⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3965 u15 15) u79 79),Z88,Z88⟩,Z1156,Z2046,(R Z2802 u114 114)⟩,⟨⟨(R Z348 u79 79),Z4123,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1328 82),(R Z2219 u123 123),(R (R Z3093 u59 59) u64 64)⟩,⟨Z594,(R u94 Z1535 94),Z2339,Z3542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,Z2624,Z3826⟩⟩,⟨⟨⟨Z173,Z4034,Z173,Z173⟩,Z1202,(R Z2089 u33 33),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z404,Z4155,Z404,Z404⟩,(R (R Z1390 u95 95) u123 123),Z2239,(R u63 (R u61 Z3136 61) 63)⟩,⟨Z652,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2368,Z3617⟩,⟨(R Z966 u81 81),(R u34 Z1922 34),Z2679,Z3869⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1228,(R u34 Z2122 34),(R u61 Z2919 61)⟩,⟨Z455,Z1425,Z2266,(R u127 Z3260 127)⟩,⟨(R u94 Z717 94),Z1763,(R u127 Z2425 127),Z3686⟩,⟨(R Z1048 u17 17),(R (R Z1984 u47 47) u55 55),Z2710,Z3914⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4103,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1274,Z2170,Z2992⟩,⟨Z532,Z1446,Z2307,Z3417⟩,⟨Z817,Z1799,(R Z2484 u128 128),Z3761⟩,⟨(R u82 Z1103 82),Z2011,(R Z2752 u125 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z3971 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1177 u95 95),Z2053,(R u127 Z2837 127)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,(R u82 Z1334 82),Z2223,Z3112⟩,⟨Z598,(R u94 Z1540 94),Z2344,Z3561⟩,⟨Z948,Z1888,(R Z2641 u123 123),Z3831⟩⟩,⟨⟨⟨Z184,Z4040,Z184,Z184⟩,Z1213,Z2094,Z2897⟩,⟨⟨(R u1 Z421 1),Z4159,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,Z2250,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z664,(R u94 Z1644 94),Z2374,Z3632⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z2683,Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1232,Z2140,Z2948⟩,⟨Z486,Z1429,Z2270,Z3323⟩,⟨Z789,Z1779,(R (R Z2458 u47 47) u64 64),Z3706⟩,⟨Z1058,Z1990,Z2729,Z3918⟩⟩,⟨⟨⟨Z306,Z4109,Z306,Z306⟩,(R Z1285 u81 81),(R (R Z2195 u47 47) u59 59),Z2998⟩,⟨Z547,(R u94 Z1478 94),Z2315,Z3488⟩,⟨Z821,(R u98 Z1828 98),Z2488,Z3765⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2017,Z2768,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z3977 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2057,(R u127 Z2846 127)⟩,⟨⟨Z391,Z4135,Z391,Z391⟩,(R (R Z1366 u31 31) u59 59),Z2228,(R (R Z3119 u123 123) u128 128)⟩,⟨Z613,(R u94 Z1546 94),Z2358,Z3577⟩,⟨Z952,Z1898,(R Z2645 u123 123),Z3854⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4046,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1217,Z2103,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1400,Z2255,(R u61 Z3183 61)⟩,⟨(R Z694 u30 30),(R u34 Z1723 34),Z2379,Z3641⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),Z2693,Z3901⟩⟩,⟨⟨⟨Z244,Z4069,Z244,Z244⟩,Z1238,(R u98 Z2152 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z509 u66 66),Z1436,Z2274,Z3328⟩,⟨Z793,Z1789,Z2463,Z3721⟩,⟨Z1065,Z2002,Z2738,Z3925⟩⟩,⟨⟨⟨Z329,Z4113,Z329,Z329⟩,(R u18 Z1297 18),Z2200,Z3007⟩,⟨(R Z559 u79 79),(R (R Z1499 u95 95) u125 125),Z2324,Z3496⟩,⟨(R Z825 u79 79),(R u98 Z1838 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3784⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2031,Z2782,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u31 31) u55 55),Z2043,Z2793⟩,⟨⟨Z342,Z4120,Z342,Z342⟩,(R u82 Z1322 82),Z2211,Z3071⟩,⟨Z565,(R u94 Z1532 94),Z2329,Z3536⟩,⟨(R u82 Z906 82),Z1852,(R (R Z2619 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨Z139,Z4022,Z139,Z139⟩,Z1190,Z2064,Z2855⟩,⟨⟨Z401,Z4140,Z401,Z401⟩,Z1381,Z2233,(R u63 (R u61 Z3127 61) 63)⟩,⟨Z618,Z1606,Z2364,Z3614⟩,⟨Z963,(R u34 Z1910 34),Z2655,Z3863⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4054,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1225,(R Z2115 u97 97),Z2912⟩,⟨(R u65 Z449 65),Z1421,Z2261,(R u94 Z3222 94)⟩,⟨(R u94 Z713 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2416 127),Z3680⟩,⟨Z1021,(R (R Z1979 u47 47) u55 55),(R Z2699 u114 114),Z3909⟩⟩,⟨⟨⟨Z283,Z4076,Z283,Z283⟩,Z1268,(R u98 Z2161 98),Z2977⟩,⟨Z520,Z1441,Z2303,Z3375⟩,⟨Z814,(R Z1795 u97 97),Z2474,Z3758⟩,⟨Z1076,Z2008,(R Z2748 u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3966 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1159,Z2047,(R Z2804 u114 114)⟩,⟨⟨(R Z350 u79 79),Z4124,(R Z350 u79 79),(R Z350 u79 79)⟩,(R u82 Z1329 82),(R Z2220 u123 123),(R (R Z3094 u59 59) u64 64)⟩,⟨Z595,(R u94 Z1536 94),Z2341,Z3543⟩,⟨Z917,Z1881,Z2630,Z3828⟩⟩,⟨⟨⟨Z174,Z4035,Z174,Z174⟩,Z1210,(R Z2090 u33 33),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,(R Z1391 u123 123),Z2240,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z653,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2369,Z3618⟩,⟨(R Z967 u81 81),(R u98 Z1932 98),Z2680,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1229,(R u34 Z2125 34),(R u61 Z2930 61)⟩,⟨Z471,Z1426,Z2267,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z719,(R Z1769 u33 33),(R Z2430 u79 79),Z3688⟩,⟨Z1051,Z1986,(R u61 Z2717 61),Z3915⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4104,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1277,Z2179,Z2994⟩,⟨Z541,Z1447,Z2309,Z3439⟩,⟨Z818,(R u34 Z1811 34),(R Z2485 u128 128),Z3762⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2013,Z2753,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3972 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1179 u95 95),Z2054,(R u127 Z2840 127)⟩,⟨⟨Z378,Z4130,Z378,Z378⟩,Z1341,Z2224,Z3113⟩,⟨Z599,(R u94 Z1541 94),Z2345,Z3566⟩,⟨Z949,Z1892,(R Z2642 u123 123),Z3832⟩⟩,⟨⟨⟨Z185,Z4041,Z185,Z185⟩,Z1214,Z2096,Z2898⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,Z2252,(R u61 Z3149 61)⟩,⟨(R Z665 u79 79),(R u94 Z1646 94),Z2375,Z3635⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z2690,Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1233,(R u98 Z2145 98),Z2958⟩,⟨Z497,Z1430,Z2271,Z3324⟩,⟨Z790,Z1780,(R (R Z2459 u47 47) u64 64),Z3708⟩,⟨Z1059,Z1993,Z2732,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z310,Z4110,Z310,Z310⟩,(R Z1286 u81 81),(R (R Z2196 u47 47) u59 59),Z3001⟩,⟨Z548,(R u94 Z1479 94),Z2317,Z3491⟩,⟨Z822,(R u98 Z1829 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3769⟩,⟨(R u82 Z1114 82),Z2019,(R Z2776 u50 50),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z3978 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1184,Z2058,(R u127 Z2847 127)⟩,⟨⟨Z395,Z4136,Z395,Z395⟩,(R (R Z1367 u31 31) u59 59),Z2229,(R (R Z3120 u123 123) u128 128)⟩,⟨Z614,(R u94 Z1547 94),Z2359,Z3578⟩,⟨Z953,(R Z1900 u97 97),(R Z2646 u123 123),Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4048,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1218,Z2106,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1401,Z2256,(R u61 Z3185 61)⟩,⟨(R Z695 u30 30),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2380,Z3642⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R Z2694 u114 114),Z3902⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4070,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1260 u17 17),(R u98 Z2154 98),(R Z2963 u125 125)⟩,⟨(R Z510 u66 66),Z1437,Z2275,Z3333⟩,⟨Z794,Z1790,Z2465,Z3722⟩,⟨Z1069,Z2003,Z2739,Z3928⟩⟩,⟨⟨⟨Z330,Z4114,Z330,Z330⟩,(R u18 Z1303 18),Z2203,Z3010⟩,⟨(R Z560 u79 79),(R u94 Z1527 94),(R Z2325 u125 125),Z3517⟩,⟨(R Z826 u79 79),(R u98 Z1839 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3786⟩,⟨Z1129,Z2039,Z2783,Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
