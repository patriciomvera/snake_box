import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 120410416455883) (lf 1117020816129196200)) (node (node (lf 43433863536647) (lf 117659421818926) (lf 43433863536647) (lf 43433863536647)) (lf 3288670225) (lf 114912858284177) (lf 1099011914909499570)) (node (lf 47832446984211) (lf 100617327796375) (lf 118211594469526) (lf 3277079)) (node (lf 53328528777233) (lf 4228341807) (lf 1843297) (lf 3490127))) (node (node (node (lf 13355786375) (lf 1179664) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 7315628109) (lf 1941613)) (node (node (lf 82209907429036952849055752) (lf 123157785346106) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1466419) (lf 50033618231379) (lf 2039929)) (node (lf 1253401) (lf 3825541145) (lf 66526426767385) (lf 3326245)) (node (lf 434217) (lf 1745101) (lf 123709823778976) (lf 3408225))) (node (node (node (lf 1138699) (lf 119856968712216) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 43435743043599) (lf 62129722695729)) (node (node (lf 1204243) (lf 128657222615126) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 133605361344659) (lf 1990875)) (node (lf 50031738724379) (lf 32439015923739) (lf 1810525) (lf 3326259)) (node (lf 10847144912192706764806) (lf 118210990497927) (lf 128108608643271) (lf 3342697))) (node (node (node (lf 13624500363) (lf 131951865233436) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 53331750412361) (lf 1085497268139327664)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622741) (lf 16443416725) (lf 3162371)) (node (lf 1286173) (lf 499771) (lf 123709890977997) (lf 3473729)) (node (lf 7046766631) (lf 15638012103) (lf 66528037642281) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 96216999387271) (lf 102266795671606) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 132506252353741) (lf 66528306159669)) (node (lf 100615582834835) (lf 828762948696850582) (lf 53332287348821) (lf 3277083)) (node (lf 6509830169) (lf 4094107697) (lf 53332555735073) (lf 3359063))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 1053937981860438154) (lf 15906480331) (lf 7315742765)) (node (node (lf 97317584773263) (lf 133053390143546) (lf 97317584773263) (lf 97317584773263)) (lf 32439284424723) (lf 50033618214931) (lf 66527500640313)) (node (lf 101715094462601) (lf 101717107974297) (lf 51133398278171) (lf 3162411)) (node (lf 1482921) (lf 56630687899719) (lf 194621209395299) (lf 3539297))) (node (node (node (lf 2885902347) (lf 131951596797976) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 12322848423038629232654) (lf 1657386792527921200)) (node (node (lf 3422773267) (lf 123159932829786) (lf 3422773267) (lf 3422773267)) (lf 1089973376486105234) (lf 1089990970819895442) (lf 1794235)) (node (lf 10404368996933625331722) (lf 11584834533905444192282) (lf 53332555816989) (lf 3473719)) (node (lf 100616656707719) (lf 127008023044231) (lf 127558852821158) (lf 3457387))) (node (node (node (lf 112709673787531) (lf 1490998) (lf 112709673787531) (lf 112709673787531)) (lf 96768768688294) (lf 62127843434513) (lf 64329148424243)) (node (node (lf 117108257235091) (lf 133056611369066) (lf 117108257235091) (lf 117108257235091)) (lf 9002857885867424759956) (lf 48934106587159) (lf 3260675)) (node (lf 121508719730837) (lf 499757) (lf 123709890928797) (lf 3178821)) (node (lf 11879653543) (lf 15638012041) (lf 136905372803303) (lf 3539315)))) (node (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 10994736881380184383498) (lf 1053962173263995018) (lf 1630361895557480490)) (node (node (lf 113811198697607) (lf 123157516910646) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849681) (lf 123709085524113) (lf 8121131061)) (node (lf 118209782161559) (lf 3825655861) (lf 53332287348761) (lf 3178785)) (node (lf 123705863938201) (lf 1441185969646010416) (lf 12986944728738600452128) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 128652524994576) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 14027432077) (lf 132507057873101)) (node (node (lf 114910844559497) (lf 123159127523406) (lf 114910844559497) (lf 114910844559497)) (lf 11289668611578937106450) (lf 120410953392339) (lf 1693419987324829752)) (node (lf 720660063086346376) (lf 136901614297241) (lf 12765570287405265141786) (lf 3359023)) (node (lf 30239724216359) (lf 56630687883271) (lf 16242262243) (lf 3359079))) (node (node (node (lf 10403029131) (lf 100066027552796) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 114363102478534) (lf 132507057856689)) (node (node (lf 10403094675) (lf 133055537627226) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 6241853525) (lf 7852499005)) (node (lf 120407060603019) (lf 12550824107) (lf 6510321749) (lf 3391803)) (node (lf 127005338427527) (lf 1646665) (lf 127008761233574) (lf 3285391))) (node (node (node (lf 112711552868493) (lf 1785946) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 53331750363153) (lf 1666395090623021106)) (node (node (lf 117108525703317) (lf 136355683172466) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 52232641470535) (lf 3449251)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 1008927827197264028) (lf 3342661)) (node (lf 12416589993) (lf 58829174317131) (lf 136904835915945) (lf 3375481)))) (node (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 7315497035) (lf 15772442795)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 1080961229026328744) (lf 8265082710607389065360) (lf 134706483601589)) (node (lf 963853893275631750) (lf 8120639543) (lf 53332287332377) (lf 3178789)) (node (lf 123156108116120) (lf 1441184869865881632) (lf 15101296848) (lf 3391835))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 8707854109071898132620) (lf 131957302050988)) (node (node (lf 7674638247921714299016) (lf 136353267253326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617462112403) (lf 133604958691475) (lf 16712106168)) (node (lf 828750302635262088) (lf 1116994424628740264) (lf 14698569931) (lf 3522863)) (node (lf 56628540203047) (lf 118211393167559) (lf 1612345848116297798) (lf 3506535))) (node (node (node (lf 11476787339) (lf 119857237147676) (lf 11476787339) (lf 11476787339)) (lf 11142112670088899674126) (lf 113813011087502) (lf 132506990739632)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 16443416787) (lf 208914994659388)) (node (lf 981870491076804746) (lf 1548349) (lf 6510321693) (lf 3350935)) (node (lf 1035927981128999046) (lf 5973352521) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 918828892453732493) (lf 1966192) (lf 918828892453732493) (lf 918828892453732493)) (lf 7583703087) (lf 132505178595533) (lf 134706483716275)) (node (lf 954862087519248530) (lf 11437260579116744491030) (lf 12617996333166656798742) (lf 3383707)) (node (lf 18143888220177) (lf 516155) (lf 6510338127) (lf 3359055)) (node (lf 15637749897) (lf 58829174300683) (lf 136904835670185) (lf 3473785))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (lf 58827831877675) (lf 129206509478091) (lf 1117024664621220008)) (node (node (lf 9961593089371192508422) (lf 123156980039726) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7583703081) (lf 132506252353743) (lf 2007157)) (node (lf 47832446984199) (lf 828762948696850582) (lf 14430126230) (lf 3293463)) (node (lf 6509830173) (lf 4228309039) (lf 53332690018385) (lf 3244369))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 6241755149) (lf 7584194667)) (node (node (lf 114908697059469) (lf 126456320278586) (lf 114908697059469) (lf 114908697059469)) (lf 32439284441139) (lf 63227757764691) (lf 66528306077785)) (node (lf 48932092846089) (lf 8120639529) (lf 103972048106303450790821912) (lf 3162407)) (node (lf 434221) (lf 14228750536) (lf 1859683) (lf 3440993))) (node (node (node (lf 1812062219) (lf 123155503644696) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 12322848423588720623686) (lf 62129722499121)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 1089990970954121427) (lf 1990843)) (node (lf 50031738707987) (lf 11584834534455804051498) (lf 53332555817045) (lf 3359031)) (node (lf 100617059377319) (lf 127008023109831) (lf 128108608643239) (lf 3359083))) (node (node (node (lf 7453250302387237781643) (lf 133051376877596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524477583) (lf 62127843434569) (lf 1990771)) (node (node (lf 1220629) (lf 133056342933606) (lf 1220629) (lf 1220629)) (lf 16443187381) (lf 1098999269653364884) (lf 3187075)) (node (lf 85837127663781805736280084) (lf 4094124085) (lf 123709890977949) (lf 3506497)) (node (lf 3825606697) (lf 13490512009) (lf 13282160193960348811304) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 120410416439435) (lf 1630362445917470794)) (node (node (lf 113809185431687) (lf 113261912113206) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849709) (lf 123709085556881) (lf 7852679253)) (node (lf 118207768879251) (lf 101167352037526) (lf 66526426882133) (lf 3293467)) (node (lf 6509830161) (lf 4094107681) (lf 53332287299617) (lf 3408215))) (node (node (node (lf 13355901063) (lf 119856431841296) (lf 13355901063) (lf 13355901063)) (lf 1053944578930204810) (lf 13758980237) (lf 7584194637)) (node (node (lf 97316510998665) (lf 136351925076026) (lf 97316510998665) (lf 97316510998665)) (lf 63225878470707) (lf 63227757748243) (lf 1693419988130267224)) (node (lf 101715094446217) (lf 136901614297269) (lf 12765570287955625001034) (lf 3244331)) (node (lf 1482925) (lf 56630687948871) (lf 133606435250403) (lf 3162467))) (node (node (node (lf 5033385995) (lf 133051108442136) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 114912858300615) (lf 1657386792527724592)) (node (node (lf 5570256915) (lf 126458467762266) (lf 5570256915) (lf 5570256915)) (lf 1089973376620322962) (lf 1089990970954113170) (lf 133056612221114)) (node (lf 102814874558611) (lf 12685107379) (lf 6241869909) (lf 3522871)) (node (lf 127005875314855) (lf 963883583378350214) (lf 1044962122311188646) (lf 3539307))) (node (node (node (lf 95118293049483) (lf 1523770) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688270) (lf 62128917192781) (lf 1666395641519816786)) (node (node (lf 99516339626131) (lf 136355146301546) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 52232775721031) (lf 3293443)) (node (lf 6936696433977169445004) (lf 499741) (lf 123709890863261) (lf 3195205)) (node (lf 12416524455) (lf 1044949476249747592) (lf 132506789404873) (lf 3309941)))) (node (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 1679437) (lf 15906726059)) (node (node (lf 783705509597364358) (lf 126456051843126) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030833297) (lf 132505178546321) (lf 13724918087124272185396)) (node (lf 118209782145171) (lf 66524279136309) (lf 66526426882121) (lf 3244321)) (node (lf 123705863938193) (lf 1441185969646010400) (lf 12986944728738332016672) (lf 3539287))) (node (node (node (lf 110511187370119) (lf 131951059927056) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 15906611405) (lf 132507057873069)) (node (node (lf 114910844690577) (lf 126457662455886) (lf 114910844690577) (lf 114910844690577)) (lf 11289920813158069854226) (lf 133605092925651) (lf 136905641238713)) (node (lf 828750302635278484) (lf 136901614280857) (lf 121510733439179) (lf 3408175)) (node (lf 56628003282983) (lf 12027664488512367419398) (lf 1892455) (lf 3408231))) (node (node (node (lf 11476770955) (lf 102265050841116) (lf 11476770955) (lf 11476770955)) (lf 26941189349415) (lf 936862535504150670) (lf 132507057660081)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 7852466261) (lf 7315628093)) (node (lf 120409073885339) (lf 12550824091) (lf 53332555767837) (lf 3473723)) (node (lf 127005875298439) (lf 5436416071) (lf 1908841) (lf 3375473))) (node (node (node (lf 918820095555379338) (lf 1835104) (lf 918820095555379338) (lf 918820095555379338)) (lf 3288719405) (lf 62128917192721) (lf 16443662563)) (node (lf 117110136316053) (lf 11437260579666835947558) (lf 52232641470487) (lf 3482023)) (node (lf 8117414155484147122316) (lf 103916332548252) (lf 995415378645057692) (lf 3162439)) (node (lf 15637815465) (lf 58829979623499) (lf 136905372803273) (lf 3408249)))) (node (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (lf 129204227498123) (lf 5167996941) (lf 129207851638955)) (node (node (lf 44532435656719) (lf 113262180548666) (lf 44532435656719) (lf 44532435656719)) (lf 1080961229026328720) (lf 8855378520966094717072) (lf 136905641074869)) (node (lf 963870386017198226) (lf 66524279136281) (lf 66526963769417) (lf 3195173)) (node (lf 123156108116112) (lf 178126521466952) (lf 15101296800) (lf 3490139))) (node (node (node (lf 756688309946753158) (lf 102264782405656) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315365933) (lf 1695823) (lf 130307833036972)) (node (node (lf 7674638256168252850316) (lf 119861129461846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945179827) (lf 133605361377491) (lf 136905574121656)) (node (lf 1269787) (lf 1116994424494424216) (lf 14698569883) (lf 3211569)) (node (lf 56628003266567) (lf 127007486189767) (lf 1612345848116297766) (lf 3539303))) (node (node (node (lf 13624270987) (lf 123155772080156) (lf 13624270987) (lf 13624270987)) (lf 11142112670088899641358) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 14295916693) (lf 208914457788476)) (node (lf 981886983818403986) (lf 4094124085) (lf 6241820701) (lf 3375425)) (node (lf 1035927981531652230) (lf 7047094345) (lf 66527500755017) (lf 3482023))) (node (node (node (lf 1171471) (lf 1982578) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 114912858316945) (lf 134706483585203)) (node (lf 1237015) (lf 101717107957927) (lf 12617996332616565440534) (lf 3244303)) (node (lf 2214830105) (lf 516151) (lf 6376087639) (lf 3408207)) (node (lf 8560118009301034123400) (lf 58829979607051) (lf 1117024664621465800) (lf 3539321))))) (node (node (node (node (node (lf 141838208024582) (lf 3416479) (lf 141838208024582) (lf 141838208024582)) (lf 32438747488267) (lf 113813212455051) (lf 1925227)) (node (node (lf 96216999387275) (lf 131953073193006) (lf 96216999387275) (lf 96216999387275)) (lf 7583703057) (lf 123709085573265) (lf 8121131123)) (node (lf 10256632912558071889926) (lf 101167352135846) (lf 14430027926) (lf 3162395)) (node (lf 2214797329) (lf 4228358201) (lf 53332555800657) (lf 3162451))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 837765199746654346) (lf 14027432139) (lf 62129722712109)) (node (node (lf 88520417992841) (lf 128655343566906) (lf 88520417992841) (lf 88520417992841)) (lf 63225610018867) (lf 63228026200147) (lf 66528306077753)) (node (lf 84122774184073) (lf 8120639513) (lf 1794139) (lf 3211559)) (node (lf 160532187676712) (lf 1630279) (lf 63229100089443) (lf 3490145))) (node (node (node (lf 2885804043) (lf 126454038577176) (lf 2885804043) (lf 2885804043)) (lf 11879686285) (lf 12322848423588720623630) (lf 62129454063665)) (node (node (lf 3422740499) (lf 133055269191766) (lf 3422740499) (lf 3422740499)) (lf 837769598330101906) (lf 981902380739747986) (lf 1925339)) (node (lf 50031738707979) (lf 11584834534455804051482) (lf 53332555817037) (lf 3408183)) (node (lf 96218610196615) (lf 118211393151111) (lf 128108608413863) (lf 3391851))) (node (node (node (lf 86321394720907) (lf 136349911810076) (lf 86321394720907) (lf 86321394720907)) (lf 96218744414351) (lf 62128917192783) (lf 64329148555347)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 12685058197) (lf 1761367) (lf 3195139)) (node (lf 85837127663781805736280076) (lf 4094124061) (lf 121510733455517) (lf 3522881)) (node (lf 7046832169) (lf 15638077641) (lf 13282196222757367775272) (lf 3424627)))) (node (node (node (node (lf 9799024774) (lf 3539325) (lf 9799024774) (lf 9799024774)) (lf 10994520702001000833034) (lf 129206509461643) (lf 1630362445917470762)) (node (node (lf 113811198713999) (lf 117659958689846) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 132505178579089) (lf 7852679221)) (node (lf 100615582834823) (lf 100617260679318) (lf 53332287348809) (lf 3490077)) (node (lf 10625756950164750401552) (lf 4094042145) (lf 12986944728738600517712) (lf 3424599))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 1053944579064422538) (lf 14832771277) (lf 7584194605)) (node (node (lf 114910844559501) (lf 117661569302606) (lf 114910844559501) (lf 114910844559501)) (lf 63225610002451) (lf 63228026183699) (lf 1693419988130267192)) (node (lf 101715631349897) (lf 101717107875993) (lf 12765570287955625000986) (lf 3309867)) (node (lf 12081004712) (lf 47834057990151) (lf 15705358563) (lf 3309923))) (node (node (node (lf 5033517067) (lf 136349643374616) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 114912858267791) (lf 1657386792259289136)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 6241820755) (lf 7852630109)) (node (lf 120407060603027) (lf 12685107371) (lf 6241869901) (lf 3211577)) (node (lf 100617059360903) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3244397))) (node (node (node (lf 95118293082253) (lf 1687630) (lf 95118293082253) (lf 95118293082253)) (lf 96768768655502) (lf 53331750395921) (lf 1666395641519816754)) (node (node (lf 117108525670547) (lf 133057014022256) (lf 117108525670547) (lf 117108525670547)) (lf 31339772796967) (lf 52232775720983) (lf 3350935)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 1008927827197329612) (lf 3227973)) (node (lf 11342766217) (lf 1663051) (lf 132506789404841) (lf 3342709)))) (node (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 5436448843) (lf 130307900137643)) (node (node (lf 927820697673220230) (lf 128655075131446) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030800529) (lf 132506252353681) (lf 136905641320661)) (node (lf 118209782145159) (lf 3825655849) (lf 66526426882073) (lf 3293473)) (node (lf 123705863905425) (lf 1441185969645944864) (lf 12986944727638820388896) (lf 3211609))) (node (node (node (lf 92919001391241) (lf 136349106503696) (lf 92919001391241) (lf 92919001391241)) (lf 3020251149) (lf 14832738445) (lf 132507057627309)) (node (node (lf 6493974569610265067656) (lf 128656685744206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289920815357093109778) (lf 118211795902611) (lf 16712106216)) (node (lf 828746454143238280) (lf 136901614182553) (lf 14832853203) (lf 3440943)) (node (lf 56628540153895) (lf 12027736546106405347334) (lf 57731273482279) (lf 3424615))) (node (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (lf 26941189349391) (lf 114363102478478) (lf 132506789224625)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 7852204085) (lf 7852499029) (lf 208914994790492)) (node (lf 120409073868947) (lf 12550758555) (lf 6510321741) (lf 3506491)) (node (lf 819750800968704134) (lf 5973286983) (lf 66528037642343) (lf 3408241))) (node (node (node (lf 918828891648401546) (lf 1884262) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719401) (lf 101553310987325458780586000) (lf 16443662515)) (node (lf 117110136348821) (lf 11437260579666835947542) (lf 12617996333166656897094) (lf 3514795)) (node (lf 8117414157133615890572) (lf 103916332482716) (lf 6510338139) (lf 3211591)) (node (lf 12416524425) (lf 58829979639883) (lf 136905372803241) (lf 3424633)))) (node (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 6241787981) (lf 15772246187)) (node (node (lf 44533509398543) (lf 117660227125306) (lf 44533509398543) (lf 44533509398543)) (lf 1080961229026295952) (lf 8855446076609772716176) (lf 136355885498580)) (node (lf 963870386017198214) (lf 3825639449) (lf 53332287234073) (lf 3227941)) (node (lf 123156108083344) (lf 1679561) (lf 123709823778976) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 113259898847256) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 44535523139655) (lf 131957301805228)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816485367955) (lf 120410953375891) (lf 16712007864)) (node (lf 32437539397651) (lf 1531963) (lf 14698504347) (lf 3162419)) (node (lf 56628540137479) (lf 113812943986823) (lf 1612345848116068390) (lf 3211625))) (node (node (node (lf 11476885643) (lf 126454307012636) (lf 11476885643) (lf 11476885643)) (lf 11142112669538808283150) (lf 53331750412365) (lf 132506990543024)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 16443482325) (lf 778303)) (node (lf 981886983818403978) (lf 4094124077) (lf 6241755165) (lf 3408193)) (node (lf 3288670247) (lf 7047159881) (lf 66527500754985) (lf 3506545))) (node (node (node (lf 43433863553039) (lf 2031736) (lf 43433863553039) (lf 43433863553039)) (lf 3288702993) (lf 123709085573321) (lf 16309182643)) (node (lf 47830433718279) (lf 101717107957911) (lf 118211661586583) (lf 3490065)) (node (lf 53328528777241) (lf 516143) (lf 6376087631) (lf 3440975)) (node (lf 1400875) (lf 12175328513094859710474) (lf 1117024664621465768) (lf 3187075))))) (node (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 120410282221707) (lf 59930565173323)) (node (node (lf 113809185431691) (lf 136351119769646) (lf 113809185431691) (lf 113809185431691)) (lf 91882494582086001678942224) (lf 132505178595473) (lf 66528306159701)) (node (lf 10256777027746147745798) (lf 101167352135830) (lf 118211594469526) (lf 3244315)) (node (lf 53328528744465) (lf 4228325425) (lf 53332555800609) (lf 3293523))) (node (node (node (lf 13355835527) (lf 102264245534736) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430763) (lf 14832738507) (lf 7315742797)) (node (node (lf 97316511015049) (lf 131953878499386) (lf 97316511015049) (lf 97316511015049)) (lf 63225878454323) (lf 63228026216531) (lf 66528305946681)) (node (lf 101715631349911) (lf 94300641405253634983526424) (lf 51133398278219) (lf 3309863)) (node (lf 1417385) (lf 47834058006599) (lf 194621209362531) (lf 3514795))) (node (node (node (lf 5033287691) (lf 128653061865496) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 12322848423588720590862) (lf 1657386792527921232)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 1089971177462849682) (lf 1089988771796639890) (lf 1925307)) (node (lf 10404224881745549475850) (lf 11584834534455803985946) (lf 6510321755) (lf 3424567)) (node (lf 127005338443943) (lf 127007486173319) (lf 127558852821190) (lf 3441003))) (node (node (node (lf 95117487743115) (lf 1425454) (lf 95117487743115) (lf 95117487743115)) (lf 792729753094504590) (lf 53331750412305) (lf 64329148555315)) (node (node (lf 99516071190675) (lf 131957099724906) (lf 99516071190675) (lf 99516071190675)) (lf 16443220149) (lf 52232775721043) (lf 3227907)) (node (lf 121506572181645) (lf 499765) (lf 121510733389981) (lf 3547567)) (node (lf 7046897705) (lf 14027399305) (lf 13282196226605859799080) (lf 3473779)))) (node (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 10994736874783114616842) (lf 1053955576194228362) (lf 1630362445917274154)) (node (node (lf 113811198697611) (lf 119858981978166) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849705) (lf 132506252353737) (lf 8121131093)) (node (lf 118207768879239) (lf 1515577) (lf 66526963769431) (lf 3522845)) (node (lf 88521223381137) (lf 3825606689) (lf 12986944728738600517664) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 126453501706256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 15906513101) (lf 13429734148749316948012)) (node (node (lf 114909770817673) (lf 119860592590926) (lf 114909770817673) (lf 114909770817673)) (lf 63225878437907) (lf 12470512453668838203410) (lf 1693419988130136120)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 12765570287955624935450) (lf 3326251)) (node (lf 1368103) (lf 56630151012359) (lf 16242229475) (lf 3342691))) (node (node (node (lf 9597722763) (lf 1277980) (lf 9597722763) (lf 9597722763)) (lf 8707709976289488486540) (lf 113813078204559) (lf 132507057856721)) (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 5704933397) (lf 7852630077)) (node (lf 102814874558603) (lf 12685107355) (lf 6241869853) (lf 3359035)) (node (lf 127005875364007) (lf 1035945575462789254) (lf 127558852591782) (lf 3309933))) (node (node (node (lf 112710479126669) (lf 1753174) (lf 112710479126669) (lf 112710479126669)) (lf 96218677297294) (lf 62128917192777) (lf 1666395641519685682)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 48934106488855) (lf 3416479)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 1008927827197329564) (lf 3293509)) (node (lf 15637749927) (lf 50033081294923) (lf 136904835915977) (lf 3252619)))) (node (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 6241755211) (lf 15772442827)) (node (node (lf 927837190347636870) (lf 131953610063926) (lf 927837190347636870) (lf 927837190347636870)) (lf 797232803100295312) (lf 8855446076609906966728) (lf 136905641320629)) (node (lf 819738705199775878) (lf 3825655833) (lf 66526963769429) (lf 3326241)) (node (lf 88521156264080) (lf 1441185969377509408) (lf 123709890896033) (lf 3359067))) (node (node (node (lf 110511187435657) (lf 1245208) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 15906480269) (lf 131957302051020)) (node (node (lf 7674566190327676371080) (lf 133054732320846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816619602099) (lf 120410819158163) (lf 136905574121656)) (node (lf 828750302635278472) (lf 833265998702641304) (lf 14832853195) (lf 3457327)) (node (lf 30239724199943) (lf 12027736550504451858438) (lf 57731273252903) (lf 3457383))) (node (node (node (lf 10403045515) (lf 117658213859356) (lf 10403045515) (lf 10403045515)) (lf 11142112670088899674150) (lf 114363102445710) (lf 132506990739664)) (node (node (lf 12013723795) (lf 128657893703776) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 14832804051) (lf 208914994790460)) (node (lf 120409073868939) (lf 846779546229620890) (lf 53332555702301) (lf 3522875)) (node (lf 1035923583082487942) (lf 7047028807) (lf 62129454243913) (lf 3441009))) (node (node (node (lf 918828892453707914) (lf 1917034) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719377) (lf 123709085573325) (lf 134706483716307)) (node (lf 954862087250813074) (lf 11437260579666835849238) (lf 12617996333166656897046) (lf 3547567)) (node (lf 1318945) (lf 103915929829532) (lf 6510338135) (lf 3162443)) (node (lf 15637881001) (lf 50033081278475) (lf 132506789159081) (lf 3449251)))) (node (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 7315529805) (lf 1062978719843958954)) (node (node (lf 44533509529617) (lf 119859250413626) (lf 44533509529617) (lf 44533509529617)) (lf 1080961228892078224) (lf 1728595) (lf 134706416484532)) (node (lf 963870385950048390) (lf 8120639541) (lf 66526963769369) (lf 3309861)) (node (lf 368681) (lf 1745097) (lf 15101198496) (lf 3375457))) (node (node (node (lf 900812294652502150) (lf 117657945423896) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 44535523106831) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619585683) (lf 133605092909203) (lf 1990891)) (node (lf 32437539397643) (lf 33539064487979) (lf 990912328639266970) (lf 3309875)) (node (lf 10847144907794660253702) (lf 127008023060679) (lf 1612345298024710182) (lf 3309929))) (node (node (node (lf 13624369291) (lf 128653330300956) (lf 13624369291) (lf 13624369291)) (lf 97318524510375) (lf 62127843434573) (lf 132506722107568)) (node (node (lf 14161436819) (lf 128658296356966) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 14832803989) (lf 25636356158)) (node (lf 981886983751221386) (lf 4094124061) (lf 123709890978005) (lf 3440961)) (node (lf 3825541159) (lf 14027399367) (lf 66528037642313) (lf 3539313))) (node (node (node (lf 43433863536651) (lf 102266258800686) (lf 43433863536651) (lf 43433863536651)) (lf 7583703085) (lf 132505178595529) (lf 133605898215603)) (node (lf 47832447000599) (lf 101717107859607) (lf 14430126278) (lf 3211543)) (node (lf 2214830097) (lf 4228341815) (lf 6376054863) (lf 3457359)) (node (lf 32438747504683) (lf 12175328519691929477130) (lf 1080992019110232232) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208a479c4bb09fd 0x110a411c28504f2 0x115247ac4650af2 0x3247bc45907be) (w 0x20443d848f9821e 0x1cd63fb873491f7 0x175446e48fd8f6a 0x147c42248ff91aa)) (q (w 0x1d6a481c5d51203 0x147c42449059022 0x24a483c8ef11b2 0x11ec22a490980b2) (w 0x1bcc3fc490b811a 0x1d92486c7b70d5a 0x147c41b47658dee 0x239448088d4921f))) (q (q (w 0x24463fb87f49203 0x245635689138ebe 0x1fdc3eb4917872e 0x2466356864d0fea) (w 0x1cc248dc5ab0b8d 0x1fdc3d1491d9022 0x1aaa3fac7f50f47 0x8c006491f8baa)) (q (w 0x1be440786de9243 0x249640887f09247 0x1e7c493c811101d 0x24ae2c989298dbe) (w 0x247c2dc88fb0fe1 0x20443a7492d8baa 0x21e423988208e9f 0x1dbc3ce871e925f)))) (q (q (q (w 0x1eda498c39b034a 0x24d62df89338de6 0x1b7c493c9270fe1 0x24143984937923e) (w 0x249649287428e63 0x180a486c90d0b75 0x7bc301493987ca 0x24f601184569277)) (q (w 0x203c49fc8110fa5 0x250e1ce84109283 0x251623d84810745 0x251e08482c3060d) (w 0x1bf24a4c4050745 0x87c13746fd8f4e 0x25360dc82569297 0xe5a4a7c91d0fa5))) (q (q (w 0x206436f495184f2 0x219c10f886a92a7 0x255e087850492ab 0x25661bc837b1111) (w 0x256e439857510e1 0x21ac4aec20704b1 0xde443f495f90ce 0x1aa4326487f86fa)) (q (w 0x1cf63fe873c92c3 0x258e0d282b30e32 0x18024b2c31905e5 0x11424b3c3e10b8a) (w 0xe424b4c479080a 0xf7c282496b86c2 0x1ec649f87b092db 0xf7c1e684790745))))) (q (q (q (q (w 0xb1616b82c492df 0x1db24b8c74f0eb5 0x73c2e449738fde 0x25de2f486bc92eb) (w 0x25e640188050f41 0x20024bdc4830b3d 0xde41ca497d8df2 0x26063d387a492ff)) (q (w 0x26162c889838ec6 0x205c3bfc7db0efd 0x2626247859e930f 0x1d1a3c0c7a70f01) (w 0x20143ae46f18de2 0x15ec438498b9006 0x5340a8800c931b 0x52c0a7800c931f))) (q (q (w 0x264e40887969323 0x1bd43aa49958f3e 0x1d464028750932f 0x227a4cbc9970f35) (w 0x20024ccc991131e 0x11f41d1499b9326 0x267e1e18450933b 0x1b7a4cec5611339)) (q (w 0x1bcc39b4815902a 0x574005815a9343 0x57623b83a282b7 0x268e436857f10dd) (w 0x1aba3a1c8110e85 0x1d0c3ad49a59226 0x26a63fb878c934f 0x1f7a3c4c8110f11)))) (q (q (q (w 0x205a4d5c64d0dee 0x1cde36f87370fb6 0x1bdc39c49ad84b6 0x26c60e7830c935f) (w 0x22624d9c50f10f9 0x2236448888d0a1e 0x23724dac8051005 0x1c6a448c8910632)) (q (w 0x26de0d2874d0ffe 0x1bd637a87a50b21 0x1c824dcc7690735 0x9ba376c1a50dda) (w 0x9ba390c21d011e 0xdec43449bb80ae 0x26fe2bb8872937b 0x324e0c9830729))) (q (q (w 0x12f428149c3843a 0x271e205800c938b 0x1e7c4e4c8110ef1 0x1e6640287989397) (w 0x129c43849cd8f16 0x115a4e8c87b139f 0x1cd43a349d3811e 0x1d1e18786b88e6b)) (q (w 0xb9426f816901f1 0x114402d809282d3 0x56c03142e588ae 0x1df24eac4270ac2) (w 0x263443749d78fee 0x27660e785ce931b 0x1844edc1cf04dd 0x23c22b8455079e)))))) (q (q (q (q (q (w 0xe54482880e93bb 0x24161b5880f8dbe 0x1c8643587210019 0x274636486c313a1) (w 0x219a4efc36b10bd 0x90413449e186fa 0x278e241828b0cba 0xc9a4f2c5d50b79)) (q (w 0x26fc43749b7936e 0x279e2d28876937f 0x169446b49e990f6 0x27b616d80f893d7) (w 0x23c4f7c21d04d5 0x27ce25a850293e3 0x197432c83e50c01 0xb7433a82c893eb))) (q (q (w 0x20663d388188ceb 0x27de08482bf060d 0x221a4fcc6f30fb1 0x2322440c8810a1e) (w 0x18f24fdc85b0a9e 0xe8424e49fd885e 0x20443e149ff873e 0x280e1e384569403)) (q (w 0x28161b28207068d 0x1f92503c277072d 0x16405a47e58fee 0x24fc3e14a0980a6) (w 0x20443f047c38c92 0x18ea505c75b1023 0x197c32c8a0d885e 0x2846300865e941f)))) (q (q (q (w 0x27d431d839d085e 0x28560f882969427 0x285e36c898b0725 0x286e2ac8a1986d6) (w 0x22c50ec0870019 0x1b740c18a1a943f 0x288650088009437 0x20443e94a238c16)) (q (w 0x1f8c4028744944b 0x25f64be87e0944f 0xaac1b2866d0db2 0x28ae0fb83ea9453) (w 0x1fca516c7f10d61 0x1fce35686d5136a 0x6b2517c23d0359 0x1ff43704a3183e2))) (q (q (w 0x69400287191467 0x28de1008209146b 0x1f8a51cc68510f9 0x20443f84a3b900a) (w 0x13b417a4a3d8cda 0x1bbc3f887450d5e 0x1b743f087e30df2 0xbd449286ae89db)) (q (w 0x13b433784f309ce 0x9c432e44ed8dba 0x1bbe103825c89e7 0x1d163f188050f65) (w 0xe523f0c31911d5 0x9dc1b082590e62 0x1b8400247e38dba 0xf7c1e746e18dc6))))) (q (q (q (q (w 0x165628f85948dc7 0x115a51fc9b50fa9 0x1a143374a418056 0x116437184549487) (w 0x291611e822a8dc7 0x29261378a4784da 0x292e18b83191099 0x221e4558207110d)) (q (w 0x21e2526c26f10cd 0x11fc1d14a4f8c46 0x294e06a800c94a3 0x1b6237bc6f70ead) (w 0x16fa3abc55906ca 0x1d3c4004a558372 0x2966379874894af 0x13b252dc40908b1))) (q (q (w 0xc641cb44ed8d0a 0x11cc13d864c94bb 0x1de649f877894bf 0x21b2379c6f30ec1) (w 0x102449fc8730af2 0x1bcc3ec4a6192b6 0xbd23ecc3970de7 0xfaa531c393134e)) (q (w 0x1f6c3e44a658ba6 0x9aa3edc7530f93 0x9aa533c23f0486 0x29643db4a6983d2) (w 0x296615583448f6f 0xd1a535c2070c1d 0x1f12536c60f0fb6 0x1f6c30647c5900a)))) (q (q (q (w 0x136426347db868e 0x29c623f845694df 0x962539c6f70685 0x1ff43c2494f929e) (w 0x1ff43bb47858ed2 0x26762af899c8eef 0x166253ac59b0b3e 0x9dc4194a778906)) (q (w 0x94413c8833910a 0x20ce4118832910b 0x141253cc6230db5 0x112c2824a7b8772) (w 0x140c1d184d70b32 0x188c3254a7d94f6 0x1fde3fb87b494ff 0xe8a540c3c308b1))) (q (q (w 0xb42294a838ac2 0xee42284a85804a 0x2a260d5829e950f 0x195c32e81f30c01) (w 0x2a361e285069517 0x1cd617b873504ad 0xc32547c62109e5 0x69c19d4a918542)) (q (w 0x2a5626b83a29527 0x1ad435e82e30d3d 0x2a0e2af8a82952f 0xa6e14e81a70535) (w 0xbda14ec6dd0fb5 0x1ad23edc5bd0f6e 0x17fa54cc5d30d06 0x2a6e35a86b903ee))))))) (q (q (q (q (q (q (w 0x2a7632687b10b79 0x1b6a54fc1f30d79 0x1f243074a239446 0x57623e815c9543) (w 0x1142551c9a104b1 0x26ac39c4aa58906 0x26ae0f581d68e73 0x1b6a553c30d060e)) (q (w 0x1da237cc6f91002 0x1da61cd80051466 0x28ce15182a91469 0x2aa628184d70b35) (w 0xa72555c48f0745 0x10b42cd4aad840e 0xc3c1824aaf8b3e 0xe601c83a29563))) (q (q (w 0x15c24e0c9c10b1d 0x1f722b7c56f0742 0x102422845718f4e 0x1ad40fb86b88fbb) (w 0x44c08a800c9567 0x2ade15c8306956b 0x249e36f89270d5d 0x24a42c74ab98d0a)) (q (w 0x2aee3cc88129253 0x151c55ec6df0a56 0xfdc3b44abf8aea 0xf7c2e743ef87de) (w 0x92c0d643f787ca 0x2b0e1b583929583 0x126a4d2c9a50725 0xe7c2cc859b0326)))) (q (q (q (w 0x10cc31d4ac58742 0x18441a08670958f 0x14ac37c87969593 0x138e27e84e28df3) (w 0xfa3cbc6230c15 0x7d4010c02107c6 0x2b362f4865e9597 0x11d41cd89730f05)) (q (w 0x12a4250876888eb 0x9c42e9865e8953 0xc941cb86b10f07 0x2aae2448aaa92e7) (w 0x197c32b8247158d 0x2b4610a81ac959f 0x2b4e0e881c7001a 0x2b5636286bf0991))) (q (q (w 0x14ba56bc3c30a0d 0x29a41374ad98a8e 0x17c02b845494d3 0x14b44ca858e95b7) (w 0x15c62b887a495bb 0x1e962eb846f0c8d 0x1e363c687a30b1d 0x17223d1c06500c5)) (q (w 0x164a56fc1cb0bda 0x7a40eb4ae188c2 0x1b7c40c879095c7 0x2b9640986de9033) (w 0xc2a573c5591251 0x2bae0e48ae9865a 0x204a576c5471251 0x200e36f8803100a))))) (q (q (q (q (w 0x1dc41cd48058daa 0x204e40086d68ee3 0x16e2577c98b0db5 0x1e423d8c6470f62) (w 0x1bdc40d47918f4e 0xd2636f834915e3 0x206c3a5c7670e95 0x140a579c6df05ea)) (q (w 0x114257ac4ff0056 0x1ab257bc455004e 0x8c22c4af9861e 0xd12546ca8d078a) (w 0xac22c4afb86ca 0x2bfe2418af695fb 0x2c0657a83cd09fd 0xf3a581c3a509fd))) (q (q (w 0x192a582c45115ee 0xa40eb4b0788ca 0x1662584c305060e 0x1b7a585c433085e) (w 0xcbc0d649419282 0x2c3e2ea85b8961b 0x17c42e481eb0d79 0x2c4e0e585c89623)) (q (w 0x6b23b6c76d0735 0x28fc36a4b158666 0xb41e54b178c8e 0x2c6e2e38b198b92) (w 0x174258ec3c70ba1 0x1ad249dc5c71276 0x9422b4b1f8bd2 0x5742018b049643)))) (q (q (q (w 0x7bc2ff4b238746 0x2c9e34186d8964b 0x16423b7c76f0735 0xe6a4e5c4451396) (w 0x1e9c3cd47858f0a 0x2bc657886de8f37 0xd12594c5d30b71 0x275c3da4af195e2)) (q (w 0x1b7c55d852c8f6b 0x2aee1d5844293af 0x3247ac3ab11e9 0xf0c27f4b2b81ae) (w 0x2cbe2f48656965b 0xc324c3c9870dbd 0xa41824b319356 0x34c4f64b33860e))) (q (q (w 0x2cd608589f293db 0x2b62575c10d15d5 0xde44b54ad98aea 0x25961bd896492d7) (w 0x257a562c5691589 0x15ac4ea495f90fe 0x2cde2ba8aec93ab 0x1256ec57515b9)) (q (w 0x1b9400246eb8dd6 0x1b9e37380048dcb 0x692002c6e90009 0x1c6c0d246e98e32) (w 0x1c6e38e81a48e33 0xe6a0d2c71f0349 0x206c36f439b8ed6 0x1b7e40b86de8e3b)))))) (q (q (q (q (q (w 0x1c3a386c7a70e19 0x1ff43d5470f8ece 0x1d9e3fe87728e3f 0x1c8a382c7fd0e09) (w 0x1ff439447238ffa 0x1b963ff86e48e53 0xe6a38cc7ff0e31 0x1fbc373439b8ffe)) (q (w 0x1c6e3f7871a8dcf 0x123b5c7ef0ed9 0x1e7438140058fa2 0x1c2e3ce870a8e07) (w 0x1e1a38ac79d0e29 0x1e74375476d8f3a 0x1dbe3ce876e8dd7 0x1cba38bc7590e2d))) (q (q (w 0x1d643a0472f8eb2 0x1d660f789668e83 0x27521c0c3811409 0x1c4ee4773886a) (w 0x144c285876e8f0f 0x1e9e21385988f3b 0x6b23d5c3a508a1 0xfd455d47d1847e)) (q (w 0x91c0d38a108fdf 0x1ffe54587fd8c76 0x1ab240bc14115f5 0x1fc432486d70712) (w 0x2b9449189f9136a 0x7c0eb481b8dbe 0x27561af839292cf 0x24c24eec4330cb9)))) (q (q (q (w 0x17744984a0587b2 0x3645534a118bb6 0x248c3ad4abb8012 0x2ce64a0864a95f7) (w 0x2c1259dc6f30c95 0x1d2c17a4b3d8802 0x2d0602d8410967f 0x18ea5a1c45708a2)) (q (w 0x2d1632b865f048e 0x1bb25a3ca210f2d 0x1a5458f4b4986d2 0xd84379897e9697) (w 0x2d3e3cc8ae4969b 0x16725a8caef0729 0x1641144b538326 0x2cee59d839496ab))) (q (q (w 0xe5a5abca3f0dad 0x244c3584b5995f6 0x6bc2e74b5b872e 0x24c25afc5d316bb) (w 0x17a45674b618406 0x18841388b5096c7 0x2d462f486570cbe 0x141a59cc6231671)) (q (w 0x26d43d94b658792 0x2da63b2839296cf 0x1ee24cdc99b0a59 0xeac2dc852b0f36) (w 0x2bec1c94b6b87ea 0x1b6c310865c96db 0x266c36c4b6f84e2 0x1ab25b8c3650282))))) (q (q (q (q (w 0x181c36a431b8636 0x2dce4da852b0cd6 0xe6640687650731 0x16c00383cf08ad) (w 0x14b25bbc41116eb 0x19a636c88170cd2 0x2b9440087510f32 0x205e0a083651246)) (q (w 0x325bcc0ff09ed 0x1a0c3354b7b804a 0x1efe3b787be96fb 0x1f3a5bfca3b0cd5) (w 0x178a3e7c62f0ede 0x2dc25c0c7190f7a 0x18ac4984b718a9e 0x25043234b838c5a))) (q (q (w 0x2e1e2f48b1a970b 0x19a25c4c49f0a05 0x1932334c54f0282 0x2aea5c5c3970de6) (w 0x174c32b4abb81be 0x2af61fa8abc971b 0x6b21dbc015076d 0xe4a5c7c2950526)) (q (w 0x78c3564b918312 0x1b525c9c5e10c9a 0x127c27f4b958c46 0x2e662958b97874a) (w 0x141427f80d90991 0x18be3e6862e9737 0xefc3e6c5eb0b8d 0x2e7e1df85c6973b)))) (q (q (q (w 0x2e861f083df0cad 0xede22283b70885 0xeb427c80110891 0x2e8e0888504875b) (w 0x2e9620e84170885 0x13d427c80c7095d 0xbbe17782b0895f 0x111c221804707fd)) (q (w 0x2e9e21580b687ff 0x14125b2c11516c9 0x105c3054ba9874a 0x1bb43e04bab8842) (w 0x25e64bc858e975b 0x260c2c74baf8db2 0x1a145ca4bb18726 0x7ee01a81fa972b))) (q (q (w 0x17225d9c9ed0269 0x16e25dac5d107c2 0xf242824b8d971a 0x2ee61e083a2976f) (w 0x325ddc75b072d 0x3825dec10f0216 0xc8c4b54bbf81ca 0x2bec4bf4bc18506)) (q (w 0xeac27a4bc386c2 0x2f1e35386d8978b 0x2e0c19182830721 0x1b6c36c86910d1e) (w 0x2f2e31586469793 0x2f361cf83df1735 0x2f3e1cf83bf1735 0x2f461ce85eb1689)))))))) (q (q (q (q (q (q (q (w 0x19ba5e9c0fb1711 0xb041824bd5893e 0x2f662aa877097af 0x2f6e2b385650745) (w 0xc3c5eec6830d6d 0x1d944da83930db2 0x116c2c887a90f42 0x1cac1074b5196a2)) (q (w 0x17a45a84bdf8e36 0x1bd637a895296a3 0x7525f0c7bf0bc9 0x2f8e2e485c7005a) (w 0xc3418582d70591 0x2f9e187839697cb 0xe8a5f4c30f0d6d 0x17bc2e34beb8be6))) (q (q (w 0x2e7e2f78b9e97db 0x16325dbc115176d 0x2a5a5f7c5510a12 0x17a458f8bf189ba) (w 0xe7c2f98a9697e7 0x2fde19a81ac97eb 0xc2a5fcc3610725 0x25fa5fdc5050b8a)) (q (w 0x1dc05c4bfd86c2 0xe7c1f28a9697ff 0x1ba4394820c9803 0x20543f2866a9807) (w 0xc32603c5a5180b 0xcac35c4c09857e 0x3036173869e9817 0x4da607c32f0d79)))) (q (q (q (w 0x10943d34c11806a 0x2d365a6864c9827 0x30562ff81a90d3d 0x6b260bc3611381) (w 0x129c5e24c19856e 0x302a40cc819178b 0x2c445f14c0b8d2e 0x2d461b08b509837)) (q (w 0x2d260ec3310d71 0x16ac5cf4c1f80da 0x16a438f86e8973f 0x1c7e1f687aa8b53) (w 0x14aa334c3650cd1 0x1e244c984f50e3e 0x1eae1e185c68e3f 0xa1e14387190e75))) (q (q (w 0x1cee1e2893d0a09 0xe8a49ec08708b1 0x1ddc1fe4c2189b2 0x17a40eb43fd9372) (w 0x14445bc4c238bea 0x1af41988c1a96f3 0x2fde1998bf69837 0x309634682a50cd9)) (q (w 0x13dc27a80190769 0xe7c1dc8b9a984f 0x30ae15083069853 0x382616c11315ad) (w 0x1a1436c4c2f81d2 0x1fd63fa858e9863 0xe6c00d87750765 0xa0c37647758b76))))) (q (q (q (q (w 0x6d42dd4c3384fe 0xbb435641b58bba 0x1c7e253871e8bbb 0x3261ac2cf12c5) (w 0x115261bc15502ae 0xe942dc4c3987da 0x1dbc3f586929877 0x30f61f084508fd7)) (q (w 0x30fe25f81130a05 0x1142620c4290cad 0x11e45284c438806 0x11fc2f98b4494a3) (w 0x2a1a623c3a3188b 0x35c1624c4988fe 0x140c35c86810d86 0x312e0f8865e858b))) (q (q (w 0xf0c4cf8b4108ad 0x3136310865a9683 0x313e1ce83b91685 0x2d123fec4290ff9) (w 0x1ff45454c419882 0x2d0c1f08b448ffb 0x11fc1ce86c10d7e 0x2a562138a9498a3)) (q (w 0x2d12629c5e90f55 0x10042dc8c558ba6 0x315e22b8455074a 0x298a62cc3db0b71) (w 0x82c3084a638556 0x316e0e98b1c8417 0x31760e983c70b9d 0xf0c28280d91659)))) (q (q (q (w 0x318617181ac98bf 0x17c4631c3350d79 0x2fb61dd8bec98cb 0x1bb2633c1e903a9) (w 0x19141cb4c698466 0x24443ad85930d62 0x254c40a89231302 0x31ae1de84568c8b)) (q (w 0x13d2636c4a709ed 0x1a144d24c6f894e 0xee425f84fe934b 0x14ac4e684fa98e3) (w 0x31ce0548908939b 0xac463ac7410ee1 0xad639e82b498ef 0xd1a3c5cb7f0f15))) (q (q (w 0x1edc2dc4b7f8dee 0x13746064c7985ea 0x1a443478b8298f7 0x31fe215807498fb) (w 0x1ab2640c1410a59 0x3640064c839122 0xf142824c858052 0x1ba43948210990f)) (q (w 0x305e2a38c169913 0x322e1b585591381 0x2cda646c3251131 0x26145fe4c8f8a3e) (w 0x11ec20849858a8e 0xd9436d4c9188b2 0x177c2f08b829927 0x2bbe5778bfc992b)))))) (q (q (q (q (q (w 0x1152379c6f314fd 0xc945d84c97811e 0xdb40d64bb18a3e 0xd9c1c94c9986de) (w 0xb5436c4c9b863e 0x1ba264ec3670726 0xe8a64fc27304ea 0x16642b5c56b0ad2)) (q (w 0xd6c18e83929943 0x9cc13a81a49947 0x329e201890a994b 0x98e012826318cd) (w 0x9aa633c08904d9 0xa2c13546538ca6 0x32ae04784589953 0x32b653481d904dd))) (q (q (w 0x28b2657c1c70b91 0x10942084cb18f12 0x3ac0a5816e9967 0x9e42ea8b5a996b) (w 0x5c4068817496b7 0x32e60f781d8996f 0x1d265dc1c704d1 0x32f60b6816f0492)) (q (w 0x32fe06a80570019 0x13fa660ca4910cd 0xe8c258893f0896 0x213a661c95b137e) (w 0x35400681511436 0x1a0c26e830f0a7e 0x175443e8a9b0d7a 0x21d44f487b10ba6)))) (q (q (q (w 0x13fc2818b2d074a 0x21dc3118cc3151a 0x21e425886c50d82 0x11ec24084870746) (w 0x256c49f89bf08b6 0x294c29f447b90e6 0x115426e80871437 0x24fc4cf895b1536)) (q (w 0x330e4df850315ea 0x1ec2662c4dd1535 0x169451c892d0b06 0x21ea2c1c87d0baa) (w 0x188c2c18cc78d82 0x332636288768b07 0x21d4439895b0b06 0x26fc23d893f133e))) (q (q (w 0x13fc66183a510f2 0x160e1d1847b137e 0x534661c365109d 0x188c103800d053a) (w 0x2bdc56d886b13d2 0x1b2436088770276 0x21d44ad86c50a7e 0xa764df893f133e)) (q (w 0x81c53c8a210c19 0x21dc4f483650c46 0x1b2436286c110d6 0xd945564a2192b6) (w 0xe0452b8a78955b 0x28844274a5786ca 0x219c14e854117b6 0x21d44ad85831216))))) (q (q (q (q (w 0x24fc23d8879133e 0x24fc4df8a87137e 0x21c22a429d88f6 0x114a2c1c47b127e) (w 0x1832543c3c50116 0x26bc3e28259151e 0x81c2dc87bb0f66 0x21ac43b89e90ba6)) (q (w 0x14fc36486c5159e 0x267c43a86dd0d82 0x114422a807b074a 0x2a3e4ad89bf127e) (w 0x1d4c31089331719 0x21dc4f48381155a 0x213c4ad86c50d82 0x4ec0aa814d10d6))) (q (q (w 0xe940468867151e 0x12f414e845108aa 0x24fc4cf887512b6 0x3214ec9bf08f6) (w 0x26fc543829d0b06 0x115a14ec47b127e 0x29322c1c3c50116 0x184465c81fd040e)) (q (w 0x1ecc28187c50226 0x1b245a28c5710d6 0xf0c43a86c113d2 0x21dc20083ed08ae) (w 0x160c00684bd14c2 0x24fc14e840b08f6 0x13fa3a9c9bf12b6 0x3425e8753089e)))) (q (q (q (w 0x102c4df847b0b06 0x1d4e49f895b053a 0x32b2543cab5137d 0x6e443386c9148e) (w 0x2a1c2df8869035e 0x1e5c3e385030fee 0x3425e86c113d2 0xf0c1e2844f10ea)) (q (w 0x102c1f689bf074a 0x1d4c43c893f12b6 0x1d4e14e8a6110ee 0x32523c4bd09fd) (w 0x11ec4df8a470b06 0xa7449f895b0816 0x317c006429d8ea6 0x26fc5468a1a88f7))) (q (q (w 0x26fa2c1c95b127e 0x26d453c475389fe 0xc3c63c4a1b8f42 0x28e435a86b90ba6) (w 0x21ac1558a290d06 0x213c43d89e90d92 0x21a42a08bdb0d82 0x140c07d8a870b06)) (q (w 0xee41d2895b0dba 0x160e4df893f0ea6 0x28e435c830f0725 0x1d944da87570d06) (w 0xd9436e87bb0f66 0x2a1e5f886b4948f 0x260422d8595106d 0x21a44058acf0222))))))) (q (q (q (q (q (q (w 0x1754514875710f2 0x174c543887d1472 0x15041d28a470b72 0xee45ed884f0302) (w 0x21cc4ad89bf127e 0x27a443d829d1042 0x1b04364886b0a06 0x16564ad89bf0ea6)) (q (w 0x38c405c68309c5 0x1c3440081630eae 0x21e43aa874f12de 0x9bc4338a210702) (w 0x16cc52385bf035e 0x24fc4df83c5074a 0x21ac1b286c110f6 0x20840c0895b0d92))) (q (q (w 0x140c4398559053a 0x17402b89e9109e 0x1b0409d815115b6 0x26fc2c185950a7e) (w 0x1d4c43b895b127e 0x33c405875681c7 0x315c3d98503136a 0xd94511862310f2)) (q (w 0x113c22583ed0ab2 0xe061dc84010746 0x32f2227c26d10cd 0xe0442780ed033a) (w 0x14f429b886b13d2 0x3459a86c90d82 0x38c200840b0746 0x26fc3a983c50772)))) (q (q (q (w 0xa74439895b127e 0x305454d40e390ee 0x28943234381952e 0x28e42ea866b0b07) (w 0x244006459590fa 0x1d4e433870d811e 0x165425885b30701 0x208423988770c46)) (q (w 0x27a443c8873053a 0x26fc4ad84bb10f6 0x11423aac0e3093e 0x16543aa83b91802) (w 0x24fc43c84730c46 0x21dc14e882110e6 0x12ec4f4887b093e 0x38c4ad8539137e))) (q (q (w 0x1d5623f84508b2b 0x1fdc4af87830b71 0x1d5e3e587c7135e 0x81c3ab86210c19) (w 0x23c02788670872 0x2bdc1d2807b001a 0xe8c23c845108aa 0x14e443585951892)) (q (w 0x21dc49f86c90a6a 0x12ec4f484b1097a 0x38e4df895b01c6 0x16fc2cac7450cd5) (w 0x256c36280e28eaf 0x1f1e16e82c681c7 0xbda405c6210c95 0x1a0c187866b144e))))) (q (q (q (q (w 0x140a510c6b50d7a 0x32142824a2394a6 0x16c42e88a2789fe 0x26fc07188750786) (w 0x24fc4ad840b14c2 0x289a514c95b0d82 0x21d449f89bf0786 0x1b142d84a4781c6)) (q (w 0xf0c5238a618ba2 0x38c43a86c1127e 0x2982523c9bf12b6 0x26fc1e1895b0d82) (w 0x298649f80e310ea 0x1f4c4b48a5f10f1 0x174c1f2891d0746 0x16c410385c704ba))) (q (q (w 0x1b24362886b10ee 0x267c14e88210dba 0x256c43986c100f6 0x1164523808f10ce) (w 0x21d44df83c31452 0x29840d7893f01c6 0xa742588b2c853b 0x24fc4df80e310ea)) (q (w 0x1edc2df40e392b6 0x1d14336429d85ee 0x16ec129860c8e8b 0x27e449987c90c92) (w 0x1ce639c825a8f6f 0x24fe53f8207129d 0x28d24a7ccb308ad 0x1bcc5fe495b8466)))) (q (q (q (w 0x103c29f46f3850a 0x25a60e7830a881f 0x32b24dfc1ab17fd 0x115c22a83c300c2) (w 0x17440f781d49453 0x3940994a478b8e 0x2364243882c94c3 0x1cd2546c27904ee)) (q (w 0x168c30847358dba 0x2ab61e185d0951f 0x16fa5c6c3e30261 0xf0c5234bf1874a) (w 0x7ac164830697ff 0x30565f281d70352 0x315e0dd81b31469 0x209a63cc5a50cd5))) (q (q (w 0xaac3374cb384f6 0x33361dc83809997 0x174c3418b570c91 0x1ba25abc6bd0d72) (w 0x10b424e4ccf8e52 0x334651d866e893b 0xbca669c9af04ad 0x1cc412b4cd58556)) (q (w 0x335e1f085048e63 0x16fc30887c50f65 0x30540128be499b3 0x8b602c822c99b7) (w 0x337601280270ba1 0x1f8a66fc6850d59 0xd841ca47e3840e 0xaac2764ce184ee)))))) (q (q (q (q (q (w 0x29c61de8a7089db 0x11fc5a283e108ad 0x33962f485c899c7 0xdfc15183630685) (w 0x167c2b4815c8547 0x339e30b841086ff 0x2a42674c59b01c5 0x109c2084a91835e)) (q (w 0x33b659486b499d7 0x6b2677c3e1079d 0x13742cc4cf1849e 0x1ae2679c3a30d72) (w 0x19b267ac15d09ba 0x17cc32b4cf78b4a 0x21b403e882099f3 0x33f6234864c99f7))) (q (q (w 0x163a67fc54710e1 0x11942224d018ab2 0x34160c1884e9a07 0xd84539ca730e39) (w 0x3426375872c9a0f 0x15c5bd4d0b841a 0xb1a5bdc26b04d2 0x1322686c3570d86)) (q (w 0x11a448c4d0f89ae 0x24443a886d0baa 0x1de4222491999ba 0x344623483f514fe) (w 0x1ec48c872110da 0x208443c82fb04de 0x8f4144828b06ae 0x9c418786dd035a)))) (q (q (q (w 0x21c436385b110ee 0x1b0c43d86850d92 0x8f41ab472190d6 0x21ac39081ad057e) (w 0x153c1cc8a788e43 0x9ba1ccc36b02fe 0x53c00681cd1232 0x21c43428399109e)) (q (w 0x1b2443b85b110f6 0x213a48cc6c70d86 0x21dc438814b0732 0x21e436386c91232) (w 0xa2414587211042 0xc3c138823d0486 0x1c860d6887d10d6 0xdac43789d10df1))) (q (q (w 0x140c311854f07ea 0x37443b8871109e 0xd5c36386c90296 0x21b40d682130dba) (w 0x27a451c890c8df3 0x21f436386c310f6 0x6bc43e85d5121b 0x84c13481cf10ea)) (q (w 0x27442964919835a 0x2004281899310de 0x28e42a7836b0dae 0x37443d8871109e) (w 0x1b2409d8b7b0296 0x188412583570d86 0xbec48c887913ea 0x1c8413481cf05fe))))) (q (q (q (q (w 0x6b4109830f0dba 0x28f4356472190d6 0xb0443d89e91472 0x1c8248cc87d0542) (w 0xcc419489e106f2 0x2dea390c9bd065a 0x1b746884a3d8516 0xeac25387569a23)) (q (w 0x34563fa86ae9a27 0x1b7423383f51395 0x345e1e3802e9397 0x174268ccbb50795) (w 0x7ac1344d1b8b56 0xe942e84d1d83e2 0x348626b84c49a3f 0x1312019c0330261))) (q (q (w 0x85c5244d238a0a 0x15244e54d2584de 0x234c28f88409a4f 0x34ae555865e9a53) (w 0x110a696c2d70619 0xfd42224d2f87ea 0x34ce25f85029a63 0xc3269ac2890359)) (q (w 0x12d41d14d37839a 0x151c2ac88589a73 0x34f634288b69a77 0x345269fc68511d1) (w 0x2abc2b94d418dba 0x35c6864d438b36 0x1e346364d4586ae 0x351e2d288928f1b)))) (q (q (q (w 0x349a6a4c35504dd 0x10d403a41818302 0xe741cf8572886b 0x27ee69d89fa9a4f) (w 0x21da6a5cd270b35 0x87c5074d4d8d8e 0x11cc4394d4f84d2 0x140c57a81169aa3)) (q (w 0x33740e8826c9aa7 0x6b40e28c669aab 0x716109821d001a 0x355e04480850019) (w 0x17220e2c1c504d6 0x356636386c30b62 0x122e24584910745 0x356e011802904d9))) (q (q (w 0x6b26aec2410359 0x35861478d5f8516 0x358e30f86bf0b5d 0x1a7c1cf8b250d79) (w 0x10745024d658d72 0x191c11c81e305a6 0x281632486d70daa 0x12626b3c5bb10e9)) (q (w 0x97c18244998742 0x35ae1ac8a789ad3 0x8aa6b6c4650b21 0x69c68e826d00b2) (w 0x192268ec1f103d6 0x35c613c8d6f8baa 0xbba6b9c0370261 0x2f42177c2cf018a))))))))) (q (q (q (q (q (q (q (q (w 0x1ba25e8c39f1556 0x17a432c4d758ece 0x254c3c084449aef 0x16626bcc57d07ea) (w 0xfd44384d7b9556 0x35fe4f488749afb 0xe8a6c0c3f50a5d 0x13746a14d838926)) (q (w 0x94c4334d858b36 0xd1c2de864d04da 0x23ec4fc8879164a 0x120c1d2844d0dee) (w 0x13fc40688011012 0x15f44c686d910da 0xf942e9845b10ea 0x200c36c4d878a4a))) (q (q (w 0xd942a786831b13 0x13640ae4d8b8d72 0x362c2be8d8710da 0x1a0c35e83650282) (w 0x35326c3c54f0d72 0x174c58b8d8b8c46 0x1ae435e88790d06 0x116c2be886d0906)) (q (w 0x363e55583809b1b 0x1b1c4358379102d 0x153c58b862310ee 0x174c43d868308b6) (w 0x361c435481790f2 0x153c40b86dd1b1a 0xf942ff81f30d66 0x19ac2938b16902f)))) (q (q (q (w 0x21dc4f486230c16 0x1b2443886c710f6 0x21ac3e98a011022 0x5dc1428b4d0c9a) (w 0x166c43c88210d2a 0x120c242815d19ea 0x1acc2e9868308b6 0x188c3d84cf590ea)) (q (w 0x205c562884e9b0f 0x16e240bccf50d2a 0x21dc4f487ef0f6a 0x16e23dac3ab0afa) (w 0x85c43345958b2a 0x33ec0d6861f1b1b 0x205c24a85f50c9e 0xfb46c78cf50d36))) (q (q (w 0xf9422d8443088e 0x16bc67a886d0afa 0xbc418488688887 0x19bc27d82a101f6) (w 0xf32178c1af094e 0x205e2648b9b0012 0x16f26c7cb0109b2 0x28ec4d487f705e2)) (q (w 0x1ed2178c77b0efa 0x21bc1d582f10886 0x1a0c22d887b1b1e 0xf9435985d30a4a) (w 0x33d4436857d10ea 0x110e3118b8485e3 0x1df62c080e3182d 0x1cfc0e081a10565))))) (q (q (q (q (w 0x4c06486eb0e4e 0x95c12c8343068e 0xe443ad891d0e9e 0x10c1a341a1840e) (w 0x1d6c48e874f04b2 0x68610383910342 0x172239fc2070c19 0x17c0af47b58be2)) (q (w 0x12140468454923b 0xdcc0d58374970b 0xf3c2138b4286e7 0x24d436f4375960a) (w 0x129c4e649358b4a 0x22064408882939b 0x210a441c53509fd 0x237260bc50f0a2a))) (q (q (w 0x305e60b884d0a22 0x33d645e851f107d 0xb7433d80df0591 0x17fc32a826a8cf7) (w 0xe8424d4d8f87ca 0x364e2cc8d91873e 0x33d660b8cf5118d 0x326cac2dd0609)) (q (w 0xf845804d978226 0x24cc2dd4d9989fe 0x16ea6cec7e71b37 0x2b0432e4b6796ce) (w 0x367e02c82689583 0xc2c18280d70591 0x368e0ae84549b43 0x21ba6d2c50510dd)))) (q (q (q (w 0x140c4374da78a1e 0x21ba6d5c50f1b53 0x23c5144dad8222 0x367e6cf826c9453) (w 0x36be241849519f5 0x9b26d8c6bf10f5 0x115a6d9c1f303de 0x338a6c7ccef1b1e)) (q (w 0x104447b4ce3873a 0x17d45074db5873a 0x13fc1f086bc9b6f 0xe9e1d38be09b73) (w 0x21ca5f0c3e30079 0x1da6ddc8210316 0x1a6c1d14dbd80aa 0x370607781389b7f))) (q (q (w 0x32d263fc05518fd 0x11fc67c4cb586da 0x31b62bd8c6c88ff 0x34da67cc2171951) (w 0x15f43f74d37822a 0x2fbe2bb8bee8fdf 0x328a5e2c57d1789 0x15f440c4ca386f2)) (q (w 0x28a60038a289033 0x322a670c37d19c1 0x69c6db4c8b8306 0xe9e1d583a69b6f) (w 0x2cf21d6c57f0759 0x15d44c24b3d873a 0x2f0e1bc8bc2930b 0x2d6a683c3791a0d)))))) (q (q (q (q (q (w 0x15fc5b54b5b86fa 0x2d461bc8b5096d7 0x46e08d80090239 0x31ba08ec57716f1) (w 0x15e468145778af6 0x31be2bc8d6c96f3 0x2ec255ec57d1579 0xa141cc4bb18312)) (q (w 0x27362bd89cc8733 0x1c7a681ca691b1d 0x7345f2457b8af6 0x246c2d58b188e3f) (w 0x8ee11d89309237 0x16ea58ccdb30359 0x171465c4d6d8b4a 0x119c42a4d8f805a))) (q (q (w 0x9041154dc3903e 0x185630a80611b8b 0x37161348d9f1b89 0x11426e3c6c110e1) (w 0x6bc1364dc999de 0x373630e826a9b97 0x75a6e7c5d3141d 0x17426e8c2c90012)) (q (w 0xf342824dd3889a 0x73c0e189f49bab 0x3766011830a9baf 0x2dea6edc0610dc5) (w 0x18642d84ddd80ba 0x17245da86028c33 0x377e65884f88c07 0xe8426b849b0b31)))) (q (q (q (w 0x371c43d449b873e 0x378636288709b8f 0x1ada2f2cbad0bc9 0x23c0064de385ce) (w 0x379e0488a409bcb 0xc1253ec40514f9 0x15dc4384de98572 0x37b615d85b09bd7)) (q (w 0x23c647185d511e1 0x37be46f85d511d5 0x1b8a68ccd190ba1 0x202a6f8c007081a) (w 0x31b445e480b93f2 0x231245ec8db1192 0xfd43084df38d0a 0x1a6634c86809beb))) (q (q (w 0x20826fbc6830d01 0x27c4042886d1396 0x272e03d837910d6 0xfa3fac7f50d61) (w 0x14dc53b4df987d2 0x16c26fec4511bf7 0x4441834dff8d8e 0x36b66d688369c03)) (q (w 0x13fa698cd3110d9 0x2d9c36b4e038a66 0x93a5b3c6230b4a 0xdd2702c63700e6) (w 0x1a7a703c5990a06 0x1a144764e0989b2 0x38362d288749c17 0x17543368a250c91))))) (q (q (q (q (w 0x8cc6014a258b4a 0x384636488709c1f 0x6b2709c9d110dd 0x13741c04e158d36) (w 0x17fc1f28c3c9c2f 0x38662ea86ac987b 0x133c106872f0ee1 0x5940b1852d046a)) (q (w 0x13602683790dba 0x2bd20b1c0050e11 0x286c63742358976 0x1c261b58a78899f) (w 0x21aa397cd350389 0x31be1bc8a1b8d8e 0x1bfe37286ff0209 0x9aa593cb270d71))) (q (q (w 0xde4435821d1396 0x29e451f8a7e9397 0x34d6148826a947f 0x386e1b682b706ad) (w 0x272e43b89cb10e1 0x21ea6c5cd8b10f1 0xac1854e1d8d86 0x2f5c01483069c3f)) (q (w 0x30641834e218582 0x832711c0290392 0x30cc3b84e258e56 0x306419583049c4f) (w 0x37fc2e84e29835a 0x9bc03d8447074a 0x3842715c6dd0426 0x17c43974e2d87ea)))) (q (q (q (w 0xc1435b82b7057e 0x84c134472f839e 0x1cbc1978e290512 0x1cbe0e784691042) (w 0x197c35b832b1ac1 0x278439788790bd2 0x1cbe1bc886b08b6 0x38aa717c1cf1ab1)) (q (w 0x9c43978cfd0ef2 0x9a436182891042 0xde44358213039e 0x1de606a83568e5f) (w 0x38ae38682bf1812 0x38bc2e9872f10da 0x9a46b0824310f2 0x6b410981cf13b6))) (q (q (w 0xde4435832f0656 0x9bc1218e2a8e5f 0x21c2715c21304d2 0x1b1c36488771a22) (w 0x21b4410826f00f6 0x13da715c2131c56 0x35844f04e3193a2 0x9c41448e2a9c67)) (q (w 0x32fe0118cbe9c57 0x7dc00682bf0609 0x3271ac5c919ba 0x21aa71bc0d71ab6) (w 0x38ee1bc8e398d86 0x3ec43785151bbd 0x38a4604811310fa 0x38d42e9800d074a))))))) (q (q (q (q (q (q (w 0x1b742e48cdd0ba2 0x20dc187837910d6 0x28e43c54ddf8e42 0x21bc4e8851509ee) (w 0x3ec6ad800d0226 0x20dc36e8c19061a 0x21d44f4887b0e42 0x87413685b11bbe)) (q (w 0x21ac10f89bd0426 0x21f471d89e106f2 0x175432c88789c6b 0x1fc430686b10c42) (w 0x21f43c787890f92 0x3ec43785151c62 0x7f436e8c090226 0x1c8441b830f10ee))) (q (q (w 0x16c46ef887513d2 0x26f4109821d04da 0x27841bc886b043e 0x38d40fb887d1c76) (w 0x341a88d368f1f 0x27841bc886b043a 0x38b44354ddf937a 0x28e43574e2d86f2)) (q (w 0x31d2718c87d061e 0x19c433582b10d0e 0x11644364c7586f2 0x18441d283ed1c5a) (w 0x1fc447d8a010b7e 0x1e3c0d782651c62 0x87c43b81fd1bbe 0x38b64f0837910d6)))) (q (q (q (w 0x26f4716897510e9 0x21ac10f86630b62 0x359a716c9e106f2 0x1fc40d781cf11f6) (w 0x174c0fb86b11c6a 0x21f418789e1137a 0x70c0d6832b1c5a 0x73c43a89e90426)) (q (w 0xde4435821f137a 0x31d26b3c66313c2 0x21c43d983f31476 0x127c25e85bf19b2) (w 0x14842828503074a 0xcac4f4887d1ace 0x6b443a80c1059a 0x70c0e782ff001a))) (q (q (w 0x7f41bd81af039a 0x87c43b821d0426 0x20dc4f0837910d6 0xfce4de86630e42) (w 0x31d61f9878f1bbd 0x31d466cc32f1c51 0x278410989bd07e6 0x21aa1f9c37910d6)) (q (w 0xc3263ac37919b2 0x1e3c0068d5b06a2 0x87410989bd18ea 0x1e3e4f0837910d6) (w 0x17543108dd710f1 0x23ec50085bb0c1a 0x21f428a8e310fe2 0x6b443a832b13d2))))) (q (q (q (q (w 0x1e3c0d781c3039e 0x21dc10981fd137a 0x27841bc886b043e 0x21bc3318721106e) (w 0x1bb45ec43f387e6 0x2f662cc88728f1f 0x153c1fa8b471ad5 0x1b0c36489e910e2)) (q (w 0xde4435836f109e 0xe647084b478c0a 0x2d1c436808d1042 0x21ac1b7884f13c2) (w 0x120c6984b4786f2 0x1e044c0859110e6 0x21c42dd854f0f72 0x116c36186c913d2))) (q (q (w 0x21e432c8ac10ba6 0x21d46378877168e 0x1ec0bd81af039e 0x92c533884f04d2) (w 0x6b4109836f0486 0xde443586dd05be 0x27843908837061e 0x340a580728f73)) (q (w 0x13c051843106ae 0x9ac12781cd05f6 0x6ac6b082690cba 0x1ce1bc886b0426) (w 0x213c04683991041 0x15c006814b0df2 0x21c43638877061e 0x1be61bc886b0d92)))) (q (q (q (w 0x20841cc8991109d 0xd5c37c826b0512 0xc3c0e682fb05fe 0x278410981ab0f72) (w 0x1b2443886c710ee 0x9a21ccc37910d6 0x1cc43c83991c56 0x21ac3dc89e10426)) (q (w 0xf5c026407386f2 0x16ec2df860d0836 0x23ec50081650a5e 0x2034400870f1326) (w 0x5ec1b5854f0db6 0x15c006814b109e 0x73417d83570276 0x91c134826b035e))) (q (q (w 0x21d44f480730c42 0xdf439088370dba 0x1ee44f082130d86 0x1b2443886c710ee) (w 0x1cba026c37910d6 0xde44358e2f0d66 0x1c840d5833b009a 0x1454636404d93c2)) (q (w 0xd5c02b89da80e7 0x21bc089800d043a 0x1ab43f8878900e6 0x174407d85d30056) (w 0x21ac0e7830d0b92 0x1c8441b830f06f2 0x8744dd835682cb 0x21ac17f8113001a)))))) (q (q (q (q (q (w 0x2fc21cccd3706f2 0xe641868507035e 0x19ac24f89d110de 0x27a443d88fb1022) (w 0xde443586c30d8e 0x6bc24f87568837 0x14141868503074a 0x1abc28a886f0732)) (q (w 0x21d44f4841b0fe2 0x16c44388a3902ca 0x1b1c36186c910f6 0x30640d6832b10fa) (w 0xde443587b9009a 0x27843908837061e 0x38ec1f9887a809b 0x27840f881eb04d2))) (q (q (w 0x34dc6cb404d809a 0x13602689bc82cb 0x37621cccd7f0cd9 0xf9435e43f3804a) (w 0xb0415b869e8837 0x1be60e6826e8a0f 0x21c2387cd6104d1 0xdbc364884f0302)) (q (w 0xd5c03d886d1042 0x9ac4f881c510ee 0x6b46b08c6f147a 0x272a0c0c37910d6) (w 0x213c36386c90ab2 0x2dec0428e1b1b76 0x26f41bc886b04d6 0x53c70d472f90e6)))) (q (q (q (w 0x15045b5886c8eaf 0x35ec3c3887710e2 0x1b244e88aab13d2 0x21ac34d86970d8e) (w 0x17cc2e986b906f2 0x13435e85e910ea 0x21c23dcc86f137a 0x2b0436186c905e2)) (q (w 0x17a41bc886b06ae 0xbc4180870e85e3 0x1af40d68d61147a 0xbc602689bd0d72) (w 0x2aac5cd8adb0799 0x1a5c3dc86c906ae 0x21ac15b82e70d36 0x17a42f986b906f2))) (q (q (w 0x344de804d0d7a 0x27a43a285ba8f73 0x26ee15082c110f6 0xbc463781af060e) (w 0xde443587b90e1e 0x21d435c86830ba6 0x26f402686bd0bd2 0x31bc0d789ba85e3)) (q (w 0xde4435870f0302 0x14421c4181937a 0x1954328856f00be 0x1d5c36483570746) (w 0xadc173869b0e5e 0x3417888730302 0x17cc2e9837910d6 0x17a443a86b90d06))))) (q (q (q (q (w 0x6064de804d0d7a 0x604178c3f30df1 0xbc20c0c9bd009a 0x3442178c9bd009a) (w 0x367c436882104e2 0x73c03d870d010a 0x21c41cf85ff13b6 0x21ac36186c90d3e)) (q (w 0xbc4006887906f2 0x31bc43b81ab0302 0x1ae402686bd137a 0x13435c456f809a) (w 0x21bc689886c8e5f 0x106c1f08db908a2 0x132435e887100be 0xd5c43d838113d2))) (q (q (w 0x1a6c34b86c70d92 0x21d4397868305ce 0x38a460c81af039e 0xbc4006856f035a) (w 0x1341bc886b0302 0x2a7c1344181937a 0x6044de81c3009a 0x174c6cd418193c2)) (q (w 0x1a0c33586bd0fce 0x73c43a89e90e5e 0x2744363887b13c2 0x6bc089886f0d86) (w 0x60415f8305060e 0x26f4026837910d6 0x27443c580728303 0x28e443a886f13d2)))) (q (q (q (w 0x20dc0e780fb0226 0xc14183887b10e2 0x1b1c36186c913ee 0x26f415f887d009a) (w 0x30c2039c37910d6 0xbc636e854f1336 0x1ca2b7c0d5060d 0x15bc1ab478b8302)) (q (w 0x1e2c4f0456f857e 0x1ee608888368f17 0x266e34285d516cd 0x28ec7008e130cd5) (w 0x16ec19287b3106e 0x26f418281af121a 0x21f443d8685009a 0x21ac36386c313d2))) (q (q (w 0x3894308490d86f2 0x2eac29386290ed6 0x1f144da8c310dae 0x149e252868506f2) (w 0x149c3d98b030b7d 0x21dc24f89d110de 0xc140d786c910e2 0xdf443d804d137a)) (q (w 0x21ac36386c313d2 0xdb4719452786f2 0x153c310884f1bae 0x20444008c310dae) (w 0x24342ed85270cd6 0x21d44f4899b10f2 0x3402089e1039e 0x21c40d780290d0a)))))))) (q (q (q (q (q (q (q (w 0xc14183887710f6 0x1b1c36186c90696 0x1341bc886b06b2 0x1e2c0c0887d137a) (w 0xadc01183029337 0x21ac0e6870f04de 0x27844de804d06f2 0xdac17888709377)) (q (w 0xd5c42786c90276 0x60443e82b70eae 0x26f44cd86c310f6 0x26ec006837910d6) (w 0xe946d242f18f16 0xd5c2df83ab0602 0x27c45bd81af10da 0xde44358d610e1e))) (q (q (w 0x344f0899b137a 0x149a4e5c78b1376 0x1d5c42782f106d6 0x26f41bc886b056e) (w 0x26ec00680410bb6 0x60443e85d510f2 0xa843a242f18f16 0x1b1c4f483571396)) (q (w 0xbc4293cd6116f6 0x21f42ea887913c2 0x1b0c43d878b0302 0xbc61bc886b1336) (w 0x1b0c43d878b0a4d 0x27841bc886b1336 0x149c15b890c8a4f 0x6044de837910d6)))) (q (q (q (w 0x604486452785e2 0x188c1c38a248e8b 0x21f436388771232 0x26f4361887b0302) (w 0x1d14150837910d6 0xbc6178852710f2 0x25d413481f30c05 0x60431f89e1039e)) (q (w 0x1b0c2d882f110ea 0xe1e1bc886b137a 0x73c38782b70609 0x1341bc886b13c2) (w 0x1b1c1c34527937a 0xbc443a852710f2 0x21ec51c837910d6 0xde443581810d86))) (q (q (w 0xc146d98c188303 0x19aa178c1cd07e6 0x27444f486831b3a 0x1cc43788750e5e) (w 0xc1c0b281af039e 0xbc400682bf060a 0x84c4de804d0ba6 0x21ac4f0821f043a)) (q (w 0xbc643d818106f2 0x1ce02686bd00e5 0x340e683510609 0x26f402682f100e6) (w 0xde443589e1043a 0x1884545404d8302 0x606089830680e7 0x132178c1cf0609))))) (q (q (q (q (w 0x1361bc886b0d86 0xe1e02c806108a9 0x30c2293c97d1861 0x120c32f470f9006) (w 0x1d1665d88668e5f 0x21b23c5c15516f5 0x1afc43b48038756 0x1aaa48cc87b121b)) (q (w 0x266e5c18c950a26 0x2c324ddc2ab05e9 0x1e0422449cb8656 0x14cc2284a0192a6) (w 0x23f412d453389fe 0x28962f48be291fb 0x28f61bc820714d9 0x232a3dfc7bf0bcd))) (q (q (w 0xfd44644a6d8b4a 0x12341d148b19162 0x1f6e0dc87da953f 0x228441d851f1251) (w 0xde466a4ac181c6 0x2c360a0884e9607 0x1c725a3c57d10d9 0x121c32f4b6799a6)) (q (w 0x23ce1ef88f296d7 0x256a5d5c3790dbd 0x256e12d8257008a 0x2caa578c37915e1) (w 0x6bc1858305021a 0x9e43ec8d7097c7 0x2fc61098a308fb3 0xbe2637c2790729)))) (q (q (q (w 0x1241074c758552 0x83e1bc8343068a 0x32560ef82d50349 0x1c199832b022d) (w 0x1bc2b64cd38016 0x22f266ac16f02d6 0x129c66548bd8f22 0x1a4c3a087ec9997)) (q (w 0x1ae2159c2d10566 0x13c6784cd98d06 0x6e446f4cf180b2 0x344612d895d112a) (w 0x2d62689c6230e7d 0x6ac5494b598632 0x34c62348b389527 0x93612682470175))) (q (q (w 0x2e426b3c5510edd 0x161c36c4b91864a 0x2d261b38b489ad7 0x1fb25e5c46b1795) (w 0x15545084d7f9866 0xa2414681ac9b2f 0x15542a887709b37 0xb546bf86929b3b)) (q (w 0x375e5a486d69aff 0x359a570c51b15c1 0x4341854d678aaa 0x36826efc1d31bb3) (w 0x74458e4e118cc6 0x384e2ef8770963b 0x7022f2c1e70bc9 0x70612b82590026)))))) (q (q (q (q (q (w 0x180a70dc017037d 0x32712c5c91b66 0x1a9436b4e298296 0x1940b54e2b8c92) (w 0x1ba439181c09c5b 0xca419681ac9c5f 0x38ce0458a029c63 0x27ba71ac22104d5)) (q (w 0x1f2430649ef810a 0x38f62a385909c77 0x9b271fc08f04d5 0x390e0488e41839a) (w 0x248c4008bc71251 0xe4c57086ed1b3a 0x1d6c491879f1936 0x102c6424bc79246))) (q (q (w 0x21c20584549c8b 0x39262048afe9c8f 0x1ed2725c5e90d6d 0x1c6c31747b5838e) (w 0x35dc1208a0e8c5f 0x393624a865c8e37 0x167a5bfcb7f0e39 0x15a42454e4f890a)) (q (w 0x311a728c59f0b36 0x150453b4e538abe 0x395e1428cfc9cab 0x14be36d86090a5d) (w 0x69272cc4771679 0x11cc71e4e5b9ace 0x3976245859e9c7b 0x1dc272fc46b1c4d)))) (q (q (q (w 0x9465c4e618a2e 0x39960ae85989cc7 0x2f52391c7230dd1 0x17cc6954bd58d06) (w 0x29661bc8a589ccf 0x1152734c75b0e9e 0x179a24ec8f7093a 0x39ae2dd85bf07ae)) (q (w 0x29ca736c51b0b19 0x167a539c379040e 0x1d6c1c84e6f82ba 0x7fe0ff82569ce3) (w 0x148a739cd671949 0x95a1cdc39b0f2a 0x148e4b18c5704ea 0x197432f863517d5))) (q (q (w 0x2fae2468d828f2b 0x81c1a14d838f2a 0x68c16887cf1ceb 0x1b6420f84d30fd6) (w 0xf643a789b50db6 0x26143be875b0eba 0x151c1b0837912fe 0xd0c0648c348347)) (q (w 0x2ea61ac379068e 0x367c71b4e7780da 0x38de0e78969060a 0x39e635c82dd1ac9) (w 0x9a273dc5a50ce1 0x3273ecd9f0456 0x7dc5894e7f8212 0x3a0601b81349627))))) (q (q (q (q (w 0x3a0e2f584930cbd 0x20a742c3ed08a5 0x1842041c6e70df6 0x1bee2d28ae50f8a) (w 0x3a1e37687c11cd5 0x3a2616c82df0609 0x2d4a745c2791785 0x2a6436b4b538ac6)) (q (w 0x3a361bc89229533 0x3682535c3f514d5 0x6542cd4e8f8386 0x214618c88509d23) (w 0x32943b7841f0db5 0x2dec433476f8622 0xc5414083969d27 0x3a5e02981729d2b))) (q (q (w 0x215274cc5470db1 0xeac52a4e9b86d6 0x92c1218d769d3b 0x360e1498d829d3f) (w 0xf2750c09104dd 0x17c42e743e987d2 0x3a9626e85069d47 0x164c2a38467115d)) (q (w 0x7c41364ea78b1e 0x151c6c44ea983d6 0x17d414a865e9b13 0xa241354eab890e) (w 0x20e2757c2131d5b 0x20da41cca4b191a 0x70c1364a4b81fe 0x9e44074c8d851a)))) (q (q (q (w 0x3ace13c88789d63 0x26b275ac9410c99 0xe942bb49ad8372 0x3ae619481ac9d6f) (w 0x24d273fc10d1cfd 0x209275dc1b90756 0x9dc75ec8350632 0x2c1a75fc3950726)) (q (w 0x151c4154b0784f2 0x3b0e27089ec9d83 0x154e2ab85530ee1 0x1c3a2abc3231691) (w 0x23f42de4ec586d6 0x1d3419348fd8372 0x1d360e58da0864f 0x3802763c3d3095d))) (q (q (w 0x2db2764c30f0542 0x2db643e88690632 0x345a73bc2931ced 0xc4086808b03a6) (w 0x3b2e22d80be9a2f 0x57a766cb491b39 0x39da767c0070012 0xd641274ed1890e)) (q (w 0x3b4e6df86b8849f 0x1af276ac06f02d9 0x247276bc3a30be6 0x5b276cc439196e) (w 0x4ba76dc56501e2 0x221c4754edd81de 0x30461968c10910f 0x3b7e19482bb1c01))))))) (q (q (q (q (q (q (w 0x1faa770c0ef0265 0x9e45ac47eb87b6 0x3b9603280b69dc7 0x5c2773c5070d71) (w 0xaac5784ed99db2 0x1b9c38381469dd3 0x60c0c5881e828f 0x1c1e2308e6c8dcf)) (q (w 0x39b619986970d71 0x3bae18c850f0d61 0x2192594cb290d79 0x3c4099485190a2) (w 0xaac25386709ddb 0x259e0f689669ddf 0x5b2778c5471199 0x32124c3710492))) (q (q (w 0x3bd605a8ef380ca 0x3bde0a181450dd5 0x2af42c6845d0951 0x1ec22944a98e0e) (w 0x347e0d78d1e9df3 0x1bfa77dc4a30ed1 0x1bfe27c84f5018e 0xeb430882090951)) (q (w 0x1e7c28783f50a8e 0x1f1440a89a91246 0x82636f877f15ca 0x21aa1d6c1b91ad9) (w 0x28e433644a99606 0x143c4934efd8556 0x239c70c88ea9dff 0x38644554f0191be)))) (q (q (q (w 0x21da781c8a3114e 0x2ac21c4f0592be 0x81c47340ab8162 0x2ecc7004f07914e) (w 0x24fc43c4bb38222 0x32cc453493f90d6 0x3c2623288789967 0x20da785c80114f1)) (q (w 0x147c45c4f0d8312 0x147c4554f0f907a 0x20d428f881c9e23 0x163c2c88f0f08ce) (w 0x3c3e1d285ce906b 0x2192788cf111075 0x15644304f138ab2 0x3c56288883690c3))) (q (q (w 0x20da78bc5471069 0x36820c3c821030e 0x37cc36c4f199d12 0x137c07b4f1b918e) (w 0x21da07bc16b02e2 0x1344944a4f949e 0x3c7e232892a9e3b 0x3c5c7608d291d4d)) (q (w 0x13f42e84835906a 0x10b42b64f1785fe 0x3c8e03380b89e43 0x23b2792c1510a7d) (w 0xf0c2824f279572 0x24f6206893c9e53 0x2cb45e78e45133d 0xf0c3d5893b1272))))) (q (q (q (q (w 0xb460a493b8c06 0x1d32722cabb17ca 0x3c9c477474d8352 0x2cb426c8b9a9e4f) (w 0x248c5164f2b8786 0xb22796c5d5145b 0x2cdc4384f2f85ba 0x3cce25d887a9e63)) (q (w 0x283a798c6c51e61 0x1347984f358bda 0x3cde67f89289e63 0x140a55bc109156d) (w 0x3ce60888e010cfa 0x27b279dc5470e1d 0x3804281813309b6 0x250467e49ed8222))) (q (q (w 0x35946d0494184f6 0x297e2ea8a5e9e7b 0x3ad279fc02d03ad 0x37446d04eb58baa) (w 0x382c67b4dd19612 0x34fa7a0c8ed11ce 0x11cc53f4d3f8c46 0x4445fd86bc9e87)) (q (w 0x3d1e31188049e8b 0x3d260e581f30b91 0x24a449585591b85 0x212428888c29b87) (w 0x20ec288889c9e97 0x18dc217824c9e9b 0x1a1449b46378c72 0x2ec1f3803e9e9f)))) (q (q (q (w 0x7e46fc4f51816a 0xd161bc83449bf3 0xd0a1a3c379068d 0xde44ae434386f2) (w 0x34be2be8d2e92bb 0x38f2570c57915c1 0xdf45034e3d8aea 0x3a561bd8e94940f)) (q (w 0x399a3bec3790ef9 0x63c7284e67873e 0x26b61c189ac9ea7 0xd22771c3831dc5) (w 0xde4688434986f2 0x1f6e1c187da9a23 0x2dfa1bdc37b16b1 0x15d43c64b5986f2))) (q (q (w 0x15fe2bf8eba8f1b 0x2802334c3790cd1 0x13449f4a018afa 0x2db60268b6c927f) (w 0x26ea0d0c37d0341 0xdf44a849bb86f2 0x15e62bc870692a3 0x39d22bec57d1b01)) (q (w 0xdf43ec470786f2 0x15d62ba8d888fb3 0x12622bfc3830afd 0x3d044704499873e) (w 0x188c46b4b7f91de 0x360611b834291af 0x2dce3cc8a3b16e5 0x18a425182a71421)))))) (q (q (q (q (q (w 0x1cfc602866d0c4e 0x1b7c3e486850b4a 0x20da6c4c8150fca 0x200c43a4e758a2a) (w 0x3c1c13d88309007 0x1504748427b840e 0x3a442af8e5c9d77 0x295e0a08a569e83)) (q (w 0x180a7aac2bf0019 0x143c4504f57839e 0x2ae4478489d913a 0x1a1443d4f59945a) (w 0x219a7adc875126e 0x38dc4334f5d9eae 0x3d86677865e9ebf 0x37c2373c6e710e5))) (q (q (w 0x3d647934f63811e 0x228457388529e4f 0x284c0f78e7c90a7 0x1fd44504f59941e) (w 0x98422a47f59156 0x6a47474f659ac6 0x3ca40f7893a9d1f 0x24fa0f7c7ab155a)) (q (w 0x2214410886d08d2 0x295a49dccfb10ee 0x21dc42788710a9e 0x2aa4245493f90d6) (w 0x24ee49d887894af 0x2082554c4bf1859 0x5e641b884f02f2 0x2362616cc8d0359)))) (q (q (q (w 0x230e47788c30a1e 0x21f244ec89d1155 0x1a245084e759cea 0x19c454885be9ecf) (w 0x140c282849f074a 0x3da658688709523 0x38d27b5c1c31b3d 0x175466f4e35810a)) (q (w 0x240448387f11096 0x3c9e79389230a3e 0x2d6a4e2c1131389 0x7b40eb4f6d864a) (w 0x3dc613c82569edf 0x21244228f4f1095 0x62441d4f4f864a 0x3dd6360889e9ee7))) (q (q (w 0xc942ea87f50a8e 0xde445388a31076 0xd845c847f58b02 0x3c9a7bbc8a71092) (w 0x2a9a7a7c5811e9e 0x28127bcc2bf0226 0x145c48388470c46 0x200435486a70a3e)) (q (w 0x248c7938f4f0fa6 0x1343638a058b02 0x91c4fe4f278d86 0x23c1358d6308aa) (w 0x15d24fec221081a 0x34a442583610d0a 0x1b147a7851f1e22 0x1fd2502c04d140a))))) (q (q (q (q (w 0x1fd61bc8f111ee6 0x232c42083251e59 0x1d6c7bb86c10a8e 0x1fd478689231252) (w 0x30ca694cf27140a 0x1dc42c38bc31936 0x1d6c4008bcb1792 0x2eac1b0892313f2)) (q (w 0x146c78889071206 0x28143fa8d290a2e 0x30223fac5811e4e 0x240e08489f71356) (w 0x241e43c804d1eb5 0x359c5a48ca5101d 0x4d24d5c9291b3a 0x389c6b74a0581ce))) (q (q (w 0x1a1469f8bcb11c6 0x34a628d85170d46 0x175440dc6231035 0x23a269fc8bf1182) (w 0x2e5240dc8f11036 0xe5c7808c331b3a 0x19bc1508e01061e 0x444281849f1036)) (q (w 0x143c64d8d291a7e 0x1fc43e9875b0a36 0x2b9451d89231002 0x1a44694481b8d8e) (w 0x3c041698b8291e3 0x3d1c36a8b930db2 0x1f4c28d851711e2 0x161c49188010fe2)))) (q (q (q (w 0x206e40d86c70b16 0x140c473849f180d 0x23b446186c70222 0x241c40d88e11c16) (w 0x1b0c3fa8581009a 0x151c4bc8e989037 0xe4c1b088a891e3 0x19ba4bcc6a70d0a)) (q (w 0x2e4e4548f031d92 0xd8413f878f0db1 0x25e45c98bc31782 0x127c28d85171936) (w 0x143c43781110a06 0x248c40087f10eb6 0x2f923c7cae51476 0x35aa5c9c30d01be))) (q (q (w 0x238c3c783610d0a 0x20043fb89e51146 0x14141d28923102a 0x4442818b93035e) (w 0x1fd4026850f10de 0x1e3e43c881b120e 0x35bc326846f18f9 0x248c3e985d5126e)) (q (w 0x37c2471cf2d0646 0x2cdc7ba4907810e 0x9fc64d8930980f 0x15542a8846f0506) (w 0x24a44958bc30eb6 0x238a13fcc071246 0x9fc43a8f2d071e 0x9fe40d878f009a)))))))))) (q (q (q (q (q (w 0x63c04280650175 0x9fe13f887891c7 0x1dc41858c3317cd 0x17544f28bcb035e) (w 0x151c53c4bcb9936 0x228c46588df06c2 0x162c2218876980f 0x1fdc60385d51796)) (q (w 0x20543ad87d31002 0xe9428d85171246 0x143c43781110a0a 0x44428184bb0d7e) (w 0x9fc287886f009a 0x2f2e3fa881b0f1e 0x1a8c36d86070b71 0x20542ba88010fee))) (q (q (w 0x1afc4738abf1246 0x229c46783610a8e 0xe940268bcb11c2 0x140c282849f0976) (w 0x9fc287886f0222 0x9fe3fa881b0f1e 0xe5225dc325106d 0x103422a46a38e62)) (q (w 0xc7c11d4731810e 0x63c097423b8646 0x30fc006478f81ca 0x2b8c7b780b88feb) (w 0x233e0c7816a9037 0xb6c0bb8e2d1a09 0x34125e5c2c905b2 0xd745084c079c52)))) (q (q (q (w 0xc945c88ca3145a 0x21f2694c9230eb6 0x6647a8427f84fe 0x2e265c4852c8333) (w 0x5ca69fc9530f36 0x2bec5034d6b89c2 0x143c79b4afb86fa 0x37526b7c04d10de)) (q (w 0x2a426eac4c9073e 0x1fdc3f2851f0f72 0x1344f488151252 0x2a4643a86c710f6) (w 0x35be3618d6f19fe 0x19b4256841f18ed 0x37cc1b38b73100a 0x20543f28ae51e36))) (q (q (w 0x31de46289231002 0x34d203cc47900f1 0x27ec7624df3810a 0x169463b4e0b90b2) (w 0x145c28d88bf1182 0x27ec49486f50a1e 0x3de40064e278b02 0x169463b86f49c53)) (q (w 0x22fc46288c10a8e 0x31de2538e7a9183 0x143c28b851b1181 0x176c4d548c1966e) (w 0x2ae464d86ab0646 0x1d6c40a89110d0a 0x2f144364e2d9246 0x21bc2878b36978b))))) (q (q (q (q (w 0x34a44354e7b809a 0x15142a18111106e 0x2c60a8d299252 0x1ee460a4ec590ea) (w 0x39ec7628ec98a3e 0x3b166b7804d0016 0x21d26eacdd50a05 0x3b2459b4d299a52)) (q (w 0xe944e94ec98016 0x21dc43d8935178a 0x23c1c3826e93a7 0x21ec4e98bc5035e) (w 0x21d422d89530f22 0x274e437850f1256 0x217c431893510b9 0xc1c16482db02e6))) (q (q (w 0x203c1cb8359061e 0x9ac02a83a504e2 0xe1c0d7845508ae 0x34a46ea8be5011e) (w 0x24ac2a0854908b6 0x1d6c4e9800b1252 0x27a42df48639246 0x6bc43a88150fee)) (q (w 0x1ee42828be5074a 0x274c00588630a3e 0x218e7628d6f009a 0x274e437850f15d9) (w 0x23c22a86530c3d 0x3cea329c221081a 0x3c4428f884b06c2 0x194c6ea8111166e)))) (q (q (w 0x134762886313a6 0x2c6b7827f0b5e 0x274e43f8b3690c7 0x274a5e2c86f0a1e) (w 0x2af443b4d299ade 0x19f45534ec590da 0x2f1428f87b91b56 0x2f166948d6f10c6)) (q (w 0x2af41f68c971135 0x116c281849f157e 0x2b0437a889d0222 0x22942a3804d166e) (w 0xac18b02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(16,109412682498185),(25,7416311777694326096007),(28,954875282531164297),(38,63),(57,9150670554527931367533),(60,72845492303143909704466573),(65,2877773149089082458118),(85,71334740848004539675189385),(113,1835103),(123,465519862336850895076083253388),(141,117659959230615),(142,12618009843415447429145),(163,2139948428184489377798),(173,119859250954395),(174,123709286916303),(177,155582103371782),(178,7932924208295196156042),(180,121508719665298),(188,85772108693537),(192,968375087236792467),(195,83572548182049),(204,4543695556892443121413238981492870),(208,2312459644814519774913872125100079),(209,2434171436620659544996268604776480),(210,222104838832168),(218,13208413748962376736809),(224,6126015639875800311292665824362536),(226,6899893028269067485329),(247,74962330121229603585056975),(253,70124486732194071539032209),(255,91276187042908412123127846),(260,20106743896740010925863394037887123503),(261,13355924648406880313355),(263,777516413555760094553181634604),(278,1053944579064422543),(282,133605361377415),(285,36574027811894756190429241),(292,544750745893543643508466991252),(294,8744693534779314937998),(295,8707655931444491026493),(305,100067437764751),(317,594281947880267333963476230187),(319,9150666050926625431646),(323,33851841631294956146851856),(333,131953275027600),(334,255045269358192319330250965014),(337,1414162722278776874),(345,36272091640008663909163026),(346,14352080331592878678034),(354,75264635376617605081743542),(370,7674777888649368436870),(375,1378133375638200343),(376,1040432681274720431),(397,13872496542763148828697),(403,118479157797546218477649944),(417,1414163272303001642),(418,1414163272303001626),(419,1414163272302936090),(420,423370803921633306),(441,12685099164),(442,4746653366473757432139193024839814),(445,544987235649716256),(447,1013431426086076573),(448,9187568551774012473544),(451,114363102224523),(460,111834567592453638510764082),(461,36271058496239748084465688),(467,297137346941367964621597106216),(470,108203104088588605979025455),(475,6775131975356348764950071230414920),(500,1049431081818857606),(503,27506161805062804009533446),(505,101167351849095),(507,127007620407462),(510,32039633624114613744893962),(511,6775141880085588885621298107613254),(519,579422437386256546727319519370),(525,136903225057464),(538,995390085313699978),(545,4169446102999400841278),(551,96768164479022),(570,29017319088589939268976656),(573,1040449725315235974),(575,1121528814205788361),(581,123709286916241),(588,1008923428546789520),(589,8855450582408893153424),(590,72543814313632103021019278),(596,11437819058456290058278),(599,6937420966373282454330931436748870),(605,10201538617),(615,34156102444244794721402912),(625,73752592532275843088703636),(630,36574249222369283047620663),(633,132506990542897),(643,1103498469489172659),(657,3367567710852508131150693185449340865708441610),(659,1670901989926207548),(663,7708172336237054321208571025776666),(665,8154447287109476278470),(681,1837521980522823709),(683,224858248552505),(693,123709890822301),(695,6936818046012461760659),(696,3023201),(698,522470889196339260),(699,12618090910408166268998),(700,12987052816778924777545),(701,1022601344229814078840305811543),(702,12765628834750780792858),(703,34760565381070958293868591),(705,1670897591410032720),(714,35063091988392191936053318),(724,4206335084795594637352),(750,113643491678315715204898855),(754,36271648864101102483046444),(769,9150666051479267508390),(778,130305752514731),(780,16242204843),(791,33853944816841031007174696),(795,8855504637145870639246),(802,299615645240557876847072182304),(809,8892389113699142852747),(820,940939013525358918276846411805),(826,134702658117778),(829,134704335896755),(844,8966135550450710519986),(849,18740564029514220810059808),(879,28454928446),(880,213856219643910),(881,8486466158039661658246),(882,216055242899462),(883,123155772473377),(884,213308745809960),(885,222652312666118),(886,224853617901608),(887,91277847263391892178780174),(888,3449143),(889,4169446089802912104465),(890,3579091739247529934880),(891,3547451),(892,824254950485901447),(893,34760565381074806249078826),(894,3514641),(895,6936816843775835016753970621267974),(897,3318039),(898,3186971),(899,11585037196439035723823),(900,1711429987989159965),(901,3318043),(902,113811198722191),(903,4464630031478080127036),(906,3318049),(907,3350817),(908,216057524879400),(909,75264524655624065786445995),(910,28991799358),(911,73146875099735434166681735),(912,12416393279),(913,162181455118376),(916,3186987),(919,1085495068646301872),(920,1058460275534078091),(922,235225534455054903770786086934),(923,20334755902),(924,279805883901564223847603159054),(925,118211460325511),(926,3186995),(927,13355929156955920621615),(928,3350835),(929,3383607),(930,1040428282355720238),(931,16712106041),(933,3547447),(934,8929264565456276480169),(935,3383611),(936,3416379),(937,113809252540462),(938,1085481323207401670),(939,6899906541816393212043),(940,136355079839911),(946,3547457),(947,3187015),(948,3099395317538511470598),(949,218258695880776),(950,3318099),(951,63140195989465449921002314865865793583),(952,224306009833544),(953,68010231737543660301041803),(954,59485062437019035034756677438475403335),(955,3187019),(956,6936818042713054306451),(958,3579078226248215167008),(959,3481935),(960,3514703),(961,132505110650929),(962,186372858675272),(963,64685206127272410331078795),(964,3383639),(965,8080516174183870578843),(966,284755528881373903497283764246),(967,55616380669045303061651592),(968,3514711),(970,9187564032779745624237),(971,1630365194696540234),(972,3416411),(973,3514715),(974,1824024375511933004),(977,61057026490673648194666635),(978,13577312604388663763017),(979,123709018448075),(981,1044962122311327951),(984,34156139369264188121284678),(986,1121523315976298665),(987,1052283189531956009201350492207),(988,118209782145048),(991,36271907132035531643879464),(993,1634868794391068720),(994,3416427),(995,1103514961828012178),(996,3481963),(998,1085494518957547718),(999,33853944816845430664527916),(1000,103915929821352),(1004,36574175493948579256852512),(1005,31435871654542306642878486),(1006,1058466322915647686),(1008,1117021357562339383),(1009,32342270821803553923932174),(1010,3449203),(1013,297140974715045566830726447156),(1015,100949254004974105169363023),(1017,4464634542775094444088),(1018,1094492919233069190),(1019,3449191),(1022,74962293200719307437859016),(1023,74962293200719307437867208),(1025,126457662332999),(1026,522476936711864382),(1029,1914160141344309296),(1031,423372453860212768),(1032,3383667),(1033,226507180834876),(1034,28186492990),(1035,599232500292500700848365093064),(1036,34760417753075723381891134),(1037,569515288634114005683500318854),(1041,95667176218673),(1049,131953073455153),(1050,7140022264638931450027755482890272),(1052,136351656902713),(1064,1116992773615460380),(1065,554653358406269981156457267232),(1072,1080949679992873053),(1073,22655974081894020179768051088326733552050003206176),(1087,12483674175),(1088,9150593984535890436142),(1089,121510733471942),(1090,131951059410991),(1091,9150639005139001606187),(1094,9150593984536427307062),(1096,1117015865104793657),(1102,9150593984536695742522),(1112,8265123242997524987979),(1118,1062225701984066208323351543830),(1120,22655974087340532521169724852962050419034373406752),(1121,9150666047630171045977),(1127,56825306493165181198278796),(1131,1053965465691201632),(1137,62870636662090919568351371),(1144,35062427860562944377454624),(1145,1094495120404390089),(1146,100949475365906288218857546),(1147,113813011112078),(1148,968358042658816138),(1149,3383655),(1150,257522660594037597616292093966),(1151,9150621011627119288416),(1152,9150621011629736509529),(1153,69520134534379144507187334),(1154,423372453054775325),(1155,8671005660219421368459),(1156,783720353071489158),(1157,932357836364963985),(1158,1990762),(1159,83571004678233),(1160,3449209),(1161,3088705),(1162,1445722008624889912),(1163,36574286156376083016319008),(1164,933994),(1165,73450914556265487358607560),(1166,981896331680506002),(1167,13872496542763753201752),(1168,83022926962826),(1169,27716730942),(1170,3088695),(1171,4464634535077439062072),(1172,3579091739248066805792),(1173,3579091737048506679328),(1174,36574286196931022469922886),(1175,131951059804241),(1176,3099395317540793450536),(1177,3481959),(1178,34760565381074805980643366),(1179,36574286196931022201487422),(1180,1117024664621293736),(1181,8855491110955570561071),(1182,1058459725174284427),(1183,8634058113479888216111),(1184,34155991750262405615443985),(1185,1053962173196869770),(1186,116562259992721),(1187,1094475876802961555),(1188,954876934080757899),(1189,1058448728514674830),(1190,91277699689437103546294314),(1191,70730204160228680669446282),(1192,1441214006924009504),(1193,28723363902),(1194,129204092354606),(1195,118210788794503),(1196,12483739711),(1197,50179614501320403205255507223513284614),(1198,11142315338119512449038),(1199,11142671185715952746510),(1200,111225640025567413313937456),(1201,34456378341592113233592338),(1202,1396182408629731366),(1203,126455515504777),(1204,1040432681274695830),(1205,175925820325936),(1206,118211527385238),(1207,8892366588004559020166),(1208,2629947),(1209,7626978365443625745080110457028633),(1210,1044962122311065775),(1211,136905372786872),(1212,792354772017463856302777679904),(1213,132506252337312),(1214,3121523),(1215,1441184870067208224),(1216,3514721),(1217,2892097),(1218,3579078221850168655904),(1219,22482239550),(1220,132506252288160),(1221,3121473),(1222,14631485535),(1223,120407060603014),(1224,102814874558598),(1225,3383643),(1226,2892123),(1227,2842939),(1228,707150362641645626),(1229,7626485627525553365355790273511464),(1230,1013431426891784399),(1231,1040449725382910154),(1232,3481903),(1233,14362984543),(1234,36574249190830341827788832),(1235,2629943),(1236,3449175),(1237,1967626490880622324534787782803488),(1238,3800452647788931833870),(1239,3547439),(1240,1040432131183337622),(1241,136345952133207),(1242,3416445),(1243,36269877760486248263516184),(1244,213310893555784),(1245,11437499272096421175318),(1246,1491007),(1247,4219246331805963177450369021198472),(1248,240188780772721977534689181728),(1249,842269349062525062),(1250,120410953146515),(1251,986402131471908998),(1252,3383631),(1253,136901614297260),(1254,34760011924705551143452694),(1255,119854485659731),(1256,12550070355),(1257,6862972475087537242144),(1258,11806195462790361382941),(1259,3468402267056396288026),(1260,1044962120432017583),(1261,1040432130981970062),(1262,1085489020191482032),(1263,128653330300989),(1264,1425471),(1265,8892344067255361183910),(1266,13208413754460270542886),(1267,128650578813027),(1268,133056611278947),(1269,8634085096041432768608),(1270,7932928714642596003993),(1271,842269899086766219),(1272,932347939015483531),(1273,118211795402899),(1274,9150670557827942449320),(1275,842274297670213779),(1276,3481969),(1277,123159933321309),(1278,8855495627750747005067),(1279,1080987070167130256),(1280,3357663246472329019406),(1281,1040445877024571527),(1282,6789217054780376113288),(1283,1441182670238515217),(1284,6494024117452704669832),(1285,3039553),(1286,130307833077932),(1287,1085496168627437740),(1288,36573880323514957748928556),(1289,74962293200719305290121384),(1290,833263249520951440),(1291,4280058990355221512224),(1292,4280058990354952880157),(1293,1925178),(1294,932325396946477190),(1295,113809252556943),(1296,5050894430247727597098712604917782),(1297,968389379008577670),(1298,75264524642109965081100456),(1299,118210788909194),(1300,7933036814229268979851),(1301,7674750867052342616200),(1302,4464580491881910616120),(1303,98967926169768),(1304,101716906614956),(1305,17833685210871661313736710),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,16643956851),(1309,3416435),(1310,32644945066126123295170586),(1311,4169446096401391386672),(1312,936862532081139847),(1313,1666398390298755122),(1314,1053944579265749130),(1315,8523413684433464967302),(1316,8633913992245169733770),(1317,83568722632727),(1318,93469629595694),(1319,16108044397),(1320,132505379938511),(1321,85222285721734),(1322,13208332681418425950255),(1323,8302003221998886633617),(1324,11585073225236054728730),(1325,1058466322848465038),(1326,11806461176817576706080),(1327,111225640025575111036100625),(1328,6789122481387425939603),(1329,284744949599716521992184397846),(1330,936859236700323945),(1331,103915594293390),(1332,96218677321870),(1333,109411771653779054783848495),(1334,8486484121854260568154),(1335,1103514963975757970),(1336,1085481323139809415),(1337,3948026603128125538351),(1338,123709756661920),(1339,132506252443855),(1340,1711429987989159996),(1341,118211393167510),(1342,8302003220902260686987),(1343,1657386792460615728),(1344,1040449725315760270),(1345,123709890977992),(1346,936862535503896711),(1347,136905439903965),(1348,1080963428250878096),(1349,9150670557827942711496),(1350,8265082711149895884847),(1351,1630427866859126826),(1352,40213812359073285966371493427047792672),(1353,136351858401432),(1354,121510196502728),(1355,136905439903956),(1356,1711504754847064124),(1357,1121530463741853896),(1358,34155991790795352554471462),(1359,1085484072456224913),(1360,1914089222441615402),(1361,15680011712221449371662),(1362,1085491219147604166),(1363,8486326530506415587462),(1364,8966158069548157690003),(1365,132506252378321),(1366,1040455773166624934),(1367,15101173920),(1368,100617260679225),(1369,16712106153),(1370,118209782145162),(1371,828762948898070675),(1372,4464630031477811691576),(1373,1035943925054292115),(1374,3948017612972844769342),(1375,436899197137535038),(1376,2765610939821498284230021471805720723525681184),(1377,1441185969377378333),(1378,1080987619922919581),(1379,130307833176236),(1380,7505387856700126030729720984199195),(1381,109413823348873),(1382,1121528813870252208),(1383,1085496168627806416),(1384,810744151671111819),(1385,8523206506205483950226),(1386,129206845071506),(1387,1040449725517127830),(1388,1558298803491651610),(1389,114363102093451),(1390,29319845736440270149648410),(1391,1085494518957400233),(1392,12987052816778052313120),(1393,1035925232752582790),(1394,27918057534),(1395,3579091737047298474013),(1396,824251651682672790),(1397,100616656593031),(1398,3579091738698310991904),(1399,3984911084076289884192),(1400,423371354281492506),(1401,3468267139824309649430),(1402,14430126215),(1403,114363102478471),(1404,1693455172837998696),(1405,423369154452783121),(1406,932356183674699911),(1407,1085491219147604103),(1408,1035946125889749192),(1409,11437499272096421175334),(1410,8486466158589753508040),(1411,13577312604388260962351),(1412,8486331036855090659496),(1413,15906644173),(1414,85768014356507),(1415,13208413754460270772294),(1416,136904701657257),(1417,1040455771153162409),(1418,1121498023584923801),(1419,4280153591239116816464),(1420,1049437680969285774),(1421,8560329705974331457736),(1422,1040455772629491847),(1423,136905574195431),(1424,936862535235461255),(1425,71032878418060948539039944),(1426,1080992019110232231),(1427,1711504759947231292),(1428,13208990254245236981830),(1429,98416425255046),(1430,127008023134415),(1431,1121528814205984976),(1432,69520060747405050101547142),(1433,101167352135815),(1434,118211795427475),(1435,436899197540089888),(1436,4169446097500903030832),(1437,34156139261155254525624352),(1438,8486488679886492393677),(1439,15975159621799385645078),(1440,70730683825120790760251596),(1441,8634058125577939419334),(1442,1085496168627699916),(1443,13825204315),(1444,27448025128),(1445,1121529914053157077),(1446,4169432579004030124064),(1447,23287545918),(1448,616566985867583821208428699680),(1449,1013430326641533073),(1450,1053937981860438159),(1451,9187307273168448094256),(1452,423371354281426970),(1453,36574175471422334782791712),(1454,127558852591655),(1455,127006881423399),(1456,264944558653512676857186967592),(1457,9187564044875917402320),(1458,1040449725516931207),(1459,3468267135425726201894),(1460,1950092727538876448),(1461,1085495067438088337),(1462,1116992769454735392),(1463,14020610977884839313457),(1464,4280068013498871275549),(1465,1032477055856009047308482863186),(1466,69521130771167260804972683),(1467,4746653365566915466453483746058440),(1468,12322934001327489499150),(1469,792729753094414482),(1470,1666466560019808338),(1471,916150591401302634678472015922),(1472,33853797224871843798024232),(1473,4169455099202062680104),(1474,1013423729169260689),(1475,75264524642109967228846280),(1476,104580016172208746046119962),(1477,34155991687202664580775968),(1478,7416487421928285585556),(1479,132503232192657),(1480,11806461196059500052505),(1481,8929174493463661822102),(1482,14020070494803673833564),(1483,14429085767),(1484,104580015920006067334496327),(1485,1089990971021230278),(1486,1085494518957662409),(1487,9187573052624927908041),(1488,132506990485703),(1489,118210789040281),(1490,12322848430735546228806),(1491,62871706699349633019265160),(1492,14429634631),(1493,28454928443),(1494,198465338834984),(1495,35062427860563494133268512),(1496,36573585135081778856820761),(1497,64987585052536518210691208),(1498,127008761258150),(1499,127008022913159),(1500,968390481809039495),(1501,1855517135095595040),(1502,118207768879242),(1503,63475173277808086433841299),(1504,1441218408795824169),(1505,51681006321696),(1506,22655840261083459828800910187966128533742105092128),(1507,2454411750822145110834544749379616),(1508,940931148387079202435282485308),(1509,4908803691883431086592124913459233),(1510,1089990971021205705),(1511,1089998118048161993),(1512,1085496168560730313),(1513,14429085719),(1514,1666466566462398514),(1515,1094477526137757862),(1516,14765654112),(1517,121510733349021),(1518,136904768422005),(1519,32038452888361113923944458),(1520,896308694488260742),(1521,828762947018899495),(1522,8929061901822569136274),(1523,1441253589745270816),(1524,136905574121529),(1525,132505379938449),(1526,1121523315976560841),(1527,1585320400987529296),(1528,6899915548466362048683),(1529,1121529364297343197),(1530,136905439977673),(1531,136901614207129),(1532,1441185969578901536),(1533,8597223188072423153814),(1534,175925820260384),(1535,69823804979453883109982342),(1536,136905439715529),(1537,17531343052985563827470346),(1538,4280162592940142247998),(1539,6899780417384910430241),(1540,842273746773524627),(1541,136905506611381),(1542,134706416484541),(1543,136904768413865),(1544,6752269527285920612497),(1545,15101173963),(1546,599232499111764944048062873734),(1547,1117015863091470423),(1548,842273747646120104),(1549,9187523510829667696793),(1550,136905573720217),(1551,53199119357155448965939336),(1552,134704336044232),(1553,9187564044322335940742),(1554,1666395090622799925),(1555,6937391252185562137352696987500616),(1556,1089990971021189321),(1557,101167351906355),(1558,6752319075129433923726),(1559,64383048328715367900954771),(1560,1711434386572542012),(1561,224857711607857),(1562,6368958884011645846577117779017768),(1563,120409073868934),(1564,114363101986891),(1565,1612398074985767010),(1566,8855486620551492485288),(1567,133605092679827),(1568,1085496168627699915),(1569,1058460275534569670),(1570,9187564044874306650313),(1571,9187564044874642219212),(1572,1085485721589465289),(1573,1085495067505270953),(1574,1085495067505197165),(1575,8634058129426297249993),(1576,133606837706953),(1577,9187564043226314367183),(1578,1085496167017054313),(1579,31131758528153741401669642),(1580,13208332681419164295238),(1581,1040455772629557383),(1582,1044962121035997319),(1583,127008023109779),(1584,134702590951592),(1585,136904768299161),(1586,136904701190297),(1587,792729752825897095),(1588,1842005786189193256),(1589,936862535436583047),(1590,12618090910408166268950),(1591,11806425148020893278240),(1592,1094492920844198035),(1593,6530931122447393611910),(1594,93694038682141518159069203),(1595,111829881547431942942285874),(1596,13651113095330943262802),(1597,134706416558269),(1598,4464639049123836264488),(1599,111611974123661),(1600,104575551798932480008347677),(1601,931005871208383140415272714336),(1602,116009685147786),(1603,118211392749703),(1604,32038674276311596202786826),(1605,3579091737047298605085),(1606,824254950418817166),(1607,4464548965033506504729),(1608,579421832554398342737652990090),(1609,1711427238203187229),(1610,1819518574713471015),(1611,936862535503962251),(1612,103916399558813),(1613,1441218405373222944),(1614,14020966698481713848352),(1615,213308745850927),(1616,123709018407069),(1617,1441184319908610073),(1618,222104838873135),(1619,1058459725644292241),(1620,1085463729074946190),(1621,932356186829086859),(1622,8486322025257252274310),(1623,1044962122311000233),(1624,1544801199621603384),(1625,8855274904080005603375),(1626,8117409665079062012051),(1627,8117414157133615882380),(1628,1049465169229701254),(1629,1040428282691272873),(1630,544755278406032920444406988938),(1631,10403111055),(1632,8633913987295756763182),(1633,10469482555),(1634,9187559539076595622088),(1635,1794162),(1636,1794154),(1637,111829918476942290041921591),(1638,616567288431679163471442337991),(1639,164380478373928),(1640,1878064824006098994),(1641,1121498024188764299),(1642,4543799557155107736773363735101585),(1643,128107534688406),(1644,16711614581),(1645,599232499111764944048062873743),(1646,127008760782983),(1647,1693419988063158328),(1648,1441184319505956881),(1649,1085496166949920910),(1650,1121528813870399654),(1651,1022436975872401546),(1652,14765260895),(1653,1053963823470960778),(1654,13208990287230585815110),(1655,1049465171377447046),(1656,71333560143779537324466315),(1657,9187491972986416201912),(1658,1117015867252736089),(1659,13651113095330943262770),(1660,1085496714558021774),(1661,113259361722383),(1662,13577312602188029493265),(1663,14630527069),(1664,12986944728738331623453),(1665,576949579437753854169768378502),(1666,10469777441),(1667,51681006338090),(1668,164378196393990),(1669,17531121683048928624328710),(1670,56826413423925238221193362),(1671,1089992620489990290),(1672,747786514375139103323181146126),(1673,13355951674954057474095),(1674,299616551934922590019721297952),(1675,8523328107792261324935),(1676,8523413693231168536710),(1677,1094503917571063974),(1678,1053944579802652841),(1679,127008760193063),(1680,995415378779332754),(1681,8043735295270132564114),(1682,6862977020473640075402),(1683,121510666248348),(1684,38219726897248574526288257150740004896),(1685,1085495068646342832),(1686,833266548525547670),(1687,12322906976431257542726),(1688,34156102430726847872761873),(1689,133605092409491),(1690,1085463728873414798),(1691,968374537145409671),(1692,968389932053233811),(1693,119857237205085),(1694,1089984367642452046),(1695,64985297250897379621060634),(1696,299616551934913580619765579808),(1697,1013429777154179228),(1698,56826413423925238221193367),(1699,8486321992267675230262),(1700,842269348727054478),(1701,1013429776415981724),(1702,1532010),(1703,72846340763301508094984358),(1704,123152886276113),(1705,968389380820631698),(1706,1040455770549117063),(1707,96217066512527),(1708,127558852501670),(1709,96768768532615),(1710,130304208887976),(1711,1085466478122492072),(1712,132503232192687),(1713,1062978720112394410),(1714,75264561576132708304060583),(1715,222657614946376),(1716,6789226075725338370219),(1717,74054823978158554413744268),(1718,13208386729564038815782),(1719,569518311428350432569763545120),(1720,13577348635934797389871),(1721,7416311777694326096017),(1722,179773641162792),(1723,1121528814205984944),(1724,3948013103325701980174),(1725,132506252443860),(1726,119853948723275),(1727,36272091640024608841080881),(1728,11585046203638290464813),(1729,1121528812594897041),(1730,1103505618394939548),(1731,34156102475776040702181446),(1732,20106906178302179030057763946944225327),(1733,16107659373),(1734,129204227498030),(1735,128106460790951),(1736,1080981022584717456),(1737,8855450586257318068368),(1738,1103483076057931942),(1739,299613227610293090022374932524),(1740,1049465171444646094),(1741,98967926202513),(1742,224306882388040),(1743,96768768655499),(1744,8929061902373466046630),(1745,1013426478284095630),(1746,13288783958),(1747,117655865139289),(1748,14094090326),(1749,945838393240854617),(1750,100615448084504),(1751,1085491219280551951),(1752,1925234),(1753,128104850071694),(1754,8634058125027780444298),(1755,1121528814071316649),(1756,1121514518809747640),(1757,15033565217),(1758,918845935957803149),(1759,1121531011081502901),(1760,6789217058629136621704),(1761,510078449605640837871411118112),(1762,8744810635517526139046),(1763,933978),(1764,70428415458710739180142726),(1765,96768768458791),(1766,1058457524674879630),(1767,1085496164869308521),(1768,599232499111769452597506064552),(1769,8523413690482456576143),(1770,599232500292500697545736077446),(1771,1842181162589323304),(1772,828762947891437703),(1773,69521130766643865874161798),(1774,792729752087707787),(1775,1040432681274515591),(1776,1925210),(1777,1121523863249158325),(1778,932341339932188806),(1779,936862533691826311),(1780,828762948898177171),(1781,12618554794363924963398),(1782,1053967119656853683),(1783,9150639029324163661929),(1784,8671005660219421343883),(1785,1085463728873414795),(1786,13355924648408021327914),(1787,1094498968359288949),(1788,128103306305670),(1789,1085491219952951499),(1790,8892344073854645821638),(1791,16242204859),(1792,968375087236792473),(1793,995415928602190022),(1794,39881586462531092713983585345520926858),(1795,38884584388056541050793358869004468358),(1796,134706416476340),(1797,554663029812948510225348640830),(1798,126451555590243),(1799,18438258805648117498970122),(1800,6863017558368784269427),(1801,15053088161831360036940),(1802,1121531011685253288),(1803,75264672265609850461593800),(1804,13872496542763753201720),(1805,10847144907794660253719),(1806,1532018),(1807,896317493198766215),(1808,1094477526137757831),(1809,6899911046515666509959),(1810,74962256293718159898493070),(1811,12455253473811332498315079917485161951927818017666225477697568),(1812,69521167570066619963097222),(1813,940945655496914586780666634288),(1814,2454456319384306705574592751460384),(1815,50180425800181033961131493015947657256),(1816,101717107900569),(1817,1040445877024596103),(1818,1058442681200550027),(1819,1040432681274704047),(1820,1990714),(1821,1914089222441812010),(1822,12987016787981838319633),(1823,932341891634380939),(1824,824255500577259655),(1825,932345739992227975),(1826,599232500034174211926862971030),(1827,986402681496150155),(1828,8892389113150192607367),(1829,1121530463808970936),(1830,1085497267669303441),(1831,123708950970513),(1832,123705796829329),(1833,616566985978840816230501834956),(1834,132506252337245),(1835,1657386792259280913),(1836,8486515704233438339277),(1837,3579087224650907090984),(1838,123709286514833),(1839,34155733450810477590773809),(1840,15053088153034193207368),(1841,1049465169229701263),(1842,123709823811791),(1843,1121528813467541680),(1844,11843327642267988451354),(1845,891425031574052344718489354278),(1846,136905506594969),(1847,123709286899872),(1848,1855517135364096048),(1849,3579087224650907131951),(1850,136349643120727),(1851,72845455256526777952116878),(1852,75264561576132708304052391),(1853,963836847221071904),(1854,8633913992795529773222),(1855,100615582834826),(1856,7416419864085382987921),(1857,1085494517279621265),(1858,936862535235256395),(1859,7261399777570449922909246547361830),(1860,103916131229862),(1861,508958438899179552),(1862,27716730939),(1863,8929061902373466005673),(1864,123709823328401),(1865,792727003308638254),(1866,1441182120080048145),(1867,66497856824778177679360139),(1868,1711431636585504828),(1869,113260167282749),(1870,108202661326189092844003375),(1871,1121528813870096557),(1872,932341341542989959),(1873,1121523314097201318),(1874,1103503417291497651),(1875,871575681714572170034147491857),(1876,101716571005070),(1877,1121528812259319953),(1878,788225053955334286),(1879,842269349196734606),(1880,4169387533112218869792),(1881,16106528815),(1882,36574175471425634928410672),(1883,12618469225971206258775),(1884,833266547921584281),(1885,123705326968925),(1886,1116992772810154000),(1887,792356585258722878209776803872),(1888,981863890114289680),(1889,134702188167317),(1890,8634004018602950934590),(1891,56831352556529929865878990329846833225),(1892,22107777143001481474512890192025815066358541959200),(1893,6493974569610130817105),(1894,436900295977967656),(1895,119859250946183),(1896,72845418363038630533013646),(1897,1121508470824566965),(1898,66498483964537087903039633),(1899,1121528812595151032),(1900,39216688545572550453213186462837874828),(1901,66196547657538609962229900),(1902,55617266144289887205113992),(1903,1094492919233421465),(1904,6789217058629136621718),(1905,4464621024276342235168),(1906,62870046285209169762017416),(1907,9187433414645045977267),(1908,4243174508307478405146),(1909,13872496536165609562167),(1910,7859141725703172726934),(1911,111829881506892948957519927),(1912,1053962166686457949),(1913,707145415577936006),(1914,435803256654173686345998860422),(1915,1824007880823758854),(1916,936862535504150543),(1917,284752506234715910802440798214),(1918,13651707570481151828023),(1919,36574286124868479891259448),(1922,11142887365099632590862),(1923,8855491099955487432747),(1924,131947905556559),(1925,1855545176065015868),(1926,10201341985),(1927,127558852329543),(1928,9150422813660022513722),(1929,1116978477548707933),(1930,83569393999959),(1931,69823804979456082334638231),(1932,8929075414271926919334),(1934,436900847076180000),(1935,34155733495850322625019936),(1936,1008927827197329617),(1937,62870636653077122505597064),(1938,8117553796212875042955),(1940,127008023109782),(1941,9039994594235728453839),(1942,36574175471425635465281592),(1943,1103514962096447634),(1944,129199126544416),(1945,120410953375858),(1946,8892384612846214152361),(1947,8043217316984172036128),(1948,1094492919300546713),(1950,616567288431679147526644490420),(1951,1035937327380496551),(1952,1013430323420274833),(1953,13577312603838504894481),(1954,9187518998431128805529),(1955,4280153590688689913918),(1956,1040455771018895529),(1957,8855401009271242760281),(1958,7896044216647773003834),(1960,435805674616520401644369838214),(1961,123705595469969),(1962,842273747645841542),(1963,74962256293718160435437736),(1964,614091105900292554434501009580),(1966,74962256293718160435380270),(1967,1040432681274703918),(1968,72846267097939996992471174),(1969,8671005660219421614219),(1970,584378731421040985658298343599),(1971,299616854830509825973505589292),(1972,119857236893723),(1973,824255500577480843),(1974,36574175471422334178689049),(1975,1035923583015133318),(1976,11142342361366476963878),(1977,837753100084658209),(1980,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c780c379166d 0x3b141f68c969e07 0x1ee46d5849f157e 0x147c1bc86f508b6) (w 0x3c0c4378f010a8e 0x1afc6b78bc51582 0xa3c7b5486390c6 0x2f162bb887a9583)) (q (w 0x1ee42828e451b55 0x34a4287851f10de 0x1fd44374e459ade 0x39144318d290a1e) (w 0x23c41c28d409a53 0xde445486850a8e 0x2a2a478cb37070b 0x2d0c228839d0852))) (q (q (w 0x23c66b788f09a83 0x6b414586330cb5 0x25bc49a8329114a 0x228c4548f11009a) (w 0xde45fc496f874a 0xde4491875b17f3 0x70c3ac896f061e 0x37c5c98181035e)) (q (w 0x23c46d58505096a 0x35bc73d800d0226 0x23c613f8d2910c6 0x39ea4b7c04d166d) (w 0x1fd643188f10fea 0x218e14781c304d1 0x39ca3fac7f510e1 0x2f0c64d870f0a36)))) (q (q (q (w 0x248c3ad83611c5a 0x1db476348f186f2 0x326c13a8ca51356 0x24ac4948bc30aa2) (w 0x1e44491875b0a1e 0x198c44f837912a6 0x24c41e985bc8edb 0x238c4154d299422)) (q (w 0x367c0d78d2904fa 0x32471c27108b6 0xc8c42088e3128e 0x326c1c98b91061e) (w 0x1fdc4fd85550aa2 0x24a44958bc30eb6 0xde42c08923102a 0x143c3b6886706c2))) (q (q (w 0x1db644f88cb10de 0x32943538d670db1 0xd845e18c9b0726 0xde449188010eb6) (w 0x38b446248e38a36 0x34f245fc4f7117e 0x174c6264947978e 0x2eba5e3c6ab0dae)) (q (w 0x1b243fa4baf8d0a 0x2e443688926989b 0x248c3ad8929064a 0x212e478884a9a53) (w 0x444694883b108a 0x2ff464d8e729a53 0x31e44524d3d9146 0x1b641b088a31152))))) (q (q (q (q (w 0x23c44524d6792f2 0x22a2478c66b0b4a 0x23c469e48e391c6 0x146c4bc8d6711c6) (w 0x1f9449188010eb6 0x34a445f48e3902a 0x127c55d8c1501f6 0x254c3c888670a7e)) (q (w 0x26aa45fc9290a82 0x28b43fe832307a2 0x22fc64d8c410ba6 0x1d6c13f892b08b6) (w 0x219c3fa86c51246 0x240245fcc4d10fe 0x30540888f111096 0x143c28f886f138a))) (q (q (w 0x1fd42c08867117e 0x18846eb484b989a 0x174c1ed86571b3a 0x1a1455c86ab0646) (w 0x248c3f8845b1002 0x1d642288946917f 0x197c5e3822f1b8a 0x9c41918f590cba)) (q (w 0x22a41b08bc30726 0x24a4400875b117e 0x248c3f8892b08b6 0x183c10186ec917f) (w 0xf4445488e91b3a 0x1ff419186cd0d0a 0x31042e98a2d0d56 0x116c64d88bf07da)))) (q (q (q (w 0x24ac3ad87f10f8a 0x22fe4918ae51252 0x1b8c22a84b114a1 0x1b1445f48e9811e) (w 0x1fd4626884b009a 0x2f0c43548bf84fe 0x16c030826b04e2 0x36ac0888f1091e3)) (q (w 0x359c36c849f06c2 0x24064bc850f10de 0x22d41ff81111751 0x181c36b43ff908e) (w 0x228c45983b706c2 0x1d9c3bb83ff0b4a 0x248c4008c051372 0x27d21dbc9530f02))) (q (q (w 0x2f0c36b82710c42 0x23a41db88a906c2 0x16142aa853f093e 0x23c436289010a82) (w 0x145c28f852512f2 0x20043ad8ac10a36 0x13440a87e51246 0x143c43789c5001a)) (q (w 0x1fd4626884b117e 0x2aec60a43b784fe 0x147c3dc8daa87ff 0x4d22c2c50f10de) (w 0x1b041db460787c6 0xe41f543b78fea 0x294422840398bee 0x34ec2c289288bef)))))) (q (q (q (q (q (w 0x24a23bbc14f13c2 0x340a589e11a76 0x23141be8e268feb 0x143c44089911176) (w 0x16041758e290fea 0x132a3fac33d076e 0x53c3bb8d3b1522 0x1dde1db87f50016)) (q (w 0x2cdc4658e2d11a1 0x21bc3dc83fe8feb 0x1fd4287851f0b0a 0x16163bb887f10ce) (w 0x2a44371804d1b85 0x1740a78df31a76 0x16141db805f00ae 0x2664705477784fe))) (q (q (w 0x160402688c111a2 0x34ec78e47f5867a 0xedc3bb800d0296 0x215c02689048eef) (w 0x34ec1388a910a1e 0x2c02e814f16f6 0x16163bb8585076e 0xbac2c28a230fe9)) (q (w 0x34ec5484585876e 0x374265800d029e 0x227a2c2c3b70b0a 0x1b2a1c2c379070a) (w 0x1ee46ea45858b0a 0x81c573885e8eef 0x1604429836116b2 0x370c22d8ada8feb)))) (q (q (q (w 0x1fd44338df31256 0x4ec02e8151009a 0x258c3428bc68feb 0xb3c13881e30462) (w 0x2bc44078b590726 0x1fc4400845b06c2 0x248c429892b0eb6 0x34060814d0b02)) (q (w 0x4ec17587f5009a 0x2f9c4f647f5986e 0x37cc5bd819b04e2 0x127c48788e310ce) (w 0x248c6d6875b1b56 0x1604287886f0a3e 0x27140a8804d00ba 0x2714006850f10de))) (q (q (w 0x30dc3fa850f10de 0x16161db827f0b0a 0xe1479b47f58d8e 0x3b2443843858fea) (w 0xe14287886f009a 0x194c3bb48478fea 0x143c28f886f108e 0x16142d7800b070a)) (q (w 0x3740af465384fe 0x194c1c28a531b56 0x161436287f5076e 0x17c02b86e2870b) (w 0x181e30383ce8b0b 0x2bb2329c6c30709 0x1db4437850f009a 0x21c23b6c653070a))))) (q (q (q (q (w 0x34fa3bbc65313a6 0x4ec3dc87f58a8e 0x21c443f876d076e 0x1dde3bb851f0ca6) (w 0x116c7608adb1d4d 0x248c49589290f3e 0x1fd45e1889e908f 0x134423851f0f72)) (q (w 0x1746f9826b04e2 0xedc09d800d00ae 0x194c13f87770eda 0x1b041c2876d187e) (w 0x8244364385870a 0x21c443a89e910ee 0x21dc2be886c8413 0x826104886e876f))) (q (q (w 0x2dc031803716e9 0x8242438387010e 0x3c346dd8d0500ca 0x278443381770b02) (w 0x8261c2827f001a 0x21d443d881910d9 0x28e4602465390e2 0x35045c683ce8edb)) (q (w 0x3942878653090e 0x34144f0886f0212 0x16041048f0d1b76 0x8261c2817704fe) (w 0x21ac51c83610ae9 0x1b1c329c87110f6 0x36ea104c9e10412 0xc223bbc581171e)))) (q (q (q (w 0x1ddc3ab83291796 0xe1c04380bb1036 0x346ea8065090e 0x34142c08dbb02ee) (w 0x194a3abcf0d0222 0x278410487571ef2 0x301a104c38504fe 0x194c3abcd05029e)) (q (w 0x8261c2820913c2 0x28444b183231459 0x29cc3148b590192 0x7fa3bbc361040e) (w 0x1bfc3e781bb04e6 0x241c43683ab0af2 0x1a3c20f877710ee 0xd842ba86db0d22))) (q (q (w 0x20043cf8cff0b1a 0x26bc40a89a91246 0x21c428780410e3a 0x18fc175886f10d6) (w 0x4842c08dbb0cc6 0x2e222bcc8751e1a 0x121c39847778a8e 0x29cc31485228feb)) (q (w 0x1a444868361040e 0x1ddc2ba86db0286 0x20043318cff06c2 0x1e6438e89af1246) (w 0x21ac438804115ca 0xbac00685790222 0x148e43a8f0d04fe 0x5142984579870a))))))) (q (q (q (q (q (q (w 0x121c228800507da 0x21ac082886d0e02 0xe941d883ab10e2 0x21bc28784f509ee) (w 0x394070849f097e 0x15e406082c30212 0x205457289a90f32 0x341443a81210d86)) (q (w 0x27844338f0d1b76 0xe1413f858105d6 0x1d5c29143b18412 0x3dbc0974523870a) (w 0x3540688b310612 0x2784433852301b6 0x5dc10483b11e1a 0x102c22840d1870a))) (q (q (w 0xeac4368487025f 0x19943574209874a 0x6ec12d85bf071e 0x13e427a86ff0022) (w 0x6ee020850f0412 0x6ec4378111154d 0x1fc44d487f7135e 0x21ac74688150e3a)) (q (w 0x343648bcb10f6 0x16046dd827f05d6 0x219c43a8f0d0242 0x6ee1c280d113c2) (w 0x3322104c9031e19 0x1fc451c86ab1b12 0x143c43588671d1a 0xec44e2886e8763)))) (q (q (q (w 0x21d40dd820910f6 0x1b041c280d113c2 0x344682898f01a2 0x180450740d1870a) (w 0x38d45048215006e 0x3c340bb8ac11be6 0x6ee2c08dbb0522 0x1db2104c72113ed)) (q (w 0x127c104887b13d2 0x21d436382bf01c2 0x3c3400680e50212 0x13432942099a0a) (w 0xe1406881bb0412 0x180432d43b184fe 0x5b42b6839d085a 0x33541b8806d0496))) (q (q (w 0xc1c25c81c30652 0x1b0c16180e1061a 0x3408480e50762 0x36ec68282910376) (w 0xe140bb85811e1a 0x320ddc27f01a2 0x105450843b19bba 0x1a44347858d15b2)) (q (w 0x249c516879f0f32 0x8bc2a3892315ca 0xc3c1948871035a 0x36ac18683070386) (w 0xec406d80d501ba 0x36ec43a8291009a 0x16040dd813b1e1a 0x6ee13f80d1070a))))) (q (q (q (q (w 0x3b6c05d8037153d 0x37cc03280851412 0x1b0c10443b18522 0x16046dd8d050762) (w 0x5dc06881bb1e1a 0x115a104c27f070a 0x365a291c08d090e 0x128c38786d7046e)) (q (w 0x19bc1b08d07063e 0x1fc451c8eff0d56 0x20543f28e8d1002 0x42407082a11b52) (w 0x134435887b01ca 0x34140bb83b1001a 0x34478685811b76 0x6ec43a820904fe))) (q (q (w 0x148c4364209870a 0x21bc27a83a50756 0x26a4104849f097a 0x5dc1d8800d102a) (w 0x16046dd8d0510ea 0x13413f80d11e1a 0x369a104c3850376 0xec40068209138a)) (q (w 0x3c342c08dbb1a0a 0x3440dd827f02ee 0xb0c0704209870a 0x42407282090982) (w 0x5dc13f83b1001a 0x16046dd8f0d01a2 0x263c1c281bb1a0a 0x6ee1c281bb1a0a)))) (q (q (q (w 0x391a104c4ab1df5 0x8c5244385890e 0x1b0436486c517ca 0x148e0e68009000e) (w 0x1eda2bcc3731c09 0x1d743b089b51532 0x1b741b58623072a 0x21dc43c89e904f2)) (q (w 0x38a329c875109e 0x188c3e1465b94ea 0x116c37946659a26 0x21e42cc86ff9042) (w 0x194c2b1819310d6 0x196c0bb887710ce 0x2bfa329c0e31346 0x268c29186531bf6))) (q (q (w 0x316c36286c101c6 0x268c36086c50b62 0x35ec1c046538d92 0x12c41e083a30ac2) (w 0x2edc28182350a0a 0x8d60718653022a 0x2d1c4384653931a 0x45428283c50cb7)) (q (w 0xa7a11ac2350ca6 0x29c43fe43c583e2 0x194e0718aff0906 0x21e413c85d50cc9) (w 0x268c43a85a50ca6 0x21dc43d823510fa 0x1b0436285b118b6 0x8d643389a310d6)))))) (q (q (q (q (q (w 0x9401186c117c9 0x8d62918009046a 0x139e27384eb0b29 0x321a11ac6c90469) (w 0x148e11a84eb822a 0x194e0e680911491 0x2bd428284b11771 0x1664245893a8ccb)) (q (w 0x1c7c43383a101c6 0x38c29186650ac2 0x1b0411a81150012 0x9b45f8826e8a47) (w 0x148e36485228e43 0x19942b083a11af5 0x148c11a80e3022a 0x13ac4c682358d8a))) (q (q (w 0x11d211ac2350cb6 0x5742284523883e 0x1db602d84568ccb 0x38c25984fd0cc9) (w 0x17541928b8a8ccb 0x13f43b686648eef 0x1ede49f88668ccb 0x19923e1cca1032d)) (q (w 0x199607184b302ba 0x206e32d8087032d 0x1a04180826f0f6d 0x206c3b9857309ba) (w 0x16642cf83b91942 0x444071838709fe 0x3433286bf0d86 0x1dce32d82350226)))) (q (q (q (w 0x1dda34cc2bb0d31 0x1a5454d47778dba 0x9ac0e18ad08f6f 0x1ddc13888231b3e) (w 0x367c411481b82ee 0x1a04180877704e2 0x166c2b484dd02f2 0x1a643db887d1036)) (q (w 0x11f40ae84ff089a 0x19943b9845b090a 0x21e441b86bf0b5a 0x44443a865b001a) (w 0x263411a80e30226 0x12cc28141798d82 0x325a34cc15d0ccb 0x19f41d18aa7080a))) (q (q (w 0x30fc00685030966 0x5e453d82350d32 0x196c360898d01c6 0x188c3ec41798d82) (w 0x13c44088c788ee7 0x139c48f892d0fe2 0x175443d89e91472 0x140a273c87710fa)) (q (w 0x31e2278ca7b1a72 0x23ec4088b0f172e 0x1f665ca85a51002 0x2c0240dc49f18f1) (w 0x212e1c088478962 0x31e23ecc6850fb1 0x35c2429c6d512fa 0x202636a880913f2))))) (q (q (q (q (w 0x21ba40dc81b09fd 0x5e443a887909ce 0x9ac43344e78d8a 0xe94408881a90af) (w 0x116c32387b10fa6 0x1f6431185410b32 0x21f42ea85a50d0a 0x21d443c887710f6)) (q (w 0x1b140bc80e309ce 0x206e379882089cf 0x166422d848510d6 0x21e443b8ce902ee) (w 0x21fe36286c901c6 0x38c0ae8dc9152d 0x220466684fe9103 0x21fc2af85350a6e))) (q (q (w 0x139c0bc823501c6 0x220629a8d9890ff 0xe7c6008a970b32 0x139c43f89a31096) (w 0x2be2273c17901c6 0x69c3eb8dd11222 0x188431e86470356 0x27f422c89091ac6)) (q (w 0x175411a86cb081a 0x11dc242845b10ea 0x38c32d88790b32 0x5e4273887b0d0a) (w 0x188c2c18c788c7b 0x18f427e8c148b07 0x160c43b86c713fa 0x263424f84b5001a)))) (q (q (q (w 0x57422d88750baa 0x38c32d88790b32 0x139c43d8685046a 0x22143bb458382f2) (w 0x21d436589fd10ce 0x196c2cc848508b6 0x34071859b02ee 0x44441b82350226)) (q (w 0x5e443c85830a06 0x361a31ec4e7131a 0x18f436388770b4a 0x116c2c184ff074a) (w 0x21ec4c680e30b32 0x21d443c85d502f2 0x9946b1458389ce 0x44c55d8b0b1726))) (q (q (w 0x135c56a84550746 0x18f636380e3152a 0x358c43386211011 0x341c3840d13fa) (w 0x1a1431e85030226 0x160c2a087d910ee 0x21e443d8c29046a 0x139c4c688750cb6)) (q (w 0x330c618477782f2 0x19343ea89b510d6 0x344fe8867110a 0x135c2b485030226) (w 0x1ddc22d848502ba 0x15043ec88770d8e 0x21e443a85d50b06 0x5e44c6865b10f6)))))))) (q (q (q (q (q (q (q (w 0x160e11a84e701c6 0x1d843bbc80b1ac5 0x208c0d689510436 0x27f4187832f10ce) (w 0x1a6c43c86cb1e7a 0x33a40bb848508b6 0x13742cc84ff0896 0x13642818113001a)) (q (w 0x196c6148a9b0702 0x38c2c1887d02f2 0x86e11a84e7131a 0x864035814f00c5) (w 0x174c60781ad032e 0x21dc2d286230f62 0x1134006821b0d8e 0x44c08883a50896))) (q (q (w 0x140c27f845b090a 0x136434d859919d2 0x21f454d838109ba 0x21e443d8c290b06) (w 0x139c4c688750cb6 0x5e60bc823501c6 0x1b145a28cef1bf9 0x120c11a898d167a)) (q (w 0x1ffa10dc17901c6 0x35041dc8a8b0866 0x160e639865c89cf 0x157c29b8c490745) (w 0x5e40718a770ac2 0xa4c79147d58436 0x65c0068087035a 0x44c0888acb0656)))) (q (q (q (w 0x135c26e85030d72 0x17d44bd8b430ae6 0x29dc56785f31942 0x15ce0718483046a) (w 0xf40cb83311765 0x2c2c22a865d0152 0x32842b983a11826 0x139c56785f50be6)) (q (w 0x1f5411a821b0906 0x38c0bc8a7712f6 0x343fa81968153 0x18f428181130222) (w 0x2a435f8c291942 0x86c3ea897b14ee 0x5e40718483046a 0x38a10dc9a30153))) (q (q (w 0x366456745738b32 0x196c2b986c50a6a 0x18f610d80a902f2 0x2aaa3eac3e10799) (w 0x86c054865b108e 0x38c0bc863d091e 0x5e61b0886a8153 0x114210dc1cf10cd)) (q (w 0xe8c1dd863d8a6e 0x38c2b985610abe 0x1fd605489a3131a 0x202622b805b08f5) (w 0x2a411a899f0786 0xefc441480b8fea 0x212e2b0855f0746 0x1fd405480e30ae6))))) (q (q (q (q (w 0x65a3fac80b0cb6 0x4442af859b092a 0x123c1d184b10a06 0x120c32d89a30912) (w 0x1f8a405c7f501c6 0x1844ed88671b5e 0x21ac43b853f00b6 0x202c36486c502a2)) (q (w 0x271400684b10152 0x157c4d1859b02ee 0x8d4244848f0746 0x120c24a88210cb6) (w 0x21e23f1c7f501c6 0x1b2443587e30dfe 0x1fd40bb86c510ee 0x81c35146ff8cb6))) (q (q (w 0x6bc0e7886704f2 0x1f8c43c80a90dba 0x1b1443b86c910d6 0x9e45a646a38cb6) (w 0x17246cf85d310ce 0x2a405983610d46 0x21ac3f1887908b6 0x271400681770d92)) (q (w 0x8d432d89a30fea 0x196c36285b10dfe 0x196c36080e30b36 0x38c4d1865b1096) (w 0x12c40ae46a38152 0x1fd40718b2d0dff 0x1ae2405c6a30152 0x212e59681ef1e2e)))) (q (q (q (w 0x27e412d8b5f0c99 0x1b743f487e7135e 0x1f9e3fa845b0152 0x1ae42e9830f1715) (w 0x19ac342887d0d6a 0x1ec43388850fce 0x16c430b8a811956 0x127c0bb884b0b46)) (q (w 0x3cac23d859b0a0a 0x202c43c887b165a 0x116c11a86dd0786 0x1a8c24280a90fc6) (w 0x21aa3f3c0e30fea 0x29fc3ef876517fa 0x1a8c242845b110a 0x1f8c43c87f501c6))) (q (q (w 0x17429f480b82ee 0x113422589db1492 0x202c43381cf0ba2 0x263405486a30fea) (w 0x3d5a425c5b110ee 0x36cc08c81270d72 0x73c4ba808f1726 0x1364006880b10ce)) (q (w 0x16c42cd884b096e 0x1b24362815d10ee 0x8d407187e7131a 0x2a435187e30fea) (w 0x2cb44ce8d0e846b 0x1fd407180a918be 0x1f8c4ce898c8fc7 0x8d435187f501c6)))))) (q (q (q (q (q (w 0x5742598b2c846b 0x38c3fa86a30152 0x1b044c640a9846a 0x1d32054c2350152) (w 0x2a443442359626 0x2c06a840e8d47 0x1f8e36e8a62881f 0x1f8c18c897710f9)) (q (w 0x103c08b812706c2 0x12c457a850301f6 0x268c05481771af6 0x211c07184890d46) (w 0x38c247859b1556 0x109429f448f9346 0x140c6a980d5081e 0x3a4425889a30152))) (q (q (w 0x5dc37988210916 0x116c43b89a301c6 0x21ac2b9848f10f2 0x166c43d86c50d92) (w 0x6bc2e6440f81c6 0x282c335448f8ba6 0x87e10f88668b9b 0x13b23f1c3190d45)) (q (w 0x13b605488690632 0x21ac43b881b10f1 0x29dc22d848502ee 0x1b2436285990b36) (w 0x21ea207c40f01c6 0x13b6437886b09da 0x24442dd85dd19ed 0x1f4c3eb88fb1022)))) (q (q (q (w 0x21d42ea85a50c8e 0x120c43c81ef0c46 0x21dc2d8857308b6 0x1a8c32d898d01c6) (w 0x103c43d887d0d0a 0x103439d847a8bbb 0x208c52e47e7933e 0x1b74011847b011e)) (q (w 0x196c1e185050d46 0xc6a3fac177131a 0x255c2e788370ba6 0xf0c351800d144e) (w 0xc6e4c6865b18be 0x103454087f50b35 0x20443b287f10636 0x168c24f866b0fd2))) (q (q (w 0x263407181ef165a 0x21e432d887d10f6 0x11346e5431b881e 0x12d407d84ff05ee) (w 0x57423b86dd09e2 0x356c64344f181c6 0x120c4fe84f1001a 0x9c4442886701c6)) (q (w 0x1fe43a589f90c9a 0x26343f186ad0ff6 0xc6c43a85d50d46 0x1a142ee845b090a) (w 0x120c43c887d10f6 0x103c32d80e30ae6 0x13c614288208637 0x1ae40148127022d))))) (q (q (q (q (w 0x3cac62f8aad0a0a 0x263432d80a90786 0x6e439088668bbb 0xa72390c6a3035e) (w 0x1c84365429d8dba 0x174c35e830f053a 0x3ec1d2844d0f62 0x136434d850309fe)) (q (w 0x177443a8a9b0b4a 0x21ec43b85b10c46 0x21e422d8c010d46 0x196c071898d02ba) (w 0x8c30b8a80853b 0x141435c8127022e 0xf0c7958c5f0bba 0x177632d898d0152))) (q (q (w 0x219c0dc88851539 0x196c2e98c3d1b66 0x185e43a88790d46 0x1cd43a481fd0eed) (w 0x1b740dc888505ee 0x1c8643a88790d46 0x32b410b8ea90359 0x1af4187872110ce)) (q (w 0x113422580a90c2e 0x13fc57a80fb074a 0x2a6c26c869b0a06 0x12140ae829d0bba) (w 0x30042cd8a7708b6 0x2634071831b0b32 0x1b0414ec40f0cb6 0x103e525886e8637)))) (q (q (q (w 0x267c5a0840508f5 0x1ab41508df68897 0x24443f186dd05ea 0x191c3ef87d70e96) (w 0x1edc311887d0baa 0x3ec59688750b5a 0x57434c88790966 0x15cc22d848308fa)) (q (w 0x1a8c32d80e310ee 0xc6e14e831b131a 0xc6a2b9ccad10cd 0x21d214ec29d0d7e) (w 0x1a0c2f7862310a6 0x1ae435e8879093e 0x1f8c43e8bf51b72 0xc3c43d829d0a82))) (q (q (w 0xbdc24786ac8637 0x2034403874b1222 0x21e42828b9501f6 0x38c36e8bd1077e) (w 0x21dc351829d0a82 0x36645a2448f8d0a 0x1776071829d0ac2 0x20443f88c550d59)) (q (w 0x21e42ee849f18f2 0x1a142b085410fb2 0x21dc43a829d01c6 0x15842af83a3091e) (w 0x2202247c0e3053a 0x123c43e8a970bde 0x21dc18d85b110f6 0x38c2b0855f0746))))))) (q (q (q (q (q (q (w 0x1f6443a431b853a 0xc6e362831a891f 0xc6c1d183b90a65 0x38c14e85610abe) (w 0xf7c441431b8d82 0xa742af85610746 0x13b218dc31b01c6 0x30f2276c31b0d92)) (q (w 0x2a5c2f785f90a6e 0x13b443e8bf51346 0xc6c2af85610746 0x219a18dc29d01c6) (w 0x1b0418d44ed84d2 0x267c2138b408637 0xa74071848309ce 0x139e18d865b131a))) (q (q (w 0x139c43c81ef091d 0x21f42a088770b62 0xa744c6865b10f6 0x267c545448f8636) (w 0x286a299c4270866 0x1b54406874b1376 0x1f8c54580fb0c42 0xe8c26b87e70a06)) (q (w 0x26342a084830a66 0x38c14e86850d46 0x14ce18d865b10fa 0x204417a8bd31485) (w 0x1ab43fd87f10e96 0x1b1c43582ab0fc6 0x1a14351898d0dba 0xc6c43c88750baa)))) (q (q (q (w 0x123c299887d0fce 0x21ec4c6865b1852 0x24944dd45618636 0x175443587e30d5a) (w 0x2cb407d88750d8e 0x15840ae84d70a06 0x1a14247853310f2 0x263414e80e31852)) (q (w 0x21ec43e86a30cb6 0x1dcc433448f8636 0x14ce3f1817710ee 0x12fc7038b2b0d01) (w 0x2a42998a29001a 0x1f8c3f986830b5a 0x123c22588750baa 0x21dc311898d0cb6))) (q (q (w 0x21f407184e710f2 0x1cec14e85410636 0x167c18d898d0cb6 0x196c4c68c4f01c6) (w 0x1f8c59f44e78636 0x1a0432382a10fbe 0x188c43a85ad0baa 0x12cc26e80fb165a)) (q (w 0x120c0ae869910f2 0x1b7443b84e708b6 0x1a8c32d829d01c6 0xc6c4c6848f10fa) (w 0x139c35f848e89cf 0x9843bc800c891f 0x21ac12d8867011e 0x140c67b82ab05da))))) (q (q (q (q (w 0x1ec13889af1476 0x19743dd87b3093e 0xb742dc859508aa 0x1a7c1d284270866) (w 0x31ec26e8b9b0746 0x1b7418786b90d06 0x169432d873b0d46 0x123c54385d310f6)) (q (w 0x139e14e831b131a 0x1ec21984f304b5 0x2a5426b84550746 0x1d2c17b80fb0a06) (w 0x6e42dd87bb135e 0x1a8c32d829d0dba 0x2812279c31b131a 0xf40cb810b0666))) (q (q (w 0x3432e81ad0522 0x2a44f18a29158e 0x1cec650829d0b3e 0x2634071848f0cb6) (w 0x13cc299c8670636 0x21ec2d285f509ce 0x32e42e9887710ea 0x1cec225829d150e)) (q (w 0xc6c4c6865b091e 0x385c54d44e78152 0x112c14e84e709e7 0x263432d848f0e76) (w 0x1b7447e44e78636 0xe9403d82710a66 0x10cc55284550cba 0x17d443a86a3084e)))) (q (q (q (w 0xa745678cb90ba6 0x123c071873b0896 0x2a418d898d0cb6 0x12cc26e82c48a67) (w 0x2634247829d0152 0x9e412d42c58636 0x21e435186dd0372 0x140c08581968ac3)) (q (w 0x242c047800d097e 0x20344d7856110ce 0x1ec31186830daa 0x14cc22a88791536) (w 0x139c16283a3084e 0x1cec22588750b5a 0x32842cf865b0a82 0x38c14e898d091e))) (q (q (w 0x892162c31b10ee 0x10cc363861f070e 0x1a7c1d181ab084e 0x160c30f422589ba) (w 0x112e213843308aa 0x13fc07d83a50fb5 0x112c1d184d70a06 0x219c11286b9061e)) (q (w 0x21d439d859f0d46 0x196c16287e70b5e 0x26342478a870ba6 0x896071829d0636) (w 0x109c2198f650cb9 0x23414889be8897 0x37e40058197066e 0x140c35c8127022e)))))) (q (q (q (q (q (w 0x112c1d184d709ba 0x2a454385f5044a 0x1f9c650829d0b3e 0x123c32d82c50e76) (w 0x1afc18d898d01c6 0x1afc1c04225858a 0x1f9c1128a9b09ba 0x263432d829d058a)) (q (w 0x349a112c48f0636 0x1cec08b42c58322 0x30a46388a7b058a 0xa74054859f044a) (w 0xc6c4c680e30cb6 0x13745968a9a8153 0x120c23e815d09ae 0x263432d848f0152))) (q (q (w 0x2a6071829d0636 0x28fa071c4690de5 0xf042804225850a 0x2f41228076853b) (w 0x7a46db4077816e 0x28942f485c9058b 0x1a6c19b86bc8637 0x112e58f8b110bd2)) (q (w 0x32b2247c56b0b35 0x104422c44bf843a 0x14061ef84fe89cf 0x2f0a112c36b0449) (w 0x158643585338152 0x2a45b6458384e2 0x9c01185048b2b 0x16561b085948bbb)))) (q (q (q (w 0x141433e87590619 0x2d3c2be46178a06 0x21c44368877161a 0x150405483790d7e) (w 0x34ba32dc6c310d6 0x21c44368877130e 0x2a436189590d7e 0x17cc1b08b6c8cfb)) (q (w 0x5dc2cb8acf0ad6 0x1a66054865b0d7e 0x15a434c8aab0b3d 0x38c41046998cb6) (w 0x38e436887710f2 0x1afc351c1770326 0x21c234cc6990cb6 0x1c8624f86dd9d8a))) (q (q (w 0x1afc1ef873589fe 0x167c2b586c312b2 0x21ac32d85410d32 0xf8439a46998d86) (w 0x15042cb8acf0ad6 0x15a4555859f06f2 0x1afc32d86a30e6b 0x1d260c288368d47)) (q (w 0x25b4410811101c6 0x15a435f856b0916 0x1cd434c86a30b3e 0x1b0c43586bf0cb6) (w 0x122e1b08bb081c7 0x25aa32dc4991e41 0xd843ad880116de 0x264c5cc8d2e8d33))))) (q (q (q (q (w 0x1a8e05483f51392 0x44479c83310c2d 0x19741388bc28c2f 0x366426b856d0866) (w 0x196c567859516c6 0x20da39ac0a91b76 0xde4439887d0916 0x1d6630b848b8152)) (q (w 0x219c43881a310e5 0x135c3ca828b04e2 0x17d46058d99035a 0x1cd43ac86a116c6) (w 0x18fc33185411b76 0x1afc071865b159e 0x61e0c388728347 0x135c27f83a50cf9))) (q (q (w 0x196e22d842d0ada 0x21f449183190d31 0x19f6054837910d2 0x19f45b187211b31) (w 0xde435f8541159e 0x360a32dc0e30cb6 0x302c6cc81ad09ae 0x15042458b630bea)) (q (w 0x38c35f8acf0c2e 0x122a30bc65b0346 0x140c5808111163e 0x124c2b684d709ba) (w 0x150432d8617085a 0x3c2a0d1c1a301c6 0xd8443c84650d46 0x21cc436887110ee)))) (q (q (q (w 0x38c0d186bf0a82 0x2c7a071c6c310d6 0x9c429941a38d2e 0x1cdc12e448b8cba) (w 0x2c9a30bc0a90372 0x10b44ee465b861e 0x1a662fa8c0e8cfb 0x3802351c6831535)) (q (w 0x200474c47218662 0x1cde46b88d88e6b 0x1e5a3acc62314d5 0x25a4433477387ea) (w 0x12440ca859e8eef 0x1ec61e089568ef3 0x9b23d9cd0510e5 0xa4474147b78522))) (q (q (w 0x39408581308f77 0x1f66784886c8faf 0x21ca3edc2790721 0x276443347df9e1a) (w 0x1f9e41c83968fc7 0x213a3f9c36b10c9 0x31ba3fac83702f6 0x11a411247f986fa)) (q (w 0x1fee0d38f34844b 0x6b2405c1d118cd 0x71c751481b9b06 0xf240e885d09097) (w 0x214e26b8b008793 0x219628d85171261 0x21fe427817f1041 0x21da440c0a913ad))))))))) (q (q (q (q (q (q (q (q (w 0x125443f48839afa 0x205a454c1770b3e 0x22ee0718b0110a6 0xc3245fc0a91a29) (w 0x2a427a416582ca 0x164e054859289eb 0x14b22c7c0a90b1d 0x2a4295452d8152)) (q (w 0x164605485908a57 0x13e22c6c0a90b19 0x2a427d44f98152 0x13de05484f689f7) (w 0x1112298c0a90a61 0x2a422344458152 0x11260548448888f 0x24a2460c0a91209))) (q (q (w 0x2a44e048c58152 0x235e0548ab891a3 0x248a471c0a915e5 0x2a45b848e98152) (w 0x23ee054892691e3 0x205238ec0a90e39 0x2a457248158152 0x2406054895291fb)) (q (w 0xd2236fc0a90dbd 0x2a425743498152 0x19a60548668895f 0x2d42481c0a91749) (w 0x2a474649058152 0x248e0548c26921f 0x341a492c0a91255 0x2a464549278152)))) (q (q (q (w 0x24ae0548c809253 0x24d2221c0a90885 0x2a4602492d8152 0x1bd605486f49263) (w 0x201249ac0a9126d 0x2a438748058152 0x24de0548af08e1f 0x34c21bdc0a906f5)) (q (w 0x2a45d5493b8152 0x14be054852e927f 0x2ce24a3c0a914e5 0x2a474549538152) (w 0x203e054880e92af 0x2d9a37dc0a90df5 0x2a44d6496d8152 0x25f60548b5892f3))) (q (q (w 0x3ac24c3c0a91dc5 0x2a4774498d8152 0x268e0548f2c9333 0x25024d5c0a91e8d) (w 0x2a468049418152 0x20d60548834935b 0x2b9a4dfc0a91459 0x2a45b949c18152)) (q (w 0x274e0548bae9393 0x6ea068c0a901a1 0x2a457d41bb8152 0x9fe054827e93af) (w 0x19124ecc0a91e3d 0x2a475a46458152 0x1be601186f88153 0x2dda4eec79b1201))))) (q (q (q (q (w 0x120c32e8b050852 0x278e54188ba93c3 0x21a24f6c79109f1 0xb470f440f881e) (w 0x6b2502c45713eb 0x1c67541a38346 0xfaa505c375160a 0x1662013c027003a)) (q (w 0x940ec4a119506 0x367c04a826c9447 0x398c1354a2983b2 0x6bc7354a2d84d2) (w 0x11ee2ee847a947f 0x2c7c4bb82e31c11 0x294e032816c9497 0x146628c851d0ee1))) (q (q (w 0x356219bc2e3066d 0xb162f486c7058a 0x3d7a28ec9830b25 0xe4c531c30f04e2) (w 0x1ae2535c3950ff2 0x16c2539c32b1b2a 0x202c1348d19042e 0x37fc68c4a758512)) (q (w 0x38dc6d0823d0df2 0x115a37cc1cf12d2 0xae40c04a91810e 0xae608989f28303) (w 0x1af435c85f31841 0x11742a2859093e7 0x2a76056829e9533 0x3a3a54fccd70bfd)))) (q (q (q (w 0x8f45184ab983e2 0xcac6ca8e4a9577 0x1c00581189597 0x1334065876895a3) (w 0x95e0ef8256899b 0x72c2f6832d03f5 0x2cbc1238acc83f7 0x147628e8a0695b3)) (q (w 0x38ba503c6331aed 0x26042c6425784ae 0x692572c50f1202 0x20045e447158e2a) (w 0xd8438e88e90eca 0x21c7724ae786f2 0x2bc64da88fc95db 0x3772579c04d12a5))) (q (q (w 0x23a47384af98016 0x26361be898c95f7 0x1fe21a4c2070691 0x151c29547f986d6) (w 0x2c460e6894a9617 0x1162589cea11bc9 0x1e4031494f929e 0x73c2e8407988aa)) (q (w 0x2cc62538880964f 0x219a59bc4a70a61 0x96c4334b39851e 0x2d0667c81ac967f) (w 0x1f425a3c73b0019 0x1f4635c82df1566 0x8a45aa80071bb5 0x2d3e0d784ec969b)))))) (q (q (q (q (q (w 0x1ad25a8c07b1d09 0x205c2614b559b32 0x2d662fa8c62902f 0x21da5afc8e91775) (w 0x25e4444495d92ba 0x14b25b1cd111146 0x129c27d4b67894e 0x22844ea885a96db)) (q (w 0xb400384e696e3 0x6144eb44e79846 0x25a408886f896e7 0x2c6c1ef85c68df3) (w 0x2dde4fc86de96eb 0x25825bdc2850c95 0x258636f8b5f13f2 0x13ea5c4c2171d59))) (q (q (w 0x334447e4b8d8f22 0x2e66243865c972f 0x2f25b4cb690e39 0x1b7a5d2c0890062) (w 0x26242474aa19542 0x2ebe2a3858e9757 0x2ec6037848d017d 0x3e25d9c0e502d9)) (q (w 0xb7c6f140f989be 0x1ad419b86bc9773 0x2eee3e486de866f 0x188c409c8e91025) (w 0x9ac51182689787 0x2f1e06f82c69447 0x3a825e4c4730b21 0xa147a14bcb83a2)))) (q (q (q (w 0x197c22685ca97a7 0x2c4c13745cb84da 0x2e060f28b809627 0x24025f3c1911755) (w 0x174c48b4bf18f02 0x245e32e865704e2 0x115a602c277101d 0xfd45504c0784c6)) (q (w 0x129c1fa85309543 0x21b4438887710f6 0x304e57886da981f 0x1142610ca830b35) (w 0x9ec6594c27884e 0x1dc213dc25b04ba 0x1fba61bc5090a1a 0x1fc44b947ef97e2))) (q (q (w 0x117c3b849738eb6 0x156437a445f88c6 0x5fc1af880e8ab3 0x23c634288f082ff) (w 0xeac4f6c9ed1201 0x313e1b08c12989b 0x166262ac6851009 0x4b401d4c5f93c6)) (q (w 0x115c0f580a5003a 0x167c35e83eb0b9e 0x276a00ec5ef0776 0x21414f403b99ba) (w 0x874052cd9f04de 0xfae026870e825b 0x169440a87f71651 0x13447e4b298756))))) (q (q (q (q (w 0x217e2a7885e98c7 0x22aa308cbbb0c21 0xdec43e4bbb8632 0x31be0268b5e98cf) (w 0x219a633cc6710d1 0x7f44934c718516 0x3206511886698e7 0x321e4d7888504b1)) (q (w 0x2fe2645c28f1975 0x1a4a4d3c9bb134e 0xd8462786d709aa 0x2e9a349c8e91002) (w 0x63c6b94ba7884a 0x32ce5628496992f 0x5aa558cc191561 0x7cc6cf4cb98296))) (q (q (w 0x330e18082fd0d7a 0x21dc43682251041 0x1b2407b89fb109e 0x21e437c86c7033a) (w 0x38dc4bb812d0486 0x214047804f00ae 0x17fc1cf8ee6825b 0x9a2112c2fd0d7a)) (q (w 0x4b411286f99abe 0xadc15f82c11986 0x4b610e830105fa 0x89615b88630df1) (w 0x1ae47528d930a0d 0xc0410e82fd044a 0x4b6042808f025a 0x9ba37cc46512a5)))) (q (q (q (w 0x28ec1cc4cc386a2 0x21da1ccc87b18c6 0x21ec43788751652 0x33f44104b29809a) (w 0x31dc4564cc990f2 0x22bc45b88b51166 0x22be4f588d4915b 0x22de1ca898b1d31)) (q (w 0x29fa4c5cb2910d9 0x253c45649eb84f2 0x174459488150fca 0x22b602686c70b62) (w 0x213c2a78a4f162d 0x166a58bc87110f2 0x1922594c56b0326 0x2db2666c879149e))) (q (q (w 0x10ac6de4cd18756 0xa8436488ac99af 0xac08a83f30602 0x22b61608f5505fa) (w 0x16ec34684ad18ad 0x27a4438866d0ce2 0x24cc43d86c70d92 0x219c63186df1476)) (q (w 0x6b41178219044a 0x25dc2e985f510ea 0xc0415b82a10d7a 0x13417e88ad0082) (w 0x35ac2834ce98582 0xdbc0358ceb9d4a 0x33f61be890099f3 0x9ba680cf4b11b1))))))) (q (q (q (q (q (q (w 0x4b4456821d0602 0x1364264412d915a 0x343e09688669a0f 0x5dc35c8ea50b35) (w 0x273c3374d1185fa 0x318c35c8a3b0d06 0x444437887b0d92 0xb041508d110fbe)) (q (w 0x33ac35c466f85fa 0x382427f898a939f 0x17c42fc83cd0d72 0xbf435e88ad000e) (w 0x2c5a4c5c2c1056e 0x1b2434188730fb2 0x2c5e35e85d30d72 0x2c5c0a7806b139d))) (q (q (w 0x22b415b898b035a 0x1ae36382fd19d2 0xdac13c8d8b16ad 0x33a46878879109e) (w 0x1ae42838ac505fa 0x1ae0358ce905fa 0x1aa283cd070d71 0x33fc439406b8696)) (q (w 0x21c413c88b69317 0xdac026887910e6 0x53c52948b7909e 0x273e0bb87b31b76) (w 0x36ea58bc885101d 0x2c5a5abc177016a 0x16c258bc04d010e 0x33ae5568a81081a)))) (q (q (q (w 0xe62687c43108a5 0x3332688c6b90d06 0x2214689c8e90fa6 0x1af42e988ad010e) (w 0x1b1c026886705fa 0x3456674812d00d6 0xb0417e82a11a21 0x1346894d118d8e)) (q (w 0x22da694c8851a27 0x13743418cf91d22 0x18c20283a30d72 0xd441a98d2900ce) (w 0x33ac36481ad0232 0x345468885f10bde 0x1c18082bf0d8e 0x19bc0358ce9115a))) (q (q (w 0xbf416086bd0ba6 0x19e0968867056e 0x1ae43c82791999 0x360a096c2790c99) (w 0x11a422342c19696 0x17961ed85e485fb 0x2c8a337c3310d79 0x1612456c15d18d6)) (q (w 0x276c2c248b7800e 0x70c73e458580ba 0x109422b4b23835a 0x193443c442588b2) (w 0x1932635c8e90fa6 0x4ec0b64b7796ee 0x2c944a18c3c99d3 0x75c79f8b209287))))) (q (q (q (q (w 0x2c96033830a9643 0x12cc528876d0bed 0x24a261ec3c3165a 0x20b440e881f0a22) (w 0x33e6287858e903f 0x197a592cb250609 0xcb41814d118bea 0x2c9268ac10d0392)) (q (w 0xb92694c1c9065e 0x9e478342e59522 0x34e60e48b209a63 0x2ada00ec47d0039) (w 0x247bc4ab78652 0x7ee14a81fa9a77 0x393a4a6c3831299 0xde44ea4d3d832a))) (q (q (w 0x34fe1be8f7093ab 0x140a429c39f10a5 0xde40bf4d5381be 0x313e1bc8c4e82ff) (w 0xb922c2c0570b09 0xe7c01c42e5800e 0x1b7602686dc8073 0x32ca6afc37d1d7d)) (q (w 0x63c1d84cb3873e 0x321e0268c868763 0x6ea3b7c3890edd 0x1a8406841bb8d42) (w 0xe0e1c1861681a3 0x161206bc0d71aa5 0x124c01c4585800e 0x124e1d08cb28073)))) (q (q (q (w 0x25021d8c1510761 0xe9427d4617809a 0x2b341608a0c9283 0x10a420842c19aee) (w 0x21cc28788be941b 0x32ce18c8868917f 0x13fa5c0c2731701 0x2c8c43346778cee)) (q (w 0x32a665488669647 0x21e443a880313c9 0x290a6a9c86f10fa 0x359e438887d094e) (w 0x23f451d887b10de 0x35be05488749ad7 0x1b620e1c1c310cd 0x12244f94d7395e2))) (q (q (w 0x35f649288728913 0x21026c3c98b0de9 0x164c2c885110a8e 0x362e7b988a09b13) (w 0x21c44398c8f10f9 0x1440ba4c8f906e 0x5ba028c15f02b6 0x7a43fd415b8492)) (q (w 0x7cc65d41d583aa 0x26144354249995e 0x171435e498590e2 0x32ee69481ac995f) (w 0x2526c9c05702bd 0x361a04ac0090016 0x13440749bd937a 0x5dc0b887b29b0f)))))) (q (q (q (q (q (w 0x365e14289609b2b 0x236446e88ff1905 0x320e659887c91ff 0x21f25ddcbbb1111) (w 0x25f26d0c8751c32 0xc645fc4da9961a 0x13c627888789b57 0x26f44394985930a)) (q (w 0x36b6142880e937b 0x1ae26d9c10b01c1 0x1440b74db98666 0x36f61d584f480a3) (w 0x2c4a577c36115dd 0x73c0848b2b0442 0x82595c96905e2 0x8605d80b9031e))) (q (q (w 0x16bc33882a11361 0x229a6e1c6630b46 0xa3c6884dc988ca 0x29611080a49a23) (w 0x163c2c984611b39 0x1241188bde8b1f 0x21f2118c3450686 0x38046e5c837064a)) (q (w 0x1db46244dd7861e 0x4123b6c3b914a2 0x26fa000c0030002 0x15542c38c331c26) (w 0x26d43ad8a790722 0x318c47486910d1e 0x21e402688771786 0xc4aa82688007)))) (q (q (q (w 0x7ac0fb887d1a9e 0x69c128830f066a 0x21cc01a8139067a 0xe0bb87b301ca) (w 0x1a3e6cd8359038a 0x197443c87d912a5 0x21cc0268003071a 0x214006808d10ee)) (q (w 0x5ac56380a30112 0x1d5c00680e502de 0x21cc0d38089010a 0xe36381770f66) (w 0x9b407281eb0271 0xc6cd8035038a 0x5dc6cd87b30d1e 0x350c26f81388007))) (q (q (w 0x2a0c387887d066a 0x21ec74887790a82 0xdac3618035009a 0x5dc0018f53109e) (w 0x5dc72887de8007 0xd5c16d816a8147 0x1a3e0a7821d00ca 0x29e2051c0a30fe9)) (q (w 0x350e026895595e2 0x21e472686211825 0x1341b5854f1a86 0x1b24363887110ee) (w 0xa609c7b3109e 0x1672001c0a30352 0x350a6a7c7791506 0x3d044384ddb8a9e))))) (q (q (q (q (w 0xdac43c88771bb6 0x1ecc60982910d8e 0x304e0bb80a3109e 0xb5c00680311b81) (w 0x32e26edc177057a 0x7140368cb981ca 0x71664c8d9b035a 0x28e45cc89ab10f1)) (q (w 0xba44e883330dba 0x2b1c59a84dd10de 0x52c65a82bd19aa 0x1b0c43d8877009a) (w 0x6ac3648f531316 0x356c0984ddd81de 0x1b1c6ee800d0062 0x26aa6adc68f01de))) (q (q (w 0x21f419982e90d06 0x21e45278ddb18aa 0x3bc3478d5b0522 0x3d4c43d898b038a) (w 0x1b1c43b86c30d92 0x32640bb80a3009a 0x2402001c0031826 0x14bc1a341c58f22)) (q (w 0x213c586834786ca 0x1a3e2cc8ca10a82 0x153c1b58b6f1181 0x26d40268ca1109e) (w 0x25ec438817718c6 0xe746224b6f9422 0x2b1c2cc4b6f96de 0x2cbe5978ad91827)))) (q (q (q (w 0x21c4361868f10d5 0x17cc2dc8a8313d2 0x200c43a88770ba6 0x1bdc474880110de) (w 0x24cc47e87990e3a 0x13459785990dbe 0x2b3c2f98c5f16de 0x1a3e5b78b2f0b32)) (q (w 0x203a4f4c0e30d95 0x23a43ad4b2f89e2 0x4441988bfa96df 0x31161b583ea97f7) (w 0x38dc17882bb1ac1 0x20043cc852e9ab7 0x2c3447488fd1b52 0x134361886b06ca))) (q (q (w 0x213c54188710a82 0x1c22297c90d0ad6 0x13443b88e91002 0x21e42b5884f0a82) (w 0x24ac4cb8a589b53 0x21fa495c365161a 0x376e0bb89979c9e 0x23f43cc86691435)) (q (w 0x21c4474880110f6 0x13438e86f71506 0x15ac427852f1bbb 0x21ea6d4cda91bc7) (w 0x2fcc43e854107d6 0x213c1b58da90a5e 0x15046224da98ad6 0x21ec43e856b109e)))))))) (q (q (q (q (q (q (w 0x1343418d72988b 0x15ac427836b0a82 0x1ae41878b689ae7 0x1346b98c1d0fea) (w 0x15ac427836b188a 0x15ac6ee884e9bcb 0x21dc35189aa9bbb 0x150402688791bba)) (q (w 0x278a6eecc451b52 0x286c36e4df392f6 0x25ec43784a71256 0x2a0c43885411be6) (w 0x37944348da910f6 0x24ae2b5884f1bba 0x1c743b287471585 0x31146b9892b02ee))) (q (q (w 0x1d1e2b5884f009a 0x165c347cde30d1d 0x21b43f7890c9257 0x21bc347845b0906) (w 0x21c4026892b1be6 0x1d1c6d488751506 0xedc5868e388d1f 0x13447e87991bc6)) (q (w 0x15ac54188710a82 0x1ffa495c97b0e8e 0x1a3c54584330d7e 0x24ac3a385971b52) (w 0x14be29787468b2f 0x1af4347c30f18dd 0x225452e88ea8fff 0x27764ee857c9257)))) (q (q (q (w 0x2c3a50dc3f50889 0x4c252ec3ab0b4a 0x25ca586c13705c2 0x81c4be4b0f8a2a) (w 0x35ce18b8840988b 0x2db26d4c05b0871 0x2db6438887b1006 0x21e2597c04d165d)) (q (w 0x7dc2e74ddd931a 0x2dea5ebc1cb17ae 0x9e43254de388d2 0x91405b829a9bcb) (w 0x1cec404899e9be7 0x1dd63ba85b88e77 0x38a404c3311bbd 0x198c5fa4ddf8d82))) (q (q (w 0x327c0ff86e897eb 0x31d20ffc311062a 0x107c3054c758202 0x77c2dd4415882a) (w 0x10bc5664df783ce 0xbb44b54df99aee 0x23a44a3896d0eb6 0x228a176c361040e)) (q (w 0x22526fdc8a50b4a 0x143c4924d479a8e 0x3816103894c9bfb 0x2a0a703c7810891) (w 0xebc3b44e0b8ef2 0x12b42528df50092 0x15f4224841507a6 0xfd450d8abd0b4a))))) (q (q (q (q (w 0x1e6c36f87c90efe 0x120c44244499202 0x3064186457d890a 0x7e60fc83e89c27) (w 0x332a1f4c3311bb1 0x174c61d4ccb8d0a 0x2c460488b109877 0xc40fa82b70675)) (q (w 0xbe017830d0616 0xcee46c88c31249 0x2172461ca850615 0xac461485d86d6) (w 0x37fc62d4a8588a6 0xdfc2cd4dd98d86 0x5dc6dd887f06ff 0xef41f28b429c2f))) (q (q (w 0x29da70fc5ff073a 0x387c24185f31416 0x37640fb86c90d8e 0x38a636384109c4f) (w 0x17f43008aff073a 0x376436480071c4e 0x38a43aa45fd83ee 0x1d56003839d077a)) (q (w 0x1042713c27116bd 0x1c57b865d0c6a 0x2a346c488289c5b 0x24045af89d71302) (w 0x219a414c45b009a 0x389c71688291c86 0xcc419586c7035a 0x1b2402687550c02)))) (q (q (q (w 0x376470b81f7061e 0x1b1c70f45fd8bfa 0x37640fb86c90bfa 0x2c9436389428bfb) (w 0x2d0a3aac0071a52 0xe741de83e50d8e 0x139a1dec7550bf6 0xfcc0e6802d084a)) (q (w 0x323a273cb250d8e 0x7cc4f08aeb030e 0x139c0268db50c02 0x17f40038dd9077a) (w 0x1b1c2fe83f30d92 0xef651c8da083e7 0x1344428e1716bd 0x84c1e244e7861e))) (q (q (w 0x2440e68ea104da 0x230a1e2c4e710ce 0x21da273ca850046 0x17ee43a887118ee) (w 0x23f451d85fd90de 0x21ec3648dd9009a 0xa8459947558d86 0xf1636383c50eaa)) (q (w 0x1d5648089251179 0xac2128e2908b1 0x22f636480070046 0x120c6dd845b1af9) (w 0x2e5a461c04d078a 0x129c353830f1856 0x232446d88dd13ae 0x230c4d9804d105a)))))) (q (q (q (q (q (w 0xf142418dbb117a 0x1a9e43786c90d86 0x1af418783311051 0x1b242418dbb0d4e) (w 0x35aa353c3c503e6 0x2082414c6c3009a 0xa8441447498e92 0xa5c69481e90606)) (q (w 0x197c32b8247142a 0x1b2443388bd0d4e 0xc320f4c3c503e6 0x2c444a7802b1986) (w 0x1c0f48091039a 0x7dc60c41e98d92 0x23620f9c30b061a 0x210a14bc8dd16b6))) (q (q (w 0xcec46a88dd1eda 0x12143ef8cf5124a 0x219c0f4845b090e 0xc9414b433b809a) (w 0x3d9a14bc8dd1086 0x1abc476823909aa 0x1ac47b68b9116be 0x1fc438e8765064a)) (q (w 0x2494462841d11d2 0x8ea11cc04d10fa 0x26346b8864508de 0x210442688490a86) (w 0x2494462841d0472 0x13447487d3052e 0x8e667a87df0d92 0x235442283250c89)))) (q (q (q (w 0x33d411c88e511c2 0x11d211cc04d0fbe 0x247c1d4841f0d0e 0x15dc13c80a91ae2) (w 0x2a42918d708477 0x2124289850b04f2 0x21e214bc04d107e 0xea628a83251346)) (q (w 0x210442482970475 0x21ec43a887d0752 0x1fc411c858110de 0x33f447487910fa6) (w 0x13443381e90132 0x8e636486c30876 0x33d402688e912e5 0x38a211dc8370fbe))) (q (q (w 0x2bfc5388a8b0852 0x7a404586c9000e 0xa5c11d887c852f 0x2f1211cc33b0472) (w 0x33f43c888730a1e 0x121c22b83a510fa 0x1b2443881e90116 0x8ee361886710de)) (q (w 0x2bfc5f38ba700ed 0x1c243823b032a 0x7a411c80310116 0x37cc608829880ef) (w 0x22c018810d017a 0x10444fa84248477 0xc3c27380070d8e 0x1c743b28271072e))))) (q (q (q (q (w 0x5dc045804d0d92 0x8e40f480770476 0x335c71884e6852f 0x1b1c2088af68533) (w 0xa5c05c829900e2 0x1b24003823b031e 0x7a4045803100ee 0x9e46b740718472)) (q (w 0x116c11cc87910fa 0x134433807700e2 0x33d45eb875480e3 0x121c24289390fbe) (w 0x317402686c908b6 0x74c01780fb1a2e 0x7a403883c70116 0x7a404580711406))) (q (q (w 0x1f7c5588b5e805f 0x323413682711d5e 0x7a4045802f039a 0x379c7094071809a) (w 0x3abc0e68c8d090a 0xbc0f480710116 0x3064194830280e3 0x3abc038810d145e)) (q (w 0x7347508c8d04da 0xbe0f4808b005e 0x4d40c78ec30d71 0xc1c0f48031026e) (w 0x1c60178331021a 0x121c3638b8f1c59 0x2c2471182b71cf2 0x7a43648e21164a)))) (w 0x3bc02f1a52 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,102816082436129),(2,220453289410566),(14,1121523315909451977),(16,515043206896254627164032450700),(19,1044949476249297031),(23,9150548944692199219335),(25,7416311777694326096007),(28,8892249488366194991249),(29,8523413676186657964167),(38,63),(40,544759510679549847462585991314),(51,1121499123834839191),(53,1657456619972001839),(56,7896138811487173156999),(57,9150670554527931367533),(59,569517103240418629927868678279),(60,40047192331988312521137636160897663115),(65,2877773149089082458118),(74,113259563843727),(81,10201735201),(82,72544219934816898037104779),(84,4464621029225822404656),(85,71334740848004539675189385),(104,8486326528304707739745),(107,14429872275),(113,1094496220117393614),(123,465519862336850895076083253388),(124,995394484165582994),(141,117659959230615),(142,12618009843415447429145),(150,1657386792259289135),(151,986402681496584331),(163,2139948428184489377798),(173,66497783078335928956305556),(174,123709286916303),(177,155582103371782),(178,7932924208295196278922),(180,121508719665298),(188,1523773),(191,32438814482449),(192,968375087236817043),(195,123155504037921),(204,4543695556892443121413238981492870),(208,2312459644814519774913872125100079),(209,9187573055923462439080),(210,222104838832168),(218,13208413748962376736809),(221,1035928528602734689),(224,6126015639875800311292665824362536),(225,100616656707630),(226,2809918),(234,72846414748439485005226118),(244,7896138811487173083271),(247,74962330121229603585056975),(249,8597025012095827361942),(252,128102769434758),(253,8892371075658583056529),(255,960732746672498006682182737958),(260,34759827421229969580310534),(261,13355924648406880313355),(263,777516413555760094553181634604),(269,127005875298350),(271,129205167022126),(274,72844680538322124993282214),(278,1053944579064422543),(280,6368939076971017257972522568499240),(282,8929264587446643253417),(284,9150666050919712931887),(292,1040455770481967273),(294,8744693534779314937998),(295,8707655931444491026493),(299,50180425800181940729301195231133532202),(305,100067437764751),(317,6125881982250684735367682497757198),(319,1117024664419754081),(323,33851841631294956146851856),(333,131953275027600),(334,968389382095683719),(337,1414162722278776874),(345,36272091640008663909163026),(346,14352080331592878678034),(348,118211795673235),(352,75264598474126657527873681),(354,1121528813870080169),(370,936862535235518603),(374,3947882487390025416751),(375,1378133375638200343),(376,1040432681274720431),(382,12322933991431280402446),(397,75264524655623515695136942),(403,118479157797546218477649944),(411,1121523862779265176),(417,1414163272303001642),(418,1414163272303001626),(419,7708172398799445101611547197939738),(420,481917599077490714),(441,12685099164),(442,4746653366473757432139193024839814),(445,66524144861216),(447,123708950970525),(448,9187568551774012473544),(449,463901001343385614),(450,1085487920612253835),(451,114363102224523),(460,1089999768120098866),(461,36271058496239748084465688),(467,297137346941367964621597106216),(470,108203104088588605979025455),(472,72845861093901949281116299),(475,12766200854575686836250),(478,13873068562588726337592),(484,1040455773166362759),(500,1121496923670519943),(501,66528171753532),(503,27506161805062804009533446),(505,101167351849095),(507,127007620407462),(510,32039633624114613744893962),(511,599232500034115663481835536518),(519,117659959230487),(522,1630361895557537869),(525,136903225057464),(530,113813212414094),(538,995390085313699978),(545,508965588744929342),(546,1504246261309063182),(547,1504246261309030414),(548,284758551601755814940188852238),(549,75264524642109967161540760),(551,96768164479022),(559,1837530776011939919),(573,1040449725315276938),(575,1121528814205788361),(580,9187564039926772801720),(581,1085497266527494176),(583,123708481208477),(585,1080981022584717469),(588,1008923428546789520),(589,8855450582408893153424),(590,72543814313632103021019278),(596,11437819058456290058278),(599,846853145309220565352855535686),(605,10201538617),(607,69520134529876093897367686),(614,28110587807869520008265734),(615,34156102444244794721402912),(625,73752592532275843088703636),(627,7674777890849063100551),(629,118211393020039),(630,96768433111086),(632,16107307057),(633,9187568551774012547272),(634,1540279456911474758),(635,1540279456911474710),(636,1540279456911376406),(637,1540278906820018198),(640,118211594559689),(643,9187568539678109270162),(652,1837521980254421017),(654,29319698112930490037305361),(659,1670901989926207548),(661,1558296054712647754),(662,1558296054712647706),(663,15101305032),(664,1558295504352788506),(665,3959816224),(681,1837521980522823709),(683,224858248552505),(684,436893148481060893),(688,12482641952),(693,123709890822301),(695,6936818046012461760659),(696,3023201),(697,8486322022506594091054),(698,522470889196339260),(699,12618090910408166268998),(700,39881586462530488251073778030933573770),(701,1022601344229814078840305811543),(702,1013424829015400495),(703,34760565381070958293868591),(705,12483698720),(706,7896138809287613046923),(710,1585320401323098192),(711,15054128484548048707616),(712,1585320401323032608),(713,1585320401054597152),(714,136351656140832),(715,132506252452040),(724,4206335084795594637352),(741,596757225156504630374375481510),(742,1445719259778662482),(750,14429577351),(754,36271648864106050285371436),(763,1085484072322023622),(765,111834272426527463511351346),(766,111834272426527470155358258),(769,9150666051479267508390),(771,569517102945257196904988704902),(776,481939041164967978),(778,130305752514731),(779,508963937799495697),(780,16242204843),(791,33853944816841031007174696),(795,8855504637145870639246),(798,995415928132460742),(802,36574175444400737421295648),(809,70729798237272470224715911),(813,1711504753772953657),(818,133605092925590),(820,114860719424482289627127837),(823,136904768413849),(826,134702658117778),(827,1103515514604019910),(829,134704335896755),(830,132505983885488),(839,12415533088),(841,112434528956207938849431604),(844,136905372393641),(849,1121528264047263861),(878,1053962173397303378),(879,3473470),(880,213856219643910),(881,8486466158039661658246),(882,216055242899462),(883,123155772473377),(884,213308745809960),(885,222652312666118),(886,224853617901608),(887,91277847263391892178780174),(888,3449143),(889,4169446089802912104465),(890,436899746759032864),(891,3547451),(892,4169446099150103363632),(893,4243233078743140909098),(894,3514641),(895,8302021239699354034383),(897,3318039),(898,3186971),(899,11585037196439035723823),(900,1711429987989159965),(901,3318043),(902,113811198722191),(903,544998783004950588),(906,158882920235048),(907,3350817),(908,216057524879400),(909,75264524655624065786445995),(910,3539006),(911,73146875099735434166681735),(912,1121514516997619865),(913,162181455118376),(916,3186987),(919,1085495068646301872),(920,1058460275534078091),(922,1855546824661360700),(923,1080992568462647392),(924,279805883901564223847603159054),(925,1040449725382910150),(926,3186995),(927,13355929156955920621615),(928,3350835),(929,3383607),(930,1040428282355720238),(931,133056008265928),(932,10201727009),(933,3547447),(934,8929264565456276480169),(935,3383611),(936,3416379),(937,113809252540462),(939,842258351462817825),(940,109411956121219791879364655),(946,3547457),(947,3187015),(948,3099395317538511470598),(949,218258695880776),(950,8892299034010014261387),(951,7707543455745294179808203487191087),(952,224306009833544),(953,13355951674954057736271),(954,7261360160768925175141195976376392),(955,1040432681274490926),(956,123708548259985),(958,3579078226248215167008),(959,3481935),(960,3514703),(961,132505110650929),(962,186372858675272),(963,64685206127272410331078795),(964,3383639),(965,8080516174183870578843),(966,284755528881373903497283764246),(967,55616380669045303061651592),(968,3514711),(970,9187564032779745624237),(971,1630365194696540234),(972,3416411),(973,3514715),(974,1824024375511933004),(977,61057026490673648194666635),(978,13577312604388663763017),(979,123709018448075),(981,1044962122311327951),(984,118210990121095),(985,15033663521),(986,1121523315976298665),(987,1085463728604979342),(988,118209782145048),(989,1085494517279613073),(991,36271907132035531643879464),(993,8301971691853759840400),(994,3416427),(995,1103514961828012178),(996,3481963),(998,1085494518957547718),(999,33853944816845430664527916),(1000,136905573769387),(1002,1049465170840576134),(1003,7932820613957418115208),(1004,131955220553809),(1005,11806425148020893351983),(1006,1058466322915647686),(1007,15033630753),(1008,1117021357562339383),(1009,1044962120432017454),(1010,3449203),(1011,96723215973969593140379680),(1013,297140974715045566830726447156),(1015,32342566113845914806902846),(1017,136349911810109),(1018,10470228001),(1019,3449191),(1020,1441214006319906845),(1021,1085496168560328873),(1022,74962293200719307437859016),(1023,136904767307808),(1025,126457662332999),(1026,63778922922046),(1028,1121523313090437255),(1029,1040428282691068039),(1031,34088887386144),(1032,3383667),(1033,63778922676284),(1034,3440702),(1035,73148498570860252624437448),(1036,34760417753075723381891134),(1037,9187564032777866510481),(1039,554644291315274098279583186960),(1041,95667176218673),(1049,131953073455153),(1050,871584749101432061770966245408),(1052,136351656902713),(1059,8486488680436583743688),(1061,1121523314097250473),(1064,1116992773615460380),(1065,1035949424760234190),(1067,96768432914478),(1070,126454307012669),(1071,1053928081825964123),(1072,1080949679992873053),(1073,1085468127255675049),(1074,36573585112554983955726376),(1087,10470162465),(1088,414381199000584218),(1089,128657490829387),(1090,131951059410991),(1091,9150639005139001606187),(1094,9150593984536427307062),(1096,1117015865104793657),(1102,9150593984536695742522),(1108,132506251919393),(1110,581901340000755290431814746247),(1111,8634112177563386011744),(1112,8265123242997524987979),(1115,1035945575932190859),(1117,8486497689285240144072),(1119,67704310532953211643822112),(1120,34088081948701),(1122,436899747295903776),(1127,56825306493165181198278796),(1128,29319845722915176140111904),(1131,544998782736515128),(1137,279253966913945622),(1140,3383358),(1144,4464630029828141572125),(1145,1094495120404390089),(1146,100949475365906288218857546),(1147,113813011112078),(1148,968358042658816138),(1149,544999332492329016),(1151,931005871798895180185370263648),(1152,3506238),(1153,1504253408134668358),(1154,75264524642039040540368928),(1155,8671005660219421368459),(1156,783720353071489158),(1157,932357836364963985),(1158,1990762),(1159,3383355),(1160,3449209),(1161,3088705),(1162,1445722008624889912),(1163,596758433233301089616606461984),(1164,933994),(1165,73450914556265487358607560),(1166,981896331680506002),(1168,83022926962826),(1169,846849518089030855946956030024),(1170,436897547735777312),(1171,3959832618),(1172,436897546527703069),(1173,792356587177355422850800287776),(1174,4243233078742872473638),(1175,131951059804241),(1176,522480785270915134),(1177,3481959),(1178,4464634545523806371902),(1179,32989308665882),(1180,1117024664621293736),(1181,4169446089253357748241),(1182,1058459725174284427),(1183,3473467),(1184,1540340479806816278),(1186,116562259992721),(1187,481918149437308975),(1188,954876934080757899),(1189,1058448728514674830),(1190,11142297321521979711530),(1191,8634058125027579117706),(1192,1441214006924009504),(1193,508965587134169136),(1194,508965587939475516),(1195,62126366777376),(1196,12483739711),(1197,50179614501320403205255507223513284614),(1198,11142887295272188502030),(1199,11142671185715952746510),(1200,36574175408367542355755040),(1201,34456378341592113233592338),(1202,1396182408629731366),(1203,126455515504777),(1204,1040432681274695830),(1205,175925820325936),(1206,279249568330498086),(1207,53332421574688),(1208,2629947),(1210,1044962122311065775),(1211,136905372786872),(1212,463901001410535438),(1213,132506252337312),(1214,32989308600346),(1215,1441184870067208224),(1216,3514721),(1217,2892097),(1218,72543592795042589885202464),(1219,544997681010171936),(1220,132506252288160),(1221,15034171485),(1222,62126433886240),(1223,120407060603014),(1224,102814874558598),(1225,3383643),(1226,2892123),(1227,1013423726350532641),(1228,517946946456313882),(1229,7626485627525553365355790273511464),(1230,1013431426891784399),(1231,1040449725382910154),(1232,3481903),(1233,4464621029226359275576),(1234,36574249190830341827788832),(1235,4243016880121228558358),(1236,3449175),(1237,522479686363349054),(1238,1585320401054203933),(1239,3547439),(1240,1040432131183337622),(1242,3416445),(1243,36269877760486248263516184),(1244,213310893555784),(1245,11437499272096421175318),(1246,1008926175512887328),(1247,544992735422562360),(1248,436897546527571997),(1249,842269349062525062),(1250,120410953146515),(1251,986402131471908998),(1252,126034796857422979273547858),(1253,136901614297260),(1254,34760011924705551143452694),(1255,8265132239754171080737),(1256,12550070355),(1257,36574249231379233027620896),(1258,1441184320109936669),(1259,30789479956497),(1260,4169401058206027333664),(1261,1040432130981970062),(1262,3948017612972643303450),(1263,128653330300989),(1264,4888640139939974774716667598012592),(1265,8486515705333017067720),(1266,13208413754460270542886),(1267,128650578813027),(1268,8634071641874916556986),(1269,1657386792460615727),(1270,396364600662540310),(1271,842269899086766219),(1272,932347939015483531),(1273,1121528812528042168),(1274,109413756493959),(1275,842274297670213779),(1276,3481969),(1277,123159933321309),(1278,8855495627750747005067),(1279,1080987070167130256),(1280,3357663246472329019406),(1282,7674777880953391005831),(1283,9187564045425672847533),(1284,6494024117452704669832),(1285,579425459774628592790428836040),(1286,1067481769178652810),(1287,1085496168627437740),(1288,123709756670152),(1289,74962293200719305290121384),(1291,4280058990355221512224),(1292,4280058990354952880157),(1293,12322906976431257542670),(1294,932325396946477190),(1295,113809252556943),(1296,5050894430247727597098712604917782),(1297,8486322025807343861928),(1298,75264524642109965081100456),(1299,118210788909194),(1300,569514684466392652439331405958),(1301,7674750867052342616200),(1302,8597218666330316988586),(1303,98967926169768),(1304,101716906614956),(1305,17833685210871661313736710),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,16643956851),(1309,3416435),(1310,32644945066126123295170586),(1311,891425033308082321392344514600),(1312,936862532081139847),(1313,1666398390298755122),(1314,1053944579265749130),(1315,8523413684433464967302),(1316,8633913992245169733770),(1317,1121529364297343187),(1318,93469629595694),(1319,16108044397),(1320,132505379938511),(1321,66496823744058005491163275),(1322,13208332681418425950255),(1323,8302003221998886633617),(1324,11585073225236054728730),(1325,1058466322848465038),(1326,886401642377635721902182555727),(1327,111225640025575111036100625),(1328,6789122481387425939603),(1329,1040432123062132782),(1330,936859236700323945),(1331,103915594293390),(1332,96218677321870),(1333,96722588789153246166351904),(1334,8486484121854260568154),(1335,1103514963975757970),(1336,1085481323139809415),(1337,136901480063142),(1338,599232802376341099175820443793),(1339,132506252443855),(1340,1711429987989159996),(1341,118211393167510),(1342,8302003220902260686987),(1343,1657386792460615728),(1344,1040449725315760270),(1345,123709890977992),(1347,136905439903965),(1348,1080963428250878096),(1349,9150670557827942711496),(1350,8265082711149895884847),(1351,1630427866859126826),(1352,936862535235281035),(1353,136351858401432),(1354,121510196502728),(1355,136905439903956),(1356,12986944727088460570656),(1357,1121530463741853896),(1358,8855378505021028368525),(1359,8855486620552029077654),(1360,3984978655114472964138),(1361,15680011712221449371662),(1362,1085491219147604166),(1363,8486326530506415587462),(1364,8966158069548157690003),(1365,132506252378321),(1366,1040455773166624934),(1367,15101173920),(1369,16712106153),(1370,118209782145162),(1371,100617461899411),(1372,8929061901823307538601),(1373,101716906614955),(1374,3948017612972844769342),(1375,436899197137535038),(1376,1085468127255666827),(1377,1441185969377378333),(1378,1080987619922919581),(1379,130307833176236),(1380,7505387856700126030729720984199195),(1381,9187564043223428407462),(1382,1121528813870252208),(1383,1085496168627806416),(1384,117657945956491),(1385,8523206506205483950226),(1386,129206845071506),(1387,1040449725517127830),(1388,1121528813870252205),(1389,114363102093451),(1390,29319845736440270149648410),(1391,1085494518957400233),(1392,12987052816778052313120),(1393,1035925232752582790),(1394,4464548965584940433470),(1395,544997683493404731),(1396,824251651682672790),(1397,100616656593031),(1398,62871780292669494613074056),(1399,486439341250707488),(1400,3121214),(1401,62129588273200),(1402,14430126215),(1403,114363102478471),(1404,96768768565387),(1405,34088887451696),(1406,932356183674699911),(1407,1085491219147604103),(1408,1035946125889749192),(1409,11437499272096421175334),(1410,8486466158589753508040),(1411,13577312604388260962351),(1412,8486331036855090659496),(1413,1558298803491717194),(1414,815239503753166984),(1415,1020135437826175645975656529945),(1417,932341341542989970),(1418,1121498023584923801),(1419,72543186773015433035767840),(1420,1049437680969285774),(1421,8560329705974331457736),(1422,1040455772629491847),(1423,136905574195431),(1424,8486439136440018600103),(1425,70729023460508926341382190),(1426,1121499123901980838),(1427,1040455772025577647),(1428,123708481183889),(1429,581901641567992283501677453446),(1430,127008023134415),(1431,131951059501088),(1432,4243165518152533000218),(1434,118211795427475),(1435,12765664862997775466522),(1436,132503030800430),(1437,34156139261155254525624352),(1438,8486488679886492393677),(1439,11142617080943813640206),(1440,8892389088408227872910),(1441,8634058125577939419334),(1442,1085496168627699916),(1443,968388282986676362),(1444,27448025128),(1445,1121529914053157077),(1446,70730646913613844503167147),(1447,96768432128039),(1448,936862535234707471),(1449,1013430326641533073),(1450,9187577553474702426318),(1451,8264934056631018258465),(1452,136905372278937),(1454,127558852591655),(1455,34088618950688),(1456,264944558653512676857186967592),(1457,747786514375157185341655736334),(1458,1040449725516931207),(1459,12765664863547799822362),(1460,34088887451680),(1461,1085495067438088337),(1462,103372086837130244748140566),(1463,2629694),(1464,792349331851433204911765389344),(1465,30789479899153),(1466,8560329705974331482318),(1467,508963937866727472),(1468,12322934001327489499150),(1469,1657386792527724561),(1470,1666466560019808338),(1471,916150591401302634678472015922),(1472,33853797224871843798065199),(1473,4169455099202062680104),(1474,1013423729169260689),(1475,75264524642109967228846280),(1476,1058442131310518414),(1477,34155991687202664580775968),(1478,1932092074401251350),(1479,132503232192657),(1481,8929174493463661822102),(1482,14020070494803673833564),(1483,522480784197009458),(1484,1085497266461343889),(1485,1089990971021230278),(1486,1085494518957662409),(1487,9187573052624927908041),(1488,132506990485703),(1489,118210789040281),(1490,62870636662092568835793031),(1492,14429634631),(1493,132506251952285),(1494,198465338834984),(1495,1585320401255989280),(1496,72845344589573134576918664),(1497,66496823744058005826723980),(1498,127008761258150),(1499,127008022913159),(1500,136904768463029),(1501,1116994974383554617),(1502,118207768879242),(1503,63475173277808086433841299),(1504,1441218408795824169),(1505,522479686363103292),(1507,1089987120515678387),(1508,12987016787981905428497),(1509,1040445325121503367),(1510,1089990971021205705),(1511,1089998118048161993),(1512,1085496168560730313),(1513,1657386792460754961),(1514,1666466566462398514),(1516,14765654112),(1517,121510733349021),(1518,136904768422005),(1519,32038452888361113923944458),(1520,896308694488260742),(1521,828762947018899495),(1522,8929061901822569136274),(1523,132506251927705),(1524,136905574121529),(1525,132505379938449),(1526,1121523315976560841),(1527,1585320400987529296),(1528,2744382),(1529,1121529364297343197),(1530,136905372541043),(1531,136901614207129),(1532,175925820325920),(1533,9187528014428556943513),(1534,175925820260384),(1535,69823804979453883109982342),(1536,136905439715529),(1537,17531343052985563827470346),(1538,279256165400182801),(1539,7674777888649905578151),(1540,842273746773524627),(1541,136905506611381),(1542,134706416484541),(1543,104581012674759272432328730),(1544,6752269527285920612497),(1545,1067481769648455852),(1546,599232499111764944048062873734),(1547,1117015863091470423),(1548,842273747646120104),(1549,9187523510829667696793),(1550,136905573720217),(1551,53199119357155448965939336),(1552,123709756604576),(1553,9187564044322335940742),(1554,1666395090622799925),(1555,995409880751382726),(1556,1089990971021189321),(1558,6752319075129433923726),(1559,64383048328715367900954771),(1560,1711434386572542012),(1561,224857711607857),(1562,6368958884011645846577117779017768),(1563,1837521980254511180),(1564,114363101986891),(1565,1612416773058781282),(1566,8966203114341061484683),(1567,133605092679827),(1568,1085496168627699915),(1569,1058460275534569670),(1570,481918149437284378),(1571,9187564044874642219212),(1572,1085485721589465289),(1573,1085495067505270953),(1574,3800425643785434152982),(1575,7248511035),(1576,133606837706953),(1577,9187564043226314367183),(1578,544998784078938174),(1579,31131758528153741401669642),(1580,13208332681419164295238),(1581,1040455772629557383),(1582,1044962121035997319),(1583,8486515702034012422344),(1584,134702590951592),(1585,416),(1586,136904701190297),(1587,136351656050720),(1588,1842005786189193256),(1589,1080921090542780464),(1590,12618090910408166268950),(1591,3758489632),(1592,132503030833198),(1593,11476099122),(1594,93694961032858202682998803),(1595,111829881547431942942285874),(1596,13651113095330943262802),(1597,134706416558269),(1598,4464639049123836264488),(1599,111611974123661),(1600,8486322025807008301102),(1601,16644489273),(1602,116009685147786),(1603,15975961310911032279054),(1604,32038674276311596202786826),(1605,1085494515534741673),(1606,824254950418817166),(1608,579421832554398342737652990090),(1609,1711427238203187229),(1610,1819518574713471015),(1611,7416298266895443984529),(1612,103916399558813),(1613,1441218405373222944),(1614,14020966698481713848352),(1615,213308745850927),(1616,123709018407069),(1617,1441184319908610073),(1618,222104838873135),(1619,1058459725644292241),(1620,1085462629361762350),(1621,932356186829086859),(1622,8486322025257252274310),(1623,1121523314164433063),(1624,1544801199621603384),(1625,12214804537),(1626,8117409665079062012051),(1627,8117414157133615882380),(1628,56826413324833400894414988),(1629,9187320822455069933703),(1630,544755278406032920444406988938),(1631,10403111055),(1632,8633913987295756763182),(1634,9187559539076595622088),(1635,1794162),(1636,13577884581332616077360),(1637,111830102944383027137437751),(1638,1657456619972001840),(1639,164380478373928),(1640,103367400792108542871592982),(1641,1121498024188764299),(1642,4543799557155107736773363735101585),(1644,16711614581),(1645,599232499111764944048062873743),(1646,127008760782983),(1647,1693419988063158328),(1648,1441184319505956881),(1649,1085496166949920910),(1650,1121528813870399654),(1651,1022436975872401546),(1652,8117288054694178029595),(1653,73148535450834849361936523),(1654,13208990287230585815110),(1655,1049465171377447046),(1656,71333560143779537324466315),(1657,9187491972986416201912),(1659,13651113095330943262770),(1660,12987052816778924843040),(1661,113259361722383),(1662,3506223),(1663,14630527069),(1664,8855446079355061403737),(1665,576949579437753854169768378502),(1666,10469777441),(1667,1103514964244193426),(1668,164378196393990),(1669,17531121683048928624328710),(1670,56826413423925238221193362),(1671,7637875395503328444557),(1672,1121528812326477993),(1673,131957099659312),(1674,824256599686324359),(1676,8523413693231168536710),(1677,1094503917571063974),(1678,1053944579802652841),(1679,127008760193063),(1680,995415378779332754),(1681,8043735295270132564114),(1682,6862977020473640075402),(1683,121510666248348),(1684,1121499123834757255),(1685,1085495068646342832),(1686,833266548525547670),(1687,12322906976431257542726),(1688,8855491099951259574315),(1689,133605092409491),(1690,1085463728873414798),(1691,968374537145409671),(1692,69520909405721580577022087),(1693,8486470650642897944723),(1694,123708950913169),(1695,1360149213027319846),(1696,614091105900292572028834799814),(1697,62129588371516),(1698,56826413423925238221193367),(1699,8634112154473641828406),(1700,842269348727054478),(1701,1013429776415981724),(1702,1532010),(1703,8302021235847640326289),(1704,123152886276113),(1705,108208011521560239842902054),(1706,1040455770549117063),(1707,96217066512527),(1708,127558852501670),(1709,8966203114338980913327),(1710,130304208887976),(1711,96723215973965194959642656),(1712,132503232192687),(1713,1062978720112394410),(1714,75264561576132708304060583),(1715,13651707627107141738546),(1716,6789226075725338370219),(1718,13208386729564038815782),(1721,981868287690743863),(1722,179773641162792),(1723,1121528814205984944),(1724,3948013103325701980174),(1725,132506252443860),(1726,1008854700411830304),(1727,36272091640024608841080881),(1728,11585046203638290464813),(1729,1121528812594897041),(1730,1103505618394939548),(1731,4026925088),(1733,1008908581313396769),(1734,129204227498030),(1735,128106460790951),(1736,1080981022584717456),(1737,981886983751221391),(1738,8265132240304329556001),(1739,36574175408367542355623953),(1740,1049465171444646094),(1741,98967926202513),(1742,224306882388040),(1743,96768768655499),(1744,13873068562588793446456),(1745,1013426478284095630),(1746,13288783958),(1747,117655865139289),(1748,71334740861516985543000203),(1749,1441218405171912736),(1750,508940846780121105),(1751,1085491219280551951),(1752,1925234),(1753,64987511238522682488291475),(1754,8634058125027780444298),(1755,1121528814071316649),(1756,136905573703833),(1757,15033565217),(1758,12618036865563303231567),(1759,1121531011081502901),(1760,6789217058629136621704),(1761,111834013960417611940257874),(1762,8744810635517526139046),(1763,933978),(1764,8855274878243026100282),(1765,16644243513),(1766,1058457524674879630),(1767,1085496164869308521),(1768,599232499111769452597506064552),(1769,8523413690482456576143),(1770,599232500292500697545736077446),(1771,1117010917370249273),(1772,1040445325926916231),(1773,123708950937633),(1774,131945422250016),(1775,133605495595214),(1776,1925210),(1777,1657386792527716369),(1778,1657386792527724591),(1780,828762948898177171),(1781,12618554794363924963398),(1782,1053967119656853683),(1783,9150639029324163661929),(1784,8671005660219421343883),(1786,13355924648408021327914),(1787,1612345298024603689),(1788,1121528813870227632),(1789,8634112156672665083962),(1790,4464548962835691454496),(1791,16242204859),(1792,968375087236792473),(1793,995415928602190022),(1794,91277847448039477437923375),(1795,1932087675817869326),(1796,134706416476340),(1797,1013431426891325585),(1798,126451555590243),(1799,18438258805648117498970122),(1800,6863017558368784269427),(1802,1121531011685253288),(1803,13892714529),(1804,13872496542763753201720),(1805,10847144907794660253719),(1806,1532018),(1809,6899911046515666509959),(1810,74962256293718159898493070),(1813,940945655496914586780666634288),(1814,596757829139718026979221807239),(1815,50180425800181033961131493015947657256),(1817,1040445877024596103),(1818,1058442681200550027),(1819,1040432681274704047),(1821,1914089222441812010),(1822,12987016787981838319633),(1823,932341891634380939),(1824,824255500577259655),(1828,8892389113150192607367),(1829,1121530463808970936),(1832,123705796829329),(1833,616566985978840816230501834956),(1834,132506252337245),(1835,1657386792259280913),(1836,8486515704233438339277),(1837,3579087224650907090984),(1838,123709286514833),(1839,34155733450810477590773809),(1840,15053088153034193207368),(1842,123709823811791),(1843,1121528813467541680),(1844,11843327642267988451354),(1845,891425031574052344718489354278),(1846,136905506594969),(1847,123709286899872),(1849,3579087224650907131951),(1850,136349643120727),(1851,72845455256526777952116878),(1852,75264561576132708304052391),(1855,100615582834826),(1856,7416419864085382987921),(1859,7261399777570449922909246547361830),(1860,103916131229862),(1863,8929061902373466005673),(1864,123709823328401),(1865,792727003308638254),(1866,1441182120080048145),(1867,66497856824778177679360139),(1868,1711431636585504828),(1869,113260167282749),(1870,108202661326189092844003375),(1871,1121528813870096557),(1872,932341341542989959),(1877,1121528812259319953),(1879,842269349196734606),(1881,16106528815),(1883,12618469225971206258775),(1884,833266547921584281),(1885,123705326968925),(1886,1116992772810154000),(1893,6493974569610130817105),(1894,436900295977967656),(1895,119859250946183),(1896,72845418363038630533013646),(1897,1121508470824566965),(1898,66498483964537087903039633),(1899,1121528812595151032),(1900,39216688545572550453213186462837874828),(1901,66196547657538609962229900),(1902,55617266144289887205113992),(1903,1094492919233421465),(1904,6789217058629136621718),(1909,13872496536165609562167),(1910,7859141725703172726934),(1911,111829881506892948957519927),(1912,1053962166686457949),(1913,707145415577936006),(1914,435803256654173686345998860422),(1915,1824007880823758854),(1916,936862535504150543),(1918,13651707570481151828023),(1922,11142887365099632590862),(1926,10201341985),(1927,127558852329543),(1929,1116978477548707933),(1930,83569393999959),(1932,8929075414271926919334),(1937,62870636653077122505597064),(1938,8117553796212875042955),(1940,127008023109782),(1943,1103514962096447634),(1944,129199126544416),(1945,120410953375858),(1950,616567288431679147526644490420),(1951,1035937327380496551),(1952,1013430323420274833),(1954,9187518998431128805529),(1956,1040455771018895529),(1958,7896044216647773003834),(1960,435805674616520401644369838214),(1962,842273747645841542),(1963,74962256293718160435437736),(1964,614091105900292554434501009580),(1966,74962256293718160435380270),(1967,1040432681274703918),(1968,72846267097939996992471174),(1969,8671005660219421614219),(1970,584378731421040985658298343599),(1972,119857236893723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c5cc86331c59 0x3acc5af423b890e 0xcac0d6823b052f 0x34a43648077061e) (w 0x1c4051804d10ce 0x37fa038c1e9005e 0x376403840778d86 0x2c941958d9a80e3)) (q (w 0xbc03881cd04da 0x6b2017c1e90116 0x734003802f1a4a 0x234443940718122) (w 0x34020f4c9fb02f2 0x207c0bc81e91b5a 0x343c03a41e990de 0x3b3c0f480f718fe))) (q (q (w 0x27d40ce8a5b06e2 0x1c40f8828f191a 0x29246928009009a 0x9b41388007005e) (w 0x1c63ef8091039a 0x1d605980ad02d5 0xfa403881cd14e5 0x109c57b4071839a)) (q (w 0x2e3c6dd8560815b 0x2b20f4c65d04e2 0x13841d140ad885a 0x109409a841b0d72) (w 0x1c4198810d1642 0xb40e481d3004a 0x219a00fc3e9003e 0x8ee18781c9852e)))) (q (q (q (w 0x281214bc02f10d5 0xfcc026892508b6 0x21cc00f886f1e2a 0x8ee02680710476) (w 0x21aa14cc5e918b9 0x1c743b2830f17f2 0x21e2181c02f009a 0x174c635433b8532)) (q (w 0x219c44287dd08b6 0x22c14c804d0122 0x16c462e83c714b6 0x1ae21d4cc5b0d82) (w 0x316c0e983050cf2 0x346c2e9806a878b 0x27e462e83c703a6 0xf1418789510ec2))) (q (q (w 0x7c3ef807110ce 0x1ae19d8299176e 0xf162cc80ad1685 0x166c0bb8b8b0675) (w 0xa6c41985790ad2 0x11641878091045a 0x11dc34a84110d72 0xf1422d848502ba)) (q (w 0x346c0358c0b035a 0x17c41e381d3009a 0xbc0038c5d0ba6 0x1ae14c83a9176e) (w 0x174c026883318d5 0xa6e53981ac845b 0x17c40e98ea1042e 0x316c03585b118ba))))) (q (q (q (q (w 0xa6462e8485045a 0x9e45bb421788b6 0x85c038886710f2 0x31742e9804d08b6) (w 0xa5a10bc299176e 0x9e438e876517fa 0x7c3ef807110ce 0xa6443c804d176e)) (q (w 0x137460e8196845b 0x167c2cc8ca1052f 0x8b46218e330746 0x17bc03585b1042e) (w 0x1ae1e38c5d18b6 0x19d4198810d060d 0x85e00483310d72 0x2812116c0090ce9))) (q (q (w 0x94184429982ba 0x1a5411682990046 0x22c01387c2845b 0x36d450540278b3e) (w 0x9c4568299800e 0x57411686b30b32 0x9e10b806b0d2a 0x1ac45682990b31)) (q (w 0x17cc0e4422d82ba 0x5dc0cb830f0ad6 0x1ad42cf85990d72 0x574116808b0122) (w 0x7260138217009a 0x2a6c57f86bf0821 0x1c0e4839f0742 0x1c7a013c02700d6)))) (q (q (q (w 0x187457e41c98012 0x73475081c91492 0x313a116c0070122 0x15f432e86211caa) (w 0xd845fe8ddd04e2 0x219c026871d0eca 0x9e4358027045a 0x9c0bb837f0fe9)) (q (w 0x20ca013c4eb042e 0x1fd210bc2711c82 0x5e41ca81771a9e 0x12145a98485009a) (w 0x2d7c1878f3c845b 0x2a6c0bb86950d36 0x11f402683a30b36 0xe5214cc99d08ee))) (q (q (w 0x16642b1817910fe 0x1c743b2822d0532 0xbc026806b004e 0x14dc273422d89d6) (w 0x167c0bb8b69061e 0xbc0138179009a 0x20ca14cc59909d6 0xa6424282170122)) (q (w 0x39647294091845a 0x9c0488e4914ee 0x9e03584eb005e 0xc2c048c0231481) (w 0x102462085f51642 0x9c038806b15ee 0x9c00f87df0606 0x1afc50681e8842f)))))) (q (q (q (q (q (w 0xcac1978b2117ca 0xbc003800900d6 0x2bdc10b802700e2 0x34e418541e98122) (w 0x1c4035809103d2 0x3012035c4eb004e 0x3d34288881d06c2 0xd8440741e990de)) (q (w 0x1340f488a1151a 0x2a3429941e9890e 0x1f7c0f489251142 0xbc038801f10ce) (w 0x134035845b09d6 0x13ac11d406b804e 0x93a035c06b004e 0x1c61cb839304e2))) (q (q (w 0x7a0f4c04d0e39 0x9c03587df09d6 0x9e1948edc803f 0x2dc4a280f10261) (w 0x30440d6406b80da 0xc43d9802700d6 0x4340bb8dbb0116 0x85e5288d4080d7)) (q (w 0x1f7a116c0070ca5 0x23c25f406b80d6 0x3cfc282423b800e 0x84c1458268849f) (w 0x295c2cf4299839a 0x4443d9887f02ee 0xe1c03143038fea 0x21c56d840500d2)))) (q (q (q (w 0x1bd43218c4e80d3 0x9e45af433b8a66 0xf160d48a888753 0xfa666e81d11c49) (w 0x7de2e481f70c05 0x1b5a1f9c04d142d 0x722204c3910c82 0x110c43c441f821a)) (q (w 0x12fe379887888eb 0x20c2273c98317f1 0x19dc5ce4523850a 0x2e7c5a283a307be) (w 0x37e45a58b1f0746 0x195460345698bd2 0x15e61e187ab155a 0x1af2320c4250745))) (q (q (w 0x2c02321c5f51896 0xf0c32045018a02 0x194e4ca852a8c83 0x19d659684b30c81) (w 0x274443d8a391391 0x253a33bc6c310ee 0x19e655683c304ca 0x30cc33387ed0d25)) (q (w 0x188c151860d124e 0x1c7437b893f0f92 0x1a1e1bc83611786 0x1a1c33387eb0c91) (w 0x27e4151860d124e 0x1c7437b893f0f92 0xde41b08bc309aa 0x1a1e3118c4f083a))))) (q (q (q (q (w 0x107434383db16c1 0x25ac4a98649062a 0x1c743b2893f13f2 0xde41b08bc309aa) (w 0x39421bcc623189e 0x128455e41938326 0x26b21edc04d0a96 0x262454144a18a1e)) (q (w 0x2c9416446878b36 0x1ae40eb80d705ba 0x2d7a0ebc9771612 0x282190c2750642) (w 0x249409185190846 0x28648086fd0dea 0x624192851f0a39 0xf7435487be8247))) (q (q (w 0x147c322418983ce 0x71c14785ca8847 0x97c507451d8bda 0x172e19982e88a3f) (w 0x26c2349c331060d 0x1844a746a785ae 0x1846da46b388b2 0x2da235fc3cf0dc6)) (q (w 0x30cc5a48bc305aa 0x1b062f4871a85ab 0x1b0e5a4831916d1 0x6ea37ec1cf1811) (w 0x115a38dc1cd039e 0x1c7e32f826d1b1e 0x2b342f4844d0b8d 0x2b343978b748eab)))) (q (q (q (w 0x1a945b447bf8bd2 0x340848a928f87 0x8b400647dd8456 0x13449a47eb90ce) (w 0x20761b2870e8fdb 0x140240fc6851785 0x29dc2cc8d7b0966 0x1db61cf876c9053)) (q (w 0x120c416c3c30e75 0x20fe5f88d2e9067 0x2fe2421c8f31505 0x1dca32dc3610cb6) (w 0x1f0c32447738b4a 0x2bc43b086d713f2 0x210c07147c3872a 0x26642948b969087))) (q (q (w 0x1c3e34282ab0e1e 0x305a422c29116d5 0x13a42964849866e 0x15144dc484d8b0e) (w 0x94c1a145438a86 0x249a2a2c2ab1606 0x13449248ad8556 0x230e0268d7c917b)) (q (w 0x129c420851511a5 0x1b2a28ac4f909f6 0x115c67d46cb8cc6 0x19ec28148d180f6) (w 0x235624184548cf7 0x18041cf83e1042d 0x23665198342842f 0x182c55e86cd1261))))))) (q (q (q (q (q (q (w 0xfd402686df0f92 0x1dac62c883e8d9b 0x834685872b075e 0x20543fb83f50c22) (w 0x1cae699887a841b 0x3ac0b584351969 0x21fc0d5814b06da 0x13c4637443582ee)) (q (w 0x68a470cc8311b7 0x1c2448641a395b2 0x21e475d88e91002 0x21fc3fa804d109e) (w 0xe3c4df47098f66 0x3a42231c4630c9a 0x177c23148ed8a5e 0x38aa231c8e90fa6))) (q (q (w 0xe4418f83231706 0x23f63b88c3311e7 0x5dc486c98911d9 0x22a4384491f90fe) (w 0x344443347098f66 0x38dc15d8d9a9153 0x214433492585e2 0x250e4b5886a926b)) (q (w 0x61425f49518eca 0x61641b882110d6 0x219a4b9ca2910cd 0x37bc4734983964e) (w 0x129c34289309313 0x15343158804932b 0xaac18882308a9b 0x2143d1423183c6)))) (q (q (q (w 0x102c5ed8f248f47 0xb2633182c8900b 0x21ea15dc2bb10f5 0x1a0443d46978d2e) (w 0x16ae2d5887a8d03 0x1a7a34ec6630d39 0x198c2d8469f8cc6 0x19fe33f887a8b63)) (q (w 0xb1a339c67310f5 0x198c26442c78cc6 0x12ce259887a8993 0x130a25cc4b910f5) (w 0x198c26344c38cc6 0x132e33184ca898f 0xb2a260c4c110f5 0x1a5443d42cb8cc6))) (q (q (w 0xb0e161887a8d2b 0x16ba4d6c66314dd 0x198c54b45af8cc6 0x26e63318b9a9367) (w 0x2fca4facb4b10f5 0x198c5e74a038cc6 0x282e3318c00940b 0x30a2506c6631799)) (q (w 0x314443d4a158cc6 0x28a63318c14942f 0xe02520c66317c9 0x198c60643818cc6) (w 0x29be3318cda94af 0x31ea542c663150d 0x198c6b24a878cc6 0x246e48d887a9513))))) (q (q (q (q (w 0x39e230cc6630c31 0x3b7c43d4a8d8cc6 0x7be33181ee9527 0x3c6254bc6631ba1) (w 0x198c5bf4ab18cc6 0x1d36331874c95e3 0xffa57ec6631d1d 0x198c5c943ff8cc6)) (q (w 0x2c263318dd495ff 0x21ea11ac6630469 0x198c27940e381c6 0x292e3318a4a89e7) (w 0x205a55cc6631571 0x198c53a48178cc6 0x1f1e33187c694eb 0x303a588c6631c11))) (q (q (w 0xb0443d4b278cc6 0x141e33185068583 0xe62599cc3d10f5 0x198c67543998cc6) (w 0x2d2e3318d06968b 0x21ea5a9cc0b10f5 0x377c43d4aa99552 0x1d1e331874696b7)) (q (w 0x2db25afcc3f10f5 0x198c0e44b618cc6 0x107e331841e8393 0x75a33ac67510f5) (w 0x199443d41d78cc6 0x2db63318f2e8ccb 0x21ea331c663178d 0x356c43d45698ad2)))) (q (q (q (w 0x20a6414887a96eb 0x21ea421c84310f5 0x39b443d41a38346 0x1c26384887a96ff) (w 0x2cfa43dc92510f5 0x382c74848239046 0x1c84088867a924b 0x132233dc3310d72)) (q (w 0x16946fa449b8936 0x1342a789dc967f 0x2e0e6e786ac93bb 0x26ca5c5c31716d1) (w 0x2e4e2818b91896a 0x5060a0854f068d 0x26ea1a3c45b0b21 0x3a5a5cdc75b0e86))) (q (q (w 0x169471d4b9d80ba 0x22cc45a8b9f8dbe 0x29b430648b5809a 0x29b636f87c91542) (w 0x2e9e464850f11a5 0x7f4310804d14d9 0xd8433386d694db 0x1f243068dfb124e)) (q (w 0x13447486df1002 0x7f43108a6d0d92 0x7f430988b50c26 0x205c58046678c42) (w 0x29b63098876916b 0x29cc7ab46678cce 0x8d41368d5d0ca2 0x1642d881cf12ea)))))) (q (q (q (q (q (w 0x29ce3098241044e 0x1b025dbc0eb02e5 0x22625e2cce504be 0x1fc2456c8ab115a) (w 0x204a5e3c6ad11d2 0x204e4ac8bbb06c2 0x2f1a28fc51f0b91 0x256445686851026)) (q (w 0x29cc5e2851f0ba6 0x16c40fe86210c72 0x184c12082270cce 0x22b60268aa09027) (w 0x25666e286510b91 0x29ce44d8aa1113d 0x1b6a445caa11115 0x23a44008c550fe6))) (q (q (w 0x2eee2cc87f393f6 0x5dc41a85991161 0x5c40b980ef0042 0x24044c086c91776) (w 0x357436f87c90c1e 0x17242f68651009a 0x188418d81d5148e 0x29b433385b103fa)) (q (w 0x164029805d000e 0x10bc563821d069a 0x184c40986390c76 0x10bc60940218482) (w 0x20d612086130c76 0x1b24310804d0fe5 0x2e1c19581d68fe7 0x20d43f948b195be)))) (q (q (q (w 0x8456f8d5d1162 0x90431c863b073a 0x199c0038813043a 0x24023f9c6130b62) (w 0x17144684835809a 0x26bc50780b904ba 0x6bc4b6871d04e2 0xfc182886706fa)) (q (w 0x1fcc0b980ef05c2 0x10bc0108adf1aba 0x2b1c31d8639073a 0x204c1a68351043a) (w 0x1c02e805300b2 0x184c2d8824103fa 0x18845dd40218cce 0x2edc5e2842f0d92))) (q (q (w 0x35743288d55001a 0x16c4114851f0bda 0x18ec21b86390cce 0x8ac1aa834d158e) (w 0x8612086130042 0x8205ccaa111a5 0x29cc4524021809a 0x217c550885486fb)) (q (w 0x1c241c9439d8a9e 0xe7436d880d0eca 0x2b1c1708b9d02f2 0x13468e8d5d05be) (w 0x3874120822b044e 0x18840fe86130042 0xd947b4897c873b 0x2e741ce889f10b2))))) (q (q (q (q (w 0x34746ae82df05c2 0x8ac563822703fa 0x387466382410c26 0xaec6b443658042) (w 0x2b045ba8d5d1426 0x18e470e82270456 0x3d621cec2410c26 0x227c4b585ed84e2)) (q (w 0x1e7407d8da48ccf 0x363c3d686b105ee 0x25642d385d3035e 0x168c33385b30a3e) (w 0x1fc43a587c90c1a 0x23a438e86df0eb6 0x7f431088cd111e 0x18ec2098639044e))) (q (q (w 0x331c02686130482 0x841b2839d1c3a 0x1ac644588948ccf 0xa8407d8d230d01) (w 0x1a0c35882f305ee 0x13438e86ad0e96 0x363c2e1800b198e 0x174c3288d9f035e)) (q (w 0x18e411381fd0c42 0x18ec1d08e1d0456 0xd941ce86130482 0xd963f886670042) (w 0xdf6026896b06f9 0x1d6c1b28a0f04e2 0x387466381fd0c42 0x8412086130c72)))) (q (q (q (w 0xdf21b2c04d11d2 0xd9438e87650bda 0x18e411381fd0c42 0x331c02682410c26) (w 0x1ac21b2c0211c3a 0x184c0fe86210632 0xd94187839d009a 0xc6444745c38042)) (q (w 0xd94187839d0b86 0x23aa1b2c021198e 0x18841b288b90172 0x331c026861303fa) (w 0x2dbc1be40b98042 0x1b047258271061e 0x89c6888d5d0d2e 0x18e405c863b085e))) (q (q (w 0x3874663804d0482 0x18840fe86130042 0x19445f4837c86cb 0x1c746e2876504e2) (w 0x7f4310836503b2 0x1a5c026822b000e 0x89c6888d5d16a6 0x2e431d842f1c3a)) (q (w 0x8466382410c72 0x279c2dc40218c26 0x13436f893310ea 0x98450785d3074a) (w 0x8ac70e822908aa 0x10a42fb8479070e 0x84120863b0742 0x12845ec40b98c26)))))))) (q (q (q (q (q (q (q (w 0x21bc2a786770f42 0x2edc21a8871109e 0x2f143fd887d1aba 0xd342d880b90cf2) (w 0x341aa86c91c3a 0x8ac114808d04c2 0x10dc1c3845515ee 0x2b1c31d84790852)) (q (w 0x8601082410c26 0x2e6452892d1145 0x184c12080210c71 0x21dc4f3873e8043) (w 0x57c0b8422790ea 0x17546b6415f996e 0x192c2f286488453 0x90602689308457))) (q (q (w 0x229445183ad1111 0xdf62378e5e86cb 0xd221cec2ab11c5 0x5f44e043498556) (w 0x10de121837082fb 0x1286138862115dd 0x170e3ae89b50dad 0x114a2f2c5470de9)) (q (w 0x2e646c7863b0852 0x234136848716d6 0x17b65d089b88853 0x2892309ca0d1169) (w 0x18e60d38d770516 0x2392333cba10f99 0x213a33bc8ab1c0a 0x85471f467993aa)))) (q (q (q (w 0x1b0613a8e868d63 0x69e0d382131445 0x16423cec89116e1 0x23741cb87631302) (w 0xbd470d82f28f43 0xa4c03680be85eb 0x128c26a89308f5b 0x1d9c25389228f9b)) (q (w 0x3bcc05d47678a86 0x149c66547f3974a 0x1fee26b84c28a4f 0xa2c4bb8c61163d) (w 0xc641c94813851e 0x222e2538b9690ab 0x2e7a455cbf5170d 0x8dc10848b18c46))) (q (q (w 0x234e11681ba91a3 0x2dea08ac1150391 0x1fe443c48dd88e6 0x2a8a472c87f109e) (w 0x287c41086df04ee 0x36ea491c07b009a 0x31a46434959943a 0xc84497831d0142)) (q (w 0x17dc5b9871d162e 0x16c03d804d0962 0x286410818b04ee 0x20845b9830f0a0d) (w 0x284e49789848643 0xc8470e84b30bee 0x16c27e87b90142 0x20840c58867001a))))) (q (q (q (q (w 0x36438680d110fa 0x6cc4db40a18046 0x8cc4d082d304b6 0x48436f89d7101e) (w 0x34405081191246 0x8c175807b10ea 0x364386886704ee 0x286410818b009a)) (q (w 0xed411981df1ae9 0x96412d850d0036 0x268416984f709f6 0x1b7c4eb880f1352) (w 0x62c13b804d102a 0x21bc2d98821093e 0x6e433807b01f6 0x160452589ff15a9))) (q (q (w 0x20843dc812310fa 0x3402d899f08b6 0x10ec011801b10ce 0x34606c870d0142) (w 0x6bc43c85d30e71 0x1345568c530f56 0x6cc06885b08367 0x116c3dc812310fa)) (q (w 0x6c006805b133e 0x208413b80a10046 0x10ec06c870d10ce 0x2ccc4c240d180f6) (w 0x116c0688f331c3a 0x62c050801b133e 0x10ec006805b1042 0x6e06c80230e1a)))) (q (q (q (w 0x358c2db86210c91 0x21dc27d825b10f2 0x1f4c4d489a117ce 0x205436f884f040e) (w 0x9dc0bf892311d2 0x2084433890900b6 0x287c386800d0232 0x3ec026807b0046)) (q (w 0x21bc43a80d9093e 0x39fc00f8e748143 0x13c44a940d1801a 0x115c22d848310f2) (w 0x132a091c877009a 0x48a0bfce1d0d92 0x20544d484fb074a 0x127c437804d1be2))) (q (q (w 0x48e73f8d3d01f6 0x1ae428386950989 0x6ce04384530816 0x136435d85d308e9) (w 0x6cc22d8487128a 0x20544d484fb074a 0x127c026890710ee 0x27cc4ff41b390de)) (q (w 0x294425f41df8742 0x36ec410845b03be 0x26a427d83a508ae 0x6c6f88877102a) (w 0x6ec43e83310366 0x127c07d804d10e6 0x5fc435810d10de 0x48a0d9c0d91cfe)))))) (q (q (q (q (q (w 0x5fc43581b30142 0x71427b40a181b2 0x28456880d10247 0x36424f80fb009a) (w 0x143c09140a190de 0x136460e886f10fa 0x127c07d804d098a 0x13da091c87301b2)) (q (w 0x21f46e585d31962 0x464068801f18ba 0x36424f80fb15a2 0x31aa068c0a110de) (w 0xb9422d84830afa 0x250208cc04d10ce 0x18440a84591352 0x186026870d13b6))) (q (q (w 0x365c01e81770271 0x208443e81cb05fe 0x19bc2e784db10f2 0x11f40ae8483090a) (w 0x46417285d308b6 0x26a427b84fb074a 0x184086804d102a 0x21bc05080d11cfe)) (q (w 0x18607d849f01b2 0xe9422c8a1f0035 0x102c40a89a909f6 0x13403088730246) (w 0x21bc06c849f01f6 0x196a030c0d11cfe 0x5dc474875b1002 0x1342cc85410b3e)))) (q (q (q (w 0x16642a08ae68143 0x34643c89a30a42 0x4663b685971af5 0x28443e8dcb01a1) (w 0x4440268e1d10d6 0x57441688750f72 0x364275800d0232 0x4bc4dc40a180c2)) (q (w 0x3427e815d0142 0x28606c806109d6 0x31bc18786b91b95 0x1664242874909e2) (w 0x28426c84d714ee 0x1ae2050c0610222 0x34654d8b4505fe 0x372c2114119810e))) (q (q (w 0x6c068412390fa 0x13443c81230232 0x4443ef88730f72 0x2841cf84b309b2) (w 0x18406c84eb001a 0x466329859081a3 0x116c0b6884f0a92 0x115c1f6805500be)) (q (w 0x127c00d819d08b2 0x364275800d09fa 0x44405087df10e6 0x12c443884d709b6) (w 0x121c548412380c2 0x13ac00684fd0246 0x34606880d900c2 0x17da091c9451521))))) (q (q (q (q (w 0x612097c76d1292 0x21dc70e8123125e 0x21cc205840d0992 0x34409781110142) (w 0x13f406c84eb001a 0x6c22c412380c2 0x13f409180a110e6 0x2514229401b80c2)) (q (w 0x48c00d80a1810e 0x13ac27e800d01a2 0x192a00dc0d900c2 0x39bc6dd406188b6) (w 0x5b443f40d182ee 0xfdc33a412382ee 0xea4453417f968a 0x6ce2b1859a830b))) (q (q (w 0x13e02b804f0245 0x15602a805f02d9 0x2e3448041238322 0x72e0c78a52838b) (w 0x209441783ad1061 0xac29c845883bf 0x6c06c811f0046 0x23a43ad8d5e8643)) (q (w 0x354423a43b590ce 0x108e43b882110f2 0x8c22c8db10821 0x132c00384c50742) (w 0x36408f802b0642 0xfb408c43218036 0xac048845908b6 0x36438640918046)))) (q (q (q (w 0x21c467f80908233 0x127c08b818710e6 0x1792048c0d90036 0x34206845108b6) (w 0x36ec026887310e2 0x13f406c8091021e 0x36447c40918642 0x2c2c45041878642)) (q (w 0x1d2c17c82ab113e 0x6e4480871d0f36 0x3a84556886710ea 0x1343638ce70c3a) (w 0x45c011845907da 0x6c43480d9030e 0x13f44dc83a1190a 0x3ec24f83211b62))) (q (q (w 0xc8427e8091127a 0x36449040918d8a 0x10362e98a20830f 0xc8427e818708b1) (w 0x6e4206887c897f 0x21d452f8b770b4a 0x21cc43c892f110a 0x1f4c43488771042)) (q (w 0x32ac4338bff11d2 0x17dc25f80070142 0x6c24f80fb009a 0x3ccc2d884b109fa) (w 0x28629c80910642 0x253a206ccff1355 0x13f406c800d0046 0x12fe04883210142))))))) (q (q (q (q (q (q (w 0x132e43386b304dd 0x33fc29583ed08b1 0x21c443984fd093e 0x13405089010f36) (w 0x22144bc45498642 0x1ec0478a1f10ce 0xc3c35d887c8afb 0x12fc2be85488bef)) (q (w 0x6c434887501b2 0x174c35285f6897f 0x219c0dc83ad05ee 0x2afc1f684590e1a) (w 0x127c5a589e71262 0x1c743a5887110ee 0x152602688150fee 0x12cc0978a51168d))) (q (q (w 0x3ec43a84bf0a92 0x24419084fd01b2 0x21cc00d88690142 0x11ec1fb8640825f) (w 0xfde27e873b190a 0x150c16783410569 0x14ac17b82f90192 0x18443cd874b0a62)) (q (w 0x1eac2d189010e3a 0x6bc1f683d107ca 0x1340bf8a810c82 0x12cc4388873093e) (w 0x96c4d086de82ff 0x2dda15ac867035e 0x221415a85cf0ba6 0x5fc03d870d10ce)))) (q (q (q (w 0x29444a2887907ee 0x36407d804d0966 0x21dc00d88690142 0x13f439d845b0122) (w 0x11d20bfc321025e 0x116c43b82b5809a 0xb3c2bc8e3e859f 0x174c5ff870d0d66)) (q (w 0x2ab42e38a270052 0x4bc39d817f0b62 0xc8427e801b01b2 0x1eca014c0a10122) (w 0x115a02ac17700aa 0x4644a780918dfe 0x286014832109fa 0x46622987a70821))) (q (q (w 0x21e444280a910f9 0x2a04097ca9b10ea 0x120c23b84d90822 0x116c23e848502ba) (w 0x13443380910232 0x13f406c80a11242 0x9ba048c0290642 0x2ab2050c4590c3a)) (q (w 0x284433812f19ce 0x12140ae848309b2 0x1164212845b08fa 0x2440c38a5b08ae) (w 0xc8427e804d190a 0x320c1d440918052 0x135c2cd817710f2 0x134433815d0906))))) (q (q (q (q (w 0x6c04884fd05ca 0xb92050c3210052 0x466190809109fa 0x135c28381270b35) (w 0x4640ae84b10966 0x45c01483210142 0x36400d8091000e 0x21fc09184588143)) (q (w 0x1ae4470404f809e 0x1364027859b024e 0x5742418a9509b6 0x32ac22b847d090a) (w 0x1c08b80a1011e 0xc8427e80290122 0x331a00dc0d90036 0x38f2014c4c5098e))) (q (q (w 0x290a027ca7f0ae2 0x11cc02740918556 0x28600d84fe809f 0x1a0206cc22706c9) (w 0x219a08bcdb10b5a 0x1324071411984ce 0x4be2fa86bc8247 0x5fe1d085670245)) (q (w 0x5aa0c3c04d1579 0x13546bf426781de 0x2f0c4aa8b69101e 0xb96278897e859f) (w 0x21fa190c0031b75 0x388c59243418006 0x3ca21e8c1ab0656 0x5ba1fbcb2d0036)))) (q (q (q (w 0x2152212cbdb029a 0x8cc644447386c2 0x11de147826c88eb 0x11da1e8c3d11975) (w 0x2fac32e4477838e 0x11f60c9874888f7 0x12fe3ef84858fea 0x140a25ac4b5185d)) (q (w 0x2cba262c56d09ae 0x284c43944d586b2 0x150e2788cc889fb 0x2752146c28d10cd) (w 0x11cc453417b82f6 0x1b82239c89711de 0x1aaa2a4c08100fe 0xf562ed85b907aa))) (q (q (w 0x1da22b3c04d1029 0x14ac29880431206 0x144c28583ef1402 0x38421f7c04d094e) (w 0x7d4099456d9bd2 0x7d607281910fae 0x30d22b8c9b110cd 0x1bdc4bf839303c6)) (q (w 0x178a0f1c04d0eca 0x1bc46745798f82 0x176e0268b8a8afb 0xdfa2f1cb9b13a9) (w 0x3b465e41918322 0x96e026825a8beb 0x97212cc04d04b1 0x1341cb425d809a)))))) (q (q (q (q (q (w 0xe560268394872f 0xbda1c8c04d0721 0x1341c942f7809a 0xbce02682f28727) (w 0x230217cc04d05f1 0x13446245f7809a 0x19260268abe8c83 0x235a329c04d1585)) (q (w 0x134471466f809a 0x1a0602688e88ceb 0x1b7a37fc04d11f5 0x13440c46df809a) (w 0x1c760268c9c8e1b 0x269239cc04d1935 0x134494473b809a 0x1db60268d788ed3))) (q (q (w 0x24b2221c04d0885 0x13437a47a7809a 0x70602681c08deb 0x24ea3d5c04d12b5) (w 0x13437d47c1809a 0x203e026896c8df7 0x268a2bac04d0ae9 0x1347174815809a)) (q (w 0x20b602689aa9033 0x2702460c04d137d 0x1344ec48c5809a 0x1916026864491af) (w 0x1f9a054c04d0151 0x13450c47e7809a 0x2206026888091c7 0x95a474c04d1661)))) (q (q (q (w 0x1345354257809a 0x23e60268ae491df 0x9ea47dc04d122d 0x13462a427b809a) (w 0x242602689609203 0x2f0a48bc04d1899 0x1343084921809a 0x156602685588c23)) (q (w 0x27b23f7c04d0fdd 0x1345cb4923809a 0x24b60268b689253 0x31d2498c04d1675) (w 0x134495493b809a 0x7fe02681fe9257 0xea211cc04d0471 0x13422443a9809a))) (q (q (w 0xcee026833a8893 0x102249ec04d16ed 0x1340384409809a 0xbb602682ec80e3) (w 0x1c3a37cc04d0df1 0x1342a6470f809a 0x836026820c8a9b 0x23f216ac04d05a9)) (q (w 0x13447948fd809a 0x20fe026883e91e7 0x208a4a0c04d1329 0x1346fe4823809a) (w 0x1f0e02687c29293 0x1f6a40fc04d103d 0x13458747db809a 0x118e026846292a7))))) (q (q (q (q (w 0x108a361c04d0d85 0x13442a4423809a 0x22c602688b090ab 0x2072206c04d0819) (w 0x1340be481d809a 0x71602681c482fb 0xed21cec04d0739 0x1343d043b5809a)) (q (w 0x179602685e48f43 0x1bba4aac04d173d 0x13405c46ef809a 0x256e0268afa8173) (w 0x1f3217ac04d05e9 0x1340c247cd809a 0xb3e02682ce830b 0x11ca3cec04d0f39))) (q (q (w 0x1344454473809a 0x48e0918d20809b 0x10d20eac1d503b5 0x9dc29941db8016) (w 0x222e410886b086b 0x25d46cf865508a9 0x10d24b0c1cf011e 0xe1420588d51b76)) (q (w 0x1ec13b8258886b 0x26bc4338207086a 0x21dc205896103d2 0x10d64358cc70b62) (w 0x1b2421a83851041 0x258637a8872886b 0x2a94228895908b6 0xf3c1f08ace92db)))) (q (q (q (w 0x14fc2a0896d089a 0x1b8c0478a290036 0x2c00384e5116e 0x3c1245bccc70816) (w 0x25b6433882104ee 0x1ec04781e9135e 0x2be40eb497f870a 0xe4c34c8271061e)) (q (w 0x1504789853f1b0e 0x1d9400381bb0dea 0x5e4258887303d2 0x294425888050dce) (w 0x331c46a845508b6 0x22dc4378c49070a 0x1b244bf840b086a 0x9c46c341d78d8a))) (q (q (w 0x75c6ee443595f2 0x10d60bc843510ce 0x10d434ccddb0f65 0x21fc7a087f4886b) (w 0x3772373c1770f66 0x23c43388b782f2 0xa7a4bfc6e703ae 0xcac35e49859572)) (q (w 0x1b9c0eb8b2e932b 0x1b9c6ee49a382f2 0x1b9e0eb886702f2 0x269620580070dc5) (w 0x33144d5c27f10e5 0x102c4d284b10a7e 0x85414d49b78746 0x26dc4ed81cf1eae))))))))) (q (q (q (q (q (q (q (q (w 0x242c6468b8511ee 0x1b142d889a30dce 0x331c205843512fe 0xe044d5443583ae) (w 0x73c4d284b11cca 0x20145ed801b15fe 0x331c205808f11ee 0x13fa373c43503ae)) (q (w 0xffa485c8050772 0x331c003890b0036 0x26bc4428f0487ff 0x26940f4807b010e) (w 0xffe43386c507fe 0x2fb422889390b8d 0x21c13d490b8776 0x2424443427b80f6))) (q (q (w 0x27fc40781910e92 0x221e22d8867110a 0x221c0c981cb182d 0xe942e284f50d6a) (w 0x6bc13d845908aa 0x131c4d68aff09b6 0x20145ed849f0036 0x7a43c889af1216)) (q (w 0x16c411a8879106a 0x102c005886f0d8a 0xffc4338151198e 0xfdc0eb84350dce) (w 0x75c21a86e707fe 0x17465641d78d92 0x23c2058a81000e 0xfac3d043ff83ae)))) (q (q (q (w 0x137c54282e9061e 0x5e41b9854109ba 0x12c40d688050a7e 0x294414786551b76) (w 0x115422d88f7070a 0x8ec663800b0596 0x75c1ff8cad042a 0x23c003840b1502)) (q (w 0x1a642b0428f84e2 0x102c47b8bdb0597 0x75c11d808f04e2 0x11cc53f892a86e7) (w 0x12c44a2838101a2 0x1d943e983730a7e 0x23dc14781e90d02 0x331c362845508b6))) (q (q (w 0xffc0eb8a810476 0x346138808f0816 0x2a0c0ae84b10a7d 0x102c047845511ee) (w 0x5dc37a879c851f 0x201429f80b50a82 0x116c47b84b113fe 0x2a240f6805308aa)) (q (w 0x1d940ec81a903d6 0x367c6c78a0f03d2 0x1c65682151956 0x331c362828f01a2) (w 0x102c540823b07fe 0x3af20f6c1d7011e 0x1d946c38393050a 0x2e4239836103d2))))) (q (q (q (q (w 0x25146dd81e90eca 0x6a45078a8903da 0x6bc0ec8d8f03d6 0x85414780d11b3e) (w 0xffc66386c5195a 0x115465583a5000e 0x23c2058a810476 0x1bcc41240b983ae)) (q (w 0x34644b88951112 0x9c40ab81510595 0x23dc61041d995f2 0x14fa0f5c08f0816) (w 0x2c4ff849d0052 0x102c047802988aa 0x283a0f6c1d90172 0x21f2142cd9f1b1e))) (q (q (w 0x223444e82ab1486 0x21bc3c987e909ea 0xc3c09a8838851f 0x6c525828f12a2) (w 0x1e440280f5093e 0xa1413886550a3e 0x75c65583a5035a 0x1b1466385b10d92)) (q (w 0x11dc01e845514a2 0x1c47b80b90dc6 0x102c0ec838511aa 0xa2c358401b811e) (w 0x914031401b8036 0x29a454e4079842a 0xa16047807900c6 0xb840b587f50ac1)))) (q (q (q (w 0x47c3e886b9161a 0x251405980b10d36 0x38942f88b19053e 0xa14029825f0b92) (w 0x1154005827100f2 0x2e436480070dc6 0x102c66385b103ae 0x6c04781d90d8a)) (q (w 0x3d4476d87b2850b 0x2124491428f82ee 0x2f6c07a81cb081e 0x2bc09940f590de) (w 0x47c0cc80f3026a 0x3d40bc892d061e 0x23dc5c28945051e 0x363c3648455074a))) (q (q (w 0x2b4c0e38cab03ae 0x2e4371800b1b3e 0xa141358053000e 0x14e047840b03b2) (w 0x5dc4d686b511c1 0x7b454181eb0a7e 0xa146cf8d8f00a6 0x2e40ec8cc70036)) (q (w 0x2c0478cab11ee 0x22da00dc1d70816 0x157c364859b02ee 0x6c20588d510ce) (w 0x2be3fc884e80a7 0x14e20580531b45 0x14c272840b0051 0xe0433b892a8053)))))) (q (q (q (q (q (w 0x27fc36480d106f6 0x26bc47b845508b6 0x2a0466381e90eca 0x75c205802910de) (w 0x221436280531b76 0x2582014c01b10ce 0x116c0298dbb0a82 0xed205cc40b08aa)) (q (w 0x12c44d28a4b02f2 0x1b2466380b90a7e 0x36ec014845514a2 0x14c00d81d70816) (w 0x216c64988a08053 0x1ecc37a40b98e6e 0x116c34088010172 0x20142a08a8308aa))) (q (q (w 0xe1420586c90a7e 0x14d405cc6c50052 0x103c0e587b281a3 0x136c258886f09f6) (w 0x116422a83a5128a 0x102c41a879101a2 0x2e424f802903ae 0x306c2e9812c81a3)) (q (w 0x1bd44a488611e26 0x1a043e985b110ce 0x13ec20781cb10e6 0x12c43c8886f134a) (w 0x116c4a2883509b6 0x102c22c8455074a 0x6c014838503ae 0x14d405c849f0d8a)))) (q (q (q (w 0x23dc02980b901a2 0x2562014ccc70816 0x14e01480070016 0x22140f489af16c5) (w 0x3460bb81b28173 0xa4043887f00a6 0x120c52380b880a7 0x219c0eb8007089a)) (q (w 0xa4043807b0036 0x331c36285b10d92 0x2b3c47240b98b32 0x18f40f483e10eca) (w 0x21c00d88670d8a 0x2e44ce8a830ac6 0x1fdc06c40b98052 0x36663187c50ace))) (q (q (w 0x36207ac0871109 0x197432f86210ba6 0x2d8c13880f514a2 0x16c45ff81e9135e) (w 0x1c25886c50d92 0x1ec00d886703ae 0x21aa06cccc70052 0x113432e8621044e)) (q (w 0x2d8c13880f509fe 0x7a463189af0f8a 0x36436486c507ee 0x6c43381d7198e) (w 0x3d8206cc02900f6 0x240443e412d889a 0x188429f8541150a 0x9c409684510c9e))))) (q (q (q (q (w 0x2d8c07a840b000e 0x331c0f489af00f6 0xa436286c901b2 0x6660eb801b10ce) (w 0x1a144a488af0cd5 0x127c4d686b510fa 0x14c005864f0332 0x116c2b387e50172)) (q (w 0x9c407a812d08a2 0x331c0f489af16c6 0x219c03d81d710de 0x36436286c90036) (w 0x14e20580070052 0x19642e9827703bd 0x2d8c13880f500a6 0x7a42b389af0fee))) (q (q (w 0x21c03d801b10ce 0x331c36486c50052 0x174c211405383ae 0x26bc13d81af0b92) (w 0x3d6043886703d2 0x28e443e850f0d55 0x174c34087f110e6 0x3d40ea831b0b92)) (q (w 0x1b2466385b100a6 0xa400d80070d8a 0x75c06c886f0172 0x21cc2ac884e8053) (w 0x21ac1a48cc680a7 0x75c362886910ee 0x55c09d801b10ce 0xa84070401b8052)))) (q (q (q (w 0x2e65d489e48053 0x3662d6867f16c9 0x3d613b807d04b1 0x1b7a096c1cf1595) (w 0x1eda0cccd6d1266 0x20520d9c1cf011a 0x13c44a141d59cea 0x23043c1896a83af)) (q (w 0x1d6c43e8e751b96 0xc8c37441d98d02 0x1ce46c38c6f06d2 0x21ba0efc6810eb6) (w 0x2243db41eb96c2 0x8c36381c883db 0x28c418540239b62 0x1c6928d2d04da))) (q (q (w 0x8c4a5830b039a 0x160c13641c9839a 0x12140e680231296 0x31ba011c1c9021a) (w 0xfe410541c99b96 0xd0c02483448417 0x9ae7348394844f 0x9ee6cd80ef119d)) (q (w 0x1fca142c3350271 0x355c6828f0d02ee 0x3852147c5811b76 0xa3a14fcb1f16b2) (w 0xa3e2c08dbb17d6 0x1bdc4dd838b0685 0xaac2b381e90de2 0xb8648885668597))))))) (q (q (q (q (q (q (w 0x23a21a2c0fb19a1 0x6bc3d343738b0e 0xeac7038834870b 0xfe60888dca876b) (w 0x19b21ffc3dd0735 0xb8c58f440b8b6a 0x1a9c4b4443592ee 0x29644b8885488e7)) (q (w 0x111420b86f488ef 0x105e41a878108ba 0x96a24ecb8910cd 0xa246dd44b1835e) (w 0x43c0188b0c898f 0xa3e148828e89b7 0x5b401a80ef0359 0x2140bb8af916ae))) (q (q (w 0x137e3d98dbb00ca 0x147e43e854707d5 0x1e042e98f0f088d 0x21d22acc835127a) (w 0x262c1f5455f96ba 0x160e2c688728ac3 0x6e405c80fb05ed 0xce08780328b5b)) (q (w 0x41e0028701020d 0x16d605e84310169 0x28aa2f8c81f10ed 0x1b41d181ad0782) (w 0x177405b43c180de 0x36ea31ec1770062 0x5dc31e86778b3e 0x19fe2cf87de8c7b)))) (q (q (q (w 0x19fa31ec1770c7a 0x59c019467f82ee 0xf02019c5a10ad6 0x136c09b813101e2) (w 0x43c0198dbb0062 0xce0bb863d0cfe 0x5dc019859f0f65 0x36ec247887e8067)) (q (w 0x59e01983e702ee 0x59e0b380310145 0x9ba1e0c3bd10f1 0xa721f3c26d1576) (w 0x166c2b1856b0246 0xcc00480f102ba 0x5dc242810f0262 0x3e42cd415d82ce))) (q (q (w 0x43c586813102ba 0x59c0048177090a 0x132470e815e81f3 0x240038d950a76) (w 0x6b4121843115ea 0x16d426d813703e2 0x3c42ee87b10746 0x1f7c0b3810f0262)) (q (w 0x5dc6dd80330f66 0x2bd41d1817f01f2 0x3c44a280090f62 0x59c0bb810f0262) (w 0x3e46dd87b30fbe 0xd6440f40338066 0x1b140a8887702e2 0x36ec3d9817700ca))))) (q (q (q (q (w 0x12f40a6853e81f3 0x4ac7658442821f 0x21f44d986b90ba6 0x92c23d887901f2) (w 0x3bc52b843706e2 0x21dc0e58edb02e2 0x3403286c502a2 0xcc0bb8cc7021e)) (q (w 0x43e6dd87b30fbe 0x21d42f583bf0b9d 0x1ec138826312f2 0xa3c05b80bf10ce) (w 0x34032817717d6 0x1f7c01b87b30066 0x2992095c2eb1b76 0x9c4223864d074a))) (q (q (w 0x57605b80bf00f6 0x26bc4bc855f04b5 0x31cc031415f83d2 0x19413c815f00f6) (w 0x9ea031cdbb0f66 0x7f4504834306b2 0xf7c03188670f46 0x21e4232815d07ca)) (q (w 0x1f4c3c086f70256 0x21cc487883503d2 0x19443581770556 0xdc3d98033001a) (w 0x18e4368dbb0fbe 0x21a408885350a05 0x1f7c5ed856500c6 0x544087801b16b6)))) (q (q (q (w 0x18e3d98033001a 0x42c0728c9717b5 0x1ecc3ef810f00c6 0x3bc21b40639b76) (w 0x43e03281cb02e2 0x2dc05a83df1c06 0x101c76d83a3006e 0x1f7c0bb806500b6)) (q (w 0x1f5a02dcdbb0f66 0x56a095cbdb006e 0x36cc095816f05b2 0x16c00680e5097a) (w 0x1ecc3ef803302ee 0x1ecc031898f1b76 0x18e068805b8066 0x18c3fa892510fd))) (q (q (w 0x28342b5405b80b6 0x18e1bf859b01c6 0x34643e85f110f1 0x21ac095cf691331) (w 0x1c240bc830310d2 0xe720afc05b0326 0x18a0b3c9990716 0x57c43f805b02ee)) (q (w 0x1e644c5852a82bf 0x5c669783f50ef6 0x10b42188bb30991 0x72c006417f8742) (w 0xe8c26282b901e2 0x1ecc019817702fe 0x98e3ef81111b76 0x125c525856110f9)))))) (q (q (q (q (q (w 0x98c06e84c90742 0xd840b888771b62 0x16c438886b08b6 0xcc1e683a510da) (w 0x140c24f815f07be 0x5c60af87df0222 0x21ac6d883610e1d 0x98e434805b10e2)) (q (w 0xe8c24b8633053d 0x10dc6bb427b885e 0x3c424982e300a2 0x26cc35e8a850d6a) (w 0x1ecc3ef805b02ee 0xe3c1ce428f82be 0x174c2f48879127a 0x3ec0858db1051e))) (q (q (w 0x98c43e827b08b6 0xf34435817110d2 0x57c3ef83df0066 0x5fc06e84c884f7) (w 0x36c452584970742 0x98c43e827b0a06 0xf343d987df02ee 0x16c0b883df0066)) (q (w 0x20fc43b417182be 0x16c438845b02e2 0x13fa0b8c3a510da 0x33a40b3417f8966) (w 0x141427f80fb09ae 0x98e078817f02ee 0x1f7c5d1886917d6 0x9ee6dd87b300ca)))) (q (q (q (w 0x256c3ed82710231 0x5b41ac8d9300ba 0x466340875b00a2 0x7841ae81b71465) (w 0x366c49e839110ce 0x2462147c04104e2 0xa3c05a807b1436 0x21e408c80ef024a)) (q (w 0x21c443587df02ee 0x1d6c6dd87b300ca 0x19d441a87810d02 0x21f418c82f7035e) (w 0x7a43a5886901f6 0x370208cc86d08b6 0xa3e6cd80b119a6 0x4ec29883f51231))) (q (q (w 0xa3c05a812502da 0x21b43ef8177010a 0x2166dd87b300ca 0x160c31584d307fd) (w 0x2c1c2ba8279127a 0x219c43988791316 0x4643508361010a 0x20d43cf87d30f36)) (q (w 0x21c422d84e50d02 0x1f7c5d1812110da 0x21ac019800d04f6 0x48c4dc849f0a0a) (w 0x16c0b8815f09fe 0xcc006806504c6 0x21a44358dbb0f66 0x57c3ef81711746))))) (q (q (q (q (w 0x2140858504810b 0x2160af87df02e2 0x23042c3851b15cd 0x21f413f8c830baa) (w 0x15d205ac87510f2 0x21c405a83610d46 0x1a5408b40b587ee 0x120405a8872822f)) (q (w 0x16c6dd886b090e 0x282042c15f010a 0x19da050ca7b0772 0x28429740b582ee) (w 0x4660bb859e8143 0x38044484123810a 0x234433415f861e 0x2a2c30a8d3482e3))) (q (q (w 0x18745224263811a 0x1154136826f070e 0x6bc04280b5011a 0xe94131887913ca) (w 0x1fdc046845508ae 0x21f404280b50ace 0x6ec439426390ea 0x35e06b8aa684df)) (q (w 0x21e406b85ad10d1 0x29c18786010cbe 0x3943eb8133006a 0xcc0bb89590216) (w 0x1fdc0f4874b0f66 0x21d443e80b50ace 0x2c0c39540a790ce 0x4cc434830f0372)))) (q (q (q (w 0x5dc08580e501ae 0x21a206bc8670066 0x21dc1388e0504de 0x3403287310176) (w 0x98c43380a701ae 0x5dc0f489af0e96 0x1ecc04280b50066 0x48c43a887d10d6)) (q (w 0x2bb43eb800c814f 0x48c3d980a7006e 0x21405a803302ee 0x28e04280b50146) (w 0x1b5a053cd5710cd 0x17b205ac68506c2 0x57206bca8b073e 0xb24032815f0b16))) (q (q (w 0xdc3eb8dc1001a 0x1ecc042803302ee 0x21a20aec30f1b76 0x2c045d1849f0122) (w 0x1fb470c815d079a 0x21401980d710f2 0x1e043f887d3097e 0x1a146318a3b106a)) (q (w 0x1a0440080b50c42 0x21f4051886d10ea 0x246091886b00b6 0x43a05ac10b0e55) (w 0x35e05f80b71b26 0x57628283cd07c6 0x16c071808502ee 0x12fc05a800d00ca)))))))) (q (q (q (q (q (q (w 0x24438480330146 0x25e4433415f9b76 0x2dc1388d9b00f6 0x1940778125017e) (w 0x127c4c5888084c7 0x2dc01b8b0110e2 0x98c0b6813b1b26 0x1940af811110d2)) (q (w 0x5dc6dd8875001a 0x38c38480850066 0x12fc04880b500b6 0x24407185a10146) (w 0x21402d81770146 0x21e4341882c8123 0xdc0d68ed11536 0x1cc45768877006a))) (q (q (w 0x1ecc3ef8177010e 0x32043c5411b76 0x38c5bf8087016a 0x5dc2cf87df0066) (w 0x4cc6c18b148147 0x57e08580e5166a 0x1a4623869b1b71 0x57c0068731010e)) (q (w 0xcc50a84f31d56 0x167c3ef8dbb0f66 0x21a2034c0a302ee 0x3ec088830f073a) (w 0x1f5c3ea8b090d7a 0x22ec42980371372 0x1ecc01980a300d2 0x5dc2cf87df1b76)))) (q (q (q (w 0x141c6cc86bc80d3 0x444434839d061e 0x21e0198b0901f6 0x2cd42818c97102d) (w 0x1ecc043810b01ca 0x3b52043c7df1b76 0x2cd428183a301ba 0x33b2051c10b01ca)) (q (w 0x140c2828b4b074a 0x144173843682bf 0x57c09481250d72 0x21dc2d285670fee) (w 0x1943988aed0176 0x2854051800d12b2 0x36ec3d98033010e 0x21ac03487df10ea))) (q (q (w 0x21404881770b3e 0x2ac1d1408780b6 0x5d448e824701e2 0xdc21b810f035a) (w 0x19457680bb006a 0x1f7c0bb800d12b2 0x2ea055cdbb0f66 0x1440e584371b26)) (q (w 0x98c434410f80ca 0x43c0ae81770222 0x2d400680ab00ca 0xcc034808716fe) (w 0x21ac6dd87b300b6 0x2142cf87df10ea 0x35a034c09102ee 0x17045c9408780ca))))) (q (q (q (q (w 0xce40c388770c3e 0x8fc05d80971362 0x5ac16f81ad086e 0xd424f80dd01be) (w 0x1f5c28185050266 0x1a4042803302ee 0x21c4072810b0016 0xfdc071886d00b6)) (q (w 0xe8c0378433084e 0x15040348b3500b6 0x42c0bb8c970146 0x2f843eb409181ca) (w 0x2446dd81f50a0a 0x246085803302ee 0x1c24502852f0b41 0x16c0bb80910f66))) (q (q (w 0x2f7a048c069010a 0x8dc34682790506 0x15d46a1893d124e 0x2fec43482ab189e) (w 0xd842a08a850ba6 0x21f450188790fb2 0x21ac1b0887307d6 0x244006804110e2)) (q (w 0xfdc07185410066 0x28e091806900b6 0x219a055c3311e89 0x3c426440b59b36) (w 0xd6407d81750a06 0x35e0bb899902ce 0x132404381250a05 0x35c09d81cb01e2)))) (q (q (q (w 0x16c0bb80ab10d2 0x34032886b010a 0x36ec3d980330122 0x2ae03481230146) (w 0x26ec0a18017020d 0xaac18c80d712ca 0x21ac09084e510d2 0x24400680650082)) (q (w 0x28c6dd87b30066 0x16c43881e90e96 0xb7c08740d78246 0x1324078813300a2) (w 0x16c0bb81110a06 0x346dd87b3010a 0x28c01980910246 0x2ac06b887c81bf))) (q (q (w 0x138c0bf40ab81be 0x37e148886681af 0x10e43108637147a 0xb7c09980d70746) (w 0x21dc0d683f505ce 0x36c401a80370486 0x364c1ac80b70176 0x5b402a80510276)) (q (w 0x21c4435808502ee 0x1a41fb886d00b6 0xcc048800d00ca 0x28c0918dbb0f66) (w 0x49404340518156 0x3402d808502ee 0x28c6dd80330122 0x15609187b300a2)))))) (q (q (q (q (q (w 0xd405f81f1026d 0x92c6d480ba810f 0xe8c04381ad086e 0x5dc02a8505077e) (w 0x340328069010a 0x28c6dd80330122 0x1ecc02880f101de 0x91c76c40558246)) (q (w 0xd401b81ad0746 0x36546c980b70176 0x14407780f100aa 0x36ec00680650146) (w 0xcc0bb81230f66 0x12fc048808500b6 0x5aa02ace1d00a3 0x140a02dc0ef06da))) (q (q (w 0x343436481110992 0x53c10c816b01e2 0x1b41b78cb9001a 0x14401981770356) (w 0x1546dd87b30fbe 0x2160888c1080d3 0x5dc028805b1a1a 0x28e14a8bb08123)) (q (w 0x21f2055c81f1a99 0x21e402a80ab1566 0x6b43ef80350146 0x5dc3d98dbb00d2) (w 0x1541d0869f00a2 0x1a7c07889ce8147 0x2ae3d987df150e 0xa142a083eb10f9)))) (q (q (q (w 0x1f7c01a8177139e 0x98c43a40bf9b76 0x21a41ef83bf010e 0x21405f80f10746) (w 0x6b404883590146 0x36ec02a800b00d2 0x1f7c3d9814f00b6 0x23fa043c17700a2)) (q (w 0xfac4388a050a8e 0x154350868501f2 0x17e435d40d790f2 0x1fc406b887d066a) (w 0xe8c04380390d02 0x2ac05f80f102d2 0x2441ac80850146 0x6b400580551b76))) (q (q (w 0x1f7c3d9814f00b6 0xe6034817700a2 0xa5422d8af310f1 0x282443b80b704e2) (w 0xd401c822300b2 0x5dc0a7805b035a 0x36ec3d987df00a2 0xd4098403980d2)) (q (w 0x42c072805b035a 0x5dc01c800d0296 0x1ecc3ef80510066 0x12d201cc0691b76) (w 0xd41d181ad057a 0x52c08580e5192e 0x194037800d0fae 0x1ecc6dd80690072))))) (q (q (w 0x14401981770fbe 0xd620486ac8067 0x5dc25f8191132d 0x1d1a02ac0330073) (w 0x166c421887f0ef2 0xcc0bb84bf0b3e 0x1b24031405580aa 0x1440bb859f00aa)) (w 0x338066 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252030384833749003),(1,102816082436129),(2,220453289410566),(13,14698537099),(14,1121523315909451977),(15,136903090692231),(16,1941675),(17,1058469619772547207),(19,55315034689386229911437448),(20,7748326147773932134451),(23,963884132261617799),(25,1761313),(26,940948080690393990574039859256),(28,15101190177),(29,8523413676186657964167),(38,522480784801194034),(39,34156102444244242884984849),(41,123155771949088),(45,56523960509000859153277068),(48,1657439569421631536),(51,1121499123834839191),(53,1008920128266493985),(56,96722773211589328304013344),(57,9150670554527931367533),(58,63173310847859545213141137),(59,1859771),(60,61057284826165919385501835),(65,2877773149089082458118),(74,113259563843727),(80,123709890945231),(82,72544219934816898037104779),(83,80274080784430),(84,544997684231667760),(86,121509928083591),(87,1441237650249211936),(90,98967925956654),(92,108206793631067478386597926),(104,1117024664687632444),(108,70730536237639808068935794),(111,132503030603822),(113,995415378846400626),(122,1360130521329647633),(123,465519862336850895076083253388),(138,7932937721842857205875),(139,9187514493733734596722),(140,15101198369),(141,117659959230615),(142,12618009843415447429145),(149,8043483040905179914295),(150,9187564043223428407471),(151,136905372401833),(160,114860719424477891580616733),(163,2139948428184489377798),(173,66497783078335928956305556),(177,155582103371782),(178,7932924208295196278922),(184,113809185431598),(188,1523773),(189,1441184320109912089),(190,53332219764761),(192,968375087236817043),(194,8855274856800871374880),(195,481935743771099215),(196,4132543599405718667321),(200,123708950945945),(201,15100780689),(204,517972787999858726),(208,2312459644814519774913872125100079),(209,9187564043225106022514),(210,222104838832168),(211,8486344547104082747565),(217,8892371088853662294161),(218,13208413748962376736809),(221,1035928528602734689),(224,747804643539490373091471999016),(225,100616656707630),(226,47834259308566),(228,136349642784800),(234,74959009171303100767199288),(235,1441283834637320248),(236,9150670542429544439867),(237,842272645986779169),(239,213313376354336),(241,1072090530620873365907048841248),(244,432),(245,103371644061227081167429654),(246,1085463728604979335),(247,74962256293718162583183475),(249,8597025012095827361942),(251,9150666051479267647654),(252,128102769434758),(253,8892371075658583056529),(255,117276946601783268303298598),(260,34759827421229969580310534),(261,13355924648407215857675),(262,1193230080741448620356065272052773300587347978),(263,777516413555760094553181634604),(267,614091105900306089425457766568),(269,127005875298350),(271,129205167022126),(274,72844680538322124993282214),(275,1414163272303001611),(276,108203325485551235583762470),(277,7464223873909382567510261274902572),(278,8634008573885799587975),(280,6368961373794408245402899765927982),(282,8523413677836462268531),(284,1117024664418910255),(285,8486434621845811880075),(288,63779392733266),(292,1040455770481967273),(294,8744693534779314937998),(295,8486470643495065673878),(299,6125540257300004097690147737665578),(300,1360113478899417102),(301,1360113478899384334),(302,1360112928808026126),(307,56826191963904516446953612),(309,34758831188952051725107226),(311,1035951071879544953),(319,1117024664419754081),(323,33851841631294956146851856),(326,97318121644078),(331,75263786691258582496936080),(332,8892172917275381571719),(333,1121496924073296038),(335,9187564043225441599641),(337,1414162722278776874),(345,36272091640008663909163026),(346,131948576833616),(348,118211795673235),(349,100617462112370),(352,75264524655623512339390578),(353,100617327632498),(354,1121528813870080169),(355,819754100241612915),(356,837768498751094899),(357,4243016879570600337430),(359,4427732050177400733728),(362,15089945617879466836000),(368,377),(370,11806997150253546168352),(374,481917599413043247),(375,1378133375638200343),(376,1040432681274720431),(377,1396146674501828646),(378,767611684168065468537604784168),(379,1396146674501730326),(380,1396146124410372118),(382,12322933991431280402446),(397,75264524655623515695136942),(400,123157853102113),(403,118479157797546218477649944),(411,1121523862779265176),(413,508960090381312032),(416,102816082526241),(418,103368729011731642826022991),(419,1585381974309830688),(420,4243233054552609906714),(434,7261682063565781206096727329161263),(441,34760196392147388622708762),(442,4746653366473757432139193024839814),(444,36271944034517133012926512),(445,66524144861216),(446,4169401056007138213937),(448,9187559539075991535731),(449,463901001343385614),(450,752164366870962246),(451,114363102224523),(457,175925887434784),(458,175925887369248),(459,175925618933792),(460,1053968764427460658),(461,36271058496239748084465688),(467,297137346941367964621597106216),(468,62126165450784),(470,108203104088588605979025455),(472,72845861093901949281116299),(474,463918595677175822),(475,12766200854575686836250),(478,13873068562588726337592),(480,13873068568094002012216),(482,131953543487632),(484,1040455773166362759),(488,1121499123834781831),(490,113652235457531251960594505),(493,481935193746874447),(499,833264898855452814),(500,9150666051479267565703),(501,66528171753532),(503,471006293541859169428238257925715126272006),(505,522468138336845856),(507,15503909071),(508,1117010917370028089),(510,32039633624114613744893962),(517,111829918476949987696984103),(518,981848498025357409),(519,117659959230487),(522,1630361895557537869),(523,436892599731879950),(525,136903225057464),(527,6863013050369298194547),(529,1080992568462934120),(530,66196068168295132548989075),(532,596757828733772546724802691217),(538,136905372786869),(539,103916332548273),(546,1504246261309063182),(547,1504246261309030414),(548,34760565381073707878440974),(549,75264524642109967161540760),(551,96768164479022),(559,1837530776011939919),(561,4464621020979418177569),(569,1040432131384664214),(570,32038784983802034270830602),(571,36574249064727902658232346),(574,123705595461665),(575,1121528814205788361),(580,9187564039926772801720),(581,1085497266527494176),(588,1008923428546789520),(589,594279228978066643760893263987),(590,1058441029919817774),(592,1067450424640364576),(596,11437819058456290058278),(599,846853145309220565352855535686),(600,1360178899908419598),(602,64987621918987124745617555),(604,117112149532786),(605,10201538617),(608,120410684416114),(609,981902380739747955),(611,1008903635055517729),(613,70730204160225929742893102),(614,28110587807869520008265734),(615,34156102444244794721402912),(618,131954080088096),(623,554663635013971306208237281313),(627,194067762184224),(629,118211393020039),(630,96768433111086),(632,16107307057),(633,9187559539076595515507),(634,1540279456911474758),(635,1540279456911474710),(636,1540279456911376406),(637,1540278906820018198),(638,8855446081556366622752),(640,1035946125889773774),(643,9187460449436949430387),(650,846825948315481241548315213846),(652,1837521980254421017),(654,8892371099300633370793),(655,1116955936016785468),(657,1053921485226065969),(659,299616249518986732075791900727),(661,1558296054712647754),(662,1558296054712647706),(663,15101305032),(664,1558295504352788506),(665,3959816224),(673,1657456613932204111),(674,6369444173129812637842476311650351),(676,1751943688910684175),(678,63779258458189),(681,1837521980522823709),(683,224858248552505),(684,69821590910728050070388750),(691,420),(692,9187564043225575850098),(693,123709890822301),(694,6863017558367844589683),(695,6936818046012461760659),(696,1040432131183132718),(697,8486322022506594091054),(698,63778184716348),(699,12618090910408166268998),(700,15053047625036465766440),(701,1022601344229814078840305811543),(702,61964384938171274156474513),(703,34760565381070958293868591),(706,7896138809287613046923),(710,1585320401323098192),(711,15054128484548048707616),(712,1585320401323032608),(713,1585320401054597152),(714,136351656140832),(715,132506252452040),(724,4206335084795594637352),(725,129208120270962),(727,15436898419),(728,15705333875),(737,176479401771068),(741,75264635128894884081246356),(742,1445719259778662482),(749,32989040082969),(750,14429577351),(753,34758794281953104350126102),(754,53332421509152),(762,4462657536921223530864991035064458),(763,3221487645),(765,111834272426527463511351346),(766,111834272426527470155358258),(769,9150666051479267508390),(771,569517102945257196904988704902),(776,58830449360938),(777,69521278376647797054750835),(779,508963937799495697),(780,15235113075),(791,33853944816841031007174696),(796,75264524664630714949877933),(800,53332488683552),(801,136905372598441),(802,4464621025927824343072),(804,53332421525578),(809,175925618802717),(813,14020966784795389943840),(817,950359589014364275),(818,118211795402866),(819,1085497268072366281),(820,114860719424482289627127837),(823,66528171720760),(825,16443531378),(826,30790016974870),(828,1441237646625407008),(829,1121514517198987417),(830,132505983885488),(832,413),(835,132506252435616),(839,12415533088),(841,1121496924475826326),(842,136905641074802),(843,136905640812658),(844,13892812833),(846,136355885252723),(847,134704402956403),(856,932341891634405515),(857,8634058125027579355278),(863,4746653365566915461945483857084550),(864,59485386977857125768472550465236992038),(865,1842038771739328544),(869,128657491705971),(870,4243233075995502854223),(878,1053962173397303378),(879,424),(880,213856219643910),(881,8486466158039661658246),(882,216055242899462),(884,213308745809960),(885,222652312666118),(886,224853617901608),(887,11142315338119445266446),(888,3449143),(890,53332488618016),(891,3547451),(892,508965588275159088),(893,517972787932512298),(894,8523238035801190350995),(895,66528238829624),(897,3318039),(898,3186971),(899,11585037196439035723823),(900,10469916705),(901,3318043),(902,4243215057748501389391),(906,158882920235048),(907,3350817),(908,216057524879400),(909,824254950284402785),(910,1711543786435682336),(911,72845455409661261185933454),(912,1121514516997619865),(913,162181455118376),(916,3186987),(919,1085495068646301872),(922,1855546824661360700),(924,175929981050912),(925,4464630028177397710880),(926,3186995),(927,13355929156955920621615),(928,3350835),(929,3383607),(930,1040428282355720238),(931,123709890822259),(932,10201727009),(933,3547447),(934,8523233532751855820915),(935,3383611),(936,3416379),(937,113809252540462),(938,75264524642109966758838415),(939,842258351462817825),(940,109411956121219791879364655),(946,3547457),(947,56826829549478661405584010258208637000),(948,53332219920413),(949,218258695880776),(950,481935193277063182),(951,7707543455745294179808203487191087),(952,224306009833544),(953,109412029935226482185691215),(954,7261360160768925175141195976376392),(955,1040432681274490926),(956,123708548259985),(958,3579078226248215167008),(959,3481935),(960,3514703),(961,132505110650929),(962,186372858675272),(963,64685206127272410331078795),(964,3383639),(965,8080516174183870578843),(966,284755528881373903497283764246),(967,55616380669045303061651592),(968,3514711),(970,9187564032779745624237),(971,1630365194696540234),(972,3416411),(973,3514715),(978,13577312604388663763017),(979,517972787932479526),(981,6125438744705404038538038238920710),(982,72845455256526777952116872),(985,15033663521),(986,1121523315976298665),(988,118209782145048),(989,1085494517279613073),(991,75264524642109967967109296),(992,508965587066945553),(993,4464621031973259182112),(994,3416427),(995,1103481976277581939),(996,3481963),(998,517967839459205205),(999,33853944816845430664527916),(1004,131955220553809),(1005,1441214007192518703),(1006,5030616993865876554747850454548614),(1007,15033630753),(1008,1117021357562339383),(1009,1044962120432017454),(1010,3449203),(1011,11807033199947459985440),(1013,70729798237272468278558766),(1015,3948067152569081397327),(1018,10470228001),(1019,3449191),(1021,995415378779332723),(1022,74962293200719307437859016),(1023,136904767307808),(1025,126457662332999),(1028,1121523313090437255),(1029,1040428282691068039),(1031,26391433527334),(1032,3383667),(1033,1121528813869998255),(1034,544997684231733304),(1036,6125540256393235927987932551790632),(1037,9187564032777866510481),(1038,544998783004925981),(1039,544998784414605372),(1041,11142617126028152455182),(1044,8892366595152122929266),(1049,1085494518890553551),(1050,428),(1052,136351656902713),(1058,1085495067438080145),(1059,8486488680436583743688),(1061,1121523314097250473),(1062,856683826994317094600625569815),(1064,1116992773615460380),(1066,1441218405239021600),(1067,96768432914478),(1070,126454307012669),(1071,1053928081825964123),(1073,1085468127255675049),(1074,36573585112554983955726376),(1085,8523224525002308198514),(1087,10470162465),(1089,128657490829387),(1090,131951059410991),(1093,102264245444640),(1108,1121528812326428718),(1109,75264524642109967228846195),(1110,486447589735653418),(1112,517976086736068650),(1114,69521278376647796853375091),(1115,131953877966880),(1118,53332220182560),(1119,67704310532953211643822112),(1120,66527433523256),(1121,123151208546336),(1122,53332219789341),(1127,56825306493165181198278796),(1128,10994750418568285085706),(1129,579425459257975626493840007265),(1130,1085491219147604110),(1131,508960090113040416),(1132,6368825186185023938097789209231366),(1133,131951059468320),(1134,1657386792527863825),(1136,1117024661198209056),(1137,522468138068213789),(1140,517964540790104090),(1142,123708481151121),(1143,11806956639300933353504),(1144,4464630029828141572125),(1145,7708226869975078991171395145662512),(1146,100949475365906288218857546),(1148,544988887400505424),(1149,72846488431799449416040480),(1150,63145794518835847095676071233095958580),(1153,1504253408134668358),(1154,75264524642039040540368928),(1155,8671005660219421368459),(1158,1085491215993086097),(1159,3383355),(1160,3449209),(1161,3088705),(1162,1445722008624889912),(1163,463919145969901590),(1164,933994),(1165,71032952232058840738758770),(1167,1085491215724650529),(1168,63779258589244),(1169,48384350666774),(1170,123709756219537),(1171,3959832618),(1172,63779392602162),(1174,4026990624),(1175,131951059804241),(1176,4169450593402606714912),(1177,3481959),(1178,79724190720046),(1179,32989308665882),(1181,11437373171306787553299),(1182,62129386946608),(1183,3473467),(1184,544998783407841367),(1185,175934343151664),(1186,116562259992721),(1187,481918149437308975),(1188,544988887064903712),(1190,11142297321521979711530),(1191,8634058125027579117706),(1193,124528251687765581783891993),(1194,517973337956999210),(1195,62126366777376),(1196,8265073670418691309601),(1197,4026990640),(1198,11142887295272188502030),(1199,11142671185715952746510),(1201,34456378341592113233592338),(1202,1396182408629731366),(1203,126455515504777),(1204,1040432681274695830),(1205,175925820325936),(1206,11142887365099633377294),(1207,53332421574688),(1209,569514684466392648589430013998),(1210,1044962122311065775),(1211,136905372786872),(1212,463901001410535438),(1213,132506252337312),(1214,32989308600346),(1216,3514721),(1217,1040455772025577518),(1218,594267440659900176538755268723),(1219,544997681010171936),(1220,9150666053128802877545),(1221,15034171485),(1222,62126433886240),(1224,102814874558598),(1225,3383643),(1226,136904768413877),(1228,517946946456313882),(1229,7626485627525553365355790273511464),(1231,1040449725382910154),(1232,3481903),(1235,4243016880121228558358),(1236,3449175),(1237,1117024664420090039),(1239,3547439),(1240,1040432131183337622),(1241,136904768651379),(1242,3416445),(1244,981902930495455347),(1246,1008926175512887328),(1249,842269349062525062),(1250,120410953146515),(1251,986402131471908998),(1252,126034796857422979273547858),(1253,136901614297260),(1254,34760011924705551143452694),(1256,12550070355),(1257,36574249231379233027620896),(1258,1441184320109936669),(1259,30789479956497),(1261,1040432130981970062),(1262,481935193209544730),(1263,128653330300989),(1264,4888640139939974774716667598012592),(1265,8486515705333017067720),(1266,13208413754460270542886),(1267,128650578813027),(1268,8634071641874916556986),(1269,1657386792460615727),(1271,842269899086766219),(1272,932347939015483531),(1274,1121528813870293106),(1275,842274297670213779),(1276,3481969),(1277,123159933321309),(1278,8855495627750747005067),(1281,1121528813870358643),(1283,9187564045425672847533),(1285,136903225057395),(1286,981902930294153331),(1287,1085496168627437740),(1288,123709756670152),(1289,8855419042363597398048),(1290,981902930159935603),(1291,132505044328562),(1295,113809252556943),(1299,118210788909194),(1300,569508639874179046496250413171),(1302,8597218666330316988586),(1303,98967926169768),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,16643956851),(1309,3416435),(1311,891425033308082321392344514600),(1312,6863013045421294633075),(1313,1666398390298755122),(1315,8523413684433464967302),(1316,8633913992245169733770),(1318,93469629595694),(1319,16108044397),(1320,132505379938511),(1322,13208332681418425950255),(1326,886401642377635721902182555727),(1328,6789122481387425939603),(1329,1040432123062132782),(1331,103915594293390),(1332,96218677321870),(1335,569508639874179046496250486899),(1336,1085481323139809415),(1338,571992983282041853086264336499),(1339,132506252443855),(1340,1711429987989159996),(1342,8302003220902260686987),(1346,136904768725107),(1348,75264487744095128156168307),(1350,75264487744095128089059443),(1351,1630427866859126826),(1353,968374537346556018),(1355,569508639911113083534869594227),(1356,12986944727088460570656),(1357,1121530463741853896),(1359,8855486620552029077654),(1364,8523364149785433104498),(1365,132506252378321),(1366,1040455773166624934),(1367,15101173920),(1368,6973707030560253460595),(1369,16712106153),(1370,118209782145162),(1371,100617461899411),(1376,1085468127255666827),(1378,1080987619922919581),(1380,7505387856700126030729720984199195),(1382,1121528813870252208),(1383,1085496168627806416),(1384,117657945956491),(1387,1040449725517127830),(1388,1121528813870252205),(1389,114363102093451),(1390,29319845736440270149648410),(1391,1085494518957400233),(1392,12987052816778052313120),(1393,1035925232752582790),(1395,544997683493404731),(1396,824251651682672790),(1397,100616656593031),(1400,916150591327488634579128811570),(1401,62129588273200),(1403,114363102478471),(1406,6863017558368448749683),(1407,7785363769252576936051),(1408,1035946125889749192),(1409,11437499272096421175334),(1410,8486466158589753508040),(1411,13577312604388260962351),(1412,569518312461471699435135221875),(1414,815239503753166984),(1416,134704335847539),(1417,932341341542989970),(1418,1121498023584923801),(1421,8560329705974331457736),(1422,1040455772629491847),(1423,136905574195431),(1424,8486439136440018600103),(1425,70729023460508926341382190),(1426,1121499123901980838),(1427,104580717454789895864901658),(1428,123708481183889),(1429,581901641567992283501677453446),(1431,131951059501088),(1435,12765664862997775466522),(1436,132503030800430),(1438,8486488679886492393677),(1439,109412029908202684592807978),(1440,8892389088408227872910),(1441,8634058125577939419334),(1444,27448025128),(1445,1103501769634365555),(1446,70730646913613844503167147),(1447,96768432128039),(1448,936862535234707471),(1449,136901480063090),(1450,9187577553474702426318),(1455,118209782112370),(1459,12765664863547799822362),(1462,1103484175300837491),(1466,8892371076209278574706),(1468,12322934001327489499150),(1470,1666466560019808338),(1472,33853797224871843798065199),(1473,931003755957106702728525938744),(1474,1013423729169260689),(1475,75264524642109967228846280),(1476,1058442131310518414),(1479,132503232192657),(1480,9187523502032567820403),(1482,14020070494803673833564),(1484,1085497266461343889),(1491,9150593986729276547159),(1493,132506251952285),(1494,198465338834984),(1495,1585320401255989280),(1498,127008761258150),(1499,66497856869814173953056908),(1500,136904768463029),(1502,118207768879242),(1503,63475173277808086433841299),(1504,1441218408795824169),(1506,75264524655623515695079595),(1508,12987016787981905428497),(1509,1040445325121503367),(1512,1085496168560730313),(1513,1657386792460754961),(1514,1666466566462398514),(1517,121510733349021),(1518,136904768422005),(1521,828762947018899495),(1523,132506251927705),(1524,136905574121529),(1525,132505379938449),(1526,1121523315976560841),(1527,1585320400987529296),(1530,136905372541043),(1531,136901614207129),(1532,175925820325920),(1534,175925820260384),(1537,17531343052985563827470346),(1548,842273747646120104),(1550,136905573720217),(1551,53199119357155448965939336),(1553,9187564044322335940742),(1554,1666395090622799925),(1555,995409880751382726),(1558,6752319075129433923726),(1560,1711434386572542012),(1563,1837521980254511180),(1564,114363101986891),(1565,1612416773058781282),(1568,1085496168627699915),(1569,1058460275534569670),(1570,481918149437284378),(1571,9187564044874642219212),(1575,7248511035),(1579,31131758528153741401669642),(1583,8486515702034012422344),(1585,416),(1586,136904701190297),(1587,136351656050720),(1590,12618090910408166268950),(1591,3758489632),(1592,132503030833198),(1595,111829881547431942942285874),(1596,13651113095330943262802),(1598,4464639049123836264488),(1600,8486322025807008301102),(1601,16644489273),(1605,1085494515534741673),(1606,824254950418817166),(1608,579421832554398342737652990090),(1610,1819518574713471015),(1612,103916399558813),(1615,213308745850927),(1616,123709018407069),(1617,1441184319908610073),(1618,222104838873135),(1619,1058459725644292241),(1620,1085462629361762350),(1621,932356186829086859),(1623,1121523314164433063),(1625,12214804537),(1631,10403111055),(1632,8633913987295756763182),(1635,1794162),(1636,13577884581332616077360),(1638,1657456619972001840),(1639,164380478373928),(1640,103367400792108542871592982),(1642,4543799557155107736773363735101585),(1644,16711614581),(1646,127008760782983),(1647,1693419988063158328),(1648,1441184319505956881),(1649,1085496166949920910),(1650,1121528813870399654),(1655,1049465171377447046),(1656,71333560143779537324466315),(1657,9187491972986416201912),(1659,13651113095330943262770),(1660,12987052816778924843040),(1661,113259361722383),(1662,3506223),(1663,14630527069),(1665,576949579437753854169768378502),(1668,164378196393990),(1669,17531121683048928624328710),(1670,56826413423925238221193362),(1672,1121528812326477993),(1673,131957099659312),(1674,824256599686324359),(1676,8523413693231168536710),(1679,127008760193063),(1683,121510666248348),(1685,1085495068646342832),(1688,8855491099951259574315),(1691,968374537145409671),(1693,8486470650642897944723),(1694,123708950913169),(1695,1360149213027319846),(1696,614091105900292572028834799814),(1697,62129588371516),(1698,56826413423925238221193367),(1699,8634112154473641828406),(1700,842269348727054478),(1701,1013429776415981724),(1705,108208011521560239842902054),(1708,127558852501670),(1712,132503232192687),(1715,13651707627107141738546),(1718,13208386729564038815782),(1721,981868287690743863),(1722,179773641162792),(1723,1121528814205984944),(1725,132506252443860),(1728,11585046203638290464813),(1730,1103505618394939548),(1731,4026925088),(1733,1008908581313396769),(1734,129204227498030),(1736,1080981022584717456),(1740,1049465171444646094),(1741,98967926202513),(1742,224306882388040),(1743,96768768655499),(1744,13873068562588793446456),(1747,117655865139289),(1749,1441218405171912736),(1751,1085491219280551951),(1752,1925234),(1754,8634058125027780444298),(1755,1121528814071316649),(1757,15033565217),(1758,12618036865563303231567),(1759,1121531011081502901),(1761,111834013960417611940257874),(1762,8744810635517526139046),(1763,933978),(1764,8855274878243026100282),(1765,16644243513),(1766,1058457524674879630),(1769,8523413690482456576143),(1771,1117010917370249273),(1776,1925210),(1777,1657386792527716369),(1778,1657386792527724591),(1781,12618554794363924963398),(1782,1053967119656853683),(1787,1612345298024603689),(1789,8634112156672665083962),(1792,968375087236792473),(1798,126451555590243),(1799,18438258805648117498970122),(1800,6863017558368784269427),(1803,13892714529),(1806,1532018),(1813,940945655496914586780666634288),(1817,1040445877024596103),(1818,1058442681200550027),(1819,1040432681274704047),(1822,12987016787981838319633),(1829,1121530463808970936),(1832,123705796829329),(1835,1657386792259280913),(1837,3579087224650907090984),(1838,123709286514833),(1840,15053088153034193207368),(1842,123709823811791),(1843,1121528813467541680),(1845,891425031574052344718489354278),(1849,3579087224650907131951),(1850,136349643120727),(1851,72845455256526777952116878),(1855,100615582834826),(1856,7416419864085382987921),(1859,7261399777570449922909246547361830),(1860,103916131229862),(1864,123709823328401),(1865,792727003308638254),(1866,1441182120080048145),(1868,1711431636585504828),(1869,113260167282749),(1870,108202661326189092844003375),(1871,1121528813870096557),(1872,932341341542989959),(1877,1121528812259319953),(1879,842269349196734606),(1883,12618469225971206258775),(1884,833266547921584281),(1885,123705326968925),(1894,436900295977967656),(1897,1121508470824566965),(1899,1121528812595151032),(1904,6789217058629136621718),(1909,13872496536165609562167),(1910,7859141725703172726934),(1911,111829881506892948957519927),(1912,1053962166686457949),(1914,435803256654173686345998860422),(1915,1824007880823758854),(1916,936862535504150543),(1918,13651707570481151828023),(1927,127558852329543),(1937,62870636653077122505597064),(1944,129199126544416),(1945,120410953375858),(1956,1040455771018895529),(1962,842273747645841542),(1963,74962256293718160435437736),(1966,74962256293718160435380270),(1967,1040432681274703918),(1969,8671005660219421614219),(1970,584378731421040985658298343599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c71983c71921 0x13e41e9859280a3 0x1562aa8d9d186e 0x1e9a02ccdc510cd) (w 0x1842009c013002a 0x2322031c0490096 0x219a034c8590ed2 0xa6443340858426)) (q (w 0x2464258866810f 0x1cea051c3610bb5 0xd7412b40ab86c2 0x2fe2738bae816f) (w 0x24b206bc3e910cd 0xc9432086ff0da2 0x15dc1e9876681f3 0x20d432088bd0f22))) (q (q (w 0x21b43868870820f 0x2b32085c86f10ea 0x12ba087c45b04e2 0x240c2a884610f0a) (w 0x190445e89a90efe 0x8c2091c5670dbe 0xccc77041258712 0x4c611a8f568253)) (q (w 0x21e209bc5e91089 0x50e43e8c830c8a 0x77a0aec28b034d 0x129c366415f993e) (w 0x21bc4f3887110ee 0x14cc0928bf882cf 0x318c3a886810eb6 0x25a20b4c957024b)))) (q (q (q (w 0xd84167417587ce 0x69e1b08d4282ff 0x69a0e5c92f1291 0x262c19d41a79316) (w 0x1f7416189b083bf 0xcc471b41f1801a 0x4240a68bbe83eb 0x84e00684c10586)) (q (w 0xbd210cc4f10a65 0x9cc0f142238e46 0x14cc10381e903c7 0x34c412d423186c2) (w 0x11cc0ba423584ba 0xc940bd4175839e 0x91e04a8a4082f7 0x7ec71b8a751d71))) (q (q (w 0x7c2125c291039e 0x367c40582691b62 0x7c614881cf16ea 0x2d0a12bc3f710dd) (w 0x1acc4ed425d984e 0x98e116800d011e 0x976241825d14ed 0x115c0d7807b0ddd)) (q (w 0x244c35542698ba2 0x195c13885d317fa 0x1aaa13dc6850cba 0x1d944888bfd0f06) (w 0x188436b880d100e 0x9ee342836104f6 0x98e1e18aa904c5 0x78e0f481e30a65))))) (q (q (q (q (w 0x2341488e770851 0x186c4ed4285890e 0x2e14098808d0b62 0xa3e28782568517) (w 0x5d443342958c8a 0x2b4474482668533 0x5d46cd805d00ca 0x73c1368a4913b6)) (q (w 0x5d2133c08d00bb 0x16420bac1cf048e 0x163a123c45d0aaa 0x91c18e86ed0a32) (w 0x4c6098886684db 0xa762a083611861 0x19b43e682a71335 0x1f9448787f10d0a))) (q (q (w 0x145c2c742cf8ace 0xb661238ae10ee2 0x73e0e7856d0019 0xe8c4a384b70051) (w 0x5b41dd835900de 0x26bc14e826902de 0x219c34081e91002 0x5dc2d882670212)) (q (w 0x39443b886b0066 0x38cc006814d0fbe 0x1ecc00d8dbb090e 0x3ccc55a8ad68053) (w 0x7c4433416d8036 0x7c648a839282df 0x6ea078c0f102e5 0x6bc05c429d89d6)))) (q (q (q (w 0x315a05cc50315fe 0x35d41d942e3855e 0x80c314860c8607 0xcd646988668407) (w 0xf5219cc7a51b39 0x94c4aa43438b4a 0x2e642e986210332 0xe4a1b8c2710e5e)) (q (w 0x8b4433437f8b86 0x2260448866845b 0x120c67187fd11a9 0xe7620e86468723) (w 0xcc437851308c5 0xc7c34880348767 0x68e32181a2806b 0xee634b83330d6d))) (q (q (w 0x227a1ddc283072d 0x372444d43bf8bca 0xeee18a83ba878f 0x206a0c0c32b0301) (w 0x2e2461643d39a22 0xf8e010865c87bf 0xfa658f8b110a05 0x2fe41ffc30f12ed)) (q (w 0x10261978afc880f 0xc9e38c8519064d 0x2c0454d849f16f9 0xce616a8338883b) (w 0xa443dd891b0581 0x10ac0b942918bd2 0x10be34a86b88853 0x10c60d785d31e1d)))))) (q (q (q (q (q (w 0x236243808d0e3d 0xa9e1538363128d 0x30c1b1c0110105 0x33e412b44338086) (w 0x114212bc8351302 0x29542e983a51882 0xd966fd83651146 0x21c44108e3d10f1)) (q (w 0x110e3ec89bc8873 0x1bd21dfc3c7077d 0x33da1e3c7d91316 0x118e45988b90d0a) (w 0x262a091c96f0245 0x5046e3447b8d8a 0x2c0c20586ac8903 0x25e2205c2ab0d0a))) (q (q (w 0x3bf2242c88519f6 0x1f94435887513ce 0x102c6d8448f8ace 0x1a1c6a5852e8927) (w 0x2b3a24bcbab0b36 0x120c50885990be6 0x12ce128895e895f 0x219a110c22110cd)) (q (w 0x74443341cd839a 0x24e128809283a3 0x219a10ec21d10cd 0x94404b426584ca) (w 0x23e0478866812f 0x219a130c26110cd 0xa2443341c7838e 0x97e12f88668513)))) (q (q (q (w 0x219a10ac21510cd 0x1e1c43344b793e2 0x12fe5338866897b 0x219a262ca6910cd) (w 0x94451444c9994e 0x135e1288a4689a7 0x219a26dc25114dd 0x358443344e39a92)) (q (w 0x146669b886689cf 0x308a28dcd9f10cd 0x276c433453584a2 0x14fe68188668a77) (w 0x219a2a8c97510cd 0x3a8443345558f16 0x158664688668abf 0x2a5a2b1ceaf10cd))) (q (q (w 0x3d94433456584a2 0x163e1288d3a8b07 0x219a2c9ccab10cd 0x27f443345a190c6) (w 0x16d66e688668b5b 0x219a2e0cf6310cd 0xec443345c39582 0x173e71a88668763)) (q (w 0x259a2f5c25115c5 0x94418d45ed84a2 0x17c63da88668637 0x219a1e4c3c910cd) (w 0x2d04433416582ca 0x17e651688668be7 0x219a300c2511699 0xec433460d94ea))))) (q (q (q (q (w 0x185664588668077 0x219a30dcbcb10cd 0xbc443345858b0a 0x896112886685e3) (w 0x219a31bc2511641 0xc433463d93de 0x190e59588668007 0x219a322cb1310cd)) (q (w 0x29443346479b86 0x9261248866814b 0x219a28ec51d10cd 0x944127441f883e) (w 0x8ee11d8866849f 0x219a326c6fd10cd 0x21ec433465796ea 0x19fe12888228cef))) (q (q (w 0x219a34ac71b10cd 0x204c43346979386 0x1a9e58e88668d47 0x219a0aec15d10cd) (w 0x2f1443346ab8d62 0xc8619088668d63 0x219a1a0c34110cd 0x9444b646b7930a)) (q (w 0x6ce0d9886684a3 0x219a096c12d10cd 0x4dc433407980f2 0xf9e1f38866826f) (w 0x219a263c4c710cd 0x11cc43341ed83da 0x8e011886688e7 0x219a26fc4df10cd)))) (q (q (q (w 0x23443341f583ea 0x5d60ba8866811b 0x219a1efc3df10cd 0x102443343d387a6) (w 0x73e0e788668813 0x219a125c24b10cd 0xa2c43342918522 0x98e13188668517)) (q (w 0x219a08ac11510cd 0x99c4334285850a 0x17602e886684cf 0x96a366c03310dd) (w 0x19ba04dc09f0136 0x3bbc2d5409f8a1e 0x3bdc0d245ab8b46 0xfcc29386cc834b))) (q (q (w 0x149e1b088711316 0x320c4358a390d8a 0x1b466d8887d05d6 0x2efa373c3611259) (w 0x244424944c18982 0x1d6c3af87431022 0x320c43a886b1b56 0xe7447e449385d6)) (q (w 0x2b9c6d0803518fa 0x26d43ad87f10506 0x256c285851313f2 0x205449f8c630d02) (w 0xe761b088750baa 0x1c2424a8be70e91 0x1d2c20585138b3e 0x1a040f48a3b0fe2))))))) (q (q (q (q (q (q (w 0xe7443c817718c6 0x1b341758c8310ea 0xe7643586d10926 0x21f2205c2eb0b29) (w 0x2f546cc439d873a 0x1eaa249c6bd0d72 0x6e417c893b0206 0x11423a433f867e)) (q (w 0x11d64518979129a 0x165649d81030dc1 0x8cc10880c51a11 0xbcc17b80450022) (w 0x6e44bc894d1606 0x11d2008c2790fb6 0x9e44c683bb0622 0x1a043ad88a7030a))) (q (q (w 0x2f72062c1e9135e 0x127c2de89290ba6 0x3ec2828503074a 0x1fdc0f4874b05f2) (w 0x181409241858ace 0x21e223ac86b0467 0x181423a80c512ae 0xfb4310861e818b)) (q (w 0x249c3248c4f03fa 0x21c425388731316 0x1b14368c2ab0d9a 0x3142d7c5af10d6) (w 0x1bce50584f28ddf 0x75c34183e517d1 0x21c4026859b0a5e 0x1a043ad8e510b3e)))) (q (q (q (w 0x1b140ebc3610256 0xe74377886b0556 0x1b821f2c6cd02ee 0xbe449d8103044e) (w 0xf9406246ef83fe 0xf961e38872818b 0x20da062c0c51b61 0xd8405182e5124a)) (q (w 0xf64345876e8147 0x33fc4de896f0aea 0x584382814910e6 0x89c17c86e90186) (w 0x9d418889990256 0x2fe41b081b904e6 0x8cc36288750a66 0x1d6c175886b0556))) (q (q (w 0x1bdc3a586811002 0x151c32d40c383d2 0xf6634088010eb6 0xcfa061c0c31b61) (w 0x31bc4a682d3062a 0x7a43a589af1b0e 0x100c2c1865c867f 0x3602201c63108f2)) (q (w 0xff22c1c7cf0e9e 0x10bc76b46318a1a 0x23606f808c8dfb 0x30e6d885af0185) (w 0x399a2d7cd270b2d 0x16bc2b5847f0942 0x120c2cf817710d6 0x30c3628a770a82))))) (q (q (q (q (w 0x25ea250c39d018a 0x211c1d145af82ee 0x3fc4d3470597ea 0xf6443840ff862e) (w 0x40c0b181488e1b 0x19d449b82270202 0xbe20b1c1e90dee 0x226a2cac1ff0b2a)) (q (w 0x2fe2387c8a31d3a 0x1a043ad8493061e 0x1652249c5670fca 0x249c5fc822704a6) (w 0x124c43783610a66 0x1d2c37b886b0556 0x1a040f4875b135e 0xe76250839d08ea))) (q (q (w 0x36c223acbe7106d 0x5e4095439d873a 0xe740bb868710d6 0x5dc5d580c50186) (w 0x144c06280c3073a 0x314061839d02ee 0x21cc28781428187 0x143c08340c590fa)) (q (w 0x21e40b4886a820f 0x774111412b8c0a 0x31bc581835d06b6 0xaac0f4874b125a) (w 0x1c641ae82268287 0x12a40df87250dca 0x40c08085e10d12 0x230437f87510e96)))) (q (q (q (w 0xaac63181e90cea 0x21f451c852682d3 0x28ec2748a42837f 0x1b34631867502d2) (w 0x21ac15582eb1966 0x30c2d9887d10f2 0x1b140df41698256 0x6fe175887d1966)) (q (w 0x134429084210b05 0x2ac1bf83f30eb6 0x20dc51c8dab06c2 0x21f431f860517ce) (w 0x67c10740ab8556 0x1bac393872d05ea 0x1d0c3a78965002e 0x11dc3ad813f027a))) (q (q (w 0x213c1af89d50bc6 0x21f42d986050156 0x12542cf40ab8556 0x4fe0bb813d8e92) (w 0x4fc5f3890d10fd 0x2ac0eec177033f 0x21f4659886b037e 0x2ae0b480c305d6)) (q (w 0x1d2c37b854512d5 0x21aa0b4c3610eca 0x6dc17c41bf8816 0x5a40f4420f8206) (w 0x1b143f48d668447 0xaac1758cb302d2 0x6fc435887d0d9a 0x36fa055cdb10156)))))) (q (q (q (q (q (w 0x16ac43842f58bde 0x30c119837f8da2 0x1ae21cec5670fca 0x6b419986bd05ea) (w 0x129c08e883b18ca 0x228444f83f710de 0x1e4436280c30156 0x21bc3628835073a)) (q (w 0x228208ec0c307ee 0x1b14119c233077e 0xdfc366411d823a 0xbd606185670fca) (w 0x47608e886b0d8a 0x1b1408e84c909f9 0x47608e84c91b76 0x8cc17ac2f510d5))) (q (q (w 0x22da08ec6c5023a 0x1b1408e823385ea 0x25dc6328b14823b 0x21cc4c5890486ff) (w 0x30c08e80ab0d8a 0x17a414f89b2873b 0xefe2a38904853f 0x1f7a1cec39d10d5)) (q (w 0x30c08e839d053e 0x1d6c203411d8156 0x5c427e429f8d02 0x284c0b8849c873b) (w 0x101e43986c5023a 0x8ce20386c50465 0x1ea4187876500e1 0x227c2a3859112ee)))) (q (q (q (w 0x116c31986c51142 0x281c11e824515b2 0x47406180ab0466 0x210407889fa80e3) (w 0x2322078c905077e 0x4ec40880f11dde 0x3fc5fe826b0eb6 0x280c2d1807106c2)) (q (w 0x18e4138824510de 0x281c74f83f714a2 0x8cc3628ad90c66 0x47406180ab05d6) (w 0x1a7c3478e4a80e3 0x281c13882930932 0x2ac038812b15b2 0xbd408e81ab0186))) (q (q (w 0x6bc78740718d8a 0x96c218844681e3 0x47614f886a81ff 0x4ae061812b0156) (w 0x1b14155817703ad 0x1b34055807110d6 0x2a142cd41d78256 0x5dc0eb82338bd2)) (q (w 0x30c05580710256 0xc3c46d40719b62 0x80c3d28e5a8157 0xe64527833b0d1a) (w 0xeec43a887313ce 0x1f4c3ad8879024a 0xaac63187c50d02 0x30e2061c07110d6))))) (q (q (q (q (w 0x4ae3cb817108b6 0xd841bc838f02c5 0x3bbc342868d10f2 0x159c3f285a50cda) (w 0x1ecc0b086cd0556 0x30c43b887510d6 0xd9c70740c380e2 0x8f61b082e483af)) (q (w 0x30c340875b0145 0x285454d40a390d6 0x19b463b868310de 0x16943368a3910e2) (w 0x4942b387e510ea 0x9ae43580a30556 0x159c3f282ab0bf9 0x1d6c42a887c8527))) (q (q (w 0x2d5451c42e58d02 0x19c4336849f0d06 0x159c3f28e0d0526 0x28c13581250556) (w 0x1332051c86b00e2 0x29e41f881bd0bae 0x1e5c3d385b91332 0x21b4401820b06c2)) (q (w 0x1a0440085a50ce2 0x1b3463187c50fee 0x21e42b387e50556 0x30c01c887710ea) (w 0x28e03880a310d6 0x116c03d84531135 0x8d41d283ed0882 0x6e452a879713d6)))) (q (q (q (w 0x228c6fd88a5114e 0x7a44d786810fa6 0x318c3e285670fee 0x239a061c0a300e2) (w 0x30c051807112ae 0xaac1038926837b 0x6e437786cc846b 0x237c0de816906c2)) (q (w 0x28c06182ab046a 0x7a44d7874b0dee 0xbac64140a380e2 0x3672061c5b30286) (w 0x336436b41bd87ba 0x200443c83610c46 0x50c18781250d02 0x28c43580c30b66))) (q (q (w 0xd8403880d08147 0x14940d340c390d6 0x1a341bc838f02c6 0x1ecc0b086cd1242) (w 0x1a8443c82ab06c2 0x21ac03888770186 0x15042cd40c38146 0x21dc43c836114f2)) (q (w 0x5dc43580c301a3 0x1c434088010146 0x8aa061c8b70147 0x28d2092c62306d2) (w 0xd6c1ae81010362 0x251c02182cb1a7e 0x21dc4ae82070692 0x1d2c155820f135e)))))))) (q (q (q (q (q (q (q (w 0x9e4366807103d2 0x30c051886b10f2 0xda43e9822a8147 0xea44c686810622) (w 0x1112061c98704f2 0x378c03e84690c12 0x331c441407d81ea 0x50e03d8b7901eb)) (q (w 0x21ac43b8cc7034d 0x6c643c80710146 0x21da0dbc1b705ed 0x28c0bfc87902fe) (w 0x6fc350807110d6 0x318c4da80d08147 0x28c0bb81b110d6 0x40c0db40a380e2))) (q (q (w 0x6c65d685e681a3 0x6de10082731299 0x43e45e810f18dd 0xcfc3708389044d) (w 0x61443781031276 0x26bc0dc82f903fe 0xaac0f486f70e96 0x1c42474185861e)) (q (w 0x1b4c1a3865c84d7 0x32040fe89550c42 0xe4c63782711b6e 0xa4e340879f0eb6) (w 0x9c40fe8db71901 0xaac1758533124e 0x9ac03880a310d6 0x31bc1b386c08597)))) (q (q (q (w 0x1fdc340875b0726 0xc5474342f58ace 0x6e40db82f50622 0x18fc4528dfb1146) (w 0x1fdc0f489af0146 0x5a20dbc0710ace 0x6dc11a88df030a 0x7a413586a10596)) (q (w 0x1c2c0a4418580e2 0x58c3d38999192a 0x12ac10583ab06c2 0x80c336867110da) (w 0x169463b8161050a 0xbac43a87b31b76 0x21dc36681770146 0x1f142b387e5030a))) (q (q (w 0x21ac155807118c6 0x1c443b886b046a 0x58c24b80a282c7 0xd920dbc2cb02ee) (w 0xbac6fd870f0906 0x159c3fb80a302c6 0x61436681b700e2 0x89c49d86e082c7)) (q (w 0x5a41b081b903fe 0xaac107823511be 0x6dc0c286cd02c6 0x7a44d7874b0dee) (w 0x31c43ca416380e2 0x22a41f18c8082d3 0x6de1ec8dc6830b 0x21ac0b1840b10e6))))) (q (q (q (q (w 0x10bc33e8d7a83ff 0x2fe4138830f0dfa 0x58c0ff840b0a66 0x28c43586810eb6) (w 0x294459e8c4683ff 0x2ec037863a841f 0xed432e807b049a 0x21c43f783f508b6)) (q (w 0xa1406f886d198e 0x5dc3848dbb10ea 0x28c17588770d9a 0x1be0ff807102c6) (w 0x10c17b854906c5 0x31141c782a9193e 0x249c15181b90706 0x21d404c836105da))) (q (q (w 0x7a437b874b1b76 0x21dc435806f040e 0x144a021c1ff00e2 0x10c0ff817702c6) (w 0x8bc50740438146 0x7943578691050e 0x62c775850f0ba6 0x1b3434087f10c7e)) (q (w 0x2f9c43f406f84e2 0x21ca09fc13f02c7 0x21f44a1806f033e 0x1a043ad82eb1906) (w 0x6fc0bb80710146 0x7fe5a4857880df 0x169c03180d111b1 0x9d462286ed0f5e)))) (q (q (q (w 0xbb41b082a304e6 0xc6443582070446 0x1bdc3a580430b66 0x21dc03786cd03d2) (w 0x18e43e81bf00e2 0x1be6dd81370521 0x28a068c1791259 0x4760218063023a)) (q (w 0x36ea0bcc40108a9 0x47401988ab026e 0x18c02180710b62 0x3a54766411d8146) (w 0x209c31086d50a1a 0xb046bb868310de 0x31bc1388b1f0ad2 0x10c051810f125a))) (q (q (w 0x1a04400875b00c6 0x22841ff810f80e2 0x474051804300c6 0x28c03183ff0dce) (w 0xcc03741378086 0x28c021811d026e 0x19cc725406f80c6 0x16c4450810f061e)) (q (w 0x10c051806f0636 0xa7c038806305d6 0x43e03180430146 0xee44138b8f0581) (w 0x17a44508d8b0316 0x28c037831b0b62 0x1c403182eb0086 0x9c4176410f821e)))))) (q (q (q (q (q (w 0x43c39f86211aee 0x168c43b8c630f8a 0x28c175806f0636 0x1be031804300e2) (w 0x10d4225812707d1 0x17a43df89771a56 0x280c18d859b0d46 0x1bc03182eb0b62)) (q (w 0x1c605180710086 0x1c44fa8aab0345 0x1bc051804300c6 0x21ac0ef88728087) (w 0x1be362806390f2 0x21a443e833510e5 0x28e03780718086 0x372c3bb810d0c85))) (q (q (w 0x21cc14a810f861e 0x10c434887910fa 0x4c4434411d8146 0x28c021811d0b62) (w 0x21bc0b881ca823b 0x86c00d816d1982 0x19da093c04310d2 0x252414a892f061e)) (q (w 0x21cc093826310de 0x36c4434887910fa 0x28e02180a3023a 0xce208ec04310d1) (w 0x188c299833b1bee 0x1e6c5648b36824f 0x1f142b387e5106a 0x18209bc4a718c6)))) (q (q (q (w 0x5c442b845504e2 0x2f4c0fe83ed104e 0x37ec31188b10f2e 0x229445388a31142) (w 0x318c3e286810fa6 0x279c09386e680c3 0x21e443a887310ee 0x159c3e987f700c2)) (q (w 0x2c8a030c06f0d02 0x2f4c41541278d56 0x2d427e416d919a 0x1846638062816b) (w 0x28bc19581ce80c3 0x102429d844f0442 0x1b1427e40638436 0x47400f806302e2))) (q (q (w 0x4e20d1c0a300c2 0xcc407980b10166 0x2b4451786b7128a 0x33042278215070e) (w 0x2ab420482990a76 0x108a058c21b0b62 0x17242e980b102e2 0x47410d81a30b62)) (q (w 0x2d2059c0a300c2 0x2b4419882f10576 0x98c14c844f1982 0x47410d8db1198e) (w 0xe7405180b300c2 0x21a2030c0b3198e 0xf7a051c0431356 0x1f7c0068171156e))))) (q (q (q (q (w 0x2ce2e0806b1b76 0x10c03088690066 0x2adc26381ac816b 0x21c40fe89c710ae) (w 0x1b8c1f681370df6 0x1f7c43a81710b4a 0x1b3403580331b76 0x215c35f894e81e7)) (q (w 0x2d4c0d684c70d56 0x5c42b080f3198e 0x2d443b80a31b76 0x21a4035886b0066) (w 0x190a05ac04300c2 0x1f7c0b883df0652 0x1eca09bc06b1b76 0xcc0bb8dbb04ce))) (q (q (w 0x4e60218869026e 0x372a030c061016a 0xef400683df156e 0x21e401185ad047a) (w 0x1a043f881e90eca 0x2d608e886b00c2 0x1d9405a81710479 0xe0205ac86b03d2)) (q (w 0x1ffa0d1ca150572 0x16d430e82710a7e 0x8c00681a30dc6 0x2d403085ad0d8a) (w 0x86443540b5823a 0x36c405a81bf82e2 0x132a05ac0610072 0x213a0e5ccc10036)))) (q (q (q (w 0x236c1af8dcb0322 0xe940e58171165e 0x1fdc6b685b9035e 0x21e42b385d50b4a) (w 0x21f4435887710ea 0x3820e5c0b500c2 0x1af427082fb05fe 0x399450585ff1536)) (q (w 0x14f429c85370b32 0x330400689c50dc6 0x2d411686cb0036 0x72c0df80610812) (w 0x3aec59741bf823a 0x1b9c1b08d431b96 0x2d4435887710f2 0x36d41e741cb80c2))) (q (q (w 0x2d7c00641df929e 0x5fe0bf886a842b 0x2d40e582238d42 0x13c466640b5837e) (w 0x2d20dfc8790baa 0x173205ac0610072 0x168c438823d094e 0x1b1451c886b0516)) (q (w 0xfdc4378db10262 0x72e05a811d00c2 0x17440b98cbf0c8d 0x3284732844d01da) (w 0x10dc12287530436 0x19a46c6884f09da 0x14bc43881ad094e 0x1d3c4c98811136a))))))) (q (q (q (q (q (q (w 0x21ac5fc875b0eba 0x23c0e7830f0656 0x1b146d880630812 0x21bc01181cb003a) (w 0x47410d806107ee 0x16c40984063816a 0x13c40b8844e81db 0x293c1b087c304e2)) (q (w 0x86c43e886b10f2 0x72e03180b5023a 0xcc465081970b3d 0x5c4047844d039e) (w 0x8b42d880b11306 0x72c00e811d00c6 0x1a840bf80b500c2 0x18200ec0630396))) (q (q (w 0x3cc200ec01d0072 0x47414e886f0a1e 0x2f9c693406190fa 0x165c1f98dcb0d8a) (w 0x28e41b085990a82 0x21ac03088730906 0x2fd47694063803a 0x2fd415c83a28163)) (q (w 0x17cc19580b0816b 0x2d43a9417f8806 0x4d20e5c11d003a 0x1af434f81f901d2) (w 0xcc460e8ab70212 0x3f418e81a481d3 0x2fc56e828104fa 0x20dc288877d0f1a)))) (q (q (q (w 0x20843a984a701d2 0x72c43788711316 0x5c43628403003e 0x474031840902fe) (w 0x2fe439886b003a 0x29dc65082970745 0x2fc241859f17ea 0x100c204817f02e2)) (q (w 0x18e08e801d00c6 0xd841f585410b31 0x21f4038886b0906 0x14a05fc063003a) (w 0x121c074819d0bea 0x14dc29e845708b6 0x311c05a86e3079e 0x1b2c00d800d19c6))) (q (q (w 0x18c116801d017e 0x11e40bc4053823a 0x7403186cb00a6 0x5345ed85f480a7) (w 0x6c3f540fd873e 0x4d608e80630d96 0x20dc427851102f9 0x67443780fd10e6)) (q (w 0x6c62380e9016a 0x5a40c081ac81d3 0x3a41d08479041e 0x8b40298171026a) (w 0x2fc03186cb0812 0x1b2c257811d003a 0x14e00e8063017e 0x285c6638b5f13c1))))) (q (q (q (q (w 0x361c1c882710ea6 0x21ac1b08db100e2 0x18e08e801d00a6 0x170c0d68c71024d) (w 0x8540ef4071803a 0x3a625c8116817f 0x29440b488a90359 0x3a65a982c301d2)) (q (w 0x2d4c03880bf0ea6 0x18c00f8db1198e 0x14e08e801d00a6 0xfcc2a08a771315) (w 0x1b14087806386c2 0x14c00e886b1472 0xc3c0f840bf823a 0x6c51c81cf06c2))) (q (q (w 0x16c42a885d3045a 0x21f4029811d017e 0x28e403140fd90d6 0x8b400e81cf061e) (w 0x21ac029811d017e 0x195425e406381fa 0x2ed403180fd8a36 0x2fc2d88551155a)) (q (w 0x474029821b003a 0x16c46388a0680c7 0x102405fcce5035a 0x86c00e8063025a) (w 0x972031c11d00a6 0x2ebc27c8873074a 0x15c407d8e7f1cea 0x21c46d8800d0586)))) (q (q (q (w 0xa641948ad0821f 0x2604087808f00e2 0x2fe43ad87630f12 0x8b432b830f10d6) (w 0x36c4663826310de 0x14c08e801d00c6 0xf9c2268ad8821f 0x17a409689cb0fc6)) (q (w 0x86c0318657021e 0x14e00e811d00a6 0x25ec031c06b04dd 0x740bb810f90fa) (w 0x45e021805310d2 0x49e0d9813f026d 0x4e409ac5970b39 0x2ed407e8cc1089a))) (q (q (w 0x49c2d889830aa2 0x5dc00e81170436 0x10c02988690066 0xcc2d780b281fb) (w 0xe407988768167 0x102400e80b310d6 0x10c029886901fa 0x86c09680be8167)) (q (w 0x7407e84090166 0x4d2059c04310d2 0x4e405fc48317a2 0x45c0598db102ee) (w 0x32079c01d00a6 0x1c401c813901d2 0x3cc00f8db116a6 0x7402988690166)))))) (q (q (q (q (q (w 0x14e45b801d8086 0x18c054845b0231 0x21e443e887504f2 0x1c608e801d00a6) (w 0x275c054c1931041 0x2082059cbe71b96 0xe5441b82771a7a 0x2cc427835f02f6)) (q (w 0x1d6c435887d003a 0x18443940b38d02 0x183a030c0710166 0x116c57b83ed00e6) (w 0xa74538886f1292 0x21cc0dd8c630f8a 0x21a443e80710166 0x18443b82070086))) (q (q (w 0x942039c86b003a 0x184039807b0116 0x26bc05988730376 0x10c434887d03d2) (w 0x1c2030c071003a 0x1844348177021e 0xd844e940618086 0xa3c6d886c519fe)) (q (w 0x18443e886b10e6 0x39d45f3884e80e3 0x21c4253827b11e2 0x120c41986c510de) (w 0x21ac6d8895710f2 0x1c400e806110fa 0x26bc1ad80b680e3 0x9e40f4898d0752)))) (q (q (q (w 0x21dc10385b310f2 0x9a41f68a8e80e7 0x2de10383c3133e 0x1c2c02a80010291) (w 0x329406486ed0e06 0x1ce4622827304ea 0x3e44938baf118a 0x2dc43783610a66)) (q (w 0x1d6c4d787c508b6 0x95c45e87911302 0x20d434081e918c6 0x21ac0388877040e) (w 0x1841478043003a 0x2cc439400190fa 0x7403880730002 0x6435804300c2))) (q (q (w 0x1b5c1f5854b1335 0x28e41b080351782 0x1fc440086c510e2 0x21ac43e86810eb6) (w 0x1566d880010d9a 0x28e41b0857b0e69 0x1b14147887119fe 0x21f46dd8873090e)) (q (w 0x36c400086cd10d6 0x25ec02a887900c2 0x40bb805510f2 0xd84352892080ab) (w 0x21e413c8ccd1286 0x1f4c3ad886b10fa 0x7402a88770d02 0x15dc1d2826880e3))))) (q (q (q (q (w 0x21ac01488710b62 0x26bc41a87910d9a 0x7402a887703d2 0x36ec243804310d2) (w 0x21cc14780710002 0x1302014c87d00c2 0x1ce00d800d1cfe 0x258c19182751285)) (q (w 0x15d462782d10c52 0xa4039887119fe 0x3114150813b0192 0x1ac4398361124e) (w 0x81c43e87df0f66 0x21dc340875b10d6 0x21a4000801d00aa 0x15403880bf0086))) (q (q (w 0x6030800102ee 0x181c4a28c430745 0x1e3c0728eed006e 0x7c483800d0212) (w 0x36ec3d9803302ee 0x1632014c7df0662 0x5141fe846f0a1a 0x23a434584191302)) (q (w 0x15d43248c4f106a 0xd8443c887319fe 0x1b34302843b094e 0x14c362887110d6) (w 0xde02980391b62 0x21e202ac2d30249 0x21ac43b82071162 0x84a030c01d006e)))) (q (q (q (w 0x21d2038c7df0036 0x174c666406180c2 0x1f4c0d780610b92 0x9e42d88681101e) (w 0xdc43b820710f2 0x21e2030c86b003a 0x1ecc0388877034e 0x408e8061003e)) (q (w 0xe4435803700a6 0x2d4371403780a6 0x7c24384790126 0x1bec670882e80a7) (w 0x121c006805307da 0x1152029c207003e 0x1b1438640619882 0x1c6439886b0002))) (q (q (w 0x1d6c00d80530915 0x2554310870d121e 0x21cc0008037023a 0x1c443b820710ea) (w 0x40db886b003a 0x21ac14f887310d6 0x284200dc0370002 0x2ca2029c48317ea)) (q (w 0x9c4410884f1cce 0x2ff467087990cd2 0x1d6c4008c630dee 0x14c48781e910e2) (w 0x1c61b081e280a7 0x21da039c0a10b31 0x10c0298db10462 0x6c01b886b003a))))))))) (q (q (q (q (q (q (q (q (w 0x11fc582401b8002 0x255437d862107da 0x10bc5a9881a80a7 0xa443b820700a6) (w 0x1f7c198803310ea 0x25dc6dd8eab090e 0x4743ef886b0662 0x6c0008037003a)) (q (w 0x1152000c01b0072 0x6bc407401b880a 0x11cc30681ac803b 0xa610d800102ea) (w 0xde12d80f1088d 0x235c15a82d50379 0x24c443c828308ca 0x21ac5278361099e))) (q (q (w 0x21cc436846510ee 0x14e000806f10f2 0x21bc0d789c51481 0x1b1443b8a5d0332) (w 0x21d443e85d510da 0x47436f893310f2 0xabc6b3406f8002 0x42c00b83ab07de)) (q (w 0x2e40f5886f1aa6 0x28ec3cc806f10e2 0x1b7c499877f18c6 0x21f408e88350f22) (w 0x4435887510da 0xc941e0401790f2 0x21dc52e886f0f72 0x21e4436887d0d8a)))) (q (q (q (w 0x21ac43a890f0fe2 0x408e86df1266 0x64c427406f802e 0x1bc0f587b902f6) (w 0x395c410801701f6 0x17543ad87d30f22 0x21b443c890f106a 0x14c43a887d10d6)) (q (w 0x21b200bc11d0002 0x150432d406f8002 0x169420e84910b32 0x20040f4876510ee) (w 0x8f42b387e50d02 0x1b140f4876510d6 0x21d400b80530002 0x2a7c5c88b088127))) (q (q (w 0x47408a84090a06 0x2860498001002e 0x21ac427866910e1 0x126c6cc89b28167) (w 0x14c0598193158a 0x1e6c05081130002 0x7a441a88010dee 0x24c00b811d0d02)) (q (w 0x1af418786788127 0x1bc1d585b90ba6 0x24cc0c988770b4a 0x1b140f487650dbe) (w 0x24c437886b0432 0x5e43a8053002e 0x21c40c98669109d 0x20040f486f700a6))))) (q (q (q (q (w 0x5c41a879b0d02 0x7a43b2886b047a 0x20da037ccc7002f 0x64c748884f02f6) (w 0x1d94435800101c6 0x372c0ea409383d2 0x1de447640a190fa 0x21bc05bc0a10167)) (q (w 0x27e472b88210126 0x21b443c86df0baa 0x5c000805310fa 0x36c4111406f80de) (w 0x5e43a801700de 0x332433f85b705f9 0x213c0c98cfb1042 0x21e413c898d06be))) (q (q (w 0x1dfc435887510da 0x14c36f89f91342 0x23ba00bc0170002 0x21ac487875b06c2) (w 0x5c021886910f2 0x21d405b86cc802f 0x150a029c0a3002e 0x21ac48780530fa6)) (q (w 0x21d42ea800110da 0xcb4014405390fa 0x107c0198e7f039e 0x292014c04310d2) (w 0x183401484df051a 0x21a401980010436 0x36c400b87df0086 0x171c2d182ce8053)))) (q (q (q (w 0x20410484f5074a 0x174c2f0803700fe 0x9e4583893d0842 0x1dfc3c885410052) (w 0xecc47c87d31342 0x36c448786df106a 0x43ec886d10d6 0x5c36688730a1e)) (q (w 0x17407681428053 0x10c434886d02ee 0x401986df0efe 0xd6c4ad4037802e) (w 0x18942f08819063e 0x9e45838207127a 0x1b7c4fc89a1006e 0x1ecc3ec802910ee))) (q (q (w 0x5c43e804310e6 0x16cc000886d10d6 0x1864276402980a6 0x10c434821b04e2) (w 0xd8425188f2806f 0x168c01b8a390cd6 0x10c43486cd0262 0x1d6c436887d0766)) (q (w 0x21ac48788010fa6 0x14c6d885670fca 0x1c5201bc0170002 0x38ac2ad818d0c5a) (w 0x2f0401a88f3064a 0x9e44a1836115ce 0x1f4c3f88801006e 0x21f448783b30eb6)))))) (q (q (q (q (q (w 0x4436886b002e 0xa601485810132 0x293c2d180f50c15 0x86c076867703ee) (w 0x21dc021886910da 0xd600086df0f92 0x250c52783611c55 0x26d43ad803504f2)) (q (w 0x1b7c631868113f2 0x14c435887d0052 0x15644d084b08053 0x14c01b8cfb0dbe) (w 0xa4410846909e2 0x21da01ac00110da 0x13c441080350f82 0x21e4000886d0052))) (q (q (w 0x21c41a286928053 0x8843628a4d151a 0x21d43ef8331126a 0x2adc54440358d9a) (w 0x21b401a800d0ada 0x441a87910662 0x10c4348029083e 0x1aea01ac0170fbe)) (q (w 0xc142b685d316da 0x1e9c2d281af0b72 0x1f7c198803510ee 0x1b7c499886d0756) (w 0xa400086cd10ea 0xd6021801710d2 0xde08681cd0615 0x21ac1b08cd91241)))) (q (q (q (w 0x36c443b87df0662 0xd400b804310d2 0x33446f040358052 0x10c43484d301f6) (w 0x20d43c8800110da 0x1592029c6cd10ea 0x4340188aeb004e 0x176021886902ee)) (q (w 0x14c43b82071161 0x1e3a029c87510d6 0x14c2b681090bda 0x1f7c19887b300ba) (w 0xa400b804310d2 0x23d44394053806a 0xd84383891880bb 0x1f7c19883050542))) (q (q (w 0x2c1a037cc630ea2 0x21cc43b861f0c42 0x16fc0fe82070b46 0x21b41d5886b1a7e) (w 0x1ba049c6cd0002 0x1741f68093035e 0x1dfc499803500a6 0x21d436f89f91342)) (q (w 0x21a4366886d10d6 0x40148043002e 0x3a4426e8e5c806b 0x14e72887f5183a) (w 0x21a40148177006a 0xe8a01ac043002e 0xcc46c8841b155e 0x46dd87490b3e))))) (q (q (q (q (w 0x5c434802902ee 0x2946f6405d8086 0xa34084800d035a 0xbc401b8d19098e) (w 0x410d81f50eee 0x17443c80350066 0x5c43487df0662 0x21c2037c0290086)) (q (w 0x1940b584a702a2 0x3407782a10ce2 0x3844182856d0b46 0x5dc0008d191562) (w 0x1b3419887b30066 0x10c43487df1012 0xc1c09482c88127 0x5c434833102ee))) (q (q (w 0x82204cc0290086 0xe9c0e289230a1a 0x2fbc49e862b03ce 0x21cc04087d9160e) (w 0x3ec13c896b04b6 0x1d6c3d986a10132 0x1f7c48787d30f3e 0x24c0d78d3f040a)) (q (w 0x17401a85670fca 0x21b436686df1342 0x1bc000802910f2 0x2ea049c01710d6) (w 0x233c0ad842d086e 0x6b406d83a300da 0x25c77683071d02 0x2c08480e5156e)))) (q (q (q (w 0x1ecc0bb80010126 0xd43a6880900de 0x1f7c198805d10f2 0xa4021801710d2) (w 0xc2401382c88127 0x240e9810d0062 0x25e021886902ee 0x1c1a04cc0931b61)) (q (w 0x1cfc3e586f706c2 0xa8443588770b46 0x401983051a32 0x188c404806f0662) (w 0x21e401a809910ee 0x10c43487df00ba 0x371a01ac0170052 0x34fc39987c50eb2))) (q (q (w 0x21dc1038035035e 0x4436886b0132 0x14c43c809300de 0x21a4014817700ba) (w 0x7b200bc043002e 0x136c60f40298d2a 0x5c5c78d15035a 0x43401380090592)) (q (w 0x2602188690062 0x1ce41b08e731861 0x2401440358a66 0x21cc02188690376) (w 0x2643e801717ce 0x2fac4a4866510dd 0x2ba2029c01708b6 0x1eb405e81ad004a))))))) (q (q (q (q (q (q (w 0x9c5c7800900a6 0x21cc0dd8031021a 0x21a443e801717ce 0x34c0b540098086) (w 0x594053806d01b6 0x146c19481ad047e 0x3d7c276824b089e 0x21f4000869501be)) (q (w 0x5c021886903f6 0x20045708034804b 0x33f448789810eb6 0x21b4435887d004a) (w 0x245f388730002 0x10c0384025802e 0x24640b7820710d6 0x21a4004886b004a))) (q (q (w 0x342004c0170086 0x2600480259b96 0x240c78dcb0dcd 0x17741f3400990d6) (w 0x21bc01b841f1526 0x21cc34a81bb1292 0x119c43e804310d2 0x21b400b8be710e6)) (q (w 0x9e00488210002 0x1d6c0138dcb17f1 0x2192013c86b0d02 0xc618f832306ba) (w 0x275c20b8d871186 0x21cc233827710fa 0x44108cfb10da 0x372c4eb403590d6)))) (q (q (q (w 0x9c01a8be700a7 0x9e0048821002e 0x146c00680d90791 0x5d427380951b62) (w 0x44423982990ae2 0x21a410d80170002 0x252443740358086 0x2f9c4398467006a)) (q (w 0x2084000886d10fa 0x9401380170012 0x105c0188d86804b 0x21cc43e88c318de) (w 0x5c5f3887308ce 0x467d886d10d6 0x24410802504ee 0x24410802500a6))) (q (q (w 0x9601481ba8013 0x21cc013c1951219 0xd0c3b84025804a 0x1b5c2ae855b0c5e) (w 0x21d431f8a39103a 0x1b7c4998c63136a 0x9f437685671222 0x21a46e580251042)) (q (w 0xc7c6c380170086 0x21ac1af892d0646 0x120443b402990fa 0x1e644da80291b62) (w 0xa64358c630ea2 0xd7c4968a631b0d 0x24427802910d6 0x3982014c04310d2))))) (q (q (q (q (w 0x154c37a864108ba 0x1bb4013887315c2 0xc8c13b82731042 0x24b46c38981063e) (w 0xd7c43e801719fa 0x372c000886d10d6 0x24427835f125a 0x36ea004c02910d6)) (q (w 0x5c012802982c6 0x24021886910fa 0x5c09e87de804b 0x92c0b7403182ee) (w 0x9401480170002 0x10c43480170062 0x25f2012c0090066 0x9641da838d0096))) (q (q (w 0x1c04002820500fe 0x26bc6de80c7020a 0x33f40f489170f22 0x143c00786cd0086) (w 0x21a443e88730376 0x4436886b0086 0x21d401280090d9a 0x2f9c48f40058242)) (q (w 0x2400b80050053 0x1d2424a81d8800b 0x5c00280358fbe 0x1600486cd10d6) (w 0x3462029c09f10f9 0x21dc2d88207003a 0xfaa00ec0330002 0xe3c04b801d08f6)))) (q (q (q (w 0x21ac43e8053061e 0x36ec43987b30d9a 0x741c5809e803b 0x7643e86cd10e6) (w 0x324139827512c5 0x251c62281a105a2 0x20640f0880e80a7 0x14c1ae835b071a)) (q (w 0x7a44d786ff1182 0x3243754053840e 0x311403f80810e4e 0xc8c25981c1128e) (w 0x81c029838f0716 0x21cc287801d1232 0x1b34435887d0086 0x21b40f489af0b66))) (q (q (w 0x2400b80290002 0x1b3401a8005004a 0x1600b886b0012 0xcc4097824f0615) (w 0x80c6fb826c8013 0x1b1443b89e717f2 0x24cc340879f0eb6 0x1f140db870d0dbe)) (q (w 0x4436886b18c6 0x21a433d883710ea 0x122200ec0050086 0x2fe462f8b01061e) (w 0x21cc435801717ea 0x4340875b003a 0x27a44144025800a 0x5c0008db1198e)))))) (q (q (q (q (q (w 0x7600e8873004a 0x2641b87b90011 0x6bc2e980590cb1 0x21dc4f387a70b72) (w 0x14cc43882710d8a 0x1b7c499886b07b2 0x9643581b7002e 0x1e9c014c20b05c5)) (q (w 0x279c1538035928e 0x21c413986c510ee 0x21ac1ec83610a66 0x200c0128c630f8a) (w 0x21d4000886d000a 0x16f2029c01d10de 0x91c12985090312 0x14cc038812317f2))) (q (q (w 0x18fc021802500a6 0x21d4436886b002e 0x1e7c3ad886f1006 0x7436f89330d02) (w 0x32012c001000a 0x6bc011856d0a36 0x174c2dc85bd13ce 0x2fe4138830f0d7a)) (q (w 0x200c43a886b0a66 0x24cc340875b10de 0x21cc000801d0dbe 0x140218869004a) (w 0x274054884e8047 0x1fbc0a083b50a66 0x331c43b888310e2 0x21b443580231b62)))) (q (q (q (w 0x1a04400886f10ea 0x318c3cc81e90dee 0x944398001003a 0x21dc4f380348047) (w 0x19a465188710d8a 0x64c013884f106e 0x14cc67082731042 0x21b4435801706c2)) (q (w 0x1d6c437880310ea 0x7a437b86811002 0x7463187c50f32 0x8c01288730002) (w 0x328c2d485be806b 0x9cc13a820704a6 0x9c2998071106e 0x21cc01180351116))) (q (q (w 0x1b7c3ad8933004a 0x7443788030d02 0x4021886b10ea 0xa7c00b401d802e) (w 0x764358005003a 0x173c0068e7f14c1 0x21a420f833102ee 0x8e00b80df0086)) (q (w 0x59c3d383b117c5 0x1ecc6dd802310ee 0x5c0188331092e 0x10c434803302ee) (w 0x200c43a886d000a 0x8e000801d0d9a 0x20044388cd91d31 0x1f7c19888730d02))))) (q (q (q (q (w 0x21ac1b0804310d2 0x80c0148946804b 0x21dc4f387a7054e 0x21ac1b080250d8a) (w 0x1f14401887510da 0x74366800118c6 0x5c24b8023000a 0x25da011c01d02ee)) (q (w 0x7443487df0662 0x1400b80230086 0x1400e81770466 0x36ea011c0170046) (w 0x960bb8017092e 0x36c2014cb5307a5 0xf6c15940318046 0x32466388711d32))) (q (q (w 0xc443b8c45128e 0x21cc34083611002 0x1bf4217848d0052 0x21b43ef886b0662) (w 0x9401187091756 0x740bb86cd10d2 0x402180050d42 0x1619e8001802e)) (q (w 0x337a00bc6c90001 0x225447589890fc2 0x237200ec6810fe2 0x20c46c38bc90da6) (w 0x1a043e9879f0a46 0x21e445888748047 0xadc000402590ee 0xc615e80008053)))) (q (q (q (w 0x201ac36d0001 0x87c00040438d8e 0x1661a9800080a7 0x202ec1570001) (w 0x54c000406d82aa 0x1c61a7800080df 0x203fc14f0001 0x52c000408186aa)) (q (w 0x25e1ab80008127 0xac204cc0050421 0x3874000409d800a 0x28e1a68000813f) (w 0x2042c0850001 0xd4400040a5843a 0x2a615f8000814f 0x205bc34b0001))) (q (q (w 0x27dc00040b986de 0x2f625b80008177 0x342a05fc9d10001 0x138c00040c7800a) (w 0x3466a280008193 0xbba06ccd0d0001 0x356400040db800a 0x39660c800081c7)) (q (w 0x2074c0051805 0x1dc00040ed8ade 0x3be2aa800080ef 0x51a078c5630001) (w 0x264400040f3800a 0x3e664c800081eb 0x207ec58f0001 0xb1400041058eae)))))))) (q (q (q (q (q (q (w 0x43e5928000821b 0x2033c0670001 0x18f40004113844a 0xe0018000822b) (w 0x208bc1f30001 0xbc00041198476 0x21e0438000805f 0x83208ec64d0001)) (q (w 0x76c0004123800a 0x49e34b8000824b 0x2094c00511a1 0xc84000412d82ba) (w 0x4c61a08000825f 0x209acf550001 0x16c000413787a2 0x1600281d68003))) (q (q (w 0x2cba02dc4c50359 0x13ac017413982e2 0x22604488da805f 0x4f619781c3021d) (w 0x21f209fcc7910ed 0x253a0a0c02f04de 0xb45134143805a 0x21c2016c5dd089e)) (q (w 0x21dc4368875167e 0x207c42a8896828b 0x8a44b28892828f 0x52e1bd88688293) (w 0x116c30581711871 0x21dc527843913ce 0x1a043cf8875137a 0x5c02186df0f92)))) (q (q (q (w 0x4bc00b8443013e 0x17e4507414d90e6 0x1b0c3b8414f825a 0x189c0da83d50a2e) (w 0x28e44f38baf0daa 0x21f443b887119fe 0x1fc4400893310ea 0x10c34086df0f3e)) (q (w 0x54604f8869002e 0x54e25384a50735 0xfb420886490826 0xd64049809682ab) (w 0x361c1308031109e 0x2bdc22a800d0bee 0x6140aa81ad04e2 0x11c422d83171152))) (q (q (w 0x20844de82930c82 0x21c443a887719fe 0x1a8400b808d0232 0x534096804302a2) (w 0xda45a48326825b 0x116c0c282711b0e 0x17942368df70e3a 0x2094149896f0a8e)) (q (w 0x224c44a888f1a8e 0x1d944008933025a 0x2340f486810dbe 0x10c0a886a1002e) (w 0x36ec439809f029a 0x21ca096c14d011a 0xc5c0a9415182a2 0x1b74320824708c2))))) (q (q (q (q (w 0x33fc43689bd0526 0x21a443a887710e2 0x27c340879f0d42 0x53400b815110e6) (w 0x4b60978043025a 0x4b20a6c3a50709 0x297443e41418282 0x1b3443b887510da)) (q (w 0x1b7c4998879078e 0xb459c80e482a3 0x1e04380070a32 0x6ec0038da70215) (w 0x4b400b815110fa 0x27c43981410086 0x11640a68a4c800f 0x22c40b883ed03fa))) (q (q (w 0x23342d2816d0f2e 0x2d246c340879196 0x16f43b8837d0bb2 0x43c32481af094a) (w 0x115c19583ed074a 0x11ac23781ad08aa 0x1c740b880f108b6 0x237c77880230dea)) (q (w 0x20040f48765027a 0x1b7c3e480871266 0x10c43c86810fa6 0x25c29f8bb88047) (w 0x77c07280a50b0a 0x4f40b880f1035a 0x5c40784087803e 0x33fc095859081e3)))) (q (q (q (w 0x1f2443a89e70872 0x1a0436f80230f3e 0x36ea011c04310f2 0x5a2095c033010e) (w 0x6a0a0c3a108f2 0x6b419580b108f2 0x49c047813d1952 0x99414d401b801a)) (q (w 0x21da058c13d010a 0x30ec22b414d8086 0x7c00d406180c2 0x2d40a081ac8037) (w 0x6e09e801b0302 0x8a030c5a500c1 0x1d0404e401b8036 0x190438e8c77186e))) (q (q (w 0x340608cff10de 0x116c20a8061011e 0xbac2d288710bca 0x1d94011801f0086) (w 0x24cc340880103d2 0x159c3f286df0f92 0x4ac0a688750036 0x5c09680070086)) (q (w 0x4dc093400790e6 0x1294091401b810a 0x61c11b80cb0092 0x2cfc54c860b076e) (w 0x21b44f3888319fe 0x1e7c43a887710e2 0x1f2441a879b0d02 0x1c00b80430dbe)))))) (q (q (w 0x1e04f812f10e6 0x10c011c1fd0049 0x21bc2078514816b 0xe4413083e28197) (w 0x1c02180b50906 0xba425a869c8257 0x39c18783590062 0xe5c6c381ad177a)) (q (w 0x2141388b390fce 0x39e340875b014a 0x4b636f87c90289 0x5c02181fd0256) (w 0x257 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6678442016945235763340),(1,9731162145),(2,274744868923047946),(3,15436873774),(4,75264524637600318205845528),(8,53175408126124311449108911534423597103),(9,517972787932028935),(11,219),(13,1121496924006006830),(14,74962256307231158273204330),(15,136903090692231),(16,1941675),(17,1080992568865808499),(18,1080992568865349674),(19,132506251894929),(20,12282405043),(22,968370686170030126),(23,13893034119),(24,12148170899),(25,1761313),(26,12685058205),(27,828762947018874926),(28,15101190177),(29,8523413676186322133038),(33,235),(38,522480784801194034),(39,34156102444244242884984849),(40,70730683825116388485349511),(41,15771983918),(42,911160140858074423098671046704),(44,1466523),(45,810742502336348206),(46,14698111115),(48,7261699395936068790379283141714023),(49,8486511194034660122657),(51,136901480046743),(52,8265123215508593377328),(53,1008920128266493985),(54,14698111123),(55,14698127515),(56,1548443),(57,123709488234703),(58,63173310847859545213141137),(59,227),(60,61057284817148273964965934),(62,911224825362320089969479507985),(63,10537361547),(64,1400987),(65,2877773149089082458118),(66,11611234350),(67,5050899416768929865672965263335470),(68,8855081244348092104736),(70,1085481321864765486),(71,113809051181102),(72,1121523314097201198),(73,10537361555),(74,113259563843727),(75,103366039781530),(76,1342130966025822218),(77,11142198237931459846161),(78,1378131176279400466),(79,114),(80,1116976278055739479),(81,1548459),(82,11476754478),(83,1466539),(84,12282388627),(85,131953811652640),(86,121509928083591),(87,1441237650249211936),(88,1121496924005982254),(89,15100747921),(90,131956831772787),(91,1548467),(92,12684992669),(93,101167351931027),(94,113811265773614),(95,712787),(97,4169450605496899067936),(98,9150666047628023357472),(99,1697298636805591089158),(100,91269868142638),(101,846825948315760501563214159942),(104,6936795525814429106327),(107,9150666051479267237934),(108,6936795525814429106322),(109,168229104672791),(111,132503030603822),(113,15571148966),(114,100617327837352),(115,337600155340112704807024855384441403850784),(116,1918668573440794230794),(118,846777897297723539),(119,986385086827159598),(120,113811064496174),(121,126115634181390342),(122,10537361542),(123,465519862336850895076083253388),(124,12684951709),(126,1035946124077326383),(127,6775072593222726550616138966229006),(130,85221144535073),(131,299616249887948637348582506528),(133,8486484176286730051672),(134,136905372786857),(135,136901547188390),(137,8892154900677513232430),(138,96766755168302),(139,1049439330035351702),(140,1035941725963640878),(141,117659959230615),(142,1040432129304059950),(145,145657968840508864789558749023282349096970),(146,99515668496417),(147,94018043166766),(148,1342132619454013450),(149,1117019162901635118),(150,8634112174270958166058),(151,15032762401),(152,10469359649),(154,100617327558790),(156,8855369479122558763040),(158,136901479964718),(159,13651644520637265666130),(161,70730204160208885702017159),(162,109416420787298211269074986),(163,792354167406980095300210229280),(164,59489240927859545990974223600937484326),(165,100063678693408),(166,106),(167,72846414743935885512097838),(175,1747463179363278880),(178,7932924208294592069678),(179,8634058128870299459663),(184,113809185431598),(200,123708950945945),(201,15100780689),(207,132506251952161),(209,5050914272049401294739863680213107),(216,36271907132028932963270696),(217,8892371088853662048302),(218,13208413748962376736809),(223,13577884630813324025959),(225,100616656707630),(227,127004935774254),(228,136349642784800),(230,100616522227758),(232,127004801294382),(238,16175079457),(239,579425459663930110096941596806),(244,432),(247,74962256293718162583183475),(251,9150666051479267647654),(255,4132543606551738818600),(267,614091105900306089425457766568),(269,127005875298350),(277,7464223873909382567510261274902572),(284,1117024664418910255),(288,63779392733266),(292,1040455770146414638),(301,1360113478899384334),(302,8892384609550498128070),(303,97318256042030),(304,97318255845422),(306,94019452526638),(319,1117024664419754081),(324,97318390079534),(326,97318121644078),(334,8486470661638013788257),(355,819754100241612915),(364,15054128497742792220704),(368,377),(370,136343468826656),(376,1040432681274720302),(377,1396146674501828646),(379,1396146674501730326),(380,1396146124410372118),(385,212949263467218823329530314758),(397,75264524655623515695136815),(411,1121523862779265176),(440,4888617850064992232106215659151407),(441,34760196392147388622708762),(442,4746653366473757432139193024839814),(445,66524144861216),(447,1121528813869957273),(448,9187559539075991535731),(449,463901001343385614),(456,74962293200719308578742414),(457,175925887434784),(459,175925618933792),(460,1053968764427460658),(468,62126165450784),(470,108203104088588605979025455),(473,544997682620997665),(475,12766200854575686836250),(477,1441214006856851488),(478,13873068562588726337592),(482,131953543487632),(484,1040455773166034990),(490,113652235457531251960594505),(498,1080987070502649888),(499,833264898251276334),(500,75264524642103917632733299),(501,66528171753532),(505,522468138336845856),(507,15503909071),(508,1117010917370028089),(518,981848498025357409),(519,117659959230487),(530,66196068168295132548989075),(532,66498484158208914511577236),(537,351295615885508623),(548,34760565381073707878440974),(551,96768164479022),(559,1837530776011939919),(561,916150590958427589092915658802),(570,132506251927576),(574,123705595461665),(578,8855364976075572961327),(589,594279228978066643760893263987),(605,10201538617),(606,64685206127272410330783790),(607,103915459821614),(609,981902380739747955),(618,131954080088096),(619,8523413684433464639535),(627,132503232192558),(630,96768433111086),(632,16107307057),(633,9187559539076595515507),(635,1540279456911474710),(637,1540278906820018198),(640,1035946125889773774),(643,9187460449436949430387),(650,846825948315481241548315213846),(654,8892371099300633321518),(655,1116955936016785468),(661,1558296054712647754),(662,1558296054712647706),(664,1558295504352788506),(666,9187564044321865908271),(678,63779258458189),(680,1044962122311065646),(683,224858248552505),(687,932338592495231022),(691,420),(693,123709890822301),(697,8486322022506594091054),(702,61964384938171274156474513),(703,34760565381070958293868591),(706,7896138809286270738478),(710,1585320401323098192),(713,932356186828791854),(720,1085468126920122414),(728,15705333875),(741,75264635128894884081246356),(749,32989040082969),(757,1035925232282550319),(758,126455045496879),(760,1121523315976249390),(763,3221487645),(764,8597218666330316947502),(765,111834272426527463511351346),(768,70730646913613844368941103),(769,9150666051479267508390),(776,58830449360938),(777,69521278376647797054750835),(778,1085494515199189038),(779,508963937799495697),(781,1040445324785672238),(792,2150175605256508026951318419103754),(795,8486439136439615938607),(802,932338592495321134),(804,53332421525578),(809,175925618802717),(817,950359589014364275),(819,1085497268072366281),(823,66528171720760),(831,11142482000992471924750),(832,413),(844,13892812833),(849,1121528813869998126),(851,1040455772629164078),(856,75264524655623515695046702),(857,8634058125027579355278),(870,704545),(879,424),(881,8486466158039661658246),(884,213308745809960),(888,3449143),(889,9187559539076595589235),(892,508965588275159088),(893,517972787932512298),(898,616566985831239838743653875827),(907,3350817),(908,216057524879400),(912,1121514516997619865),(916,3186987),(919,1085495068646301872),(924,175929981050912),(926,3186995),(930,1040428282355720238),(931,123709890822259),(932,10201727009),(933,3547447),(938,75264524642109966758838415),(946,3547457),(949,218258695880776),(950,481935193277063182),(952,224306009833544),(953,109412029935226482185691215),(954,7261360160768925175141195976376392),(960,3514703),(964,3383639),(968,3514711),(971,1630365194696540234),(973,3514715),(979,517972787932479526),(985,15033663521),(994,3416427),(995,1103481976277581939),(996,3481963),(1004,131955220553809),(1007,15033630753),(1010,3449203),(1011,11807033199947459985440),(1018,10470228001),(1019,3449191),(1021,995415378779332723),(1023,136904767307808),(1025,126457662332999),(1031,26391433527334),(1039,544998784414605372),(1050,428),(1052,136351656902713),(1062,856683826994317094600625569815),(1064,1116992773615460380),(1066,1441218405239021600),(1067,96768432914478),(1070,126454307012669),(1071,1053928081825964123),(1087,10470162465),(1089,128657490829387),(1109,75264524642109967228846195),(1110,486447589735653418),(1114,69521278376647796853375091),(1119,67704310532953211643822112),(1121,123151208546336),(1136,1117024661198209056),(1137,522468138068213789),(1140,517964540790104090),(1145,7708226869975078991171395145662512),(1149,72846488431799449416040480),(1160,3449209),(1172,63779392602162),(1174,4026990624),(1177,3481959),(1178,79724190720046),(1184,544998783407841367),(1193,124528251687765581783891993),(1194,517973337956999210),(1196,8265073670418691309601),(1209,569514684466392648589430013998),(1212,463901001410535438),(1213,132506252337312),(1216,3514721),(1217,1040455772025577518),(1221,15034171485),(1222,62126433886240),(1226,136904768413877),(1232,3481903),(1239,3547439),(1242,3416445),(1244,981902930495455347),(1246,1008926175512887328),(1252,126034796857422979273547858),(1254,34760011924705551143452694),(1259,30789479956497),(1262,481935193209544730),(1263,128653330300989),(1265,8486515705333017067720),(1266,13208413754460270542886),(1267,128650578813027),(1269,1657386792460615727),(1276,3481969),(1277,123159933321309),(1281,1121528813870358643),(1285,136903225057395),(1286,981902930294153331),(1287,1085496168627437740),(1290,981902930159935603),(1295,113809252556943),(1299,118210788909194),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,16643956851),(1311,891425033308082321392344514600),(1318,93469629595694),(1319,16108044397),(1322,13208332681418425950255),(1339,132506252443855),(1342,8302003220902260686987),(1346,136904768725107),(1350,75264487744095128089059443),(1357,1121530463741853896),(1365,132506252378321),(1366,1040455773166624934),(1369,16712106153),(1383,1085496168627806416),(1387,1040449725517127830),(1388,1121528813870252205),(1389,114363102093451),(1391,1085494518957400233),(1392,12987052816778052313120),(1400,916150591327488634579128811570),(1401,62129588273200),(1408,1035946125889749192),(1410,8486466158589753508040),(1411,13577312604388260962351),(1412,569518312461471699435135221875),(1414,815239503753166984),(1421,8560329705974331457736),(1423,136905574195431),(1427,104580717454789895864901658),(1431,131951059501088),(1435,12765664862997775466522),(1436,132503030800430),(1444,27448025128),(1445,1103501769634365555),(1447,96768432128039),(1448,936862535234707471),(1459,12765664863547799822362),(1472,33853797224871843798065199),(1473,931003755957106702728525938744),(1475,75264524642109967228846280),(1479,132503232192657),(1482,14020070494803673833564),(1491,9150593986729276547159),(1498,127008761258150),(1499,66497856869814173953056908),(1500,136904768463029),(1512,1085496168560730313),(1526,1121523315976560841),(1527,1585320400987529296),(1530,136905372541043),(1531,136901614207129),(1554,1666395090622799925),(1583,8486515702034012422344),(1585,416),(1587,136351656050720),(1590,12618090910408166268950),(1591,3758489632),(1592,132503030833198),(1601,16644489273),(1620,1085462629361762350),(1623,1121523314164433063),(1625,12214804537),(1631,10403111055),(1636,13577884581332616077360),(1638,1657456619972001840),(1639,164380478373928),(1642,4543799557155107736773363735101585),(1646,127008760782983),(1647,1693419988063158328),(1649,1085496166949920910),(1655,1049465171377447046),(1656,71333560143779537324466315),(1657,9187491972986416201912),(1661,113259361722383),(1673,131957099659312),(1676,8523413693231168536710),(1679,127008760193063),(1695,1360149213027319846),(1696,614091105900292572028834799814),(1721,981868287690743863),(1725,132506252443860),(1730,1103505618394939548),(1731,4026925088),(1751,1085491219280551951),(1757,15033565217),(1765,16644243513),(1769,8523413690482456576143),(1771,1117010917370249273),(1778,1657386792527724591),(1781,12618554794363924963398),(1787,1612345298024603689),(1792,968375087236792473),(1803,13892714529),(1843,1121528813467541680),(1845,891425031574052344718489354278),(1849,3579087224650907131951),(1859,7261399777570449922909246547361830),(1865,792727003308638254),(1869,113260167282749),(1871,1121528813870096557),(1877,1121528812259319953),(1883,12618469225971206258775),(1914,435803256654173686345998860422),(1916,936862535504150543),(1937,62870636653077122505597064),(1956,1040455771018895529),(1966,74962256293718160435380270),(1967,1040432681274703918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x214209bc1430abd 0x1f9c1cb81910bee 0x5240d784ed04e2 0xd6404b82a115e2) (w 0x21f4003801d028e 0x7a43a586810eb6 0x159c3f286df1266 0x223a0a0c0430256)) (q (w 0x9c41bd88930ee6 0x118c0a481af09da 0xd6404b82a115e2 0x1f940a0801d028e) (w 0x1d6c3a589330f92 0x1a040f486df0ace 0x4ac43e80170086 0x85c5678a76803b))) (q (q (w 0x52a0a1c4830283 0x740a7814784e2 0x76021812b10fa 0x21b44388a4f1159) (w 0x7404f412b90ee 0x225a0a4c081003b 0x52e44c8895103e 0x4de08c81370ae5)) (q (w 0xf544a0854b0ee9 0x279c2ea8b950a9a 0x21dc51c887910e2 0x1fc4400893310ea) (w 0x21f421d86810dbe 0x53c59c814282a3 0x524003804302a2 0x126c2814143802e)))) (q (q (q (w 0x166422d876c8293 0x8dc0918045029f 0x150421084a5095a 0xedc4f385310c16) (w 0x21b44388883028a 0x1e6c3e4887510ee 0x50c02188350dbe 0x7409d8007002e)) (q (w 0x194c427401d813e 0x4fa091c87d1966 0x1f9443a8a39017e 0x7402186cd0ace) (w 0xc0df401d813e 0x21b209fc87510fa 0x1e5a0a1c87502ce 0x279c1dd800507f6))) (q (q (w 0x21c40128879165e 0x5c443a886910ee 0x318c3e280b5026e 0x5c02181e90eca) (w 0x184c26c8a9a800b 0x26e2012ca0d0a02 0x16641cf8a8507c2 0x960a1802518be)) (q (w 0x10c00e8007000a 0x120c0394005802e 0x2d60028073800e 0xdd458280ad0821) (w 0x5c2418bf514ee 0x1c00e8119015b 0x2d602180b5000a 0x17e44b980a50059))))) (q (q (q (q (w 0x136435a8ab30caa 0x317c58088b5092a 0x2d4021814317ea 0x740038017000a) (w 0x1bcc2cf4005813e 0x140ee81770b36 0x1604f8007003a 0x7674d85db1079)) (q (w 0x23a459b83f510bd 0x21646b98652805b 0x20d43cd801d005a 0x3200ec1e90eca) (w 0xc1205ac06d00ba 0x6b405e81c3026a 0x24b46c3830f04e2 0xbc1ac80350172))) (q (q (w 0x10c011809e8233 0x9c425d83968047 0x21f404b8135017a 0x1c08c81910046) (w 0x140f48765005e 0xc9470088368233 0x25c1ac892d061e 0x16c53e8078826f)) (q (w 0x191405e808f0602 0x4dc01480a9026a 0x21f4002802f000e 0x340848dca80f3) (w 0xc3c1388307017a 0x25c1ac892d1b0e 0x3a437d4151805e 0xb4c4ef885d0646)))) (q (q (q (w 0x361c1cb822f07da 0x23c138805b0dc6 0xa409a8041017a 0x8c43e807902a2) (w 0xbc0f487650232 0x1060218005013e 0x49c05881a303bd 0x1404f802f014a)) (q (w 0xbfc22683e680f3 0x1af434d850309fe 0x17fc1c08b4b0b32 0x68c50a8a9b09e6) (w 0x25a074c13d013e 0x3a4043807909aa 0x1040218017000e 0xbec5464119800a))) (q (q (w 0x1e408c80a90c8a 0x1404f80430082 0x1060038039002e 0x1c0b282650721) (w 0x1401780a5026a 0x33bc130865e80f3 0xbc052807903be 0x1c2418d41000a)) (q (w 0x1e42d0814080f3 0x1c2418005002e 0x27c056800680f3 0x23c67184bc815b) (w 0x120c03c8073015a 0x10c00280070082 0x104096809e8083 0x1e60fe80170086)))))) (q (q (q (q (q (w 0x20dc01b81111611 0x2c2201bc30f064a 0x9c427681cd0602 0x4dc054803718de) (w 0xde04f887d0066 0x466146828901c9 0x45427681cd0269 0xdc0a141158232)) (q (w 0x10400b8079013e 0x9201bc0050086 0xdc04f8025802e 0x1e60218041000e) (w 0x2aaa08cc0170289 0x33c32e82e90d36 0xcac087830704be 0x6b401080a70146))) (q (q (w 0x4f400380850036 0x3e40cb401b800a 0x278c62f859b092a 0x27c0208bf50e42) (w 0x25c0028007027a 0x50c03c80370036 0x5c04f80430082 0x18d43278cf28083)) (q (w 0x215c35e800d19e2 0x2dc0e682fb1cce 0x2a408984e701ca 0x4f400d80410052) (w 0x140038079006e 0x215a01bc0810037 0x1066c382710272 0x1e61868cbf0191)))) (q (q (q (w 0x164c1d289e510b9 0x21e4006805f00fe 0x6bc43e8005005e 0x3b418783bc80bf) (w 0x1041ac807900be 0x1a043f888790036 0xdc00286df1266 0x10c34087d3027e)) (q (w 0x9c408881c88083 0x6c0028e931612 0x374281405f806e 0x6c02f807f81aa) (w 0x1e40e6814300bf 0x10c00b80410036 0x1a043e9813f000a 0x28e41cc40418086))) (q (q (w 0x10c02082a10193 0x97402f4041813e 0x25043d3886f074a 0x21c443e887713ce) (w 0x5c0d781cd10ea 0x77404f801b00f2 0x1c00280430082 0x2a42738e9280bf)) (q (w 0xdc020805f0052 0x3b2014c01b000a 0x21c2c2800d0156 0xbc00b80e900e2) (w 0x8c014801b000e 0xa401280050086 0x50a011c0070086 0x8c0198039002e))))) (q (q (q (q (w 0x8e04f8043000e 0x120c0398adb0159 0xa400d8043000e 0xbfc28240078046) (w 0x2c041e680dd0a0e 0x1e40e6814317ea 0x1c02c8017013e 0x10c00d80290046)) (q (w 0x3144374005800a 0x4bc02185b103de 0x347c17b4007800a 0x64420788390196) (w 0x1d943a5812310d2 0x7bc41a81e90f22 0x5c02185b1000a 0x1e0038039000e))) (q (q (w 0x5c095401b813e 0x10c00d81fd0047 0xb9407c81308037 0x27c1ac82490296) (w 0x10c00d809700ee 0x96053801b800a 0x21c451c854f11c5 0x2f2014c84f1906)) (q (w 0x2382017c00d028e 0xbc01881ad01e2 0x1430d887d0492 0x10c2d880250036) (w 0x21a464182f2805f 0xa840028603035e 0x7a43a585b10036 0xa3404a40378086)))) (q (q (q (w 0x71c3a282c7149a 0x1401780370352 0x132012c0250036 0x21f400b88710d0a) (w 0x6c01286cd0542 0x994359401b813e 0x9602983c3155a 0x14c22785c50d65)) (q (w 0xbc1328dd2805f 0x2140298a0f0cba 0x1065d38068806f 0x273407d8b0d081d) (w 0x21bc0cd89fb0082 0xe842138bb71af6 0x11541f684110856 0x1acc07183a50caa))) (q (q (w 0xdc138826104be 0x28c3338025007a 0x23405280170042 0x49c042851d035a) (w 0x6c02985b10d4e 0x1fc45c14025800a 0x49c042868101ce 0x14c2d880050792)) (q (w 0x21f400d83190d0a 0xb8466f403d90d2 0x174c43e88690632 0x84333803d1636) (w 0x14c2d8801b000a 0x7740974025804a 0x9600d8025007b 0x28e4427854f07e5))))))) (q (q (q (q (q (q (w 0xd6407c8c8310e2 0x6c30a8097002e 0xbca020c025000a 0xdec3a58271169e) (w 0x21a443e831903d2 0xf401280410542 0x23a200dc09f0036 0x6a012c8710a9e)) (q (w 0x262c45f403d8102 0x10643e86851906 0x1b402e80d70019 0x10c2d8801b000a) (w 0xf2407a884e809b 0x21b4593886f13ba 0x20d43cd887710e2 0x10c2d8804d000e))) (q (q (w 0x1e00d813b000a 0x136002861b0169 0x1430d80f50051 0xa600d803d009a) (w 0x3bc026c27118cd 0x3a4a02cc03d0036 0x9c00e405d80fe 0x21a402e886f0082)) (q (w 0x215c7498093012a 0x1c01e801b0276 0x13402c80290086 0x9e0ee8dba803b) (w 0x1ecc06f80931d25 0x7400381dd004e 0x1e04f803d0036 0x3d740fb8f491ebd)))) (q (q (q (w 0x1400380770436 0x145466f88c68037 0x1d6c3af87891222 0x9c01b8271072e) (w 0xc3c0d980170042 0x59407d8d190212 0xe94015800d05e2 0x260c07285d3022e)) (q (w 0x2942d88adf0b92 0x6c10d8053010a 0x23ea00ec005000e 0x172451c86550ca2) (w 0xbc4013830f00ee 0x13b4089887d01be 0x1c00d821b003a 0xcda003c09f000a))) (q (q (w 0x17c401786bd17ee 0x140038017010a 0x130a00dc0530b62 0xc417480e10d36) (w 0x174c2788d12803b 0x6c13281710b92 0x6e00280530b62 0x5c02981fd0255)) (q (w 0x15f41e2401b8036 0xba408d869b0746 0x760758031003a 0x11543fd84290821) (w 0xf1408d807501c2 0xc4075801d17ee 0x213a00ec0a3002e 0x29400e80218bee))))) (q (q (q (q (w 0x2142f881ad024e 0x16c412f8bb504e2 0x98400383f700a6 0x7f401180050036) (w 0x1a9c011401b80a6 0x14c2d881fd000a 0x335434d85ca803b 0x36ec0758035084a)) (q (w 0xe45f687b30fbe 0x5dc0188005000e 0x6c00181248047 0x17c40d6801d024e) (w 0x1400380530b62 0x94437401b810a 0x6e040801a803b 0x6b425f808f0019))) (q (q (w 0x6c03b824901b2 0xb5c35c4025800a 0x3e404b87c7004f 0x9c401080770492) (w 0x1c012800d017a 0x2b5a012c01b000a 0x2e404b80d10cc6 0xa61e18091035a)) (q (w 0x21dc438804f1041 0x3c443c84f110e6 0x1d2c0f4402b8086 0x91427681af05f2) (w 0x21a42b5840f02e6 0xa84069802b0322 0x2fb40d680f9012e 0xa402185b10492)))) (q (q (q (w 0x5c00d8005000e 0x13c40104029804a 0x9240d680f10043 0x1401480430b62) (w 0xb9c35c40298036 0xc404b802b85be 0x6c00380250052 0xa607c80d8804b)) (q (w 0xbe4024810301e5 0x1d2c434812b164e 0x6bc41a81e90f36 0x198c281886f1a32) (w 0x2e404b80d10542 0x92401480c1035a 0x140b080430b62 0xa601280170036))) (q (q (w 0x12fc6c3893509e1 0xbe1ac8377001a 0xe4c513830f195d 0x2c0d6824309da) (w 0x16c41248359005e 0x1c0f48765000a 0x34433185028017 0xa400d800b012e)) (q (w 0x2cc41b400b8086 0xd641f280210bb6 0x5c0148869012e 0x31a010c01b004a) (w 0x40c0958b270092 0xa8416382f90182 0x6bc0d6822f0042 0x1e6c3a5886f1a32)))))) (q (q (q (q (q (w 0x21a441a81e90016 0x1402185b10492 0x2e01280170036 0xac04b82dd004d) (w 0x2e00d80070016 0x74427402181ea 0x1405a802107ee 0xeda00ec00b0276)) (q (w 0x86438884f0a9e 0x10c09d88350f36 0x2c00e80b501ea 0x293403b8cdc8017) (w 0x5c402d401d83a2 0x8aa012ce1701e2 0xc52784f10622 0x25c15082f310f2))) (q (q (w 0x1d2c0d7886901f2 0x8bc34087d303d2 0x9468c81ad0262 0x16cc02185b10492) (w 0x7400580330d42 0xe00280070036 0x3d4436802d10e1 0x10c01288350f36)) (q (w 0x1b34001813b016a 0x1400d801d0016 0x36ec03280008007 0xe434c800d0fbe) (w 0x103a000c1770046 0xb5c17c811f0266 0x25c150803105b6 0x6bc4348177006a)))) (q (q (q (w 0x16c401980011a32 0x7a43a58131000a 0x6c00e800b0006 0x1ae2000c043000a) (w 0x1ecc3fa83331b0a 0xc00080b501ea 0x6c00e800b02ee 0x604f8005000e)) (q (w 0xfa406880d51d25 0x32a45058755170e 0x6b456c8e9f18e2 0x27c2d886b1021a) (w 0x283a001c0050086 0x10c00181ab0d46 0x1400380010bd2 0xf2c0a4819c8003))) (q (q (w 0x2dc322824501ee 0x4741868117022a 0x2ed44c1803b0662 0x10c2d88551002e) (w 0xf9c058809f09da 0x1c10d810f0656 0x25a001c001000a 0x4f4001806701f2)) (q (w 0x43c19583e70162 0x400280070436 0x1d844fc8ccc8007 0x174c00187f5072e) (w 0x27c02185b10aa2 0x13b41388331061e 0x43c19583e70162 0x4002821b000e))))) (q (q (q (q (w 0x2e044800c8007 0x24c005847d0fbd 0xc02b8331061e 0x1c087832b07ce) (w 0x2e00280010436 0x32fc08e801702b1 0xf9c00180570016 0x86c003810f0656)) (q (w 0x6b2001c0050002 0x2c4276800318e2 0x4f4087832b07ce 0x1400380010436) (w 0x8dc66781288003 0x11439480988007 0x96c1b483670dd2 0x9e44c683bb1a7e))) (q (q (w 0x268443a88690372 0x181434086df0eb6 0xfb477c886c800b 0xe9422d843d04b6) (w 0x1e9c4f582790f2e 0x21a443b81b913ce 0x1f143e989a110ea 0x1463186810dbe)) (q (w 0xa9418882f2800b 0x40028878800f 0x20840598872800b 0x379436d809b0b12) (w 0xc5402288370006 0x34fc12d83170716 0x6e40088279000e 0x21e4434860510ea)))) (q (q (q (w 0x1f4c3ad8c63136a 0x1bc436f89a10d02 0x2d42001c0010ace 0x96c1d2880308b6) (w 0x1e9c4f582790f2e 0x21d443b89e70372 0x1f143e989a10006 0x463186810dbe)) (q (w 0x1443c88690d9a 0x1abc1ee81fe8007 0x1d6c3f888550d5a 0xc4c17940058632) (w 0x11c51a400b854a 0x255430880130c52 0x116c46140118706 0x9c439786a90cbe))) (q (q (w 0x644bc886d05ee 0x4451b8015075e 0x19b400585d3055a 0x6e41d681b514aa) (w 0x28e443e887713ce 0x1bc436f893310ea 0x2e00085670fca 0x46001804310d2)) (q (w 0xe0c0f282010361 0x5c4de401592f2 0x24cc030845b1b5e 0x21d443b80010dbe) (w 0x1c144de401980f6 0x1884330848d1b5e 0x110421f886f0c16 0x33ec4368803171e)))))))) (q (q (q (q (q (q (w 0xf5c61280150032 0x279c1d68a550ba6 0x1f243f2887510ee 0x10c36f85671266) (w 0x44350863f0002 0x19ba008c8690006 0x1bc465982f709de 0x660dc87a70ace)) (q (w 0x25ec22b84871b75 0x64003801500f6 0x1e9c1eb886d074a 0x10c43b83ad0afe) (w 0x1b7c2b389330de2 0x1b3443488750372 0x18fc000801102ee 0x6e440740078006))) (q (q (w 0xeb42e987fe8023 0x21d436f893310ee 0xc021800b0002 0x9d41398e86802b) (w 0x2c350801513ce 0xc31f8007059a 0x6e402186df1266 0xe434800110ea)) (q (w 0x174c43e8bb9012d 0xeb400c86010542 0x21d443b81430bf6 0x159c49987e5002e) (w 0x6ac00080430dbe 0x21a43668033000e 0x1a1400240078006 0x21f43408c6704ea)))) (q (q (q (w 0x21e452780c2800b 0x10c00080030b66 0x18fc18d80048017 0x16c400185b30016) (w 0xe43480430002 0x64c0d78cfb0cfd 0x152002c001021e 0x1a041d4898d0fa6)) (q (w 0x64c439400b8d42 0x413c80af0df2 0x26bc3e9807d1042 0x7a434087810eca) (w 0x21b443c8877106a 0x28fa00ac0010086 0x37dc38c810f0f7a 0x31bc1b48367061e))) (q (q (w 0x159c3fb86a11b0e 0xe2473983ea8033 0x26045708b810d5a 0x1ce434087f1106a) (w 0x6e34281e90eca 0x265435e82ff07d1 0x17a403b85c91156 0x31ba00ec003002a)) (q (w 0xb6400d8d870aae 0x166200dc8351302 0x1d1c438814f1b5e 0x10c5e8801710ee) (w 0x7443e801b10e6 0x21b400a863f0b66 0x14a4224401b8002 0x21dc436801710e2))))) (q (q (q (q (w 0x11240c9898a803b 0x7400b88710042 0x20d43cd88770482 0x279c00c82771042) (w 0x10c436801b10ea 0xc00080150c7e 0xc3c367892c803b 0x6bc129810f12aa)) (q (w 0x1a3438c87bd1cd6 0x9cc2b387f70d42 0x462010c01904ea 0x64010801d04aa) (w 0x21dc4f38c630f8a 0xc00a863f0086 0x5600d88750002 0x33404e873d02bd))) (q (q (w 0x1a1439c80c90482 0x10c0f489e70eca 0x6c43a801510fa 0x5600182eb0002) (w 0x6e08785350d79 0x1dc2005c2790015 0x2d242a685df0a96 0xc8c51c8ccd172a)) (q (w 0x5c438800b10fa 0xea44c687d31002 0x21dc43c82790d02 0x2e02185b30002) (w 0x272200ec3f70029 0x2c7c53b86831316 0x5c05f8a0310e2 0x74631886f0016)))) (q (q (q (w 0x8e00a804310ee 0x120c427895308e9 0x41c4e488730a9e 0x28e400b8871094e) (w 0x1a04631802310fa 0x16cc005801d10de 0x10c43b80150876 0x80400983028017)) (q (w 0x16fc69f825b0bae 0xc2a009c2790b76 0x4c0d7810f07f2 0x4e6fb830f09ca) (w 0x19ac34186b91471 0x21bc00b8871094e 0x263418782d30026 0x279c21d88790752))) (q (q (w 0x1f943fb81e9135e 0x21dc00588750ace 0xc00a80010086 0x121c50f8f228027) (w 0xcac410803f035a 0x9c413b8121065e 0x2fd4004801b001a 0x18fc43a801f0032)) (q (w 0xdc4410400981fa 0x375c43989d718de 0x21f406482a1053a 0x21dc43a89e70012) (w 0x19ac0108a388013 0x21bc00b8871094e 0x1f94009863f0012 0x2c43a89e70ace)))))) (q (q (q (q (q (w 0xc00a804310ee 0xcc408740038002 0x1419887488013 0x142002c8790326) (w 0x2b641bf400b8116 0x18dc004400d890e 0x293a009c4871d56 0x1a043e98b070086)) (q (w 0x21e4439886d0002 0x10c5798876802b 0x42a00cc00104f2 0x4ec037887106e6) (w 0x53200dc6cd0066 0x7600481af0f4e 0x18c200fc00710ea 0x192c5f7858d0c56))) (q (q (w 0x162c75b84508043 0xfb4025802108b6 0x18144c586490a5a 0x1e6c3c8827910e6) (w 0x1a043e988351302 0x21c4253843b0002 0x8600186cd002e 0x213407983fb0a55)) (q (w 0x37ac08081030b0e 0x2c26b83a509f6 0x21a401085b110ee 0x1e4443981831b76) (w 0x129c00088350f36 0xc366801710e2 0x31b4219825a8017 0x262c2c581af0a5a)))) (q (q (q (w 0x129c00580190012 0x62c3ef801710e2 0x1e6c3c8827910e6 0x40f489af106a) (w 0x2e21d80030d9a 0x28e443b80170819 0x21cc00a800b0086 0x7c11c400b90f2)) (q (w 0x1b343ec88030036 0xc3ef87b310e6 0x31b200ac00b0002 0x2d9c04185870202) (w 0x4140228871001e 0x25e4008813b00de 0x62c3d98869000e 0x1e6c3c8827910e6))) (q (q (w 0x1b340008879106a 0x10ec00588750006 0x256477a400f802a 0x2405d85ed0bd6) (w 0x1ecc6dd81770662 0x3c13f806b0fbe 0xc000800b002a 0x1dc455400990e6)) (q (w 0x5c28f88708017 0x21f4287866f0716 0x1b34019800b001f 0x46641866e8017) (w 0x1b34005800d001d 0xc3ef8dbb10e6 0x5c085400b8012 0x1c00e887d0a1e))))) (q (q (q (q (w 0x21cc01988030036 0x2c43a87df0f66 0x182006c0030d9a 0x10c0498877143e) (w 0x1f7c3d98013000e 0x2c43a85670fee 0x2400684870002 0x42003c0031b76)) (q (w 0x1c43e850f00c6 0x1b34439800b001a 0x2cc43f40078006 0x116c07f40098fea) (w 0x64c2cf8cfb1992 0x9e400381770012 0x7a44d788350f02 0x443c86810fa6))) (q (q (w 0x23ca005c86d0006 0x28e41b586d90ab6 0x7a43b28279109e 0x434088010fa6) (w 0x18ac325400d90fa 0x1c5c389876b08be 0x24a406d84f6801f 0x3c28584a30cde)) (q (w 0x20d43c887110e7a 0x2a007c6810fa6 0x2e00180070072 0x64c002848510d1) (w 0x632002c0010012 0x340b08a39001e 0x17541d981210c2e 0x21b4002887d0142)))) (q (w 0x26bc13c80070b02 0x1b34000887903d2 0xe400588750006 0x1c0cf80070006) (w 0x4f800302ee 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h55 h59 h79 h95 h96 h108 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,Z1880,(R Z2697 u114 114)⟩,⟨⟨Z319,Z4023,Z319,Z319⟩,(R u32 Z1199 32),Z2044,(R Z2962 u123 123)⟩,⟨Z528,Z1381,(R (R Z2218 u108 108) u111 111),Z3427⟩,⟨Z792,(R u63 Z1568 63),Z2435,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3897 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R u34 Z1922 34),Z2753⟩,⟨⟨Z379,Z4056,Z379,Z379⟩,Z1235,Z2065,Z3071⟩,⟨Z565,(R u32 Z1411 32),Z2243,Z3496⟩,⟨(R u18 Z891 18),(R u98 Z1739 98),(R (R Z2487 u108 108) u128 128),Z3759⟩⟩,⟨⟨⟨Z194,Z3930,Z194,Z194⟩,(R u82 Z1109 82),Z1971,Z2872⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,Z1274,Z2109,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z628,Z1464,Z2329,Z3561⟩,⟨(R Z941 u17 17),Z1781,Z2623,Z3800⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3957,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,Z2016,(R Z2911 u128 128)⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,(R u82 Z1328 82),(R u98 Z2163 98),Z3317⟩,⟨Z671,(R u62 (R u32 Z1504 32) 62),Z2357,Z3617⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),Z2665,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1892,Z2710⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,Z1211,Z2051,Z2969⟩,⟨Z541,(R Z1391 u123 123),Z2224,Z3446⟩,⟨(R u32 Z796 32),(R u32 Z1617 32),Z2450,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1072 u81 81),(R u98 Z1937 98),(R u62 Z2762 62)⟩,⟨⟨Z387,Z4062,Z387,Z387⟩,Z1247,Z2077,Z3091⟩,⟨Z599,Z1423,Z2283,Z3517⟩,⟨(R u82 Z907 82),Z1754,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3764⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3936,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R Z1984 u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4124,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1286 u81 81),(R Z2115 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z640 u15 15),(R Z1473 u61 61),Z2333,Z3577⟩,⟨Z951,Z1792,(R (R Z2642 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨Z277,(R (R Z3964 u15 15) u79 79),Z277,Z277⟩,(R (R Z1177 u95 95) u119 119),Z2021,Z2922⟩,⟨⟨Z489,Z4159,Z489,Z489⟩,Z1337,Z2174,Z3323⟩,⟨Z716,(R u62 (R u32 Z1515 32) 62),Z2368,Z3632⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),Z2678,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1048 u17 17),(R Z1903 u97 97),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z345,Z4041,Z345,Z345⟩,Z1218,Z2055,(R u62 Z2978 62)⟩,⟨Z548,(R u32 Z1395 32),Z2230,Z3469⟩,⟨Z816,(R (R u32 Z1628 32) u64 64),(R Z2459 u64 64),Z3722⟩⟩,⟨⟨⟨Z172,Z3913,Z172,Z172⟩,(R u18 Z1077 18),(R u98 Z1944 98),Z2782⟩,⟨⟨Z398,Z4105,Z398,Z398⟩,(R Z1256 u17 17),Z2091,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z613 u108 108),Z1430,(R Z2302 u61 61),Z3536⟩,⟨Z922,Z1766,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3944,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,(R (R Z2005 u111 111) u119 119),Z2898⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),(R u34 Z2128 34),(R u62 Z3196 62)⟩,⟨Z653,(R u125 Z1491 125),(R u62 Z2341 62),Z3591⟩,⟨Z962,Z1799,(R (R Z2646 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨Z289,(R (R Z3971 u15 15) u79 79),Z289,Z289⟩,Z1182,Z2029,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z498,Z4165,Z498,Z498⟩,Z1355,Z2181,Z3333⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),(R Z2379 u126 126),Z3641⟩,⟨(R u82 Z1007 82),Z1855,Z2682,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,(R u34 Z1911 34),(R u125 Z2744 125)⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,(R Z1230 u96 96),Z2059,Z3001⟩,⟨(R Z560 u79 79),(R u32 Z1401 32),Z2236,Z3488⟩,⟨(R (R Z826 u79 79) u96 96),(R (R u32 Z1632 32) u64 64),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3735⟩⟩,⟨⟨⟨Z186,Z3923,Z186,Z186⟩,(R u18 Z1087 18),Z1955,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z402,Z4112,Z402,Z402⟩,Z1264,Z2100,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z617 u108 108),(R Z1442 u96 96),(R u125 Z2319 125),Z3543⟩,⟨Z935,Z1777,(R (R Z2615 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3951,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1153 u55 55),(R (R Z2010 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),(R u98 Z2151 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R Z666 u79 79),Z1500,(R u62 Z2345 62),Z3613⟩,⟨(R Z967 u81 81),(R u34 Z1810 34),Z2654,Z3829⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z3977 u15 15) u79 79),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1191 32),Z2040,Z2947⟩,⟨(R Z510 u66 66),(R Z1367 u59 59),(R Z2195 u59 59),Z3341⟩,⟨Z788,(R u63 (R u32 Z1557 32) 63),(R u63 Z2390 63),Z3680⟩,⟨(R u82 Z1012 82),Z1868,Z2693,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1032,Z1881,(R Z2699 u114 114)⟩,⟨⟨(R Z322 u15 15),Z4025,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u32 Z1200 32),Z2045,Z2965⟩,⟨Z532,(R Z1388 u95 95),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3428⟩,⟨(R u32 Z793 32),(R u63 Z1571 63),Z2440,Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,(R u34 Z1923 34),(R u62 Z2755 62)⟩,⟨⟨Z383,Z4059,Z383,Z383⟩,Z1236,Z2067,Z3085⟩,⟨Z585,(R u32 Z1412 32),Z2247,Z3498⟩,⟨(R u18 Z894 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3760⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3931,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),(R Z1979 u55 55),Z2875⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,(R Z2111 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z637,(R Z1469 u61 61),Z2330,Z3572⟩,⟨Z948,Z1789,Z2624,Z3801⟩⟩,⟨⟨⟨Z244,Z3958,Z244,Z244⟩,Z1161,Z2017,Z2912⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,(R u82 Z1329 82),(R Z2166 u108 108),Z3318⟩,⟨Z694,(R u62 Z1507 62),Z2359,Z3618⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),(R Z2670 u50 50),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z1893,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z333,Z4038,Z333,Z333⟩,Z1212,Z2052,(R u62 Z2971 62)⟩,⟨Z542,(R (R Z1392 u95 95) u123 123),Z2226,Z3447⟩,⟨(R u32 Z797 32),(R u32 Z1618 32),Z2453,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1074 u81 81),(R u98 Z1938 98),(R u62 Z2767 62)⟩,⟨⟨Z391,Z4063,Z391,Z391⟩,Z1248,Z2080,(R (R Z3092 u59 59) u64 64)⟩,⟨Z605,Z1424,(R Z2297 u61 61),Z3521⟩,⟨(R u82 Z910 82),Z1763,Z2525,Z3765⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3937,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),Z1985,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4127,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1287 u81 81),(R Z2116 u97 97),(R (R u125 Z3175 125) u126 126)⟩,⟨Z650,(R u125 Z1480 125),(R u62 Z2335 62),Z3579⟩,⟨Z952,(R Z1794 u97 97),(R Z2643 u119 119),Z3809⟩⟩,⟨⟨⟨Z281,(R (R Z3965 u15 15) u79 79),Z281,Z281⟩,(R (R Z1179 u95 95) u119 119),Z2025,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,Z1341,Z2175,Z3325⟩,⟨Z718,(R u62 (R u32 Z1516 32) 62),Z2370,Z3633⟩,⟨(R u82 Z998 82),(R Z1850 u108 108),Z2679,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,Z1905,(R u125 Z2735 125)⟩,⟨⟨(R Z347 u79 79),Z4044,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1224,Z2056,(R Z2989 u50 50)⟩,⟨Z554,Z1398,Z2231,Z3471⟩,⟨Z818,(R (R u32 Z1629 32) u64 64),(R Z2460 u64 64),Z3724⟩⟩,⟨⟨⟨Z176,Z3914,Z176,Z176⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z2783⟩,⟨⟨Z399,Z4108,Z399,Z399⟩,(R Z1259 u17 17),Z2093,Z3112⟩,⟨(R Z614 u108 108),Z1436,Z2307,Z3538⟩,⟨Z924,(R Z1768 u33 33),Z2594,Z3786⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3945,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1130,(R Z2006 u111 111),Z2901⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),(R u34 Z2131 34),(R u62 Z3197 62)⟩,⟨Z654,(R u125 Z1492 125),Z2342,Z3594⟩,⟨Z963,(R u34 Z1800 34),Z2647,Z3826⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z3972 u15 15) u79 79),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1184 32),Z2031,(R u125 Z2943 125)⟩,⟨Z501,(R Z1363 u59 59),Z2183,Z3335⟩,⟨Z722,(R (R Z1549 u96 96) u126 126),(R Z2380 u126 126),Z3642⟩,⟨(R u82 Z1009 82),Z1860,Z2690,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1059,(R u34 Z1912 34),Z2745⟩,⟨⟨Z362,Z4053,Z362,Z362⟩,(R Z1232 u96 96),Z2060,Z3007⟩,⟨(R Z561 u79 79),Z1404,Z2240,Z3489⟩,⟨(R (R Z827 u79 79) u96 96),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3739⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3924,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1094 18),Z1958,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,Z1265,Z2102,(R (R Z3121 u108 108) u123 123)⟩,⟨Z618,(R Z1446 u96 96),(R u125 Z2321 125),Z3546⟩,⟨Z936,Z1778,(R (R Z2616 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3952,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1154 u55 55),Z2011,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),(R u98 Z2152 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R Z667 u79 79),(R u32 Z1501 32),(R u62 Z2348 62),Z3614⟩,⟨(R Z969 u81 81),(R u34 Z1811 34),Z2655,Z3830⟩⟩,⟨⟨⟨Z300,(R (R Z3978 u15 15) u79 79),Z300,Z300⟩,Z1192,Z2041,Z2948⟩,⟨Z512,Z1369,(R Z2196 u59 59),Z3385⟩,⟨(R u32 Z789 32),(R u63 (R u32 Z1560 32) 63),(R u63 Z2394 63),Z3682⟩,⟨Z1021,Z1872,(R Z2694 u114 114),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3875,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1037,Z1882,Z2700⟩,⟨⟨Z329,Z4030,Z329,Z329⟩,(R u32 Z1202 32),Z2046,(R u62 Z2966 62)⟩,⟨(R Z533 u15 15),(R (R Z1389 u95 95) u123 123),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3441⟩,⟨(R u32 Z794 32),(R u32 Z1607 32),Z2446,Z3697⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1070 u81 81),(R u98 Z1932 98),Z2757⟩,⟨⟨Z384,Z4060,Z384,Z384⟩,Z1239,Z2070,Z3086⟩,⟨Z593,(R u32 Z1413 32),Z2276,Z3500⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1746,Z2499,Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3934,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1114 82),(R Z1982 u55 55),Z2878⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1282 u81 81),(R Z2112 u97 97),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z638,(R Z1470 u61 61),Z2331,Z3574⟩,⟨Z949,Z1790,Z2630,Z3803⟩⟩,⟨⟨⟨Z275,Z3959,Z275,Z275⟩,Z1167,Z2019,Z2920⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,(R u82 Z1331 82),Z2170,Z3319⟩,⟨Z695,(R u62 Z1510 62),Z2362,Z3619⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),(R Z2671 u50 50),Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3879,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1044 u17 17),Z1894,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z336,Z4039,Z336,Z336⟩,Z1214,Z2053,(R u62 Z2972 62)⟩,⟨Z546,(R (R Z1393 u95 95) u123 123),Z2228,Z3456⟩,⟨(R Z799 u15 15),(R u32 Z1620 32),(R Z2456 u64 64),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1075 u81 81),(R u98 Z1942 98),(R u62 Z2768 62)⟩,⟨⟨Z395,Z4103,Z395,Z395⟩,Z1251,Z2083,(R (R Z3093 u59 59) u64 64)⟩,⟨Z608,Z1428,(R Z2299 u61 61),Z3524⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1764,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3938,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),Z1991,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R u34 Z2122 34),(R u62 Z3194 62)⟩,⟨Z651,(R u125 Z1482 125),(R u62 Z2337 62),Z3582⟩,⟨Z960,(R Z1795 u97 97),(R Z2644 u123 123),Z3813⟩⟩,⟨⟨⟨Z287,(R (R Z3969 u15 15) u79 79),Z287,Z287⟩,(R (R Z1180 u95 95) u119 119),Z2026,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z492,Z4162,Z492,Z492⟩,Z1343,Z2177,Z3328⟩,⟨Z719,Z1532,(R Z2376 u126 126),Z3635⟩,⟨(R u82 Z999 82),Z1852,Z2680,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,(R u34 Z1906 34),Z2736⟩,⟨⟨(R Z348 u79 79),Z4045,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1227,Z2057,Z2994⟩,⟨Z558,(R u32 Z1399 32),Z2233,Z3473⟩,⟨Z821,(R (R u32 Z1630 32) u64 64),(R Z2461 u64 64),Z3726⟩⟩,⟨⟨⟨Z184,Z3916,Z184,Z184⟩,(R u18 Z1082 18),(R u98 Z1949 98),Z2795⟩,⟨⟨Z400,Z4109,Z400,Z400⟩,(R Z1260 u17 17),Z2094,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R Z615 u108 108),Z1440,(R u125 Z2308 125),Z3539⟩,⟨Z926,(R Z1769 u33 33),Z2598,Z3787⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3949,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1132,(R (R Z2008 u111 111) u119 119),Z2904⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z663,(R u125 Z1493 125),(R u62 Z2343 62),Z3595⟩,⟨(R Z964 u81 81),(R u34 Z1801 34),Z2652,Z3827⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z3975 u15 15) u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1187 32),Z2033,(R u125 Z2945 125)⟩,⟨Z504,(R Z1364 u59 59),(R Z2191 u59 59),Z3337⟩,⟨Z723,(R (R Z1550 u96 96) u126 126),(R u63 Z2385 63),Z3644⟩,⟨(R u82 Z1010 82),Z1866,Z2691,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u34 Z1916 34),(R u125 Z2746 125)⟩,⟨⟨Z363,Z4054,Z363,Z363⟩,(R Z1233 u96 96),Z2063,(R (R Z3012 u114 114) u126 126)⟩,⟨(R Z563 u79 79),(R u32 Z1406 32),Z2241,Z3491⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1735 98),(R (R Z2485 u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3928,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),Z1959,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z404,Z4115,Z404,Z404⟩,Z1267,Z2103,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z624,Z1447,(R u125 Z2322 125),Z3553⟩,⟨Z937,Z1779,(R (R Z2619 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3955,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1155 u55 55),Z2013,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),(R u98 Z2160 98),(R u63 Z3246 63)⟩,⟨(R Z668 u79 79),(R u32 Z1502 32),(R u62 Z2349 62),Z3615⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),Z2656,Z3831⟩⟩,⟨⟨⟨Z310,(R (R Z3979 u15 15) u79 79),Z310,Z310⟩,(R u32 Z1196 32),Z2042,(R u125 Z2957 125)⟩,⟨Z521,Z1370,Z2211,Z3397⟩,⟨Z790,(R u63 (R u32 Z1562 32) 63),(R u63 Z2396 63),Z3683⟩,⟨Z1023,(R Z1875 u33 33),(R Z2695 u114 114),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,Z1887,Z2706⟩,⟨⟨Z330,Z4032,Z330,Z330⟩,Z1205,Z2047,Z2968⟩,⟨(R Z534 u15 15),(R (R Z1390 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨Z795,(R u32 Z1611 32),Z2448,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1071 u81 81),(R u98 Z1936 98),(R u62 Z2761 62)⟩,⟨⟨Z385,Z4061,Z385,Z385⟩,Z1242,Z2076,Z3087⟩,⟨Z597,Z1418,Z2281,Z3505⟩,⟨(R u82 Z906 82),Z1751,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3935,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R Z1983 u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1285 u81 81),(R Z2114 u97 97),(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z639 u15 15),(R Z1471 u61 61),(R u62 Z2332 62),Z3575⟩,⟨Z950,Z1791,(R (R Z2641 u119 119) u123 123),Z3805⟩⟩,⟨⟨⟨Z276,(R (R Z3963 u15 15) u79 79),Z276,Z276⟩,(R Z1176 u95 95),Z2020,Z2921⟩,⟨⟨Z488,Z4158,Z488,Z488⟩,(R u82 Z1332 82),Z2171,Z3321⟩,⟨Z715,(R u62 (R u32 Z1513 32) 62),Z2364,Z3620⟩,⟨(R u18 Z985 18),(R u98 Z1838 98),(R Z2673 u50 50),Z3839⟩⟩⟩,⟨⟨⟨⟨Z88,Z3880,Z88,Z88⟩,(R Z1046 u17 17),(R Z1901 u97 97),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z342,Z4040,Z342,Z342⟩,Z1215,Z2054,(R u62 Z2977 62)⟩,⟨Z547,Z1394,Z2229,Z3458⟩,⟨Z814,(R u32 Z1623 32),(R Z2458 u64 64),Z3721⟩⟩,⟨⟨⟨Z139,Z3912,Z139,Z139⟩,Z1076,(R u98 Z1943 98),(R Z2776 u50 50)⟩,⟨⟨Z397,Z4104,Z397,Z397⟩,Z1254,(R Z2089 u33 33),(R (R Z3094 u59 59) u64 64)⟩,⟨Z612,Z1429,(R Z2300 u61 61),Z3525⟩,⟨Z917,Z1765,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3940 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1126,Z1997,Z2897⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),(R u34 Z2126 34),(R u62 Z3195 62)⟩,⟨Z652,(R u125 Z1483 125),(R u62 Z2339 62),Z3589⟩,⟨Z961,(R Z1796 u97 97),(R (R Z2645 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨Z288,(R (R Z3970 u15 15) u79 79),Z288,Z288⟩,(R (R Z1181 u95 95) u119 119),Z2028,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,Z1344,Z2179,Z3331⟩,⟨Z720,Z1534,(R Z2378 u126 126),Z3639⟩,⟨(R u82 Z1000 82),Z1854,Z2681,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R u34 Z1910 34),(R u125 Z2743 125)⟩,⟨⟨(R Z352 u79 79),Z4046,(R Z352 u79 79),(R Z352 u79 79)⟩,(R Z1229 u96 96),Z2058,Z2995⟩,⟨(R Z559 u79 79),(R u32 Z1400 32),Z2235,Z3475⟩,⟨(R (R Z824 u79 79) u96 96),(R (R u32 Z1631 32) u64 64),Z2476,Z3733⟩⟩,⟨⟨⟨Z185,(R (R Z3919 u15 15) u79 79),Z185,Z185⟩,(R u18 Z1083 18),(R u98 Z1950 98),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z401,Z4111,Z401,Z401⟩,Z1262,Z2097,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z616 u108 108),(R Z1441 u96 96),(R u125 Z2310 125),Z3540⟩,⟨Z934,(R Z1770 u33 33),Z2604,Z3789⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3950,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1151 u55 55),(R (R Z2009 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),(R u98 Z2148 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z664,(R Z1494 u95 95),Z2344,Z3596⟩,⟨(R Z966 u81 81),(R u34 Z1802 34),Z2653,Z3828⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z3976 u15 15) u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1190 32),Z2039,Z2946⟩,⟨(R Z509 u66 66),(R Z1366 u59 59),(R Z2193 u59 59),Z3339⟩,⟨Z777,(R (R Z1552 u96 96) u126 126),(R u63 Z2388 63),Z3661⟩,⟨(R u82 Z1011 82),Z1867,Z2692,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,(R u34 Z1917 34),(R Z2749 u119 119)⟩,⟨⟨Z373,Z4055,Z373,Z373⟩,(R Z1234 u96 96),Z2064,(R (R Z3016 u114 114) u126 126)⟩,⟨(R Z564 u79 79),(R u32 Z1407 32),Z2242,Z3495⟩,⟨(R u18 Z890 18),(R u98 Z1736 98),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3929,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),Z1965,Z2859⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,Z1273,Z2106,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z626,Z1452,(R Z2324 u111 111),Z3560⟩,⟨(R Z940 u17 17),Z1780,(R (R Z2620 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3956,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1156,Z2014,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4153,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),(R u98 Z2161 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R Z670 u79 79),(R u32 Z1503 32),Z2356,Z3616⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),Z2664,Z3832⟩⟩,⟨⟨⟨Z316,Z4018,Z316,Z316⟩,(R u32 Z1197 32),Z2043,Z2958⟩,⟨Z522,Z1375,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3424⟩,⟨(R u32 Z791 32),(R u63 Z1566 63),(R u63 Z2399 63),Z3684⟩,⟨Z1025,(R Z1877 u33 33),(R Z2696 u114 114),Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
