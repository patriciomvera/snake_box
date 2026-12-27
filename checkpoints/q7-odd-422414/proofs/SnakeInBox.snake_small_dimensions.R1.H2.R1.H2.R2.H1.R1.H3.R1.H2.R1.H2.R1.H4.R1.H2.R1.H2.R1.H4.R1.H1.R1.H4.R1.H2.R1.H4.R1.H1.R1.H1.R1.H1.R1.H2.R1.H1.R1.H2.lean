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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456320278586) (lf 90119) (lf 90119)) (lf 3020251149) (lf 114912858300615) (lf 16443662515)) (node (lf 9961593089371192508422) (lf 11289920813158069854226) (lf 1810645) (lf 3244315)) (node (lf 819738705199775878) (lf 1116994424628740264) (lf 6510321693) (lf 3424599)) (node (lf 30239724216359) (lf 127008023109831) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 10134610055) (lf 123159932829786) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 53331750363153) (lf 136905641074869)) (node (lf 97317584773263) (lf 12416622771) (lf 118211594469526) (lf 3162411)) (node (lf 50031738707987) (lf 846779546229620890) (lf 6376087631) (lf 3309923)) (node (lf 127005338427527) (lf 15638077641) (lf 1630362445917274154) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 136355548954736) (lf 2885902347) (lf 2885902347)) (lf 3288719405) (lf 123709085524113) (lf 1990875)) (node (lf 10403094675) (lf 11437260579666835947542) (lf 16711753881) (lf 3522871)) (node (lf 121508719730843) (lf 516143) (lf 194620672491619) (lf 3539307)) (node (lf 12416589993) (lf 129206509461643) (lf 13429734148749316948012) (lf 113260167282716))) (node (node (lf 95117487743115) (lf 132503030833297) (lf 133605092925651) (lf 3187075)) (node (lf 117110136348821) (lf 3825655849) (lf 14698569931) (lf 3227973)) (node (lf 6509830169) (lf 1679561) (lf 127558852821158) (lf 3252619)) (node (lf 10994736881380184383498) (lf 14832771277) (lf 132506789224625) (lf 1966192)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 936862535504150670) (lf 1099011914909499570)) (node (lf 113809185431687) (lf 102816485367955) (lf 14832803989) (lf 3178785)) (node (lf 963870385950048390) (lf 1531963) (lf 123709890977997) (lf 3359067)) (node (lf 56628540203047) (lf 963883583378350214) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 13355901063) (lf 128657893703776) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899641358) (lf 132505178595533) (lf 2039929)) (node (lf 7674566190327676371080) (lf 12685090997) (lf 15101255881) (lf 3359023)) (node (lf 102814874558611) (lf 4094124061) (lf 1585320401457348688) (lf 3424615)) (node (lf 1035927981128999046) (lf 58829174317131) (lf 130307900137643) (lf 102264782405656))) (node (node (lf 10403029131) (lf 62125695688721) (lf 8855446076609772716176) (lf 1794235)) (node (lf 14161207443) (lf 101717107957911) (lf 1794139) (lf 3506491)) (node (lf 8117414157133615939724) (lf 4228358201) (lf 15705358563) (lf 3441009)) (node (lf 15637881001) (lf 1679437) (lf 131957302050988) (lf 128653330300956))) (node (node (lf 112710479126669) (lf 1080961229026328720) (lf 120410953375891) (lf 3293443)) (node (lf 47830433718279) (lf 3825639449) (lf 1810525) (lf 3211591)) (node (lf 123705863938201) (lf 1630279) (lf 1908841) (lf 3449251)) (node (lf 102815948431499) (lf 14832738445) (lf 132506990543024) (lf 131953073193006)))) (node (node (node (node (lf 1543626759) (lf 126457662455886) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 1712209) (lf 66528306159669)) (node (lf 783705509597364358) (lf 133602945163411) (lf 1540282755446358086) (lf 3178789)) (node (lf 10805780631) (lf 11584834534455804051482) (lf 123709890928797) (lf 3318163)) (node (lf 10847144912192706764806) (lf 5436416071) (lf 1080992019110232232) (lf 95667175669776))) (node (node (node (lf 92919001325703) (lf 128658296356966) (lf 92919001325703) (lf 92919001325703)) (lf 97318524477583) (lf 114912858284177) (lf 206716307144760)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 14430052505) (lf 3522863)) (node (lf 120409073868947) (lf 499765) (lf 1585320401323032608) (lf 3211625)) (node (lf 7046766631) (lf 12175328513094859710474) (lf 1062978719843958954) (lf 126454038577176))) (node (node (lf 11476787339) (lf 7583703081) (lf 63228026200147) (lf 7852499005)) (node (lf 7748434236364146507923) (lf 101167352135846) (lf 51133398278171) (lf 3408193)) (node (lf 18143888220177) (lf 4094042145) (lf 57731273482279) (lf 3359091)) (node (lf 58827026571307) (lf 5167996941) (lf 62129722695729) (lf 1490998))) (node (node (lf 918820095555379338) (lf 32439284441139) (lf 981902380739747986) (lf 3514795)) (node (lf 10256632912558071889926) (lf 101717107974297) (lf 53332555816989) (lf 3457359)) (node (lf 123156108083344) (lf 56630151012359) (lf 66527500755017) (lf 3219847)) (node (lf 129205167022219) (lf 44535523139655) (lf 64329148555347) (lf 123157516910646)))) (node (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 62128917192783) (lf 8121131061)) (node (lf 44532435656719) (lf 3825639475) (lf 12617996332616565440534) (lf 3326245)) (node (lf 12416458905) (lf 12685107371) (lf 6510338139) (lf 3490145)) (node (lf 100616656707719) (lf 1646791) (lf 59930565173323) (lf 123154966773776))) (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 96768768688270) (lf 132506252353741) (lf 16712114361)) (node (lf 5570224147) (lf 31339772796967) (lf 16711852185) (lf 3326259)) (node (lf 981886983751221386) (lf 103916399599773) (lf 15101206689) (lf 3391851)) (node (lf 11879653543) (lf 120410282221707) (lf 7315742797) (lf 136349643374616))) (node (node (lf 13624500363) (lf 132503030849709) (lf 12470404365078758055954) (lf 208914457788476)) (node (lf 99516339626131) (lf 100617260679318) (lf 12765570287405265141786) (lf 3522881)) (node (lf 53328528777233) (lf 1441185969645944864) (lf 1612345848116068390) (lf 3506547)) (node (lf 58827026554891) (lf 14027432139) (lf 1657386792527921200) (lf 1785946))) (node (node (lf 1171471) (lf 63225878470707) (lf 5704933397) (lf 3211543)) (node (lf 118207768879239) (lf 136901614297241) (lf 6510321749) (lf 3162451)) (node (lf 1482921) (lf 118211393167559) (lf 13282160193960348811304) (lf 3441021)) (node (lf 1053944578930204810) (lf 12322848423588720623686) (lf 1666395641519816754) (lf 136351656640566))))) (node (node (node (node (node (lf 155659) (lf 128655343566906) (lf 155659) (lf 155659)) (lf 7315234859) (lf 114912858267791) (lf 16309313747)) (node (lf 96216999387275) (lf 102816619602099) (lf 2007253) (lf 3277083)) (node (lf 963853893275631750) (lf 1116994424628740248) (lf 6241820701) (lf 3473751)) (node (lf 56628003282983) (lf 118211393151111) (lf 132506789404841) (lf 3408255))) (node (node (node (lf 11208351879) (lf 126458467762266) (lf 11208351879) (lf 11208351879)) (lf 26941189349391) (lf 62128917192721) (lf 136355885498580)) (node (lf 114910844559501) (lf 12685058227) (lf 15101255893) (lf 3244331)) (node (lf 50031738707979) (lf 1548349) (lf 6376054863) (lf 3342691)) (node (lf 127005875298439) (lf 1908937) (lf 1630361895557480490) (lf 136349106503696))) (node (node (lf 5033385995) (lf 3288719401) (lf 132505178546321) (lf 1990843)) (node (lf 12013707411) (lf 11437260579666835849238) (lf 1117015867253227720) (lf 3359035)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 194621209362531) (lf 3309933)) (node (lf 11879653513) (lf 1053955576194228362) (lf 132507057873101) (lf 119857237147676))) (node (node (lf 112709673787531) (lf 132503030800529) (lf 120410819158163) (lf 3195139)) (node (lf 954848893111279762) (lf 3825655833) (lf 14698569883) (lf 3293509)) (node (lf 6509830161) (lf 1745097) (lf 1044962122311188646) (lf 3375481)) (node (lf 102816082665643) (lf 15906513101) (lf 132506990739664) (lf 1982578)))) (node (node (node (node (lf 1204363) (lf 117661569302606) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 114363102478478) (lf 2007157)) (node (lf 113811198713999) (lf 133602810945683) (lf 1761367) (lf 3244321)) (node (lf 1253401) (lf 33539064487979) (lf 123709890977949) (lf 3391835)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 11142112669538808283150) (lf 114912858316945) (lf 66528306077753)) (node (lf 7674638247921714299016) (lf 12416622741) (lf 16711950551) (lf 3408175)) (node (lf 120407060603027) (lf 499771) (lf 1585320401457348640) (lf 3457383)) (node (lf 1035927981531652230) (lf 58829979639883) (lf 15772442795) (lf 113259898847256))) (node (node (lf 11476770955) (lf 3288702993) (lf 1728595) (lf 133056612221114)) (node (lf 12013756563) (lf 101717107859607) (lf 52233044189267) (lf 3522875)) (node (lf 8117414155484147122316) (lf 4228325425) (lf 16242229475) (lf 3457393)) (node (lf 8560118009301034123400) (lf 5436448843) (lf 130307833036972) (lf 131951865233436))) (node (node (lf 112711552868493) (lf 1080961229026295952) (lf 133605092909203) (lf 3350935)) (node (lf 47832447000599) (lf 8120639541) (lf 53332555817045) (lf 3162443)) (node (lf 123705863938193) (lf 47834058006599) (lf 66528037642343) (lf 3473785)) (node (lf 102816082649227) (lf 15906480269) (lf 132506722107568) (lf 102266795671606)))) (node (node (node (node (lf 2617368583) (lf 128656685744206) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 62127843434573) (lf 7852679253)) (node (lf 927820697673220230) (lf 1089971177462849682) (lf 1540282755446358038) (lf 3195173)) (node (lf 10268893321) (lf 11584834534455803985946) (lf 123709890863261) (lf 3375457)) (node (lf 100617059377319) (lf 7047028807) (lf 1117020816129196200) (lf 100065222246416))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 96218744414351) (lf 132506252353743) (lf 206716307046456)) (node (lf 1204243) (lf 16443154581) (lf 16711868569) (lf 3211569)) (node (lf 120409073868939) (lf 499757) (lf 15101305041) (lf 3309929)) (node (lf 3825606697) (lf 120410416455883) (lf 1941613) (lf 128653061865496))) (node (node (lf 13624270987) (lf 7583703057) (lf 63228026216531) (lf 208914994790492)) (node (lf 46732801187861) (lf 101167352135830) (lf 12765570287955625001034) (lf 3440961)) (node (lf 2214830105) (lf 3825606689) (lf 57731273252903) (lf 3391859)) (node (lf 58827831877675) (lf 6241787981) (lf 62129722499121) (lf 1523770))) (node (node (lf 918828891648401546) (lf 63225610018867) (lf 1089988771796639890) (lf 3547567)) (node (lf 100615582834835) (lf 136901614297269) (lf 6241869909) (lf 3490127)) (node (lf 434217) (lf 56630687883271) (lf 66527500754985) (lf 3375485)) (node (lf 837765199746654346) (lf 44535523106831) (lf 64329148555315) (lf 126456051843126)))) (node (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 53331750412305) (lf 13724918087124272185396)) (node (lf 44533509398543) (lf 7852171315) (lf 14430134471) (lf 3162407)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 6510338135) (lf 3514795)) (node (lf 127005875314855) (lf 15638012103) (lf 59930564976683) (lf 126453501706256))) (node (node (node (lf 1812062219) (lf 133056611369066) (lf 1812062219) (lf 1812062219)) (lf 96768768655502) (lf 123709085556881) (lf 16712016057)) (node (lf 3422773267) (lf 31339772796951) (lf 16711950537) (lf 3359031)) (node (lf 1286173) (lf 103916332548268) (lf 123709823778976) (lf 3441003)) (node (lf 12416524455) (lf 129206375243915) (lf 7315742765) (lf 1277980))) (node (node (lf 7453250302387237781643) (lf 97318524493969) (lf 12470512451469814947858) (lf 778303)) (node (lf 117108525670547) (lf 1515577) (lf 14832853203) (lf 3547567)) (node (lf 6509830173) (lf 1441185969377509408) (lf 1612345298024710182) (lf 3539315)) (node (lf 58827831861259) (lf 14832738507) (lf 1657386792527724592) (lf 1835104))) (node (node (lf 43433863553039) (lf 63225610002451) (lf 7852499029) (lf 3277079)) (node (lf 118209782161559) (lf 136901614280857) (lf 53332555767837) (lf 3293523)) (node (lf 1482925) (lf 127007486189767) (lf 13282196222757367775272) (lf 3506557)) (node (lf 1417261) (lf 12322848423588720623630) (lf 1666395641519685682) (lf 113262180548666))))) (node (node (node (node (node (lf 141838208024582) (lf 131953878499386) (lf 141838208024582) (lf 141838208024582)) (lf 4094042157) (lf 113813078204559) (lf 16309182643)) (node (lf 113809185431691) (lf 100617462112403) (lf 1745045) (lf 3293467)) (node (lf 963870386017198226) (lf 1116994424628641944) (lf 6241755165) (lf 3490135)) (node (lf 56628540153895) (lf 127007486173319) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 11142112670088899674150) (lf 101553310987325458780586000) (lf 134706416484532)) (node (lf 114910844690577) (lf 12148170901) (lf 16711868629) (lf 3309867)) (node (lf 10404224881745549475850) (lf 4094124085) (lf 1843297) (lf 3359079)) (node (lf 819750800968704134) (lf 1646729) (lf 15906726091) (lf 1245208))) (node (node (lf 5033517067) (lf 3288719377) (lf 132506252353681) (lf 1925339)) (node (lf 10403111059) (lf 11437260579116744491030) (lf 1008923978503880856) (lf 3391803)) (node (lf 8117288054694580748428) (lf 4228341807) (lf 194621209395299) (lf 3285391)) (node (lf 15637815465) (lf 1053962173263995018) (lf 132507057873069) (lf 123155772080156))) (node (node (lf 112710479093899) (lf 797232803100295312) (lf 133604958691475) (lf 3227907)) (node (lf 954862087250813074) (lf 8120639543) (lf 14698504347) (lf 3342661)) (node (lf 10625756950164750401552) (lf 1745101) (lf 127558852591782) (lf 3408249)) (node (lf 96218878664843) (lf 14027432077) (lf 132506990739632) (lf 2031736)))) (node (node (node (node (lf 9799024774) (lf 119860592590926) (lf 9799024774) (lf 9799024774)) (lf 11611234445) (lf 114363102445710) (lf 8121131123)) (node (lf 113811198697611) (lf 102816619585683) (lf 52232641470535) (lf 3293473)) (node (lf 84122774184073) (lf 32439015923739) (lf 121510733455517) (lf 3490139)) (node (lf 56628540137479) (lf 1035945575462789254) (lf 136904835670185) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 133055940280416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 123709085573321) (lf 206716307144808)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 15101255833) (lf 3440943)) (node (lf 102814874558603) (lf 4094124085) (lf 12986944728738600452128) (lf 3506535)) (node (lf 3288670247) (lf 58829174300683) (lf 129207851638955) (lf 119856968712216))) (node (node (lf 13624254603) (lf 7583703085) (lf 50033618231379) (lf 7852630109)) (node (lf 14161240211) (lf 100617327796375) (lf 52233044189211) (lf 3350935)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 16242262243) (lf 3482023)) (node (lf 1400875) (lf 6241755211) (lf 131957301805228) (lf 136349911810076))) (node (node (lf 112711552966797) (lf 1080961228892078224) (lf 133605361344659) (lf 3449251)) (node (lf 47832446984211) (lf 8120639529) (lf 53332555817037) (lf 3244363)) (node (lf 123705863905425) (lf 56630687899719) (lf 62129454243913) (lf 3539321)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 113261912113206)))) (node (node (node (node (lf 4764852231) (lf 133054732320846) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 53331750412361) (lf 7852679221)) (node (lf 927837190347636870) (lf 1089973376486105234) (lf 1540278906820018198) (lf 3227941)) (node (lf 10805780629) (lf 11584834533905444192282) (lf 1008927827197329612) (lf 3408225)) (node (lf 96218610196615) (lf 7047094345) (lf 1117024664621220008) (lf 102264245534736))) (node (node (node (lf 110511187435657) (lf 133056342933606) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 123709085573265) (lf 16712114409)) (node (lf 1812127763) (lf 9002857885867424759956) (lf 16711950549) (lf 3162419)) (node (lf 981886983818403986) (lf 499741) (lf 15101304993) (lf 3342697)) (node (lf 7046832169) (lf 129206509478091) (lf 7584194667) (lf 131951596797976))) (node (node (lf 11476885643) (lf 91882494582086001678942224) (lf 63227757748243) (lf 208914994790460)) (node (lf 86321931657363) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3473729)) (node (lf 53328528777241) (lf 1441185969646010416) (lf 1612345848116297798) (lf 3424627)) (node (lf 32438747488267) (lf 7315529805) (lf 62129454063665) (lf 1687630))) (node (node (lf 918828892453707914) (lf 63225878454323) (lf 1089990970819895442) (lf 3383707)) (node (lf 118207768879251) (lf 101717107875993) (lf 6241869901) (lf 3539279)) (node (lf 160532187676712) (lf 12027664488512367419398) (lf 66528037642313) (lf 3391869)) (node (lf 1053944579064430763) (lf 52232104534087) (lf 64329148424243) (lf 128655075131446)))) (node (node (node (node (lf 11208302727) (lf 133055269191766) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488486540) (lf 62127843434513) (lf 136905641320661)) (node (lf 44533509529617) (lf 4094107701) (lf 14430134423) (lf 3211559)) (node (lf 1269787) (lf 12550824107) (lf 6510338127) (lf 3539297)) (node (lf 100617059360903) (lf 13490512009) (lf 1630362445917470794) (lf 128652524994576))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 96218677297294) (lf 132505178579089) (lf 136905574121656)) (node (lf 5570256915) (lf 30239992635415) (lf 15101141145) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 516155) (lf 1859683) (lf 3457387)) (node (lf 11342766217) (lf 129207314800843) (lf 7584194637) (lf 100066027552796))) (node (node (lf 1155085) (lf 132503030849705) (lf 12470512453668838203410) (lf 25636356158)) (node (lf 99516339658901) (lf 3825655861) (lf 14832853195) (lf 3178821)) (node (lf 2214797329) (lf 1441184869865881632) (lf 128108608413863) (lf 3309941)) (node (lf 10994520702001000833034) (lf 15906480331) (lf 1657386792259289136) (lf 1884262))) (node (node (lf 43433863536651) (lf 63225878437907) (lf 1745107) (lf 3293463)) (node (lf 118209782145171) (lf 136901614182553) (lf 6510321741) (lf 3359063)) (node (lf 12081004712) (lf 113812943986823) (lf 13282196226605859799080) (lf 3539325)) (node (lf 3288703019) (lf 12322848423588720590862) (lf 1666395090623021106) (lf 119859250413626))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 114363102478534) (lf 133605898215603)) (node (lf 96216999387271) (lf 133602945179827) (lf 16443482325) (lf 3522845)) (node (lf 963870386017198214) (lf 1116994424494424216) (lf 123709890978005) (lf 3539287)) (node (lf 30239724199943) (lf 127008023044231) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674126) (lf 123709085573325) (lf 136355885252788)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 14430150809) (lf 3326251)) (node (lf 10404368996933625331722) (lf 4094124077) (lf 53332555735073) (lf 3408231)) (node (lf 1035923583082487942) (lf 1663051) (lf 15906726059) (lf 100065759117336))) (node (node (lf 9597722763) (lf 7583703087) (lf 8855378520966094717072) (lf 1925307)) (node (lf 12013723795) (lf 101717107957927) (lf 1117010369560772760) (lf 3473723)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 133606435250403) (lf 3375473)) (node (lf 12416524425) (lf 1053962173398212746) (lf 132507057627309) (lf 126454307012636))) (node (node (lf 95118293082253) (lf 1080961229026328744) (lf 133605361377491) (lf 3260675)) (node (lf 1237015) (lf 66524279136281) (lf 990912328639266970) (lf 3162439)) (node (lf 88521223381137) (lf 14228750536) (lf 127008761233574) (lf 3424633)) (node (lf 129204361732267) (lf 15906611405) (lf 1085497268139327664) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 123159127523406) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 113813011087502) (lf 66528306159701)) (node (lf 113811198697607) (lf 133603213631667) (lf 52232641470487) (lf 3326241)) (node (lf 10268893333) (lf 11584834534455804051498) (lf 121510733389981) (lf 3539291)) (node (lf 10847144907794660253702) (lf 1646665) (lf 1117024664621465800) (lf 1179664))) (node (node (node (lf 84122371432583) (lf 136354475212896) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510351) (lf 132505178595529) (lf 1693419988130267192)) (node (lf 7674638256168252850312) (lf 12685058197) (lf 16711868617) (lf 3457327)) (node (lf 120407060603019) (lf 4094124061) (lf 1585320401457250336) (lf 3539303)) (node (lf 3825541159) (lf 12175256455500821782538) (lf 15772246187) (lf 123155503644696))) (node (node (lf 10403045515) (lf 3288670225) (lf 63227757764691) (lf 7852630077)) (node (lf 14161436819) (lf 828762948696850582) (lf 51133398278219) (lf 3375425)) (node (lf 1318945) (lf 4094107681) (lf 1892455) (lf 3506545)) (node (lf 32438747504683) (lf 7315497035) (lf 1974385) (lf 1425454))) (node (node (lf 774704907479523466) (lf 1466419) (lf 1089990970954121427) (lf 3482023)) (node (lf 47832446984199) (lf 8120639513) (lf 6510321755) (lf 3359055)) (node (lf 88521156264080) (lf 56630687948871) (lf 62129454243881) (lf 3187075)) (node (lf 129204361715851) (lf 1695823) (lf 1990771) (lf 119858981978166)))) (node (node (node (node (lf 2617434119) (lf 136353267253326) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 62127843434569) (lf 8121131093)) (node (lf 1187857) (lf 1482805) (lf 1540282755446259734) (lf 3309861)) (node (lf 10268876937) (lf 12685107379) (lf 995415378645057692) (lf 3440993)) (node (lf 127005338443943) (lf 14027399367) (lf 1925227) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 136354877866086) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688294) (lf 132505178595473) (lf 136905641238713)) (node (lf 3422740499) (lf 1499191) (lf 15101239449) (lf 3309875)) (node (lf 981886983818403978) (lf 103916399665309) (lf 123709890896033) (lf 3359083)) (node (lf 7046897705) (lf 113813212455051) (lf 62129722712109) (lf 133051108442136))) (node (node (lf 13624369291) (lf 97318524526737) (lf 63228026183699) (lf 208914994659388)) (node (lf 99516071190675) (lf 101167352037526) (lf 12765570287955624935450) (lf 3506497)) (node (lf 2214830097) (lf 1441185969646010400) (lf 1612345848116297766) (lf 3473779)) (node (lf 58827831894059) (lf 7315628109) (lf 1657386792527921232) (lf 1753174))) (node (node (lf 918828892453732493) (lf 32439284424723) (lf 6241820755) (lf 3244303)) (node (lf 100615582834823) (lf 136901614297257) (lf 6241869853) (lf 3244369)) (node (lf 1417385) (lf 12027736546106405347334) (lf 66528037642281) (lf 3416479)) (node (lf 1053937981860438154) (lf 43435743043599) (lf 1666395641519816786) (lf 131953610063926)))) (node (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 62128917192777) (lf 136905641320629)) (node (lf 114908697059469) (lf 7852204085) (lf 14430036119) (lf 3309863)) (node (lf 50031738724379) (lf 12550758555) (lf 6376087639) (lf 3162467)) (node (lf 127005875364007) (lf 1712329) (lf 1630362445917470762) (lf 131951059927056))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 132506252353737) (lf 1990891)) (node (lf 5570453523) (lf 11437260579666835947558) (lf 16711950489) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 516151) (lf 63229100089443) (lf 3506539)) (node (lf 15637749927) (lf 120410416439435) (lf 7584194605) (lf 102265050841116))) (node (node (lf 86321394720907) (lf 132503030849681) (lf 120410953392339) (lf 3162371)) (node (lf 117108525703317) (lf 66524279136309) (lf 14832853147) (lf 3195205)) (node (lf 53328528744465) (lf 178126521466952) (lf 127558852821190) (lf 3342709)) (node (lf 10994736874783114616842) (lf 13758980237) (lf 132507057856689) (lf 1917034))) (node (node (lf 43433863536647) (lf 11289668611578937106450) (lf 14832804051) (lf 3162395)) (node (lf 118209782145159) (lf 833265998702641304) (lf 53332555702301) (lf 3408215)) (node (lf 1368103) (lf 127008023060679) (lf 136905372803303) (lf 3359103)) (node (lf 4094009387) (lf 12322848423038629232654) (lf 16443662563) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4612982470f21 0x210e20c851d07f1 0x102a422c39f06cd 0x1c92423c40f072e) (w 0x1da435647258f02 0x212600581008d5b 0x102a425c7810d9d 0x213e045884d8856)) (q (w 0x1cac317866f0ed5 0x1b6633986d890a3 0x1b4c429c7690ecd 0x215e1ad862f10ab) (w 0x21663b387690e91 0xd6a42dc62f0bba 0x151c2af485d84a6 0x2186258836690bf))) (q (q (w 0x1c5a431c7810d51 0x219e3b388658ed2 0x1972434c56b0c59 0x1d8a435c6750efe) (w 0x1d9c318486d8f02 0x1e04389486f8cda 0x21ce3c0877e90e3 0x14bc43ac65d0e26)) (q (w 0x21e6392876290ef 0x21ee2b588690aaa 0x1e3a361c7810d85 0x1a5a43ec7e10846) (w 0xd7c0ba86e30e22 0x1cae337872a90ff 0x220e3b588818ab6 0x1974439c8730ec5)))) (q (q (q (w 0x212c354488590d2 0x21b643686ba8d53 0x1652428c8510aad 0x6fc2ca48878742) (w 0x21161ec88449113 0x1e043a3488b881a 0xf12447c77f111b 0x10c41b3489186c2)) (q (w 0xa4416948938856 0x7b411e489581e6 0x22660c48224912f 0x226e07b819d05ad) (w 0x89444ec8630e8d 0x2286123835a913f 0x1f4a451c7890cb9 0x1faa452c7cf03da))) (q (q (w 0x103a453c33d067e 0x14643ec488b9116 0x75c11348a98fb6 0x22b63e787d31157) (w 0x1f9e1a0833d0fcd 0x1a4435ac76f0d69 0xafa457c1750502 0x15742c948b185ca)) (q (w 0xedc20348b38736 0xd5245bc429116b 0xab431348b98656 0x17ac1f185e4855b) (w 0x18cc42c85d88c4f 0x211245dc5b50ad6 0x1d8437048bd88fa 0x23060cf8560917f))))) (q (q (q (q (w 0x230e3ba87770e29 0x46a462c6750ee5 0xcf41ac48c785ea 0x232e38d87189193) (w 0x233e29688cd8dae 0x1bca378c74d0de1 0x19b435f46f38e36 0x1dd43bb86d091a3)) (q (w 0x235628f87d891a7 0x235e095812f0019 0x2366094812d0019 0x1c4c46dc7810e11) (w 0x1b2633886c891bb 0x1c32362c7770d89 0x236c3b946c98d92 0x2386216836691bf))) (q (q (w 0x2382471c381080d 0x1e1432e48e18a12 0x218625388608f0b 0x8a4472c66f0d5d) (w 0x2c09a48e78daa 0x109c1b34135826e 0x1f5429187d6826f 0x1aee3c086ba91d3)) (q (w 0x1b3a475c8550c61 0x1da438048ed8d76 0x1bf63c086fc91df 0x1974357874d0f0d) (w 0x1ac2478c2290d5f 0x67c16c46b18ce6 0x23d63bb877491e7 0x23de3f882e5105d)))) (q (q (q (w 0x19c633887190a59 0x1a6247cc6dd06bd 0x8f2335c1750cd6 0x8f234cc1eb011a) (w 0xcfc3e848fb809e 0x23fe28d87da91fb 0x14c2480c8cd06b1 0xefc00649039186)) (q (w 0x1c4c3c086ee920b 0x1c2e3bb870a920f 0x1f62484c4d50dfe 0x1c0a485c7e308a6) (w 0x1ab435f490d8e56 0x101c02980908d5b 0xf6c1b346bf881a 0x243e213853b080e))) (q (q (w 0x159246ac8d50fad 0x67c11e4911833e 0x102c1c680591227 0x1dfa48ac08d081a) (w 0x212e32e83591096 0x1a640064917866a 0x190c48546998fa6 0xcd43e4490b8c92)) (q (w 0x246e1a087ce9233 0x9642f4820f046d 0x15ac2ac491d8866 0x23fe47f87d6923f) (w 0x1f8c490c53f0fbd 0x249628781449247 0x249e04681eb0471 0x17a42f283a10b25)))))) (q (q (q (q (q (w 0xa9c30082949253 0x1e2638d87888c03 0x24ae079828d05a5 0x24b61cf83a30bd5) (w 0x2082337c66f0e95 0x17323a5c7c509ee 0xd9422445cd87c6 0x1e0439b492f86c6)) (q (w 0x18ca499c7631263 0x103249ac5d710b2 0x75c1894937870a 0x5e41814939865e) (w 0x9141ad4303860a 0x1d563b48754860b 0x24ee0258051014d 0x1cde2ec888d0e6d))) (q (q (w 0x1b3c3c0c7810ea1 0x24fe1f185ca927b 0x17aa4a0c5eb0bca 0xd841f189438b26) (w 0x9924a2c9290b96 0x234c1ab49478382 0x21400649498cae 0x1dca4a6c0891297)) (q (w 0x25462ce894f9262 0x1af24a9c7810e8d 0x1d4235ec7530eee 0x17e432b88c5918a) (w 0x18ca4aac279065e 0x19b43bc49578ec6 0x24d2336c7670cae 0x5f23b3c5b50ad6)))) (q (q (q (w 0x7040be49358412 0x8ac35682be92b3 0x1ab632d827903ae 0x1a444adc76f0cbd) (w 0x7644aec175000a 0x18343f241d983a2 0x25863bb875292bf 0x17e44b1c7810ec5)) (q (w 0x17e435e82c092cb 0x1d8c31846bd8cb6 0x1d463a8867512cf 0x123c160886d0c61) (w 0x123e32d87510bf6 0x8aa436c23f0bd1 0x5fc2ad496983ae 0x1d4c3bb872692d7))) (q (q (w 0x25b6172883c8ea7 0x1aa611386a906b1 0x197e330865f0009 0x1de21cbc3970719) (w 0xa4206466190de 0x25be30685fa90df 0xe5e20783970815 0x1aaa4b8c20903f1)) (q (w 0x25c411d49738eee 0xb943dc4971847a 0x8f43e7497585c6 0x25e62da87e092ef) (w 0x324bdc42f06cd 0x19cc365497d818a 0x140419786568ce7 0x25fe0c4855a8d97))))) (q (q (q (q (w 0x123a4c0c3bd081d 0x9242ee49838c1a 0x15ac31949858846 0x1bbe44686ee930f) (w 0x22363ed851d0fa9 0xb024c4c8a9077a 0x1cf24c5c35711da 0x1d36363873d8e9a)) (q (w 0x263610582110471 0x16824c7c1b90471 0x1d34189499183ae 0x1ddc39c49938b42) (w 0xc4c3a6859e932b 0x265e217840c8e9b 0x89a4ccc673061d 0x25cc39c489d913a))) (q (q (w 0x1b743b786f88e73 0x11661af84590df3 0x2382375c76f0dd5 0x196c42e48e18a0e) (w 0x1fa4122879e90bb 0x1fa610f82470f3f 0x19623cfc7910f3d 0x128c1b349738b6a)) (q (w 0xd9a4cdc4a106f2 0x2676254899b08fa 0x1ca24cfc5b50bb5 0xe0420747298ed2) (w 0x268628483668ed3 0xe7c4d1c48106cd 0xac20449a587c2 0xde420349a78046)))) (q (q (q (w 0x17a40e285929353 0x120c1b349ab8bc6 0x128c2548366935b 0x26c61c184a0935f) (w 0x21b24d9c4bb06cd 0x5dc183486d8b66 0x268628389a0936b 0x9a6135817704d1)) (q (w 0x1962135c65b0e99 0x1cf42d0474d92a2 0x4de216813692a3 0x69a216c433080d) (w 0xb6416989b78376 0x19d43b986589373 0x144ad86dc8ceb 0x9dc4ae46dd86be))) (q (q (w 0x10fc1b3495b84e2 0x26ee0eb826a887f 0x14ea4dec2db05a1 0xe641c449bf873e) (w 0x2406480852a9383 0x101a3a7c71b0e9d 0x3fc00649c3877a 0xa1416949c581fa)) (q (w 0x19744398630938f 0x14aa4e4c60d10e7 0x1c2c3c1487590ea 0x273632e84d31397) (w 0x5f24e7c51909de 0x23ac1ab49d18432 0x274e1f385ca91d7 0xc362d1830d0bf9))))))) (q (q (q (q (q (q (w 0x19d626986750e11 0xda384c5b50b39 0x71c00fc01f073a 0x27562bf85ea873b) (w 0x10941af88bf0ded 0x12f425b8366884b 0x8fc2b485ea8def 0xbbc1ad8633117f)) (q (w 0x26ce25a89b293af 0x274a21fc439087d 0x27662f585e3042a 0x21141b383e30b61) (w 0xe042504845873e 0x277627784d693b7 0x1afa4c7c98f0479 0x102a4efc40d0046))) (q (q (w 0x14aa4f0c057009e 0x1c624f1c4d511ba 0x107c2eb47198e9e 0x2194295474f8ada) (w 0x160c2b047018e02 0x105429748658336 0x279e0dc81a693cb 0x1e2632e87890e09)) (q (w 0x21d24f4c7830cb9 0xbd416b49eb8a02 0x21d24f7c19913db 0x1ddc3c149f189de) (w 0x194c3bac65d0eea 0x1b96372835e8eef 0x19523c1c02f0235 0x234c32c49f38ee6)))) (q (q (q (w 0x1dfc438852891a7 0x1c1638d87048eff 0xc54438c6730f15 0x21642eb49f58cba) (w 0x1b0242cc56b10d2 0xb043c586c18db6 0x9420349f78cba 0x8420749f98816)) (q (w 0xc424fdc9b10706 0xa420749fd865e 0x280621989f893ff 0x280e20389f90719) (w 0x69a502c4190bb5 0x281e16882d3004e 0x5f2447c88f0cb9 0x15ac2aa4a0985ee))) (q (q (w 0x28360e082d69417 0x1c5e38b88ef0925 0x1582507c0c905a5 0x1b841af4a118336) (w 0x158401583888dc3 0x159a50ac55f1427 0x22242b34a17870a 0x8c20648898abe)) (q (w 0x286e1da8a029433 0x164250ec367026e 0x1b8c1af4a1f837e 0x7ce10481f28dc7) (w 0x14b23bfc77f0cb9 0xd7a483c3fb120e 0x1c6c38646f98df2 0xc44438865c8e1b))))) (q (q (q (q (w 0x19744e584d48e37 0x272e240853a90e3 0x210a510c36f07f1 0x31c006484386de) (w 0x28962bf85e29447 0xb42513c9b705b1 0x27ba514c2d3004e 0x14644ee49ef81ee)) (q (w 0x22e619e88b893bb 0x22b2458c33f1161 0x14644f848ad8fce 0x278e28c89e29457) (w 0x12487c361121d 0x198c00246698cd2 0x199633280048cc7 0x5d2002c6670009))) (q (q (w 0x1a4c0ba46678d22 0x1a4e34a81748d23 0xd7a0bac69702e9 0x1e2c32e435f8dbe) (w 0x19763c3865c8d2b 0x1c7a343c6db0d0d 0x1dbc37346978ede 0x19fe3b7867e8db7)) (q (w 0x1a8234dc76f0d35 0x1dc433146a18ede 0x1a463b886908cc7 0x19921afc77106bd) (w 0x1d8434946658ec2 0x1b7e3b086e08d27 0x19f2002c7450009 0x1c44342467d8e22)))) (q (q (q (w 0x1a36388868c8d0b 0x19a2370c7110df5 0x1c4437146698e22 0x1a3e366868e8dc7) (w 0x1ae2353c6cd0d4d 0x6fc45946b98d9a 0xd161a289388d9b 0x101a373c0071229)) (q (w 0xeac51046fb86d2 0x8540bb89428e23 0x1d164d5871f8b96 0x69a3b0c11f13f9) (w 0x8c16c401d803a 0x1dc619483568edf 0x1e1e2b8857310fd 0x1e2e00480c91371))) (q (q (w 0x176a459c86b0d9d 0x5fc16b4915911e 0x250e1d98a029273 0x101c4fec0530789) (w 0x8542e54a21881a 0x1c22516c5e30bd6 0xccc3354a2f929e 0x196446f84d69463)) (q (w 0x28ce19784f7023e 0x11c2469c8d306b1 0x5ac29d4a358192 0x7da0b5c5130876) (w 0x22cc1ad4a3780a2 0xd6c42a86329473 0x178c11f85691477 0x5fc2b24a3d8bd2)))))) (q (q (q (q (q (w 0x161c0be4a3f8ad2 0x290e0e9887e9483 0x234a522c57f13b1 0x178c2f585b3047e) (w 0x16d448a48d38afe 0x291e23584a0922b 0x1c9a524c3870941 0x1b641ab4a4b91ea)) (q (w 0x237e46f84d4949b 0x293e2da83ab0ce9 0x1554269870d0e59 0xd5a528c3ab06de) (w 0x16cc2f44a539166 0x295e11f865914ab 0x134c2fb85990ca5 0x1b641ae459991ea))) (q (q (w 0xe34206435d8efa 0x29661e28053000e 0x195c3b085f509a9 0x296e07584928beb) (w 0x18c252ec0230019 0x183427b83350cda 0x1cce37187328cdb 0x1d0a52fc9610bed)) (q (w 0x15e22e0c5c10dc6 0x1c222bcc6910e62 0x183429f88691266 0x16fc2de887e8e87) (w 0xbbc19588ea9267 0x298e44785d694c3 0x2852532c2a902f9 0x47c2fa4a678afe)))) (q (q (q (w 0xdbc2aa45f589ee 0x1e2e067878a94d3 0x178a535c0250941 0xeac4e64a6d8ad2) (w 0x15a40bf8560939b 0x29c6465852894df 0x5f23bfc4190efd 0xd5a539c26304c2)) (q (w 0x16d43294a7582c2 0xdfc2c0855e8ca7 0x116c370872086ff 0xf341fc445b8a86) (w 0x2e422e472187a6 0xf0a22ec491092e 0xaec13f43c387ba 0x29de07c84a08577))) (q (q (w 0x292253cc3df0151 0xf342ce4a7b81fe 0x19ac39a43cd87ae 0x29fe461852a94fb) (w 0x18343294a818cae 0x72e01981ca8ca7 0x2a0e2b3839b0ac1 0x155238bc7170a55)) (q (w 0x1b3c1ad4a6d94da 0x2a1e06a80d0950b 0x28b2544c43f0a75 0xbb445c4a8b8746) (w 0x22cc4644a8d84a2 0xdbc2484a8f8656 0xbb412883549523 0x195c30c86171266))))) (q (q (q (q (w 0x128c5444a938cb2 0xd842c08a2c952b 0x2a6614782d0952f 0x2a6e287850d06cd) (w 0x195c16d860b0c79 0x1c5436c88f506ae 0x234c208852d0e3a 0x1a4c35181de91a7)) (q (w 0x234e2bf88d283bf 0x15ea338c6711145 0x230c32c47338e66 0x157c01581a49187) (w 0xa8414a4a9d8ac2 0x18f254fc2d905ae 0x16241b34aa185b6 0x12bc25283669547))) (q (q (w 0x2a9e2c2855e954b 0x2852554c4f90a51 0xd9a50ac55f0732 0x178a555c4c10972) (w 0xcac1ab4aad8b86 0x2ac619588c8955f 0x2ace33386a103b9 0x2ad63c287550bed)) (q (w 0x240255bc28d05b1 0xa0c0be4ab98656 0x14ac46e84d69577 0x2a462298a9091bb) (w 0x2a42556c43f1559 0xcac46947898f12 0x2a461cf8a9691a7 0x29a55ec0e70941)))) (q (q (q (w 0x1a5c3334abf80ce 0xe9c37d45458a8a 0x17d619785f48d2f 0x236c248869709a5) (w 0x7142c84ac18dfa 0x2b162e183669587 0x280a563c3810abd 0x1aca564c4070732)) (q (w 0xec212ac2550d22 0x69a1d8c8f90dd6 0x17e2359c58b0afe 0xdda375c61504e6) (w 0x6624984910032 0x195a1bbc0fd13b5 0x219c2954acb8c1a 0x6c374837490cf))) (q (q (w 0x19aa00dc55706be 0x155a1afc24d04a2 0x18ba0c2c573030a 0x114c56045738572) (w 0x2b0614c88ae8dd3 0x2b3609881330019 0x186a567c3690aa9 0x268a3aec6e30eba)) (q (w 0x28fc3194ad187b6 0x2b4e1cd8406947f 0x178a426c3b51099 0x15fc4718ad587ba) (w 0xed42034ad78852 0x25ee214897a95b3 0x2b6e21785891459 0x10bc4d44add86ce)))))))) (q (q (q (q (q (q (q (w 0x286e1b08a1a95bf 0xe0447189fd0819 0x28fe51f82c293fb 0x2b861b083650985) (w 0x2882571c5b30bcd 0x1c7a572c36106f2 0x2b54516471f87ba 0x1c7e38f89aa95ab)) (q (w 0x18fc510839b1459 0x2b9e21783610c82 0x2ba6250840509cd 0x168a575c3950aa9) (w 0x68c50b4aed83b6 0x68c1c28564942f 0x2bc623e847495df 0x2bce06680c513b5))) (q (q (w 0x2bd62af83a31111 0x2a9a3acc7050eb1 0x6e40d24aa786f6 0x18cc2ea835a95ef) (w 0x232c42986cf0a5e 0x1756451878510d6 0x124a57cc37d0819 0x114c2484afb88a6)) (q (w 0x23ae30688ea95fb 0x1cfa57fc6c90625 0x297c37f473f8de6 0x297e33983128dff) (w 0x178a580c6c10585 0x157a581c36707ce 0x109c4d94b058afe 0x1404461852a960f)))) (q (q (q (w 0x2c2624186249187 0x24ca585c5011501 0x1ca586c6190c2e 0x47c26a4b0f87be) (w 0x199c35081e09623 0x2ae62778ab89627 0x2c5619a85011201 0x2ac258bc2ef0ff1)) (q (w 0xf12467c4ef119e 0x222a58cc40f0856 0x2c6e4d8838308fa 0x2c762ba85771265) (w 0x2c7e04284370815 0x5f2590c08d0815 0xd5a591c339066e 0x199a592c2eb0662))) (q (q (w 0xd9a593c2410486 0xd5a594c5130a22 0x5d2595c32505d2 0x213a596c2410486) (w 0x8c457b4b2f876a 0x19045104af78046 0x21c11d4b3186ca 0x2cd612c82389667)) (q (w 0x8f259bc08d081d 0x242259cc98f0352 0x1822484cafd08a6 0x2ab44d9428b8516) (w 0x65c2b04aad896a 0xbbc19588ea9677 0x28d623e8a34967b 0xf1259fc6fd12ad))))) (q (q (q (q (w 0x5ac37b4b4187b2 0x36409481469687 0x91c2b58a3a968b 0x18cc43c85589477) (w 0x524060814c90f3 0x2d260df81a8968f 0x1ca5a5c197046d 0x2d360a28147042e)) (q (w 0xd9a330c2db0cc1 0x13c0064b4f86f6 0x12cc3d74b51818a 0x1f3a5a9c2e311ee) (w 0x138c4fd4b5592e2 0xe04207804f001a 0x22a444688ff15e6 0x2d6616c87d096af))) (q (q (w 0x1f9444487430fb9 0x22341d38401154a 0x1f8c3ef88ff0fc2 0x22a432286410a9a) (w 0x2d5c42c87dc96b7 0x2a9427387e512be 0x104445488ff134a 0x1f7c3f185b516b6)) (q (w 0x1f8422f86450c82 0x10ac218843706ce 0x10c6454888d11fe 0x21ea42cc97d09cd) (w 0x25f63f2853f12be 0x25f45adc6410fc5 0x2d7e32287de96bb 0x19143ef86fb16b9)))) (q (q (q (w 0x223447187dd154a 0x22a43f088ff0862 0x4ac19787ba8df7 0x16d40eb800d04d6) (w 0x27e44f087d31246 0x192432087df023a 0x1f74454864509ce 0x2d7647f888d11c6)) (q (w 0x75c4b9894f0b3d 0x1f7c491832f0b6a 0x192432286410fa6 0xcbc4dd494f9152) (w 0x2a6c4a787ba9377 0x213c3e78b5d09d2 0x238c3ee88a90df6 0x23fc44684310fc2))) (q (q (w 0x10c444688ff1352 0x2234042840a8df7 0x224204494f8862 0x21b42cf49a98706) (w 0x1c9c3588995044e 0x15a40eb85550e5e 0x27643e987df1246 0x190427386490c8a)) (q (w 0xda447187dd0cb6 0x2234203840b00f2 0x29b2436c8a911fe 0x26ec36385b30e56) (w 0x19043ef8923068a 0x1f4c3dd88a90c8a 0x21b408e81310256 0x102c1b4808b0f9e)))))) (q (q (q (q (q (w 0x22a423486fb080e 0x10c444688e30fba 0x253c006434591fe 0x223447f89a9068a) (w 0x22420643458862 0x129438f46c78706 0xe041bc86fb86ce 0x10c44c483b3081a)) (q (w 0x23fc454888d068a 0x1ab40bf8566929f 0x153432487d30e3e 0xecc1b38b310fc6) (w 0x1e44c487df1516 0x1f94173808b0f9e 0xecc43087a5154a 0x101425080fd0fa2))) (q (q (w 0x1b1c0068469129e 0xd141df88ff0862 0x23fa218c88d1152 0x12944be46ad938a) (w 0x1f741b386410fc6 0x23fc1b4838106f2 0x1f8444688a90766 0xd144c487df0862)) (q (w 0x1f943a18b5a894b 0xecc1d388ff154a 0x26243ef888d1152 0x253e21887e1068a) (w 0x2a9457a86410a99 0x1f724bec8a911fe 0x10c4252897d129e 0x22341a289890766)))) (q (q (q (w 0x2a2c38f43459152 0x23fc4fd88588863 0x1af2252c8a9111a 0x248c3e9895f04f2) (w 0xb9c32086490fc6 0x39c45486ad0fa2 0x1e9455287e50942 0x139a35ec8ff10c2)) (q (w 0x101c20789a5009e 0x223435e8859877e 0x269425246bd9152 0x1af41d9840710b2) (w 0x22a444688ff0942 0x1c5447a8972894b 0x104421485310fc2 0x108c48189728d7b))) (q (q (w 0x1742d983ec9207 0x1a1c47a813f0cb2 0x1ba02ec71d0e2a 0x1be2f483ed0426) (w 0x1b7c06981b10d25 0x1bb409e855b0aaa 0x1dcc1d786870e4a 0x19640ed81d30efa)) (q (w 0x1bc2d9874d04d6 0x1af402e85310842 0x240c3f083ef0792 0x1eec19781590a02) (w 0x1c944b5405d8f1e 0x1b2c3e8877305b2 0x174552895f12aa 0x1f8c49187bb0a02))))) (q (q (q (q (w 0x474065812b0fa6 0x132427386490c82 0x1f7c1a287db1152 0x22341c1800d06d2) (w 0x17647f84a5093e 0x1cbc037c6d91561 0x17a42b4823f0aaa 0xcbc48187e10bc6)) (q (w 0x190449186490fa6 0xd9c3dd83e702b2 0x13a44d284811536 0x1e3c3ed88a900ba) (w 0xde41b487df068a 0x17644688ff094a 0x2343f0886d0f9d 0xcbc4d2840b1206))) (q (q (w 0x1743ef86490fa6 0x2a6c3dd815909d2 0x23fc44684a506f2 0xd143c787db1152) (w 0x1b2a069c8a909be 0x1c5455288f512be 0x56428085310d7a 0x1f8c3dd8411065e)) (q (w 0x190409789e10fa6 0x17406984e70c92 0x1f6c454888d11fe 0x1763ef83450f1e) (w 0x1d342da86fb0fc1 0xe9c2a78501065e 0x34e1bc83b30802 0x2d320edc23b0f9d)))) (q (q (q (w 0x34c3dd80db02e2 0x139426e87d31246 0x3425386490c82 0x1741d983bf06ce) (w 0x23fc252838306f2 0xd143ed88a9111a 0x254c2eb405d8fbe 0x1f944af856b0bee)) (q (w 0x9bc13c8b5881a7 0x1e042ab85fd02fe 0x9ae2eb87470e4a 0x74c30a861310fd) (w 0x24c43c0859f0bee 0x234047800c875f 0x92426fc7cf094b 0x15b41d78747133e))) (q (q (w 0x1274445826b0ade 0x22341b383c90936 0x19243e9845f08d2 0x1e3c21187df0b6a) (w 0x248c3f087db068a 0x23fc45484670fc6 0x34c257805d0896 0x1f6c3f084230b6a)) (q (w 0x112c3ef83450f1e 0x23fc23389230fc6 0x101a069c05d1152 0x22fc2aa426b885e) (w 0x1cec3588729115a 0x16cc2cf43af8e82 0x1f3c1f681d7075e 0x1e4006808d008e))))))) (q (q (q (q (q (q (w 0x101c20589f906d2 0x34c56f83670852 0x192426d84e10fa6 0x117c23487df111a) (w 0x22a402e84671246 0x176454864511fe 0x2bd2069c2a70525 0x1534552836706fe)) (q (w 0x1f741c089890766 0x117c233888d00ba 0x2c021bfc8a911fe 0x18b43e8876d05ce) (w 0x257c3d280e70d5a 0x2a9443089db0fca 0x159c2b4817f06fe 0x196c3f1854d0abe))) (q (q (w 0x23fc02e87dd0702 0x22a41df83b31312 0xdfe4548641111a 0x2694006846909cd) (w 0x103c47188a90046 0x2d5c44688ff0702 0xebe02e87dd06fe 0x136e2b386450a99)) (q (w 0x19044468381075e 0x23fc454805d0fba 0x22a432084da875f 0x1743ee88ff0702) (w 0x26143f044db911a 0x218c1b38747116e 0x157c11585690742 0x1f4c3ef854d03ae)))) (q (q (q (w 0x1e3c32d86490c8a 0x190403c88e3068a 0x2343e788a90fb6 0xe041bf840f075e) (w 0x223402e87dd11fe 0x21621a2c4db02fe 0xe041d7834508be 0x223447f805d0fba)) (q (w 0x1d4c2fc405d9152 0x21a44b185f6868b 0x267c0eb889c86ff 0x196c171898a875f) (w 0x2d0420644db8652 0x15be45e840c89c3 0x12841c5c3990715 0x2572356c4690d27))) (q (q (w 0x67c16b46bd83fe 0xe0402c8b388d97 0x692376c40d0816 0x1bee2af8567037e) (w 0x26c2397cb530fe1 0x10dc3cc474d88fa 0x1d4e12382451056 0x16823ccc53d0b45)) (q (w 0xe042b347398e72 0x21661b4855a8fe3 0xb4a436c3810df5 0x69c0bc81bb052a) (w 0x2bc4250488d953e 0x62c0c1895c913b 0x267c38c85308307 0x22a629f85f68a63))))) (q (q (q (q (w 0x1e5245bc2a70c79 0x9e42fd48bd8492 0x240e350866691ff 0x17ea4a7c3e10891) (w 0x1ac4112495592c2 0x25ae13c82be92c7 0xe043b4856f13b5 0x11f424d888a8adf)) (q (w 0x1284012838a92fb 0x22340118a9e8717 0x8c0128566930b 0x262e306862e9313) (w 0x26ee122832b06b1 0x265a4c1c2791305 0xe6c206499786fa 0x15824fdc42f145a))) (q (q (w 0xcb41874a2d8afe 0x2b121a1c34304e2 0x9e426d4a6d925a 0x2b161ed83c489b7) (w 0x1952580c39b0719 0xe641c64b318b6a 0x2d4e29f85f89683 0x1e3a5abc5890bc5)) (q (w 0x23a25acc7d500f6 0x17725aec05d0956 0x13bc3ec4b61883a 0x2d9620c83fa96c7) (w 0x1a525b3c15b0f75 0x2da619589999332 0x774352c6690d49 0x8dc0278a5c96d7)))) (q (q (q (w 0x190c1494a5d8472 0x107442d4b6d8642 0x23c3ee87d50ad6 0x1bbc1fd485b9312) (w 0x2dbe20e83ab133e 0x1e442d86990faa 0x1e3c3f082c7047a 0x82412b82590642)) (q (w 0x8fc16d865b02fa 0x1f64323854d0fbe 0x190c3f1860d0c92 0x82419046998fa6) (w 0x1f4c34c817d051a 0x13dc1ae89728d33 0x8f21aec33502ae 0x4b4006819d10b6))) (q (q (w 0x1f64306835d0f76 0x19243ef854d0fc6 0x1eea42dc6470c86 0x1f7c3ec812906ba) (w 0x1f84323864910b6 0x95c12c86990f1e 0xb6c11f82090422 0x1a660be87e50fa6)) (q (w 0xcd43eb890b0ce9 0xe2c2da84f70756 0x3343ef87d90f76 0xc8432386490252) (w 0x5f40f182390cb6 0x257c428438b8faa 0x191c32187e31246 0x1f942b586758fca)))))) (q (q (q (q (q (w 0x8dc0cf87dd02fe 0x1eea428c17d03c6 0x4a43f187d90cda 0xc84321864914ba) (w 0x21443f089290432 0x1a6411b819f058e 0x5f40f187e505b6 0x2594317466d8fa6)) (q (w 0xa3c3f1892312be 0x19b234cc7e504de 0xbe4178891b067a 0x2972336c8fd05ea) (w 0x196c5b7485184b2 0x219e433863090b7 0x196c20d83ab120d 0x25961c2802c920f))) (q (q (w 0x159a1c4ca830711 0x79c4b84b6f8a8e 0x13c44834b71847a 0x2dd61d1859296e7) (w 0xb625bbc43f0bd5 0x1c8c2a14b798542 0xeac1fc4b7b8cd6 0x2dfe1d583fa96fb)) (q (w 0x5f25c0c46b0d25 0x67416c4b8384ae 0x2e1e20d852e970b 0x2e2627785010f85) (w 0x1e825c5c60d1029 0x196c43347a18c1a 0x2276321889c90cf 0x2e3619080c716d9)))) (q (q (q (w 0x1c5a380c70115f5 0xc7c11e47178cb6 0x5660ac8b72971f 0x145e1b083630a2d) (w 0x26fa3a5cb890e95 0x191c3ef45178a2e 0x8dc0f68940937f 0x2e4621187da96e7)) (q (w 0x2e4e4c481a10475 0x340be81951665 0x320cac1e303d6 0x8e45cac0870106) (w 0x96c0bc8195832a 0x190c2a68560972f 0x11041b34b998c8e 0x9c11d44418876))) (q (q (w 0x83c0be4b9b8042 0x2e7e12c817c973b 0x18fc2a54ba184ba 0xe8c50f4ba38b62) (w 0x2e9e5848ba58c7a 0x25ca5d4c22d05a1 0x15ac2ec4bab8646 0xaea5d7c247175b)) (q (w 0x2a5a15dc299016e 0x199a5d8c363087e 0x15fc2f24bb38db6 0x228c37983fa976b) (w 0x1f625dbc5210756 0x248c3ee4bb98756 0x2ef61d584d69777 0x195a5dfc44306cd))))) (q (q (q (q (w 0x79c3e74bc18eea 0x298e2da8a629787 0x2ae6292805d1571 0x18ec0e483a30b29) (w 0x6440b98280978b 0x2ec334869f0d6e 0x89c18783130026 0x1b3c43186c3044a)) (q (w 0xc4a0b9c1d706aa 0x218c36182270076 0x75c1aa81730d9e 0x1ade0eb859e82e7) (w 0x2f1e25d89431365 0x2f2621a808b0815 0x280c1c683db1441 0x14fc440865c9797))) (q (q (w 0x16442f082389103 0xd942234bcd8742 0xa9c168444786c6 0x2f4607e800c979f) (w 0x2f4e28483b909cd 0x2f563ab872b0aad 0x17a2525ca4b0aad 0x14411b49d193a2)) (q (w 0xb44063829497af 0x4dc2054bd985ae 0x1bb604686ec97b7 0x1bda5ebcbd70475) (w 0x11145ac4bdd86c2 0x18fc3f14bdf8866 0x18f42418a6c97c3 0x24342ab4a6d9282)))) (q (q (q (w 0xb44073817f15f6 0x2f8e2b4863b05a6 0x17f42ab82bd0925 0x228c4b0872b0e0a) (w 0x2da215ec9e90cba 0x286c4228279039a 0x191c55584b90fa6 0xaf407589230f4a)) (q (w 0x124c07382d30fa2 0x228c3c487050faa 0x114c245863b0ad2 0xaf62a785ef0a96) (w 0x1f4c5f186471245 0x17bc15e833d11fa 0x2bec3ac85fc857b 0x6fc11d475988a6))) (q (q (w 0x2f342064be3838a 0xd844fd4bcd9602 0xd841e2884693f7 0x2f9e2c5894097cb) (w 0x114c2ad890d0931 0x1cca486c65b0a7e 0x58c3ed436b86d6 0x13403a47338f1e)) (q (w 0x2fa625489a080eb 0x2c3a51ac49d1469 0xcdc5a24b0f809a 0x10be2178b56968b) (w 0x2cd257dc51f15f5 0x3fc5c24b5783ce 0x1c462908710970b 0x2caa554c51b1551))))))))) (q (q (q (q (q (q (q (q (w 0xd944874b2b867a 0x1e262908788921f 0x26ea376c0070dd9 0x54c26d49bb8682) (w 0x2c560ad8b1489b7 0xdaa5f3c17717cd 0xd844a1436b86de 0x233e28c88ce9287)) (q (w 0x2a3a354c3410d51 0xcf45b44a8f867a 0x28ee1a08a3a96d3 0x234a528c52314a1) (w 0x2408348d3867a 0x146c52d4105820a 0x146e28f8afc820f 0x227252dc51d16c9))) (q (q (w 0x14743bf489d8c92 0x273629089cc8eff 0xd72484c51f1211 0x263c5e6435d84a6) (w 0x1ba628f86e895fb 0x2a7a535c02114d5 0x151c5094b65833a 0x81c43f485f90be)) (q (w 0x284e29f8556840f 0x2f36015855d1691 0x1f02461c65b1185 0x7e25f5c78d0836) (w 0x2fb611b8bd7041e 0x28ca5f7c6410fb1 0xa8c1694a338756 0xa5400481a697e3)))) (q (q (q (w 0x2fd6201856697e7 0x24a60cf81931251 0x2c2a5fbc02105ad 0x67c5d24b0b8cb6) (w 0x2fee02c839697f3 0x29725fecbf905ad 0x16ac2a64bff80aa 0x158454185948b57)) (q (w 0x2cfe59f84969803 0x1f8a601cad10a75 0x19143ec4bef97de 0x15ee53e857a980b) (w 0x18f246ec4f111b9 0x2340064c078562 0x302e047886e9813 0xb424cec3b71339))) (q (q (w 0xa9c1694c0d850a 0x146c3ec4c0f8c7a 0x304e143854c9823 0x3056418856b1079) (w 0xe5a1c4c3890acd 0x206260bc0070782 0x2066416882115f6 0x2372416c3ab0b45)) (q (w 0x241c3c748dd8cb6 0x1f4c49380830faa 0x1892483c079067a 0x153260cc4830c86) (w 0x3ec1694c1b8c8e 0x2dfe5bf87d4983b 0x16d429f8a4b0ca9 0x307e306883e9497))))) (q (q (q (q (w 0x15ac2fc89530bb1 0x7fc55949538a7e 0x308e32487d89843 0x1f5a071c0e30569) (w 0x248c5344c259216 0x2b4a534c7d70fba 0x2b22569c5910742 0x15ac31745398a72)) (q (w 0x77435386e4984f 0x4f426a820108f2 0x11419e865b027e 0x8060028682827b) (w 0x25ca23cc6431245 0x1c5447a8683866a 0x1c565c181948d4f 0xb4c16b82830326))) (q (q (w 0x1a9c0ad852a9707 0x191c3e946a78cb6 0x3c2615c33d1853 0x26fa33cc6630cf2) (w 0x1f6c19e87d30d4e 0x12cc3238a688d4f 0x17940cf87d50ad2 0x2e844af8237124e)) (q (w 0x7ac14782830fc6 0x23f419e87d31236 0x39c485871694d3 0x29a460e82d30fae) (w 0x2c2c38985b30e4a 0x23f432d852b1186 0x1f4c19a815b0cda 0x3238bc7db067a)))) (q (q (q (w 0x1c5c44dc92b1136 0x23f435387e11236 0x1e94336833d0fa6 0x7ac48382388d4f) (w 0x8e238bc33d0fa6 0x14c44df48c384be 0x1e3c399842304a6 0x1f8419e87d30fb6)) (q (w 0x5f419b83208a63 0x8e411e8257059a 0x2c0418b971706 0xc82483c1eb025a) (w 0x1f62534c3370506 0x192438bc7df0e2e 0x1ccc2988ba10c8e 0x246c0f58a690fb6))) (q (q (w 0x23f419e87d3025a 0x1f4c47e891b120e 0x1eec3d2866d067a 0x226c47e45318d4e) (w 0x1e94336833d0fa6 0x1f8a298c91b0a62 0xa416b46a78c86 0x2a6401382d29137)) (q (w 0x2aec1694907851e 0x772585c0270332 0xbcc1684b978d46 0x159a616c17d1576) (w 0x1e41fe83691836 0x30be32d81e3047a 0xa0c14685870e29 0x1c560cf82d10c7a)))))) (q (q (q (q (q (w 0x30b412b81e3046d 0x10743c7871505ee 0xbcc5d04715833e 0x1f842bf85eb0c7a) (w 0x1f4c208891b0e2a 0x67c5cc4715867a 0x2d843778c2e9863 0x95c3c7823f0e2a)) (q (w 0x78c0cf82370c86 0xc82377c33d0fa6 0x12941468ab7018a 0x15a437787d50e2b) (w 0x2e8410887e11862 0x78c0cf8913046e 0x1f4c17b82f302fa 0x84438a46ef867a))) (q (q (w 0x1c560f18237047a 0x19243ef885b0fb1 0x1e3c11e80790c8e 0x1c560f187150faa) (w 0x246a42dc90b0925 0x95c38a4c2f9742 0xcf43e98715847e 0x2d460108b509867)) (q (w 0x246c0f18c33046d 0x30ce3f0833d0fa6 0x724006828d05a1 0x3261ac5611312) (w 0x1f4a063c0c71736 0x30e619e8c378c86 0x1f940738b3f0fad 0xda46168ab701fa)))) (q (q (q (w 0x159c61a8569001a 0x1f4c32d85611312 0x1bfa59fc2db067a 0x1f5c485849312be) (w 0x39c5cd800d01fa 0x1f8c32d8abb05b2 0x153459f87dd1246 0x23f40f181eb0476)) (q (w 0x246c19e87d303da 0x17943f04c359872 0x167c31985b30ad6 0x1c0c37e873d0ec6) (w 0x39c3eb885b0fca 0x73432d8ab701fa 0x1f7449182db0fbe 0x7ac11d854d167e))) (q (q (w 0x1f4c0f688fd03c6 0x72461c891b067a 0x257c3184703986a 0x30b242dc7e505b6) (w 0x2cfe19e87d305ee 0x2e6c616c31d05b1 0x23f459f8703001a 0xcf43e981eb03c6)) (q (w 0x24a43f047039236 0x155c2cf856b0b66 0x216c3b187251262 0x1f7417989230fca) (w 0x5fc0c9819f02fa 0x78c0e688fd0e06 0xcf43e981ed0fbe 0x268a381c5ef1236))))) (q (q (q (q (w 0x2eaa42dc4a10732 0x1f6427b83ab145e 0x1eec32186491246 0x165c19e87d30672) (w 0x1e3c1ae8c22945f 0x246c51787d50116 0xcf43e983390f76 0x1f6c2198b7e945f)) (q (w 0x1cb437988cb0a5a 0x248c3ec855709ee 0x15a420886430c92 0x28bc3f085e513a2) (w 0x67c3ee8c2b0fbe 0x8dc03c815302fe 0x84410c898d0f76 0xaa40be81e30672))) (q (q (w 0xb6c19e87d30cb6 0x274648d866d0f4a 0xc84006812900e1 0xb1c023809f07ca) (w 0x17a411c821d033a 0x78c0bd8ba1046e 0x1e3a038c33d0fa6 0xe2c3dd808b06ba)) (q (w 0x8c4027800d0252 0x1f6432387df05b6 0x87619e87d30c92 0x1e3c1ae88d90f75) (w 0xc8410e823904ae 0xb6c0ce82c70596 0x246c0f1817b13a2 0x19243ec86470fbe)))) (q (q (q (w 0x8da10ec33d0fa6 0x1c43f0821d0e2a 0x1f4c4e8891b03c6 0xe4c09e4071867a) (w 0x155c2ad859f07a2 0x1c94498813f09ae 0x1df43b9868711b6 0x54c19a84f70cb2)) (q (w 0x13c00681290f76 0x6741638321023a 0x85411b823902fe 0x1f7449180710b66) (w 0xd0433687a50cb6 0x274448d81e30c86 0x19243ec86470fbe 0x1bba038c33d0fa6))) (q (q (w 0xcf43e98c310c6e 0x19b40bd830700e2 0x13c48940719236 0x3f400681eb0642) (w 0x1d8c37e8afb0fae 0x39c2b480290c5e 0x67c16c85610ace 0x4f616d833d0fa6)) (q (w 0x340f588fb0641 0xcf43e982cb01fa 0x5fc42c413f970a 0x1f5c09f82d90942) (w 0x1e042fb844b1216 0x191c49187e30e4a 0x259c19e87d30c86 0x1f644af813d0fba))))))) (q (q (q (q (q (q (w 0x190c32487e30a9a 0x5f417987e50c8e 0x1f4c4e880711576 0x1c648d82db067a) (w 0x8dc61c87030fc5 0x1c448d81c10376 0x4f65c28bd080e3 0x17e2038c07111f9)) (q (w 0x8c5fb413f9776 0x12ac25f8102843b 0x303c1478b0886bb 0x12fc31e810305a6) (w 0xa0c312438b8956 0x30643e943d1851e 0x222c3ea4625867a 0x40c1d5849f0c6f))) (q (q (w 0x14c40ad810b11ba 0x4b402784ef0f76 0xc843ef87d9023a 0x189415886470c92) (w 0x18f424183d105a6 0x23f41c587db001a 0xe2e19e87d300e2 0xf440bd8b0b05a1)) (q (w 0x241c31e84831612 0x1c419e87d30716 0x67448d438b91fa 0x8d46178ac287a3) (w 0xb44141891b1226 0xcf43e9821d07a2 0xe2c1d188fd00e2 0x14c65d0823687a3)))) (q (q (q (w 0xe8c2c881c5046d 0xe2c2988c331482 0x23f403882d10506 0x189648d833d0fa6) (w 0x12d421f85c70bd1 0x1ccc5c346879366 0x1cb446586870fb6 0x249c49187d50aae)) (q (w 0x2aec3c78ba11856 0xb4c5c1828f0506 0x1c419e87d30cb6 0x5643ec468791fa) (w 0x1e3c19c86490f76 0x1f7c19080790faa 0x214411c8927032a 0x1f4c0be8ba11856))) (q (q (w 0x140438b4159867a 0x1ccc3dd86470c92 0x8e452e808314d2 0x1f6c47e833d0fa6) (w 0x1c0e0968a688ddf 0x1c942ab864708f1 0x1eec280852b0e26 0x1bbc12f87330e06)) (q (w 0x1f4c32d87db02b2 0x1f7434382cd067a 0x18d40388bf9033e 0x340bf81bf1236) (w 0x23f41c5856907a2 0x1f74343835d0c4a 0x6fc48d8bf9033e 0xf44006862502fe))))) (q (q (q (q (w 0x1c41c585690c6a 0xaf431e415991fa 0x1f4c32487d90cb6 0x246c0cf87dd067a) (w 0xaf603888fd05a2 0x1f8c15e82b11611 0x3143eb86430642 0x56414682d301fa)) (q (w 0x23f4038833d0fa6 0x242c37f8afa82b3 0x257c3ee87d71246 0x1f640cf80e701fa) (w 0x192416882d30fc6 0xa3403886470c86 0xe2e19e87d311fa 0x196c27b88df1595))) (q (q (w 0x11e606282d287a3 0xc82312c1590715 0x246a23cc28d08f2 0x3ec3d246258c4a) (w 0x18342b58a4a8d0f 0x307461285f68ddf 0xbbc39387a512c2 0xb440bf86750aae)) (q (w 0x1f8c306807111fa 0x191c32189230fca 0x168a33ac33d0fa6 0x133c2dd86df172e) (w 0x23d45658655079a 0x1144306833d132a 0x133c3b28630899f 0x1f5c60e87a505de)))) (q (q (q (w 0x19243ec87df1216 0x1f8c306807111fa 0x191c32189230682 0x30ba267c33d0fa6) (w 0x16cc3dd8929066e 0x1dcc565865509ee 0x15c426785f70f02 0x248c37787e10cea)) (q (w 0xe448d819f0fba 0x5fc013860d001a 0xb4c3ef87e30fb2 0x190c324831705a2) (w 0xcf43e983230c8e 0x5643f288fd00e2 0x8416740278c4a 0x674298823d0506))) (q (q (w 0x23f4038833d0fa6 0xf443ec46ef9236 0x1eec324811d066a 0x1f9414187030642) (w 0x9c32187e302b2 0x3419e87d311fa 0x1f5a1e8c6250dde 0xdbc1668369113a)) (q (w 0x5fc3ea83210ab6 0x2e84298892714ba 0x9c47e833d0fa6 0x1894377800d1236) (w 0xf4419a84ce8dff 0x1f4c14187030f76 0xe42b888fd067a 0x15ac3f086ef001a)))))) (q (q (q (q (q (w 0xf4631281590fca 0xc8437f826f0689 0x2e8452e86471246 0x1f8448d83d1068b) (w 0x18940ac87e50ad6 0x1f4c01386430fc6 0x18941a243d1867a 0x1f4c01386430fc6)) (q (w 0x19d2013c91b067a 0xcf43e980270506 0x9e1e8815911fa 0x254a1a2c1590ce9) (w 0x1f7c34c85b50696 0x1f8c0ac87e50c8e 0xcf43e988fd0c86 0x9c3f0834504de))) (q (q (w 0x714600402787a2 0x246c0cf88c1046e 0x9c3ee81590b9e 0x1f4c47e86430a9a) (w 0xa0c1684345867a 0x1f4c48d819f0a62 0xd2e47e8071067a 0xd2c3f086470689)) (q (w 0xcf43e980270fba 0xd162298a50804f 0x190c3f1895f004d 0x9e19e87d302b2) (w 0x8741688be31575 0x2f542fb4159833a 0xaf448589230c16 0x67c1c587d70fba)))) (q (q (q (w 0xb44169813d02fe 0x15a40ac800d051a 0x7ac0f188fd00e2 0xcf43e9891b03da) (w 0x18da0acc7e3004e 0x2434241836906de 0xe2c3eb87d90c7a 0x5fc11980e70c92)) (q (w 0xa3416882d3027a 0x1f7c0f588fd00e2 0x9c19e87d303da 0x67418e82d0857b) (w 0x23043ee82bd001a 0x7ac47e807102b2 0x246c0f6854d0fc6 0x9e013833d0fa6))) (q (q (w 0xb4a038c5b31355 0x67c168415981fa 0x1f4c3218026857b 0x1642054027867a) (w 0x2314565434b80a2 0xf463ba8aca8717 0x1f52267c4330bd5 0x18fc3ef453186de)) (q (w 0x18f231bc7e30c4b 0x2c7431646759612 0x1bbe13c82c08d33 0xffa37fc2f31411) (w 0xd5238ac8a30de6 0x14fc1a2471791ce 0x75c39c88aa868b 0x15fc54e4727867a))))) (q (q (q (q (w 0xcf40eb89928e5b 0x1dd629f88228e73 0x25aa428c43d06cd 0x47c3dd4859867a) (w 0x237629087d4918b 0x17aa46fc9630d29 0xcf432e48fb886e 0x89401e86bc921b)) (q (w 0xcf438d46bd8452 0xb4407b8a228e37 0xab2494c17f05ae 0x91c1ac49538906) (w 0x259e13b82c492c7 0x25ae0d7829f02e9 0x1452241c4830c45 0x264e0a3814300d2))) (q (q (w 0x23fa40cc7051031 0x1ae43af48ff88a6 0xa0614d82810c36 0x22ac3fa81891061) (w 0x16d435b46b98452 0x2a40e1826693a3 0xb9451c41c3815a 0x26d60bd89b49413)) (q (w 0x135a517c41d1229 0x8540564a3995fe 0x13a40a4421b8436 0x1b8e27c86e29483) (w 0x28c2525c2ef14e9 0x8340fc4a318662 0x29461af875e841b 0x5f2534c4fd0f0d)))) (q (q (q (w 0x1b9253ac25704b6 0x186a54ec4fd09f2 0x1952528c29f14a2 0x13f43714ac39462) (w 0x2bfe07b82d68dc7 0x17bc5ec4b1d8346 0x183430c8b7a967f 0x2dfe2ba86e496f7)) (q (w 0x6422bdc1b70af5 0x64611282270026 0x3200bc017031d 0x18ac32a4b838252) (w 0x17c0a14b858bb2 0x199c34d8190970f 0xbc417a817c972f 0x132c23b84589737))) (q (q (w 0x132e044893688b3 0x167a5d5c1ef0471 0x13bc2964bbb8e7a 0x2f5604682388a5b) (w 0x27943358a9d10e9 0x1b3c4358713164a 0xefc2054be390d6 0x15fc31e4bf7810a)) (q (w 0x2ed4107894097f3 0x308e22285e89833 0x235252fca5f0d29 0x2d82612c8e9077a) (w 0x166c26b4c2b84a6 0x12d421f4c2f8cb2 0x30ce21389429863 0x14b261ac6e302e9)))))))) (q (q (q (q (q (q (q (w 0x109c37b452d8846 0x2d260118b489873 0x2dda34dc69b0ccd 0x12d454445898b12) (w 0x30ee242814c96ef 0x30f629d84b70881 0x253e423894f0815 0x155c2ad83930af9)) (q (w 0x170c21e8a24987f 0x310e1f383669883 0x2662496c5e9125a 0x26ca4ccc33d03ae) (w 0xd52622c53b0a26 0x73c1124c478d9e 0x312e240892c9893 0x892626c6e31659))) (q (q (w 0x313e45781830486 0x17a42f585c71545 0x2efe21e8bbe9547 0x75c1874c519546) (w 0xc3c05d8ac098a7 0x2b2560c33d0626 0x2f5c0634c5580ce 0x31e0cf86cb05a2)) (q (w 0x315e5d282a7174d 0x8da62cc53f0bf9 0x3262dcbd703f2 0x7245084c5d81e6) (w 0x160422185ea9423 0x16061d384088887 0x20633286770101 0x14fc4f489950b45)))) (q (q (q (w 0x19ac39a8c3e8cef 0xa8c15482d08e6b 0x31861238a8e98bf 0x24b629d89cb1259) (w 0x2642631c33d10d5 0x64c5ec49918756 0x30f60b68c3c98cb 0x1ef2536ca6d0bc9)) (q (w 0x295442047bd85ca 0x319e12286a894ab 0x195a52eca5d0f9d 0xdbc4bf4c6989de) (w 0x8641088bb498d7 0x31461308c5098db 0x1592637c08f0479 0x106c40645878b0e))) (q (q (w 0x14ac29784ef18e3 0x12041d184c498e7 0x13bc5e04c758c7a 0x162c13185ea9783) (w 0x95c11c4c77886e 0x1e9a63dc1e318f3 0x1e9258bc975162e 0x64c11d4c7d81d6)) (q (w 0x91c4254c7f84b6 0x320e12387e09903 0x23c2642c88f0bb9 0xda428d48f18312) (w 0x3226178817c990f 0x220262ec0f718b9 0x1aa2645c18906de 0x1e4a646c24500f6))))) (q (q (q (q (w 0xf0a3c9c7a305ca 0x28121e1c0590b52 0x13bc3cb45a9848e 0x13fc27d86e4940b) (w 0x13fe1768a3089f7 0x323e406811f0f81 0x1172648c19b17b1 0xb6c16b4c938722)) (q (w 0x3256114835b02fe 0x1f943e882e514a5 0x31561308c5494a7 0x3dc04481a312c9) (w 0x28c454e4965805e 0x1c0048138992f 0x143406f81449933 0x326e06e811a8a1b))) (q (q (w 0x327617882871839 0x28223aec3950eb9 0x9e438d4c9f848e 0x199434081249943) (w 0x56c0b1878c824b 0x199620a852882b7 0x512340c2e50c65 0x1ef43e6478d934a)) (q (w 0x9e422985fc8f7b 0x8fc03c80ac9947 0x760de801c994b 0x85e19d82170289) (w 0x19a2653c61f17f1 0x1022654c1210246 0x113c36e4cab80f2 0x124405c8678995b)))) (q (q (q (w 0x6245094679892e 0x32c642c87d2995f 0x32ce13c895f0bf1 0x20e265ac8ad0fbd) (w 0x1f8265bc80503ae 0x20121d7c7d3075e 0x10643f048bd917a 0x32ee0b087a49973)) (q (w 0x1e9265ec3690ac9 0x1f020afc78f02be 0x1f2a65fc7ab02aa 0x3923e5c7b502aa) (w 0x12260a181490912 0x21d24bcc9790fbd 0xf6c02d4cc1804e 0x238c1ee85e89987))) (q (q (w 0x1840554cc593fa 0x331e09784e680c3 0x3242664c38115e9 0x21ac4ab4c9182f2) (w 0x222a665c56b12af 0x28ac3ec4ccd8702 0x160c4a04ccf8c8a 0x333e0138cce99a3)) (q (w 0x2702669cb6310e9 0x271a4e0c029093e 0x223c5b049c781e6 0xac0d3488f8492) (w 0x32162b58c8499ab 0x2f665038bf317b1 0x20fc41c8c1f16a5 0x20c43068b3097e7)))))) (q (q (q (q (q (w 0x267a598c833106a 0x16d43bb4cd78846 0x66c0e2856099b3 0x21dc2808bea99b7) (w 0x1dfc65f4cdd90ea 0xc423bfc8750f96 0xcf41894311867a 0xc5619e83148627)) (q (w 0x1d82187c33d061d 0xcf44554761867a 0x22ae2908b7c8f97 0x27925bec2f3181d) (w 0x146429649e58a3a 0xc161a083048a5b 0x2fc255cc33d1571 0xcf451c4bf18552))) (q (q (w 0x16261b185889473 0x327a478c34711e1 0xcf44fa4c0f868e 0x1ae619e86b893eb) (w 0x282238bc3410e2d 0xcf452f4a09867e 0x1c0628c870094bf 0x17d2291c5231915)) (q (w 0x148438a45f5867a 0xebe01383ae8e2b 0x5ca529c02714a5 0xcf437741738682) (w 0x22861a088a08ddf 0x2ef228ec51d0cc9 0xcf462945218a42 0x147e28f87588ccb)))) (q (q (q (w 0x148a28cc5191781 0x2fcc4194523868e 0x2bc453547599082 0x1c2c4b08598977b) (w 0x113c13a87868b33 0x2ad42fc85b90b76 0x1cf4306853f0d6e 0x16e63c287550cba)) (q (w 0x1e72298c5310fb9 0x9260eb8cb70492 0x139a3cec9cb098d 0x13a461e4bc188fa) (w 0x30f428486f697e7 0x12de25b8a8898a7 0xdfa645c28d0019 0x67c600437f8a7e))) (q (q (w 0x32fe30687e2993f 0x2212598c32f1661 0x1f3a65fc7dd197e 0x31c3e74cdf993e) (w 0x338e58085ea99c3 0x305a0adc15b0fb5 0x27ac3df4ce5811a 0x6fc62d47bf8ffe)) (q (w 0x1f1a0dfc941128a 0x102a598c8011662 0x3192673cba3045e 0x10741d74c6582f2) (w 0x1f7c3f4878f0faa 0x10ec4d743af96b2 0xebe1d787e08877 0xe043f8843313bd))))) (q (q (q (q (w 0xdde235837693bf 0x1e943dd81510f1d 0x33a663f817c82a3 0x1f62675c6110f0d) (w 0x64c5eb4ced918a 0x33c6148815899df 0x28ea5d5c0831755 0x6f40d34cf385de)) (q (w 0x33de123822499eb 0x1ff20b0c1610f51 0x3f44dc4cf98c82 0x8542e64cfb851a) (w 0x23411c8ba30816 0x2ada1e0c1ef0782 0x1736079892b136e 0x26de3f08027197d))) (q (q (w 0x1b8c5188b2d1095 0x26da371c875153a 0x29fc6344ab78c86 0x33c54f4a7f89de) (w 0x107c5864cbf85b2 0x15ac4428bad0bba 0x332c176886b0e8e 0x305e0428c16961b)) (q (w 0x21fa67cca2b19f1 0x107c128824d164a 0x2a3c36784fd09f2 0x33e4435887510ee) (w 0x332c1a98b0c99f3 0x26dc0138cf90fba 0x17c05649b7956e 0x1f8255bc1670106)))) (q (q (q (w 0x181416c49b7936e 0x33e617787a4961b 0xbac1034cfd9476 0x59c08d420785da) (w 0x33d40554cff81aa 0xed41f649e793ce 0x340e0b381429a03 0xa940a78b8716cd)) (q (w 0x2d9a5c3c2950546 0x26dc3f24b839706 0x254e4a98608936f 0xc161a088b30609) (w 0x1da459c02719a5 0x20c46140778852 0x31662298c589187 0x18b417685710dc5))) (q (q (w 0x214c30689c9164a 0x341643586cf0f0a 0x1a4a683c0271455 0x5c40a34d0995e2) (w 0x34363f38a2a9a17 0x343e3ea89cd0fbd 0x1f8a677c25d19dd 0xd244334d118a36)) (q (w 0x201c30684ef14fe 0xf744d54349867a 0x219e510840706c2 0x8da53fc33d155d) (w 0x3412557c25d0326 0x1b846494d13867a 0x2c941218b2d0dc6 0x21dc43a8a8f09f2))))))) (q (q (q (q (q (q (w 0x228c382886b0d9e 0x1b862f787fd067a 0x1e1c43f83910ab1 0x92c55b879690ff) (w 0x10445eb817f10fe 0x2254006487f847e 0xb6c17687ad10fe 0x13e459283571496)) (q (w 0x1b3c394874b09fa 0x1e1443a8877151e 0xcac19e852510d6 0x208c3eb86e10f9e) (w 0x341440e46e18ffa 0x2e2a40dc4931036 0x15a4571481d97c6 0x2a02411c62d0caa))) (q (q (w 0x1924459487f8c1a 0x292c3288872912b 0x21ac367887505de 0x1ec468987b69503) (w 0x206c07d8a810f52 0x112c3c5888d01ce 0x228c38287cf09ce 0x1b8a3dbc87509d2)) (q (w 0x255c38f82ed071e 0x1edc5928ad50ad2 0x1b3c4db88770822 0x1f3c459864510d6) (w 0x2b0a371c8950fce 0xe542f18a9d0b66 0x272431682ed0ad2 0x1d8c20887730c1a)))) (q (q (q (w 0x101c40e47b790d6 0x208c0fd8bed0d9a 0xbb40df85e90bd6 0xcac5478357047e) (w 0x1dcc36787b7100e 0x1d8c43b841110ea 0x74c33546cd90d6 0x201c41d8a9d0b42)) (q (w 0xbb4326860d071e 0x15a44ab862d0e3e 0x2c9436683a715aa 0x1b3c3b189950822) (w 0x21ac4f4887510ee 0x1b360678a0e871f 0x1b8c0138645071d 0xe3e4db88b3112a))) (q (q (w 0xe3a371c78b1119 0x101a1c7c8b30c82 0x2e24660478b92f6 0x1f9e1c7812d0f6f) (w 0x1f9c00681290f6d 0xd243fe47b7871e 0x1edc3254349867a 0x75c4f587c88f6f)) (q (w 0x14943df832b14be 0x337420889e08fcf 0x1f9c3e788c310ee 0x47402a812f004e) (w 0x22bc30688228fcf 0xa6411f81b303fa 0x1c6c4258a5f06ae 0x1d8c3b984110656))))) (q (q (q (q (w 0x21ac3df88770d9e 0x34059812b0a4a 0x47415b87e7004e 0xe3c4db87b7159a) (w 0x334a3dbc6470533 0xa6432287b70692 0xd2663887968533 0x1e5e02b804f072d)) (q (w 0x27c23dbc6430531 0x1edc14c86e1004e 0x1edc68687d88dc3 0x28144f08c728f6f) (w 0x21dc43a87130822 0x154461802710d6 0x26dc3db838f001a 0x1efe4a981588f6f))) (q (q (w 0x1b843db80cb019a 0x19042a48299071e 0xa6614c863f0532 0xe3e3ef85210fa9) (w 0x1f743f187890fa9 0x257c55a46e18fb2 0x10dc5a088668f6f 0x1ccc48d87d70dc2)) (q (w 0x1b8614c89b70a4a 0x1f4c4af832b0a31 0x191c3f3c7d90fc6 0x1cca370c91b0dc2) (w 0xb52403c52514e6 0x201c38182f1170e 0xd2c04280ad13ce 0x34684805f086e)))) (q (q (q (w 0x2d9c2928733029e 0x1f9a381ccbb01f6 0x246c370870319f6 0x2e0a370c299136e) (w 0x1f9c381cb67025a 0x1b8614c86e11236 0x1e1c45782ed12ad 0x26642dd8a5f0176)) (q (w 0x312240dc32b03ae 0x19e42e0818b0482 0x305c3ea836f0a3a 0x185c1ea881b0fbe) (w 0xcac28c86590c32 0x1dcc3898b630a52 0x1ac43c288ef10d6 0x1f4c3ec80390d2a))) (q (q (w 0x17bc2e782b70fae 0x32ec08585250e66 0x2c7c349451d8fba 0x277426a83a70896) (w 0x16ec62744d589de 0x189419581d71332 0x146432c81210c32 0x17bc5b1832b09aa)) (q (w 0x1a54358886b0ee6 0x1f6401c89e90e16 0x3428e80fb0fa6 0x1ccc65d89b7056e) (w 0xa64090c7dd0a4a 0xe9c09184d889ab 0x19ec21b8407000a 0x1f643e980f10faa)))))) (q (q (q (q (q (w 0x124c1b4837306de 0x112c23587d70922 0xa4407980d501a2 0x23bc38584d50166) (w 0x42c321878513d2 0x32ec3998b670fba 0x149415b891b0f9e 0xdce3708299136e)) (q (w 0x48614c87030241 0x289c16a8cf50235 0x48406580c50182 0xdcc65d891b0f9e) (w 0x30614c814f0dc2 0x1f5421b83bf080d 0x18c2090c36906de 0x8a42ad83530be2))) (q (q (w 0x124433c80110316 0x48601c8121092e 0x4843eb80fb1371 0x1d8c47787290d62) (w 0x1f4c63187850d2a 0x343248b870fc6 0x149439989b7056e 0x1f3c3ee8cbb0216)) (q (w 0x48614c80c11236 0x2d7a0c5c5cd1975 0x1d8c4af862d0b72 0xdce3e987cf18c6) (w 0x13a434983b309cd 0x1f5c1e8846910c2 0x1f8c3e983730656 0x32ec09080f30316)))) (q (q (q (w 0xa64060891b0fba 0x2d9c46b80c10c82 0x2502060c2990182 0x24ec0f280350b26) (w 0x53c67788c31756 0x1494399825f1976 0x62e336892a8243 0x62c3f189230f6d)) (q (w 0x191c14680d10896 0x3406a80f30fba 0x1f9a0c5cb671976 0x304090818b004e) (w 0x179a1b9c9b70532 0x14541b083e10b26 0xcec0338219028a 0x11940c982f11326))) (q (q (w 0xa4406882d905a6 0x3cc06a83730c86 0x2d9c12f8121001a 0x53c2928cbb0e66) (w 0x4864db80c10532 0x1e1a1b9cbff0019 0x185c29489dd0796 0x255c389870b0c32)) (q (w 0x13bc43589e910e6 0xbc43ec817d03f6 0xb64169819305b6 0x9c1b980cb018a) (w 0x32ec39987dd04be 0xa642928121023a 0x2142090c9b70182 0x24ec28680ad006a))))) (q (q (q (q (w 0x97c461805f0106 0xdcc321818a86e7 0x32ec292873316ce 0xa640a780c10242) (w 0x10dc206418b936e 0x80c53444d58116 0xbac22783d10caa 0x18b42fd832b16d2)) (q (w 0x1dcc3b1895f10e6 0x14763c2875518c6 0x1f5c41184370d25 0x9bc4af851d0656) (w 0x354079825f01a2 0x1f8c63187730ec6 0xdcc00680270fa6 0x14943998b67029e))) (q (q (w 0x62c4db80c11976 0x62e14c81210fba 0xda41b784d50fa9 0x112c23487d70922) (w 0x343c288ef0316 0x2d9c3ee814f06e6 0x30465d85250e66 0xa640908027136e)) (q (w 0x11b414880d08317 0x3407980d50316 0x3040a789b706e6 0x2d9c29287331976) (w 0x2d9c46b82990242 0x32b2060c2990242 0x10dc5fb412188aa 0x2a7c01089708317)))) (q (q (q (w 0x1c32086490c8a 0x26ca14cc19d0012 0x16d439b44d58766 0x30cc4d9451d93a2) (w 0x285c02e88e90b73 0x23a432086450a9a 0x170646a805d0956 0x17022e6c8dd0fb1)) (q (w 0x9b22e0c05d0956 0x265c38f45e78382 0x17c602e8a010866 0x1f84123856b0a39) (w 0x23a43ee853f0be2 0x1f7c3f185c10fca 0x1904322854d142e 0x14763e788e90fa6))) (q (q (w 0x8c0108641153d 0x192414c80090a3a 0xecc4c284088a3b 0x19b64d7805c8be3) (w 0x2433684270be1 0x3fc1c1805d0c82 0x23c4b845f18a3a 0x1c2f88679833a)) (q (w 0x1b8667e87e08be3 0x53c29d843b075d 0x1f9402e84ad0dc2 0x2d943e787dd0b82) (w 0x1742f8866d0a12 0x190428e80ff0012 0x1f3c3f488ba8877 0x2d4a2f8c7e10fbe)))))))))) (q (q (q (w 0x1e043f187df12be 0x192421d46e18ec6 0x185c0e787868877 0x89431886330fa6) (w 0x1b3c369886310a6 0x5f414b82ef06b6 0x189c4d5823f0b8e 0x2a7c0bf819916ea)) (q (w 0x1f743f280090cb6 0x53c21c83c906c2 0x1e942e086411512 0x19b42848365095a) (w 0x1f3c28e805d01fe 0xcd4475443b8876 0x10ea2e0c7e30f76 0x159a14cc2990c92))) (w 0x29ec1c384670a9a 0x191428e82990346 0x21dc8d50533 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(11,10847144907794660253719),(12,846849518089057877544720253000),(13,59485062437019035034756677438475403335),(14,126455515504777),(15,109412682498185),(19,63),(46,1835103),(48,62870636653077122505597064),(55,238048227229728),(56,9150670554527931367533),(58,918845935957803149),(59,72845492303143909704466573),(64,2877773149089082458118),(96,74961887142613322434355294),(99,1040432681274704047),(105,1103514961828012178),(113,4949432886693967323635782427803794),(130,117659959230615),(131,12618009843415447429145),(144,34759827421229969580310534),(146,2139948428184489377798),(154,119859250954395),(155,123709286916303),(158,7932924208295196156042),(159,111834567592453638510764082),(168,85772108693537),(172,968375087236792467),(173,123155772473377),(175,83572548182049),(176,837753100084658209),(181,123708816728209),(185,2312459644814519774913872125100079),(186,222104838832168),(193,31131758528153741401669642),(194,13208413748962376736809),(197,1085487920612253835),(200,6126015639875800311292665824362536),(202,6899893028269067485329),(223,614091105900292554434501009580),(225,594274089419844137426158207116),(229,70124486732194071539032209),(236,32340684347767820887670790),(237,96768164479022),(239,32038452888361113923944458),(249,837766849148313738),(256,155582103371782),(259,36574027811894756190429241),(262,1053944578862850186),(267,544750745893543643508466991252),(269,8744693534779314937998),(270,101167351849095),(292,594281947880267333963476230187),(298,33851841631294956146851856),(308,131953275027600),(309,1085481323207401670),(320,36272091640008663909163026),(325,9003105606938620502163),(332,120408805269599),(342,136355885252793),(349,1378133375638200343),(350,1040432681274720431),(385,136351858475160),(386,423369154452783121),(390,7505387856700126030729720984199195),(391,1414163272303001642),(392,1414163272303001626),(393,1414163272302936090),(394,1414162721943142426),(417,1414162722278776874),(418,284758551638698843234070356047),(420,8043708236831950323793),(421,114363102224523),(430,1121520012408012934),(431,224857711607857),(437,297137346941367964621597106216),(441,4888602985113667842125120987603083),(443,8966158069548157690003),(447,36574286205943719886905426),(452,8523413693231168536710),(453,1670901989926207548),(455,12766200854575686836250),(459,8486466158039661658246),(462,109413823348873),(471,8855491110955570561071),(472,32039633624114613744893962),(480,8855495627750747005067),(481,130305953980587),(486,1630361895557636173),(488,4464630031478080127036),(530,29017319088589939268976656),(534,1085491219147604166),(535,1121528814205788361),(536,74962293200719307437867211),(541,117660026200159),(543,132506252378321),(544,123709286916241),(545,1085494517279621265),(547,1080981022584717456),(556,28715419697600355663151122),(557,34458149440711615975153682),(558,846853145309238580850876645446),(572,6936818046012461760659),(577,16645005554),(580,465519862336850895076083253388),(583,299616552599009877521965965362),(594,113811198722191),(603,1085491220019675289),(613,1040445877024596103),(615,1085495068646301872),(618,1121520016971915467),(621,34760122461037210118594582),(623,113809252540462),(624,70730204160228680669446282),(637,1837521980522823709),(639,224858248552505),(646,66196547657538609962229900),(651,1013429776415981724),(652,522470889196339260),(653,1540294300586926150),(655,4243192539750297124886),(656,12765628834750780792858),(657,34760565381070958293868591),(662,12987016787981838319633),(664,126457662332999),(668,8486515701484189466785),(674,4206335084795594637352),(695,1040449725315334286),(697,113643491678315715204898855),(700,33853797224871843798024232),(701,36271648864101102483046444),(704,936862535235256395),(707,1121523314097201318),(708,1121528813467541680),(716,1032477055856009047308482863186),(724,13577312604388260962351),(725,16242204843),(732,9187514500331408638159),(736,8928926759741907468320),(742,14631419999),(746,36574175444404035956178976),(755,1080965627274166416),(760,72544183036809754673209400),(762,940939013525358918276846411805),(768,134702658117778),(786,1990762),(787,132506722082992),(795,933994),(809,14020070494803673833564),(814,28454928446),(815,213856219643910),(816,209469381222516),(817,216055242899462),(818,11585037196439035723823),(819,213308745809960),(820,222652312666118),(821,224853617901608),(822,14430077023),(823,3481969),(824,3579091739247529934880),(825,3547451),(826,1121529363692978356),(827,34760565381074806249078826),(828,70729798237272470224715911),(830,3318039),(831,3186971),(832,206716307046455),(833,1711429987989159965),(834,3318043),(835,118209782145048),(838,3318049),(839,3350817),(840,216057524879400),(841,8486470663288824971398),(842,28991799358),(843,114363101438023),(844,113643491678320666631372852),(845,162181455118376),(848,3186987),(850,164378196393990),(851,1532018),(852,2213825487468602064910),(854,69521315270132641979064454),(855,20334755902),(856,3547439),(857,9187564044322335940742),(858,3186995),(859,13355929156955920621615),(860,747786514375139103323181146126),(861,3383607),(862,50179614501320403205255507223513284614),(863,7674777888649368436870),(864,3547447),(865,3383611),(866,3416379),(867,968388282986668167),(868,2842939),(869,1040432681274695830),(870,116010826260627),(876,3547457),(877,3187015),(878,3099395317538511470598),(879,218258695880776),(880,13909962057341201080370),(881,599232500034115663481835536518),(882,224306009833544),(883,64685206127272410331078795),(884,124829265653053476420935767),(885,1666395090622799925),(886,7933036814229268979851),(887,11437499272096421175318),(888,3481935),(889,3514703),(891,15101165721),(892,186372858675272),(893,8523413684433464967302),(894,3383639),(895,136901614297260),(896,34760196396652087761698838),(897,842258351462817825),(898,3514711),(900,1630365194696540234),(901,3416411),(902,3514715),(904,100949254004974105169363023),(906,3357663246472329019406),(907,2213861516815712436238),(908,3023201),(909,423371354281492506),(911,74962293200719307437859016),(912,12322848430735546228806),(914,3383655),(915,32644945066125572801159182),(916,3449191),(917,3481959),(918,75264524642109965081100456),(919,1008924526245576761),(921,15033565217),(922,7261399777570449922909246547361830),(924,32644945066126123295170586),(926,3481963),(927,2974031),(929,4464630041924447559754),(930,74962293200719307437867208),(933,123159933321309),(934,968391031765778567),(935,13577312604388663763017),(936,203967528075320),(937,8265082711149895884847),(938,3449203),(940,916150591401302634678472015922),(942,297140974715045566830726447156),(944,1414180314733232157),(947,4464621031426389311544),(948,1040449725315760270),(951,824256598411174023),(952,11806195462790361382941),(954,8486484121854260568154),(955,522476936711864382),(959,594273484292761436827440349246),(960,3383667),(961,55616491349509745386070151),(962,28186492990),(964,4243215057748434214974),(965,1085484072322023622),(966,7711459685072970612876),(968,95667176218673),(969,1116992772810154000),(971,8486466158036507517062),(972,1630427866859126826),(974,74961702814824861019668632),(975,131953073455153),(976,1089950282781990928),(990,1116992773615460380),(991,614091710067986915769934299283),(997,11142315338119512449038),(1012,131951059410991),(1016,1040455773166624934),(1027,1085466478121852961),(1036,129666223386726832070721558),(1046,13355924648408021327914),(1057,100949475365906288218857546),(1058,1058470171474796714),(1059,113813011112078),(1060,819738705199718534),(1061,423372453860212768),(1062,1058459725644046478),(1063,932357836364963985),(1065,3449209),(1066,3088705),(1067,36574286156376083016319008),(1068,11437499272096421175334),(1069,995413729243398294),(1070,11806425166162566578193),(1071,73450914556265487358607560),(1072,14430077081),(1073,3383599),(1074,1085494518957400233),(1075,614091105900292572028834799814),(1076,1693419988130340967),(1077,27716730942),(1078,69823804979453883109982342),(1079,936862532081139847),(1080,3468402267056396288026),(1081,544999332894982200),(1082,436900847075967008),(1083,436900846270660640),(1084,4464580496828504932390),(1085,4464634545523806453830),(1086,131951059804241),(1087,36574249231380332807684128),(1088,34760565381074805980643366),(1089,1697913690944749606),(1090,4464634545523806421054),(1091,1117024664621293736),(1092,9150666051479267770566),(1093,116562125701262),(1094,599232499111764944048062873734),(1095,34155991750262405615443985),(1096,1053962173196869770),(1097,116562259992721),(1099,1058448728514674830),(1100,91277699689437103546294314),(1101,896317493198766215),(1102,968382784086392978),(1103,13613976375965979590694),(1104,1441214006924009504),(1105,28723363902),(1106,129204092354606),(1107,12483739711),(1108,13651113095330943262802),(1109,12322906976431257542726),(1110,11142671185715952746510),(1111,34456378341592113233592338),(1112,1396182408629731366),(1114,936862535705477259),(1115,1121523862913589427),(1116,175925820325936),(1117,4464621031426389114928),(1118,8855274904080005603375),(1119,132505110650929),(1120,1044962122311065775),(1122,85768014356507),(1123,55314591967526261657600136),(1124,1441184870067208224),(1125,3514721),(1126,2892097),(1127,3579078221850168655904),(1128,3449143),(1129,616566985867583821208428699680),(1130,14631485535),(1131,120407060603014),(1132,102814874558598),(1133,3383643),(1135,3468267135425726201894),(1136,1013431426891784399),(1137,1040449725382910154),(1138,3481903),(1139,11843088944889862602766),(1140,14362984543),(1141,4464630013883746549792),(1142,2629943),(1143,3449175),(1144,3800452647788931833870),(1145,1040432131183337622),(1146,3416445),(1147,1117015865104793657),(1148,213310893555784),(1149,1085495067438088337),(1150,1491007),(1151,111829918476942290041921591),(1152,29319919527905869487800352),(1153,164380478373928),(1154,986402131471908998),(1155,1094477526137757831),(1156,4243165518152533065754),(1157,12550070355),(1158,28454928443),(1159,1013423729370775712),(1160,1044962120432017583),(1161,1040432130981970062),(1162,4169446097500903030832),(1163,423372453054775325),(1164,128653330300989),(1166,8892344067255361183910),(1167,13208413754460270542886),(1168,128650578813027),(1169,133056611278947),(1170,66196252509633430609363084),(1171,932347939015483531),(1172,828762947018899495),(1174,1085491219214500000),(1175,1080987070167130256),(1176,3383659),(1177,4169455099202062680104),(1178,98967926169768),(1179,1040445877024571527),(1180,101167351906343),(1181,6494024117452704669832),(1182,3039553),(1183,130307833077932),(1184,1085496168627437740),(1185,8486488679886492393677),(1186,74962293200719305290121384),(1187,833263249520951440),(1188,4280058990355221512224),(1189,932325396946477190),(1190,113809252556943),(1191,72543814313632103021019278),(1192,1914089222441615402),(1194,1878064824006098994),(1195,544992735825215544),(1196,101716906614956),(1197,17833685210871661313736710),(1198,1918659564040838266886),(1199,16643956851),(1200,3416435),(1201,11806425148020893278240),(1202,8523328107792261324935),(1203,93694038682141518159069203),(1204,91277847263391892178780174),(1205,1819518574713471015),(1206,1117021357562339383),(1207,1666398390298755122),(1208,8633913992245169733770),(1209,1711429987989159996),(1210,136349642858551),(1211,93469629595694),(1212,16108044397),(1213,132505379938511),(1214,118211661652110),(1215,13208332681418425950255),(1216,1058466322848465038),(1217,36574249222369283047620663),(1219,1693419987928932408),(1220,127008760782983),(1221,1693419988063158328),(1222,103915594293390),(1223,96218677321870),(1224,109411771653779054783848495),(1225,4543799557155107736773363735101585),(1226,3416427),(1227,1085481323139809415),(1228,3948026603128125538351),(1229,8302003222551797006486),(1230,8302003220902260686987),(1231,1657386792460615728),(1232,123709890977992),(1233,14832730312),(1234,1810641),(1235,936862535503896711),(1236,7933036814230610911367),(1237,9150670557827942711496),(1238,16443343048),(1239,15101255884),(1240,968389382498336903),(1241,16711950540),(1242,136351858401432),(1243,1117024664419049566),(1244,8486326530506415587462),(1245,1441184319505956881),(1246,100617260679225),(1247,1532010),(1248,13826056343),(1249,1058466322915647686),(1250,118209782145162),(1251,828762948898070675),(1252,544998783139168312),(1253,123709354016928),(1254,3948017612972844769342),(1255,436899197137535038),(1257,130307833176236),(1258,1121528813870252208),(1259,931027632500442595833229344793),(1260,1085496168627806416),(1261,1040449725517127830),(1263,596756922740577786780485795984),(1264,114363102093451),(1265,3579082731498653351962),(1266,1585320400450560032),(1268,27918057534),(1269,436900845062455325),(1270,824251651682672790),(1271,100616656593031),(1273,226507180834876),(1274,423370803921633306),(1275,3468267139824309649430),(1276,114363102478471),(1277,1085496166949920910),(1278,70730683825120790760251596),(1279,932356183674699911),(1280,1085491219147604103),(1281,8486466158589753508040),(1283,8486331036855090659496),(1284,544987235649716256),(1285,13208413754460270772294),(1286,824256049930616982),(1288,1040455771153162409),(1289,13208386729564038815782),(1290,1044962122311319758),(1291,1040455772629557383),(1292,936862535235461255),(1293,8671005660219488985293),(1294,71032878418060948539039944),(1295,1080992019110232231),(1296,8634058125577939419334),(1297,98416425255046),(1298,1121528814205984976),(1300,101167352135815),(1301,53332421361696),(1302,1121528813870399654),(1303,34156102430726847872761873),(1304,27448025128),(1305,32644945156215159615086621),(1306,14631461015),(1307,1053937981860438159),(1308,232760536037143348928926007322),(1309,4464621029224211669024),(1310,72846488431799445792161824),(1311,7626953603620156553542271293120534),(1312,6936696433977169379421),(1313,264944558653512676857186967592),(1314,9187564044875917402320),(1315,1094492920239800467),(1316,1040449725516660871),(1317,11806461196059500052505),(1318,1950092727538876448),(1319,279806791112572900514021892156),(1320,36272091640024608841080881),(1321,1116992769454735392),(1322,9150521906047507890285),(1323,14020610977884839313457),(1324,4746653365566915466453483746058440),(1325,12322934001327489499150),(1326,792727003308638254),(1327,423371354281426970),(1328,4464634517483306614809),(1329,4169446102999400841278),(1330,103916265373864),(1331,75264524642109967228846280),(1333,118211594018951),(1334,9187564043773251289260),(1335,127008760471591),(1336,1932097572764876880),(1337,132503232192657),(1338,98967926202513),(1339,968389381894381703),(1340,62871706699349633019265160),(1342,198465338834984),(1343,175925820325920),(1345,127008761258150),(1346,1855517135095595040),(1347,63475173277808086433841299),(1348,1085491220020101280),(1349,1085496167017054409),(1350,1441218408795824169),(1351,51681006321696),(1352,132506856513737),(1353,940931148387079202435282485308),(1354,1085491220020125856),(1355,1085496168560591049),(1356,1094477526137757862),(1357,121510733349021),(1358,224306882388040),(1359,8929061901822569136274),(1360,136905574121529),(1361,9187564032779745624237),(1362,16711868620),(1363,1121523315976560841),(1364,1585320400987529296),(1365,16711778457),(1366,1121528814138884321),(1367,1085468127255675049),(1368,175925820260384),(1369,17531343052985563827470346),(1370,4280162592940142247998),(1372,436899195593818144),(1373,842273747646120104),(1374,118211594469399),(1375,53199119357155448965939336),(1376,6368958884011645846577117779017768),(1378,1053963823470960778),(1379,1044962122311327951),(1380,1035945575999725770),(1381,1711434386572542012),(1383,1612398074985767010),(1384,14832722120),(1385,8855486620551492485288),(1386,1085496168627699915),(1387,9187564043225576104141),(1388,1058460275534569670),(1389,9187564044874306650313),(1390,9187564044874642219212),(1391,1085485721589465289),(1392,136354475983053),(1394,8634058129426297249993),(1395,133606837706953),(1396,544759813907237043329574289551),(1397,13208332681419164295238),(1398,13355924648406880313355),(1399,1044962121035997319),(1400,133055538421906),(1401,1040449725315375251),(1402,1117024664487215302),(1403,100067437764751),(1404,936862535436583047),(1405,1540294300586926102),(1406,576949579437753854169768378502),(1407,828762947891437703),(1408,1049465171377447046),(1409,8892375600151817486536),(1410,1121528813870399686),(1411,136904298864847),(1412,16443654324),(1413,6899911046515666509959),(1414,1094490720210043030),(1415,111611974123661),(1416,104575551798932480008347677),(1417,32038674276311596202786826),(1418,436900845062586397),(1419,136351656902713),(1420,579421832554398342737652990090),(1421,968387729405624455),(1422,1040432681274515591),(1424,936862535503962251),(1425,103916399558813),(1426,1441218405373222944),(1427,213308745850927),(1428,123709890822301),(1429,1441184319908610073),(1430,222104838873135),(1431,1058459725644292241),(1432,7707914884910832174187432563908710),(1433,792729752825897095),(1434,1085463729074946190),(1435,932356186829086859),(1436,8486322025257252274310),(1437,1044962122311000233),(1438,4464630013883679244313),(1439,6863017558368784269427),(1440,126458200121478),(1441,123705595469969),(1442,8117409665079062012051),(1443,8117414157133615882380),(1444,1049465169229701263),(1445,1040428282691272873),(1446,544755278406032920444406988938),(1447,1040448076048335047),(1448,10403111055),(1449,13651113095330943262770),(1450,8633913987295756763182),(1451,1085496714558021774),(1452,113259361722383),(1453,1794162),(1454,16711794783),(1456,13577312602188029493265),(1457,14630527069),(1458,73146875099735434166681735),(1459,10469777441),(1460,51681006338090),(1461,17531121683048928624328710),(1462,56826413423925238221193362),(1463,1094503917571063974),(1464,6862977020473640075402),(1465,72846340763301508094984358),(1466,136355080093864),(1467,1121528813467697312),(1468,833266548525547670),(1469,4464639043075850993704),(1470,1121523862846480534),(1471,15053088161831360036940),(1472,73450730012249808406995078),(1474,940945655496914586780666634288),(1478,56826413423925238221193367),(1479,842269348727054478),(1480,123152886276113),(1481,1040455770549117063),(1482,96217066512527),(1483,50180425800181033961131493015947657256),(1484,127558852501670),(1485,101717107900569),(1486,130304208887976),(1487,1085466478122492072),(1488,132503232192687),(1489,1062978720112394410),(1490,9187577558973266985127),(1491,75264561576132708304060583),(1492,6789226075725338370219),(1494,13577348635934797389872),(1495,13577348635934797389871),(1496,1085496168560730313),(1497,179773641162792),(1498,1121528814205984944),(1499,3948013103325701980174),(1500,119853948723275),(1501,1914089222441812010),(1502,8929206034601488801927),(1503,132505379938449),(1504,990912328840593562),(1505,129204227498030),(1506,16108036281),(1507,75264118786714899563806927),(1508,1013423729169260689),(1509,4746653366473757432139193024839814),(1510,128106460790951),(1511,1103483076057931942),(1512,968374535333167238),(1513,8302021236950171861131),(1514,932341891634380939),(1515,96768768655499),(1516,599232499111769452597506064552),(1517,1013426478284095630),(1518,15101141145),(1519,1085491219280551951),(1520,1925234),(1522,8634058125027780444298),(1523,1121528814071316649),(1524,123709890978007),(1525,7600761199081552486428),(1526,8744810635517526139046),(1527,933978),(1528,103916131229846),(1529,123705326968925),(1530,8523413690482456576143),(1532,1121530463808970936),(1533,69521130766643865874161798),(1534,75264635363083714307678358),(1535,792729752087707787),(1536,9150666051479267508390),(1537,1013424278992388256),(1538,1925210),(1539,1121523863249158325),(1540,932341339932188806),(1541,936862533691826311),(1542,828762948898177171),(1543,4464621024276342235168),(1544,1540350927046369350),(1545,1053967119656853683),(1546,9150639029324163661929),(1547,8671005660219421368459),(1548,75264524655624065786445995),(1549,16242204859),(1550,968375087236792473),(1551,1090003059340124272),(1552,18438258805648117498970122),(1553,1085497267669303441),(1554,129206979223647),(1555,13872496542763753201720),(1556,1925178),(1557,1657386792259280913),(1558,842273747109200022),(1559,7708172336237054321208571025776666),(1560,136905372737745),(1562,3579087224650907090984),(1563,1990714),(1564,123709085573273),(1565,8117526762517664342156),(1566,123709823328401),(1567,891425031574052344718489354278),(1568,9187564045425673085073),(1569,130306960687304),(1570,1121520016233332893),(1571,1855517135364096048),(1572,91276187042908412123127846),(1573,132505983910064),(1574,3579087224650907131951),(1576,1121528812594897041),(1577,123709756219537),(1578,72845455256526777952116878),(1579,75264561576132708304052391),(1580,111829881547431942942285874),(1581,8633913992795529773222),(1582,100615582834826),(1583,103916131229862),(1584,508958438899179552),(1585,27716730939),(1586,8929061902373466005673),(1587,2213820981119524413454),(1588,1711431636585504828),(1589,108202661326189092844003375),(1590,1121528813870096557),(1591,932341341542989959),(1594,75264635291046463315312792),(1595,1121528812259319953),(1596,788225053955334286),(1597,842269349196734606),(1598,83568722632727),(1599,824254950418817166),(1600,4169387533112218869792),(1601,16106528815),(1602,36574175471425634928410672),(1603,1540340481685938263),(1604,833266547921584281),(1605,842273747645841542),(1606,2914855805465093472273),(1607,8043708243427744768027),(1608,8929264565456276480169),(1610,6491118844266153455190125421264910),(1611,436900295977967656),(1612,119859250946183),(1613,55617266144289887205113992),(1614,1094492919233421465),(1615,74962256293718160435437736),(1616,4243174508307478405146),(1617,111829881506892948957519927),(1618,7674566190327541407759),(1619,9187573055923462537397),(1620,1824007880823758854),(1621,936862535504150543),(1623,108203104088588605979025455),(1624,11437819058456290058278),(1625,13651707570481151828023),(1626,11142887365099632590862),(1627,8855491099955487432747),(1628,131947905556559),(1629,10201341985),(1630,127558852329543),(1631,8929174493463661822102),(1633,66800715464475091397607563),(1634,596757829619378413292138127536),(1635,8117553796212875042955),(1636,9150666051479267893455),(1637,4464621029226761928760),(1638,1040449725651345550),(1639,15771377696),(1640,8892384612846214152361),(1642,1035937327380496551),(1643,13577312603838504894481),(1644,4280153590688689913918),(1645,1040455771018895529),(1647,74962256293718160435380270),(1648,1040432681274703918),(1649,72846267097939996992471174),(1650,8671005660219421614219),(1651,584378731421040985658298343599),(1652,6752319075129433923726),(1653,299616854830509825973505589292),(1654,119857236893723),(1655,1085468127255666827),(1656,1094492919300546707),(1657,4464621029223607566361),(1659,11142342361366476963878),(1660,10201538617),(1661,69521167570066619963170950),(1663,55616380669045303061651592),(1664,71335294317884045920936076),(1665,56825306493165181198278796),(1667,6510305312),(1668,599232500292500697545736077446),(1669,554663635456612089288302166160),(1671,8634004018602950934590),(1672,1540364119575289926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec07f8b0d1361 0x119c011897c88cf 0x11d421d80ff1362 0x17343a680091362) (w 0xa6621d80ff0532 0x243a684751361 0x119e0048bbc8877 0x181c2b28bc505a9)) (q (w 0x4dc203451d8fe2 0x181e02e84a3093e 0x17424f88b5135d 0x173414c80fd001a) (w 0x1e1e21389ae8e6f 0x235402e85cd0e6e 0xbbc2f847378c82 0x4dc230899a8be3))) (q (q (w 0x128c15647b7884e 0x11ac67886090956 0x2c82156c05d0522 0x18141b389b9076e) (w 0x2142f8446188c2 0x1f943d2840b011a 0x266c25584ad076e 0x1524156800d08c2)) (q (w 0xa643ee87b70c7e 0x235402e87370952 0xab632085cd0c82 0x1f8c230c7430fc1) (w 0x1e0445445f18fba 0x21a443d8763091a 0x1f943f1892312be 0x214c316448d8fbe)))) (q (q (q (w 0x194c302c56b0ef2 0x1f94306837e8e6f 0x1cda1bfc05d0956 0x12343eb47378c1a) (w 0x191415687dd0fc2 0xb6c0bf8878891b 0x3406582d305b2 0xda424d84e7009e)) (q (w 0xecc2058607080e 0x15ac14c805d135e 0x1f9402e84a3026e 0x1ede02e84a91342) (w 0xb6c0bf88830c61 0x3406582d305b2 0xda424d8ae9009e 0xecc20584070c0e))) (q (q (w 0x4dc14c805d135e 0x307c41f853f1342 0x19143db88411072 0x1ede02e84a90946) (w 0x32c598866105a5 0x2ba4027800d0256 0x102c20386070936 0xa6402e89af0766)) (q (w 0x20d430686450c92 0x20dc4d08137055a 0x17425184a90f6e 0x1f3a330c48d055a) (w 0xcbc3e047b78472 0xe9c27387fb11ae 0x21ec3a1844b07ea 0x1954306853f06fe))))) (q (q (q (q (w 0x1cdc2da860509d2 0x1f7c3f187e50c1a 0x123433087dd0fc2 0x191432482ad0532) (w 0xdfc2dc805c86ff 0x2d741bf805d0956 0x2f44250437f86fe 0x173446a8299116a)) (q (w 0x12360eb87d287eb 0x126c4548ad90fbd 0x18162e688d50896 0x23ac42e832b0f29) (w 0x1f3a330c2db0cb6 0xb6c3308bc91476 0x1f7c16b8647076a 0x21ec48f853f02fe))) (q (q (w 0x18141fa8369093e 0x1d8c36c87250f02 0x53c306862d0eda 0x128c4d781370a76) (w 0x1f8c2e688d500ba 0x1f8415687dd0ad6 0x54433043f586fe 0x2f240f980b08c0b)) (q (w 0x5fc16b839d0c0a 0x1b643928051123e 0x1db43b183691746 0xf9c1f4840b0c0e) (w 0x2b44316890f0a26 0x12b42998535135e 0x191c306856b00ba 0xfd427487370fbe)))) (q (q (q (w 0x12a43f187e10fba 0x17415688d50b9a 0x12ac3f241f386fe 0x1741bf88d503e6) (w 0x14e4612843083e7 0x17421989431366 0x309454542ad91aa 0x250c29d8ac91342)) (q (w 0xab446a805d0866 0xf9c3a242ad83e6 0xdfe43383791356 0x2784042814b02dd) (w 0xa1c006833b01ca 0x14ec14c86430522 0x1d445a9439d80ba 0x9bc1ce87e30c1a))) (q (q (w 0x25121cec7a505de 0x26e416c81930462 0x1f7c2058607073a 0x171c1f383dd07d6) (w 0x26bc3f289ab0b86 0x12ac25684a30952 0xab40f9805d0866 0x23a4156c2990fba)) (q (w 0x3f607e86ac873b 0x6fc116823100b5 0x2f4c24e888d153e 0xbbc2e041bf8772) (w 0x7cc0df812f0cb6 0x3f400689af0fca 0x12b43d2814f0532 0xab42e6864100ba)))))) (q (q (q (q (q (w 0x171c1f58649073a 0x12a44d789ab0b86 0x1740f984ab0a76 0x2fa4156839d0b9a) (w 0xe74156805d0b9a 0x10e44d7839c837f 0x6fe02e81f3037e 0x1f4c3f18b3d0f49)) (q (w 0x53c08881f38cb6 0x46436641118fca 0xab623e8473098e 0xe761df89e109cd) (w 0x1741d986f703e5 0x1f940a788d511d2 0x1740b681f287d3 0xfa420543f5829e))) (q (q (w 0x1f941fa88e90122 0x1b2c5088c9e87d3 0x444156839d07d2 0x19042a68af506f6) (w 0x6fc32482990c8a 0x17429d88d511d2 0xfd619587d28223 0x67c3e782470e2e)) (q (w 0x1b3416c82db02fe 0x192423980c9019e 0x6fc46a864100f2 0x228412388e68193) (w 0x5fc0cf82db0f9e 0x31406582d905a6 0x3241ce84e7001a 0x14ec0a782990cb6)))) (q (q (q (w 0xecc2058079096a 0x6fc46a805d1366 0x3263f0811111d2 0x101a088c19f0f9d) (w 0xd9c1bd843189ba 0x17406485090a0e 0x3260df88e911aa 0xab41ce864907d1)) (q (w 0x190429d8645152e 0x23540df805d0192 0x7ca1f4c29911d2 0x24740be8c0d05e2) (w 0xe7400683e9033e 0x2a5c2a682ad10ca 0x192414c86450c82 0x53c47488d5037e))) (q (q (w 0x1f9402e80c90a76 0x2c239839c83e7 0x19042a688c10122 0xf742f5840b0142) (w 0x15fc25a89b3155a 0xa6429d81f3144a 0x3240df88e911aa 0x309413541f380ba)) (q (w 0x141c1b38bb106f6 0x235406481f30a12 0x3260df805d11d2 0x153400689c5148d) (w 0x331405089de83e7 0x222454a87f1033e 0x2b441d98ad903e6 0x14c25584a9135e))))) (q (q (q (q (w 0x1744718381081a 0x7ce06481bf0532 0x19243f183f511d5 0x1f9432d82ef0c82) (w 0x12b43d2853b029e 0x1745f480c900ba 0x32402e84ab0192 0x2982064c1f30b9a)) (q (w 0x26bc47441f38cb6 0x32402e84330872 0x23045e286ca84d7 0x110424f83af0f9e) (w 0x153425584a315ea 0x6fc02e86490c8a 0x1734474826b0192 0x1e1c156c5cd0c82))) (q (q (w 0x267a1d7c05d0192 0x1fa4246865b113e 0x2a7c3e7817f07d3 0x2c02a81031226) (w 0x10d420881bf0532 0x1f84064805d055a 0xfa43e7448d84d6 0x32c16c817f033e)) (q (w 0x139c246800d018a 0x2bd423e84030802 0x104414c8b070dee 0x23542138435037e) (w 0x32409b826b0fc2 0x1f7c2a682ad00ba 0xebc46a86490c8a 0x324299805c837f)))) (q (q (q (w 0x190446a40c9837e 0x3242064c0c9075e 0x3243e841bf9422 0x18340f987a484d7) (w 0x14ec3f284ad029e 0x1f4c474805d0956 0x17421c89ae8533 0x29bc2eb42ad91d2)) (q (w 0x1d5c360866f057e 0x196c173896f0eb6 0x2e42ba8458875f 0x19bc37786530bae) (w 0x1d943b586c111ea 0xb9c1d786310eda 0x1f943d283c90c1a 0x17425584ad135e))) (q (q (w 0x9ac13c88e90916 0xab43f085b50822 0x19243e9854d0532 0xebe32287df0fc6) (w 0x1f943d282e70ecd 0xebc3ee84ab095a 0xa6420882ad0fc2 0x17432486450fbe)) (q (w 0xa6613587e311d2 0x1f3a156c93d0bed 0x1b6445c41ed83da 0xf26172826a875f) (w 0x1e9a1f4c3b3135d 0x100630680c903e6 0x1f744ba86e10c61 0x1914306840104f2))))))) (q (q (q (q (q (q (w 0x1f4c3f187e5029e 0x238c02e853b0c92 0x12b4255829907d2 0xb944c143e980ba) (w 0x1eea200c0c90fa2 0x139c006812b09b6 0x27e406487d1073a 0x1b0417186ee873b)) (q (w 0xe7422584950e0e 0x31f43d2840706d2 0x10043f284d5097e 0x1f5c3e987d10fc6) (w 0xa64064805d07d2 0x4dc02e439d8c92 0x123a1f4c05d0946 0x1f943d2827905ce))) (q (q (w 0x1bdc3e887e312be 0xfa43eb87d3160e 0x32402e839d084e 0x1f8a14cc6490532) (w 0xe763eb87d30802 0x27f41ee8af70bd1 0xfa647187f1199a 0x167402281891841)) (q (w 0x9e4139855b0caa 0xda42d981850b3e 0x219c4d5853f16a6 0x1e0447a83e90fba) (w 0x1d8c3b287251262 0x12a43d282e70c62 0x32402e84ad0946 0x183413585cd11aa)))) (q (q (q (w 0xa643ef87e30fca 0x1a5c43d40458a9a 0x1f8430685cd0be2 0x33243f187dd0a7e) (w 0x1f942e688d5008a 0x1162a682990fbe 0x214c2ab857316a5 0x1d1c3a487250f02)) (q (w 0x1f742b5853f0bae 0x10cc3f08cc90b6a 0x1f7c2a680450822 0x9ac2e688d500ba) (w 0xa643f187e50c1a 0xfa61da89ae808b 0x238c4d585c3135d 0x238a200c4a907d2))) (q (q (w 0x1e5221cc05d07d2 0x1b6432381f310ba 0x14ec0a788690eda 0x6243e78b2f00ba) (w 0xda439289af123e 0x1e94203876305ce 0x17425683e910d2 0x1f742e6826b11aa)) (q (w 0x17420087e10872 0x1f9430685cd11aa 0x11614c80450fc6 0x114213866d11a9) (w 0x11614c85cd00ba 0x1121f4c2530f1d 0xa6446a805d0956 0x1f5a14cc641008b))))) (q (q (q (q (w 0xf7451e440198fa 0x26bc2e6865b11c6 0x1f9425687a505ce 0xa6413588d50956) (w 0x116602e853b029e 0xc4432c84cd0fb1 0x1b4413786c311ea 0x182c1ab86090d9e)) (q (w 0x126c2d981f30656 0x11642a488671356 0xb9c25485cd0cb6 0x12ac3f284ad0f4a) (w 0x14ec0a7826b11aa 0x11432187d300ba 0x214c51f41f38532 0x1d0439d80e70d82))) (q (q (w 0x14f4301870913b6 0x238c1c08af5074e 0x8341f644598cb6 0x1f3c3768bed046e) (w 0xda448f817f0312 0xb0a064c0c9080e 0x340bf846b157a 0x8e40478237080a)) (q (w 0x16840e681d70f9e 0x24c406483a7076e 0x1d8c11f86c10e4a 0x1f744c388bb0eda) (w 0x7cc3f085b508b2 0x173432d86430fa6 0xb9c4d787df008a 0x12ac3f284ad0f4a)))) (q (q (q (w 0xa6413588d500ba 0x23542e6805d0f0e 0x116022863f0532 0x112064c7370fb9) (w 0xe720f9c05d17d2 0x1f920f9c1f30c92 0x17428481f31366 0x8dc3e741f3808a)) (q (w 0x7ce32081f2841b 0xdfc47183db13f9 0x2354022805d0866 0x32214cc1f30b9a) (w 0x153414c87e11992 0x1f8c3f284e90fbe 0x7cc02288d50b9a 0xf9c47189aa8193))) (q (q (w 0x1bbc614437f87b6 0xdfc4d7439d8d82 0x17402288d50866 0xc521bfc1f30b9a) (w 0x21a43b6867319da 0x1f4c0e6827903e6 0xf9c28986471746 0x114306826b07b6)) (q (w 0xc563f087dd00ba 0xf24317839d0ed9 0x11fc42d80e704d6 0x1f742b5831506ce) (w 0x1f94022860d0872 0x12a4064837f0fc2 0x1f8c02e88d50b9a 0x11402e853303e6)))))) (q (q (q (q (q (w 0x1f4c19589728193 0x261c3b2864311ea 0x1e9447182e70fba 0x173427484ad15a2) (w 0x235406487e504d6 0x11414c87e10fbe 0x235457281f300ba 0x17429981f30b9a)) (q (w 0x18fc0644045808a 0x7cc46a84ab008a 0x15fc50a404580ba 0x3260dc8be680bb) (w 0x7ce396857f0ac2 0x103a135c1eb1671 0x1b3c1ab4299878a 0x2a3a173c3130d86))) (q (q (w 0xdfe3e98315808a 0x114529439d847e 0x1f842da8a328793 0x1f643ea87df0f76) (w 0xcac1e44405808a 0x10e668787d88793 0x22e222cc15d0f49 0xcac367877314ae)) (q (w 0x57e0af87da88ff 0x1f9443582e508fd 0x11fe022833d0fa2 0x1b4446d88f5185d) (w 0x323c1738a7f0d9e 0x205c3d58b2905de 0x12ac25684a90656 0x13a44078813101a)))) (q (q (q (w 0x2ac2173c045067a 0x148438786d9047e 0x2ca43ec87df118a 0x13a429984a91896) (w 0xb9e31f82e70fb6 0x10162548b290809 0xb9e17387db0c7e 0x2ca43d581530f81)) (q (w 0x123640784ad0952 0x1141d588c51471 0x1f7c0eb832b0fb2 0x2ca40a8825f0f9e) (w 0x14cc25684a91896 0x54624687db09d2 0xb9c0a884050fb5 0x29c43bd41518c7e))) (q (q (w 0x14ac037871c85cf 0x327423f406f808a 0x1bc65d84b3100e 0xf842748c4b047e) (w 0x54424085250a2a 0x1064173897280df 0x1f7c022832b0fc2 0x18fc274806f0faa)) (q (w 0x1be32187d302a2 0x17a40a8c23f0629 0x624357822a85cf 0x1145274405808a) (w 0x12363b98c6888ff 0x1c22247c5b51321 0x1b2c3e744958756 0x131e5b387da8947))))) (q (q (q (q (w 0x110a266c25f0475 0x32e43ea444384be 0x14ce123835489b7 0x1f7229accbb0fb5) (w 0x24443e745739416 0x173658b835a8b83 0x1eea2ebc3350f99 0x258a2f8c7a502a6)) (q (w 0x5dc66846038682 0x181e0d08b328c0b 0x161a32dcc5102f9 0x55c3c74197832e) (w 0x11443841578f76 0x19865dc87de8b0f 0xb62336ca3505a5 0x114248413d827a))) (q (q (w 0x14be022852e8923 0x135a295c0450a55 0x11426944d7808a 0x14a6022852889a7) (w 0x126224bc045092d 0x1142494499808a 0x136602284d88927 0xff21fdc04507f5)) (q (w 0x1141fc43fd808a 0xffe02283fe87f3 0x21d234bc045122d 0x11448046ad808a) (w 0x1b0e02289c88d5f 0x21aa368c04513ed 0x11443946e1808a 0x1a5602286948ddb)))) (q (q (q (w 0x27a2383c0450f09 0x114451470f808a 0x1976022865c8e2f 0x117238ec04513e9) (w 0x1142fa445d808a 0x1c8602287208beb 0x318a392c04511a5 0x11400c472d808a)) (q (w 0x1cde02288768033 0x2c5239dc04516d1 0x1145884743808a 0x1d460228a628e93) (w 0x2ad23abc0451101 0x1143384767808a 0x1dae02288848ce3 0xf423b6c0450eed))) (q (q (w 0x11438d43d1808a 0x1dde0228a088e37 0x24323bdc045145d 0x1146174785808a) (w 0x1e9e02289988f0f 0x31823d5c0451229 0x11442547c1808a 0x19de02286768f9b)) (q (w 0x23c23f3c04511bd 0x11452f4807808a 0x20760228c0e9037 0x3282411c0451901) (w 0x1146654835808a 0x212e0228cd89077 0x255a428c045111d 0x1144f5485b808a)))))))) (q (q (q (q (q (q (q (w 0x1dfe022877e90bb 0x21fa2ccc0450b31 0x114060486b808a 0xc1602283048183) (w 0x1752438c045136d 0x11464245d5808a 0x21ce5848bf8808b 0x296243ac70d0e2d)) (q (w 0x10cc2f48a0307ba 0x21e6382849690ef 0x2f1a200c4010fa1 0x182243dc4ab0866) (w 0xac44d466d8cda 0x874440c40d10ff 0x220e3368291001a 0x2b12393c3ab0e4d))) (q (q (w 0x22165e58a03000e 0x1d22444c0230351 0x2d2411c46c98d92 0x248c28f4749846e) (w 0x223e0bf8c3e8a3f 0x2e6244ac05f0289 0x3262bf86470192 0x226e16d823f19c1)) (q (w 0x227e1ac860306ae 0x8dc1c481e70a99 0x1032450c2570c0e 0xa140ac48a3810a) (w 0xa160e08c6482b3 0x2fe2104c20912b1 0x40a459c2f3179e 0x1b7245ac0070016)))) (q (q (q (w 0x89205ec477017a 0xbd40e54225835e 0x27520e5c19b0b06 0x2ed245dca25042a) (w 0x8945cb48c38b8a 0x1b643588c94844b 0xb74192835491a7 0x73c0ea866902ea)) (q (w 0x8a41138181030e 0xcfe19f86d90d62 0x235638b88cb0a51 0x53246dc9a50161) (w 0x1a340ba48dd8146 0x1b643b98a928d1b 0xcf419586950dc2 0x239e47a870e91bf))) (q (q (w 0x2ffa474c0270f55 0x45c05848f18016 0x311a480c069028a 0xd04411490d8dc2) (w 0x24461d280369047 0x180a38ec1d70e39 0x1dbc4dc4603866a 0x24560ce88968edf)) (q (w 0x103a48bcc6f1811 0x1dc02d491b89c2 0x67c2b340778816 0x24ae21988ba923b) (w 0x161a49ec60d0c61 0x114c26c458788a6 0x255e29f883c92a7 0x2ab24b1c25d0f9d))))) (q (q (q (q (w 0x8a43e749758afe 0x26165ab817c9307 0x7dc51b800717f5 0xd9c5128a1a930f) (w 0x16024c8c42f12f6 0x100424b458180f2 0x266e3708a849333 0x1faa4dbc7cb0fbd)) (q (w 0x1ae635c8801100e 0x1f1224cc4530931 0xa623e2c7ff0ee2 0xa66359802b000e) (w 0x176a4dcc66f0cb9 0x79c63c49c984a6 0x25564aa870e83cf 0x1a524e8c4370bd1))) (q (q (w 0xbc05749dd949a 0x254432e49df810e 0x2f7459484b692a3 0xc407b88c6896f) (w 0x231e277852a8063 0x17aa3c6c09f0f19 0x10f405849e78b06 0x3540a249e980d2)) (q (w 0x27c61548c0693d7 0x27ca4fac73d0cb9 0x27de2da89f38dc2 0x222611c8889046d) (w 0x102c20683b3169d 0x33c14949fd9126 0x281620c852e819f 0x8f2504c25319ad)))) (q (q (q (w 0x6d42bc4917922e 0x12de0b484b68af3 0x215a507c6f30e2d 0x17a42f1823f0ad2) (w 0x25461d5895090af 0x1f8c22983ab09b1 0x28463ea87d90fbe 0x22f250ac8e70cb1)) (q (w 0x926114822b0492 0x275a388ca0f0e21 0x1b9245ec6cf0ec6 0x19c2209c4170826) (w 0x21e438b45018a02 0x28524ebc36f10f3 0x18343b64a278656 0x10341cc8ad0945f))) (q (q (w 0x20c13643998816 0xf42519cbd7047a 0x9c3874a35804e 0x10d40458398946f) (w 0x1f2251cc4350a76 0x27d42d147c989ee 0x27d617288088b47 0x300a51fc0271335)) (q (w 0x1f8a523c435097a 0x9c38b87051822 0xda4256863f0fae 0x1bdc21a8c5315b2) (w 0x1f942cd8a2e949b 0x1f8c3eb845309a6 0x1ac438582270fb2 0x13a43ef86950e1e)))))) (q (q (q (q (q (w 0x2a643e84a4f804e 0x8a445682e502fe 0x1a5436c86b106aa 0x1f943dd87df066a) (w 0x293c25f80270f9e 0x2d0c629823f149a 0x1e461e84bf095a 0x243251cca390f9e)) (q (w 0x28e416d87bb066a 0x102c5a1823f004e 0x1f3a51cca47086a 0x22243e74a4d84b2) (w 0x1bbc4768a7e949f 0x294e1cf844891db 0x26421d1c3a30b21 0x11ec30d45918b86))) (q (q (w 0x1dcc1958a270caa 0xf6453c461b8dc2 0x26f655d89bc9323 0xe9608d83a51345) (w 0x23724d1c1290285 0x269462548dd814a 0xa3c1d1867494af 0x2e7c11b4a598506)) (q (w 0x1eaa52fc283155e 0xc7411e4a618832 0x28dc4b0813e94c7 0x275c3ee413f8fc6) (w 0x1e3a534c0270fae 0x202a537c7e116c2 0x2054409881118b2 0x91c4cf480b901a)))) (q (q (q (w 0x1d5448d880a901b 0x15342b38a690e0e 0x26ca405c0270c8e 0x25e42ec481582d6) (w 0xdbc24c4a698fc2 0x1d61ef807494e3 0x39c13786491015 0xa407f821d059a)) (q (w 0x202e1478c8b0592 0x155c30a84570305 0x248c3ec85f90bfa 0x1cac3f186470c92) (w 0x1f3c51b865d12c2 0x5f40fd81e914be 0x21cc2b4858b0fba 0xb34141826f0cea))) (q (q (w 0x9c164880b0072 0x2aac0814923851e 0xd0438b4103954a 0x29ee032810294f3) (w 0x1c0968b290292 0x2a1625f85f09503 0x53c2c68a819502 0x29642c28a808b1b)) (q (w 0xa3414786750b1a 0x53c491880b0506 0x43c0a1428f8592 0x131c399812d00be) (w 0x202c0a7828f0a6a 0x9c35687da851f 0xa3c2c6c4e90593 0x45424280e49247))))) (q (q (q (q (w 0xa0c146814b0292 0x248c146812d14f6 0xb22491c80b000e 0xa3c49186490e96) (w 0x1c146835c851f 0xa3e18b828f1016 0x1cca164cb630fb5 0x102218bc14f014e)) (q (w 0x1d1c534435d87ca 0xbfa405c0270dc2 0x314430e8bf90972 0x22ea17fc17702f6) (w 0x10741fe49239862 0x15ee1ca857a94b3 0x19b253dc2f3194d 0x2a0617982870c3e))) (q (q (w 0x2872336c6350cd9 0x1e5a545c13715f2 0x244c3cb4a8f800e 0x127c5a0479780aa) (w 0x5f40c98c5a9527 0x103c1ec840c952b 0x1d1c2ee87e087b3 0x26e42ee4a978dc2)) (q (w 0x287c4488ad29373 0x69c66a8a189123 0xb4414782d69433 0x287e2c585ea851f) (w 0x2ad60cc82f7051d 0x32da35fc8a30d7d 0x66450c48a3848e 0x271e17889c6956f)))) (q (q (q (w 0x3f255ec00919f5 0x98c0e540fd8012 0x22661a388988397 0x28e2561c36110c1) (w 0xcf43b84a3982da 0x2b161a08cf68ee3 0x1e5a513c33d144d 0x1c35f4797809e)) (q (w 0x10e601384388d7f 0x276a480c1671201 0x59c1b9451d8a3a 0x19b631d866c86e7) (w 0x2a4a469c34111a5 0x18a40604a938052 0xd1e1a384048183 0x1e5a202c17b10e5))) (q (q (w 0xe0428e4797800e 0xdce09783728a3b 0xd9a428c02710a1 0xbfc49f487386fa) (w 0xf1217fcbb513aa 0xb943e8493f87ba 0x15e61208578959b 0x1f3a569c8930d8d)) (q (w 0x2cd43e74a95952a 0x1f94229896e95c7 0x1f8c3eb896f8fb2 0x2902572c70f12c2) (w 0x134e26c84d3023a 0x1f3a520c0450fb9 0x16ac2b341938326 0x2be639b87da95d3))))))) (q (q (q (q (q (q (w 0x1ffa584c2c90ce1 0x28ac3ed416182c2 0x1240a64a2b8fb2 0x51a09ac139026a) (w 0x6e43024217842e 0x7145a541a5834a 0x233c3e94b0d9676 0x6e450648cf8fb2)) (q (w 0x2c460278138941b 0x24e004800b0125 0x1f3247ec8fd1611 0x5242634b09804e) (w 0x2b343f24b15829e 0x27d64fa87ea963f 0x2c863ee8c270fc9 0x29fa598c8c51035))) (q (q (w 0x1cfc1fd4b3385ca 0xfa43f0473f8b3a 0x33fa467c8cf07d3 0x23f43ed4b3581ea) (w 0x2cee07a80d091fb 0x124209ac135028d 0x7bc48b4b3d86de 0xaf40cf80f31446)) (q (w 0x59c00f4a238d96 0x26aa00fc0ad0156 0x269458144a98952 0x10644024b038902) (w 0x97612e8a1e8833 0x2a7250fc1ef1465 0x14ae295852f082a 0xc3c02081fd03bd)))) (q (q (q (w 0xbbc3f241df8622 0xb6c60e81fd8f4a 0xc00080f09467 0xd7c5bf885a8003) (w 0x1b3c4b9835509fa 0x1b8430c861711ea 0x9c3ef89f7146e 0x229411b40038fc2)) (q (w 0x7243f28b730006 0x87c16d82fd0376 0xa17ec30902ee 0x65c4f387e5163e) (w 0x1f5c3c689d70fba 0x2cd40738c5d1382 0xcc01382fd19fe 0x354094800b0fb6))) (q (q (w 0x22c3ea814f098e 0xc18c82388007 0x29d41918647032a 0x1f8426d87aa85fb) (w 0x9c00183510bd2 0x3404587df0fb6 0x274c04f80870106 0x3406a81470286)) (q (w 0x5dc04380830e06 0x191c0a784c70fb6 0x27e4d281468007 0x2bc0ca812901aa) (w 0xbf40018a750066 0xe0a78a75098e 0x13a41e884bf0fc9 0x190c01387e3187a))))) (q (q (q (q (w 0xc5a187bb066a 0x1f9417786c28007 0xc84152814285fb 0x13f609681eb00be) (w 0x190c40a82fd0fc5 0x17c43d28535004e 0x185e473897285fb 0x185a381ca471791)) (q (w 0x16cc50a478d804e 0x13dc3c687e11846 0x1f643ef8027066a 0x131c3dd86490c8e) (w 0xbf40bc8002914b 0x279e27b878c8007 0x1f7c4f38c530fb1 0x97c32383350fc2))) (q (q (w 0xbf43dd84c7114a 0x25cc29387da914b 0xd4c1a784bf0f56 0x46c07382c1163e) (w 0x1c1c01788f511a2 0xa843e8800d0e1e 0x53c13782830512 0x268a4f3c0dd004e)) (q (w 0x65403389a381aa 0x6565918a7502fa 0x257c4e8884b0fc1 0xad448582fb0872) (w 0x274c25384870fae 0x4a45a282891326 0x190c3f187df004e 0x5ec3248b430592)))) (q (q (q (w 0xc7c04f443981ba 0x3404389df0472 0x13f406e86470872 0xad4305884a813f) (w 0x279c51787e505f6 0x27c12f87e112f2 0xb240ca80dd09fa 0x190c3248b430fc6)) (q (w 0xbf401386470fbe 0xc4528b23029e 0x27e0b589ae8007 0x155c0bf863b05a1) (w 0x15a429f865d0e56 0x1f8c320866c82d7 0x1f7c3ee802702d6 0x1c1438b416b8a92))) (q (q (w 0x10043eb819595f6 0x19243ec84bf0956 0x1f4401382790fa6 0x112c31a86088473) (w 0x1f5c501849315aa 0x152425f84ab0802 0x1e1c18942fd8c7e 0xb8c1604313865e)) (q (w 0xbf43d2840104de 0x1c1446884bf0956 0x9c3f187170e0e 0x147c3ec42fd8fa2) (w 0x21ec20087d71436 0x17bc3ee84bf0956 0x26cc1b082fd0472 0x3164137816a8473)))))) (q (q (q (q (q (w 0x12ac29c87d715aa 0x1f7451b89610fbe 0x22120b5c7d90472 0x5ac11cc53b0956) (w 0x12ac43b416b90f6 0x1f8c32187d302a2 0x21ec11c814f02d6 0x8e61b08ada82d7)) (q (w 0x2e8411888b31331 0x218c37e87cb0f9e 0x1f5c11f8ab10d9e 0x8c413242fd80f2) (w 0xbf43e98b990192 0x53c1b480a10afe 0x14ec216840b097e 0x22ec4e98ad50956))) (q (q (w 0x5ac4ea857f144a 0xdfa0b5c7df0472 0x1740a7854d0c86 0x8fc4e984ab0a76) (w 0x5ac4ea8a251176 0x18ec49c85588473 0xc5411f85eb0ad2 0x1004248890b0fa6)) (q (w 0x275c395870501ce 0x53c298865d0e2e 0x12ac29d84bf0fae 0xbf63ee87d5004e) (w 0x1f4c38688c50a41 0xd143f186430e2e 0x14243eb85690fb2 0x12ec2558b030a26)))) (q (q (q (w 0x1f543ef80271366 0x8e417e84e90fba 0x18e4304416b82d6 0x319a11cc29119e2) (w 0x1f3c3c7873303ae 0xbf603c84a5129a 0xddc2a482390f7d 0x1e9211cc29108d6)) (q (w 0xbf4354815d095a 0x1f3c3c781d7048a 0x57603c84a5129a 0x57217ec3e90f99) (w 0x190c11c87d307ea 0x1c0c2f8415d8fbe 0x10e62bf8b02868b 0x28d2243c6e10d9d))) (q (q (w 0xa1c5d044a5866a 0x1e1a27ec0c7057a 0x1c3c59887730e16 0x1f4c19788c50dc2) (w 0x1f6427480270c86 0x189459487bb1342 0x1b843b986828a3f 0x1eec27480270fbe)) (q (w 0x30a229cc7e11652 0x1f8c387870b0bea 0x26843ec86e10ee6 0x147c01386950ce6) (w 0x14e4336cb290f76 0x13a451a87e28a73 0x14e428f84390fca 0x14e659487bb066a))))) (q (q (q (q (w 0x2ca43dd84e90949 0x1f52252c7e30fca 0x2b443eb87891592 0x1f6401384ab134a) (w 0x1f8c29c87dd1342 0x19b40b544a5894a 0x1f54388862482d7 0x1f5c0b584110866)) (q (w 0x26843ec80270956 0x5ae25285390fba 0x19b41c788c5186d 0x13a4013870f0e16) (w 0x129459489a10fb2 0x272c62189aa8c4b 0x5ac29c86250866 0xf9c31f87448c4b))) (q (q (w 0x14dc29c816b1356 0x12920b5c625094a 0x21d429044a58a3e 0x14de1d583fa8a3f) (w 0x14e61b7853f1415 0x1262312c1d71035 0x12663ec87e30a62 0x1f8217ec02705f9)) (q (w 0x7242b2466d9046 0x15ca341c19b1532 0x15ce3f087e50a62 0x176a354c41d1391) (w 0x2a41344703848e 0x6c2aa42698426 0x1d1617c8b1c8037 0xd223c3c0091701)))) (q (q (q (w 0x1ab439b8beb09e2 0x2c9c62486668693 0x259a278c2dd05c2 0xf542ce47bf81da) (w 0x6bc2ab43cb8796 0x14ec39941af836e 0xf8c4ea484b829e 0xd942c84863976a)) (q (w 0x1b3c15c88b88b23 0x75c37087a70fce 0x14fc40048758656 0x75c44c48a59006) (w 0x24e637983fe918b 0x1b724b3c08f0f9d 0x1144416804106e2 0xffc1e5839108ae))) (q (q (w 0x14dc4e6853f0a42 0x197439e86f10756 0xb621e5c7170e1a 0xbe457f43ff9576) (w 0x14de30688fe8a43 0x245236ec569159d 0xa0c18348ff811e 0xb6416b802f038e)) (q (w 0x1cdc41541c7805a 0x24564d382d6860f 0x24523e3c3350f8d 0x285a4ccc4090052) (w 0x2dd24d3c6431836 0xf124e4c1c90c76 0x171c1e249cb8c8e 0x171e00389f90bd2))))))))) (q (q (q (q (q (q (q (q (w 0x22424e4c9a71391 0x1c55a828f0c8e 0xe843238a209123 0x22442c7836106fa) (w 0xac1ec82988743 0xa3c323821d033a 0x27bc0af8a2a8533 0x2f942c981c510ee)) (q (w 0x269c1d08299004e 0x87432489c9000e 0x2c820afc6471392 0x2c1c62241c592be) (w 0x7141d0c14f0533 0x1f8c39987e102ae 0x1fa4370899b0ec6 0xb6c4d38643004e))) (q (q (w 0x8ec0f185e68b1f 0x1f3c047819d18de 0x8448a458f8b1e 0x31643ef45e79332) (w 0x1f5c448c7dd0fb2 0x269c013870f12c2 0x1c3e32187e30c92 0x163c387826f1451)) (q (w 0x1cdc40c458f8c8e 0x272c207470f8e2e 0x1c010802907b2 0x104457c48198c92) (w 0x9c2c784330e66 0x190c0138ae4922b 0x116622c878e92c3 0x6e4167826f12c1)))) (q (q (q (w 0x8544a38265156a 0x206448a85eb0bc6 0x57e2c7815f0c92 0x246c0148a6305b1) (w 0x57c047819d11fe 0x2aea0afc649000e 0x163e16b82d90392 0x20664178a3b1055)) (q (w 0x209c4178cf30f5d 0x10d429a8737060e 0x1f3c0af8411086e 0xbbc40c4307804e) (w 0x33aa40cc82f0f5e 0x18c441f820508f6 0x18cc6798a4b1336 0x1d8c34a86d905de))) (q (q (w 0x1cdc35683d30dc2 0x81a102c0270fca 0x208c5d785d5083e 0x1eb43dc87b509d6) (w 0x1cdc35683d3040a 0x9c37087471032 0x1752102c5350c92 0x20cc41387b105de)) (q (w 0x9c29a8205106e 0xf543078424840b 0x1145d7886906da 0x1f82103c51b048e) (w 0x1ed21b6c2ef1076 0x1f941b687ad040e 0x14943eb87e30fba 0x1c143a38763040a))))) (q (q (q (q (w 0x57c04b8a790dc2 0x190c1f780270f9e 0x1b8445e42058c92 0x81e3d28535004e) (w 0x265c4d583dd1395 0x22432480071402 0x81c3f2436d82be 0x816183820506da)) (q (w 0xda453c87051a21 0x57c0448437081a 0x1f3c3eb86490fb2 0x28e405742078c86) (w 0x21ca0b6c43502da 0xc40168ae1090a 0x2bc13482670372 0x224017816d01ee))) (q (q (w 0xf1443f83d882db 0xb6c2f380070c8e 0x1a5436c823f06b6 0x53c04480270c92) (w 0x8140af820702da 0x1d45cd85e68373 0x191c1e289f880eb 0x6e4055807500d6)) (q (w 0x1924003816d02ce 0x57c044802f040e 0x91c520406b840a 0x104403ac7e10fca) (w 0x9c3e7820700d6 0x14d4341870e80d7 0x104421b8435110e 0x259457780270c92)))) (q (q (q (w 0x2240d181c701ce 0x24dc0af806b070a 0x1ae0af808900d6 0x31ec29a89bd1335) (w 0x67463f823b047e 0x9c0af808900d6 0x10d460583fe82db 0x22463d819d18fe)) (q (w 0x5b6035815f02da 0x24d455d82f1059d 0x8ec63d816d01ee 0x1ac0ce8c6f18fe) (w 0x222a035c15f0112 0x57c044816d8972 0x6e603582f910fe 0x10dc3238a730b8d))) (q (q (w 0x281c585828318ae 0x57c3248907051e 0x17c20e3c06b156a 0x171a102c535102a) (w 0x10dc13089d10b8a 0x99e641899a840f 0xb6c179817d040e 0x1f3c55a8649038e)) (q (w 0x1ac0dc8205004e 0x190c60d41b982be 0x6e64d381b8838f 0x8ec14782f314e9) (w 0x22403581b9033a 0x2dc40be406b82be 0x23c0ce800700d6 0xfd435787da82bf)))))) (q (q (q (q (q (w 0xd7403941b98e96 0x32640dc8489161e 0x21fc0b889810676 0x9c0af81c118fe) (w 0x1ac4b88b710012 0x67411d823f000e 0xb42039c535011e 0x67403982f3116e)) (q (w 0x294051814282bf 0x16b450b83a28147 0x31bc13680a30812 0x317c0bc808f0476) (w 0xbcc16882a510fe 0x31d468540a3833a 0x317c5b880a3099a 0x326416882a5054e))) (q (q (w 0x6744b8887f1302 0x1c03982f3011e 0x9c0af81b900d6 0x260429a823b047e) (w 0x25c403982f310fe 0x23c003819d00d6 0x27e2039c19d0a42 0x1ccc1bf40a387b6)) (q (w 0x2962f4823f14e6 0x5b2051c3e10145 0x57e290802b0046 0xb6c0b6c2670f9d) (w 0x81603587d28373 0x9c39b84111101 0x1cc0dc87db043a 0x15fc57741b9804e)))) (q (q (q (w 0xb6c53f87d2840f 0x99e01386950db2 0x81c3f0426980d6 0x10442b48a96859f) (w 0x23c3e787e91386 0x26040448207004e 0x19042a68aef070a 0x147421d4307942e)) (q (w 0xd760d18007138a 0x28842248089081d 0x57c2628365078a 0x2bbc2c28385000e) (w 0xdb6103830706ba 0x1b3c49887090fbd 0x52c1918359059e 0xb5414380e50f3e))) (q (q (w 0x285c29e802717fa 0xc1c1ae806b1932 0x5bc0a780a3096a 0x241038bc5121e) (w 0xe9c2658635097e 0x26cc58389f907be 0xe140d18b6f06da 0x2c1c49b802115de)) (q (w 0xe140d18b6f06da 0x1f8412389b88147 0x104458380730f9e 0xd745778569004e) (w 0x812072c207060e 0x91c34a86d91562 0x57c29a80730f9e 0x9c103830706ba))))) (q (q (q (q (w 0x26ca102c2070fc2 0x1534072820515b2 0x28e1c28a170146 0x2202072c0090c01) (w 0x8c16a4205826e 0x187407282050042 0x1c5f2888481cb 0x39631c80e4840b)) (q (w 0xb6c0b6cad502d9 0x21fc31d814f12e2 0x10344fc853b0056 0x28c0138a8b040a) (w 0x5b2015c137000e 0x220c42582db0c76 0x28742a4888513f2 0x39400380a30976))) (q (q (w 0xac0478089026e 0x2d92015c4b5004e 0x16bc4ff40e58012 0x67463780e512e2) (w 0x2872047c007011e 0x8fc2c48877096a 0x1b641958ab10cda 0x1f3c05180270d2a)) (q (w 0xae3e9802b011e 0xac0a782990be1 0x26ca015c4ab097e 0x16e4015408f8a12) (w 0xae255806b0146 0xb5c0b6c02110dd 0xef456a858b1432 0xac03980a313f2)))) (q (q (q (w 0xac0af853504d2 0x18fc49f80a4840b 0xbcc17b8a19153e 0x1ac00380090146) (w 0x27e4102802b00e6 0x2adc16b40a582da 0x1cc051816d014a 0x57457840a38056)) (q (w 0x27e455283b315b2 0x3fc1c189b11636 0x2a92051c0090146 0xc52052c0a30852) (w 0x14d439b87ff0ea6 0x1ac039815f0f9e 0x9c0518411014a 0x1cdc43e80738056))) (q (q (w 0xac0dc40a3804e 0x3fc58d407380e6 0x3fc3a68ad2814b 0xac3ed80a300e6) (w 0x28e013869480e7 0xac039815f0a69 0x224c4c889a88057 0x53c017808910c2)) (q (w 0x326a039c0f70e9a 0x120446e415d85e2 0x844054889301be 0x130a0afcabf00ce) (w 0xc401680df06fa 0x5740af817d0332 0x2240178073098e 0x3dc015814f0e66))))))) (q (q (q (q (q (q (w 0xc64bd8866805b 0x26c2039c0070cf1 0xb429a415f81fe 0x1c046826a805b) (w 0x18c1a5805a82db 0x18e04289e1076e 0xc5433885d3144d 0x6e6123899a8333)) (q (w 0x7262b081c91801 0x1952102c0271291 0x392103c3550ba2 0x30e429d426981ee) (w 0xa663a887e084d7 0xd9a167c8cd14fd 0x11ac145430787b2 0xc1e1c083068517))) (q (q (w 0x240148c2d153d 0xd762d58ae90712 0x242c3f1895f0b31 0x246a1b6c6430fbe) (w 0xdf63f883810466 0xe0e414851f101d 0x17cc1d1c75f0c35 0xd0c2cf873b06be)) (q (w 0x19cc3c2873d0b6a 0xcf419589f70d2a 0xcf41af83a2876f 0x17cc3ae85d88747) (w 0xd0c2cf873b076e 0x19cc3c2873d0cde 0xcac4fb847b0d2a 0x16d451383d3067a)))) (q (q (q (w 0xedc1ca8a42876f 0x1eac2ec82e107a6 0x1b643c2866f1172 0xcac4fb847b0d2a) (w 0xcf62da8a27067a 0x9c279844d1399 0x23e0478b76872b 0xede61e8a3914ad)) (q (w 0xad21dec22d1281 0xbe416943c585f6 0xf5615088f287a7 0xf6620780591235) (w 0xe341cb805917c9 0x8d60e6823480b3 0x28c44fb829f13b9 0x15fc60c43df86be))) (q (q (w 0x6740cf80c087ff 0x15fc201855e884b 0x109c56c443b93aa 0x18ac4ee4427935e) (w 0x3407989b48893 0x8c43e7444d83f2 0x1f3c039800c8463 0x1216013876a88d7)) (q (w 0x27da197c32f07a1 0x283c45543d18c1a 0x125629f84948913 0x195433784490bb1) (w 0x11261ac88e70daa 0x135a262c25f11f5 0x23e21fcc3f90a4e 0xc3a275c4eb09da))))) (q (q (q (q (w 0x13b613c88590442 0x1cda284c2790e75 0x9c57c451d804e 0x148637a83fc8a3f) (w 0x10fe288843f1889 0x2d62288c5ef0c95 0x24b22c2c079081a 0x10cc20545898866)) (q (w 0xd8c1cd80308b17 0x256c18740318b26 0x20f45db88248b27 0x273432687668b73) (w 0x9c32e873d0b3a 0x2bac24445c58756 0x2dac35183710dbe 0x1ca41d585a303ba))) (q (q (w 0x107452a41dd8e0e 0x20942dc89510822 0x1e1c3f145b9907a 0x17461f48a3e8b8f) (w 0x46608c84830569 0x105c2ee835310b5 0x105e2528c3c856b 0x1b843a385750569)) (q (w 0xbb44998b84856b 0x105a1aac35505d6 0x120e0ab841797ba 0x177626385d38be2) (w 0x29d22f3c25d0f9d 0x180615e80c7050e 0x1f4a307c0830f9d 0x24743e7461b9172)))) (q (q (q (w 0x18e660a88388c6b 0x18fe229860d0ecd 0x13d627a85bd0ed9 0x6cc13c82dd03bd) (w 0xefc54d8cc683bf 0xa562f782948c83 0x1f8a143c2870fc5 0x18243f1461f8c3e)) (q (w 0x151e2a387e28c13 0x1532311c5ef0c45 0x17fc3f1454d8bde 0xa4e2f782928bff) (w 0x1f8a23ac5ef08e9 0x17bc237446588ca 0x11ce2f7847288df 0x1f8a236c46d0fc5))) (q (q (w 0xa443f1461d8c3a 0x152e2f7854a8523 0x2232321cae70fc5 0x17bc54f464b8bde) (w 0x19e62f78ba68c9b 0x1f8a341c5ef0f41 0x17bc2d546a390be 0x1abe2f78c568b57)) (q (w 0x1d6236ac5ef17b1 0x17bc64846f58bde 0x1cde2f78c648e1f 0x119a371c5ef0dc5) (w 0x17bc65f44678bde 0x1d462f78d088e9b 0x1f8a0dfc5ef037d 0x17bc202406f80de)))))) (q (q (q (q (q (w 0xa162f78284880b 0x34a3a9c5ef1141 0x17bc50840d38bde 0x1d7653d87e28eb3) (w 0x19d217fc2ff0fc5 0x17bc57846758bde 0x4fe2f7813e8ebf 0x1f8a3b5ca810fc5)) (q (w 0x8e43f1437786ee 0x12662f784988473 0x392145c28b0fc5 0x17bc13440e58bde) (w 0x33e2f780ce84d3 0x1f8a1aec5ef06b9 0x17bc08c44fd89fa 0x17be30087e28233))) (q (q (w 0x2492300c7911305 0x14fc416476d82ce 0x1e1e17189dc8f0b 0x47e08f84f70625) (w 0xd72189c6c90ec1 0x14fc5dd435d833e 0x204440986c98cba 0x1dd42cf4761804e)) (q (w 0x9c32e873d12a2 0x19523bac1cd0b66 0x229439d832b0be6 0x19743b9873d0b3e) (w 0x1dd432480270dc2 0x1d842d381cd0b66 0x17ce2d981cd0b4e 0x172c273836508e5)))) (q (q (q (w 0x2c10785a713a6 0x169c3ef476180aa 0x127c32645f38be6 0x2c2a6819f123a) (w 0x1dd62d3820f03ea 0xd760cf813d06b9 0xffa3c8c0d90295 0x1fe2116ca2d045a)) (q (w 0x1d8a284c8090a12 0x27ca3cfc62f0dc2 0x1e8645389f50656 0x1e7a1dec3bd0ac1) (w 0x229c284860d0f42 0x1dd411683bd0ad2 0x16cc28885c90ec2 0x17cc2a683c3039a))) (q (q (w 0xf0e2d3820f03ea 0x52a284c02712a1 0x25443fe40e181c2 0x25443f647618ff6) (w 0x1e7e00f8b588eeb 0x1dcc51785d70cb1 0x38a2ebc74b0dc2 0x188c2eb84ad0606)) (q (w 0x205c2dc87a281c7 0x7c3cf8b1710b6 0x1924071814b01ba 0x177c0138b9d0f9e) (w 0x15841c485690b06 0x16cc0f981a50df6 0x1c2f9854d039a 0x14402580550016))))) (q (q (q (q (w 0x274c0f5831d0632 0x17242e583e306ca 0x7e10785a70786 0x177c5cc817f0fcd) (w 0x5bc3e780ab047e 0x14402581cd004e 0xf8c4888a8903d6 0x153400f886513a6)) (q (w 0xd9400385c90be6 0x169c10783c30b96 0x12fc08a811881c7 0xc7418c8a8901c6) (w 0x2e742e5836513a6 0x17cc2a6801f10ca 0x83c2d383c30b92 0x16cc01385d681c7))) (q (q (w 0x27045be41158c92 0x4520b7c57f160a 0x21945ce816f01c6 0xf0c10785c9003e) (w 0x38e2d3854d0be6 0x161208ac0270e2d 0x2504055822b0aba 0x1f9c34a823f0d62)) (q (w 0xb443e7834102fe 0x52c06e82ab006e 0x7c4328b9d01c6 0x172c2e4836107c6) (w 0xc6418e81eb13a6 0x15402580510786 0x153410781cd000e 0x1f9200fc5f30b4e)))) (q (q (q (w 0x2a22055cb170c66 0x2ac06b85d70232 0x19242d9870710a6 0xc741ae822d06ca) (w 0x2e4c00687910ad2 0xef42c18b9d0bbe 0x17242f9854d03ee 0xc644e985cb07d6)) (q (w 0x169c00f81f9063e 0x2544412401f841e 0x7e013801e8157 0x2ea206bc7611005) (w 0x13f45ce8945050e 0x1a9c0fa81f919de 0x38e10785a70b92 0x1fd208cc5690c65))) (q (q (w 0x1d8c08c416f8eea 0x9c45c80d68233 0x4644a0823f01af 0x2d6c0e685b30d9e) (w 0x83c2d385c90d4e 0x46601386e1003e 0x7342d982e502dd 0xb6c07180270b4e)) (q (w 0x1fba0b7c01f0232 0xb6c071816f05ca 0x38e00f8b5b0232 0x38c40b80ab1079) (w 0x9c2d381cd0b66 0x1daa055c01f16b6 0x4663ae80e38a92 0x8fc16d848701ad)))))))) (q (q (q (q (q (q (q (w 0x2e7430f83ff17f2 0x172c1f181f504ba 0x9c10785c90156 0x169c00f86a716b6) (w 0x35a0b7c5b3039a 0x1b6411f85df1542 0x5bc0d4869517da 0x7e400381cd0b66)) (q (w 0x2e7408c861f004e 0xf8c35381f504ba 0x83c2e480ab0b96 0x7e2d3801f16b6) (w 0x1cac3ee89210aa9 0x15a41b480270cba 0x7dc205822f1282 0x10a41a581f90d4e))) (q (q (w 0x172c1b283dd0f16 0x2ae2d3801f041e 0x13dc1b687650c59 0x1a9c4af87bb0fae) (w 0x1f945ce87910fb2 0x2ac1be822d0c0a 0xc644a0854d0ad2 0x3418f86490d4e)) (q (w 0x27e40fc81f7045e 0xf741f5834b0816 0x169c4e985cb0852 0x200200fc01f041e) (w 0x1722055c8030eae 0x7e2d3820f003e 0x1f743ef89210d6d 0x2d1c09c814881af)))) (q (q (q (w 0x7d62b58a1282df 0x7de2ed857b0bb1 0x1d9a0fcc7050229 0x32bc3f5420f804e) (w 0x1c72155c8031002 0x55442e430384f2 0xc6625f840082ab 0x1f2a18ec1170151)) (q (w 0x7045324341847e 0xdb6108833a86bb 0x2ca2154c2a90601 0x13bc3384301897a) (w 0x172c1ee840886fb 0x10dc47d89d1179a 0x2f521e1c08b0476 0x90c39a43e383ca))) (q (q (w 0x5dc0f1888887d7 0x15ee47b87c4890f 0x5e1608017057d 0xb0613080670161) (w 0x160e227847b0ecd 0x13ac36d84530031 0x13ae12f88628033 0x14da237c47d08dd)) (q (w 0x218c1b3438b8716 0xb941ab44c38986 0x16162da86c88a6f 0x3022d3c20303c1) (w 0x3fc07245b980e6 0x1eec30187e08baf 0x252c39945d982ae 0x181643e88ce8be7))))) (q (q (q (q (w 0x9c38388ef0925 0x127407387d70896 0x188e20885da893b 0x512319c1b91009) (w 0x225234ac04d00ae 0x2e4414c46db82ce 0xa663ef878f0fc2 0x1c5e3e783d90479)) (q (w 0x1a560a78695098d 0x11c6238847316b5 0x108c4cf87190a59 0x127c253888a8847) (w 0x35e06b82aa8a5b 0x18265f085490c11 0x52238cc47500dd 0x1c6238ec0651986))) (q (q (w 0x50a287c3650a1e 0x11ec528471981ba 0x27dc30b89dd0f9a 0x1d861f488c88c2f) (w 0x55a3b2c0030e65 0x126c5a047678006 0x1e4656b8aa48eeb 0x1e7e54d812b028d)) (q (w 0x2c4a3d0c32b0a6d 0x269447147a383fe 0x1eb65df85e88f57 0x17c43d8c09f08b1) (w 0x1b1a3dcc5350f6b 0xc8c17e46c7886e 0x181630287da8f97 0x1f3a3e6c3e914dd)))) (q (q (q (w 0x54c3b847e384b6 0x21043d0880482a7 0x1f432f47718fee 0x15c431647a180fe) (w 0x1c1e01387068ae3 0x1f1601382ef0f89 0x294a3f5cc0d167d 0x103c2038085135e)) (q (w 0x13862708768881f 0x1f3a3f6c4b31991 0x6cc56047f991e6 0x1b6433988c906ae) (w 0x9c3c341b3804e 0x5a4180826a8f0f 0x36e06d8b4c82d3 0x89a114c0270451))) (q (q (w 0x9c1154227804e 0x9ae013835a8457 0xb0a180c02706b1 0x9c1ab42c3804e) (w 0xafe01382be86af 0x1a5a162c0270589 0x9c3564359804e 0x1a5e01389ce86b7)) (q (w 0x1b42356c0270d85 0x9c37046c3804e 0x1b8601386ec8da3 0x28f232ec0270cb9) (w 0x9c3c446ed804e 0x20260138b248f13 0x1d0a407c02711d5 0x9c5db4743804e)))))) (q (q (q (q (q (w 0x1d5e01387569027 0x642338c0270ce1 0x9c35e4191804e 0x1dee013877a8d7b) (w 0x19da38ac0270e29 0x9c3f34677804e 0x146601385188fcf 0x2e5a40cc0271075)) (q (w 0x9c42d4825804e 0x20a6013885c904f 0x17523bfc0270efd 0x9c02245d5804e) (w 0x173601385cc808b 0x8922c3c0270b0d 0x9c44f4225804e 0x20b601388d49057))) (q (q (w 0x922419c02710ad 0x9c45e4249804e 0x20fe01389d69077 0x168a420c02713ed) (w 0x9c28045a3804e 0x1c4601387108a03 0x2552425c02710f1 0x9c1a44857804e)) (q (w 0x216e01389dc8693 0x13c23dfc0270f7d 0x9c03a44f1804e 0xe0e013838280eb) (w 0xf2a0dcc0270371 0x9c0cc43cb804e 0x217601389b88333 0x21d2103c027040d)))) (q (q (q (w 0x9c530485f804e 0x13d601384f490df 0xf7a0eec02703b9 0x9c1aa43df804e) (w 0x1226013848886ab 0x180231fc0270c7d 0x9c2244601804e 0xf4601383d08893)) (q (w 0xad2299c0270a65 0x9c14c42b5804e 0x14de01385368533 0xcba2c2c0270b09) (w 0x9c0aa432f804e 0x656013819482ab 0x1b221bec02706f9 0x9c4b446c9804e))) (q (q (w 0x2ae01380aa90e7 0x5a43ac0271219 0x9c2c14017804e 0x18ce01386328b07) (w 0x15ea30bc0270c2d 0x9c3b8457b804e 0x10fe21f8b76804f 0x276a0d2c1a50355)) (q (w 0x91418a41ab8ebe 0x21e63c787d30ee3 0x23045eb85e10815 0x1dc243fc19f011a) (w 0x62c1df858b0e66 0x1e412282268ee3 0x1ac43e781d70ee2 0x1f7c1df887f0146))))) (q (q (q (q (w 0x1dc63e98b5b0a9a 0x19243b8818b0f1d 0x104433887da8ee3 0x21fe21684070be6) (w 0x100c1c6839b13b1 0x127427384e910fe 0x2a3c1cb808d0c96 0xefc00580070916)) (q (w 0x91465a487f96b6 0x1ac4440c7cf0f1e 0x62c03c808d0146 0x20bc3e287ae9107) (w 0x1b6455284a70a5e 0x56c08a80a31196 0x25ec214845f0c82 0x62c2c5840b0822))) (q (q (w 0x1dc443f87d715be 0x19143248883077e 0x23c411f8b0882b7 0x1f3c0ad866c8ee3) (w 0x2b23b8c3f50ee2 0x55c2f884351472 0x1243b8814f098e 0xf443f24049809e)) (q (w 0x131c2f887df097e 0x56c5ad86450fc2 0x1ebe1fa866c8ee3 0x1dc40ad808d0f9e) (w 0xa1413647c587ea 0xa1624f8b7c84db 0xfd43b8815b05f9 0xfd43b8866c893f)))) (q (q (q (w 0xe5a336c15b0f9e 0x1f6a3b8c3bf000e 0x1204273482f90e2 0xd9c1df877108be) (w 0x327c081864c90e3 0x31fc4238871033e 0x153424f866d109e 0x1c02487c50c8a)) (q (w 0x56c5ad83bf0016 0x1d340cf87748093 0x2cdc4238641093a 0x2d6c1df8007011a) (w 0xde420741038092 0xd861df864106c2 0x1c1b0849d0dc5 0x1fa465a437996b6))) (q (q (w 0x28c03c80850d62 0x1f3c32283790ee2 0x101c443855e86f3 0x922207c37b154e) (w 0x11ca124c079010a 0x103c320847388fa 0x2c322854d037e 0x40c1bc8b5b077e)) (q (w 0xa52207c15b0092 0x5c416981490546 0x153456387ed178a 0x11f43228137093a) (w 0x238c1b08085008e 0xde420787690f56 0x2c024812f0206 0x19240ad8b5b077e))))))) (q (q (q (q (q (w 0x131c1a28156808f 0x15459c4049829e 0x2341df8769000e 0x1241bf4103808e) (w 0xefc4238a9b02b7 0x11c0b6808d047e 0xd143ba84e6868b 0x40c3b48b37000e)) (q (w 0x139a1a2c08d077e 0x211c4d0813708be 0xd861df808d0816 0x13a40a786710af5) (w 0x24bc32084e7014e 0x102c208884708be 0x6ec33c81bd0096 0x28c36c81a902f2))) (q (q (w 0x2cdc5eb8bcd1282 0xd140038b3903ca 0x40c5ad864506c2 0x2341df876902da) (w 0x94c3c9404b808e 0x28c36c8b0906ae 0x1b6405580270656 0x12c44987330146)) (q (w 0x6ec0bc89410cf2 0x2f5c0bf81a9179a 0x2ce40f28361068a 0x1c0818b5b0c8a) (w 0x5b42058b3706d2 0x11c04683bf0ed2 0x4cc097815a804f 0x4da025c8f1047e)))) (q (q (q (w 0x102c42389a11782 0x2ae04683bf0096 0x24bc4a7847109cd 0x234081c40b0016) (w 0x4de0258027077e 0x56e5eb8bcd1281 0xef403b847d0c81 0x11c59b815b0bc2)) (q (w 0x25ec3228b5b0a9a 0x211c01383970816 0xefc025818b000e 0x9641f14027811a) (w 0x84c02d4027804e 0x26945e0405b83ca 0x56e205889300ef 0x12e04683bf0096))) (q (q (w 0x9c02580ab026d 0xefc2838bc0804f 0x2ae30187ba8097 0x12e1df804b17b5) (w 0x12c24583bf0205 0x253c4be84e68207 0x12c1df81030fae 0x102c03b897a8097)) (q (w 0x56a025c3bf0096 0x1ae2025c04b077e 0x1bec3f480a30d62 0x11c00384030866) (w 0x21403c80270f9e 0x19142a686490096 0x126c239410396b6 0x139c5ad81030d7e))))) (q (q (q (w 0x40e01383bf0016 0xe6c36c89d90bb1 0x1f3c32284310146 0x26842858085004e) (w 0x40e025810311c2 0x2654383872901ad 0x2143f440d7946e 0x16cc2b480d6826f)) (q (w 0x4dc4bd85e90bd6 0x28c35886b9047e 0x1914324854d10da 0x1f3c023800708be) (w 0x2d6c0258079004e 0x8fc52b813681af 0x1eac05186b10d72 0x35c324864509ce))) (w 0x9c3e78047077e 0x6bc04b00f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,102816082436129),(2,220453289410566),(11,767611684168065468537604784168),(12,6936868841489094409861329310040136),(13,7261360160768925175141195976376392),(14,126455515504777),(15,1941675),(19,120410416210059),(21,136903090692231),(22,1008920128266493985),(24,614091105900306089425457766568),(34,544997684231667760),(35,120410416275595),(36,113811198804001),(37,986402128183541899),(44,4746653365566915461945483857084550),(45,61057284826165919385501835),(46,9187564043226314358990),(48,62870636653077122505597064),(49,936862535705043083),(53,963884132261617799),(55,995415378846400626),(56,9150670554527931367533),(57,8634008573885799587975),(58,1117024664418910255),(59,986405430409904282),(64,2877773149089082458118),(71,1121528813467689120),(73,113259563843727),(79,123709487816849),(81,432),(82,968387731620216967),(85,1441237650249211936),(94,28110587807869520008265734),(96,1035928528602734689),(99,1040432681274704047),(100,1121528813870080169),(103,950359589014364275),(105,1103481976277581939),(107,986406529786921099),(109,4462657536921223530864991035064458),(112,66498779238556251163148428),(113,75264266383184935540662386),(114,6863013050369096867955),(126,8486488680436113793171),(129,1013430326574399627),(130,117659959230615),(131,12618009843415447429145),(136,127005875298350),(138,428),(140,75264524655616365983866994),(143,114860719424477891580616733),(144,34759827421229969580310534),(146,2139948428184489377798),(154,544759510679549847462585991314),(155,8855369479127860387887),(158,7932924208295196278922),(159,1053968764427460658),(168,11878752288),(169,1441184320109912089),(170,6509797401),(171,10470162465),(172,968375087236817043),(174,55315034689386229911437448),(175,968389382498607239),(176,1008908581313396769),(180,123708950945945),(181,132506252452040),(183,544759510679549847462585925770),(185,2312459644814519774913872125100079),(186,222104838832168),(193,31131758528153741401669642),(194,13208413748962376736809),(200,747804643539490373091471999016),(201,100616656707630),(202,63228026216470),(203,1121523314097250473),(204,508960090381312032),(210,8892384585908045013126),(213,69823509831548701609443443),(215,1612345298024603689),(217,1072090530620873365907048841248),(220,62126165450784),(223,8523413677836462268531),(225,594274089419844137426158207116),(226,13873068562588726337592),(227,1859771),(228,9150666051479267647654),(229,8892371075658583056529),(236,32340684347767820887670790),(237,96768164479022),(238,1193230080741448620356065272052773300587347978),(239,6368961373794408245402899765927982),(243,1058442131310518414),(246,129205167022126),(249,75264524655623515695136942),(250,108203325485551235583762470),(251,7464223873909382567510261274902572),(252,343),(254,16644243513),(256,155582103371782),(258,522468138336845856),(259,114859759302076631938990136),(260,101716906614955),(262,96768433111086),(263,63779392733266),(267,66497783078335928956305556),(269,8744693534779314937998),(270,101167351849095),(274,6125540257300004097690147737665578),(275,1360113478899417102),(276,1360113478899384334),(277,1360112928808026126),(278,75264524655623515695079595),(280,97317987409966),(282,792729752825872427),(284,8634044614227690414194),(292,6125881982251459687814499043500070),(298,33851841631294956146851856),(302,1121528812326477993),(307,12483764256),(308,6863013050369298194547),(309,175925618933792),(310,594267440659900176538755268723),(320,36272091640008663909163026),(322,9187523502031762809013),(323,100617462112370),(325,9003029039695694815346),(327,1121499123901980838),(328,100617327632498),(329,819754100241612915),(330,837768498751094899),(332,1080992568462934120),(340,1116996623853338792),(341,7261682063565781206096727329161263),(342,1445719259778662482),(346,544997682620997665),(349,1378133375638200343),(350,1040432681274720431),(351,1396146674501828646),(352,72845455256526777952116872),(353,1396146674501730326),(354,1396146124410372118),(356,15034171485),(359,194067762184224),(371,1085497266527494176),(382,131951059501088),(383,616566985978867816384903127154),(384,175925887369248),(385,4243233054552609906714),(386,30789479956497),(387,8523364152535823220878),(390,7505387856700126030729720984199195),(391,1414163272303001642),(392,1414163272303001626),(393,3394610782212584783901),(394,3959816224),(395,8264934056631018258465),(396,1121520016636166167),(398,62870046267196970477142156),(407,544998783004925981),(414,36271944034517133012926512),(415,130868396936808676827742222),(416,11142630616482445647886),(417,1414162722278776874),(419,463901001343385614),(420,8043708243432174264352),(421,114363102224523),(426,7708226869975078991171395145662512),(427,175925887434784),(428,3221487645),(429,6510313504),(430,103916265414828),(431,224857711607857),(437,297137346941367964621597106216),(438,103916332548273),(441,72845861093901949281116299),(443,8523364149785433104498),(446,53332421509152),(449,70730425516595134570651674),(452,8523413693231168536710),(453,299616249518986732075791900727),(455,12766200854575686836250),(458,481935193746874447),(459,8486466158039661658246),(460,121509995208846),(462,12483698720),(464,1121520016166199329),(465,36271980955053816499568689),(466,66800678634040638034854036),(471,238048227295280),(472,32039633624114613744893962),(475,1085491219147202705),(480,8855495627750747005067),(481,596757828733772546724802691217),(482,75264635128894884081246356),(484,136351656140832),(485,34760565381073707878440974),(486,1630361895557636173),(488,544998784414605372),(489,1121496924475826326),(490,8523229028602338467990),(492,8634058125027579355278),(495,15089945617879466836000),(497,932341891634405515),(500,16107307057),(501,59485386977857125768472550465236992038),(506,1523773),(508,7018540696129529389610611375349786),(509,1504246261309063182),(510,1504246261309030414),(511,9187564044875917033643),(512,117659959230487),(514,9187564043223495450739),(521,1837530776011939919),(523,15100747921),(524,8855274878243026100282),(529,34156102444244242884984849),(530,824254950284402785),(531,1058469621920293062),(534,1085491219147604166),(535,1121528814205788361),(540,1121528813870358728),(541,75264524642109966758838415),(543,1121528813467205789),(544,123709286916241),(545,1085494517279613073),(547,1080981022584717456),(548,4464621031973259182112),(550,5030616993865876554747850454548614),(556,10201727009),(557,34458149440711615975153682),(558,103375628089504463476916294),(560,8854982154164596695114),(562,117112149532786),(563,981902925864427635),(565,70729798237272468278558766),(566,120410684416114),(567,119861130453107),(570,981901281160478835),(572,6936818046012461760659),(575,34156102421726247030218812),(577,123705528360993),(578,66528239034471),(579,8486344547104082747565),(580,481935193277063238),(582,1855546824661360700),(583,109411956121219791879364655),(584,188022327492678),(585,188022327492630),(586,109412029935226482185691215),(587,188022327394326),(588,103371644061222677013782550),(593,1040432681274490926),(594,15101305032),(596,74962293209726507833549008),(603,132506251927705),(609,72846304036467440092774576),(610,1085495067438080145),(611,15033663521),(613,1040445877024596103),(614,1085463728604979342),(615,1085495068646301872),(617,856711332602670283501880361034),(618,1121520016971915467),(619,1558296054712582170),(620,1558295504352788506),(621,131955220553809),(623,113809252540462),(624,579425761895389517357620773002),(629,9187564043224904753297),(630,6369444173129812637842476311650351),(632,117276946601783268303298598),(634,63779258458189),(637,1837521980522823709),(638,8892371076209278574706),(639,224858248552505),(640,53331682918429),(644,486447589735653418),(646,66196547657538609962229900),(647,66801084584032741841150098),(648,128657491705971),(651,1013429776415981724),(652,63778184716348),(653,1540294300586926150),(654,6510215200),(655,15033040928),(656,1945599024791339022),(657,34760565381070958293868591),(660,193520556802128),(661,1837662168523857952),(662,968387729607024782),(663,193520556703776),(664,126457662332999),(665,1441214007192518703),(666,15033630753),(667,1441218405239021600),(668,886401642377635721902182555727),(674,4206335084795594637352),(675,129208120270962),(677,15436898419),(678,15705333875),(695,1040449725315334286),(696,1693419988130259017),(697,108208011521560239305146455),(700,33853797224871843798065199),(704,936862535234707471),(705,517967839459205205),(706,517976086736068650),(707,517964540790104090),(708,1085491219147391136),(709,1085491219147604110),(710,15034196000),(711,8597025012095827361942),(712,9187564045424532250829),(713,6368825186185023938097789209231366),(716,126034796857422979273547858),(721,58830449360938),(723,10994750418568285085706),(724,13577312604388260962351),(725,15235113075),(732,579425459257975626493840007265),(736,1044962120432017454),(738,4243233075995502854223),(739,8486470661086043594866),(742,11807033199947459985440),(744,131951059468320),(745,15100772385),(746,544997683828817952),(747,7932937721842857205875),(750,1277985),(755,1121528812326428718),(759,8523224525002308198514),(760,10470228001),(761,8265073670418691309601),(762,114860719424482289627127837),(767,16443531378),(768,11142617126028152455182),(770,8855446081556366622752),(771,1040428282691068039),(772,1099004767009914994),(775,79724190720046),(779,4427732050177400733728),(781,175934343151664),(782,136905641074802),(783,136905640812658),(785,1657439569421631536),(786,481918149437284378),(787,132506722082992),(793,8855274856800871374880),(794,1040455772025577518),(795,933994),(796,9150666053128802877545),(799,544998783407841367),(801,132505044328562),(805,569508639874179046496250413171),(806,6863013045421294633075),(809,14020070494803673833564),(813,9187564032777866510481),(814,424),(815,213856219643910),(816,128657490829387),(817,216055242899462),(818,11585037196439035723823),(819,213308745809960),(820,222652312666118),(821,224853617901608),(823,3481969),(824,53332488618016),(825,3547451),(826,1121523862913581171),(827,517972787932512298),(828,75264487744095128156168307),(830,3318039),(831,3186971),(832,206716307046455),(833,648584874647511056),(834,3318043),(835,118209782145048),(838,158882920235048),(839,3350817),(840,216057524879400),(841,8486470663288824971398),(842,8265132248550264102945),(843,53332421525578),(844,113643491678320666631372852),(845,162181455118376),(848,3186987),(849,71032952232058840738758770),(850,164378196393990),(851,1532018),(852,1657386792527716369),(854,8121114680),(855,75264487744095128089059443),(856,3547439),(857,9187564044322335940742),(858,3186995),(859,13355929156955920621615),(860,747786514375157185341655736334),(861,3383607),(862,6125438744705404038538038238920710),(864,3547447),(865,30790016974870),(866,3416379),(867,1085485721588998279),(868,517973337956999210),(869,1040432681274695830),(870,116010826260627),(872,413),(874,569508639911113083534869594227),(876,3547457),(877,66496713050082214595928203),(878,1612416773058781282),(879,218258695880776),(880,8121122872),(882,224306009833544),(883,64685206127272410331078795),(884,124829265653053476420935767),(885,1666395090622799925),(886,8892393607397393236000),(887,11437499272096421175318),(888,3481935),(889,3514703),(890,916150591327488634579128811570),(891,15101165721),(892,186372858675272),(894,3383639),(895,136901614297260),(896,34760196396652087761698838),(897,1657386792527724591),(898,3514711),(899,420),(900,1630365194696540234),(901,3416411),(902,3514715),(903,8523233532751855820915),(904,3948067152569081397327),(906,409871001766641678),(907,70730204160225929742893102),(908,56826191963904516446953612),(909,32989308665882),(910,507612241893141447603477659787),(911,74962293200719307437859016),(912,1504253408134668358),(914,75264524642039040540368928),(915,267427390608980068933149515790),(916,3449191),(917,3481959),(918,3383355),(919,1008924526245576761),(921,15033565217),(922,7261399777570449922909246547361830),(923,6863017558368448749683),(924,32644945066126123295170586),(925,3959832618),(926,3481963),(927,32644945174223510810738702),(929,6509953053),(930,1121523313090437255),(932,8597218666330316988586),(933,123159933321309),(935,13577312604388663763017),(936,569518312461471699435135221875),(937,571992983282041853086264336499),(938,3449203),(939,517972787932479526),(940,104580717454789895864901658),(942,9187564043223428407410),(943,119860928594035),(944,11806997150253546168352),(946,123157853102113),(947,102816082526241),(949,9187496482082192269426),(950,542279700448223087761007190156),(951,8486326530506415587471),(955,66524144861216),(957,508965587066945553),(959,8855364982675931406428),(960,3383667),(961,55616491349509745386070151),(962,109412029908202684592807978),(963,32989040082969),(964,517970588104056911),(965,1085484072322023622),(966,62129588371516),(968,1121528813870309583),(971,7896138809287613046923),(972,1630427866859126826),(974,74961702814824861019668632),(975,66196068168295132548989075),(976,1751943688910684175),(977,32038784983802034270830602),(979,481918149437308975),(981,1040453024387555530),(982,1085497266796888209),(983,131953877966880),(984,1013428124195684385),(986,123709487775777),(987,96768432914478),(988,14429650977),(990,1116992773615460380),(991,11437373171306787553299),(992,62126366777376),(995,126454307012669),(996,1053928081825964123),(997,131954080088096),(998,1657456613932204111),(1009,97318121644078),(1011,26391433527334),(1012,131951059410991),(1013,6863017558367844589683),(1014,8855477611153751400601),(1016,1040455773166624934),(1020,1040432131183132718),(1027,463901001410535438),(1028,175929981050912),(1029,131957099659312),(1030,1657386792460615727),(1031,544998780857417760),(1033,481935193277063182),(1034,136904298438801),(1036,66528037625912),(1037,32989308600346),(1038,544997681010171936),(1041,62126433886240),(1042,6125540256393235927987932551790632),(1043,8121024568),(1044,6509821981),(1045,11806956639300933353504),(1046,6510313552),(1047,136355549855968),(1049,72846488431799449416040480),(1050,517946946456313882),(1053,15201202598604196544537),(1055,56630687948822),(1056,63779258589244),(1057,100949475365906288218857546),(1058,1058470171474796714),(1060,819738705199718534),(1061,5839044630),(1062,1058459725644046478),(1063,932357836364963985),(1064,508963937799495697),(1065,3449209),(1066,3088705),(1067,63779392602162),(1068,11437499272096421175334),(1069,4026990624),(1070,62129386946608),(1071,481917599413043247),(1072,14430077081),(1073,1121528813870227632),(1074,1085494518957400233),(1075,614091105900292572028834799814),(1076,1693419988130340967),(1077,4464630033127347552288),(1079,508965588275159088),(1081,11142315338119445266446),(1082,4026990640),(1083,4888640139939974774716667598012592),(1084,102264245444640),(1085,9187564042676491477199),(1086,131951059804241),(1088,11142887365099633377294),(1093,116562125701262),(1095,891425033308082321392344514600),(1096,111834272426527463511351346),(1097,116562259992721),(1099,1058448728514674830),(1100,11142297321521979711530),(1101,1040432123062132782),(1102,968382784086392978),(1105,8855491099951259574315),(1106,8634112156672665083962),(1108,13651113095330943262802),(1110,11142671185715952746510),(1111,34456378341592113233592338),(1112,1396182408629731366),(1113,9187564043223428407462),(1114,117657945956491),(1116,175925820325936),(1117,1121528813870252205),(1119,132505110650929),(1120,1044962122311065775),(1121,9187564045425672847533),(1122,91277847448039477437923375),(1123,193520556793888),(1125,3514721),(1128,3449143),(1129,130872972157180921396854798),(1131,120407060603014),(1132,102814874558598),(1133,8154253602084701175944),(1135,544997683493404731),(1137,1040449725382910154),(1138,3481903),(1140,62129588273200),(1142,4243016880121228558358),(1143,3449175),(1144,96768768565387),(1145,1040432131183337622),(1146,3416445),(1150,1008926175512887328),(1152,544756488992145071750031548561),(1153,164380478373928),(1154,986402131471908998),(1156,4243165518152533065754),(1157,12550070355),(1161,1040432130981970062),(1163,932341341542989970),(1164,128653330300989),(1165,8634058125027579117706),(1167,13208413754460270542886),(1168,128650578813027),(1169,1121528813870391469),(1171,932347939015483531),(1172,828762947018899495),(1173,9187564043226247192749),(1174,1085491219214500000),(1178,98967926169768),(1180,1932087675817869326),(1181,6494024117452704669832),(1182,206716307136568),(1184,1085496168627437740),(1185,8486488679886492393677),(1190,113809252556943),(1193,12765664862997775466522),(1195,9150638968851158327395),(1196,101716906614956),(1198,1918659564040838266886),(1199,16643956851),(1201,132503030800430),(1203,113809051148334),(1205,1819518574713471015),(1206,1117021357562339383),(1207,13651707627107141738546),(1208,8633913992245169733770),(1209,1711429987989159996),(1210,1121528814138876129),(1211,93469629595694),(1212,16108044397),(1213,132505379938511),(1215,13208332681418425950255),(1218,8892389088408227872910),(1219,70730646913613844503167147),(1220,127008760782983),(1221,1693419988063158328),(1222,103915594293390),(1223,96218677321870),(1225,4543799557155107736773363735101585),(1226,3416427),(1227,1085481323139809415),(1230,8302003220902260686987),(1233,56826413324833400894414988),(1234,1810641),(1237,9150670557827942711496),(1238,16443343048),(1241,16711950540),(1243,11142887295272188502030),(1245,1441184319505956881),(1247,1532010),(1251,100617461899411),(1256,1085497266461343889),(1258,1121528813870252208),(1261,1040449725517127830),(1264,114363102093451),(1265,3579082731498653351962),(1266,1585320400450560032),(1268,72845344589573134576918664),(1269,66496823744058005826723980),(1270,824251651682672790),(1271,100616656593031),(1272,136904768463029),(1274,1116994974383554617),(1276,114363102478471),(1277,1085496166949920910),(1278,8523382166934332252302),(1281,8486466158589753508040),(1282,1585329197751590944),(1284,1657386792460754961),(1285,13208413754460270772294),(1286,100617193595030),(1289,13208386729564038815782),(1292,8486439136440018600103),(1293,8671005660219488985293),(1295,72544219934816898037104779),(1296,8634058125577939419334),(1297,581901641567992283501677453446),(1298,1121528814205984976),(1299,7248511035),(1302,1121528813870399654),(1304,27448025128),(1305,1117010917370249273),(1306,66528171753532),(1307,416),(1311,3758489632),(1314,9187564044875917402320),(1316,1040449725516660871),(1318,132503030833198),(1319,8486322025807008301102),(1324,12322933991431280402446),(1325,12322934001327489499150),(1326,792727003308638254),(1327,72844680538322124993282214),(1331,75264524642109967228846280),(1332,1657456619972001840),(1333,118211594018951),(1334,9187564043773251289260),(1335,13577884581332616077360),(1336,103367400792108542871592982),(1337,132503232192657),(1338,98967926202513),(1339,968389381894381703),(1340,3506223),(1342,198465338834984),(1343,175925820325920),(1345,127008761258150),(1346,136904298430497),(1347,63475173277808086433841299),(1350,1441218408795824169),(1352,132506856513737),(1353,15436669079),(1354,70729023460508926341382190),(1357,121510733349021),(1358,224306882388040),(1361,9187564032779745624237),(1362,16711868620),(1363,1121523315976560841),(1364,1585320400987529296),(1365,16711778457),(1366,1121528814138884321),(1367,1085468127255675049),(1368,175925820260384),(1369,17531343052985563827470346),(1372,436899195593818144),(1373,842273747646120104),(1374,8486470650642897944723),(1377,14430052505),(1378,1360149213027319846),(1379,1044962122311327951),(1380,1035945575999725770),(1381,1711434386572542012),(1382,12214804537),(1384,14832722120),(1386,1085496168627699915),(1388,1058460275534569670),(1390,9187564044874642219212),(1393,1085462629361762350),(1398,13355924648406880313355),(1401,1040449725315375251),(1402,1117024664487215302),(1403,100067437764751),(1406,576949579437753854169768378502),(1408,1049465171377447046),(1409,132506722214088),(1410,1121528813870399686),(1411,136904298864847),(1412,4026925088),(1414,1040455770481967273),(1416,981886983751221391),(1418,8265132240304329556001),(1419,136351656902713),(1420,579421832554398342737652990090),(1423,16644489273),(1425,103916399558813),(1427,213308745850927),(1428,123709890822301),(1429,1441184319908610073),(1430,222104838873135),(1431,1058459725644292241),(1433,1441218405171912736),(1434,64986551913254707258335368),(1435,932356186829086859),(1437,64987511238522682488291475),(1438,1540287703248683087),(1440,126458200121478),(1441,123705595469969),(1442,8117409665079062012051),(1448,10403111055),(1449,13651113095330943262770),(1450,8633913987295756763182),(1452,113259361722383),(1453,1794162),(1457,14630527069),(1461,17531121683048928624328710),(1462,56826413423925238221193362),(1464,6862977020473640075402),(1467,1121528813467697312),(1468,833266548525547670),(1469,4464639043075850993704),(1474,940945655496914586780666634288),(1478,56826413423925238221193367),(1479,842269348727054478),(1482,96217066512527),(1484,127558852501670),(1488,132503232192687),(1490,9187577558973266985127),(1494,13577348635934797389872),(1496,1085496168560730313),(1497,179773641162792),(1498,1121528814205984944),(1500,119853948723275),(1503,132505379938449),(1505,129204227498030),(1508,1013423729169260689),(1515,96768768655499),(1519,1085491219280551951),(1520,1925234),(1522,8634058125027780444298),(1523,1121528814071316649),(1524,123709890978007),(1526,8744810635517526139046),(1527,933978),(1528,103916131229846),(1529,123705326968925),(1530,8523413690482456576143),(1532,1121530463808970936),(1538,1925210),(1544,1540350927046369350),(1545,1053967119656853683),(1547,8671005660219421368459),(1550,968375087236792473),(1557,1657386792259280913),(1560,136905372737745),(1562,3579087224650907090984),(1565,8117526762517664342156),(1567,891425031574052344718489354278),(1568,9187564045425673085073),(1570,1121520016233332893),(1574,3579087224650907131951),(1576,1121528812594897041),(1577,123709756219537),(1578,72845455256526777952116878),(1580,111829881547431942942285874),(1582,100615582834826),(1583,103916131229862),(1588,1711431636585504828),(1589,108202661326189092844003375),(1590,1121528813870096557),(1595,1121528812259319953),(1597,842269349196734606),(1599,824254950418817166),(1603,1540340481685938263),(1604,833266547921584281),(1605,842273747645841542),(1606,2914855805465093472273),(1611,436900295977967656),(1615,74962256293718160435437736),(1617,111829881506892948957519927),(1618,7674566190327541407759),(1620,1824007880823758854),(1621,936862535504150543),(1623,108203104088588605979025455),(1624,11437819058456290058278),(1625,13651707570481151828023),(1630,127558852329543),(1639,15771377696),(1645,1040455771018895529),(1647,74962256293718160435380270),(1648,1040432681274703918),(1649,72846267097939996992471174),(1650,8671005660219421614219),(1651,584378731421040985658298343599),(1652,6752319075129433923726),(1654,119857236893723),(1655,1085468127255666827),(1660,10201538617),(1663,55616380669045303061651592),(1664,71335294317884045920936076),(1665,56825306493165181198278796),(1667,6510305312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2a0adc40319c5 0x4dc0ad840700ee 0x28c35886b9047e 0x9c3e78079008e) (w 0x12c06b86450c92 0xa6203bc3bf000e 0x9240bf85610ad2 0x2143e780a30d62)) (q (w 0x257c31687e4810b 0x35e2b486d10ec6 0x2140d281f30ac2 0x19245ad854d00ee) (w 0x12c01380070c8a 0x1eea025c0470206 0x2d6a03bc7db0a02 0x1f443ef87d30606))) (q (q (w 0x9c3e780470c8a 0x9e0258133023a 0x89a023c26f01a1 0x22ca025c24500f6) (w 0x1cac32e4085833e 0x22c26641039426 0xfa430d4137833e 0x209c45f88b882b7)) (q (w 0x1b4436787e503fa 0xccc176866682db 0x1b3c4048b09147e 0x12643eb418b8da2) (w 0x21e04384cc834b 0x2f84010864701c9 0x8ec4ac82d68043 0x6740038b7116f2)))) (q (q (q (w 0x674010889705ae 0x225c1ce823a81cb 0x186a0d4c19d0042 0x205436886cf03fa) (w 0x8fc0d484590be2 0x225c07280f70476 0x28fa010c19d0042 0xeb457640e583fa)) (q (w 0xc3c02083108353 0x6560ca87d88377 0x19cc377834f061d 0x9e438380a311a2) (w 0x9260738a70837b 0x94e1b789390229 0x1e92188c0fb03f9 0x15442fc43458966))) (q (q (w 0xde64318aa486c3 0xdfe2bf840514d9 0x8a21cdc3d50d95 0x95c399439d82fe) (w 0xcc06e817c84af 0x53c4788317028a 0x131c399805f0106 0x1f942778a34875b)) (q (w 0xefe3a5877e877b 0x1bcc2b48cbd07f9 0x1e0a1eac11510ba 0x9e442b440581f2) (w 0x10c60bf82c4881f 0x29a22fc52d0add 0x2a6a053c0af07ca 0x14d426384719586))))) (q (q (q (q (w 0x53c29d447397d2 0x138c535447d88e6 0x131c43080690152 0x1ccc29a802f029e) (w 0xf443ef449988fa 0x374324836c8937 0x2c424c876d0292 0x11cc0a7886100d2)) (q (w 0x14d4399802f098e 0xaa40a6447388fa 0x5f406e815d080a 0x12cc07c82c104c6) (w 0x1a40a7802f0162 0x12b439984c710c2 0xfb410a85c88553 0x143c1548be1078e))) (q (q (w 0x240038a6b08ce 0x2a404480b108e6 0x2184034814f005e 0x1ee42568733098e) (w 0x101625687328553 0x27c2f8446788b2 0x119c01784738a6a 0x12660e287e088fb)) (q (w 0x82611d82090479 0x1f3a11ec4ad0f69 0x3740be825b00ea 0x131c29a814f0236) (w 0x29c108835d0e66 0x10440a78025070e 0x218425980f908fa 0x1ccc29a84a7177e)))) (q (q (q (w 0x14d2012c2a9047a 0x217203ac23d14ee 0x46e2b5881906a6 0x1f8425987e50822) (w 0x1ccc29a84a7177e 0x1cfa12dc2a9047a 0x16542b1853d1772 0x29c0bb80790046)) (q (w 0x3742da836d0676 0x4e45f081450fbe 0x11f4208814f08ea 0xf94259839f098e) (w 0x2efc3f088930faa 0x1f740038733094e 0x2415489a504b6 0x14d4430802500ea))) (q (q (w 0x14f457a40a7847a 0x29c5ad860d041e 0x1d4225825b0fba 0x2efc25987e5004a) (w 0xaa43998535094e 0x29e3538025847a 0x29c3ee875f1491 0x2401286490236)) (q (w 0x12cc3f280f90822 0x14d42538bbf0fc2 0x96154823d0e66 0xeac08a870d09a5) (w 0x112c23a8be10fbe 0x46c3ee83870942 0x104400486490fb2 0x1f8425987e501f2)))))) (q (q (q (q (q (w 0x129c44987d5177e 0xf940a780250e66 0x14d426382a910c2 0x103c4fa40a7847a) (w 0x1d40d1844b0fa2 0x1f742b483870aca 0x1ab4306811b0c5a 0x5bc5ad86d10ec6)) (q (w 0xf943f08025014e 0x129c43087e5177e 0x131c39989a50966 0xaa4208823d0a6a) (w 0xf42012c14f000e 0x4bc3ef81490646 0x131c0a7805f0c8a 0x4ac27340758e66))) (q (q (w 0x12cc3f240a788d2 0x8643d687e100ea 0x52406e836d0676 0x17c09786db0a1a) (w 0x53c5ad80a7001a 0x1ccc2638535004a 0x1d4238853480eb 0x3741b64075898e)) (q (w 0x29e02f86db0292 0x3e629a83b910c1 0x11c40a382a3042d 0x3406a84691676) (w 0x14d4012814f01f2 0x131c03a88d7098e 0x1ec42568075804a 0x314c0ab40f980ea)))) (q (q (q (w 0x1d603a80f90be2 0x3e63f2849b0fc1 0x11d208dcced1069 0xd941f083e513d6) (w 0x1f642088488825f 0x4e61b487d500ea 0x1dcc1a984f306a9 0x1ab451a86d90e8e)) (q (w 0x1f8415a80a30da2 0x4e43ef8be10656 0x129c2598bbf0fca 0x1f643e987330a6a) (w 0x4e611e87d500ea 0x4be09780cd08e9 0x2f843ef82c908fd 0xcac3f0844b0fb2))) (q (q (w 0x131c0a784a1025e 0x21842538733177e 0x8fc18b412f8a6a 0xb941918b1110ea) (w 0x43c3e88135028a 0x4bc08980fb01ea 0x1f4c2638075029e 0x12cc3f281390faa)) (q (w 0x14d443083e5134a 0x1874304410f847a 0x1ccc2158860825f 0x43e11e810f0a6a) (w 0x1f6a09ac08b0f9d 0x1f9401281398182 0x189c3f04177895a 0x247c2ac823f0ad2))))) (q (q (q (q (w 0x2b6403c8369100e 0x6243838729109a 0x231465288728433 0x1f440c482190fbe) (w 0x1f3c05186b102ee 0x1a43ee87d3029e 0x119c25884a706ce 0x12b43f284c7021e)) (q (w 0xac4230828a82ef 0x97c12b816f02fa 0x1f7c2a483a70066 0x213c05480ad0732) (w 0x340bb808b165e 0x1d4012814f00c6 0xd9c03487e50fba 0x43c23384b1094e))) (q (q (w 0x119c23984ad098e 0x5de5ca87ce82df 0x866306832b0ca9 0x12c424289ab0fc1) (w 0x43c30682190b66 0x1dcc3f287d30f72 0x171a12dc7dd0da2 0xd4c5d6428b81ea)) (q (w 0x16cc2e187e11032 0x1b443a383bb07da 0x8fc43a42a38fca 0x4740608901163e) (w 0x134c26c87db0646 0x218415187df0756 0x4543868025029e 0x1ccc02f87e50fba)))) (q (q (q (w 0x1bc08786930896 0x343ea80750fb2 0x940b787b90516 0x1f3a151c25b0bba) (w 0x8fc53a8079100e 0x37408680b10152 0x44c05440b180be 0x1f4405881451622)) (q (w 0x3402f82a301f6 0x940a787330fba 0x1d403785dd021e 0x5bc3dc825b0516) (w 0x14d2058c7b9095a 0x2c605884ab0966 0x1f94086c32b1469 0xf6c3d5806f0966))) (q (q (w 0x129c03a83670fa6 0x116a089c4e90162 0x135c26c859d08ee 0x45451b870d132a) (w 0xf1c1d583ed0b66 0x2c2a78be10fbe 0x1f543ec811d0166 0x28dc47a821882df)) (q (w 0xfe43ed42198b66 0xe9c08a86f30e1a 0xda40b7821907da 0x1f643f284a10faa) (w 0x4740668af30fa6 0x1a40a284ad0966 0x122c25883670226 0x3d40878075029e))))))) (q (q (q (q (q (q (w 0x101406a80b1094e 0x29d43e740f58bba 0x5be12f87ce8227 0x2c4418e425b8e72) (w 0x131c0a78b15029a 0x434037428b8e66 0xa2c2748ad10f56 0x1f4c25880b1021e)) (q (w 0x17c25987e500ea 0x131c01280f5001a 0x2b2a086c4ad0e66 0x29c480428b89d2) (w 0x53c51b88f50516 0x1c9a053c733098e 0x24043ef85b3047e 0x29c0378be107da))) (q (q (w 0x20c58887d50f9e 0x43c03c85f300a6 0xd9c03a87d90fa6 0x12cc3f284a70962) (w 0x9407a800d00be 0xc8c2568733098e 0x96c2e44053821a 0x4741f683ab0b66)) (q (w 0x2f8436d86950fbe 0x131c02f87d900de 0xfb2037c7d50e66 0x1ccc263805f0d2a) (w 0x20c0a080a68107 0x45c108806f0432 0x14c18380a9015a 0x1f9402f810d0646)))) (q (q (q (w 0x1ccc3e9800d06ce 0x129c25884b3098e 0x940a780f5095a 0x1ee4058810f00ea) (w 0x50a037c6a700a7 0x1c5203ac0dd066e 0xda43ea80790756 0x1f7c4d280630e3a)) (q (w 0x191c3ec8515113a 0x37c5b6864901f6 0x4b40f481490286 0x19c19c89a3001a) (w 0x14c012814f02f6 0x20e39984c70a6a 0x2db407d8a0d11b5 0x53c02980750292))) (q (q (w 0x98c4f440a78066 0x1f841e889be8163 0x12cc43087e50162 0x5f4019806f029e) (w 0xc8c39985350106 0x1ccc05384c700a6 0x4b403a817d0016 0x53c0298535098e)) (q (w 0x23a43f0406f8106 0x2a411f82630822 0x7c4028893b0fbe 0x1d40be803300de) (w 0x14d4029814f025a 0x1460418733098e 0xcc59a81c111b5 0x35403a814502fa))))) (q (q (q (q (w 0x53c028800d0252 0x131c29a8053004a 0x2182012c0830e66 0x131c399802500d2) (w 0x81c31740258a6a 0x9611e80248067 0x1c26583851631 0x73c15c830e800f)) (q (w 0xcfc3d0866709e2 0xd4c17082dd069e 0xe4429740518d62 0x1f3a029ca9d092e) (w 0x543ab406f97da 0x10c2d140138026 0x1d0c41040838082 0x78c3e740a78f86))) (q (q (w 0x2c60cb87ce8153 0x203a06fc32b0f0d 0xc9c11240f58656 0x43e16788c6821b) (w 0xd6c370865110b5 0xe4400c411785de 0xd6c28e87050a36 0x1e243ec4019822a)) (q (w 0x5063eb87dd0faa 0x526208823f13a9 0x13e420a86f908b9 0x147447786f10e42) (w 0x65e383865d06b6 0x314463684811875 0xd340ef41c180ce 0x6fe0df8c9e83bf)))) (q (q (q (w 0x121a0f1c57f0989 0x2c9c0c541e984b2 0x1f7c22985c48317 0x7c63eb89210fb2) (w 0x1b3c18a81df14fd 0x77e51b86c50da2 0x82436542078f82 0x86619586168423)) (q (w 0x896164832b0f19 0x23ca11ec2c90331 0x966006844d0522 0xcf212dc2f9018d) (w 0x4ac54342638746 0x34236829101e6 0xa8e1f483148517 0x6ca00bc69b002d))) (q (q (w 0x75c05181b38482 0x8a2154c32b062a 0x842115c22b1146 0x54a108c19f0736) (w 0x24c326415385de 0x31c3a98c888127 0x31e12f819f0396 0x181c11b8be104b1)) (q (w 0x97c0cf84fd17ae 0x2341ec8912846f 0x1bb212cc073001a 0x10cc2168a2107ba) (w 0x5fc03c88728563 0x18b215cc567081a 0x8fc2b48ab110aa 0xb3e30685e90bc6)))))) (q (q (q (q (q (w 0x214c55888bf0c59 0x19543be87790db2 0x183419582cf0b66 0xe041bb8258859f) (w 0x28c0d9831484b3 0x97c62a83c28367 0x244a183c4370116 0x6fc045854d0b5a)) (q (w 0xe0421343179792 0xcee10887ce863b 0x15bc22f884909c1 0x1c62003c08b000e) (w 0x15402f88b518be 0x25c4489821114ea 0x22c02ac19f0476 0x67c04982108117))) (q (q (w 0xba4335852a8127 0x6fe0df87ce8423 0x8ee274832b1595 0x17e42c182750d31) (w 0x1d5439687630c1a 0x1fac006433f8e0e 0x118c023419f833e 0xc8c03483670f4e)) (q (w 0xae40a3814506f6 0x28c3b986b10476 0x22c07987cf0da2 0x1f4c012814f0a9a) (w 0x4ac29a80d50fbe 0x1ccc21b84cb001a 0x1f3a023c4c7004e 0x8d43e74145846e)))) (q (q (q (w 0x1b3416d8818846b 0x8de2eb86930ea2 0xdd20c1c27d0305 0x16ec2cf423b9766) (w 0x16e43e741d383a6 0xd763a78a9c84fb 0x16cc08182210d91 0x8fc26789d10ad2)) (q (w 0xdde2b4862c86eb 0x162a039c0730f9d 0xdee21989fb0e3e 0xce17586190065) (w 0xbee30f82fb0c79 0x1ff2128c25104d5 0x10643fd437d86fa 0x9461708250870b))) (q (q (w 0x196a0acc2f302b1 0x79c674425d84ba 0xe1e00f85e883cf 0x29fc11f82db06fd) (w 0xe8e17b87368723 0xd721c8c3910629 0x1a8c17f435d87be 0x97e2bf825f0886)) (q (w 0x32f2189c4f70625 0x1e9a1dcc17f0ad2 0x20213ac275065a 0x2b5420340818022) (w 0x20044bf856906d2 0xdf2155c8a50556 0xb24338432d870a 0x18345a9437d89b6))))) (q (q (q (q (w 0x65a1c2c811102e 0x15042fe41979a0e 0xf0e32282c88777 0x18ba1e3c11f17dd) (w 0x9e4306885906c2 0x1fa45ac880686c3 0x1f744908cb287b7 0x1c1c3aa83dd8fa6)) (q (w 0xd861b08be087bf 0x2ddc04785170949 0x16444d943e5887e 0xfe610f88ac87db) (w 0x1f3a0f7c1ef0f9d 0x6843e7419d833a 0x24610f80908343 0x1f3a132c21f04c9))) (q (q (w 0x8cc3e741eb83d6 0x25610f80948467 0x1f3a046c08d0f9d 0x7943e7422f845e) (w 0x101649387ce83cb 0x1f3a0d3c21f034d 0x26343e7440f8dce 0x10664c787ce882b)) (q (w 0x192a213cb2f0f9d 0x2e3c3e7442b843e 0x11365d087ce885b 0x1aca22dcbd70f9d) (w 0x244c3e7445d843e 0x118657e87ce88bf 0x70a231c8c10f9d 0x31fc3e741c3843e)))) (q (q (q (w 0x11a663d87ce88cf 0x1f3a238c21f0da9 0x87c55e447399ce 0x11de59b87ce88eb) (w 0x1f3a23ecaaf0f9d 0x33943e743c18782 0x120667787ce88ff 0x721b9c3730f9d)) (q (w 0x87c0f9401d843e 0x110e22187ce83e7 0x1f3a09ec13d0f9d 0x1d243e74487930a) (w 0x126e10f89868913 0x1f3a24ec21f0edd 0x1e5c3e7449f8ea6 0xaf615e87ce8943))) (q (q (w 0x2862253ca5f0f9d 0xc3e744b1843e 0x131651187ce8007 0x1f3a266c9170f9d) (w 0x2c343e744d3943e 0x9a613487ce89af 0x1f3a270c4fd0f9d 0x87c30044e38bde)) (q (w 0x109621287ce89cf 0x1f3a0f4c1e90f9d 0xf8c3e744eb89d6 0x8b611687ce87c7) (w 0x1f3a27cc7650f9d 0x9b43e744fd8ece 0x12602487ce84db 0x1f3a10fc21f1101)))))))) (q (q (q (q (q (q (q (w 0x2143e74137826e 0x16e02d87ce810b 0x1f3a0f1c1e30f9d 0x95c3e742098412) (w 0x21e04387ce84af 0x1f3a1cdc39b0f9d 0xeb43e740218042 0x96e12d87ce875b)) (q (w 0x1f3a049c0930f9d 0x9743e741e783ce 0xe8e1d187ce84bb 0x1f3a11bc2370f9d) (w 0x67c3e74007800e 0x31e06387ce833f 0x1f3a12fc25f0f9d 0x9643e74317862e))) (q (q (w 0xc1e18387ce84b3 0x1f3a045c08b0f9d 0x943eb405580aa 0x27404c82288a03) (w 0x14f465185468133 0x5d66548174813b 0xb24102838b0a01 0x1914102c32b0fb2)) (q (w 0xadc58f87d312be 0x216a1c5cbe10fca 0x11b454345078656 0x1e04429836088db) (w 0x2ccc36786d30d76 0xadc58f87dd0fa6 0x142e40c87dc86c3 0x177422284b708b1)))) (q (q (q (w 0x53c43a823f125a 0x142c3f0850d8656 0xe2c1b082b7163e 0xadc1e443618fa6) (w 0xe661cc853a8717 0x1af21b0c3610fc9 0x62416287bf01de 0xf43d1430b8616)) (q (w 0xf2640088071132 0x143e3df80ef0cbd 0x7fc0f080b70d49 0xafc161803d0022) (w 0x624403889910b2 0xf22008c2470a66 0x91c411825105ba 0x1b4436788050c66))) (q (q (w 0x77a05bc0a30d62 0xf263e981ff8b2e 0xf2405b87c10fc1 0x16cc2d840b78b2e) (w 0x1a5c51381cd074e 0x114c3ed82c90e76 0x145613c85010fb2 0x145e2a587d30c8a)) (q (w 0x11541dd452d816e 0x19ac333865f0e46 0xcac1d0811a8777 0xe84024452f8fa6) (w 0xf241b0852d0a67 0x311422388448a83 0x46c0e68447902a 0x1504322832b0e76))))) (q (q (q (q (w 0x14b42a587d304f2 0x15061e4814f06c2 0x1efc07781bb0cbd 0x6922a3c4f1058a) (w 0x21d43ea805101da 0x1f4c123852f0656 0x19cc29687e10c8a 0x150408a87050146)) (q (w 0x2dc280802506c2 0x2de1be87da80a3 0x1e92028c05117c1 0xcac06f876118a6) (w 0x49c68387da86fb 0x199c05a813b0cfe 0x20d408d81bb058a 0x624120824305ba))) (q (q (w 0x1f7418a8a7f0656 0x1f4c13c81ff0c8a 0x19cc36086d10d9e 0xc2a05acbe10146) (w 0x28fc44c829d05c2 0x28c36086b11612 0xed423985e88617 0x2d2239c5c30852)) (q (w 0xfb205acbe10a2e 0x3ac47643ed804a 0x341c3ec40eb85c6 0x3bc10081268a2f) (w 0x1b0c38d81bb01da 0xb12100c0a30ce6 0x1fea287c4f10a1e 0x143a296c80118d6)))) (q (q (q (w 0x1cec53f81bb0442 0x12ac3eb832b062a 0x1b0433987d304f2 0x1b4405186cf0d62) (w 0x2f8405a83610792 0x53c21f85dc8793 0xd8402880b50792 0x1f8410387d280a3)) (q (w 0x6b400b40b58b2e 0x28fc42c8327064a 0x9e405186c110b6 0x1a4419381ba802f) (w 0x32c40c7869d0cc6 0x3bc07685770c22 0x209c37086c50d82 0x9e451b80a30d86))) (q (q (w 0x1f944af8204831f 0x2b340c78500835b 0x1f943f087d3056e 0x2d4028818f8a9e) (w 0x2b3432281ac840b 0x1f920d6c2b70fca 0x110c3ce420781ea 0x940a78459088a)) (q (w 0xf2625b848286c3 0x6b4103844386c2 0xadc3f28acd0fa6 0x22e20d6c20500a2) (w 0x1b64360867309da 0xe2c3e942058656 0x3bc0c382c4840f 0x73e0e783ba8907)))))) (q (q (q (q (q (w 0x25ba1ddc2050145 0x2b3410286450eb6 0x1f942808279056e 0x2f840d682070fa6) (w 0x27604e87d8835b 0x1440ff84ed8a2a 0x1ea2287c7070eaa 0x1f5c22981071556)) (q (w 0x6b43ff87fd154a 0x45428787050c8a 0x6b455287d70c8a 0x7fc19687fe820f) (w 0x1d54276850083ff 0x1812196c0510e0e 0x1ccc3228107084e 0x1f4a083c107084e))) (q (q (w 0x41c0ff832d865a 0x6ec0e741078c8a 0xd3c16e82e1061e 0x19cc3aa84830776) (w 0x140405187070d82 0xcb43d741cf84f2 0x1c92083c645020e 0x6b432287db0592)) (q (w 0x1c920ffc051020e 0x7fc3e9430f89de 0x14d42758aaa83ff 0x14408381ff0e66) (w 0x1b3c1c8432d835a 0x31043ca43918da2 0x1ffc0b081631556 0x153c2cb81ce884f)))) (q (q (q (w 0x41c19681ff084e 0x1812083c1ad00a2 0xc4c3dd41cf826a 0x1f643d2845302d2) (w 0x191425587d701d6 0x1f4c13c81ad020e 0x6b408386450a5e 0x7fe0bf8cbc81d7)) (q (w 0xc4e11483b907f9 0x2d40d683910fa5 0x27422340b580a2 0x1d5419581cd0236) (w 0x53c02887070e76 0x41c3e9864504f2 0x3ac05a8501035a 0x1440d6810712ea))) (q (q (w 0xb6c2e8405197c2 0x74c3a78c34813b 0x4fc4bc81990c2a 0x9443ee87db1242) (w 0x1d1c36787e103be 0x9e451b89950da2 0x80205ac0510fa6 0x1f84195833d06a6)) (q (w 0x17e4651860d0c2a 0x9e438387550a7e 0x1f4c263813b0a02 0x14405a87df0fba) (w 0x3ae1958760816b 0x2d436886cf06f9 0x12ac3eb41078fa6 0x17e44af87d918b2))))) (q (q (q (q (w 0x1c1c3aa87dd0a7e 0x2d4083827903be 0x14cc1ee41078fa6 0x15b405e41ad80a2) (w 0x20d44b983a9031a 0xcac38487570aaa 0x17f43ea85310352 0x1ca436887730a7e)) (q (w 0x9e42808a37132a 0x1f743f087070eaa 0x1d5405a81ad0fbe 0x14408387d30e0e) (w 0x23141a68858816b 0x2f613c87a70312 0x104403c84090ff5 0x8ac1b483a707ee))) (q (q (w 0x6244bf8709101a 0x20044528803100a 0x28c35886d10e8e 0x28dc4ca87070e52) (w 0x20e2083c0b500a2 0x41c05a80510f82 0x9e40eb873a831b 0x6242a38500835b)) (q (w 0x20c40c682050656 0x2d40838279035a 0x28c35886c10ce6 0xadc58f40b580a2) (w 0x1f52083c54f002e 0x1c4c3ed87e1140a 0x12e44fe418d8da2 0x1f8409a819916c6)))) (q (q (q (w 0x63407587db0f4a 0x5c17186d10d9e 0x2d43e981070a9e 0x2d0c629811a820f) (w 0x41c07587a50656 0x153c3e9801705c6 0x5e36886cf016a 0x1f4c195805101f1)) (q (w 0x804264822481f3 0x210430a833d06a6 0xcac263813b0a02 0x3e431487e104f2) (w 0x5c3e980510fbe 0x5c0c780b481f3 0x12d42208458816b 0x25cc274853b097e))) (q (q (w 0x2d43ef87e10656 0x5c0a787d301f2 0x5e02886d10ee6 0xccc0fb40b58f5e) (w 0x6044ae40f98b6a 0x2b14192832701da 0xc0c3d3803b037a 0x1ac43ef89b703ae)) (q (w 0x28c36082790906 0x1f84123850100a2 0x5e05a80170fa6 0xb74199874703ed) (w 0x91c0dc88230da2 0x166c1fd40b5903a 0x12c354807b083a 0x3b65ad86608097))))))) (q (q (q (q (q (q (w 0x892083c07914b6 0x5c3e987df16b6 0xb0a08dc7e100a2 0x8643ef4181830e) (w 0x1f4c00b81878fc2 0x63e103862900a2 0xf343728575104d 0x21041af847b16f6)) (q (w 0xcc4b9854f049a 0x142c30d8a8d0656 0x2c7c3f287e10fbe 0x23d44ca87d3056e) (w 0x1b443b186cf146e 0xc6436141bd80a2 0x2104131829f04e2 0x1f843ef832b0b6a))) (q (q (w 0x5c15b81bd0c52 0x63c012811b0fa6 0x3bc0c0401780a2 0x60653e857c8237) (w 0x63e0e882411131 0x52628e8149147d 0xc2c32f834d0375 0x12cc3eb80ef0f7e)) (q (w 0x2f416287b309e2 0x19cc36086b10312 0x2f617182790146 0x293a0dec05107bd) (w 0x1cec11f81cd17ce 0x1f4c13c82b7062a 0x77e0de8051002e 0xd5c51f833107d5)))) (q (q (q (w 0x1c1c39486d10d9e 0xb7417087348433 0x20040c4818f0432 0x5c2e78803114a) (w 0x1c1c39480a30d62 0x2f4102418f80a2 0x77c0c781ad1062 0x14405181bd0c52)) (q (w 0x25ac3428126817b 0xcac1008757106a 0x1f5422a81a906de 0xc1c0e985f90bfa) (w 0x1ccc29f8c590276 0x5c15b87dd098e 0x2f43ef8501029e 0x28dc4ca87070eaa))) (q (q (w 0x6b43e9827900a2 0x63e02887df0fa6 0x5c1f2805107b9 0x53c3838755031e) (w 0x10cc15541bd83be 0x63c15b88a50a5a 0x1443838729002e 0x63e05e8501037a)) (q (w 0x13c40dd87bf0cbd 0x20c4102832b0312 0x63c13c8483035a 0x19cc0de80bd0a02) (w 0x14405186b10d82 0x63e5268aa2817b 0x1f6c0d6cd0717dd 0x12fc3d241bb817a))))) (q (q (q (q (w 0x1f4c0dd838b01be 0x25ec4a18adc81bf 0x2b403485ca8377 0x94c2f480790436) (w 0x1f6438883ab0822 0xc1c0b787d516b6 0x53c2ee87330fba 0x5c15b87df0a02)) (q (w 0x2f606f8051017a 0xec16187a10101 0x18941a98277164e 0x1cec1a18189068e) (w 0x1f7404b832b10be 0x28c33986c10e66 0x1f7c3e980bd03ae 0x143201dc0df00a2))) (q (q (w 0x1f4c00b82b7163e 0x177421f803b01be 0x5c01d80df029e 0x11140b7892c8077) (w 0x9540fd89408103 0x15a40da86310c32 0x1d8c2e781630d02 0x55a05ec23f0da2)) (q (w 0x55e1b080df896e 0x186c05e84430fb5 0xec15b8b1f0fca 0x14400b86d10d9e) (w 0x46c2c940bd840e 0x19ac39185430106 0xd0c12082430c4a 0x75c1dd885f0656)))) (q (q (q (w 0xec2a782e50fa6 0x140405186730d82 0x81c02887df017a 0x78c12f40838fca) (w 0xfd442d40bd8e66 0x1e542108c968237 0x5bc28e835b1612 0xb6c170837f047e)) (q (w 0x20c00b87ff0236 0xecc20541bd8076 0x5c1c881bc83bf 0x1cca0dec0830076) (w 0x6f4012805d03c6 0x20c01d80510a9a 0x52400b41bd802e 0x130a0a4c0830076))) (q (q (w 0x187430f84b3089a 0xb8c5fc87a91522 0x1443ff814905b6 0x6f400b803b0106) (w 0x113443141e38a0e 0x2a4430e861f06ce 0x1440f182db17f2 0x6f401d80170106)) (q (w 0x78c01280bc83c7 0x5c01d82b7037a 0x17fc5fc40bd8106 0x15343ff814905b6) (w 0xec00b80bd03e6 0x5260288083056e 0x18741b3815110c5 0x141c16d8bf91522)))))) (q (q (q (q (q (w 0x2f40f9854d0292 0x20c15b803b002e 0x29cc17f414980a2 0x5840b182fb0f2a) (w 0x7cc2a6857f0ffe 0xadc01d8017017a 0x5260a480510106 0x16cc5da823f10bd)) (q (w 0x28dc4ca81490d6e 0x2f40f9853d0fbe 0xec0288017056e 0xc543d440bd8106) (w 0x8fc51f84bf05c6 0x15fc02889231282 0x2f400b803b0106 0x2ddc6188a448293))) (q (q (w 0x20c05e8149029e 0x5e00b803b00a2 0x275456a8af70815 0x12ac02e403b8afe) (w 0x8f43ed40518a9a 0x1914041c7e10fa6 0x1f9413e87da817b 0x2f40a4c0170fa2)) (q (w 0x128c07b84c482a3 0x1f6c2ea82db03fa 0x5c3e887e10fca 0x6fc3e8416182a2) (w 0x54400b81610a9a 0x21f416d84e282c3 0x1f943ed851d0baa 0x5440b087d10fc2)))) (q (q (q (w 0x5c3e84151802e 0x6640d7835c82c3 0x254a0b1c5b5062a 0x1d5408a870d061a) (w 0x114c51b89950e0e 0x102c11f86228333 0xe9c3ca81350f6e 0x16143848a09039a)) (q (w 0x20043ff88a50b6a 0x1b443a38803100a 0x141a0deca37132a 0x1f6c3ef892102c6) (w 0x1ca40de87e10fba 0x2f436887070e8e 0x58e1f18a94817b 0x20a0dec1130c09))) (q (q (w 0x67a041c0bd16b6 0x76c0f7893505e6 0x2f608883a308be 0x2f409a86450c09) (w 0x54404181610056 0x9b425c889283c7 0x76c0f2834b116a 0x1fc419d845f16aa)) (q (w 0xa620f2c1110a9a 0x15842b481e5026a 0x58408881e30a9a 0x6f20f1c1510106) (w 0x22d417c82bd050e 0x96419d81db16aa 0x5840888be116b6 0x73c0a881e30106))))) (q (q (q (q (w 0x79a041c1e316b6 0x14d40068135138e 0x54623f802d0e66 0x5c04187d1004a) (w 0x271c12b817c837b 0x1f640e689050f6e 0xe5c1d381990cee 0x14d43ee81350a7e)) (q (w 0x140401680250e66 0x1edc02c891a8333 0x1dac0be825707c6 0x4d4233819916b6) (w 0x1f7c41785490e66 0xb43e98025037a 0x16600b80830fa2 0x4d40f382f10989))) (q (q (w 0x6f601687330a6a 0x53c399808b098d 0x5c3e881bd004a 0x1660418059039f) (w 0x340f389c703f9 0x841e080eb038a 0x1d8c05186d90fc2 0x5843e980590da2)) (q (w 0x20c09a80ea8107 0x20e3e980a30db2 0x12ac1cb83b51365 0x58404180590042) (w 0x4d415187d28107 0x20e5f0808303c7 0x1d8c3f2895f10d1 0x14cc3f087dd0e5a)))) (q (q (q (w 0x2f8402c80830fa6 0x2d5401387168107 0x7f40b487ba83cf 0x4d417e85d10652) (w 0x15540bf836903ce 0x15ac29f87291426 0x1f7c3ee87e10e0e 0x20c02c87e50fa6)) (q (w 0x12ac26a839683cf 0x16404180730a22 0x78e0b081e703c6 0x1e340fe8bf305f9) (w 0x1f7c3f085070656 0x79e02c80830fa6 0x80648d8be50719 0x1f4a102c2390019))) (q (q (w 0x81e3148187830e 0x78e0f1808303ce 0x1f842b583e914d1 0x10d409a839883cf) (w 0x1f74368874703ce 0x8660a785330fca 0x20e02c808303c6 0x1f6407584530559)) (q (w 0x257c3e983170a7a 0x1f5c5f081bf0c8a 0x20c0b08059063a 0x26cc5838d0083c7) (w 0x2f0c1068213042a 0x67c17984a502fa 0x2f8405e83a3011a 0x16401081e30976))))))))) (q (q (q (q (q (q (q (q (w 0x2f604181610222 0x76a0f1c54d037d 0x112411f83e9026a 0x1f4c3f089790656) (w 0x20c0b081110fca 0x18ec0cf4215817a 0x15340f28463011a 0x8540b080bd00e6)) (q (w 0x85431481870106 0xebc3ad40bd817a 0x14f426285f705b6 0x257c229845907d2) (w 0x19143ec8317037e 0x843e9853317c2 0x2f43e8850100b2 0x2e120c3c083002e))) (q (q (w 0x56c4bc832b07d2 0x1b643a387730116 0x28c36887e10bba 0x1643e985330fca) (w 0x2f43e88025029e 0x1660c38083002e 0x1f6c041c433059d 0x1643f287d3199e)) (q (w 0x10bc4d6863c8117 0xe5c2d785a508c2 0xac24382f3154a 0xba40ba40bd88e6) (w 0x278c127824b01d2 0x1e9455c8701021e 0xb243c784531556 0x11cc55287d70fb2)))) (q (q (q (w 0xe8c05e81350c8a 0x1f4c02c81610116 0x22c23989b30fb6 0x20c3e940bd80b2) (w 0x2f402c87e50292 0x5c406d807681d3 0x103420884371556 0xe5c1c684dd09ca)) (q (w 0x344fd8add154a 0x1640748511004e 0x1de0b080bd00e6 0x144403b842903bd) (w 0x36a03bc059017a 0x36e1b1812b1536 0x2f4288802708d5 0x5543dd410f82c2))) (q (q (w 0x5c406d87db0f4a 0x36e0138add1556 0x6ec0c7815902f9 0x43c06d83650852) (w 0x14441d18077026a 0x58402c80e9017a 0x2f4074851110f6 0x8e443b407780b2)) (q (w 0x8fc26f864316b6 0x2f840a48b0906f6 0x16403b87d30656 0x29340b140bd82c2) (w 0x36e02c848102fa 0x4ba074c2050401 0x179c0be410f88ca 0xa44087897b031e))))) (q (q (q (q (w 0x43e5f08b5b0232 0x46406d80e909be 0x2f40158be116b6 0x1de0b0805900ee) (w 0x1cc0cf82db01e9 0x1f9403b81610116 0x178420740bd8fa6 0x2a0c05e80e988b6)) (q (w 0x22c2a684630fe2 0x58403b811100b2 0x153452688c28117 0xe8c05eca2d02fa) (w 0x44402c808b010a 0xac2045c16100ee 0x231c24b87db06d2 0x3414887f901ce))) (q (q (w 0x1f945f084e105b6 0xbc445a40f58fb2 0x3d404680db0676 0x1b3c36b86fd1196) (w 0x138416d87d314fe 0x2d6c12c87d700e6 0x58402c808b17c2 0x100c45d407380ee)) (q (w 0x21437f85c10412 0x22c27080730afe 0x1640b080770222 0x1de219839880e7) (w 0x1162045c02d0271 0x10cc0408a1b0dee 0x940a787e50116 0x116425e816a81eb)))) (q (q (q (w 0x52421980810a76 0x1f440a7805901ea 0x6f207ac01700e6 0x14ea095c13702ae) (w 0x100c0e7812f82d6 0x118c54180e916aa 0x444095854d0c6a 0x940a7805901ea)) (q (w 0x3a600b80730fa2 0x4ae01283ed02a1 0x1f4c29981990fbd 0x3a41d180590256) (w 0x4ae00b80730fa2 0x4ac08880850179 0x1f4402c80e90746 0x2ec40974085802e))) (q (q (w 0x53c0e780bd8866 0x1cc07a808517c2 0x43c00640e980b2 0x46406d8533039e) (w 0x3a40158be116b6 0x16403987d1010a 0x1ce3d78059802e 0x177430d816903f9)) (q (w 0x1f843f282470116 0x16403986d10d9e 0x20ec3d2408582c2 0x1f94074c4b701b7) (w 0xedc3c740f58da2 0x54c18087a5048a 0x10cc07a87bb0652 0x1b3c3e987e500b2)))))) (q (q (q (q (q (w 0x333c3ed40f58da2 0x4ae04280f5021f 0x27e41d380710b41 0x26544cb851d0822) (w 0x3d43ed80c1146e 0x5c3e887e5010a 0x16409587df03ae 0x22410f40718fa6)) (q (w 0x304095807100f2 0x28c35880f50fb6 0x16400b87d10fca 0x1bdc0b64071810a) (w 0x1f4c04584331436 0x1f4401280850fca 0xd02044c01700e2 0x22c03b858900f2))) (q (q (w 0x2143f287d30fbe 0x22405186b1029e 0x5c03887d100b2 0x2d8c195886a80e3) (w 0x1f4c3ed8be10c8a 0x20c3f040858fca 0x1f943e98be10f82 0x432041c08500b2)) (q (w 0x208c0dc86b1064a 0x153c3f082470146 0x1e62042c7df03ae 0xe0447182b9074e) (w 0x4093408983ae 0x19ac33e868500a6 0x9041218b2d0176 0x231c41488090c4a)))) (q (q (q (w 0xcac18a81170e76 0x265420880890fae 0x1c1446586cf0d62 0x28c51b835b0a3a) (w 0x1f7c0eb81150da2 0x5c02c87d30106 0x1f6a000c7e500e2 0x20c042800101ea)) (q (w 0x1f4c00b807100b2 0x28d427986988003 0x257c19580330caa 0x1d8c3b986450fb2) (w 0x1f4c3f286d10d9e 0x1ba4246405397c2 0x1f645b1895f0656 0x1ccc3ed84370c8a))) (q (q (w 0x2f8400085010fa6 0x2b2a041c0530fc2 0x13a419586e90ee6 0x10cc322853b0fb2) (w 0x2f8402987e10106 0x14040a787d30fca 0x18ac42040538002 0x91c534861b0656)) (q (w 0x1b3c3e987e50fc2 0x14c3ef86d10e8e 0xda415c408380b2 0x11c3ec854d0a36) (w 0x45438285010fa6 0x14c3ef80a30d62 0x10dc00b87d100b2 0x1c404180010e66))))) (q (q (q (q (w 0x317423640478fca 0x186a042c027001a 0x16ec45782ed0486 0x2d8c28c8a270536) (w 0x2ec02380850fb2 0x1cec312826f023a 0x131c01687db0656 0x1f4c0eb87e50a6a)) (q (w 0x14c3ef86d10d9e 0x5c3e8800100b2 0x53c0298083017a 0xd9a000c0710002) (w 0xd45a0889315b2 0x340798cff0972 0x131c012802b182e 0xb629a82f90e66))) (q (q (w 0x48c1d8841f0a51 0x161c30983cf1196 0x146434b8a27022a 0xcac3f087db16c6) (w 0x14042cb83ef08a6 0x1cc32287d90fa6 0xe84542403597c2 0x40398035008f)) (q (w 0x14e14e80f8806b 0x1f7c0eb85850fc1 0x1c602c80350fa6 0x20e29a80270515) (w 0x29a2038c0710fb9 0x5fc03885610ad2 0x153436887e70e8e 0x1f7c0eb87e1048e)))) (q (q (q (w 0x1c63e98059006a 0x20c3ef82250fc1 0x584038802b098e 0x1f4c01a80730002) (w 0xd60008073008e 0x10a40488aa5072d 0x1e6a038c02b086e 0x1c41d386771376)) (q (w 0x102a038c1d7086e 0x1c4173407395aa 0x145c39686cf004e 0xd40b086c90b66) (w 0x75c3ee87db0002 0x1f4c02c810f0fbe 0x1f62038c7db035a 0xe44042cb5b061e))) (q (q (w 0x43e987db00e2 0x2841324071806a 0x2b542a68cdb0b16 0x15fc495897513aa) (w 0x226219808f10f6 0x23e3c788150f75 0x19cc4dd870b0bea 0x1f643678773146e)) (q (w 0x226044872d0146 0x1f7a048c32b0365 0x5c0448be10552 0x1c401a87d300b2) (w 0x280a038c00102c2 0x19dc2d983a7085e 0x46432d40898d92 0x75c04480830972))))))) (q (q (q (q (q (q (w 0xac3ee802d0fbe 0x10dc29a84c7004a 0x532016c73318ee 0x5f4159806913e2) (w 0x13045fc8b031556 0x31dc016857f1176 0x1ccc3e982f9086e 0x1640b08535098e)) (q (w 0x1c40a78001006a 0x60008071008e 0x5f2016c17f0fcd 0x4049839b093e) (w 0x7fc1fe40358222 0x40c640598452 0x20e469852080e3 0x1f5c0bf80fd0c99))) (q (q (w 0x19143ef85390206 0x1f743f2856b0faa 0x58432e872b0fc2 0x8dc0a040898002) (w 0x1f743f281610112 0x1262044c7e10002 0x14e43eb868705de 0x1f543f286450fbe)) (q (w 0x1f7439687630fc2 0x58432e872b0fa6 0x1eea049c0890002 0x6943438153013e) (w 0x1e3c04480e70126 0x1b3c3a387051856 0x1f8439681150ad6 0x1f743f287d30faa)))) (q (q (q (w 0x2260b0800100e2 0x1c2049c0010fa9 0xb5a04fc0890956 0x39c41f40a184ce) (w 0x1d5c0bf80a1017b 0x19143ef809306de 0x1f7404f87d702c2 0x20542fa87ba8127)) (q (w 0x28c33980710fb2 0x45438686d10ee6 0x1f4c07580930112 0x2062044c0a30db2) (w 0x105c049c7e503fa 0x19bc615878f013f 0x1f543f0865d0ad6 0x28600080710fca))) (q (q (w 0x2240508be1040d 0x105c3c740898fba 0x6e442881fd0143 0x1f743ea87e10ad6) (w 0x22403880010fca 0x139c2a98a5881d7 0x20545ac878f14de 0x91c41183290f76)) (q (w 0x1f4c3ee87d50fc2 0x197433788e50de2 0x224000807101d6 0x1b3c195882a80e3) (w 0x1f443f087d30e5a 0x1f72038c071002e 0x1f32044c82f013e 0x1f4c39680890e8e))))) (q (q (q (q (w 0x1f742b580010faa 0xbd401a40898fca 0x9a40128c5d033e 0x134a01ac0170fa2) (w 0x127c01a83ad0fc6 0x1f4401280010222 0x2f840388535002e 0x157c29e833e806b)) (q (w 0x1fc090849106d2 0xf5c2b4805900fa 0xd412385a910ba 0x2394378870509d2) (w 0x45415a882d0e8e 0x1f4c5f0872d0cba 0x1f6c00084db0faa 0x41a01ac0710a02))) (q (q (w 0x1f540a7805503c6 0x197437880170fa2 0x1560388001004a 0x2094175832510e9) (w 0x75c42e85b70aee 0x239402a82470b52 0xd43ef865d0cde 0x5c3ed84c709b6)) (q (w 0x1f543e980710fca 0xd6044854f0002 0x44411f85ab0419 0xd5202ac0170fa2) (w 0x257c2fb832b089e 0x14040df853d00aa 0x1f9415a80170fa2 0x1dcc3a386cf0faa)))) (q (q (q (w 0x1c1c3aa87d30e5a 0x1c4000808917c2 0x5942df868c80ab 0xd541778b850a06) (w 0xcac46f8a8d0066 0x1dcc02a82470c36 0xad436787470ec6 0x1f4c03887e50e5a)) (q (w 0x149404b80010faa 0x3b42ce4033806a 0x138c0e489790a7a 0x1f443ea811103c6) (w 0x197439e87df002e 0xcac5c240358002 0xd4123861b12f2 0x1b4433788f50d9e))) (q (q (w 0x1f94019865d146e 0xe72019c0890fa6 0x2d6432e83d511ca 0x10741f4808900aa) (w 0x43ea80330f1e 0xd43bd87de806b 0x1f5401983e90f1e 0xf4a019c7e10002)) (q (w 0x25dc35787d90492 0xbe430781ef0c8a 0xd628087dd0a6a 0x343f589c70cf1) (w 0x1c1417c87d5006a 0xcc1348001022a 0x1c429a80170fa2 0x5fc05e82d6806b)))))) (q (q (q (q (q (w 0xbe401a87df0eae 0x1f743ea836f0a6a 0x1f4401980010a02 0xb5a01ac01700e2) (w 0x8d202ac0f7033a 0x9bc143873b0226 0x182c5d2860f05a2 0x1f4c006832b1082)) (q (w 0x1f7c29a82f900aa 0x1c400b87d117c2 0x3cc14882d280b3 0x14d417c803500b2) (w 0xcc00b80710fa2 0x39c5388c04806b 0x1f5400b87d10856 0x1f7408a87050002))) (q (q (w 0x57423840598a02 0x53c07b802f13de 0x1612044c0170fa2 0x1f4c02c87df03ae) (w 0x7467f40598fba 0x22402c87eb01e6 0x1f4429a82f9098e 0xd40198071002e)) (q (w 0x16642187da803b 0x9bc19586650c6d 0x1b1429a82f905a2 0x16cc2d44089946e) (w 0x14f43ed87df0b62 0x2b142ad81cd03ae 0x43ea836f0fa6 0x5fc04440978a02)))) (q (q (q (w 0x7402c83a7012e 0x2394378872b006a 0x1f4c3ee865d0cde 0x1c43e885010faa) (w 0x760008033002e 0x7401ac8151509 0x116200ec0710066 0x1c40198733097e)) (q (w 0x5f42698c1280b3 0x95c3f180f3001a 0x128c15e80550712 0x94000811104b6) (w 0xbe402c87e1003a 0x5c03887d10a6a 0x13c0e140898066 0x3740a1814d134a))) (q (q (w 0xb4c14a817b17e2 0x1c43e882f9029e 0x13e02f8033002e 0x16f40db836b1095) (w 0x136c2d48aa910ba 0x39c12388b90fb6 0x131c314800d009e 0x1cb43a387130d9e)) (q (w 0x5c3e885350e8a 0x1f542808059003a 0x22400080330fc2 0x2b2027c0710fa6) (w 0x340c10b83e106da 0x5f4065836700ce 0x25425c82d30982 0x2c07980d5138e))))) (q (q (q (q (w 0x131c0a78001009e 0x7438787450112 0x14d417c80590fc2 0xcc00b80710fa2) (w 0xb540ae82948017 0x240d180f7005e 0x2600b87d1029e 0x1992027c00b17c1)) (q (w 0x1adc3a086730656 0x9bc3e987df0a7a 0x401282d10712 0x16d43a2808905f2) (w 0x1f8400e804f0fbe 0x5c3e8853500b2 0x2fba00ec0710066 0x2b143558995091e))) (q (q (w 0x1f7c0eb801d02fe 0x43ea87d3009e 0xd43f0800b0112 0x2e038803300b2) (w 0x2b2a00ec425010d 0xc54404832b189a 0xd6208851c8067 0x2bc0be802313d9)) (q (w 0x57453980350582 0x1f6c060802f01ee 0x1f443f2800b096e 0x30c0a14023802e) (w 0x4f40bb80670196 0x116c178817d0416 0x338410680c703b6 0x1f94000842502de)))) (q (q (q (w 0x2c00b87d10396 0x1dcc4f28032805f 0x29e439688cb0d9e 0x1f543e987e5005e) (w 0x8c25b87db0002 0x5c048402f8016 0x18dc0a281d70fa6 0x1f4401187d3005e)) (q (w 0x46a011c00b002e 0x141a011c02303fa 0x1f4c011816703fa 0x1f6c20d851e8047) (w 0x43ea800b096e 0x29fa011c0230f1e 0x1b44367802303fa 0x7406040238fa6))) (q (q (w 0xbe20b87da803b 0x15c4372401d803a 0x257c19785050a06 0x19ac38388530fba) (w 0x7f400e878f0496 0x2c2400580170fa2 0xca442d82ed05d6 0x1f7a019c7e50fa6)) (q (w 0x23d40198be1078e 0x1f4c51b86c50e16 0x216c44d8b088067 0x1eec01987d30652) (w 0xce00b87d10046 0x1f6c4f284fb06b5 0x9043c7866b082e 0x232c17582ed048a)))))))) (q (q (q (q (q (w 0x1f9453c885b1612 0x43ea87d30652 0x1eec194885b03fa 0x8e01987d30046) (w 0x74019c0df0e65 0x5c3e887e50016 0x20422c401d8046 0xd60a7800b0a6a)) (q (w 0x2c00080c70289 0x2c01a801d0066 0x8c01280170fa2 0xd44021881a803b) (w 0x75403e822704a6 0x2e4078867b000a 0x20fc38286b1167a 0x140400b8a790146))) (q (q (w 0x1f943ed80c1001e 0x1f543e980170fa2 0x1f7400e80230002 0x8c00583c90216) (w 0x1164222816c800b 0x2c002800f8a6a 0x1f92002c0230fa6 0xb41c440338d5a)) (q (w 0x43ef854d03ae 0xf0c51a402d804a 0xb6c1a98009005a 0x131c3e987e50066) (w 0xd3c35640098e66 0x22ba004c7e50012 0xa6c05d82410486 0xb63d3862502e6)))) (q (q (q (w 0xd4441281b10fcd 0x209c0168327064a 0x75c05186b10dc2 0x1a7c05d8668805b) (w 0x1e9c312807d00fe 0xd3c17683f90322 0x18dc0eb802d06a6 0x1f4c3f280170012)) (q (w 0x1f5405186b10a9e 0x8c00583c90002 0x8c0078005003a 0x842002c00b0fa6) (w 0x248453f81d3035e 0x1c4c36786450fbe 0x145c32e872b0da2 0x1f4c51b8995035a))) (q (q (w 0x1e943ee80010faa 0x1f6a004c0050966 0x2600280090956 0x5fc2b4806f0bc9) (w 0x1f7c49087570aaa 0xc543ec823f0c8a 0x197439587d31a0e 0x60a007c1ad0016)) (q (w 0x1e9c3ab801d8352 0x1f7c49082750047 0xc543ec82410c8a 0x26543e98d070656) (w 0x1f54298800f146e 0x243eb87dd0002 0x1f5c29887d5032e 0x26ca007c0010012))))) (q (q (q (q (w 0x116c006402d8c4e 0x24840bf80210fd6 0xb42b485550ab2 0xc5453f823f05b6) (w 0x1f5c29887dd0fa6 0x197439586d10d9e 0x3c3ed80010012 0x1400580170fa2)) (q (w 0xc5404d808e8043 0x1f64388811f04a6 0x2f845ad87df0cc2 0x1f743ea87d30042) (w 0x19cc36887730fae 0x2451b870b0146 0x3c3ed80050002 0x1f7c49080228043))) (q (q (w 0x17d459587d90c8a 0x205420b87bb0f4a 0xc544dd82410f1e 0x1f743ea87d30656) (w 0x1dcc36787d70a62 0x1c2c05186730da2 0x40048a37132a 0x8400787db000a)) (q (w 0x2cac2a2855a8047 0x90412181d70442 0x105c18a80910f4a 0x1f6c010802310f2) (w 0x1974367872b001e 0x243eb85310da2 0x400b87d30fba 0x241c8800a8013)))) (q (w 0x832007c7d3000a 0x2f84088844d07fe 0x2143ed40218eba 0x1e3c53989d5088a) (w 0x840eb832b191a 0x1f5400786370eba 0x5c00487d10fa6 0x26002800b0002))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695930),(1,102814068359201),(2,2031802),(3,4746655841447030926193632056844334),(4,1523744),(5,1966266),(8,53175408126124311449108911534423597103),(9,517972787932028935),(11,1523767),(12,34760380886610822994444320),(13,7261360160768925175141195976376392),(14,4036591428603340194783710243632796769571930151),(15,1941675),(18,1761313),(19,14698537099),(21,136903090692231),(23,10268844128),(24,614091105900306089425457766568),(26,102264782307361),(29,616566985978867830680634966183),(34,544997684231667760),(35,136904298848289),(36,113809922834465),(37,911224825362320089969479507985),(40,75264524655623515628224627),(41,911160140858074423098671046704),(42,828762947018874926),(45,61057284817148273964965934),(46,9187564043226314358990),(48,62870636653077122505597064),(49,936862535705043083),(53,963884132261617799),(57,8892384613398117736590),(58,56523960509000859153277068),(59,1085491219147260046),(64,1085491215993020462),(65,3712052363661472594799411675267086),(69,8486511194034660122657),(70,113809051181102),(73,136349643317351),(76,11142198237931459846161),(78,131953811652640),(80,15100747792),(81,432),(82,968387731620216967),(83,1008926173768138800),(84,102815948431406),(85,1441237650249211936),(88,1121523314097201198),(90,4169450605496899067936),(91,1080987070502649888),(100,1121528813870080169),(103,950359589014364275),(105,1103481976277581939),(107,16644907123),(109,15201202598606277648416),(111,1085491215523250209),(112,66498779238556251163148428),(113,75264266383184935540662386),(114,136349642784800),(116,124528251764374608903348256),(130,117659959230615),(136,127005875298350),(138,428),(146,2139948428184489377798),(154,113809185431598),(155,8892371088853662048302),(158,7932924208294592069678),(159,1053968764427460658),(160,1035947775425626227),(175,968389382498607239),(180,123708950945945),(183,132503030603822),(192,36271907132028932963270696),(194,13208413748962376736809),(197,1747463179363278880),(198,131956429406240),(201,100616656707630),(202,119854485659670),(206,100616522227758),(208,127004801294382),(211,1035920284480225327),(213,69823509831548701609443443),(215,1612345298024603689),(220,62126165450784),(224,75264524642080826546430097),(226,13873068562588726337592),(227,1859771),(228,9150666051479267647654),(229,8892371075658583056529),(233,1630361895557357613),(236,32340684347767820887670790),(237,96768164479022),(238,1193230080741448620356065272052773300587347978),(243,13577884630813324025959),(244,8892366574258851520558),(245,102815813951534),(246,129205167022126),(248,8634058128870299459663),(249,75264524655623515695136815),(250,108203325485551235583762470),(251,7464223873909382567510261274902572),(252,343),(254,16644243513),(256,579425459663930110096941596806),(262,96768433111086),(263,63779392733266),(268,72544183289055869797777441),(270,101167351849095),(276,1360113478899384334),(278,75264524655623515695046702),(279,97318255845422),(280,97317987409966),(281,94019452526638),(285,212949263467218823329530314758),(296,1441214006856851488),(302,75264524556531676421955630),(309,175925618933792),(314,517972784979550255),(320,36272091640008663909163026),(322,9187523502031762809013),(327,1121499123901980838),(329,819754100241612915),(344,4888640138428559196232951429267488),(346,544997682620997665),(349,1378133375638200343),(350,1040432681274720302),(351,1396146674501828646),(354,1396146124410372118),(356,15034171485),(382,131951059501088),(386,30789479956497),(392,1117010917370028089),(393,6775072593222726550616138966229006),(418,16711868440),(419,463901001343385614),(420,8043708243432174264352),(426,7708226869975078991171395145662512),(427,175925887434784),(428,3221487645),(441,72845861012834956428271662),(442,4888617850064992232106215659151407),(443,206723823378548),(444,1121528813870309552),(445,74962293200719308578742414),(449,70730425516595134570651674),(450,916150590958427589092915658802),(451,132505111232683),(452,8523413693231168536710),(455,12766200854575686836250),(458,481935193746874447),(459,8486466158039661658246),(466,66800678634040638034854036),(478,1116955936016785468),(479,72543814300120751296151649),(482,75264635128894884081246356),(485,34760565381073707878440974),(488,544998784414605372),(492,8634058125027579355278),(493,8855364976075572961327),(498,136905372737696),(500,16107307057),(512,117659959230487),(514,932347939015188526),(519,64685206127272410330783790),(521,1837530776011939919),(522,103915459821614),(523,15100747921),(524,93469830922286),(529,34156102444244242884984849),(534,842264400186425390),(536,1396207697397170198),(540,1121528813870358728),(541,75264524642109966758838415),(543,1121528813467205789),(550,132503232192558),(556,10201727009),(558,9187564044321865908271),(560,576949579437753851419110195246),(561,1044962122311065646),(564,842268247806033966),(567,119861130453107),(570,8486470650642897723439),(571,932356186828791854),(572,6936818046012461760659),(574,1085468126920122414),(578,66528239034471),(580,8597218666330316947502),(585,188022327492630),(586,109412029935226482185691215),(587,188022327394326),(588,13873068568094002012216),(589,70730646913613844368941103),(590,8486326530504804917295),(592,7896138809286270738478),(595,72844680538322124657705006),(596,74962293209726507833549008),(600,8486439136439615938607),(603,132506251927705),(611,15033663521),(613,1040445877024596103),(614,932338592495321134),(615,1085495068646301872),(619,1040455770146414638),(620,1558295504352788506),(627,11142482000992471924750),(634,63779258458189),(636,123157852045345),(638,102814806556705),(639,224858248552505),(640,704545),(644,486447589735653418),(651,14630527008),(655,15033040928),(657,34760565381070958293868591),(660,193520556802128),(661,1837662168523857952),(664,126457662332999),(665,1121520016165290017),(666,15033630753),(667,1441218405239021600),(678,15705333875),(696,1693419988130259017),(697,108208011521560239305146455),(700,33853797224871843798065199),(704,936862535234707471),(706,517976086736068650),(707,517964540790104090),(710,15034196000),(711,8597025012095827361942),(716,126034796857422979273547858),(721,58830449360938),(723,10994750418568285085706),(724,13577312604388260962351),(742,11807033199947459985440),(745,15100772385),(750,1277985),(786,481918149437284378),(794,1040455772025577518),(796,9150666053128802877545),(799,544998783407841367),(809,14020070494803673833564),(814,424),(816,128657490829387),(819,213308745809960),(826,1121523862913581171),(827,517972787932512298),(833,648584874647511056),(839,3350817),(840,216057524879400),(841,8486470663288824971398),(843,53332421525578),(848,3186987),(851,1532018),(854,8121114680),(855,75264487744095128089059443),(856,3547439),(858,3186995),(864,3547447),(867,1085485721588998279),(868,517973337956999210),(872,413),(876,3547457),(878,1612416773058781282),(879,218258695880776),(882,224306009833544),(885,1666395090622799925),(889,3514703),(890,916150591327488634579128811570),(894,3383639),(897,1657386792527724591),(898,3514711),(899,420),(900,1630365194696540234),(902,3514715),(906,409871001766641678),(916,3449191),(917,3481959),(919,1008924526245576761),(921,15033565217),(922,7261399777570449922909246547361830),(926,3481963),(933,123159933321309),(936,569518312461471699435135221875),(938,3449203),(939,517972787932479526),(940,104580717454789895864901658),(942,9187564043223428407410),(955,66524144861216),(962,109412029908202684592807978),(963,32989040082969),(968,1121528813870309583),(975,66196068168295132548989075),(979,481918149437308975),(987,96768432914478),(990,1116992773615460380),(995,126454307012669),(996,1053928081825964123),(997,131954080088096),(1014,8855477611153751400601),(1016,1040455773166624934),(1027,463901001410535438),(1028,175929981050912),(1029,131957099659312),(1030,1657386792460615727),(1033,481935193277063182),(1034,136904298438801),(1041,62126433886240),(1049,72846488431799449416040480),(1064,508963937799495697),(1065,3449209),(1067,63779392602162),(1069,4026990624),(1074,1085494518957400233),(1075,614091105900292572028834799814),(1079,508965588275159088),(1083,4888640139939974774716667598012592),(1085,9187564042676491477199),(1093,116562125701262),(1095,891425033308082321392344514600),(1096,111834272426527463511351346),(1108,13651113095330943262802),(1112,1396182408629731366),(1117,1121528813870252205),(1125,3514721),(1128,3449143),(1129,130872972157180921396854798),(1132,102814874558598),(1138,3481903),(1146,3416445),(1150,1008926175512887328),(1153,164380478373928),(1156,4243165518152533065754),(1157,12550070355),(1164,128653330300989),(1165,8634058125027579117706),(1167,13208413754460270542886),(1168,128650578813027),(1172,828762947018899495),(1182,206716307136568),(1184,1085496168627437740),(1190,113809252556943),(1193,12765664862997775466522),(1195,9150638968851158327395),(1198,1918659564040838266886),(1199,16643956851),(1201,132503030800430),(1203,113809051148334),(1206,1117021357562339383),(1211,93469629595694),(1212,16108044397),(1215,13208332681418425950255),(1220,127008760782983),(1221,1693419988063158328),(1225,4543799557155107736773363735101585),(1226,3416427),(1230,8302003220902260686987),(1261,1040449725517127830),(1264,114363102093451),(1266,1585320400450560032),(1272,136904768463029),(1277,1085496166949920910),(1285,13208413754460270772294),(1298,1121528814205984976),(1304,27448025128),(1305,1117010917370249273),(1306,66528171753532),(1307,416),(1311,3758489632),(1318,132503030833198),(1326,792727003308638254),(1331,75264524642109967228846280),(1332,1657456619972001840),(1335,13577884581332616077360),(1337,132503232192657),(1346,136904298430497),(1353,15436669079),(1362,16711868620),(1363,1121523315976560841),(1365,16711778457),(1366,1121528814138884321),(1369,17531343052985563827470346),(1373,842273747646120104),(1378,1360149213027319846),(1379,1044962122311327951),(1380,1035945575999725770),(1382,12214804537),(1384,14832722120),(1386,1085496168627699915),(1393,1085462629361762350),(1401,1040449725315375251),(1408,1049465171377447046),(1410,1121528813870399686),(1412,4026925088),(1419,136351656902713),(1423,16644489273),(1425,103916399558813),(1428,123709890822301),(1442,8117409665079062012051),(1448,10403111055),(1452,113259361722383),(1453,1794162),(1461,17531121683048928624328710),(1462,56826413423925238221193362),(1478,56826413423925238221193367),(1484,127558852501670),(1490,9187577558973266985127),(1519,1085491219280551951),(1520,1925234),(1530,8523413690482456576143),(1532,1121530463808970936),(1544,1540350927046369350),(1550,968375087236792473),(1557,1657386792259280913),(1567,891425031574052344718489354278),(1570,1121520016233332893),(1574,3579087224650907131951),(1588,1711431636585504828),(1595,1121528812259319953),(1603,1540340481685938263),(1605,842273747645841542),(1621,936862535504150543),(1623,108203104088588605979025455),(1645,1040455771018895529),(1647,74962256293718160435380270),(1648,1040432681274703918),(1660,10201538617),(1667,6510305312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9400086450281 0x1d5c1b98928801f 0x1ccc00787df03e2 0xd417c83e5098e) (w 0x1f44012814f0016 0x1f743ea8005002e 0x400485010a62 0x40128140801f)) (q (w 0x74c00e87a68043 0x1f7c490875704ea 0x1f4c19580210c8a 0x265429887dd0faa) (w 0x242808001146e 0x1a40a6400f801e 0x10e455589f101ba 0x131c17c84c10cea))) (q (q (w 0x243e8814f0a6a 0x2c007857f002e 0x1742a68aad000a 0x15fc00480250002) (w 0x3e005800f000a 0x53c00583e50e65 0x2d6c071825c803b 0x72c0be402197c2)) (q (w 0x2f82011c75d0382 0x24002801d001e 0x31a41ca8280805b 0x1e9c05d8b5b0fb2) (w 0x1dcc01687df0c4a 0x843ed86d10656 0x2aac25c843d0046 0x10fc3ea85350fa6)))) (q (q (q (w 0x1f4400e800f0bba 0x18a4004814f0a02 0x2c0008017000a 0x2002c3090003) (w 0x25b44c540098c92 0x1d8c3fa883d0c72 0x16143ee400b8da2 0x2007c7df0fc2)) (q (w 0xa2400040178506 0x8619b8000803b 0x2011c6470001 0x4cc000402d83da) (w 0xd609880008067 0x2021c31b0001 0xc7c000404f825a 0x19e094800080b3))) (q (q (w 0x782034c3210001 0x1413f406f800a 0x1f6353800080e3 0x203fc0a90001) (w 0xa34000408583d6 0x22619c8000810f 0x2047c4050001 0x2d1400040919216)) (q (w 0x25e0028b6a812b 0x204dc42d0001 0x2db4000409f971a 0x2b600282ba8153) (w 0x2057cb990001 0x1455940b99576 0x2f623c80008177 0x2060c1c70001))))) (q (q (q (q (w 0x1409240c788d2 0x35646c80008197 0x206ecb230001 0x32400040e388ea) (w 0x3ae14780008193 0x2076c4a70001 0x163c00040038006 0x1ae035800081e3)) (q (w 0x169a07ac00503b9 0x7a40004005800a 0x3e627c800081ef 0x207ec4fd0001) (w 0x1d400041039916 0x1d620c817c8003 0x292083c13505f9 0x3aa035c06b12ce))) (q (q (w 0x1f7a086c2f70326 0x255c41b410f9152 0x1f743c287d88227 0x1fda08bc7df0faa) (w 0x1fca08cc3d10a6e 0x1f4208dc1f51162 0x12244a0411f8eee 0x2428b40f781ee)) (q (w 0x27c2090c0f90fb6 0x214250806908c2 0x31c0be82010172 0x48e015810d026a) (w 0x3aa063c135018d 0x1fc119817d05e6 0x1b74206410d821a 0x1262039c53f00e6)))) (q (q (q (w 0x7340074125959a 0xe1a093c023001f 0x49c219837b045e 0x45a093c1210046) (w 0x49c094c65d0e7a 0x49e0048023039a 0x9ac0b483590f79 0x5fc106823f0b9a)) (q (w 0x1a413786f50236 0x48400581190646 0x1b0436886cf0fca 0x1d5432e872b0146) (w 0x4ae01181270e0e 0x1ddc3f984950fdd 0x46c0bf820d047e 0x1a413786f5070a))) (q (q (w 0x4ac00581190646 0x1b04395873d0eaa 0x28c32e87070d9e 0x1f9400480230da2) (w 0x2c5c356400b824e 0xc456a8ac9095a 0x8fc08f41198866 0x49c3f2800b01ee)) (q (w 0x25e4284400b8046 0x46e3ef87d50fb2 0x164005c00b00f9 0x49609287e4823f) (w 0x15c431f84f30035 0x24842b5865309ea 0x1f7c4af87e10fb2 0x1d8c3b9872b0fba)))))) (q (q (q (q (q (w 0x1f941f786d10cba 0x3dc4b181188037 0x4843f280230036 0x49200dc009023e) (w 0x204a07bc6d10ec6 0xf40f884a90822 0x115c2d9820301ea 0x13642ce83d708a2)) (q (w 0x198408b838f1242 0x1f743ef87d50fb2 0x1974386873d01ee 0x2400d8023022a) (w 0x1f4005811d0242 0x257c048810e8017 0x140438387550fba 0x2e03e800b0046))) (q (q (w 0x53c04080df08b1 0x1f9400181e68037 0x7c43ea40818fba 0x37e25580918fba) (w 0x2c07ac4ab0241 0x12fc200819481ef 0x1f5c090800b0012 0x1f22005c07d01ee)) (q (w 0x3de2c389530756 0xce01a80330019 0x23c0c9810305a1 0x2c2416d823f02fa) (w 0xc8c010808910b6 0x3c03e403580d6 0x33e4135400f8046 0x1a4081808f047e)))) (q (q (q (w 0xd40b4800f0fca 0x28c36c806b0242 0x30743d240358016 0xc8c42d82db05de) (w 0x267402d410f80d2 0x23c04682cd00ea 0x5c0438103099a 0x2c0358121021e)) (q (w 0x3cc0fe405b8fca 0x8fc169808f001a 0xc8c42d8b0905b6 0x19da079c06b00d2) (w 0x24643e382ed0176 0x9ac0fd83a7053a 0x8fc03a83971612 0x40c01c808f011a))) (q (q (w 0x1f9402d80f3002e 0x28c36c8035001e 0x8c005807d00d6 0x4342558200806b) (w 0x2c0358121010a 0xe43e580688073 0x2409084ab0246 0x16e00580350046)) (q (w 0x21c26682c70d5d 0x8c01a803900b6 0x864004800b00fa 0xdea01ac0230242) (w 0x40c090813d0466 0xe6005806b010a 0x804580822f0bd5 0x2c03580850072))))) (q (q (q (q (w 0xe6090843310ce 0xdec1188a9305b1 0xc42f58a4d0172 0x24433803908fa) (w 0xc609084330016 0x2b54118863b01d5 0x80425d8ac910ee 0x48443d843300d6)) (q (w 0x27ec20740398016 0xc407a8039011a 0x2c09080350866 0x4a403e40318046) (w 0x73400480230062 0x15407d8750806b 0x15616d82ef0f4a 0x8340ce82cd0ea1))) (q (q (w 0x21c02a8a3f047e 0x1f43f28025021e 0x2401a807d0122 0xd600580230062) (w 0x1f402ac00901bd 0xc4090803500b7 0x2408b40318046 0x16602c8030806b)) (q (w 0x2c2411f81070f6d 0xb645a8809a81bf 0xda448f87c68137 0x3402b804f08ee) (w 0x1f94005806b0fc2 0xb6c0e2404f82fe 0xc8c04d804f017a 0x1d8c3f0803101be)))) (q (q (q (w 0x2c32e872b0da2 0x1b443a3808100b2 0x3ec072404f8046 0x2c52e8751047e) (w 0x1a4a02bc0590062 0xc402b80c5019a 0x26c0ce809100af 0x8c004804f0062)) (q (w 0x1b443a380810016 0x257c09f404f8046 0x8c027826f0103 0x28cc158404f80fa) (w 0x1d5c3eb836900ae 0x1f943ef89210c7e 0x5fc0ce87dd0fb2 0x1f4018809b0012))) (q (q (w 0x2c011804f0036 0x113452e40578242 0x13c02b8017010e 0x5e018800b00b2) (w 0x1284006809d0179 0x2425580430246 0x5c018812100d6 0x1540058023001e)) (q (w 0x2e0908023002e 0x9429980090121 0x5c01181210016 0x278401c400b80fa) (w 0x8c090843301ea 0x16c00580170062 0x2e0908023002e 0xe043f8823307b1))))))) (q (q (q (q (q (q (w 0x15741ec400f805a 0x2fd200bc02d03b6 0x25042f480170466 0x161a00bc07f005a) (w 0x1ab2018c7d909ee 0x10e3e8803985ca 0x6c399404f8fca 0x13e027807c8037)) (q (w 0x337c0e48cdb19c1 0x2c02780c10222 0x125c4c5881e80ab 0x1b3c36986fd10a6) (w 0x6c00b823f04d6 0xb6c09b8009003e 0xaf409e80e70712 0x15a407883690052))) (q (q (w 0x21942b086350172 0xb403f80850a9a 0x2c02780550222 0x17842ef8832802f) (w 0xb6c060856112be 0x1f940b782bd0036 0x44400b820d01da 0x1f4005804f00aa)) (q (w 0x1f5c0fc8c10802f 0x21448d83690037 0x15340058009001e 0xfa4405400f805a) (w 0x8cc09a85610ad2 0x2c016854d001e 0xb40e6811a801f 0x1eea007c00f0012)))) (q (q (q (w 0x18841e2401f86b2 0x364010879f1326 0x2a9c26385350e66 0x7400580170a66) (w 0xc43eb4029829e 0x6ac3f68100805b 0x1054046800c8063 0x30426b80a902fa)) (q (w 0x382027c00b001e 0x11dc445804d15a2 0x34c150863d0aba 0x2a9c26b80dd00d2) (w 0x7c04689770182 0x13c006808f047e 0x136007800b002e 0x1a404f80cf13b5))) (q (q (w 0xe04058817d0112 0x1f64211878e809f 0x1f841f487db0fbe 0x28a02ac023018e) (w 0x8340bf82c50d82 0x2ca4200814b0426 0x30c02a81690fa2 0x5f406e806904de)) (q (w 0x8c2a684d7154e 0x3c0058017009e 0x7a027c04d0012 0x5f4063801f87d2) (w 0x13c011854d09ae 0xbf2027c00f0016 0x1e0058381000e 0xda444581350f95))))) (q (q (q (q (w 0x34408284b90036 0xc8c157800708de 0x13c00e802300d2 0x240078017009a) (w 0x6e06e80a8800f 0x1b4026c58d0295 0x22400b8aa50956 0x10407780ca809f)) (q (w 0x1f4408d8759058a 0x454051870d0d82 0x13c3eb838902fe 0x224034826f0186) (w 0x135c00d80b302fa 0x2c09d80230a9a 0x6e0038009001e 0x12ac0048007016d))) (q (q (w 0x105c3d2404f802e 0xc8c05b801f0f0e 0x2400d87d100d2 0x25a00dc00f000e) (w 0x3bc08d87590082 0x9bc14982c50166 0x5fc0be81fb0036 0x1c3436087d70712)) (q (w 0x1f4408a80a3009e 0x2c011854d09ae 0x6e0038009001e 0x2a9425580650099) (w 0x2da00fc017001a 0x5fc1628401097e 0x28c360801f0712 0x9bc00e82a50fa2)))) (q (q (q (w 0x2c00b802100d2 0x3c00d80c10012 0xefc397401f800e 0x2ea026c4b30956) (w 0x46c3ac824d0082 0xb8402687d70fc2 0xa5c1918b0906ae 0x1b6408a870d0fa2)) (q (w 0x100421840418146 0x2dc25584bf0712 0x1b04020806904de 0x8c06087d10146) (w 0x24003801b003e 0x1e007800b002e 0x2bcc018401b81aa 0x7c01687ba803f))) (q (q (w 0x8c2a680330036 0x6e003811d0016 0x1f643dd84f7071d 0x47408a870d003f) (w 0x6c01980d50046 0x3044c44007800e 0x1d200dc1a112ee 0x1cca016c0c7026a)) (q (w 0xb600b802d0a66 0x25e41f482dd03ed 0x9bc15f87e10006 0x5fc3e880dd00d2) (w 0x1b443a380a30d82 0xe240be80fd03f6 0x8c2a684d7005a 0x1c01286290a9e)))))) (q (q (q (q (q (w 0x2c00b800f0036 0x1f5407b87d88007 0xb408a870d01aa 0xc08e80330046) (w 0x3c00d80070a02 0x17c00040038016 0x12400685350e66 0x5c0a780290a66)) (q (w 0x3e428983a48003 0xb1408481470802 0x9bc00e82a50542 0x1f440a7802100d2) (w 0x94000838902fe 0x1b0407e800b0a9a 0x6c00380030146 0x6011800b001e))) (q (q (w 0x406a8a85098d 0x5c007801b000e 0x299a000c07d0016 0x2b8c1cf843b06f2) (w 0x3240be88bb149a 0x8c03e854d045a 0xa845fc40038016 0x1d2c4844007854e)) (q (w 0xec21987d7014e 0xd241c1400f8f22 0x14405387330e96 0x1a408e80d5001e) (w 0x250411f816f000e 0x684001817b13e2 0x2c14057822d06d2 0x15fc011854d0012)))) (q (q (q (w 0x2c00b800100fa 0x153431d84628003 0x444075807d0046 0x6000800b002e) (w 0xe10189030009 0x199c01e86a100dd 0x2b1411483330662 0x624123882304a2)) (q (w 0x1b3c47287dd0fa2 0x162cb86d10cba 0x8a41d38cab0fa9 0x1c241b4841107e2) (w 0x24843ab880d048e 0x1f743e887df0312 0x19744ca874711ca 0x160028a370da2))) (q (q (w 0x1e13982dd057d 0x1600080050fc1 0x264293802f0f1d 0x1e9400187030cb2) (w 0xb8c1a782e1007a 0x91c0038ac50452 0x165c3ee81890022 0x28dc47a87e10fa2)) (q (w 0x239436887470d9e 0x438388d10cba 0x14c420885808007 0x91c384822906d2) (w 0x24840c48757101a 0x239400187dd0fbe 0x1b4432e89950e8e 0x1f442808001146e))))) (q (q (q (q (w 0xafa001c0050fc2 0x2572002c27305be 0x168c00985bb007e 0x147a005c3470d92) (w 0x8fc26785eb0822 0x541b888070faa 0x15a413d800b03b2 0x6144bf85f9000a)) (q (w 0x1f7c4908189195e 0x1cac3ee895f0fca 0x1c1c3aa88d10cba 0x8c3e880058002) (w 0x7440c0400b8006 0x3e4038347036a 0x10445ef800911f9 0x432e872b00e6))) (q (q (w 0x4603c87dd0fbe 0x16cc2f6843d1549 0x29cc1fb87d70b3a 0x445ac87d50a62) (w 0x15a41c986eb001e 0x1f7c4908caf12fe 0x1cac39e87550fba 0x4011865d0e0e)) (q (w 0xc00586290b9e 0x10dc399400b8fa2 0x3c03c8077081a 0x1f541b48043000e) (w 0x32bc29187570726 0x1cac46880230fbe 0x1f740c4865d0e0e 0x2c0a785010fa2)))) (q (q (q (w 0x1e00185cf0002 0x1f5c51f82e30689 0x1f7c3ab80110a62 0x43ee8189100e) (w 0x2e0018023000a 0x248412182410e69 0xa5c00286290016 0x1cac00185cf000e)) (q (w 0x1f740c480230cba 0x1a2001c7d10002 0x9bc2b487e513e2 0x224465780430936) (w 0x243ee87df0122 0x1974383872b0eaa 0x1c0bd80010046 0xc3e88501004a))) (q (q (w 0x1e01c87e4800b 0x153c3f089790169 0x2e01180010006 0xc00581f3000d) (w 0x1f4401180010a9a 0xbdc0cd80ea8007 0x5fc5ac84e6800f 0x2e00080eb102a)) (q (w 0x6e4411874700a5 0x1f7c007c6290da2 0x43f082470046 0x12c05040118a9e) (w 0x1ac4379874703fa 0x28c08a86d10372 0x1f7c3ea818d0022 0x4600087e10046)))))))) (q (q (q (q (q (q (w 0x2ac43788150fb5 0x234a00ac001048e 0x1143eb83f301f6 0x1f940fe85731416) (w 0x1ca4025878f002a 0x1bcc36c86b10e8e 0x28c36887070372 0x443ee81150a7e)) (q (w 0x1f543f087df048e 0x4600180010046 0x1a440758731111d 0xccc19882db035e) (w 0x1ca43148b09147e 0x313451a40158e0e 0x27942bc862f069a 0x1b443b181151196))) (q (q (w 0x183405186d91012 0x9845ac8082802f 0x22ec1bc8411047e 0xa1433a817d0596) (w 0x2c142b0805d06d2 0x1f542bf80070182 0x1e00180110002 0x5c58484ff147d)) (q (w 0x5e08a88cb0a56 0x1c541b483770abd 0x2f7c20b80da8037 0x1f64330801b16b2) (w 0x1f6c01180090a9a 0x257c3688763002e 0x173c2a780070fca 0x1e00087d50022)))) (q (q (q (w 0x243ec84d10795 0xb2200bc7df0faa 0x1f6400f83cb102a 0x1f7c10780170012) (w 0x9143c781150e1a 0x1c3ee8921002a 0x442e780230faa 0x216a00bc0030002)) (q (w 0x3ac36482db0c9e 0x1cc461f817f0442 0x1ca431486150d22 0x5412182410e0e) (w 0x5c11180348037 0x28dc4ca80150036 0x173c01187df1242 0x1f7400080030022))) (q (q (w 0x1ad40c54011800e 0x20410780bf00e2 0x248436c860d1012 0x443f280230146) (w 0xadc00080070fba 0x5e433a40078006 0x46075845d034e 0x17ec18286830225)) (q (w 0x87413782db0bfa 0x3fc052844b093a 0x9c00686c702be 0x91c007401781c6) (w 0x15d427986e4801f 0x29a43298a3109ea 0x3c3f282ed12be 0x1d1c3b980090fb2))))) (q (q (q (q (w 0x91c36881b91046 0x153c00087df0fc2 0x35c563400f8046 0x8c2a680070f22) (w 0x321c3ec401d801e 0x3c2a68009160a 0x7408a87050fae 0x3a43dd401f8046)) (q (w 0x16643ed84f70866 0x243ec84530032 0x28dc00f87e512be 0x3c00e87d70da2) (w 0x1f7c00383ef0a9e 0x4c11d400f8046 0x2b14114856d03a2 0x4e12385570ab6))) (q (q (w 0x5fc075831105ad 0x6bc16d848b0026 0x257c5d280ea8027 0x1f6422985f70c16) (w 0xa7400987d70012 0x1f840dc882305b6 0x28c358892107de 0x1f7438387550e52)) (q (w 0x401187df001e 0x182009c003000e 0xdc0be8437129a 0x42c17b82f30f1e) (w 0x44006823f048a 0xac00a84af068a 0x4607185cf0fba 0xc1451f83750f1d)))) (q (q (q (w 0x9bc6838a330fb6 0x4400b80810fb2 0x1f7438387551242 0x6c4af40118fbe) (w 0x243ec84530bee 0x4c2e780110fae 0x1f7449087070eaa 0x1c01187df001e)) (q (w 0x3aa001c0010006 0xbe422c400785f2 0x2e3f088150016 0x18c1f380950019) (w 0x289445d8aab02fa 0x3621b84cb18ee 0x10dc63b84b1000d 0x16a40118978800f))) (q (q (w 0x1f5400086d10e8e 0x101a007c7e10fb6 0xe9c2948411190e 0x1c143ed82c90d2e) (w 0x1f6422981151196 0x3c00185010012 0x46060805c801f 0xd3c00483bd0fb1)) (q (w 0x44009c7e50d5a 0x2c7c3564011804a 0x440068012802b 0x131c39987db029e) (w 0x3600780030a6a 0x3401280090281 0x253403940098006 0x1401180670fbe)))))) (q (q (q (q (w 0x1ca429a84c7000e 0x400687dd0e0e 0x1ccc0078009086e 0x22c00a40058006) (w 0x3400480050fca 0x104418940058006 0x20546228b5914de 0x91c002814f0ba6)) (q (w 0x28c35881150de6 0x43f086d10e8e 0xd52003c7d50006 0x257c19a86570a06) (w 0x28c36c82470f76 0x436887730e8e 0x7f449e40098fca 0x16f42ed400d8fca))) (q (q (w 0x1a3c34586df0826 0x215c0568492801f 0x1ad4007844f0d5a 0x1d1c08a87050d12) (w 0xc4c615400f8da2 0x3c0b2807b083a 0x4ec4af800d0216 0x1c3f282b50012)) (q (w 0x91c00285250faa 0x28c35881150de6 0x1f8436887630e8e 0x1e00185010002) (w 0x5a400185d30009 0x140038047001a 0x1e00186d10ec6 0x205400583db0fa1)))) (q (q (w 0x592005c0010ba6 0x2409d895f001e 0x15ac15a810b10a2 0x1f5400587e50126) (w 0x1ac412380050a4a 0x140400087e10146 0x600387dd0006 0x11c4af84850fc9)) (q (w 0x1f8400387dd0002 0x1ab2000c0050006 0x10fc25b87e503fa 0x53c00280010ba6) (w 0x7d0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  intro h15 h55 h59 h79 h95 h96 h108 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4059,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1082 18),Z1985,(R u125 Z2945 125)⟩,⟨(R Z322 u15 15),(R Z1259 u17 17),(R u108 (R u98 Z2154 98) 108),Z3445⟩,⟨(R Z559 u79 79),(R Z1442 u96 96),(R u62 Z2345 62),Z3719⟩,⟨Z922,Z1789,Z2679,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,Z2029,Z3007⟩,⟨Z387,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z637,(R Z1494 u95 95),(R u63 Z2396 63),Z3773⟩,⟨Z962,(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4163,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1184 32),Z2055,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u65 Z437 65),(R Z1364 u59 59),(R u108 Z2269 108),Z3579⟩,⟨Z707,(R u63 (R u32 Z1562 32) 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3809⟩,⟨(R u82 Z1007 82),Z1894,(R Z2776 u50 50),Z3949⟩⟩,⟨⟨Z276,Z1224,Z2093,Z3318⟩,⟨Z504,(R u32 Z1399 32),(R u125 Z2319 125),Z3635⟩,⟨(R u32 Z796 32),(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R Z1048 u17 17),(R u98 Z1942 98),Z2904,(R (R Z3977 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),(R Z2006 u111 111),(R Z2962 u123 123)⟩,⟨Z333,Z1267,(R u98 Z2161 98),Z3469⟩,⟨(R Z564 u79 79),Z1447,Z2357,Z3733⟩,⟨Z935,(R Z1794 u97 97),Z2690,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u55 55),Z2040,Z3071⟩,⟨Z401,(R u82 Z1325 82),(R u108 Z2254 108),Z3536⟩,⟨Z650,(R u32 Z1503 32),(R (R Z2456 u44 44) u64 64),Z3787⟩,⟨(R Z967 u81 81),Z1855,Z2736,Z3924⟩⟩,⟨⟨(R u65 Z225 65),Z1192,Z2063,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z447 65),Z1370,Z2276,Z3595⟩,⟨Z721,(R u32 Z1607 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3828⟩,⟨(R u82 Z1011 82),Z1905,(R (R Z2801 u114 114) u126 126),Z3956⟩⟩,⟨⟨Z288,(R Z1232 u96 96),Z2103,Z3325⟩,⟨Z521,(R u32 Z1406 32),Z2329,Z3644⟩,⟨Z816,Z1746,Z2647,Z3861⟩,⟨Z1057,(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4108,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),Z2011,Z2969⟩,⟨(R Z347 u79 79),Z1277,(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨(R u108 Z598 108),(R Z1470 u61 61),Z2368,Z3756⟩,⟨(R Z941 u17 17),(R u34 Z1800 34),(R Z2696 u114 114),Z3900⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,Z1161,Z2044,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨Z405,(R u82 Z1332 82),(R u108 Z2258 108),Z3543⟩,⟨Z663,(R u62 (R u32 Z1513 32) 62),(R (R Z2461 u44 44) u64 64),Z3794⟩,⟨(R u18 Z974 18),(R Z1875 u33 33),(R Z2749 u119 119),Z3934⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1200 32),Z2070,(R u62 Z3196 62)⟩,⟨Z455,(R (R Z1389 u95 95) u123 123),Z2283,Z3615⟩,⟨Z788,(R u32 Z1620 32),Z2598,Z3833⟩,⟨Z1027,(R u34 Z1912 34),Z2872,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R Z295 u66 66),Z1236,(R Z2112 u97 97),Z3337⟩,⟨(R Z533 u15 15),Z1423,Z2333,Z3684⟩,⟨(R (R Z828 u79 79) u96 96),Z1765,Z2655,Z3868⟩,⟨Z1069,Z1959,Z2920,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),Z2019,(R u62 Z2978 62)⟩,⟨Z362,(R u18 Z1290 18),(R Z2196 u59 59),Z3496⟩,⟨(R u108 Z610 108),(R u125 Z1482 125),(R u63 Z2385 63),Z3762⟩,⟨Z951,(R u108 (R u98 Z1827 98) 108),Z2706,Z3909⟩⟩,⟨⟨⟨Z194,Z4158,Z194,Z194⟩,(R (R Z1179 u95 95) u119 119),Z2051,(R u108 Z3113 108)⟩,⟨(R u1 Z421 1),Z1343,(R u108 Z2265 108),Z3561⟩,⟨(R Z670 u79 79),Z1534,(R u108 Z2479 108),Z3803⟩,⟨(R u82 Z997 82),Z1887,(R u62 Z2761 62),Z3938⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R Z2086 u33 33),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z491,(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3619⟩,⟨Z792,(R (R u32 Z1630 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z1039,(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z300,Z1248,(R u34 Z2126 34),Z3424⟩,⟨Z547,Z1430,(R u62 Z2341 62),Z3697⟩,⟨(R u82 Z907 82),Z1777,(R Z2670 u50 50),Z3876⟩,⟨(R Z1074 u81 81),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4060,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1083 18),Z1991,(R u125 Z2955 125)⟩,⟨Z329,Z1262,(R u108 (R u98 Z2157 98) 108),Z3446⟩,⟨(R Z560 u79 79),(R Z1443 u96 96),(R u62 Z2348 62),Z3721⟩,⟨Z924,Z1790,Z2680,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1132,Z2031,(R (R Z3012 u114 114) u126 126)⟩,⟨Z395,(R u82 Z1319 82),(R u108 Z2250 108),Z3521⟩,⟨Z638,Z1500,(R u63 Z2399 63),Z3774⟩,⟨Z963,(R u108 (R u98 Z1839 98) 108),(R (R Z2726 u55 55) u61 61),Z3916⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1187 32),Z2056,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z440 65),(R Z1366 u59 59),(R u108 Z2270 108),Z3589⟩,⟨Z718,(R u63 Z1566 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3816⟩,⟨(R u82 Z1008 82),(R Z1901 u97 97),Z2782,Z3951⟩⟩,⟨⟨Z277,Z1227,Z2097,Z3319⟩,⟨(R Z507 u66 66),(R u32 Z1400 32),(R u125 Z2321 125),Z3639⟩,⟨(R u32 Z797 32),(R u98 Z1736 98),(R Z2644 u123 123),Z3858⟩,⟨Z1051,(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),(R (R Z3978 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),Z2965⟩,⟨Z336,Z1271,Z2170,Z3471⟩,⟨Z565,Z1452,Z2359,Z3735⟩,⟨Z936,(R Z1795 u97 97),Z2691,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1155 u55 55),Z2041,Z3086⟩,⟨Z402,(R u82 Z1328 82),(R u108 Z2255 108),Z3538⟩,⟨Z651,(R u62 (R u32 Z1504 32) 62),(R (R Z2458 u44 44) u64 64),Z3789⟩,⟨(R Z969 u81 81),Z1866,(R u125 Z2744 125),Z3928⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1196 32),Z2064,(R (R u125 Z3175 125) u126 126)⟩,⟨(R u65 Z449 65),Z1375,Z2277,Z3596⟩,⟨Z722,(R u32 Z1611 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩,⟨Z1021,(R u34 Z1906 34),(R (R Z2804 u114 114) u126 126),Z3957⟩⟩,⟨⟨Z289,(R Z1233 u96 96),Z2106,Z3328⟩,⟨Z522,(R u32 Z1407 32),Z2330,Z3661⟩,⟨Z818,Z1751,Z2652,Z3862⟩,⟨Z1063,(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),Z2014,(R u62 Z2971 62)⟩,⟨(R Z348 u79 79),(R Z1285 u81 81),(R (R Z2193 u44 44) u59 59),Z3489⟩,⟨(R u108 Z600 108),(R Z1471 u61 61),Z2370,Z3758⟩,⟨Z948,(R u34 Z1802 34),(R Z2697 u114 114),Z3901⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,Z1167,Z2045,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨Z406,(R u82 Z1334 82),(R u108 Z2259 108),Z3546⟩,⟨Z664,(R u62 (R u32 Z1515 32) 62),(R u108 Z2472 108),Z3799⟩,⟨(R u18 Z981 18),Z1880,Z2753,Z3935⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1202 32),Z2076,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z478,(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3616⟩,⟨(R u32 Z789 32),(R u32 Z1623 32),Z2604,Z3835⟩,⟨Z1032,(R u34 Z1916 34),Z2875,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R Z296 u66 66),Z1239,(R Z2114 u97 97),Z3339⟩,⟨Z541,Z1424,(R u62 Z2335 62),Z3686⟩,⟨(R u18 Z891 18),Z1766,Z2656,Z3873⟩,⟨(R Z1070 u81 81),Z1965,Z2921,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),Z2020,(R Z2989 u50 50)⟩,⟨Z363,(R u18 Z1297 18),(R u108 Z2198 108),Z3498⟩,⟨Z612,(R u125 Z1483 125),(R u63 Z2388 63),Z3763⟩,⟨Z952,(R u98 Z1828 98),Z2710,Z3912⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4159,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1180 u95 95) u119 119),Z2052,(R u108 Z3117 108)⟩,⟨(R u1 Z423 1),Z1344,(R u108 Z2266 108),Z3572⟩,⟨Z671,(R (R Z1548 u96 96) u126 126),(R (R Z2485 u111 111) u128 128),Z3805⟩,⟨(R u82 Z998 82),Z1888,(R u62 Z2762 62),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z244,Z1214,(R Z2088 u33 33),(R u63 Z3246 63)⟩,⟨Z492,Z1394,(R u125 Z2308 125),Z3620⟩,⟨(R u32 Z793 32),(R (R u32 Z1631 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z1043,(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z310,Z1251,(R u34 Z2134 34),Z3427⟩,⟨Z548,Z1436,Z2342,Z3704⟩,⟨(R u82 Z910 82),Z1778,(R Z2671 u50 50),Z3878⟩,⟨Z1076,(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1087 18),Z1997,(R u125 Z2957 125)⟩,⟨Z330,Z1264,(R u108 (R u98 Z2158 98) 108),Z3447⟩,⟨(R Z561 u79 79),(R Z1445 u96 96),(R u62 Z2349 62),Z3722⟩,⟨Z926,Z1791,Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1151 u55 55),Z2033,(R (R Z3016 u114 114) u126 126)⟩,⟨Z399,(R u82 Z1322 82),(R u108 Z2252 108),Z3524⟩,⟨(R Z639 u15 15),(R u32 Z1501 32),Z2435,Z3784⟩,⟨(R Z964 u81 81),(R u108 (R u98 Z1840 98) 108),(R u125 Z2734 125),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1190 32),Z2057,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u65 Z443 65),(R Z1367 u59 59),(R u108 Z2271 108),Z3591⟩,⟨Z719,(R u63 Z1568 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3823⟩,⟨(R u82 Z1009 82),(R Z1903 u97 97),Z2783,Z3952⟩⟩,⟨⟨Z282,(R Z1229 u96 96),Z2100,Z3321⟩,⟨(R Z509 u66 66),(R u32 Z1401 32),(R u125 Z2322 125),Z3641⟩,⟨(R Z799 u15 15),(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨Z1052,(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128),(R (R Z3979 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4104,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),(R u62 Z2966 62)⟩,⟨Z342,Z1273,Z2181,Z3473⟩,⟨Z593,Z1464,Z2362,Z3739⟩,⟨Z937,(R Z1796 u97 97),Z2693,Z3896⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,Z1156,Z2042,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨Z403,(R u82 Z1329 82),(R u108 Z2256 108),Z3539⟩,⟨Z652,(R u62 Z1507 62),(R Z2459 u64 64),Z3791⟩,⟨(R u18 Z971 18),Z1868,Z2745,Z3930⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1197 32),Z2065,(R u62 Z3194 62)⟩,⟨(R u65 Z450 65),Z1381,Z2280,Z3613⟩,⟨Z723,(R u32 Z1617 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨Z1023,(R u34 Z1910 34),(R (R Z2805 u114 114) u126 126),Z3959⟩⟩,⟨⟨Z293,(R Z1234 u96 96),Z2109,Z3333⟩,⟨Z528,(R u32 Z1412 32),Z2331,Z3665⟩,⟨Z821,Z1754,Z2653,Z3864⟩,⟨Z1064,Z1955,(R Z2911 u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4111,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2016,(R u62 Z2972 62)⟩,⟨(R Z352 u79 79),(R Z1286 u81 81),(R (R Z2194 u44 44) u59 59),Z3491⟩,⟨(R u108 Z604 108),(R Z1473 u61 61),(R Z2376 u126 126),Z3759⟩,⟨Z949,(R u34 Z1811 34),(R Z2699 u114 114),Z3902⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,(R Z1176 u95 95),Z2046,(R u108 Z3111 108)⟩,⟨(R u1 Z417 1),Z1337,(R u108 Z2261 108),Z3553⟩,⟨(R Z667 u79 79),(R u62 (R u32 Z1516 32) 62),(R u108 Z2474 108),Z3800⟩,⟨(R u18 Z983 18),Z1881,(R u62 Z2755 62),Z3936⟩⟩,⟨⟨(R u65 Z237 65),Z1205,Z2080,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z486,(R Z1391 u123 123),(R Z2299 u61 61),Z3617⟩,⟨Z790,(R (R u32 Z1628 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z1037,(R u34 Z1917 34),Z2878,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R Z298 u66 66),Z1242,(R Z2115 u97 97),Z3341⟩,⟨Z542,Z1428,(R u62 Z2337 62),Z3688⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1768 u33 33),Z2664,Z3874⟩,⟨(R Z1071 u81 81),Z1969,Z2922,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4121,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1126,Z2021,Z2994⟩,⟨Z373,(R u18 Z1299 18),(R u108 Z2200 108),Z3500⟩,⟨Z618,(R u125 Z1491 125),(R u63 Z2390 63),Z3764⟩,⟨Z960,(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1181 u95 95) u119 119),Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z424 1),Z1355,(R u108 Z2267 108),Z3574⟩,⟨Z694,(R u63 (R u32 Z1557 32) 63),Z2488,Z3806⟩,⟨(R u82 Z999 82),Z1892,(R u62 Z2767 62),Z3944⟩⟩,⟨⟨Z247,Z1215,(R Z2089 u33 33),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z497,(R u32 Z1395 32),(R u125 Z2310 125),Z3632⟩,⟨(R u32 Z794 32),(R (R u32 Z1632 32) u64 64),Z2630,Z3848⟩,⟨(R Z1044 u17 17),(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z316,Z1254,(R u108 (R u98 Z2145 98) 108),Z3428⟩,⟨Z554,Z1440,(R u62 Z2343 62),Z3716⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1779,(R Z2673 u50 50),Z3879⟩,⟨(R u18 Z1077 18),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),Z2958⟩,⟨Z332,Z1265,(R u98 Z2160 98),Z3458⟩,⟨(R Z563 u79 79),(R Z1446 u96 96),Z2356,Z3724⟩,⟨Z934,Z1792,Z2682,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1153 u55 55),Z2039,(R (R Z3017 u114 114) u126 126)⟩,⟨Z400,(R u82 Z1323 82),(R u108 Z2253 108),Z3525⟩,⟨(R Z640 u15 15),(R u32 Z1502 32),Z2450,Z3786⟩,⟨(R Z966 u81 81),Z1852,(R u125 Z2735 125),Z3923⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1191 32),Z2060,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u65 Z446 65),Z1369,(R u108 Z2273 108),Z3594⟩,⟨Z720,(R u63 Z1571 63),Z2525,Z3826⟩,⟨(R u82 Z1010 82),(R Z1904 u97 97),Z2795,Z3955⟩⟩,⟨⟨Z287,(R Z1230 u96 96),Z2102,Z3323⟩,⟨Z512,Z1404,(R Z2324 u111 111),Z3642⟩,⟨Z814,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z1053,(R u98 Z1948 98),(R Z2908 u119 119),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4105,Z88,Z88⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z2968⟩,⟨Z345,Z1274,Z2183,Z3475⟩,⟨(R u108 Z595 108),(R Z1469 u61 61),Z2364,Z3741⟩,⟨(R Z940 u17 17),Z1799,(R Z2694 u114 114),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z172,Z4139,Z172,Z172⟩,Z1158,Z2043,(R (R Z3093 u59 59) u64 64)⟩,⟨Z404,(R u82 Z1331 82),(R u108 Z2257 108),Z3540⟩,⟨Z653,(R u62 Z1510 62),(R (R Z2460 u44 44) u64 64),Z3792⟩,⟨(R u18 Z972 18),(R Z1874 u33 33),(R u125 Z2746 125),Z3931⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1199 32),Z2067,(R u62 Z3195 62)⟩,⟨(R u65 Z452 65),(R Z1388 u95 95),Z2281,Z3614⟩,⟨Z777,(R u32 Z1618 32),Z2594,Z3831⟩,⟨Z1025,(R u34 Z1911 34),Z2859,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R Z294 u66 66),Z1235,(R Z2111 u97 97),Z3335⟩,⟨Z532,(R u32 Z1413 32),(R u62 Z2332 62),Z3680⟩,⟨(R (R Z824 u79 79) u96 96),Z1763,Z2654,Z3866⟩,⟨Z1065,Z1958,Z2912,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4112,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),Z2017,(R u62 Z2977 62)⟩,⟨Z353,Z1288,(R (R Z2195 u44 44) u59 59),Z3495⟩,⟨(R u108 Z606 108),(R u125 Z1480 125),(R Z2380 u126 126),Z3760⟩,⟨Z950,(R u98 Z1826 98),Z2700,Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4156,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2047,Z3112⟩,⟨(R u1 Z420 1),Z1341,(R u108 Z2262 108),Z3560⟩,⟨(R Z668 u79 79),Z1532,Z2476,Z3801⟩,⟨(R u18 Z985 18),Z1882,Z2757,Z3937⟩⟩,⟨⟨(R u65 Z238 65),Z1211,Z2083,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z488,(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3618⟩,⟨(R u32 Z791 32),(R (R u32 Z1629 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨Z1038,(R u34 Z1922 34),(R (R Z2880 u55 55) u64 64),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R Z299 u66 66),Z1247,(R u34 Z2122 34),Z3385⟩,⟨Z546,Z1429,(R u62 Z2339 62),Z3691⟩,⟨(R u82 Z906 82),(R Z1769 u33 33),Z2665,Z3875⟩,⟨(R Z1072 u81 81),Z1971,(R (R Z2933 u59 59) u61 61),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2028,Z2995⟩,⟨Z383,(R u18 Z1303 18),(R u108 Z2205 108),Z3505⟩,⟨Z628,(R u125 Z1493 125),(R u63 Z2394 63),Z3765⟩,⟨Z961,(R u108 (R u98 Z1836 98) 108),(R (R Z2722 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,Z2054,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u1 Z426 1),(R Z1363 u59 59),(R u108 Z2268 108),Z3575⟩,⟨Z695,(R u63 (R u32 Z1560 32) 63),Z2499,Z3808⟩,⟨(R u82 Z1000 82),Z1893,(R u62 Z2768 62),Z3945⟩⟩,⟨⟨Z275,Z1218,Z2091,Z3317⟩,⟨Z498,Z1398,(R u125 Z2312 125),Z3633⟩,⟨Z795,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨(R Z1046 u17 17),(R u98 Z1938 98),Z2898,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z319,(R Z1256 u17 17),(R u98 Z2148 98),Z3441⟩,⟨Z558,(R Z1441 u96 96),Z2344,Z3718⟩,⟨Z917,Z1780,Z2678,Z3880⟩,⟨(R u18 Z1081 18),(R Z1984 u55 55),(R u125 Z2943 125),Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
