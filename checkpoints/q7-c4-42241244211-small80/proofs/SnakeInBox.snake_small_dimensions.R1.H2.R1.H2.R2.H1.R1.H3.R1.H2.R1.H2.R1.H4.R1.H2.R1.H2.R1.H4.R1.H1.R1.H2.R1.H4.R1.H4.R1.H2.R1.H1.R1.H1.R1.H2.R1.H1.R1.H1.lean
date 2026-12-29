import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 85771570872336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 1035937878814244998) (lf 127008761233574)) (node (node (lf 1187857) (lf 102265185058846) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 123709085556881) (lf 132506990739632)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135846) (lf 66526963769431) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 14362124374) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 139103322218701) (lf 3162439))) (node (node (node (lf 581639) (lf 131951059927056) (lf 581639) (lf 581639)) (lf 7046832169) (lf 14564270217) (lf 1925227)) (node (node (lf 5570207763) (lf 376867) (lf 5570207763) (lf 5570207763)) (lf 1080961228892078224) (lf 63227757748243) (lf 134156727763122)) (node (node (lf 119307817394327) (lf 128655343566906) (lf 119307817394327) (lf 119307817394327)) (lf 66524279021593) (lf 136904298930389) (lf 3260681)) (node (node (lf 18144022437905) (lf 15369764960) (lf 18144022437905) (lf 18144022437905)) (lf 9298010295745849426076) (lf 1761439) (lf 3440987))) (node (node (node (lf 110512261177481) (lf 15369175064) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431499) (lf 6241787981) (lf 132507057873101)) (node (node (lf 15944596496403) (lf 15704809578) (lf 15944596496403) (lf 15944596496403)) (lf 133603213598867) (lf 7852433491) (lf 139104933028053)) (node (node (lf 32437673615379) (lf 136352327729216) (lf 32437673615379) (lf 32437673615379)) (lf 136901614182553) (lf 1558295504352788506) (lf 3522847)) (node (node (lf 88521357631641) (lf 16912449637) (lf 88521357631641) (lf 88521357631641)) (lf 869298094524989600) (lf 123709890896033) (lf 3342697))) (node (node (node (lf 112710479093899) (lf 10469621788) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 5436465227) (lf 876647)) (node (node (lf 30238650343447) (lf 14630469678) (lf 30238650343447) (lf 30238650343447)) (lf 12685090997) (lf 1761367) (lf 136905641107641)) (node (node (lf 8043492070650799079562) (lf 16644595832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 103366643761306) (lf 68725718605853) (lf 3440955)) (node (node (lf 123708011454617) (lf 138555109113976) (lf 123708011454617) (lf 123708011454617)) (lf 1876169) (lf 2007269) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 9664053264) (lf 1597575) (lf 1597575)) (lf 1026919682631073954) (lf 5973352521) (lf 136905372803303)) (node (node (lf 114909770817673) (lf 10603839518) (lf 114909770817673) (lf 114909770817673)) (lf 62126769446957) (lf 132505178546321) (lf 1990771)) (node (node (lf 118209782145159) (lf 131953610063926) (lf 118209782145159) (lf 118209782145159)) (lf 100617260679318) (lf 53332287332377) (lf 139104060407996)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 139103053652125) (lf 3162443))) (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 50033081294923) (lf 130307900334283)) (node (node (lf 3422773267) (lf 12885426211) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 133605092925651) (lf 68727597867123)) (node (node (lf 6789122479188201341064) (lf 138550948364346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719529) (lf 123709622395033) (lf 3375385)) (node (node (lf 53328528793617) (lf 133055940280416) (lf 53328528793617) (lf 53328528793617)) (lf 35738221944865) (lf 53332555735073) (lf 3318163))) (node (node (node (lf 2885787659) (lf 133051108442136) (lf 2885787659) (lf 2885787659)) (lf 837764100167843978) (lf 14027432139) (lf 130307900154029)) (node (node (lf 10182981059645553156114) (lf 16241680498) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 7852433429) (lf 9298276040563618513076)) (node (node (lf 85232590957988797898440714) (lf 14362894422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1531963) (lf 121510733439179) (lf 3309861)) (node (node (lf 106113677910169) (lf 133056342933606) (lf 106113677910169) (lf 106113677910169)) (lf 811075) (lf 106993846205060452603936802) (lf 3342701))) (node (node (node (lf 918828892453707914) (lf 10469810204) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 5302214727) (lf 843823)) (node (node (lf 30238650327059) (lf 15435874350) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 1540278906820018198) (lf 136904768684216)) (node (node (lf 1286173) (lf 14630469710) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 53332555702301) (lf 3375425)) (node (lf 8265006124671624773776) (lf 1026937276964864194) (lf 57731273252903) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 9664225296) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 99135754527527676485877768) (lf 136904835915945)) (node (node (lf 936845489248239752) (lf 10604027934) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607917) (lf 1080987069898653840) (lf 1666395641519685682)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 123709622509781) (lf 3260675)) (node (node (lf 10805829783) (lf 15369715802) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 9298167940976811278492) (lf 3359063))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 15637815465) (lf 129207314784459) (lf 129758144512170)) (node (node (lf 14161191059) (lf 1335374) (lf 14161191059) (lf 14161191059)) (lf 92487031319405306755432466) (lf 133605092909203) (lf 112434676543674628493180980)) (node (node (lf 7969822190145161576584) (lf 119859653066816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3375389)) (node (node (lf 53328528777241) (lf 15436914790) (lf 53328528777241) (lf 53328528777241)) (lf 1441187618913386528) (lf 1585320401054597152) (lf 3490145))) (node (node (node (lf 5033385995) (lf 10469269532) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 14832771277) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 16912769148) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 14295916693) (lf 2039929)) (node (node (lf 102814874558603) (lf 15033983072) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001626) (lf 14698504347) (lf 3309875)) (node (node (lf 88521223381137) (lf 133056611369066) (lf 88521223381137) (lf 88521223381137)) (lf 1859779) (lf 8929278099347788546210) (lf 3391859))) (node (node (node (lf 5301854225) (lf 131951865233436) (lf 5301854225) (lf 5301854225)) (lf 3288719403) (lf 53331750412365) (lf 7584161873)) (node (node (lf 47832447049751) (lf 16643981358) (lf 47832447049751) (lf 47832447049751)) (lf 31339772796951) (lf 14564384967) (lf 68727329235005)) (node (node (lf 85837127663781805736280076) (lf 15435874382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221912093) (lf 139103322218715) (lf 3522881)) (node (lf 1400995) (lf 56630687948871) (lf 128108608643239) (lf 3375485)))) (node (node (node (node (lf 2617319431) (lf 119856431841296) (lf 2617319431) (lf 2617319431)) (lf 1035920284480454790) (lf 13490512009) (lf 136904835670185)) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 63227757764691) (lf 134706483585203)) (node (node (lf 84628054252200188107210760) (lf 119859250413626) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023605) (lf 123709622509721) (lf 3350935)) (node (node (lf 18144022470681) (lf 133055537627226) (lf 18144022470681) (lf 18144022470681)) (lf 7084401006900703232156) (lf 1843415) (lf 3539287))) (node (node (node (lf 92919001325703) (lf 10201186328) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 1053954476615417994) (lf 1941613)) (node (node (lf 12013756563) (lf 15033172003) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 8929206032956583854226) (lf 136905641320629)) (node (node (lf 32437673631771) (lf 126456722931776) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 1794139) (lf 3359007)) (node (node (lf 35736342700049) (lf 16241279077) (lf 35736342700049) (lf 35736342700049)) (lf 106115490054320) (lf 15101272273) (lf 3309923))) (node (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 14832738445) (lf 925803)) (node (node (lf 1237015) (lf 548910) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 16443482325) (lf 1693419988130136120)) (node (node (lf 102815008776331) (lf 16107044931) (lf 102815008776331) (lf 102815008776331)) (lf 103916399648923) (lf 53332555817037) (lf 3506487)) (node (node (lf 123705863938193) (lf 136355548954736) (lf 123705863938193) (lf 123705863938193)) (lf 1679555) (lf 958565) (lf 3309941))) (node (node (node (lf 5301985291) (lf 10603487262) (lf 5301985291) (lf 5301985291)) (lf 385067) (lf 53331750412305) (lf 132507057856721)) (node (node (lf 87421443301511) (lf 13087719478) (lf 87421443301511) (lf 87421443301511)) (lf 101717107957927) (lf 14430036119) (lf 1711436585126035516)) (node (node (lf 121508719763613) (lf 16643981390) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187765) (lf 121510733389981) (lf 3227973)) (node (lf 1384611) (lf 118210990497927) (lf 127558852821158) (lf 3506557))))) (node (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 1646665) (lf 1908841)) (node (node (lf 5436219409) (lf 105563719991326) (lf 5436219409) (lf 5436219409)) (lf 35737416622097) (lf 132505178579089) (lf 132506990543024)) (node (node (lf 100615985488019) (lf 15369420854) (lf 100615985488019) (lf 100615985488019)) (lf 101167352135830) (lf 53332287348761) (lf 139104597410012)) (node (node (lf 8117414157133615939724) (lf 15369683030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021045) (lf 123709890863261) (lf 3342663))) (node (node (node (lf 4764917767) (lf 133050571571216) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 15638012041) (lf 7315742819)) (node (node (lf 1812127763) (lf 1335342) (lf 1812127763) (lf 1812127763)) (lf 1080969475564863632) (lf 63228026183699) (lf 1099011914909499570)) (node (node (lf 101715094462601) (lf 131953878499386) (lf 101715094462601) (lf 101715094462601)) (lf 106115288719541) (lf 123709622493337) (lf 3244301)) (node (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808193998979228) (lf 123159933796510) (lf 3490139))) (node (node (node (lf 900812294115631238) (lf 126454038577176) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167038635) (lf 7315529805) (lf 132507057873069)) (node (node (lf 29139004497941) (lf 16107044899) (lf 29139004497941) (lf 29139004497941)) (lf 6863008549520194945170) (lf 7852466261) (lf 139104933028021)) (node (node (lf 32437673615371) (lf 138551351017536) (lf 32437673615371) (lf 32437673615371)) (lf 7084382990303170461848) (lf 14832853203) (lf 3178789)) (node (node (lf 106113677910173) (lf 16913309820) (lf 106113677910173) (lf 106113677910173)) (lf 581699) (lf 1013430876934635680) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 5436465223) (lf 876623)) (node (node (lf 47830836387863) (lf 15033172014) (lf 47830836387863) (lf 47830836387863)) (lf 12416622741) (lf 1540279456911474758) (lf 136905574121688)) (node (node (lf 8043618172539944263826) (lf 16912449603) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 102816283967642) (lf 68725987057749) (lf 3506491)) (node (lf 123708011454609) (lf 1745101) (lf 1892455) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 100065222246416) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 7047094345) (lf 132506789404873)) (node (node (lf 114910844690577) (lf 117658348077086) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446953) (lf 132506252353681) (lf 64329148424243)) (node (node (lf 6715326495144419672198) (lf 133053121708086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 66526963769417) (lf 3162371)) (node (node (lf 2214846487) (lf 138552827412566) (lf 2214846487) (lf 2214846487)) (lf 106115557138589) (lf 9298167940976811344076) (lf 3342667))) (node (node (node (lf 13355901063) (lf 86871619387416) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 58829979639883) (lf 130307900334251)) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (lf 63225610002451) (lf 133605361361107) (lf 66528306159701)) (node (node (lf 7969714099905612644488) (lf 13087801408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719513) (lf 136904298930329) (lf 3490073)) (node (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (lf 35737953509409) (lf 1585320401323098192) (lf 3375457))) (node (node (node (lf 221195) (lf 136349643374616) (lf 221195) (lf 221195)) (lf 1053936882281627786) (lf 14832738507) (lf 139104396091597)) (node (node (lf 86321931657363) (lf 16643981347) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 14564368595) (lf 9150688575524852891828)) (node (node (lf 102815008792731) (lf 14630469699) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487979) (lf 121510733439131) (lf 3326245)) (node (node (lf 123705863954585) (lf 136354877866086) (lf 123705863954585) (lf 123705863954585)) (lf 1630403) (lf 133606435250403) (lf 3285391))) (node (node (node (lf 5301739531) (lf 15369207836) (lf 5301739531) (lf 5301739531)) (lf 15906218125) (lf 647243) (lf 647215)) (node (node (lf 47830836371475) (lf 15704342574) (lf 47830836371475) (lf 47830836371475)) (lf 16443154581) (lf 14564384979) (lf 1121530463204868280)) (node (node (lf 51129237069845) (lf 15033172046) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860061) (lf 68725987057693) (lf 3408193)) (node (lf 417827) (lf 1630279) (lf 6913024071) (lf 3539321)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 14027399367) (lf 136905372803273)) (node (node (lf 936845490254913676) (lf 15369224222) (lf 936845490254913676) (lf 936845490254913676)) (lf 132503030833297) (lf 1080987069898621072) (lf 1666395090623021106)) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (lf 66524816023607) (lf 136903762043093) (lf 3285391)) (node (node (lf 10671579287) (lf 126458467762266) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 9298154428528259072156) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (lf 12416524425) (lf 129206375243915) (lf 129758144315562)) (node (node (lf 10403111059) (lf 14362632278) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 133605361344659) (lf 112434676557187076642734132)) (node (node (lf 7969822190145161560200) (lf 123158187999296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 9150593986187843240088) (lf 3391773)) (node (node (lf 35736342732817) (lf 15705350250) (lf 35736342732817) (lf 35736342732817)) (lf 1441187618644951072) (lf 15101305049) (lf 3514795))) (node (node (node (lf 10403029131) (lf 10940022812) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 954848893111279762) (lf 12214255662) (lf 954848893111279762) (lf 954848893111279762)) (lf 7852204085) (lf 14832836821) (lf 66528305946681)) (node (node (lf 120407060603019) (lf 1876163) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272302936090) (lf 990912328639266970) (lf 3359031)) (node (node (lf 106113677893785) (lf 136355146301546) (lf 106113677893785) (lf 106113677893785)) (lf 630857) (lf 827491) (lf 3424627))) (node (node (node (lf 5301985297) (lf 133051376877596) (lf 5301985297) (lf 5301985297)) (lf 3288719399) (lf 53331750412361) (lf 7584161841)) (node (node (lf 87421443301523) (lf 16912449582) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501828646) (lf 14564384919) (lf 1711436585663037532)) (node (node (lf 103914654638235) (lf 15704342606) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311901) (lf 139103053766869) (lf 3547567)) (node (lf 1466531) (lf 47834057990151) (lf 128108608413863) (lf 3391869)))) (node (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 14564335817) (lf 8855486620552901755048)) (node (node (lf 1543675923) (lf 133051511095326) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 63228026200147) (lf 133605898215603)) (node (node (lf 119307280507029) (lf 123157785346106) (lf 119307280507029) (lf 119307280507029)) (lf 35737953443865) (lf 136903762043081) (lf 3449251)) (node (node (lf 18144022470673) (lf 136354072559706) (lf 18144022470673) (lf 18144022470673)) (lf 9298023808194401697964) (lf 1843359) (lf 3178841))) (node (node (node (lf 110512261111943) (lf 117657945423896) (lf 110512261111943) (lf 110512261111943)) (lf 1400875) (lf 1679437) (lf 68727060930667)) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 8929206034056095482002) (lf 139104664576213)) (node (node (lf 50029859676187) (lf 128655746220096) (lf 50029859676187) (lf 50029859676187)) (lf 106115288604825) (lf 1558296054712647754) (lf 3408159)) (node (node (lf 53328528744465) (lf 16242221170) (lf 53328528744465) (lf 53328528744465)) (lf 106115490054304) (lf 15101272225) (lf 3178857))) (node (node (node (lf 13624369291) (lf 105563585773596) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 15906480269) (lf 925799)) (node (node (lf 17044108140563) (lf 1597486) (lf 17044108140563) (lf 17044108140563)) (lf 12685058227) (lf 14832803989) (lf 1693419987324829752)) (node (node (lf 120409073901723) (lf 16107724912) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 68725987057755) (lf 3522871)) (node (node (lf 123708011454621) (lf 138554572243056) (lf 123708011454621) (lf 123708011454621)) (lf 1745091) (lf 1876195) (lf 3342709))) (node (node (node (lf 3154370567) (lf 10940039198) (lf 3154370567) (lf 3154370567)) (lf 385063) (lf 62128917192781) (lf 132507057856689)) (node (node (lf 100615985504407) (lf 12214452278) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957911) (lf 972895731106496662) (lf 139104664527069)) (node (node (lf 121506572181645) (lf 16912449614) (lf 121506572181645) (lf 121506572181645)) (lf 106115557187757) (lf 139103053766813) (lf 3260741)) (node (lf 1482915) (lf 127007083520135) (lf 1044962122311188646) (lf 3539325))))) (node (node (node (node (node (lf 1204359) (lf 9663963152) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 5436416071) (lf 62129454243913)) (node (node (lf 44533509398537) (lf 10603749406) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446959) (lf 132506252353737) (lf 132506722107568)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 66526426882073) (lf 139104597409980)) (node (node (lf 8117414155484147122316) (lf 126458199326806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399599773) (lf 139103322218653) (lf 3375433))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 8560262142083443769480) (lf 7181262891)) (node (node (lf 3422740499) (lf 12215148598) (lf 3422740499) (lf 3422740499)) (lf 1080969475564830864) (lf 102158438002440724053245970) (lf 133605831098546)) (node (node (lf 101715631349909) (lf 133053390143546) (lf 101715631349909) (lf 101715631349909)) (lf 101717107974297) (lf 136903762026649) (lf 3178773)) (node (node (lf 53328528793625) (lf 128657893703776) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 1843297) (lf 3539291))) (node (node (node (lf 900812294652502150) (lf 128653061865496) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204227498123) (lf 5436448781) (lf 139104127639757)) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (lf 8929043885775664726162) (lf 5973385237) (lf 136905641074869)) (node (node (lf 50029859659787) (lf 639043) (lf 50029859659787) (lf 50029859659787)) (lf 9150449853405433594024) (lf 14832853195) (lf 3195173)) (node (node (lf 123705863954589) (lf 128658296356966) (lf 123705863954589) (lf 123705863954589)) (lf 614467) (lf 1859683) (lf 3244397))) (node (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 663631) (lf 876591)) (node (node (lf 47830433718279) (lf 827438) (lf 47830433718279) (lf 47830433718279)) (lf 16443187381) (lf 1540279456911474710) (lf 136905574121656)) (node (node (lf 8043618172539944263818) (lf 16913031292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1548349) (lf 53332555767837) (lf 3522875)) (node (lf 8264866511433774596240) (lf 1876173) (lf 7047274595) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 102264245534736) (lf 1335435) (lf 1335435)) (lf 30239724199943) (lf 5436416009) (lf 132506789404841)) (node (node (lf 792721505079361672) (lf 119857371365406) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446929) (lf 1080987069898653896) (lf 1666395641519816786)) (node (node (lf 7895918115861830975622) (lf 136351656640566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558581) (lf 66526963769369) (lf 3187075)) (node (node (lf 1288047087694594070) (lf 123159932829786) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 139101174472885) (lf 8265136760400524181660) (lf 3162451))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 50033081278475) (lf 130307900137643)) (node (node (lf 10403094675) (lf 1597603) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 133604958691475) (lf 68727597867093)) (node (node (lf 7969822190145161576596) (lf 12885540928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184567) (lf 136903761928345) (lf 3522841)) (node (node (lf 18143888220177) (lf 138553498501216) (lf 18143888220177) (lf 18143888220177)) (lf 1441187618913452080) (lf 1585320401323098144) (lf 3408225))) (node (node (node (lf 352267) (lf 138548666662936) (lf 352267) (lf 352267)) (lf 1417261) (lf 15906480331) (lf 139104396091565)) (node (node (lf 117108257235091) (lf 16644333688) (lf 117108257235091) (lf 117108257235091)) (lf 4094074931) (lf 14832804051) (lf 9298262528114529304756)) (node (node (lf 102814874558611) (lf 14631329882) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487963) (lf 14698569931) (lf 3162419)) (node (node (lf 106113677910161) (lf 138553901154406) (lf 106113677910161) (lf 106113677910161)) (lf 1663171) (lf 8634112179769926238370) (lf 3482023))) (node (node (node (lf 5301739527) (lf 126454307012636) (lf 5301739527) (lf 5301739527)) (lf 8707709976289488486540) (lf 647239) (lf 1974385)) (node (node (lf 30238650327047) (lf 16107044910) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759956) (lf 119311441748167) (lf 2072701)) (node (node (lf 51131384569883) (lf 827470) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3440961)) (node (lf 811043) (lf 47834058006599) (lf 6912794663) (lf 3187075)))) (node (node (node (node (lf 873787397950750854) (lf 9664315408) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875298439) (lf 14564270279) (lf 136905372803241)) (node (node (lf 936845490254913672) (lf 126454441230366) (lf 936845490254913672) (lf 936845490254913672)) (lf 106114751733905) (lf 1728595) (lf 134706483716307)) (node (node (lf 48932092911641) (lf 12482887738) (lf 48932092911641) (lf 48932092911641)) (lf 66524279136281) (lf 119311441764505) (lf 3293443)) (node (node (lf 87971601793174) (lf 128657491050586) (lf 87971601793174) (lf 87971601793174)) (lf 139100905971869) (lf 9298167940976408625308) (lf 3424599))) (node (node (node (lf 9740205152083120300038) (lf 105563317338136) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637881001) (lf 129207314768011) (lf 1062978719843958954)) (node (node (lf 12013723795) (lf 14630469667) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 8043744303020015894674) (lf 139104933028083)) (node (node (lf 1269787) (lf 12885729344) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 9150593986187843141784) (lf 3490077)) (node (node (lf 53328528777233) (lf 16107044965) (lf 53328528777233) (lf 53328528777233)) (lf 106115288670369) (lf 15101305041) (lf 3539297))) (node (node (node (lf 11476770955) (lf 10469359644) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 14027432077) (lf 9298226494919463764140)) (node (node (lf 954862087250813074) (lf 12482723886) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094074901) (lf 16443449557) (lf 1693419988130267224)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 1414162721943142426) (lf 1810525) (lf 3408183)) (node (node (lf 123705863938201) (lf 138554169589866) (lf 123705863938201) (lf 123705863938201)) (lf 11953940565911115726914) (lf 860261) (lf 3506547))) (node (node (node (lf 3154370571) (lf 136349911810076) (lf 3154370571) (lf 3154370571)) (lf 401455) (lf 62127843434569) (lf 7583965233)) (node (node (lf 100615582834835) (lf 102266795671606) (lf 100615582834835) (lf 100615582834835)) (lf 1396146674501828630) (lf 14430134471) (lf 1711436585663037500)) (node (node (lf 121506840682651) (lf 16107044942) (lf 121506840682651) (lf 121506840682651)) (lf 68723570810909) (lf 121510733455517) (lf 3178821)) (node (lf 1859747) (lf 98531217785703672605851654) (lf 127008828350631) (lf 3416479)))) (node (node (node (node (lf 188423) (lf 15369109520) (lf 188423) (lf 188423)) (lf 3825606697) (lf 15638077641) (lf 9150634525732254580904)) (node (node (lf 1812111379) (lf 136350046027806) (lf 1812111379) (lf 1812111379)) (lf 864788446778294416) (lf 63228026216531) (lf 134156727894226)) (node (node (lf 88520954929289) (lf 15369453626) (lf 88520954929289) (lf 88520954929289)) (lf 66524816023593) (lf 119311441666201) (lf 3514795)) (node (node (lf 35736342749213) (lf 138553095848026) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401697948) (lf 1794263) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 119856968712216) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 5436448843) (lf 110016382146554406048989228)) (node (node (lf 14161436819) (lf 15435874339) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 1744981) (lf 139104664576181)) (node (node (lf 50029725442067) (lf 131954281152576) (lf 50029725442067) (lf 50029725442067)) (lf 136902151184553) (lf 1558296054712647706) (lf 3440927)) (node (node (lf 53330676293657) (lf 16643981413) (lf 53330676293657) (lf 53330676293657)) (lf 106115489988768) (lf 15101206689) (lf 3211625))) (node (node (node (lf 13624500363) (lf 10469531676) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 8707854109071898132620) (lf 925775)) (node (node (lf 47830433718291) (lf 639022) (lf 47830433718291) (lf 47830433718291)) (lf 12148170901) (lf 16443416725) (lf 136905641238745)) (node (node (lf 120409073868947) (lf 16241279043) (lf 120409073868947) (lf 120409073868947)) (lf 103366643826858) (lf 53332555816989) (lf 3359035)) (node (node (lf 106113677861009) (lf 136355683172466) (lf 106113677861009) (lf 106113677861009)) (lf 1679561) (lf 1908965) (lf 3252619))) (node (node (node (lf 5301985287) (lf 10603577374) (lf 5301985287) (lf 5301985287)) (lf 1450033) (lf 62128917192721) (lf 132507057660081)) (node (node (lf 100615582834823) (lf 117659958689846) (lf 100615582834823) (lf 100615582834823)) (lf 101717107859607) (lf 1777753) (lf 139104664527037)) (node (node (lf 6936696433977169445004) (lf 119861129461846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187741) (lf 139103322218709) (lf 3293509)) (node (lf 1417385) (lf 127008023044231) (lf 1044962122311188646) (lf 3383707))))) (node (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 7047028807) (lf 108807456308923179341512744)) (node (node (lf 97317584773257) (lf 13087522846) (lf 97317584773257) (lf 97317584773257)) (lf 62125695688721) (lf 123709085524113) (lf 1085497268139327664)) (node (node (lf 100615985488007) (lf 128655075131446) (lf 100615985488007) (lf 100615985488007)) (lf 101167352037526) (lf 66526963769429) (lf 139104597278908)) (node (node (lf 8117414157133615890572) (lf 131955757547606) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021037) (lf 139103053717661) (lf 3457353))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 5570224147) (lf 12483584058) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 102158438020455122562727954) (lf 2007157)) (node (node (lf 119307817394313) (lf 136351925076026) (lf 119307817394313) (lf 119307817394313)) (lf 136901614297269) (lf 136904298930377) (lf 3277077)) (node (node (lf 35736342749201) (lf 131956428636256) (lf 35736342749201) (lf 35736342749201)) (lf 35738222010401) (lf 53332555800609) (lf 3244381))) (node (node (node (lf 106507) (lf 131951596797976) (lf 106507) (lf 106507)) (lf 129205167022219) (lf 7315496973) (lf 139104127639725)) (node (node (lf 10182981059645284720658) (lf 16241279011) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929061900174174208146) (lf 6241820693) (lf 139104664330421)) (node (node (lf 50031738740763) (lf 1597518) (lf 50031738740763) (lf 50031738740763)) (lf 9150418326558640242840) (lf 14832853147) (lf 3260709)) (node (node (lf 88521357598865) (lf 131956831289446) (lf 88521357598865) (lf 88521357598865)) (lf 680003) (lf 63229100089443) (lf 3309933))) (node (node (node (lf 918828891648401546) (lf 123155772080156) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 5302214727) (lf 843855)) (node (node (lf 47832447000599) (lf 1876014) (lf 47832447000599) (lf 47832447000599)) (lf 12685058197) (lf 1540279456911376406) (lf 136905573990584)) (node (node (lf 8043618172539877081226) (lf 14362001486) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738222026781) (lf 68725987057741) (lf 3350935)) (node (lf 8265006124671624773784) (lf 1876181) (lf 7047274567) (lf 3473785)))) (node (node (node (node (lf 1597579) (lf 105562780467216) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 7047028745) (lf 136904835915977)) (node (node (lf 936836693155217544) (lf 123155906297886) (lf 936836693155217544) (lf 936836693155217544)) (lf 106114751766673) (lf 1008921229187940496) (lf 1666395641519816754)) (node (node (lf 7896026205551422750854) (lf 138550679928886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558569) (lf 103972048106303450790821912) (lf 3227907)) (node (node (lf 10805829787) (lf 14630559834) (lf 10805829787) (lf 10805829787)) (lf 106115557073053) (lf 9298167940976811344028) (lf 3342675))) (node (node (node (lf 891803995751907463) (lf 10200924184) (lf 891803995751907463) (lf 891803995751907463)) (lf 11879653513) (lf 99740291179273090748661770) (lf 129758144512202)) (node (node (lf 12013707411) (lf 639011) (lf 12013707411) (lf 12013707411)) (lf 92487031301390908245950482) (lf 133605361377491) (lf 68727597867061)) (node (node (lf 7969822186296669536392) (lf 117660629778496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 9150593986187843240136) (lf 3244315)) (node (node (lf 35736342732825) (lf 15435874405) (lf 35736342732825) (lf 35736342732825)) (lf 1441187618913452064) (lf 1585320401323032608) (lf 3440993))) (node (node (node (lf 614411) (lf 86871887822876) (lf 614411) (lf 614411)) (lf 3288703019) (lf 13758980237) (lf 132507057627309)) (node (node (lf 99516339658901) (lf 16912449571) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 16443416787) (lf 9298276040562678857908)) (node (node (lf 120407060603027) (lf 15033172035) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001642) (lf 14698569883) (lf 3277107)) (node (node (lf 123708011454623) (lf 131957099724906) (lf 123708011454623) (lf 123708011454623)) (lf 1728707) (lf 8929260084949279064226) (lf 3359091))) (node (node (node (lf 3154370577) (lf 128653330300956) (lf 3154370577) (lf 3154370577)) (lf 26941189349415) (lf 1712209) (lf 7584194641)) (node (node (lf 47830836371463) (lf 16241279022) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 119311441748119) (lf 68727329366077)) (node (node (lf 85837127663781805736280084) (lf 1876046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 123709890978005) (lf 3506497)) (node (lf 1368227) (lf 56630151028807) (lf 128108608643271) (lf 3219847)))) (node (node (node (node (lf 73735) (lf 117657408552976) (lf 73735) (lf 73735)) (lf 819747502366670982) (lf 15638012103) (lf 132506789159081)) (node (node (lf 7674638256168252833928) (lf 128653464518686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 50033618231379) (lf 134706483716275)) (node (node (lf 84628054252200188107210772) (lf 117660227125306) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953542169) (lf 136904298930391) (lf 3326211)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 139100905906333) (lf 1843419) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 981896882577490058) (lf 129207784521898)) (node (node (lf 14161207443) (lf 14631067738) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 8929188018558074372242) (lf 136905641320661)) (node (node (lf 17044376608787) (lf 15369502784) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184565) (lf 9150593986187708924056) (lf 3522845)) (node (node (lf 53330676293661) (lf 16108003440) (lf 53330676293661) (lf 53330676293661)) (lf 869298094524989600) (lf 15101304993) (lf 3162467))) (node (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 15906611405) (lf 9298240007367613317292)) (node (node (lf 954862087519248530) (lf 12885426222) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171285) (lf 14564368533) (lf 1693419988130267192)) (node (node (lf 102815008776339) (lf 15705071722) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 53332555817045) (lf 3424567)) (node (node (lf 106113677893777) (lf 133057014022256) (lf 106113677893777) (lf 106113677893777)) (lf 1646787) (lf 893029) (lf 3539315))) (node (node (node (lf 5301854219) (lf 138548935098396) (lf 5301854219) (lf 5301854219)) (lf 3154468903) (lf 62128917192783) (lf 62129454063665)) (node (node (lf 118207768879251) (lf 105565330604086) (lf 118207768879251) (lf 118207768879251)) (lf 1396146674501730326) (lf 14430134423) (lf 1711436585662906428)) (node (node (lf 103914386186381) (lf 16241279054) (lf 103914386186381) (lf 103914386186381)) (lf 68723570745373) (lf 139103053766861) (lf 3195205)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 127558852821190) (lf 3441021)))) (node (node (node (node (lf 319495) (lf 128652524994576) (lf 319495) (lf 319495)) (lf 3288670217) (lf 15638143177) (lf 9150666052578913616040)) (node (node (lf 3422724115) (lf 138549069316126) (lf 3422724115) (lf 3422724115)) (lf 1080969475564863656) (lf 50033618214931) (lf 134156727894194)) (node (node (lf 101715631349911) (lf 126456320278586) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023577) (lf 136903762043033) (lf 3547567)) (node (node (lf 53328528793629) (lf 15033213024) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808194401632412) (lf 1794207) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 6241755211) (lf 139104396091627)) (node (node (lf 1220629) (lf 15436374118) (lf 1220629) (lf 1220629)) (lf 133602945163411) (lf 6241820755) (lf 134706483601589)) (node (node (lf 50031738724379) (lf 133053792796736) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184537) (lf 1558296054712582170) (lf 3490079)) (node (node (lf 53330676293649) (lf 16644874360) (lf 53330676293649) (lf 53330676293649)) (lf 106115221553312) (lf 123709890961569) (lf 3228009))) (node (node (node (lf 9887797121270329483274) (lf 13087506460) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906218155) (lf 5436465227) (lf 925743)) (node (node (lf 17044108140551) (lf 14362001454) (lf 17044108140551) (lf 17044108140551)) (lf 16443154611) (lf 9003002018649834406036) (lf 136905641238713)) (node (node (lf 120409073868939) (lf 16241942642) (lf 120409073868939) (lf 120409073868939)) (lf 103366643826842) (lf 68725718605909) (lf 3391803)) (node (node (lf 123705863905425) (lf 138554706460786) (lf 123705863905425) (lf 123705863905425)) (lf 1745097) (lf 1941733) (lf 3375481))) (node (node (node (lf 5301985311) (lf 100066161770526) (lf 5301985311) (lf 5301985311)) (lf 35737416622125) (lf 132506252353741) (lf 132506990739664)) (node (node (lf 118207768879239) (lf 119858981978166) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 66526426882133) (lf 139104664395965)) (node (node (lf 8117288054694580748428) (lf 123159664394326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472891) (lf 123709890928797) (lf 3342661)) (node (lf 1482921) (lf 963880284776317062) (lf 127558852591782) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1e143828d11ad 0xa1c4048285101d 0xa3632e8970850f 0x271a4f1c41b07d1) (w 0x19a4476428d851a 0x1ce2146c28d0cb6 0x271e3b487398ffa 0x1ff43b449e5831a)) (q (w 0x269c286884693cf 0x51c0c649e993b2 0x1dc638f877093d7 0x1c743b749ed8766) (w 0xd7a4f7c73f0766 0x1f943f149f1826a 0x1b5c4fac76d13e7 0x172c2fb49f78766))) (q (q (w 0x147628e83e893f3 0x1f8c4fdc7e50f5d 0x27fe36c85b113fb 0x1eaa500c1ab0b61) (w 0x1ff43ef4a038e72 0x281e3fe87aa940b 0x1eac504c7fd0eb9 0x16c2506c3531417)) (q (w 0x28143a94a0f837e 0xf341e8862e940b 0x284e18583029423 0x278a50ac22b0c3d) (w 0x1c7c3a04a178892 0x286614283b28e83 0x286e4cb855d10e1 0x28761d7836710c9)))) (q (q (q (w 0x206a50fc0d90605 0x52510c1ab034e 0x1d32511c1f30582 0xabc3a1874d8fda) (w 0xda41d642af83ee 0x289e17286ce944b 0x28a601683f70431 0xb0a4f8c36513e1)) (q (w 0x97c3824a2b85b2 0x28243b44a2d84b6 0x250a518c34f145f 0x28ce49889330ae2) (w 0x1ba251ac63f0cfd 0x1ad43504a378a3e 0x28ee19a82089473 0x28f63f987f50f59))) (q (q (w 0x5251fc38906bd 0x1ec24a4c9491166 0x290e3b78a418f66 0xa5c1df4a458b5e) (w 0x1d5e38d8756948f 0x1daa524ca030b5d 0xec4525c7f30fea 0x293e3fe879c949b)) (q (w 0x1c743b14a518f56 0x29563fa875e94a7 0x294c3d14a578e76 0x253445b801494a7) (w 0x296652787f0916f 0x5252dca450761 0x5252ec8d112ca 0x52455c92b1156))))) (q (q (q (q (w 0x5245dc8bb12a2 0xfa2453c913114e 0xef252fc5810afa 0x29861c8870904ca) (w 0x147251dc33b1475 0x290c1d845158a2a 0x59400581628a3b 0x5963fe875282c7)) (q (w 0xec2531c9f50db1 0x5943b44a658ee2 0x29a638e875894cf 0x1c0a535c73f05ee) (w 0x1e52536c5df0bc2 0x139c39e8a6f8fca 0x29ce3fe879094e3 0x1d5c39e4a758fbe))) (q (q (w 0x23e4452801494ef 0x23f41898988914b 0x15dc1f44a79925e 0x29f653987aa94f7) (w 0x1cfa53fc7f50fe5 0x8ac104473f8e3a 0x1e464f387909503 0x240449983131355)) (q (w 0x1c743d885ae9507 0x270c4688a3a8e3b 0x1d3a542c37b06fe 0x1c4e3a382b10e26) (w 0x1d1e4c188b30411 0xd72459c77507a9 0x1c124c1c1f103e6 0x28ec543c5df0bc2)))) (q (q (q (w 0x234410449839306 0xcec4c188d19386 0x19744444983866a 0x1c643a54a899132) (w 0x1ad4373471983ee 0xee412c835c8e97 0x1ae45404a8b86f6 0x7bc37386e90bc2)) (q (w 0x2a362f0869e9503 0x2a3e1af805906b9 0x56c0ac8157116d 0x2a4e52a87549523) (w 0x18c254ac6b50d3d 0x1fd43cf4a978b96 0x14f254dc7931533 0x25bc52f4a9d893a))) (q (q (w 0x1b8a54fc485128e 0x192c3414aa18d6a 0x23a430488ec9547 0x2a9e14883bc954b) (w 0x196c4ad4aa98722 0x199c4444aab92aa 0x198c44b4aad912a 0xd9c43b4aaf9112)) (q (w 0xd9c4924ab186d2 0xdcc4794ab390e6 0x19ac4964ab590aa 0x180255cc8d7156f) (w 0x5255dc3cb07a2 0x261255ec8a311b6 0x524c2c9670cce 0x35a458c9471162)))))) (q (q (q (q (q (w 0x178434e4abf85ba 0x7bc10c4ac18bb6 0x2b0e11586848433 0x1a0c340841d0c39) (w 0xde4159835c958b 0x17742f086e4958f 0x3d415d83029593 0x106c20f86849597)) (q (w 0x273c33288ec959b 0x197c32c88ea939f 0x18cc2e849cf939e 0x23c2567c00f00b6) (w 0x2692568c8df0a02 0x2632569c8e30cca 0x2b5643389ad0ac2 0x2b5e12d82690c65))) (q (q (w 0xd1a3e1c7fd0f85 0xeca56cc1fd0406 0x1f943e94adb8506 0x1f3a56ec7610fa7) (w 0x8b414e47cf8ffa 0x1bdc52583ae95bf 0x2b8e3fa875495c3 0xa9c1ae4ae58fa2)) (q (w 0x1bdc38d87f695cf 0x177c32a471b8fc6 0xb64170835e95d3 0x2bb653f87e095d7) (w 0x1c2a577c769075d 0x43a18af18fda 0x1aac36c4af383ee 0x2bd628686d88d57)))) (q (q (q (w 0x1f4257bc6a91139 0x1f3c3ef47d18fea 0x2b9657282f495f3 0x35a57dc27d0d05) (w 0x2bdc44f4afd89ae 0x1c34385800095ef 0xbdc50286da8e17 0xc44189884a8e1b)) (q (w 0x28be5178352940b 0x23c257fc3a10771 0x235a580c927047e 0x1d92581c8d30626) (w 0x1aa437b471f8e3e 0x2bd618a8af48ecb 0x173e0fa85db0b9d 0x1bca582ca090fe1))) (q (q (w 0x16c31b4b078ad6 0x72441f4b0980b2 0x26ac1778a83062a 0x2c3618983b29617) (w 0x1c1a587c63f0c61 0x1c0a588c6a706ca 0xc4c4b04b138c7e 0x15cc53d4b159256)) (q (w 0x2c5e26a86ca94f7 0x2c661d78a6705e9 0x2c6e2aa86a70e0d 0x1c0a549ca93069d) (w 0xd4258ec70905d2 0x133c25b4b1f8552 0x2c8619483b8896f 0x19fa591c67d0ca5))))) (q (q (q (q (w 0x13643844b258c16 0x1dd43f6878c964f 0x1e263f687888f1b 0x1c1a594c6a912f5) (w 0xa0c4104b2b86fe 0x2cbe1428b2d91da 0x2502596c2871659 0x134c1f44b31862a)) (q (w 0x2cd603988d69667 0x187259bc0731259 0x187633f86830462 0xfa259cc2610731) (w 0x2b8c3cf4b3b8a4e 0x2cf626683e895c7 0x1b8c37482e50d99 0x2d0628286d8967f))) (q (q (w 0xa8e15281fd0545 0x186a152c2d90685 0x2d0e37186e7046a 0x8625a2c2310dd1) (w 0xc245a3c303044e 0x20dc41680149693 0xefc17083bc905b 0x7fc10182a11697)) (q (w 0x45788774969b 0xdf42c9477587aa 0x7e400a459386fe 0xeec116834683f3) (w 0x12141f44af1877a 0x1b8c2f08b3e969f 0x2d4e15e830896a3 0xd825aac2bd06c5)))) (q (q (q (w 0xd943844b5786f6 0x2d6e26a870296b3 0x2d7637f82e90745 0xfa22e6c5db0b99) (w 0xffa020c2010082 0x14742d64b5f882a 0x163c1f1859096c3 0x164623e85b08b1f)) (q (w 0xb8412182270411 0xd7c1b183030612 0x136434e4b63857a 0x186428d86e296cb) (w 0x1b8c11a86e696cf 0x234c037880a96d3 0x1c4e38981f696d7 0x2db622884590121))) (q (q (w 0x6345b7ca030b59 0x2dce071818c96e3 0xc0a5bac2bd0d49 0x1fd439d42b5856a) (w 0xcc190811896ef 0x14f457182f48067 0x1dd2190c49d0552 0x17fa571c429085a)) (q (w 0xd4a5bcc41d0826 0x295e09c8b7314ae 0x1b2a5bdc373075d 0xeba5bec2df0d32) (w 0x115c32a4a6394c6 0x56e0ad835e8cab 0x168447f849d11f9 0xa5c3404b7f8b3e))))))) (q (q (q (q (q (q (w 0x2e0e30486849703 0x2e162738a7d0b61 0x1e7a5c3c1d30775 0x14fc4f5879f96ee) (w 0x125c3ba4b77828e 0x148c1f44497893e 0x180c3424b898a52 0xecc36d827d1717)) (q (w 0x148459d4b8d863e 0x2d3e23f8b4e9677 0x2e3e215813b0a7d 0x1a1433f82650ca9) (w 0xb7c174835c8cab 0x280e50185b09723 0x29c25c9c1390319 0x2e565b980e30a06))) (q (q (w 0x2e5e3ff819b1051 0x16b25ccc55b0a7d 0x2e7629e8b9b94a2 0x10bc38b87670f15) (w 0xaf434f478b8002 0x1a1437e8656973f 0xb0c0fe822506c2 0x1b3a5d0c2df042e)) (q (w 0xbe410486e90c8e 0x1a9416f8ba10422 0x104c25a85f90d3a 0xffc5af83df082e) (w 0x187a5d0c5cb0c62 0x1adc1048ba38c86 0x1b9c5d14ba58d7e 0x132c15b82f90412)))) (q (q (q (w 0xfa45d2869d0d3e 0x19744764ba38456 0x85c5d1860b174f 0x228c2fb86010456) (w 0x2e8e2e588db11ce 0x235c5818197075d 0xd841be817f06ca 0x4ec46a885516c6)) (q (w 0x1dac3ce8b99028e 0x1fcc3f887f50ffa 0x23c4479855b0de6 0x1adc35d84dd09b2) (w 0x1a7447183e90d4e 0x16641fb84f910fa 0x2e8c5d085a109ea 0x16c31c88dd11c2))) (q (q (w 0x109c21a843300ae 0x239c45186370c62 0x1fce00585cb11b6 0x1a9412386bf0585) (w 0x228c2e587f30d3a 0x71c0ca4b638016 0x29a653487969743 0x1c44044ba385ea)) (q (w 0x2eae1af88d49753 0xbd25d6c66711d1 0x2ebe0c68a7794ee 0x16b25d8c66711b9) (w 0x6323cac79513f6 0x29c40c649fb9406 0x2ec44744a0381e2 0x2d525b1cb6314e3))))) (q (q (q (q (w 0x18342fc4bb1848e 0x82432b82111767 0x1a7412286bf0d76 0x239c45185cb0fe6) (w 0x1fce5b18a7107c6 0x27ea5b1c295077d 0xe4c1dd4bb581c6 0x2ee62e58a70976f)) (q (w 0x18dc511825f0491 0x236c3f98bb90d4a 0x8ac5d24bb99146 0x16741ff85f70c02) (w 0x18a434e843714e2 0x239c45187f31772 0x21523f9c3e311b6 0x15744798bb98712))) (q (q (w 0xcbc1834bbb8ab6 0xdf45c34bbd841e 0x1dfe3bf83d4977f 0x2e1a5e0c12d105d) (w 0x84c5d94bc38726 0x17e2109c2090cae 0x2e942fb8bb3805a 0x1afc35d821303fa)) (q (w 0x29c41f185cb0d3a 0x1fce47388a30fe6 0x2325d2c101105d 0x281c3a941238246) (w 0x1be23a9c2f50b5a 0x11bc2d74a079496 0x2f1651e86f29497 0x2f1e07381bd1709)))) (q (q (q (w 0x288a3cbc7b30f2d 0x2c1244bc9848e 0x1c443e4bcb8586 0x72c5e7c809179b) (w 0x28ec1df41cb83be 0x1ed43b88b7a9477 0x1d6e3b9875a97a3 0x1b5a5e9c48b179d)) (q (w 0xda446b4bd58616 0x2f660f083ba97af 0x1ec43d987f90df1 0x2f6e14b83b88f63) (w 0x8625eec3310dd1 0x2f7e18083030052 0x1fcc1f486410519 0x2f2a5f0c8e711b6))) (q (q (w 0x17e401682111792 0x82436786110bee 0x1a74352863705be 0x19143248be10b96) (w 0x228c3f983e9089a 0x21f23f9c8db11ce 0x3c40c64bc98356 0x2f860ef882e9797)) (q (w 0x65c0d583bd11ad 0x1df43d487d897c7 0x28ea358c3d50d62 0x235c404882f0536) (w 0x65c0d581a9034a 0x13923ecc8e71146 0xca41804a3b94de 0x17e411386e897cb)))))) (q (q (q (q (q (w 0x92431b4be78c22 0x1ae415b869e97d3 0x1de63bc83d497d7 0x2fb6476865d11b9) (w 0x17dc2fc802d07fd 0x18025f8c60317df 0xd7a50ac5f7142a 0x18243714bf385d2)) (q (w 0x2fa621b8be897eb 0xc1ff82170c01 0x82415b82b917d2 0x1a7c2e58bef0c1a) (w 0xfa425584a9099e 0x228c5f686430c82 0x172c3f988db11ce 0x1ad438147f394e2))) (q (q (w 0x2fde0df880897d3 0x186a5fccab511ad 0x2ff63748bfb8456 0x1a820e2c1c5179d) (w 0x14fa5e7c6b9056e 0x1df41ea4bff828e 0x1a9416f86ce8efb 0x27f436a4c018d3a)) (q (w 0x155435385ab1807 0x1a0a602c7090e0a 0x2ee446a4c078906 0x2f325dcc1470276) (w 0x9643414bcd8b42 0x1e363c683d49813 0x6a446b829b1011 0x1ecc3d14c0b8356)))) (q (q (q (w 0x279e4f3879c8f47 0xbd2606c39111ad 0x15cc3814c0f81e2 0x282e50583509823) (w 0x10da5e8cbd10b59 0x304e318862f00ba 0x235c581831f1749 0x30564fa83ae974b)) (q (w 0x1c0c4794c178db6 0x306e2aa855b1833 0x305a60ec3650771 0x305e46b8b03036e) (w 0x52c60fc37d06bd 0xd5c12d82489843 0x236c2cb84369847 0x2cb2612c3e300ba))) (q (q (w 0xec45b9860917c2 0x1ff43fa87690e76 0xda41aa875d0ebe 0xee446a88d7028e) (w 0x170c12c8243032e 0x184436e86df0412 0x166c46f8bef10fa 0x1c244798c010b32)) (q (w 0x10c4225844911c2 0x236c4738c2507d2 0x1a7416f82a70476 0x1a94317805d1846) (w 0x1fcc5388a970b96 0x180c36a43559146 0x23c446d8bef15a2 0x1a0c23785b08ebb))))) (q (q (q (q (w 0x1f9412c87af17c6 0x21f430687e30412 0x167c5f78ad10eba 0x236c47384370b3a) (w 0x228c02e8c2305be 0x238c1f186b717da 0x2a5c352869d0d4e 0x29c43f985cb0c5e)) (q (w 0x2c1437b475f86aa 0x235446b8369069e 0x82412c82430772 0x239c45186110dbe) (w 0xb7c15386a70476 0x2f9c15f82168fc7 0x2fbc01684f1002a 0x156c3f185f70bf2))) (q (q (w 0x1a7438488f31802 0x2a5c352805d1846 0x112c1aa88e31146 0x1d7c1f4843111c2) (w 0x172c31788e711b6 0x19fa1aaca710fe6 0x78c404475f8c12 0x1bdc55a807111ae)) (q (w 0x14f43ce87fd0fe2 0x1e7647988550276 0xc023f1c3110765 0x1b9a3f2c3030052) (w 0xf442e747fd865a 0x2be0578abe8b9f 0xb1a2e6c1f50b99 0x7bc10b42c783e6)))) (q (q (q (w 0x12d61e784b4842f 0x1b32365c5e10d95 0x7d42e846cd8bc2 0xffe1e583fe8ba3) (w 0x12e2162c1f30589 0x7c412444b9879e 0x92e0f8824a8493 0x12ea21bc3cd086d)) (q (w 0xf2c20044bb879e 0x1b262f086c88803 0x289a161c1f30585 0x178436748a38bc2) (w 0x194e2ef86528d9f 0x285a21cc3cd0871 0x177430d4a17879a 0x187e2ee861e8c37))) (q (q (w 0x28aa32bc5df0cad 0xe945964a2783e6 0x12de1e784b69457 0x2d7a55fc5e1162d) (w 0x17845be4b058796 0x28a60f78a28962f 0x10ba303c5d50c0d 0x1764359442f878a)) (q (w 0xac60f582b08d67 0x18f2156c1eb0559 0xf1c253463d8bae 0x12961e384a4894f) (w 0x17221fac3c307e9 0x177c59141ed83da 0x2c8e07e8bbc8b93 0xaba4c1ca851305)))))))) (q (q (q (q (q (q (q (w 0xf143c542af83d6 0x2a160fa8ace8f17 0x125a567c3c515c5 0x140c5e34497878e) (w 0x84e003821295c7 0x238ac7150001 0x1c3c00047178e2e 0x638880008e1f)) (q (w 0x7da388c74303ed 0x1d240fb47438e8a 0x1d163bb83d483ef 0x10421eac77b07a9) (w 0x1e1420847498f0e 0x1cce3fa87328823 0x1caa3a4c7cd0e91 0x1ecc39a472b8f66))) (q (q (w 0x1cb63b9872c8e6b 0x1eda39bc7730e6d 0x1fb43c047738fda 0x1d0e3f787428eef) (w 0x1efa3a2c7ef0e89 0x1f74387477b8fba 0x1de63ee87788e1f 0x2390c7cb0e41)) (q (w 0x1f2c1ea40018f96 0x1c563d4871487ab 0x1c5a3bec7a90ef9 0x7bc00a47178ece) (w 0x7ee0fd801483df 0x520fac1f50029 0x7cc00a41f183e2 0x1d9e43d801483e7)))) (q (q (q (w 0x523c0c8bf0029 0x231400a47859192 0x1ea642980148f0f 0x523d9c8cd0029) (w 0x201c00a47b79182 0x1e0038208802b 0x822006c00d0411 0x22b410440118022)) (q (w 0x174c1e481ec8413 0xf261e885cc83db 0x2c5a2e6c5db0ba1 0xf440fa45d1899e) (w 0x8264a9820883eb 0x1d9a2e4c4530b91 0x25543c04767910e 0x1e164af87848f03))) (q (q (w 0x1ea23c3c95b0f0d 0x25843d947a990be 0x1ede4ab87b68f67 0x2a1200ac8130029) (w 0x66452b47bf80b2 0x1f360d28b948f97 0x12d2109c5df0425 0x1f7605e81f307fa)) (q (w 0xb94384825b0021 0x85c18186df1146 0xffc34f86010456 0x12d400280b7017a) (w 0x2fbc21b83e30896 0x18bc02e85990b2e 0xd5453885cb152e 0x1fb647388db0fe6))))) (q (q (q (q (w 0x7ca3f7c2fb144d 0xeba3fac00d000e 0x115c341480786ce 0x214e1dd88d69027) (w 0x58243dc0590495 0x1d42456c35f00b2 0x29d427248bf8e2a 0x4ec5e548c18db2)) (q (w 0x23262668b64918b 0x233634f84cf0d49 0x2ba252bc66311d5 0x2a1633f868504ca) (w 0x2c5e475866311b9 0x1adc5fa47ed8fda 0x2d7e50383b0965b 0x12d25b2c5c517e1))) (q (q (w 0x99456f4b7d816e 0x2ef60ec8ba8972b 0xc1a5e3c0bd0969 0x9f41d84be1842a) (w 0xecc4fa86da97e3 0x19fc13e86031847 0x1c55e4c258d06 0xa44613c00d0022)) (q (w 0xeec1de833b066a 0x12543504c2991ce 0x17fa616c2a71857 0x192c4e74c2f8416) (w 0x30ce2408ba89863 0x20bc42a813b16e5 0x30d60cb81e103b6 0x40e15f81030605)))) (q (q (q (w 0x30de37285f10601 0x284a32ac6090ca9 0x9f45af4a13854e 0x182433f86850c72) (w 0x18ee31d88ec96bf 0x28ee39e85051475 0x307261cc37f0e11 0x30944e74c1d8616)) (q (w 0xda40aa88d49877 0x30f65bd83af10aa 0x2cb261fc6a70d39 0x128c5674b2d8a42) (w 0x1bca251c53d0a7e 0x296429e4c418c72 0x311654d84e49887 0x127428280e30a7a))) (q (q (w 0x1f543d1853c988f 0x171431c8c129893 0x1f4c3f8868d0de6 0x312e29e87a1149e) (w 0x295a460c0e71181 0x21f424e813b1896 0x16642cd88df11ba 0x23cc2aa88f10d52)) (q (w 0x23842bf88550afa 0x236c47383e90ade 0x29c22b7c7ed11de 0x13642698bed17ea) (w 0x15bc46d88e707d2 0xcdc19e8c268adf 0x1e7c29e4a7191ce 0x20bc09d8b731897)))))) (q (q (q (q (q (w 0x65c0e781e110fa 0x4fc62186f6989b 0x11ac29f4c4386d6 0xdcc52686f6989f) (w 0x195a526c6a90ac2 0x2f02628c63704be 0x235c1858ba5063e 0x28ee0718a3a974b)) (q (w 0x73c43e849d186a 0x13925e0c1e1105e 0xc544604c3581ce 0x1c6e38d86d89183) (w 0x170c46e859b17a5 0x1b525e9cbed0ade 0x23ca5b2c68d16ca 0x23ac5b286a91626))) (q (q (w 0x1f7c333866311d2 0x13943c98a730fa2 0x166c46e887d01c6 0x237c24e84fd11b6) (w 0x295a5b2c7ed11de 0x2d944174c538c7e 0x2f4c288852309aa 0x15bc46d88e707d2)) (q (w 0x304a288cbed11e2 0x72c41745238c7e 0x38c2724b658a0a 0x166c539887d18ab) (w 0xc7c35486d90fbe 0xebc58886d898af 0x1e6453987710fbe 0x38c2cd887c98b3)))) (q (q (q (w 0x315c4798c5909ca 0x2d940e5882f063e 0x65c24e8bc111ae 0x1df43e341cb91ba) (w 0x237a3e3c2550c7a 0x23bc2b781cb0b32 0x1ef430341cb8fda 0x14423a1c74316cb)) (q (w 0x2dca0e5c8f10396 0x1da45c645118342 0x2f0639e873913e6 0x72e0e5859711c1) (w 0x310a0e2c1d90389 0x98415041d98ac2 0xef2621c3bf0776 0x2f4a62bc29106f6))) (q (q (w 0x239c1f481cb0a42 0xb846134bd391b6 0x1b9c38187070c8e 0x316647386c116d2) (w 0x76c42a85611899 0x15845af8bac989b 0x316e4798855156a 0x316a5cacb950cfd)) (q (w 0x2fb462688d7177a 0x16f446f887d093a 0x316447985990b36 0xfa40e585210ade) (w 0x2f4c0cb88db11ce 0x23743f688ef11c2 0x6320e5c8dd14ae 0x165c0e5456f826a))))) (q (q (q (q (w 0x2f4e36087028397 0x18ea626c6430d01 0x18bc46b88eb1852 0x1bdc2e28365156a) (w 0x1f4c3f8868d0de6 0x14f441787a1149e 0x23cc09d86a9188e 0x112c2c18a5f10aa)) (q (w 0x239c46d855508ae 0x1fb4477849d0396 0x4ec2b0853c8c77 0x1a9c3548c18956b) (w 0x18ec61985c29833 0x16642cd88df10fa 0x18ee47888dd0396 0x1e72619c2e90e11))) (q (q (w 0x215437686a90ac2 0x316617486ca8f3b 0x23ac32587091626 0x23cc32e866311da) (w 0x21f424e8bbd0f3a 0x16dc2cc859b11be 0x23c446e81cb07c6 0x238431d87ed11de)) (q (w 0x2ef6153835e8c77 0x19fa62dc7d30f41 0x1e844f986d50c06 0x1ee42af877c98bb) (w 0x119c1f681ed0a76 0x29cc3e784e30d1a 0x180c2f186d50fbe 0x190462e867f0c3a)))) (q (q (q (w 0x1274354843b0c42 0x16e446f8bed14ae 0x236447288e70b32 0x23bc27e88dd0396) (w 0x14ea2afc8f10fda 0x19146184c5f98ba 0x31643844c318396 0xf8c6188c598e06)) (q (w 0x23cc0e585810fda 0x157e31d88e10abe 0x18ba31dc5a110f9 0x2fdc1d84c318896) (w 0x1a0433f827d0906 0xe5c124863097ef 0x1c2442a86951776 0x1a562aa855d1836))) (q (q (w 0x2eee213844918bd 0x2eea62fc5cb1759 0x304c31784330d2a 0x1fcc1aa849518be) (w 0x237447888db162e 0x304a34ac8ef11c2 0x1fcc62f8b131862 0x1a54353866311d6)) (q (w 0x23bc47988dd11b6 0x20245208a0e8d2b 0x19fc5fb84830ede 0x2c5e4738c26941f) (w 0x183433f846f141d 0xe4c1cb88d7162e 0x306c38486bd06ca 0x157442a85550c96))))))) (q (q (q (q (q (q (w 0x2fde0db8b609777 0x14ea252c78d0949 0x1a545f64c278856 0x183435e8b168d2b) (w 0x90c30e867f1626 0x18bc31884490896 0x1fcc47388db1826 0x19fc14c848e98c3)) (q (w 0x23a4631c60d0d02 0xf8c1cb8b170cce 0x316438488550d8e 0x1a242aa855d1836) (w 0x319647188dd18a6 0x1eb427184630b55 0x319e3d08a9914de 0x119c2d58a7d09c5))) (q (q (w 0x319e633853b08be 0x237c24e8bed18ca 0x2c5a632c8dd11c6 0x1b1c1f1839718c6) (w 0x2c4c62c870918c7 0x198c47488eb0c7e 0x215432e88ed0cce 0x237447185550aba)) (q (w 0x88c3034c698d12 0x1b6c1738ba498d7 0xa4c3018705162e 0x202435382990536) (w 0x11e462e86830cfe 0x27cc3d685ab08de 0x197447687a11532 0x1c145dc863a98db)))) (q (q (q (w 0x2e0458b4c6f8d4e 0x1b1c1308ba518e3 0x2c4c62c870909ba 0x31ce31f868111e2) (w 0x123c26d829b1749 0x19fc639845107d2 0x1b5436c86030d02 0x18fc47888e711b6)) (q (w 0x1a243d789f318de 0x302c31d4c6f8c7e 0x16ac2d6846f0d06 0x31cc6378c4e98e7) (w 0x198c475863f18da 0x3194634865d11da 0x23c447988dd11c6 0x31a624e8c6698cb))) (q (q (w 0x23844718c650d29 0x2e941d788d68d2b 0x1c2426e83650726 0x15544788c1b18b2) (w 0x1b5a60dc55d10aa 0x2e944f9821b0c0e 0xe4c1cb876d162e 0x1c2460d84dd0d8e)) (q (w 0x18fc5898c591832 0x197433188ed11d6 0x1d1442a87bd0cce 0x15542ac85a70aba) (w 0x142c56888d911ca 0x169e47886890a0e 0x30662c3858907d1 0x235c1c98c1b8e12))))) (q (q (q (q (w 0x236c0cf81ab10aa 0xbac3824c6591ce 0xec41d98365174a 0xa6c1498b1711ae) (w 0x1a0c404827d0532 0x2e962d7846f08f2 0xe341df833b162d 0x18fc632863a98db)) (q (w 0x2ee460d885498df 0x2ee647388db0276 0x198c475863f189e 0x1eac527865d11da) (w 0x2ee431d4c4f8c76 0x1da422f8a4f0a7e 0x31bc6278ba50b5e 0x198c47688eb0c7e))) (q (q (w 0x238446e85a70cba 0x14ea2d3c8f115a2 0x172c24a862f084e 0x9843844ba586aa) (w 0x112c12486831773 0x18c431784330892 0x172c3f98c1318c2 0x198c47488ed11d6)) (q (w 0x237446d86670cba 0x169c637c8ef18c3 0x169e47988e30d2a 0x2d6a34acc5311e5) (w 0x4041824b5b89a6 0xb8416d838d182e 0x4fc5d5430586ca 0x117c62e853f026a)))) (q (q (q (w 0x1c1460286a705be 0x14ba602c67f0c06 0x183458b8c05060a 0x19fc2f882590c06) (w 0x215431786330d06 0x14dc2c4844b08a2 0x23ac5ad83e918b2 0x1a54333866311d2)) (q (w 0x238c47388db0d12 0xc1627e88f311e2 0xa6434ac293162d 0x23741828c6e980b) (w 0x23842d38bed11e6 0x305e5ad8c58860b 0x1554637868918a6 0x23742d38bed060a))) (q (q (w 0x6f41d7430591e6 0x1bca5f6c31f0b4f 0x180c5ea4c5394fe 0x302c46b86810782) (w 0x95431e43c18356 0x128a31ec6f30dee 0x182c2fb44a3803a 0xb7c1af4bd587ee)) (q (w 0x12245e6880898df 0xc14639c60b0cfe 0x18fc56885390b4a 0x80c3654c7591e6) (w 0x5e40e98705053a 0x17fc2c6808b044a 0x182c62c86810cfe 0x313c1ee83df07ee)))))) (q (q (q (q (q (w 0x169463a81970b5e 0x23a456886890a72 0x23c4286882f0cce 0x198c47588f30c7e) (w 0x31d632e88ed08ca 0x168463bc7d910f9 0x31ee475864318f3 0xf0446b838f10a9)) (q (w 0x31e431d81ab033e 0x1aa463d87f713e6 0x18ee2e2868e8783 0x30a446b85a11791) (w 0x1aa41e086f706ca 0x51c25189ea8783 0x2f262358b988947 0x304c3dc843b0ef9))) (q (q (w 0xa9c34785c503da 0x23545e4813506be 0xd942d0887d0946 0x29fc37986f70c72) (w 0x1eb43a08a4f0f9e 0xf042d787b50f56 0x228446c88e511b6 0x199c33188eb0a72)) (q (w 0x7245fc43c18d52 0x7445d444a38382 0x21f45e4813b10aa 0x293c53f86f70946) (w 0x65c2d787ab0f5a 0x1bb435484650782 0x142c32e88ed18ea 0x14344178ad10a0e)))) (q (q (q (w 0xa6c1de43c191e2 0x21545d4c3930947 0x6ec0d888d71012 0x23a25e4c197037a) (w 0x18fc627866718e6 0x23b433188eb11e6 0x182c1824bf98cba 0x16b423781970cfe)) (q (w 0x2fe431f85a50b56 0x1974476853911e6 0x198c475866711d2 0xc161e08c6911be) (w 0x126c111874516c9 0x27cc29d86d50db2 0x1fde3f887f7149e 0x31743bc849b0a75))) (q (q (w 0x1bcc31e86390f8a 0x117c23984710fee 0x1aa4331866708de 0x181c1e9863c88bf) (w 0xb4438c87c10f92 0x1b5436c82550446 0x29fc4f986f30dee 0x126e2d587ad0f5e)) (q (w 0x239418286a908be 0x23b447888a111b2 0xf0433186670cba 0x1c241ef8c62860b) (w 0x23ac31f8c590e06 0x2154333866311d2 0x15542ad855d11e6 0x1a2432e88ed060a))))) (q (q (q (q (w 0x172c5ea43058b4a 0x1fcc22fcbad0783 0x1f2633188eb11de 0x1fde20b84130cfd) (w 0x199c63083c111d1 0x23ac5d3853911e6 0xc144778ad10cc6 0x1a0c20e868096cb)) (q (w 0x228c175812e97ab 0x2c5c01382b90d3e 0x96430686010492 0x1a0c33f83fd01fe) (w 0xf8c22484b1157a 0x18bc60983550866 0x23a454b85cb0782 0x1f245b286ed0cce))) (q (q (w 0x14e446d866311d6 0xc144778ad109fa 0x2e9c478850d105e 0x2fe61d988d696cb) (w 0x23a627c29b0d09 0x65c3008809004e 0x16ac2d683fd08f2 0x113c22487ad157a)) (q (w 0x2e943178a990866 0xfa433388e90b96 0x236c1aa84a90962 0x23bc5b287c911ce) (w 0x117c32e88ed060a 0xc1432e88ed11de 0x172c600445f94ae 0x1fcc1ef8bad0f93)))) (q (q (q (w 0xc1447788e70c7e 0x319c24a865d11da 0x295c5b2845f11be 0xf7462f8c12974b) (w 0x23bc29c88db06aa 0x2e9452b8c67092a 0x2d94182845f11be 0x2e962e5862e88bf)) (q (w 0x317635d84a90d39 0x198c47585cb0a45 0x14e446d88e91776 0x2d9432e88ed11de) (w 0x117c2ad88f3060a 0x1af434f43058cce 0x1dfc03b871688bf 0x20bc071887c8a47))) (q (q (w 0x2d961dd8b870386 0x19fc3408c05091d 0x180c62c83df07c6 0x1c0c35382e90daa) (w 0x7da5ddc8f10e12 0xecc1648371063a 0xa6446b8b170762 0x2284472827d0536)) (q (w 0x139c05384a68593 0x31b461440a789c6 0x6d446b88090536 0x2f244178197036e) (w 0x30162cf887c86e3 0x182c4fc418b8316 0xe9c4294c298fe6 0x214e2268438874f))))))))) (q (q (q (q (q (q (q (q (w 0x27e20c5c18b09cd 0x2c5c1f4860d0fee 0x96c17486bb0862 0x1c243818a97174a) (w 0x317e47388db0c7e 0x21f43ec84650b61 0x138c53787af0b3e 0xf7c1f58c01092a)) (q (w 0x239c3f986431852 0x317c2e58ad111be 0x29a630c66311d6 0x29e23184730f1a) (w 0x236c1f484ab06a9 0xfec55e478d91ce 0x182c60089f90966 0x174218878d07be))) (q (q (w 0x317c6308a97174a 0x23ac2aa88e70b96 0xa4c1644c618cc6 0x11e42d486831012) (w 0x30341b842c988de 0x15b416485b1036e 0x23943bc877d0f4e 0x1a02164c8f311b2)) (q (w 0x1d2458b860304c2 0x4ac09680310466 0x20bc1f684e701b2 0x11cc2d881971792) (w 0x16c46328c048063 0x290401882c90882 0x1f9c3f4877114e6 0x13741ef87eb0fbe)))) (q (q (q (w 0x31645dd82e909aa 0x23cc31f87090e06 0x237c2aa85a511e2 0x1b62018c8e115a2) (w 0xab2164c6d518d6 0x235c1b483b305e2 0xdc6166827d0536 0xbc45b28bd70559)) (q (w 0xb3616683650616 0xd941b48c3d1755 0x235c0eb83bc8adb 0xd9415382cd0ada) (w 0x138c27384a106e2 0x118c23c85a91012 0x31da166c56b10aa 0x1d262d8856d8b3e))) (q (q (w 0x290434786f5059a 0x1dc453987cf14fe 0x1fac3ef87e10fd2 0x1ee43a881ed0592) (w 0x23943a2877d0f7a 0x1aa42b3866d11b2 0x198c47586430c72 0x1e9e3148552859b)) (q (w 0xda446a875d02aa 0xd941858b6511ae 0x29fc4f986f50db2 0x237c47887ad0f5e) (w 0x2b443a4863915a2 0x138c27384950c86 0xe9a3a4cad111be 0x1b641b281970616))))) (q (q (q (q (w 0x1ebc3ef86f50b62 0x1e4c5378a7314fe 0x100c23983ed0e92 0x237c2aa8639059a) (w 0x23c447786a915a2 0x3184018856b10aa 0x23a433188eb11c2 0x1a3a166c3050cce)) (q (w 0x1dc43e783b106e2 0x7b446b87eb0fbe 0x1ee43a8829b0daa 0x2024301827d0942) (w 0x1a0c27184e70efa 0x11cc23c85a90cfe 0x2364472846f08c6 0xdc635485670cc6))) (q (q (w 0x167c12c8be310f9 0x11b40c543a78c66 0xb243f48a410b62 0x236447287450f7a) (w 0x18ea2d4c6a90cda 0x2c0c181875d054e 0x36446f836516ca 0x1aa456886d90616)) (q (w 0xe2c58b463b91e2 0x235c5c0829116ca 0x1a0413e863b0762 0x1b5436c86030616) (w 0x1ebc3b887cf13e6 0x237c2d887b50f56 0x18ee47886a915a2 0x18cc2b6825b074d)))) (q (q (q (w 0x139c0c5863a874f 0xdc42d4840307da 0x23bc2b38ad111be 0xc42b5885511e2) (w 0x198c47588e118c2 0xb34182866711d2 0x1d143de82c88317 0x16c46058c0486e3)) (q (w 0x180c33f868108de 0x29cc3d787df0daa 0x1aa4166818b14de 0x23c463088ef0062) (w 0x23ac33388e915a2 0xc618288e10cc6 0x23cc31f8c5f18b1 0x23ac01884bd0ac6))) (q (q (w 0x238433388e90cc6 0x234a018c555060a 0x1a4415382f10606 0x2e9a0c5c30b01b2) (w 0xf041aa40318062 0x10c431742cd895e 0x167447042f18c82 0xc601883050b53)) (q (w 0x75c31dc29b077d 0x1f8453f863c8e8b 0x1aa43bc83710f8a 0xb243bd87c48e93) (w 0x29cc53f87df0c7a 0x1d2424c84e30f26 0x199c231847308e2 0x1aa424d86a90cc6)))))) (q (q (q (q (q (w 0x1a5224cc6630cce 0x28d434188090c1a 0x29042d5846f08f2 0x2eec62c86c70fd2) (w 0x1264479863f1626 0x199c33188e911d6 0x23c445088d911ca 0x237c34488ed0b4a)) (q (w 0x31c224dc0310cba 0x9845b088d7071a 0x139231ec27d06ca 0x1ac38b418b8316) (w 0x1f040c584a100da 0x1c1435386d90592 0x29cc3e789f30c7a 0x20243d587af036a))) (q (q (w 0x28d423784890b56 0x100c3058bd510aa 0x23cc31f8a7b0af6 0x198c24c88e911d6) (w 0x239447388db0cce 0x238447888a111b2 0x197447688df060a 0x29a035c49b0062)) (q (w 0x11cc333837114ea 0x1c643e0406d88e2 0xb2412a82d10446 0x1bcc37b86d50db2) (w 0x1e4c5398a7f0fbe 0x12f43e4849509c6 0x11cc231866700da 0x15b43218ba480db)))) (q (q (q (w 0x23ac18288e10a9a 0x16b433388e90cc6 0x1a740538a6f0f5e 0x11c403686a70d5a) (w 0x228446c88e511ce 0x23cc2e588df11e2 0x23b433188eb18be 0x1ac47780310cba)) (q (w 0xc14470866711d2 0x88c201874280db 0x1b643ae825505a2 0x239437986f70daa) (w 0x29e47488f11142 0x182c5d284310f19 0x30fa0c5c9f91852 0x27cc27180a7092a))) (q (q (w 0x1eb43d78a7314fe 0x1b447985ab0f56 0xfac2e588df18be 0x23a433188eb0316) (w 0x23b403588ef0cce 0xc1447080310cba 0x154047880880db 0x16b455e8479032e)) (q (w 0x106420983fb0b56 0x18dc53787f30f5e 0x12cc2a484e3174a 0x1561f585cb092a) (w 0x1f241aa863f0fed 0x62c03688c900aa 0x198c47488eb0b96 0x23b446f88e70cce))))) (q (q (q (q (w 0x1ac47780310cba 0xc142d4830511c2 0x15651e85ac8063 0xebc035ca430b59) (w 0x1f241ef835480db 0x167456840a791ce 0xc6018830511c2 0x17e20c5c03d0471)) (q (w 0xd82164c601082e 0xd9c5fb42d186fe 0xdc6237867e860b 0x304a20cc4730a45) (w 0x118e2e58ba50896 0x28d2238ca490319 0xd8224cc41b083e 0x23a224dc24702a2))) (q (q (w 0xb9418144a18bee 0x2f400882170d3e 0x8940168643016e 0x27e460984b50d0a) (w 0x172c053860b0592 0xf7c1ee88e711b6 0x12f62cb855e814f 0x1a3433385c50941)) (q (w 0x38c27287930fa2 0x14a420a841f105e 0x7143ce44a189fa 0x127401888e311e2) (w 0x3bc56741c591be 0x138c27484ff014a 0x1f3c29d869108ce 0x1bcc3f88a73149e)))) (q (q (q (w 0x23a4305867f0c72 0x7142e185550cce 0x12f420184850942 0x165c43e88e1093a) (w 0x239447786a90b36 0x237c47988f11142 0x2a120e2c03111c6 0x165c5d6860b014e)) (q (w 0x7143f683dd090a 0x195a053c03111c6 0x29c5d341c58486 0x18dc0e2862e814f) (w 0x100e1218360838b 0x166405344a186f6 0x2a12053c03111c6 0x173a27fc3dd0c16))) (q (q (w 0x18fc51a8c130c16 0x236c2428a570a47 0x165c05384bd07ba 0x12f65d3803111c6) (w 0x28d2294c2bd0601 0x198c47488eb0c16 0x1fb4242855f8cce 0x29c01888e3097a)) (q (w 0x2ac06b4031974e 0x23b2053c1310266 0x1b9225ec65d0abe 0xebc37b830b0d4e) (w 0x1ed43d6877114fe 0x18245af846f0b5e 0x15b660288e08abf 0x11dc47686131469))))))) (q (q (q (q (q (q (w 0xcb41dc45a988de 0x1d0e3d885ae8c7b 0x17e42fb802d042d 0xc1c16c82c68e93) (w 0x13f437347518612 0x1de618583b28ebb 0x19fc1168695091d 0x184c1f446958d02)) (q (w 0x146c28983e88ef7 0x17fc1f587cc8efb 0xd041138135105e 0x190c3148b170aa6) (w 0xf8c2678bef0d2a 0x2cfc37486c507be 0x239c46d860917ea 0x23523c6c8df11c6))) (q (q (w 0x29c446984a10552 0x1e345d3479d865a 0x23842ce80310ada 0x17dc20a8bee8f1b) (w 0x235c3b887788f63 0x135414d87b50dca 0x106c50b848f0b62 0x19fc13e8c0b08de)) (q (w 0x239c21886290d02 0x18a627e88e30062 0x1de6296852507d1 0x20bc09a81a51769) (w 0x13f426585250aa6 0xc0c16f86cc8f73 0x20bc46983330dca 0x1ef606c80e301e2)))) (q (q (q (w 0x27ec3ec8643074d 0x1b921d3c553026a 0x280435388d70f3a 0x1f443d7868d0d26) (w 0x153c272879314de 0x1ee43de83a7092a 0x13f4477859d11be 0x171431484650c12)) (q (w 0x238c46d86090f62 0x1e345d3859d0062 0xe9e5d6856d11c2 0x18245fa84d9167d) (w 0xc2c5388bf88c53 0x1a9c56686e504fa 0x115c32186f307d2 0x155447388db0c72))) (q (q (w 0x11444f1478d89a6 0x302c3c6479d89a6 0x29fc3ce867f0d0a 0x16ac3da87ad0ee2) (w 0x1824232862909fa 0x155447988e711b6 0x184c59f478d8062 0x1e345d647b987be)) (q (w 0x1ef6320867e8f1b 0xe9c471878d174d 0x8b458b43a78ada 0x1b0c37482610f1b) (w 0x2c4c30487090d02 0xc45d387c18c7e 0x1ed453288d68f8b 0x11bc58b85b11702))))) (q (q (q (q (w 0x31941b2827d04c2 0x1c24340867f0d86 0x18fc58986090932 0x1f145d387cd89fa) (w 0x15b44718bad0062 0xa4446b47c5874e 0x9f411683b3162e 0x2e9c3ecc30b17aa)) (q (w 0x1b8c37486c30df6 0x236c4738a7b0c1e 0x1e7425e47e18062 0x2eb23f3c8e711b6) (w 0x1ed43b887e70fc2 0x16a442a819f0b5e 0x1f142aa8a7b0af6 0xc447388db074e))) (q (q (w 0xe9e2b688e311c2 0xec22b6c369075d 0xc9c37245a986d2 0xe9c52b47c58d86) (w 0x191c1c38708874f 0x1b0c1c187068fc3 0xd8405c82c48fcf 0x2e12450c35d0fef)) (q (w 0x2cfa472c1a501c6 0xe9a478c3df083a 0x2c5a1d3c8e10b2e 0x1b1434a83410c86) (w 0x2fd43dc8b3f0dd2 0x197447488ed0c12 0x2cfa4f1c8e70cce 0x23a447683e30c12)))) (q (q (q (w 0x239c333865d13c6 0x140c417803113c7 0xe9c479855b18d2 0x1a5250bc8e311de) (w 0x1a9c36283e31882 0x18245fa8b3f0dd2 0xc22524c8f311ce 0x11bc5c14acf8576)) (q (w 0x290458b85af045a 0xf8c34a87f90c86 0x2cfc37486c51492 0x18245fa87b9034a) (w 0x278c47488ed105e 0x238c47386670cba 0x133c2f984fa8ff3 0x40437486e7060e))) (q (q (w 0xc9c37344cf8666 0x29261c2840293c7 0x2c0e1c082b306bd 0x237c2d087f910f9) (w 0x23cc2ad8031142e 0x1c223fcc8e3074e 0x1f6250bc647072e 0x235c0df85af1486)) (q (w 0x2c5c24482911012 0x8b423784510d2a 0x19fc2aa86e90d86 0x1f043048bf50d02) (w 0x2e9c01888e30c7e 0x18445ee46958ff2 0x1f6611686e88f83 0x1fe631f86150d02)))))) (q (q (q (q (q (w 0x2eb25afc6031469 0x18245d646958d2a 0x1ee40e583e3167e 0x2cfe018869511ce) (w 0x72e1ef83e30395 0x2a9259fcb3f174d 0xc4552c6670cba 0x2eae5a78a3496cb)) (q (w 0x72c59f8b65174e 0x1a5646d88e70d2a 0x295a38ec46f0e39 0x2f3446f46958d2a) (w 0xe9c2ad88ef18d2 0x120c404869509fa 0x198c47586410cfe 0x1df432e88ed0c12))) (q (q (w 0x31a446f88db11ce 0x23bc1d3855b09fa 0x2d8259fc6950062 0x1e743e64bb586d2) (w 0x236c32e88ed146a 0x2d9434a803111ce 0x23b23e6cb3f11e6 0x2eee2378477146a)) (q (w 0x235a5e4c02b1609 0xd941c983e9141e 0x126431f870916b6 0x155427e88e711b6) (w 0x31a45d3855d10aa 0x2eec43e85a111be 0x13f447783a70f9a 0x2d9459f88f30d2a)))) (q (q (q (w 0x1ec427885f6874f 0x236c5b283a70b9a 0xe9e5d688e30d2a 0x2e9c3decb4f0f79) (w 0x236c4738b3b0396 0x2d9434a8031074e 0x13b41aa43a794ae 0x27e42e584150f62)) (q (w 0x1ae44f1435591b6 0xaf4121835c8d2b 0xd941b488d50f9b 0x2c5c41781bd15c2) (w 0xcb4198833311ae 0x2f9c3a448d58616 0x2af4122863691df 0x2c5c35284b30a9a))) (q (q (w 0x916374869505f2 0x16c2259c3690abd 0x9a438349e39486 0x2cfe070818c941f) (w 0xd7a5d3c0fd17c1 0xd545d64bbb857a 0xd565b28a57074e 0x295e35c82b90d41)) (q (w 0x23525d6c4510d05 0x1ba447786a70d72 0x23b447585cb17ea 0x199c32e866311d2) (w 0xc41d3855b16ca 0x2356479835511c6 0x17e43a483fb0489 0x172c1668bef17ce))))) (q (q (q (q (w 0x23a447688eb13f2 0x199c32e8663154a 0xd5446a88e111b6 0x1e32122c031074e) (w 0xb3633f86850c86 0x2fa438283890b19 0x2a9437143fb8d6a 0xe9c1aa878d8d6a)) (q (w 0x1c12122c031048a 0x2f1c34f43558c9a 0xdec1dc48d58d3a 0x1ae41668a8491d3) (w 0x2d3c30986e30dd2 0x239c46d865d11da 0x1fb429383dd0396 0x72e0188245074e))) (q (q (w 0xe9c3f685270f19 0xc60e582450062 0xfa20e5c2310c35 0xf4c1fa42458c82) (w 0x28c38b878b0f06 0x14ec29e802300a2 0x922011c4e509c6 0x18e462940a384be)) (q (w 0x1e2421742cd8f5a 0x182410c43a79166 0x1b041f443d38c2a 0x1e0e3238704885f) (w 0x190c3c4c2930d05 0x1fb62818c348f1b 0x239e53d8bd307d1 0x8a475c2df17e5)))) (q (q (q (w 0x19cc1d94023893a 0x27f42d646738db6 0x27f61ef858c91db 0xa26144828b0e31) (w 0xeea145c68b05e9 0x1adc34e4aa5865a 0x12645ad83e896cb 0x27b43da4bc78c7e)) (q (w 0x2f36116868493db 0xef25e9c2db0585 0x2f5e148868304d2 0x2e025eec1c30779) (w 0x112c59e4be18c1a 0x29cc5278022967b 0xab2011c5ad0f56 0x14042d842ad8e9e))) (q (q (w 0xda41548b1897c7 0x2fce11285fe9633 0x1ba25fbcc030b61 0x194a5fcc6110682) (w 0x12742724c0387c6 0x138e24e84e2980b 0x2372605c6a914c5 0x1b0c37340318062)) (q (w 0x304e3618706981b 0x30a6381879d0dc5 0x1c1261ac6bd0e0d 0x39c1904c3d8d7a) (w 0x310619e86e8987f 0x192c38186dd0cfd 0x317e132870498a7 0x1b94630c4d50d99)))))))) (q (q (q (q (q (q (q (w 0x319609f853c98c7 0x7ba50ac5cb1429 0xd82633c029016e 0x198c47d4c6b848e) (w 0x19ac47d4907920e 0x2ed62ad8bb498db 0x2d82638c56b17a1 0x2432639c3730ad6)) (q (w 0x172c31b4c75863e 0x31e61b586f898ef 0x31e3858725018d 0x1b263dc07f11f5) (w 0x1c5a63ec50d063e 0xeba63fc1410286 0x1bda640c31906de 0xb4e1b783af05a6))) (q (q (w 0x16a61b48a2f0b51 0x160e2c1857f07d1 0x2a8a182c55d0609 0xa040fb4aa38906) (w 0x1c44054c8384fe 0x241433388fa990b 0x4400688a4920b 0x5541b048a59206)) (q (w 0x23ec33588d2990f 0x229600388a49913 0x1a72645c4670a81 0x23ea646c4d50996) (w 0x31a2647c9090cba 0x172c6464c698ab6 0x324e16d87069923 0x1d9264ac55b0b55)))) (q (q (q (w 0x1ef459d4c9794fe 0x15542d64c998a42 0x2df62658b7c9937 0x29462d68a510a75) (w 0x10da64ec2b906b9 0x327e31b8631089a 0x14ce29983df0a69 0xefa29ac9031149)) (q (w 0x240e14a88a58676 0xe2c650c3350775 0x32961c583ba9947 0x31465d285cb18a1) (w 0x1a7a653c41f07d1 0xefa654c2b90d72 0x2e41ae4cab839a 0x9843414cad86c2))) (q (q (w 0x32c60da884e995f 0x1c32659c2df0589 0x17dc30086030416 0x32de224848e996b) (w 0x7ca517ca2f0761 0xb7c1614cb9816a 0x85a65dc6a50d3a 0x32f62fb86010456)) (q (w 0x18ba65fc2990129 0x2182051c6370146 0x115c2c64cc18af6 0x331638387051987) (w 0x26fa663c2a90d21 0xaa41794cc99592 0x1f8e14287e29997 0x33363b4816505e5))))) (q (q (q (q (w 0x734667c0731035 0x1c3c391805e99a3 0x1c8e134865680bf 0x2bfa669c6090bf1) (w 0x8640ff81fd044a 0x41e1818301020e 0x1c2257fc46f1715 0x2b341224b8b8ca2)) (q (w 0x2e565ca8684848b 0x30609e80c102dd 0x19fa66ac6b5173d 0x329c3724cd78c26) (w 0x329e1618a27040e 0xb6c31a83570585 0x191438187050896 0x15241ab863499b3))) (q (q (w 0x1c1a66dc7030e0a 0x153431b83570a86 0x107c46a86e5144e 0x33641e783e90efa) (w 0x1ad434f869d017a 0x14641a14cdd991a 0x336c1bf88d507f6 0x177c66482c30e0a)) (q (w 0x323466e82070402 0x1a7405e8cd90da2 0x1c1228cc6b50d3e 0x17743fa8647070e) (w 0x2da43718a2705b2 0xf3c05e85190dce 0x146635a869f0d3a 0x1136318844d0c6d)))) (q (q (q (w 0x10c466cc4eb11a9 0x200a66dcc8d0d3a 0x205266ec07300fe 0x33864448cdf80de) (w 0x167c0488cdd99ba 0x13ac22d87f311aa 0xf3c64683e90c5e 0x8c411b85dd0d3a)) (q (w 0xfa466d841f0c36 0x107c2ee83cf191a 0x1fc44747f38d3a 0x338e07884e499b7) (w 0x24cc44181a9101d 0x1924121863499cb 0x10c429883410fea 0x18d616c83dd07ca))) (q (q (w 0x165c31a854d0389 0x32341e78519095e 0x2f43f986e5144e 0x1a7466c869f0d3a) (w 0x2c1465e4635991a 0x21823f9c2490006 0x2c1648a88890272 0x33664d3865d12d5)) (q (w 0x18443fa82b90fe5 0x18dc3d885df0c92 0x23542a68ba518a2 0x2f41e7851909d6) (w 0x1926646869f0d3a 0x153431784530919 0x1a7427585b911aa 0x192431a841b191a)))))) (q (q (q (q (q (w 0x2b3411686e48c6b 0x177c3fa83e90c32 0x18bc31b8ca90486 0x2354178854d194e) (w 0xf3c646863509d6 0xbc634f869d017a 0x10da31ac6430c61 0x18dc324c36100b6)) (q (w 0xfa4255863104d2 0xb643fa8243089a 0x2f43738a2716d2 0x1b8c2ee83cf0d3e) (w 0x23523f9c69d05e2 0x19222a6c69d0a9a 0x1fcc1ef854d095e 0x113431b863104d2))) (q (q (w 0xb643fa8a270486 0x1b8c2ee8b690dce 0x1a741e780bd05e2 0x337401842f18d3e) (w 0x18c43918360895f 0x1fc441454d889a 0x1c3c24649925a 0x229a391c9bb001a)) (q (w 0x1fce48e800d000e 0x3ce07981570329 0x1fca0abc49d1739 0x343b347f38022) (w 0x224c0088893000e 0x1c1426c86ca914f 0x3400888aa994f 0x228a654c937000e)))) (q (q (q (w 0x2ba2451c69f119a 0x339e340868508a6 0xd12674c8ed0db1 0xd1611382d905f2) (w 0x1802675c2c907fd 0x172c2fc4ced8b96 0x76624e81d899df 0x1f82678c2e106b9)) (q (w 0x329e1c38647194e 0x12d2679c3871141 0x1c1c3508cf5899a 0x2c9c3654cf78b42) (w 0x33e63238630964f 0x1b22678c2d919e1 0x11f44ba46c9964e 0x157443b447d88f2))) (q (q (w 0x6c44174b278ab6 0x143441e4cfb90aa 0x2d3c3424cfd9336 0x3406039891499ff) (w 0x16c2681c63f0d01 0x202a682c4fd08f2 0x15ac4ce4d0780e6 0x25a2684cb2710ca)) (q (w 0x25da685c81900e6 0x1ad43824d0d9652 0x1e563ca8c049a1f 0x23404a845500d1) (w 0x4c457e812888ab 0xeea01cc0f90072 0x10a424b4afd86f2 0x115c3294429885a))))) (q (q (q (q (w 0x125e3538c2a885b 0x2b52615c6a1127d 0xcf41df4ad59a12 0x1c1421687069a23) (w 0x165c2cc84b4885b 0x333666683ac9a27 0x1206240848707d1 0x114c20e86790919)) (q (w 0x297c53d858c890f 0x19e626c8c1908a2 0x96c12f8709145a 0x1b9c20f8bfa9a2b) (w 0xf7c5fe4bfb8dca 0x2ff65fd86cd09aa 0x124624883dd0925 0x123a249ccdd10f9))) (q (q (w 0x8b43404d1787c6 0x2e4402c835e9a33 0x16ba68dc2df05d2 0xa644534d1d88ee) (w 0x1a5c2e74d1f8526 0x321e1c48c869a43 0x13fa691c37f0771 0x13fe1ef83d7169e)) (q (w 0x1a143268225114d 0x23341f44d258cfe 0x18fc6198b129a4f 0x1c1433c87089867) (w 0x34a630486808cf3 0x2fda695c4890925 0x109c56b4d2d8a02 0x1eac5278aaf0a7e)))) (q (q (q (w 0x6dc2ae813f0b5e 0x14042ce888a9a5f 0x2274340860317ee 0x239c2b987030d4e) (w 0xfa40db8d2f111a 0x124c2458483111e 0xe44440884f1106 0x19e41c3839704c2)) (q (w 0x224c443846f1a56 0xe0c38244938c9a 0x198444a4bf78d86 0x134c697cbf51a57) (w 0x169444b85390b1a 0x297c4474d3182d2 0x3064446884f1a62 0x221c342861314f6))) (q (q (w 0x1f9c22b86c31126 0x34ba698cbf70c7e 0x34be44988870f3a 0x220c0de89ed0b59) (w 0x1de418583371056 0x221c37186e509fa 0x27b62aa86c31126 0x223c52f85270dc5)) (q (w 0x34c413e867b13da 0x115c31f88971a5e 0x221c36187e717ee 0x8b43434d2f9126) (w 0x1ba437d8d189a63 0x2f3268cc61516d2 0x221c449879d0c2a 0x1b9437d867e9a67))))))) (q (q (q (q (q (q (w 0x221c68c879d1a66 0x225a68cc6151126 0x34d66818d338cc2 0x1a1269bc33d1a45) (w 0x1dbc52085b108de 0x220c41581bd075e 0xcf41a0822d06ca 0x185437287070616)) (q (w 0xdc42d84d3989fa 0x1a021b8c76f1482 0x6dc1b883b104fa 0x1c241b28389109e) (w 0xdc431f8aae86e3 0xdc630a8d1909fa 0xdc444182971a45 0xdc668c8d390dc2))) (q (q (w 0x223c59d847f18a5 0x3464449888706e2 0x17342fc8aac86e3 0x1ba435a8d39844e) (w 0x18541b887f916d2 0xdc64438d2f114e 0x1ba2695c5f91a55 0x185444387f91a72)) (q (w 0x8b469a4d2f8d6a 0x34bc5fa86eb112a 0x1b0c3714d2f8c2a 0x34e652f87069a6b) (w 0x1292699cb131a65 0x111406284090a06 0x5bc2d785ad0552 0xd4463280c102e2)))) (q (q (q (w 0x282452787331482 0xebc3b4876b0ede 0x22344278367027e 0x34cc2aa8a7b1832) (w 0x21fc69c888f037a 0xce419388831056 0x221c18582e1066e 0x225444888851126)) (q (w 0x30630986c317ea 0x1b9a252c63f0e09 0x229c3618d350182 0x3061b888811a5e) (w 0x224c4438a5f1a65 0x225436e8d329123 0x2bec1824d2f8c12 0x192c382838d1106))) (q (q (w 0x134c446884f07d2 0x34bc53d8c190f3a 0x229c44a8891111e 0x185430986090dba) (w 0xdc44408893110e 0x27b21b8c0c109fa 0x2cec447868504fa 0x221c449879d0c96)) (q (w 0x221c449879d0cfe 0x224468c88a69123 0x1b92448c3710182 0x349469549ed979a) (w 0x225c4f686b50b9a 0x16c24f6c887146a 0x2d3c44781bf0a3a 0x221c33c8b5b06ca))))) (q (q (q (q (w 0x106c23784fd1126 0x2bee33288968a3b 0x19f4401851d1105 0x27b413e8d1f052e) (w 0x19f619e86e48a3b 0x229c28e8d03155d 0x1b92060c3710182 0x304361870705c2)) (q (w 0x14fa060c3711122 0x12241f443718856 0x22461ca87068a3b 0x27e24f6c66b1111) (w 0x22625adc41f082a 0x1741244d198cbe 0x2224335887c9a4b 0xffc00284b490fb))) (q (q (w 0x34be45183029a57 0xb0a460c5051181 0xadc1784d33860e 0x182c1f44d358d3e) (w 0x124c3414d398c82 0xe74101839e9a77 0xe7e19688e8873b 0x238a69ec32d0601)) (q (w 0x14144194ad195a2 0x12746324d3f924e 0x350e19686e89a83 0x35162808505107d) (w 0x351442585031355 0x25fc286883a9a8b 0x259a6a3cd451312 0xc026a4c8390a06)))) (q (q (q (w 0x2d41634d4b85be 0x31926a6c3070602 0x229a6a7c4950f46 0x19a6a8c38f0716) (w 0x61c384805308b6 0xa444534d538302 0x13541224d55852e 0x9163748ce70dca)) (q (w 0x2cfa6abc61519cd 0x1ba46a34b3f8332 0x14c43714d5989fa 0xf842f083e70bba) (w 0x200c0df888e9ab7 0x1b141f44a219442 0xa3c14a85349abb 0x358606781329abf))) (q (q (w 0x2fc15386a705d9 0x29fc0b783510dee 0x2fe1b5873314aa 0x358e1b381b714b5) (w 0x35963bc83391ac1 0xf746b3c3e30a61 0x17361e885cc9ad3 0x319a2e4c2650b91)) (q (w 0x13bc5be4c67879e 0x2df65108ce489df 0x240a0e9c1d31945 0xf3c59e4ca383ba) (w 0x304635d8c10967b 0x1fd225ec66b0979 0x176c3df47f58022 0x1f761e787dc8f7f)))))) (q (q (q (w 0x329a3dcc3e10f71 0x177c69c4ca78406 0x30065608c0099cb 0xe9a472c50311c9) (w 0x2b245fd43a7878a 0x2fee0db8c72878b 0x355a01cc1ff0071 0x81c6b24c7383fa)) (q (w 0x133e28984ce9a73 0x10da291c3d70a45 0x355e317863100ba 0xe23fac2090fe9) (w 0xf742914039800a 0x31f60de8c7c8a47 0x1fca67bc59f19ed 0x1b3c34f47f3923a))) (q (q (w 0x2ecc1ff491d919a 0x123a5d9c9f90b96 0x2b641dc4d6588a6 0xc8c1c683b895b3) (w 0x25ec23c88269ad7 0x200423c88609adb 0x35c619183b89adf 0x123a6b9c449086d)) (w 0x177c6ab4d679ace 0x176c6bbc3e51aeb 0x1af3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1282437145588709876344517400990511179273355296),(24,46),(25,693282995252667918627511648273),(28,55616823422433217888854151),(32,7822338328240803946633),(42,1715924790516842528),(47,1541626551262151097847801211600902),(53,1445708812874612768),(54,29319845722916825407619104),(81,1058470170803519626),(83,534854176828936409132123234440),(87,116560246309013),(95,69289822828910869351608530264234631194),(96,9335174030106943537182),(99,1703885830509216127492984450138118),(121,842261101920067731),(129,1094475876803010707),(131,5111736730875826035725387250786460),(145,55919313131750608245760140),(171,284755528881373903497283764250),(173,986391685037965471),(177,981886983952629915),(178,3383607),(197,70124486732194071539032209),(226,76171182131347189529133243),(229,1080992019110232241),(233,106115020071065),(236,37783212025546253091168285),(246,194620672491619),(247,873790146729820294),(248,873792345753075846),(249,873796743799586950),(250,124804368777350),(251,14905419600110310195234),(252,873791246241448070),(253,873797843311214726),(260,107214464712872),(265,623993417178057513059625566343),(267,100066833784966),(268,126455112851590),(290,41875732783974895613087122125630079148),(292,102266125508746),(293,128654404575370),(323,105562780868657),(324,123616834470152191827386402),(325,93696068076206599713513494),(326,1966310),(337,131954281685136),(338,7084382990303103352984),(342,14757656497436332810258),(343,282280554095039643588122443794),(344,11289920815357093109778),(346,828762948898046099),(353,837769598330101906),(354,1089971177462849682),(355,1089973376486105234),(356,127008761258150),(358,1589900968979234908),(360,1139516821147566234),(361,114859759342597481028821024),(376,9187577560622870315190),(386,29319808829428677921341469),(400,2332704912893443004169322554933270),(418,1116998273120755879),(426,1139544862318100653),(440,12765628834750780792858),(462,1135012671898730652),(463,9187347846252058771629),(467,262473514573395310948597170186),(480,8966203116541158547657),(482,9187577558973266985127),(484,15705358563),(489,1121528814004134022),(490,14794739153262386675778),(506,12027736546106405347334),(509,5132066197314388150353245138157755),(511,117661167575174),(512,126457260597382),(513,1058449279075852442),(520,124523196739434889154707464),(524,136129065361747254362502488593815186849798),(532,2028466291749516073564784185065478),(534,9335151511563211866284),(535,76473745672681269380055234),(539,119860459298954),(540,128656552321162),(550,129207784546474),(554,53199082463666751790989448),(559,1139544311555596466),(561,73450951463264434129682626),(568,29319845686869884500394006),(574,131947905556497),(576,8412728724089973784721),(579,130307766091985),(584,131956429430928),(585,9335137983717805637662),(587,133602609111123),(588,1139543212648243401),(589,1058449279075721355),(592,1058452027854921882),(593,1085473625686147217),(594,1139544862318485692),(595,12470512453668838203410),(599,1294480),(601,5050916748228279694518374927654944),(602,981902380739747986),(603,1103514963975757970),(604,1089990970819895442),(605,1089990970954113170),(606,139102181204047),(615,9187518998433074962585),(625,12618090910408166268998),(631,119861331779735),(639,76171219020334487710736585),(648,10551929440373620023313),(650,8412692696941886718105),(652,9335174031210683580598),(654,72846193301957052991029393),(657,76473487400253688167137481),(660,1094477526137757862),(665,1117015867454570648),(666,819754099772031030),(678,76171182131347188388020378),(687,5050916748228279694518374927663136),(694,11806479192865622130720),(695,1288114707726852118),(705,8412728729037172129949),(711,1135030266232520860),(712,12987016787981636993041),(713,66801195268999683409158331),(723,11806353092076122865689),(724,37781330205425513064038426),(740,130307833077937),(742,16242262243),(743,16242229475),(744,136355885244595),(771,13282160193960348811304),(781,1080992019110232232),(782,74962293209726508034818248),(783,1117024664621220008),(788,623997044361412295409798979800),(794,1085496717980573866),(797,1085473625417711761),(798,1121502422705299632),(804,105563719991343),(809,1080994218401956012),(810,623997044324487282064988283088),(811,1135039063399170220),(825,931027628072796158036596424736),(828,76473265980763713637466300),(830,1121530463204679849),(842,1121529912375042229),(853,13872496542212319518776),(856,2515308503280075497729613917339700),(857,13724936103172250435636),(868,9150688575525389566132),(869,1117027414004367540),(870,1135041812513849524),(871,1135043461982617780),(901,14351864145614343323654),(902,36573843362457421347078166),(903,14647012050793696149510),(904,14315123789751604543522),(905,2312442300355490579888528234397714),(906,14942159955973048975366),(907,15089733908562725388294),(908,15089887040847405711394),(909,37783396497491139636985912),(910,1932159145617358880),(911,3547451),(912,3285257),(913,8929034874177625145458),(917,3514649),(918,3547417),(921,3416349),(922,3514653),(923,3547421),(924,3383583),(927,3514655),(928,3547423),(929,37782916796576829731733536),(930,1085473625417687185),(931,963869287847886934),(932,1044962122311057576),(933,1139547611231617208),(934,3186995),(936,8929061901822569136274),(937,240188176162094098593387642902),(939,3449143),(941,3547447),(942,136905573728345),(943,1121528814205984976),(946,14020088512500852293692),(947,711649014735487006),(952,3547457),(953,3187043),(954,2028448957264014187361744988487686),(955,3187015),(956,9187505488733100589209),(957,75264524651118265860980930),(958,9187505488733838868674),(959,15052993570294320398402),(960,1035908187906162790),(961,1139544861915447469),(962,1089951383434608754),(963,1080944184179867760),(964,1085497266528428177),(965,262466865186225991416331452422),(966,1085496716772614289),(968,2810177),(970,284755528881373903497283764246),(971,3514711),(974,1026942225639678146),(975,2842911),(977,3514715),(979,71637525804319498481320090),(980,702641815480746012),(984,8560329705974532849858),(985,1116972981198831736),(987,1053922586415644778),(988,9298280542513911234761),(990,596758131887771846590951170242),(991,1090000867430719627),(992,1121523315305275561),(993,3383659),(994,1139547610493149365),(995,2271899778577775247328590166507581),(996,623996742166823858302160109778),(997,26296350451642499535708185),(998,8966176069101918019757),(999,3383667),(1000,3416435),(1001,3449203),(1004,1121523865061040297),(1006,69823509818040105039192202),(1008,1139539913106481325),(1009,96718234826095207838384153),(1010,101167352135815),(1011,1139547609687875765),(1014,12618009843415447429145),(1015,837771247530205330),(1017,837768498281513018),(1018,1026919683100868776),(1019,73146948904729977818603690),(1020,9335174030111171870889),(1022,1121530462130938039),(1027,11806208973589243494429),(1033,1085489020191482032),(1046,684627416971264024),(1065,130307833028746),(1085,128654404575387),(1086,1294366),(1096,1139544860908757149),(1104,8929070911221921120426),(1105,9298276039463032791218),(1106,869291496448458905),(1107,810742502202261534),(1109,864771402066083904),(1110,539798683541831705747122258066),(1112,80273610948686),(1113,14315123807345938333762),(1115,981864992377716826),(1117,1008886590141939808),(1119,11326598117525976858630),(1120,4464634531228745654297),(1122,86441553801710807428620317),(1124,133605831188693),(1126,133605831123122),(1128,1135006073687965820),(1130,9003105606939157643476),(1138,3579060207452397232153),(1139,626472924218563573681246240962),(1140,869297544769175725),(1141,134702725243034),(1142,1697910392007360544),(1143,9187523510829668040886),(1144,76171514204266814009647305),(1153,869287647553724561),(1154,15436529718),(1155,15704965174),(1166,9298276039463032750258),(1188,963850593868234838),(1217,7121285487298574753916),(1218,15436791894),(1251,2629919),(1255,1966314),(1265,1445708812606111776),(1266,1445673074652561430),(1267,2842945),(1268,9150666047626010296409),(1269,10551947470165694996502),(1270,10603585566),(1271,1292568830941724704),(1272,102816283074587),(1273,3449209),(1274,3088705),(1275,36574286156377732283760672),(1276,1094503917638443206),(1277,29319698112917294823981078),(1278,8265136760399987286172),(1279,36574286124865180886564896),(1280,12986944725439260139551),(1281,26599578080272879938953242),(1282,1116976274834137143),(1283,1445724207111176252),(1284,3383611),(1285,1589803657770450970),(1286,1589803657770385434),(1287,1139544862049927341),(1288,15839617219),(1289,100615380738099),(1290,614091710584585833374241325254),(1291,1139539913106366621),(1292,11806425149669892284448),(1293,8855419025868775497821),(1294,792347517355601883927392223264),(1295,101167352135703),(1296,1008893187613794337),(1297,8965991420966902775942),(1298,11806479192865622130736),(1299,837771247731761298),(1300,968384434159288487),(1301,131951059542065),(1302,139104596893867),(1303,19647258443765338347929626),(1304,1445688469694595114),(1305,8154325639884241059904),(1306,1139543212648366288),(1307,1121523864993988761),(1308,1139547611231568050),(1309,10588976081698453446681),(1310,3121505),(1311,1139513522008596634),(1312,3514721),(1313,2892097),(1314,1445708812874547232),(1315,1085473625417785504),(1316,1058448728380383386),(1317,1585381974309830688),(1318,309521584070549411513952895005),(1319,3383643),(1320,29319845736440270149992480),(1321,2842939),(1322,3416379),(1323,1121529911972421813),(1324,3121499),(1325,29319845686888028388589600),(1326,1134987379708313724),(1327,9335079445721964413122),(1328,1139531664957218976),(1329,36574286084320138514333728),(1330,1950094376806252576),(1331,2629943),(1332,2810167),(1333,1292563883072208918),(1334,16980418780),(1335,3449175),(1336,1121502422503882798),(1337,3383639),(1338,3088727),(1339,1292563883072307222),(1340,9150548936445525671993),(1341,9335079443522806939842),(1342,2892119),(1343,3416445),(1344,9187573042176412975271),(1345,9150593972441799458873),(1346,9298244509318241714380),(1347,16980418748),(1348,16107421726),(1349,869297544769192109),(1350,133606032556210),(1351,103366643826827),(1352,842260551895662682),(1353,1400652473420890154),(1354,1139547611231699122),(1355,1094504467595583658),(1356,3416411),(1357,2842967),(1358,12765664863547799822362),(1359,9335137992517120303182),(1360,1139547611231748312),(1361,1139543210634641553),(1362,1121502422705299616),(1363,1085473625686253728),(1364,1139543209829310624),(1365,16108011715),(1366,15436333086),(1367,15704768542),(1368,1134992872366907451),(1369,8929061886975671803965),(1370,12765709898993713274909),(1371,12885426223),(1372,1572928),(1373,15503745190),(1374,80273610948654),(1375,1117027414004408500),(1376,16309330130),(1377,1085481871218122919),(1378,74962293209726508034556072),(1379,869297544702107818),(1380,16711983288),(1381,842274297670213779),(1382,132505715417264),(1383,842273746773524627),(1384,1117015867252219950),(1385,15705309280),(1386,1135030266030686301),(1387,129206173802669),(1388,74960522106096258035064984),(1389,11806208971939372072977),(1390,3039547),(1391,864792845160382608),(1392,37783211921949166198521888),(1393,29319661219450040407744537),(1394,1670866251771428886),(1395,103366643761203),(1396,1135037413930401964),(1397,102816753819802),(1398,3121529),(1399,1855518784631537696),(1400,74960522106096258303393944),(1401,2028404384168011861222355525255174),(1402,13872496542762679066649),(1403,9298275992726473170974),(1404,3088755),(1405,128653464035358),(1406,869297544769216672),(1407,132502963167313),(1408,1116994970223206443),(1409,842273747780214938),(1410,837756402579128347),(1411,14020088509751603503133),(1412,129207784136843),(1413,74961665682618988334882871),(1414,11806461178466844147744),(1415,1139543212648317098),(1416,139102985822269),(1417,1139544862318485724),(1418,1116999922856960055),(1419,98967590600750),(1420,309519768837001462063827255318),(1421,139100838338653),(1422,139104060407989),(1423,11585073225236054728730),(1424,869298094457880745),(1425,100616656593031),(1426,1085497268072218825),(1427,1134992874514653275),(1428,1134973634403524686),(1429,1139544860908855483),(1430,9187573055923462873301),(1431,1080943079768596527),(1432,9150449786876590481433),(1433,8412710712439907877058),(1434,105558418391057),(1435,105557411618833),(1436,7084401006900703273116),(1437,9187505493132019597506),(1438,1026942225236975816),(1439,10551785325185745502233),(1440,13872496542762007986201),(1441,75264635363109006095352008),(1442,1121515066820534441),(1443,8486326530505945825414),(1444,1035928531555762310),(1445,106115020226720),(1446,1080970025589014672),(1447,8892357587952331268290),(1448,9298280542513307254996),(1449,1094477526070509718),(1450,1094477526070542490),(1451,869297544030929050),(1452,139104060407869),(1453,1094503917571219657),(1454,9039899997201130422428),(1455,1139543212648169577),(1456,29319845722916825407553568),(1457,869295894494970001),(1458,1121529913046376658),(1459,1121530462063894697),(1460,136905573990569),(1461,100065222246431),(1462,995408229403074696),(1463,1292586425544015904),(1464,29319845722898681519357974),(1465,10551929440923711389721),(1466,1094498968359362743),(1467,27808651491856696322809878),(1468,127007620407462),(1469,11806479192865420607517),(1470,1008911880251637793),(1471,819742551074037814),(1472,1085497268139204777),(1473,1121528813870252208),(1474,29319698144468883111936022),(1475,869298094524833945),(1476,8412728726838417309849),(1477,1139531665762648237),(1478,7626978365443625745080110658355225),(1479,104576031414278396255133725),(1480,134702725243050),(1481,10551803340134145040406),(1482,8892375593003649540240),(1483,5756068777307792465944),(1484,12765709902292852490266),(1485,1562802403186245664),(1486,29319845736440270149648410),(1487,1099011914909311159),(1488,716157013416132753),(1489,1544765462205054998),(1490,1094504467595583690),(1491,1040432681274515591),(1492,9335137974920840192145),(1493,626470506330048875623198916802),(1494,1085497267401105584),(1495,16926990841650492131721238),(1496,8966176068551893532811),(1497,8966176093294126874824),(1498,309514329630174497402702397472),(1499,1139516820946157725),(1500,1139540462862213293),(1501,1094478076094898330),(1502,103366643630131),(1503,869297544769020057),(1504,710650428004830577800832614425),(1505,1139516820946133145),(1506,1589839395724034140),(1507,76473450479740094625972418),(1508,119311374540951),(1509,10551929453568162258970),(1510,1085495067505270953),(1511,1121529911972389045),(1512,309514329667067985549920043037),(1513,851282596369686674),(1514,132506990485680),(1515,1085481872359006368),(1516,1013416031648415897),(1517,1085473625686343849),(1518,869298093987979421),(1519,1035929081647349928),(1520,1085497268072095913),(1521,12987052816778589241376),(1522,869295345343209638),(1523,1121523315976634537),(1524,1139547611231781084),(1525,1121529913046130869),(1526,11806461196059701379097),(1527,8560329705974331408578),(1528,1441249191900184608),(1529,1044962120431968425),(1530,1121530463808970968),(1531,1139547610761617589),(1532,1121523315305160857),(1533,4612122915974116933661),(1534,5111783787408652626005323712725159),(1535,12765561280205473407007),(1536,9298276039463033012434),(1537,1080994218402029740),(1538,12618090910408166268950),(1539,1085497266327126161),(1540,1085497266528428203),(1541,309521584070535900715876286496),(1542,1139547609419415733),(1543,11437373169657520209951),(1544,1139544312226996437),(1545,1139547609687883957),(1546,1697892797673570336),(1547,9335169527061367455961),(1548,9335079443521531822237),(1549,76473265980758765432438941),(1550,106114683740217),(1551,869297544366366874),(1552,869297544366383261),(1553,36573843362462369216593952),(1554,596758433233301074223644999712),(1555,12765628834750780817487),(1556,626472924513747514806054297794),(1557,9002956969457071571008),(1558,134156726722611),(1559,127558852591655),(1560,1062978719844114637),(1561,1139543212648267957),(1562,1139544311153000629),(1563,75264635322574957228515506),(1564,1139540462862344379),(1565,584378428377537464160066404384),(1566,1139544312226742453),(1567,2332704912893443004169322554933273),(1568,1121523865061171369),(1569,8855306451275012636816),(1570,1562797455048327190),(1571,299616249518986732073845473305),(1572,1670886045396910106),(1573,1292583676697788442),(1574,1085496718383251629),(1575,1085495067505336465),(1576,76171292834334579537576138),(1577,76473745654662473696542925),(1578,12617969311018800898073),(1579,1085473625619144864),(1580,9335169527061367455956),(1581,3039579),(1582,1139544311555875029),(1583,1139544858761240749),(1584,1135041812513890484),(1585,76171514204269013099806900),(1586,12765561280206010277917),(1587,116009685147786),(1588,37783175050993312446734415),(1589,1058449279075696779),(1590,12214255663),(1591,1103485275349622938),(1592,37782510927659966457446429),(1593,9298280541963685331113),(1594,9150404751430072582169),(1595,1094503917571096746),(1596,14020088505352482938909),(1597,100059182391327),(1598,4464548965583463874585),(1599,123615100291544634567647238),(1600,11806479223652350337056),(1601,122105197422654854925770786),(1602,819734302320672799),(1603,1139531114798727325),(1604,1490998),(1605,12765556771658379354138),(1606,133605831155925),(1607,16107618358),(1608,1094503917571219669),(1609,1139544860908757171),(1610,12987070831177367224400),(1611,15385147573955359113276),(1612,616566986015765833424005963970),(1613,1585388571379564576),(1614,1094478076094881962),(1615,1058470171877130378),(1616,869298094323531929),(1617,106114214731921),(1618,869295895300276381),(1619,9335169527061300076717),(1620,864790096045736000),(1621,869295894964723857),(1622,103366643761299),(1623,1085497266528559277),(1624,5829873742162616893457),(1625,1103514961828012178),(1626,571996609764109550677930729494),(1627,1008921229120831632),(1628,873796744135131270),(1629,8966135548799832473746),(1630,1040455772025569414),(1631,8892267485169968095368),(1632,1139532216457084956),(1633,8744765618765524795548),(1634,76473561110659443088392348),(1635,13651113095329265180727),(1636,15369437304),(1637,11437499272096421175334),(1638,19647258430258388293517350),(1639,1008885487811289135),(1640,67706967066798643294625839),(1641,1121528813870399654),(1642,9335174031210079281335),(1643,1121528814205796553),(1644,16107962464),(1645,1008893184392683567),(1646,10604380207),(1647,79170072076319),(1648,86871082909743),(1649,12617969311018801094687),(1650,72846525446946367144100034),(1651,9298244509318241452204),(1652,36574286124867380446691360),(1653,8523413693230698774662),(1654,1094503917571063974),(1655,1094503917638443174),(1656,102816753819818),(1657,76473487157030168680571050),(1658,995415378779332754),(1659,76473561196211341052076178),(1660,1139539913509019818),(1661,702645111263445025),(1662,9150566928848098377817),(1663,72846340947976033335263408),(1664,102258474082321),(1665,1139543212648366256),(1666,12987485162342279544849),(1667,819734302320672815),(1668,1135026963334570077),(1669,119856431841327),(1670,1135040155125456974),(1671,1139547611231781052),(1672,1121502421899878560),(1673,123709286932626),(1674,76472970747285193159450795),(1675,1008923428546740368),(1676,131951998918686),(1677,134702725243019),(1678,12987016787981905813536),(1679,8892141388778314014750),(1680,134705611301043),(1681,1139516821147680944),(1682,111612913877163),(1683,73450656274812013314064562),(1684,1121528814205984944),(1685,8043744303020015943879),(1686,36574286156395326550442016),(1687,76171477315281164491440278),(1688,8892393620597372297385),(1689,56221839824645732097507474),(1690,9187577560622870315189),(1691,9335174003719671251113),(1692,616555801939071663091001532552),(1693,76473450484215103997853726),(1694,1121502422369714342),(1695,9150422813659485626426),(1696,104576326562183576145059869),(1697,1121523865061171383),(1698,1117015863091470423),(1699,1117015867252736089),(1700,963853889651286094),(1701,1103483076057931942),(1702,8929061902373466046630),(1703,15828256725347812728861),(1704,7121294485151041167390),(1705,626464157735231702525732356240),(1706,8892199937224012447774),(1707,1062978719844090060),(1708,8560298174177856389209),(1709,1121522216330772632),(1710,75264672202539662455619765),(1711,7121262966551994310710),(1712,65288783476248604570755208),(1713,29319845686888028321480733),(1714,1067476271016509584),(1715,67707852749232456374354064),(1716,1008925627905581208),(1717,1139516820879220912),(1718,1134986279256858705),(1719,702640713217220636),(1720,869298094457921712),(1721,119860794843274),(1722,1058471821681836236),(1723,129207986045146),(1724,15772459226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ee2ee85df0d01 0x35f64bd83f11399 0x187a6bfc1b110b5 0x18ba6c0c5f90592) (w 0x922692c6311a4a 0x2a5c5d2805d04b2 0x2ede0e18bb69b07 0x329206ac4dd01a9)) (q (w 0x18243724d858386 0x362617486e49b0f 0x1b946c5c2df0605 0x18c422686569b1b) (w 0x15546a08a329b1f 0x3400887b29a83 0x18026c8c9bf000e 0x16844a4460199d6))) (q (q (w 0x30144bf49498012 0x15024d4c9a9131a 0x23b436d4ceb8856 0x34ee3268d3a91db) (w 0x1bda6c9c0b302c1 0x11252ccab514b2 0xa441cf40458846 0x3656059835e873f)) (q (w 0x80c563887b06bd 0x18fc61c4d9786f2 0x2c8614b8b209b33 0x2b0a6cdc1010605) (w 0xaf44514ac38b7a 0x367e32687089b3b 0x14a448e82110791 0x12743464da1857a)))) (q (q (q (w 0x193436483549b47 0x369e12f835c9b4b 0x36a609d8561188d 0x26fc4dd86a91385) (w 0x29743548722937f 0x1c00680110f66 0x440fa49bf937e 0x29762ed8007001a)) (q (w 0x7ba6d5c2b30fe9 0x16c0b04dad8022 0x30126d7ccad06c2 0xf640e24db181c6) (w 0x229a0e2c3d1079a 0xefc1bd8379052a 0x65c0da88030776 0x36aa6d9c1b71106))) (q (q (w 0x36d61b18361070a 0x36de14782951b55 0xc0a6dcc2bd06b9 0x36ee15e85290052) (w 0xa41078dab0605 0x36fe36487049b7b 0x1b2a6e0c5051809 0x300e2168dbf1806)) (q (w 0x106c3744dc385ca 0xacc3664dc5883a 0x2cc1814dc7857a 0x300c1328dbe9b93) (w 0x372e08283029807 0xc0c18382111b55 0x14f424b86f69b9b 0x16b451e8764892f))))) (q (q (q (q (w 0x318e6318d42947b 0xcec4154dcf8c2a 0xdf442781b11b66 0x36ce1bd8379114e) (w 0x1d0a6e8c60d1559 0x1a04342863908de 0x36cc54482971ba2 0xdec1bc88a706ca)) (q (w 0xdfc44f888f0ad6 0x1ba23a1c37d109e 0x37463728db398c2 0xefa6e9c33d0c22) (w 0x375e19d8dd583c2 0xc5428280e70e19 0x376615482f48e1b 0x89c17e8029042d))) (q (q (w 0x13cc27c86e90bfe 0xcdc52e42fd8c12 0x297227cc6e50cfa 0xd7a33ec3270662) (w 0xd0c3734ddb8706 0x34008882c9bbb 0x20b642080071082 0x4400680070f6d)) (q (w 0x1c0f84ddf9366 0x297448e4de18022 0x37962ce89689bc7 0x4400680071161) (w 0x192c2474de792de 0x1a026f4c6810d0a 0x27126f5c6e50dfa 0x271601886690cca)))) (q (q (q (w 0x377a6f6c13910c9 0x19ec3724def8cca 0x1d226f8c3b90e0a 0x2c3c6f74df38c12) (w 0x1c6facb1703e2 0x29741048011001a 0x2f6c6f885e10d86 0x2c5a5edc3b90522)) (q (w 0x37d26f8cddf0cca 0x44006800714ba 0xe4410486d11992 0x33726facbdb071a) (w 0x1bf45c04df78392 0x37ee35a86e49bf3 0x2f6a406cd011019 0x1b946fa86151bf2))) (q (q (w 0x37b25edcdf50c2a 0x19945384d01828e 0xcdc31f864d1bbe 0x2dda538cbdb067a) (w 0xdfc1ae4b778856 0x37d633487809bdb 0x26c26fcc37f0e09 0x37d40038dfd8cd2)) (q (w 0x37d65ed833d066e 0xcf46fa8dfd0019 0x426facbdb066e 0xcf419b8df51bfa) (w 0x29741968df317b6 0x2c5c5ed8337067a 0x2c5e5ed833d066e 0x20ea6fac6df0d01)))))) (q (q (q (q (q (w 0x1c1241dc0f101c2 0xe441488bdb1bea 0x272a538ca71162e 0x19944ca4b178cd2) (w 0x4400388ba97b7 0x6c43ff4df5801a 0x198c48a4dfd836a 0x198c4bb49219242)) (q (w 0x198c41c4dff93a2 0x198c4bc4e01908a 0x51c4274e0393a6 0x4ec42c4e05827e) (w 0x220407189169c0f 0x38c47e4e099066 0x206a41dc83b1062 0x37d247ec1a1034a))) (q (q (w 0x1c3c04df59342 0x382e4d8800d0022 0x1c8a706c38d0775 0x19ac4b947238022) (w 0x4c0b34e0f8cca 0x3c417b4e11801e 0x38560e683bc9c27 0x117a70bc0fd1971)) (q (w 0x90c67c4e198572 0x386e03f896a99f3 0x25aa667cccf12d5 0x68c1d74e1d99b6) (w 0x36f41834e1f8622 0x388e22d86569c43 0x3fe07b80ff03e1 0x25aa712c6111881)))) (q (q (q (w 0x38a64718e278cd6 0xba468d8d9503dd 0xb9418083030052 0x1942c5402985be) (w 0x238a715c18102fa 0x12746634e1b9c36 0x16b4353875c998f 0x17743714e2d8dee)) (q (w 0xa1c49e4e2f8bc2 0x281c5124287965e 0x28963328972940f 0x3002597c22d053d) (w 0x38c61e883cf07b6 0x29661b9856114b1 0x38ce19c83411bcd 0xef271ac2bd0d41))) (q (q (w 0x1ce40c64e37851e 0x9ac13280929c73 0x169e3b885a69c77 0x27d636d89f50759) (w 0x159e2b385630efd 0x222a70bc4351c2d 0x38fe4b38e3d80fe 0x349a720c7170acd)) (q (w 0x122c3414d27854e 0x39162aa85c29c87 0x391e35288cd0969 0x125a724cb2d169d) (w 0x361224bca7f1532 0xc4417a4e4b866e 0x393e20487749c9b 0x11c264809b003a))))) (q (q (q (q (w 0x16b42d786f7088a 0x1fc40b8816f031a 0x282439a873f1482 0x4e42b583510ec6) (w 0x1834681401d86d6 0x394e52283b29ca3 0x29ea72ac4fd0b85 0xfc04a4e5797aa)) (q (w 0x396e2ae8c649cb3 0x1ba2359c4c10d65 0xd0432586150ef2 0x1b0424085c29cbb) (w 0x1a9c5894e5f8a56 0x358e2ae8d629cc3 0x2f62731c6b50e0d 0x292c3414e65866a))) (q (q (w 0x1ed438f8b1e9497 0x22960e488a49ccf 0x237c734c66b12cd 0x1904241875e9cd7) (w 0x2b3422b83e89cdb 0x11640494e6f8d06 0xbce54982f28127 0x172c6c1867b0e91)) (q (w 0x2a4e19b83ba8cf7 0x39c6388877303d9 0x3336666827105e5 0x9cc13b8a310759) (w 0x1a3c359869284ef 0x1c643b987db03da 0x172c28c41ed8e22 0x1c665bc8b248d67)))) (q (q (q (w 0x1c5227cc61109f1 0x1a0a3b9c07b00ea 0x28c624587db8c7e 0x39ba739c83b1115) (w 0x1dcc0fb4e6f89a6 0x39de03988169ceb 0x9943194e7992ce 0x193c3bd4e7b84b2)) (q (w 0x1472327c6830d0a 0x193e327851d8906 0xf161e282df17f9 0x1dee17282e10e09) (w 0x72a2e3c5c70d25 0x72e3a58dfb083e 0x37ec731841f1831 0xadc22f4e7d8e96))) (q (q (w 0x1224592445f8b96 0x182c24486849cff 0x306e73f8c1a9d03 0xccc307852d0dd1) (w 0xb6c17083009d07 0x3a1e067839a9d0b 0x17a122c2450d01 0x37c223804904ae)) (q (w 0x5c41a986f901b6 0x1cdc38f8a7f1726 0xdac3da87ad0e82 0x18245ef40498272) (w 0x1aa443b405f865a 0x2fec4bd40df90e6 0x2ae4335828310c2 0xc4c1d742578062))))))) (q (q (q (q (q (q (w 0x24b4331893a888f 0x3a2618988568e6f 0x14044bc866b15a1 0x25ea745c4e104ae) (w 0x22fc1584e8d8cd6 0x27842ad899a917f 0x3a46013812e9d1f 0x12ba586c2831619)) (q (w 0x3a2e7458e938382 0x25e274ac49d0d21 0x1eda74bc89d00e2 0x3a6e3c08e998cc2) (w 0xc274ec4e10b45 0x1441d34e9f80de 0xebc37885ac874f 0x1da43d586f18db2))) (q (q (w 0x3a8639e873913e6 0x29043b487df0de1 0x2f42378c75902ca 0x7042cf880115aa) (w 0xac25e8c827032e 0x1d3c6058a630d5e 0x2a41af800106ca 0x4d4025801f054e)) (q (w 0x3c45e58e1305ea 0x3a843788bd11006 0x65c1a4880b0626 0x203c41388051022) (w 0x3374404474f8a02 0x1eb464b8822900b 0xc0c1b985ad057a 0x167c0c8880115aa)))) (q (q (q (w 0x14043a788050382 0x3a2c4138825101e 0x1d3c4124805832e 0x2e544ba474f9d16) (w 0x16c4301846f08f2 0x27cc52086db0b22 0xa0c1d9876d0ede 0x164618581970062)) (q (w 0x1c00681ef0611 0x20266d582090022 0x6122c8c5010b21 0x3a5a408cdb504ba) (w 0xe1440845918b22 0x164474f88829023 0x11e44df89fe8b23 0x29746f385011b3a))) (q (q (w 0x25e2411c30b1b22 0x16b42d7850108f2 0x2504280825694c7 0x298c3da877115b6) (w 0x7042cf8ad50062 0x201418581970b22 0x20440aa8e9c84af 0x20242808bd103d2)) (q (w 0x95c40e8825101e 0x4943a7832f064a 0x496402830b023e 0x2f2c2d6816d075d) (w 0x59439f8a410ed2 0x96c1d1416d8eb2 0x276a12bc35f06c6 0x180c33b827d0d0a))))) (q (q (q (q (w 0x27cc3b486db0766 0x27ec39e873908de 0x11b44964591831a 0x16b43d58a7309ce) (w 0x23dc280856b01e2 0x220c4a1894110b6 0x1c3c39781488cef 0x1bc413d8e128293)) (q (w 0x140463d86f18626 0x213c1898c708e1f 0x1c3e280870f10fe 0x227c397c07f12f5) (w 0x25e2402c70f0e9f 0x201444e881180fe 0x7440cb86770062 0x15ba5cac125038e))) (q (q (w 0x1fc430456f81b2 0x325e4278bd18062 0x1a8446389b915e5 0x1ec09b8495078e) (w 0xba40c684e500ea 0xc0c12b835f01b2 0xe8c6358784826f 0xc1a3c2c1fd1646)) (q (w 0xf442f885a31c2e 0x18d43198ac50d02 0x1e146d586430486 0xacc4dd89d713a2) (w 0x225a3c2cacb057a 0x4dc07e8767048e 0x13843c2830306c6 0x1c5464141379596)))) (q (q (q (w 0xaf446389b912ba 0x1ec06c80eb0606 0x1d9a3c2c18d00ea 0x3a7444d815f1b76) (w 0x199409b81350f0a 0x1d045398a7f0eca 0xc643da87ab0f5a 0x9f4142828104fe)) (q (w 0xdcc5fd8c710b5a 0xc45658c970ad6 0x97c1b041378a02 0x168a3c2c2690503) (w 0xd841d18ad7086a 0x1cbc0184435848e 0x4dc4e8c89f12bb 0x31ae33289d2826f))) (q (q (w 0xd8c07e81ef048e 0x258456583010606 0xc1c10a8b169907 0x10d46354b1781fa) (w 0x320c1598b170f66 0x4dc0188acb09c2 0x10d60cb81d1038e 0x6344cd84970e75)) (q (w 0xc0c0f780d902be 0x258415e85291b76 0x2fc40484b17826a 0x1ce423780530ed2) (w 0x3f40c684710f66 0x22740cb80d9023a 0x274a08ec135038e 0x272c2e786370cc2)))))) (q (q (q (q (q (w 0x1ecc0b082150aa2 0x1dc413a83b08f67 0x266c24e8ab50f4a 0xc1c1ad87b302be) (w 0x2c5c4ee811d0606 0x22742b58373086a 0xc409b89e110ea 0x2b2c0e381d1032e)) (q (w 0x1d9424a8c2a823b 0x364174836509ca 0x250c181825706be 0x88c2f28e70886b) (w 0x1b541bb83750c46 0x1d9458386d90d1e 0xa9c15e893f0d52 0x1eac3e788a9126a))) (q (q (w 0x1ebc4f987ad14fe 0x10d2111c56b0b5a 0x1d0411183030ade 0x29fc3d58a730f6a) (w 0x15ac28085ad0f5a 0xdd64a0894310b6 0x65c5ca811d1106 0xdde09281c703a2)) (q (w 0x1404638870f10a9 0x90c61d44358616 0xd94237836104be 0x21cc06f8c0b13fe) (w 0x15be6388257057a 0x171411d804f0c4d 0x228c6dc886f0e2a 0x37c3e681f7057a)))) (q (q (q (w 0x1b641b286ef0442 0xebc1d98c810db6 0x1ebc3b887c313e6 0x217418587b50f56) (w 0x13e126885110d2 0x218403b84731c81 0x3ac02785ad0b62 0x15bc09a818d01de)) (q (w 0x10d419783251012 0x21a4428886b109e 0xc2c6388ea110ba 0x2ad4498404f8a02) (w 0x24fc71a84950a9e 0x27cc36c86a70d52 0x95c3d587af149e 0x15ac11183250b5a))) (q (q (w 0x13c441885b0cee 0x95a027c5010616 0x4d4153807795d6 0x3c40b6859105ea) (w 0x21dc4a185010616 0xc433289d482db 0xd941b082430447 0x10d63da8771075e)) (q (w 0x276c14987850d05 0x16c4237897b08ee 0x23ca21ac943086a 0xdb411081f70ee6) (w 0x27cc1d783b30db6 0x258c3da87af0ee2 0x88612688cf1382 0x15942b4841912f5))))) (q (q (q (q (w 0x3ac11085ad0b62 0x10d409a859101de 0x243c19783251012 0x233c43b889f02da) (w 0x258c4e089431386 0x13e1858501009e 0x5b6270881115a1 0x18e4337878913b1)) (q (w 0x31c2110c46f0df2 0x278443a889d02da 0xc2c08f804f1282 0x4940e881c706ee) (w 0x19ac0184125832e 0x4960928e2882db 0x1abc3568047018d 0xdcc570817102de))) (q (q (w 0x11e5bd876b0e66 0x2d84063c2750061 0xec21b6c6e709fa 0x1bdc3fd8771018e) (w 0x38b2063c36d0d4e 0x1ce43d5873b14fe 0xf0c1e384e886db 0x7ac05488be86ef)) (q (w 0xf0e30a86848153 0x2fe420cc6150519 0x74425744358dd2 0x168a2b4c1c10acb) (w 0x19a4018456f8a72 0x179633280308b23 0x188e0788a771795 0x1062313c55b0ded)))) (q (q (q (w 0xdcc43044198c22 0x31e1b980c68cdf 0x912347c07f0061 0x1abe14c86ad8c2a) (w 0xc2377c16d10c1 0x19ac4794733850a 0x1dcc018478992f6 0x1794437477383ee)) (q (w 0x2f423e1c2430f67 0x1a6c17840c7818e 0x1f0c1b0469b8d32 0xebc43583650fea) (w 0xbd40b2876916f6 0x25d23e1c2a701e2 0x19a432f89710abe 0x5b41b980310ff7))) (q (q (w 0x157c44c4851832e 0x2156334865f112a 0x1fea428c8510ddd 0x65c01887fb8cd6) (w 0x213c2cf886490bb 0x228e593856b10d3 0x22a613482611a51 0xc0c17481210dcd)) (q (w 0x22fe199825706be 0x228a377c3730ddd 0x1bbc42e856b17a2 0x4942b487890ddf) (w 0x15a63248030824b 0x49455c485d838e 0x233e59a892c824b 0x223a092c1251c51)))))))) (q (q (q (q (q (q (q (w 0x77425748f39c36 0x1bc40049358392 0x270628085ac92c7 0x298c2d685011049) (w 0x198c32c89749387 0x21d46b78be293b3 0x27846b68be294c7 0x29de4e18a630ad6)) (q (w 0x2082356c2970d59 0x11f623e881508ee 0xc21e1c2970785 0x9645ab4ad18cbe) (w 0x346c00648e991d2 0x2c5e1158306960f 0x25c2092c9350249 0x2e563358b358cd2))) (q (q (w 0x25bc5f786671361 0x176c1f085dd12a6 0x3a7c0b6881492a7 0x2ec46d08a5c9363) (w 0xc047188e4703de 0x2dc609d8b709763 0x1d4a5e8c50112f1 0x278407885010626)) (q (w 0x21723a9c943121e 0x15540e88197018e 0x31e3c481251362 0x19dc018870f1021) (w 0x1d4c4d881d10e1f 0x4942aa82a7018e 0x163a063c87d032e 0xd7a3a9c1c10b3e)))) (q (q (q (w 0x2172408c17902ea 0x65c5b6827d16c2 0x134c09385950aaa 0xd940f486e709fa) (w 0x95c101835f16ba 0x31c408858f0a8e 0x25e2093c1250ea6 0x20140184b6d8d1e)) (q (w 0x49c33b870f13c2 0x1d4c0638811032e 0xc4c5704127824a 0x21fc428889d15ee) (w 0x49c44d889f1106 0x80c1b28b5d0d42 0x150c2a3825706be 0x65c06388110b1e))) (q (q (w 0x31e09287530aaa 0x1fd412f86831455 0x11bc13e8083103a 0x29043b485af0766) (w 0x3c417a875902ca 0x5d41b08b6b054e 0x65c0f48ab902f2 0xc2c09287530aaa)) (q (w 0x20e06383410672 0x1f0c093c68f1259 0x5e434788fa82f3 0x7442c7854712ba) (w 0xc2c09281970106 0x20e06383410672 0x204412b85470b1d 0x31c09283390106))))) (q (q (q (q (w 0x4943a985648107 0x7a40278b6c82f3 0x4943a9819702f2 0x20e04180c7023e) (w 0x20442c7854700ed 0x1404428889c80ef 0x220c2b2884f18e2 0x31c1858083113e)) (q (w 0x4943a98555032e 0x31e03788248107 0x5e43c486ef1571 0x47608e83748acb) (w 0x5e40f48083032e 0xdd62b281250ea6 0x29fc52082210b5d 0xdcc5bd876b0ede))) (q (q (w 0x36444a089e110ea 0xc2c08f832f009e 0xacc2aa819706ea 0x1d4c0bc81e90106) (w 0x4720bcc565024a 0x163c0f48547117e 0x65c0bc881100ee 0x1de04181250ea6)) (q (w 0x1dc092875310f9 0x4943a988f3126a 0x20e3358d4880ef 0x1b94269841f0a61) (w 0x383c018411d8dce 0x185414c8684824b 0x20e403f882a82f3 0xdd632f89748443)))) (q (q (q (w 0x123404845658cd6 0x19de2b280308b1f 0x20c2377c65f108d 0x20d2387ca0518ea) (w 0x23b23a9ca051662 0x39c41547c38ab6 0x20e2402c4e11076 0x9d41d948518cd6)) (q (w 0x1ba426a8dc6917f 0x8a476c6091b0e 0x25dc2ad86650cd2 0x23ce4a288af12d2) (w 0x2cdc407495d8cd6 0x19ac479897a940b 0x1fc44f4a2b8062 0x8240068de095ef))) (q (q (w 0x1b0c19c86e69663 0x6143228066966f 0x97c00580cb0496 0x2d767318709058a) (w 0x343a5b5c6b511a9 0x2dba5f1ce631986 0x5825b7c8c50aba 0x1c225f8c011001a)) (q (w 0x184c60c83e90c96 0x30ae37386e90d82 0x30ee1c383831be9 0x290436c8b1b0b59) (w 0x2c6e3b6876f13e6 0x31ae14982990fe9 0x2086410863f103d 0x199444c863f112d)))))) (q (q (q (q (q (w 0xc944044c758cbe 0xe1c6d34c81865e 0xe0c01487049907 0x32066408302992f) (w 0x33a25b8c55d16e1 0x1c1438486a70aaa 0x197c31f89a69987 0x1dd26b7c03115a6)) (q (w 0x3a4283850b08f6 0x6342d685af00ea 0x1da43b787391482 0x367609d855d1432) (w 0x36743b480ed1c71 0xd7a076c13b1432 0xe240aa87e716ba 0x28660f48c870af6))) (q (q (w 0x18fc33f808b1a05 0x19a42b289710c12 0x1fda5aec66b1c1e 0x1a023fbc20304be) (w 0x1c8a6cec6150532 0x1fc6f347239376 0x297459886309b43 0x100e1c384029b4f)) (q (w 0x13842d18b5d1431 0xa0250cc03100ee 0x19143bc4281870e 0x184446a83c907a2) (w 0xd045b48dfb0a4a 0x177c35a82b90fea 0x197c31f89748c8b 0x20626f0c66b1c1e)))) (q (q (q (w 0x37840184e1780e6 0x38c62018e0e9c5b 0x383c33486b312e1 0x13f40114e398cd6) (w 0x25d43fc8e418aba 0x22bc4b4886112ee 0x19a433287f5128a 0x254c3358e0f0cbe)) (q (w 0x2fdc7188e3909c2 0xc2738c0311c5a 0x390421a4e8b9c72 0x25a44308e3312ee) (w 0x19945988945115e 0x13844a9866b0cd2 0x390623787da886b 0xd8c1c38e8b0869))) (q (q (w 0x65c738835f1bb6 0x167c0e0803100ee 0x71c6678a19031e 0x367a50cc0311432) (w 0x39746ce4ddb870e 0x2cdc2968a7a9b3b 0x38c40184e5d8fce 0x270c2ae8a629c63)) (q (w 0x11e44f18b0c9387 0x266c47f88190a02 0x2094189880a94c7 0x270c5218b0c9ce3) (w 0x23ec4bc8969102a 0x18743068bee9487 0x1a5c1ee83d908a2 0xb7c365858d0fea))))) (q (q (q (q (w 0xd7c384870509b2 0xa0c7384b0d950e 0x2c341b283b1075e 0x298c4e187b50ee2) (w 0x138471686771486 0xc47188a050062 0x7040c781c7199e 0x1dc27081970b46)) (q (w 0x92a586ca190062 0xa042a9805d0c5a 0x1c1c1af87090ba2 0x321c2bd838902aa) (w 0x38c603f88988ba3 0x2bfe14c8aff0b61 0x11bc342807f1a3d 0x290436d85b10c06))) (q (q (w 0xebc3b6876f13e6 0x1aa738c5010626 0x379a745c3af0aaa 0xe1c1c1808b1ca2) (w 0xc4c2808cc3184a 0x19a447d897912e2 0x15940cb866b1c1e 0xc432480311c5a)) (q (w 0x17440f48e1d0b3e 0x1dc50c8b0d0b3e 0x18b4429408b8062 0x1c2425b855300ba) (w 0xe240aa87071cc6 0xc0225bcc870af6 0x1c006885383de 0x2c365ae80309433)))) (q (q (q (w 0xccc56480fd1c41 0x12dc58681e8990f 0x168c04583331596 0x10d225bc07709c2) (w 0xc41b08e0f0806 0x281221ac2b3057a 0x2c363da87710762 0x37a423e82870b62)) (q (w 0x8ac37484fd0a5a 0xd941c387f5044a 0xccc5648031086a 0xc1c0188ccf0566) (w 0x63c0c881c70606 0xccc25b81c10b3e 0x10d60458077032e 0xc425bcde11b7d))) (q (q (w 0x37a618182b3057a 0x19ac3348dcd12e1 0x37a41c38e2192a6 0x36fa6f4c03109c2) (w 0xd7c3fa82bd0502 0x16345364281950e 0xa0274bc3e507ce 0xc944048e9d870e)) (q (w 0x64474b8de9065e 0x13842d181c1031e 0x37a621a808b00ee 0x12340f980370121) (w 0x36e436583df07b6 0x320c135865104ca 0x2b2c101825f1bb6 0x7e2246c7090e0e))))))) (q (q (q (q (q (q (w 0x1fd46de86cb07b6 0xc0c18382bd0566 0x1d9c03f88b09d3f 0x1c1c2468e9f01fa) (w 0x2b2c2cf854702be 0x1fc3b3448d950e 0xaf415984b69d3f 0x1236018848d06be)) (q (w 0x379c4b882991ca1 0x19ac70786690aca 0xe1c750c383096f 0x1dc018848d1d47) (w 0x1dc21a85d103d2 0x3a960458de90b3e 0xa042a38de10e11 0x29b42808e8a8503))) (q (q (w 0x30ec4048d911952 0xc941408365070e 0x3a94185811f065e 0xc404584351bd2) (w 0x3a72045c077032e 0x63c66e411f83fa 0x30ee32f8e30886b 0xfc09780ad01ad)) (q (w 0x137406b4de987be 0xdcc3fd4e31815a 0x3a2e4bd892d10c2 0x36bc16286970c6d) (w 0x13ea162c35d195a 0x21c341861b0bde 0x80c6f4812f0112 0x2ec07b81d103fa)))) (q (q (q (w 0x9a402d863102c2 0x63c12182c515ae 0x49410181d11c62 0x168c28f8a370dce) (w 0x16e0188435031e 0x16c044c59d1c7d 0x16e018808b031e 0xb16413855b1031)) (q (w 0xdcc23c828314b5 0x262c40b886315aa 0x167c4bf892f12ce 0x65c74981e90b42) (w 0x2ba21ac0310116 0x355c09244dd89ba 0x18243418d210906 0x65c7458c3b0526))) (q (q (w 0x1b9c51b81c70062 0x2b5470e81d10a3e 0x71c0e880310b46 0x209e0e38e3c8907) (w 0x1e14241859d12ce 0x16c21a81d104ae 0x16e10180310116 0x2b5423c8a4515b5)) (q (w 0x25fc4978967102e 0x3a4c0f485a10b3e 0xc2c018808b032e 0x11842d7448380b6) (w 0x1dbc5278a411732 0x22344278b7b0ed2 0x1186324807f113e 0x290428784730b5d))))) (q (q (q (q (w 0x2b843b7879b0986 0xdcc6388b7b0e16 0x2214446884f027a 0x1e4230889f10f2) (w 0x3a2c368868f00fa 0x65c0188e3f0b3a 0x38fc2ce8ad50c92 0x7440e38e1d0062)) (q (w 0x44402d830b0906 0x31ba02dc0310116 0xa1c72940798702 0xd8a03ec03108fa) (w 0x13ea09ec7f51662 0x3dc05d84618802 0x95a239c161000a 0x11cc47582578fea))) (q (q (w 0x18543098609160e 0x38bc51b86e71876 0x2fc412b44738a3e 0x3a2c23983390682) (w 0x168c56a851f1c5e 0x7440e38e1d0112 0x22c0cb805b086a 0x168466e405b8062)) (q (w 0x11a12bce690113 0x1ce40c6807b01d2 0xc4c09d8b7b0ed2 0x25e44a288af10c2) (w 0x25ec44488fb125a 0x167456a866b1bca 0x95c0e881c71c7e 0x22c0cb811100b6)))) (q (q (q (w 0x22c73c40478062 0xc4044805b8062 0x25c41498d2881d3 0x19a46f08565096e) (w 0x10d628f8b3704af 0x11ce5988bf106c5 0x71c71f866b0869 0x120e72b8708886b)) (q (w 0x4ba261ce3f0061 0x2e44175808701fe 0x36fc341877b1a36 0x39fc27e84630cf2) (w 0x25c466187090e0a 0x65c70786691bc2 0x3a5c4a389790b3a 0x3a8c0e8896b0b3a))) (q (q (w 0x218418980ed12ea 0x25e44a288af12da 0x25ac44488fb125a 0x71c0e881971bca) (w 0x71c21a84c302da 0x22c018804701d2 0x3447488218808f 0xc1c115851f099e)) (q (w 0x21e1998a370202 0xc4045808912cd 0x1b9c0438dc681db 0x16846cd851f03d2) (w 0x11c199808b1cee 0x186a07fc0ed0062 0xf2c51485f31856 0x21c1c484b909f6)))))) (q (q (q (q (q (w 0x7a415e83070456 0x366c28f8101146e 0x3fc73b85a10b3a 0x2b2c045803101da) (w 0x21e02383331592 0x21c0e3808b0985 0x17cc25c84fa81db 0x4bc01b8219099e)) (q (w 0x1b9c183822b09ba 0x147c0808a37057a 0x744076859d1b36 0x11c1998acb010e) (w 0x259c413805a810f 0x34ba02dc08b0062 0x36fa045c2bd0b96 0x25c464b870908c6))) (q (q (w 0x251c70786691bc2 0x25dc13a8a4c81db 0x383c33489710116 0x25e46f2886112f6) (w 0x7a6080866b01ff 0x3b464b8387096d 0xc421ac9471bc2 0x36ac64044b98b3a)) (q (w 0x7a433584b88987 0x16c0438031032e 0x192407481d1008e 0x11e018805b0b42) (w 0x30202dc06f1031 0x226444a875f0926 0x21e32f866918ea 0x3a61a982710761)))) (q (q (q (w 0x1cec39c8a550ed2 0x124e0c48cdc83d3 0x12ca25cc66b1229 0x25ec4b881c11146) (w 0x19ac33485651112 0x12e471384cf832e 0x358c4b444dd8926 0x167c141846f10c2)) (q (w 0x20544b8875f0382 0x19a46f08565010e 0x124c406850f8cd6 0x389c023803109ba) (w 0x1fc44044dd8062 0x1fea3cdc9150be7 0x19ac4bd88610ad6 0x21e63cd8ab1104f))) (q (q (w 0xa1444c8d3b0181 0x2d7443c488584fa 0x71c0e88031032e 0x13740e380311c3a) (w 0x19ac52144dd808e 0x33740e0859f1c4e 0x13747358031032e 0x21e603f891489bb)) (q (w 0x218458281e91725 0x21e403f886106ce 0x23ae7358c7b01e2 0x13740e881c713da) (w 0x13760238031032e 0x217426e88cf101d 0x203401844dd89ba 0x17cc018480d808e))))) (q (q (q (q (w 0x20340e3879a8be7 0x2e4a406c0470062 0x21761b682a7143e 0x8443fa8ad70e11) (w 0x1b342bb864b0862 0x1de418383031b1a 0x1ba45d981210a4a 0x25c474186091b0e)) (q (w 0x383c3348565128e 0x168c1998ac90cd6 0x48626e80310312 0x133c44481c70a1d) (w 0xe5c6cf44318cd6 0x25a409f8860899f 0x2034090843089bb 0x10c670d81218062))) (q (q (w 0x10c444781c7199d 0xa72090c0310242 0x8446a644318462 0x282413c83528a1f) (w 0x16a2366c3b10ed2 0x16a60a3827504f2 0x2c141b382750d99 0x19ac4d881d110c2)) (q (w 0xc443c8189032e 0x175436a41d1808e 0x1c440d45d58bb2 0x205414183048dab) (w 0x167c0e3886112d2 0x222448a85010382 0x39ac018866b12f2 0x389c0e88121008e)))) (q (q (q (w 0x48609380478062 0x48444181c71409 0x32da023c0470062 0x18fc31987db17aa) (w 0x1dbc3b180e88243 0x26c2228e4e81d3 0x27ac2d785ad098a 0x1cfc520816f02e2)) (q (w 0xd9c2ae80e90e6a 0x25b46f284dd10c2 0x1fc03a8945115e 0x7a204dc59d00f6) (w 0x7444f640e986ce 0x192402385a10062 0x11e01880470b42 0x7d2093c6090dd1))) (q (q (w 0xaf46dd8e47151e 0x1bdc22187c682e3 0x320c59841c18de6 0x1fdc3fa41c786ba) (w 0x17da0e3ca87038e 0x384a0e8c3d10796 0xa4c6d3444394ce 0x2282222c63f0fb6)) (q (w 0x1acc0e38da70486 0x1b9c22c8778838f 0xe0403c818102fa 0x2f8a03cc0cf0672) (w 0xeca262c74b0a4a 0x3182221c1ab0886 0x361c374852d1766 0x2924719452d8c12))))))))) (q (q (q (q (q (q (q (q (w 0x55403c82570a5a 0x1594707894712de 0x25ea03cc66912e2 0x1cd6430882706e6) (w 0x1e439a8e5d04ad 0x110a03cc94712de 0x25e4189827504f6 0x23ec4b381ab00f2)) (q (w 0xc40c480470b46 0x7d4723427b9362 0xd82221c2bd1b76 0x1fde1c387c78482) (w 0x2036001800502c1 0x4c409484d7015d 0xdc07e87e5015f 0x11ce3fa847289af))) (q (q (w 0x36d403182590119 0x36d41208de690f3 0x1a467cb0312de 0x2c0c01b8b2310f2) (w 0x1834108823890f3 0x19a42b289710532 0x22c4467803d0473 0x5544b78acb10f2)) (q (w 0x379c1218a2490f3 0x25bc43c832f1b6a 0x21e601881551606 0x25e402783870501) (w 0x135c2618333064a 0x13e4b780fd1646 0x5760af815d1161 0x6ac4d880790b45)))) (q (q (q (w 0x1e602381890062 0x4dc24687f71d41 0x2b2c458807912f2 0x259c43c804f02ba) (w 0xc40d589b104f6 0x1e60c485a3008e 0x140408f8c7112f5 0xcbc19289791bce)) (q (w 0x57403c830b0666 0x259c43c8861009e 0x11c4d8827b0b46 0x13e0d580310312) (w 0x13a03cc3850f8d 0xe1c09e404f8d1e 0xb7c3fa411f8706 0xc1c01380ae826f))) (q (q (w 0x1a0a013c0fd0fca 0x154a09ecbd5196e 0xf6c1e683d90b2a 0x337c018415f879e) (w 0xa342e589ce84f7 0xda40f48bca8503 0x6ac48a88fb12f6 0x4d40278e6b0062)) (q (w 0x346f9878083d3 0x1236003801114ba 0x1de401f8d5d0dcd 0xa4c62644d79a72) (w 0x33c17481808b2b 0x1654719852d1b0e 0xda43fd86090aaa 0x24544bd8e0f12e2))))) (q (q (q (q (w 0x11c334827b0aca 0x7a402781ab0062 0x124c619825683d3 0x168c70785650af6) (w 0x7a60f480310312 0xe5426b85890e0d 0x1b9a19cc3390d86 0x184c37447c78d82)) (q (w 0x1ba23fbc77907d2 0x3a1c0bf47fb8c2a 0x1de409948798306 0x440bf803d00ca) (w 0x1fc0f448cf8196 0x10c433f41e98062 0x1fd45ef44318d06 0xccc5648e830c32))) (q (q (w 0x34426c8180925f 0x1ba4373892f07d2 0x2b2426b87790736 0x2e9c59a439b8666) (w 0xccc0a9814f1162 0xdd61ba8030943f 0x15d62ba80d102fd 0xccc56487f706e9)) (q (w 0x193c1ba4a25928e 0x28942bc818304c2 0xc40318a1f0aea 0x15d64a383331592) (w 0x54c0a78b2303f1 0x2b2426b839b1bce 0x4a21cdc9470666 0x2c8c01b8007019e)))) (q (q (q (w 0x54c0a788b101fa 0xe6c2bc806510f2 0x11c2d189b10aea 0xccc564804f0312) (w 0xbfc098439b83d2 0xfa4741842317be 0x1de437486e70d82 0x2e2a2bac3331592)) (q (w 0x10ba2bcc3970b12 0x2cdc37486e7125e 0x10be1998ac90ef2 0x1ba43a5822b1a99) (w 0x3400381ee90f3 0x2b243a588791a9a 0x28663fa8a18925f 0xc1c163822b1bf5))) (q (q (w 0x1840bf811b0606 0x24bc50c8b2303f2 0x233c2c483331592 0x33c1ca81808237) (w 0x15d473e8d4c82ff 0x80c0fe83970af2 0x22c20fcc3331592 0x2c8c08d8153029e)) (q (w 0x10bc24983391bce 0x168c4a3857b03f2 0xc40c480470736 0x7a41998ac9009e) (w 0x53e0f988528237 0x46e018807f0235 0x23ec43080e91795 0x6ac0c48915160a)))))) (q (q (q (q (q (w 0x13c735803100fe 0x6ac39a40e98236 0x361a0a9c0310d1e 0x95c2b289710d86) (w 0x26c40f4c66b0cd2 0x46c074833302a6 0x140437840e98062 0x19ac47d897b12f2)) (q (w 0x46e73580310356 0x159450b8c33096d 0x168c2bd84931c1e 0x23ac08d80310312) (w 0x46e0d580310312 0x1b320a9cb1b0765 0x2c044e941f98356 0x101463f8566858f))) (q (q (w 0x29cc5b084e700f6 0x1dbc5208a010ed2 0xce61b481ab0762 0xa9c0fb823d069d) (w 0xc2c18c831d0606 0x7dc20589f483ef 0x3bc38a8c7f0ace 0x2904500833901b2)) (q (w 0x1dbc0a181411412 0xec45b081f90ed2 0x9d41b485010356 0xd9c660870883ef) (w 0x11bc218423d86ca 0x285c6198a01096e 0x1dbc2aa8b051482 0x6241d88b6103f2)))) (q (q (q (w 0x24542b28e0f0356 0x9d40188de10cd6 0x7dc4bd8de1047a 0x22bc4b689790a02) (w 0xc43358915128a 0x3a408d85a31cd6 0x3372027c189009e 0x182451b8e330b2a)) (q (w 0x19a44b885651c1e 0xe9a074c0310cd6 0x125429d853d087a 0x1aa44bb85cb0d3a) (w 0x142c28381c10d4e 0x25142ad85ad0b5e 0x29fc3b48a4f12da 0x46e3b78a410ed6))) (q (q (w 0x1a9c33c8b5f0dad 0x251c66e87051cfe 0x33720e0c97912de 0x7041c18387096e) (w 0x27cc08d897b1bc2 0x199432f81890eda 0x25c46f285651c1e 0x22fc33589790cd2)) (q (w 0x25e40d588fb0626 0x2e9c45841c18cd6 0x46c1d9830b1596 0x3b407f897b0936) (w 0x383c332865f0b3a 0x25e433489711bca 0x3b608080310cd6 0x46c4bd843519b9))))) (q (q (q (q (w 0x62407683650762 0x199432f859d0356 0x19a44b88de51c1e 0x9d4018866b12f2) (w 0xc40c480e90382 0xc20040e9809e 0x36aa076c43709f6 0x373207fc6830f0a)) (q (w 0x1f32080c4c3065e 0xf2c65e411b870e 0x355a0e0c3d10012 0xaf464041f787a2) (w 0xc6603f8de4847b 0x25c42b28de11835 0xda404d897b0cd2 0x24544a3896f0112))) (q (q (w 0x22603f83650356 0x24540a3827503f1 0xc418c808900fe 0x7c2027c04f01d2) (w 0x2261ae8a8f0fca 0x386a04dc03d197d 0x190c136404f809e 0x18ca074c0630486)) (q (w 0x15e41218647086e 0x89c2fc41f98b3a 0x118c384426d846a 0x22242cf89688633) (w 0xc419cc66b063b 0x15bc1d3c04f0737 0x65407c88b08803 0x3e6079814b0936)))) (q (q (q (w 0x3e443081b70e69 0x10163358e0f122a 0x10be20080470062 0x3e42808bfb10c1) (w 0x383c4b3897b12f2 0x10bc25c84318cd6 0x10be02380310802 0x1b8a21ac1b702a5)) (q (w 0x194471d8779090e 0x1ad46878cf70c8a 0x10f6079859f150e 0x121e43f859f11fd) (w 0x31d444c8c1b1129 0x213c443865f0cd2 0xc4c0a981b71442 0x222c043889d0a02))) (q (q (w 0x6fc4004153950e 0x10f403e8493836e 0x13145f1830b07b6 0x19141aa87850296) (w 0x1ad402380f319ee 0x1f673185551a1e 0x1f9c22b85250b19 0x22840a58bf7166e)) (q (w 0xe40e3443d86c2 0x25c44588e3317ee 0x19ac3348de101f2 0x91c12180f3150e) (w 0x14e403e843d1c1e 0x11c01883a702a6 0xc644b84039809e 0x19ac3348de1128e))))))) (q (q (q (q (q (q (w 0xc4c21a886080fb 0x259c4bc80f90a02 0x54c01c8e0f0cd6 0x31b4023804f0062) (w 0xc421784b90062 0x168c29c83388073 0x1594476897081e7 0x327a07cc66b0cd2)) (q (w 0xc0a013c02703ea 0xccc07980fb01f2 0x7c45918daa81f3 0xd7c1b082bb0486) (w 0x2bec24d85a302aa 0x22742808bfb109e 0x222c4438893113e 0xcbc6f3415381f2))) (q (q (w 0x71e07d866b1c42 0x54a18cc0fb0329 0x1d9a07cc0f90862 0x91c64080fd01ea) (w 0x54e6dc87cd057a 0x31d41d3cc971b7d 0x221c57d808702a6 0x9a217c0f9150e)) (q (w 0x167c0a5815906b6 0x9e07d83031596 0x10bc18cc3330632 0x494023804f0062) (w 0x8f63e6823c86b7 0x130c19780270329 0x4941ad823d194e 0x3e4543842f01f6)))) (q (q (q (w 0x12e4023804f0062 0x27b2013c0310072 0xc401380398b42 0x13c43e4027809e) (w 0xd6e1a087fa81f3 0x1b6a217c641180d 0x1fd2218c3130a02 0x355c46686430572)) (q (w 0x10d65d985cb0c1a 0x23cc35483a90e35 0x3a041f4843512ee 0x156c1898501085e) (w 0x25ec4bc881512e2 0x19a44b3894711f6 0x15946bd82830cd6 0x10d41f4443d84fa))) (q (q (w 0x131621e8338886b 0x10bc6bd8e810869 0x9c20284c4886b 0x167c023804f0062) (w 0x7da202c12501f2 0x1074384867908a2 0x7de68187db0c7e 0xc42028a870aca)) (q (w 0x3e42cf802704fa 0x101601884b9024a 0x1c6a20ec14b0329 0x140401183a90756) (w 0x25dc4bc855b0d52 0x25a44a288af12f6 0xea6335866912ce 0x35ec07d823d0c42))))) (q (q (q (q (w 0x12e418c859f04fa 0x9c0798565024a 0x1014023804f0062 0x54c31f83a6847b) (w 0x224c44c888515f6 0x54e1428881110e 0x49218cc1351741 0x167c2b28d7b03ee)) (q (w 0xc4202823d02a6 0xe4013827d009e 0x229a013c04f0062 0x327a0a9c3850702) (w 0x38cc29641f794ba 0x6dc43083850702 0x25a44b8855b0abe 0xd9433586691c1e))) (q (q (w 0x296a11ece8d0b3e 0xe9e34181b708de 0x167c598800d03ed 0x34241d3887683ef) (w 0xd941c2826104d2 0x8f611e8030874f 0x19da091c1231741 0x3a2443a423d847a)) (q (w 0x23ec18989788757 0x25e42808bfa880b 0x1316335896710c2 0x1d9414c843512ed) (w 0x1dac0df8a7f102a 0x156c28083ad16c2 0x379c4bc840512e2 0x383c4b38969128e)))) (q (q (q (w 0xe042cf866b0cd2 0x3a341b284c5070a 0x10f621e8e0e886b 0xce2283c0d10265) (w 0x8f42b28435087a 0x167c013804f0062 0x8f601884b90802 0xe0c08f80071521)) (q (w 0x341440c4401870e 0x29042008d9d06b6 0x21a40db83b10ede 0xe241b2831d129a) (w 0x10d61c380c10b3e 0x3400380111d31 0x218221ec48d03ee 0x142e1c4848d8cd6))) (q (q (w 0x2d8427e835b0879 0xd9428581b70aba 0x3a5c21a83870706 0xe241c380c10b3e) (w 0x6dc7388cdc886b 0x21fc4278889113a 0x2bfc218450b9116 0x266c2008a630a02)) (q (w 0x10062cf831d090e 0x290420084b71385 0xec43b6876f13e6 0xe0c1b2848d036e) (w 0x3a5c73483870712 0x159421a850b0b3e 0xe0c1b2804f0062 0x140403644018712)))))) (q (q (q (q (q (w 0x18541a08dea80db 0x9f46bd8885087a 0x15740db806c8863 0x25a44308979080a) (w 0x1c00887a880db 0x19ac0364435801a 0xe0c1c4850b0b3e 0x1c7404a406d86ca)) (q (w 0x15741d7803d0ede 0x29e43a38817036e 0x167c036897d10c6 0xa0c2b284310a16) (w 0xe241c3840104fa 0x11c02780310706 0x9c01884b906ca 0xe4018406d847a))) (q (q (w 0x1b6036804f047b 0x213c45181b710a9 0x100644f8365070a 0x14941128dc70601) (w 0x18541ad82450dca 0x3464218c3331592 0x9c200888702a6 0x54e027806d0062)) (q (w 0xe8c5fd80290eb9 0x227c4438153109e 0x9c03683330802 0xc020a9c04f0062) (w 0x10c41228dab07a6 0x54c13e82851132 0xc44438401190e 0xccc5648027009e)))) (q (q (q (w 0xd640ca415380da 0x54c07d81958606 0x1b401380470666 0xe141c081c682a7) (w 0xe9e26283a6838f 0xe9c26182070745 0x3ec2cf81c70aca 0x71c1978194838f)) (q (w 0x22c1d4419581f6 0x9a456286651c1e 0x167c2b28d7b0986 0xe8a045c27d01f6) (w 0x22c0ff81fd083a 0x54c07980fb032a 0x9c023804f0062 0x26c44c408b80da))) (q (q (w 0x11bc23c84771006 0x1574520831d0b62 0x6dc1d88b610ede 0x12dc401409b909e) (w 0x2274280809b0506 0xd9444588a7010e 0x21e1c383890706 0xcbc1838229015d)) (q (w 0x3ec74b88091902 0xe241c380870b3e 0x13c018808b0706 0x9e0368027008e) (w 0x1b61cb83950fe5 0xe401880270971 0x135a013c04f0062 0x1654719852d1cda))))) (q (q (q (q (w 0x182425981bf102a 0x251c4bd89710ab6 0x254c707856512d2 0x21e2cf866b0cd2) (w 0x1e1a045cac90d5d 0x26e00680070022 0x3e402380870061 0x6dc43040af804e)) (q (w 0x2ac4335882701e7 0x2be0138031015e 0x19fc520846f1929 0x281c301876f0c72) (w 0xda42ad89f5075a 0x10bc7408d2682a7 0x9cc40a85cb05e6 0x9f414183a904e2))) (q (q (w 0x25c41b4850102a6 0x23ec4bd8979080a 0x383c2b28969128e 0x19ac334866512a6) (w 0x39ac01880af032b 0x2be07c859f004e 0xc2c3b881bf15b5 0x95c3fb87d7102a)) (q (w 0x1b0c3608451198e 0x1c14384875f0d4e 0x251c47d897112ee 0x38e46f0856512d2) (w 0xc4335866912a6 0x3e42cf80271cd6 0x2be466341c7815e 0x140435389770db2)))) (q (q (q (w 0x25e4202870500fa 0x3784707896911f6 0x167c05781c70cd6 0x9c735803101f2) (w 0x14b43048d8c815f 0x383c2b2897101f6 0xccc33586691112 0x71e057804f0062)) (q (w 0x18e44bb8d830d05 0x325437c876508de 0x1d8c5048a410fe2 0xc641a842298ab6) (w 0xc2c40a8303054e 0x3ec5da8153037e 0xa9c697415386d2 0xea413885cb069e))) (q (q (w 0x14041b4822902a6 0xc744bc897b12e2 0x19a43328e0f0aca 0x167c07d83490cd6) (w 0xc40e3887d02a7 0x2bc0138e6b009e 0x1d7c7418678838f 0x1b241928d8a8453)) (q (w 0x25c4382807d0452 0x37847078565128e 0x3ec335866912a6 0x2bc0e380f90b3e) (w 0x9a467340af8062 0x54c0ca41c78d02 0xe7407c859f010e 0x39ac023804f0062)))))))) (q (q (q (q (q (q (w 0x11e05780270692 0xc4c15482771999 0x6fc53287d6810f 0x1a9c24e88150d1a) (w 0x30a44bb81e90b8a 0x9f46c18e331a4a 0x34a445486090ebe 0x383c6f083650692)) (q (w 0x19a44b889470aca 0x21c47d41538cd6 0x8944bb8adf1a9a 0x12dc6f385cb1ca2) (w 0xd241cb83951a4a 0x15947078de106ca 0x21e335866912e2 0x15741388a0d0b59))) (q (q (w 0x218426e81b7060a 0x54c4bc8501010e 0x39ac3358953063a 0x96c692408786ca) (w 0x2f451341538c62 0x21a05ec69d0d3e 0x2bc02380f90b3e 0xe4013804f0062)) (q (w 0x28a013c04f0062 0xe61e8800f079a 0x355c317844b0e11 0x9c714404782a6) (w 0x30a451a40279572 0x1b92027c6090c7e 0x199c49c40878d72 0x151438440af925a)))) (q (q (q (w 0x216a07cc62f02a6 0x192c3af4195833e 0x8a62ae8b8e83d3 0x3372023c0f9008d) (w 0x96459840f983ba 0x229a139c23104e3 0x7746fb42779b42 0xbce1c88da48507)) (q (w 0x223218cc07f112d 0x38f42ce839d80fe 0xd8c1bd8b308747 0xc644b9436386be) (w 0xe761ce89688633 0xe9e1c8838d14b9 0xea61dd83bf052e 0xcd41d38aa714b9))) (q (q (w 0x20021d4c3a90676 0x10b21e9c19f0352 0x391a200c203071a 0xba434f441d8fea) (w 0x29746f7843185b6 0x123c542443d871e 0xf841f285dd091b 0x130e3fa8de28973)) (q (w 0x1316239859d0e8d 0x328226bc3791941 0x4450c450b871a 0x77431d45258412) (w 0x3a142f884308a5b 0x15166bd8ce70a4a 0xf4e1e98cb11005 0x310c2b3c225060d))))) (q (q (q (q (w 0xcac0e480fb077e 0xe3474b81f68adf 0xefc1dd82611786 0x177c0a945758b3e) (w 0x23ca31dc1f714ba 0x6d46c3867b17a2 0x25ec430881512e2 0x39ac018866b0cd2)) (q (w 0x18ec0e982e9199e 0x4942d0859f0aea 0x14b41dd82610062 0x15d601383bf052e) (w 0xea631f83a9008d 0xc4296857519b9 0x15d60188565004e 0x2b5a322c19f1725))) (q (q (w 0x15d2328c643027a 0xa0e01380310506 0x4843ed8bd51a29 0x7741da85db14ba) (w 0xcec31f83a9008e 0x48a01cc039066a 0x2b1421b85cb0f7e 0x96c1338ad70c6a)) (q (w 0x35ec217863b0c86 0xcec19f829b1c2a 0x11e2cf81c9066a 0x35ec1de865103ed) (w 0x7dc2ef8d248243 0x484148812394ba 0xcd419d81c9008e 0x67c154801c808f)))) (q (q (q (w 0xe3c54b886112ee 0x25b4457894504b6 0x99c07c83bc84cf 0x25ec4b882910c86) (w 0x245447d88891bce 0xcec018866b0cd2 0xa0c0238039066a 0x11c70e8027024a)) (q (w 0x9c1418031024a 0x1b5444740398cee 0x18dc2a88362808f 0x7dc59887f508e6) (w 0xef46bd8a5d06fa 0xa6c48184d718ae 0x135c09040f983ba 0x337407c81c9114a))) (q (q (w 0x29746bb412181f2 0x7242cf84d703ee 0x29746bb847284cf 0x327c6bb8b308507) (w 0x99c66e436394ba 0x3e409082970522 0xe40138031024a 0x99c1bd83ba8073)) (q (w 0xe42b240f98392 0x328c66e40398062 0x98416d863a8243 0x3ec1df83bb0606) (w 0x12ba07dc32b0392 0xe407d832b0a5a 0x219a07dc027024a 0x3ec33b42678336)))))) (q (q (q (q (q (w 0x18c41ab8bde81f7 0x17742ef859d17de 0x2974104828307c2 0xea61bc837b0a4a) (w 0xa0c1218daf1cf5 0xed62d18d9b0566 0x2a3c0ae8e9f1579 0x1da0aec7e506be)) (q (w 0xacc6d58747150e 0x12842a88e7a80ef 0xed42ce815d00ee 0x3e41d483bb0772) (w 0x49407d8acb177e 0x1de01380390656 0x328c45282970add 0xe401880770242))) (q (q (w 0x67c5b74027804e 0xe441c685248073 0x741b5885c80ef 0x2564438892301f3) (w 0x3ee4ed88c3136a 0x263c45a894b01f1 0x3e648c8865133a 0x1c1a090c2910771)) (q (w 0x6f449e43a9823a 0x69441a43b5908e 0x6f4415442f8356 0x1bc3ff452d8356) (w 0xa541918d908aa3 0x75c1de83bb051e 0x4452e841c8adf 0x3400388b6883b)))) (q (q (q (w 0xa3c41645758022 0x19460d481a50ffe 0x19ee4cd8b7110e9 0xd7c5478d930605) (w 0xee41dd81e51b6e 0x6940cf88288d5f 0x20ac0d8884e8d93 0x18fc5f046c98d92)) (q (w 0xee414d81e48d9b 0x26dc04d46d58776 0xc0c6ca815c8137 0x25e20aec3b91b6e) (w 0x1fc378c8390a1a 0x3694241807c8e2b 0x383c6f383910522 0x2f84538894712de))) (q (q (w 0x3784334866b12e2 0xe3436a44838aca 0x9c2b284830646 0x75c71b471b8b4a) (w 0x379c39accdd0e3b 0x15d23b2c3930ebb 0x1fc3b245759322 0x1d9638d83230652)) (q (w 0x11e4412850d0ffd 0x1dae2d685af0de2 0x1de61dd81d719b9 0x1d9638d83930eca) (w 0xca439ac735114d 0x1d9438d83930646 0x1c6e38d83930ef2 0x19223b2c3271819))))) (q (q (q (q (w 0xa3c70a471b8e36 0x1f5e5988dec8f0f 0x25da3fbca871b56 0x30cc22f85550046) (w 0x251418e8d4912ce 0x15942418971115e 0x19a433586651c1e 0xee40c8856688bf)) (q (w 0x17fa2b3c3290776 0x7345b147fb87d6 0x6242d0845e904f 0x120a22fc5a5004e) (w 0x6ec40044838646 0x10d2429cdfd1052 0x1e1a42ac82d0362 0x3a5c03b485d8722))) (q (q (w 0x16942418bb70776 0x1de22f81970b3e 0xca45db882710a5 0x1694013845f00ee) (w 0x5c203bc71b156e 0x5c62d0859f0206 0x117e63b825f1749 0x200a241c07f0e69)) (q (w 0x234238dc8a70e3a 0x11e4162855b0e3a 0xb1629c85b10b5a 0x2782241c4830eb9) (w 0x20b239ac84d0a1a 0xc8c38e856f0a1a 0xc8c241456f865a 0x22bc03780488907)))) (q (q (w 0xf1c430888912f6 0x1e6c7028b9d0cd6 0x2b5401385ad0442 0x1bc23aec5390b4a) (w 0x209e2d280270cd6 0xcb4241875d8eba 0x22166f2896690d3 0x167467e43a38746)) (w 0x2dca445c5a51a8e 0xc7444ac839160a 0xe8c3da87410cd6 0x22d62d28027114b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,20771215915279992755492794126762762269),(17,1282437145588709876344517400990511179273355296),(19,1835161),(20,1103488573884522677),(24,46),(25,693282995252667918627511648273),(28,29319808829440772280672285),(32,7822338328240803946633),(34,1049431082355728518),(35,1008893187614048335),(36,480499473145944359174848778923432426545168),(39,626472924513770034453660074178),(42,1715924790516842528),(45,981863889644150815),(47,75264524651099022461124776),(53,1445708812874612768),(54,9334903783892463099962),(59,1139511317548761135),(60,842268248611438731),(62,9335147005213731684399),(65,963853889651286063),(67,1121529913448792245),(68,58639839069355527435075730),(69,623997044324307112237611688081),(73,8154397742013869195409),(77,1080962878159519856),(81,1058470170803519626),(83,534854176828936409132123234440),(84,282270278373146871828672757766),(87,15436611648),(94,9003105606937009922230),(95,69289822828910869351608530264234631194),(96,9335174030106943537182),(99,1116971880478531615),(106,1103480874954039442),(111,9298248970029465772060),(116,596758130264273693579135918225),(118,4665494015986939928317479913848982),(121,702614873418768417),(124,2810232852477547639485595339878653364701233183),(125,2810232856132924627894113990431679523796025375),(127,4888625278009009232078075929624730),(128,69823878640316193571020950),(129,1094475876803010707),(131,5111736730875826035725387250786460),(141,9335147005211651268781),(142,75264635291046463315312792),(143,9335079425928473149594),(144,1085473625686343853),(145,8670807483141770772639),(146,234),(147,1121528813870317752),(155,1103507265045233832),(158,8892393616198990168208),(164,1825580289944514897476308764278790),(167,7158165463545855164550),(169,1062978719843852474),(171,284755528881373903497283764250),(173,986391685037965471),(174,4624931665707395467672249250857105),(175,9298167939875755753626),(177,981886983952629915),(178,3383607),(182,79),(184,8965964399369474465951),(188,1121528812326428817),(191,76472675473257231524511897),(197,70124486732194071539032209),(202,7084252339176946802719),(224,15503745206),(226,1135039063264878779),(227,9298244509318241558704),(229,76473745663680668939780273),(232,15571148995),(233,106115020071065),(236,37783212025546253091168285),(244,9335174030110903369933),(246,4125806661722910743014263376384913609589063714),(247,873790146729820294),(248,873792345753075846),(249,873796743799586950),(250,124804368777350),(251,8670996634326120333471),(252,76473229028716674622398602),(253,873797843311214726),(260,107214464712872),(265,623993417178057513059625566343),(267,100066833784966),(268,126455112851590),(272,86871619526680),(273,16913350780),(276,104576031436796394391986205),(284,55617339971791980478447663),(286,1761310),(290,5111783787106126014170596113776812),(292,102266125508746),(293,128654404575370),(299,9335173996570026295343),(307,8264843959342521901073),(310,127008761127081),(312,1026919682966642856),(313,1049464069583937707),(315,810742502202261551),(317,9664315423),(320,16309420259),(321,581897711821190752562184437916),(323,1080969473349263407),(324,123616834470152191827386402),(325,93696068076206599713513494),(326,1966310),(337,131954281685136),(338,7084382990303103352984),(342,14757656497436332810258),(343,282280554095039643588122443794),(344,11289920815357093109778),(346,828762948898046099),(353,837769598330101906),(354,3925274191638684915907234265309701991276601376),(355,1117021362931564587),(356,127008761258150),(358,1589900968979234908),(360,1139516821147566234),(361,114859759342597481028821024),(376,9187577560622870315190),(377,76473708765689469166059693),(382,1121528813870309527),(386,29319808829428677921341469),(396,128653464518703),(398,6040436766),(400,2332704912893443004169322554933270),(412,6040182814),(418,1116998273120755879),(426,1139544862318100653),(429,1121528812863299737),(433,8670951598329846628490),(438,710652844971044110869247524896),(440,12765628834750780792858),(442,1966158),(443,188022327369750),(461,737310),(462,119857371365423),(463,9187564022332975931565),(465,86867459096623),(467,1139535513248047272),(468,626472924513693461712236642456),(469,9150404801458388541468),(474,8855301930079440609313),(480,8966203116541158547657),(481,1121528812326625449),(482,5111783787408652626005323712716967),(484,15705358563),(489,711654512695975969),(490,14794739153262386675778),(506,12027736546106405347334),(509,5132066197314388150353245138157755),(511,117661167575174),(512,9335151511563211907253),(513,1139539910891774106),(514,1116992768381034553),(520,124523196739434889154707464),(524,16712016041),(526,73450656238788712510881960),(532,2028466291749516073564784185065478),(534,9335151511563211866284),(535,864774697848676383),(536,133605830926517),(538,8412526040113757782044),(539,119860459298954),(540,128656552321162),(542,601709588374436761156476706863),(545,601704753445912548736354107530),(546,626470506330030850226552897681),(547,11806461178467179749408),(550,129207784546474),(554,53199082463666751790989448),(559,1094503917571096749),(560,69521204589670402100478086),(561,73450951463264434129682626),(568,29319845686869884500394006),(569,564566551271195428713596698780),(574,131951059804241),(576,8412728724089973784721),(577,477901681503798232056197259311),(579,100061598367774),(582,623994626214584624725548925072),(584,131956429430928),(585,702640713217089569),(587,1032515441575152628765896966170),(588,1139543212648243401),(589,1058449279075721355),(592,1058452027854921882),(593,1085473625686147217),(594,1139544862318485692),(595,12470512453668838203410),(599,1294480),(601,5050916748228279694518374927654944),(602,981902380739747986),(603,1139509673315147823),(604,9298244509318040518800),(605,1089990970954113170),(606,139102181204047),(609,76171477315282263801692328),(610,564557181837802967308845678678),(615,1139543211641249949),(619,869297544567718041),(622,981870485908709403),(625,12618090910408166268998),(631,119861331779735),(636,75264635322574957832405161),(639,76171219020334487710736585),(643,65289853400915678606860424),(645,1139516820744831129),(647,73148535320217816925634729),(648,10551929440373620023313),(650,8412692696941886718105),(652,9335174031210683580598),(654,8892357580805304238225),(657,76473487400253688167137481),(658,8412544060560386654376),(660,1094477526137757862),(662,711652310518341665),(665,1117015867454570648),(666,819754099772031030),(674,343045006045318078231598968338264335155368),(678,76171182131347188388020378),(680,684626311351885848),(687,5050916748228279694518374927663136),(690,1966127),(691,869298094457823391),(692,12886196288),(694,11806479192865622130720),(695,32071438949409711038495275890445656153),(698,981883686357368922),(700,139101979648157),(705,8412728729037172129949),(711,594278926230053349951089508488),(712,103),(713,66801195268999683409158331),(714,1085496718383227025),(723,15975317252734481530905),(724,37782289463144991374442527),(739,13651108587333000773682),(740,130307833077937),(742,16242262243),(743,16242229475),(744,1139547059864952989),(746,206716307021912),(754,107),(761,102265185230906),(768,1040455773099180166),(771,13282160193960348811304),(781,1080992019110232232),(782,74962293209726508034818248),(783,1117024664621220008),(785,26296202859679909463449626),(787,14020088509750865256508),(788,623997044361412295409798979800),(794,1085496717980573866),(797,71031365609387824506011807),(798,1121502422705299632),(802,10551974491763392094230),(804,105563719991343),(807,616566985757421325704538464401),(808,477899263356943534823896784927),(809,1080994218401956012),(810,623997044324487282064988283088),(811,1135039063399170220),(823,702630266581557309),(825,931027628072796158036596424736),(827,240),(828,76473265980763713637466300),(829,5030577370715277311384546957320214),(830,1121521114201645228),(839,647199),(842,1121529912375042229),(845,9187573052623585460403),(853,13872496542212319518776),(854,5111783787105978287095069350920361),(855,310374741437821051600680690716158238883992),(856,2515308503280075497729613917339700),(857,9335174031210683621558),(868,711654513232846881),(869,1117027414004367540),(870,9335137998015349399721),(871,1135043461982617780),(874,596754805902741702082668232856),(887,131951596265496),(888,1116976276981882958),(901,14351864145614343323654),(902,4464580488031405129753),(903,1116992773347090489),(904,14315123789751604543522),(905,2312442300355490579888528234397714),(906,9150269661035584938015),(907,15089733908562725388294),(908,1085497268072161446),(909,477901681319263231827064897552),(910,869298093786636433),(911,3547451),(912,3285257),(913,1089970077414260850),(917,3514649),(918,3547417),(919,138546786983967),(921,7583834161),(922,9298275989428407902297),(923,15705047104),(924,3383583),(927,3514655),(928,3547423),(929,8265010643666361106462),(930,1085473625417687185),(931,963869287847886934),(932,1044962122311057576),(933,1139547611231617208),(934,3186995),(935,138549069316143),(936,8929061901822569136274),(937,1116998270905163831),(939,3449143),(941,3547447),(942,5111781294600586981273480422875168),(943,1121528814205984976),(946,1139547609419407541),(947,711649014735487006),(949,106394622395774242019573792),(952,3547457),(953,247607957051759260403119677458),(954,2028448957264014187361744988487686),(955,3187015),(956,7121289990347506819119),(957,139104060121269),(958,9187505488733838868674),(959,15052993570294320398402),(960,1035908187906162790),(961,1139544861915447469),(962,130304678666394),(963,869298093786652817),(964,2064508),(965,262466865186225991416331452422),(966,1085496716772614289),(968,2810177),(970,284755528881373903497283764246),(971,3514711),(973,102265185058863),(974,1026942225639678146),(975,2842911),(977,3514715),(979,71637525804319498481320090),(980,702641815480746012),(984,8560329705974532849858),(985,15704752156),(987,1053922586415644778),(988,9298280542513911234761),(990,596758131887771846590951170242),(991,1090000867430719627),(992,1121523315305275561),(993,309521583664748077786442694688),(994,1139547610493149365),(995,1139547609419653304),(996,623996742166823858302160109778),(997,26296350451642499535708185),(998,8966176069101918019757),(999,3383667),(1000,3416435),(1001,3449203),(1003,626466575771405937512113602728),(1004,1121523865061040297),(1005,1139543212648169648),(1006,69823509818040105039192202),(1008,1139539913106481325),(1009,96718234826095207838384153),(1010,101167352135815),(1011,1139547609687875765),(1014,12618009843415447429145),(1015,837771247530205330),(1017,837768498281513018),(1018,1026919683100868776),(1019,626455997486016870419141066920),(1020,9335174030111171870889),(1021,127558852329543),(1022,1121530462130938039),(1026,6715326495140123959319),(1027,11806208973589243494429),(1028,68915671624575129729958038),(1030,981871590655615111),(1032,995398333932773533),(1033,1085489020191482032),(1040,9335119933581074186256),(1041,2810231486197301187178802644887644490938187793),(1043,136345952133167),(1046,810742502202212376),(1053,963870386016215063),(1064,10200932376),(1065,702645114417979425),(1066,564555065922452715532454731809),(1070,1139516820207952017),(1076,2810156624242752367552225542144652817513963552),(1084,626472923480504640305651679401),(1085,128654404575387),(1086,1294366),(1090,6040502350),(1093,1116976276981891161),(1096,1139544860908757149),(1098,5801229708097317846235003473887263),(1104,8929070911221921120426),(1105,9297861643417470869534),(1106,874041888615964326738417541152),(1107,810742502202261534),(1108,1121528813870096557),(1109,864771402066083904),(1110,539798683541831705747122258066),(1112,80273610948686),(1113,14315123807345938333762),(1114,874041888615964296501847777312),(1115,981864992377716826),(1117,1008886590141939808),(1120,4464634531228745654297),(1122,86441553801710807428620317),(1124,133605831188693),(1126,133605831123122),(1128,1135006073687965820),(1130,9003105606939157643476),(1138,3579060207452397232153),(1139,626472924218563573681246240962),(1140,869297544769151130),(1143,9187523510829668040886),(1144,76171514204266814009647305),(1150,1008885483583037465),(1154,15436529718),(1155,15704965174),(1166,9298276039463032750258),(1168,15704997946),(1178,12953329817),(1188,878289348310679638),(1193,1876182),(1198,599228870083415966316790931488),(1201,702640709861367836),(1217,7121285487298574753916),(1218,15436791894),(1236,846824135148410040490903928854),(1247,76171477310752275358351477),(1248,12987052816778924843040),(1250,1917158),(1251,2629919),(1255,1966314),(1256,16912728188),(1260,1966187),(1265,1445708812606111776),(1266,1445673074652561430),(1267,2842945),(1268,9150666047626010296409),(1269,10551947470165694996502),(1270,10603585566),(1271,1292568830941724704),(1272,102816283074587),(1273,3449209),(1275,36574286156377732283760672),(1276,1094503917638443206),(1277,29319698112917294823981078),(1278,8265136760399987286172),(1279,36574286124865180886564896),(1281,26599578080272879938953242),(1282,105562780467247),(1284,3383611),(1285,1589803657770450970),(1287,1139544862049927341),(1288,15839617219),(1289,100615380738099),(1290,614091710584585833374241325254),(1291,1139539913106366621),(1293,8855419025868775497821),(1294,792347517355601883927392223264),(1297,8965991420966902775942),(1301,76171255841691364416479264),(1302,139104596893867),(1303,19647258443765338347929626),(1304,9335137998014946607249),(1305,8154325639884241059904),(1306,1139543212648366288),(1308,1139547611231568050),(1309,10588976081698453446681),(1310,309521584070576447957808676896),(1311,1139513522008596634),(1312,3514721),(1315,1085473625417785504),(1317,106394364519677170971017248),(1319,3383643),(1320,29319845736440270149992480),(1321,2842939),(1322,3416379),(1323,1121529911972421813),(1324,37783211917454912755327005),(1326,124806650757288),(1327,9335079445721964413122),(1328,1139531664957218976),(1332,2810167),(1333,1292563883072208918),(1334,16980418780),(1335,3449175),(1336,139104932995265),(1337,3383639),(1338,3088727),(1339,871585959133831136440144814112),(1341,9335079443522806939842),(1342,2892119),(1343,3416445),(1344,9187573042176412975271),(1345,9150593972441799458873),(1347,16980418748),(1348,16107421726),(1349,869297544769192109),(1350,133606032556210),(1353,1121502422705283232),(1354,1139547611231699122),(1355,1094504467595583658),(1356,3416411),(1357,2842967),(1358,12765664863547799822362),(1359,9335137992517120303182),(1360,1139547611231748312),(1361,1139543210634641553),(1362,1121502422705299616),(1363,1085473625686253728),(1364,1139543209829310624),(1365,16108011715),(1366,15436333086),(1367,15704768542),(1368,1134992872366907451),(1369,8929061886975671803965),(1370,12765709898993713274909),(1372,1572928),(1373,15503745190),(1375,1117027414004408500),(1376,16309330130),(1377,8892344050212528251041),(1378,74962293209726508034556072),(1379,869297544702107818),(1380,16711983288),(1382,132505715417264),(1383,842273746773524627),(1384,113),(1385,15705309280),(1386,1135030266030686301),(1387,129206173802669),(1388,74960522106096258035064984),(1389,11806208971939372072977),(1390,3039547),(1393,29319661219450040407744537),(1394,1670866251771428886),(1395,103366643761203),(1396,1135037413930401964),(1397,102816753819802),(1398,3121529),(1399,1855518784631537696),(1400,74960522106096258303393944),(1401,2028404384168011861222355525255174),(1402,13872496542762679066649),(1403,1134993975838105647),(1406,869297544769216672),(1409,842273747780214938),(1410,837756402579128347),(1412,129207784136843),(1413,74961665682618988334882871),(1414,106694787779266664047435808),(1415,1139543212648317098),(1416,139102985822269),(1417,1139544862318485724),(1418,1116999922856960055),(1419,1049439880529387670),(1420,309519768837001462063827255318),(1422,139104060407989),(1423,11585073225236054728730),(1424,1085473625686335657),(1426,1085497268072218825),(1427,1134992874514653275),(1428,1134973634403524686),(1429,1139544860908855483),(1430,9187573055923462873301),(1431,1080969476101775532),(1432,1026919682631098536),(1433,8412710712439907877058),(1435,1139547609419391129),(1436,7084401006900703273116),(1437,9187505493132019597506),(1438,1026942225236975816),(1439,10551785325185745502233),(1440,13872496542762007986201),(1441,75264635363109006095352008),(1442,1121515066820534441),(1443,8486326530505945825414),(1444,1035928531555762310),(1445,106115020226720),(1446,1080970025589014672),(1447,8892357587952331268290),(1448,9298280542513307254996),(1449,1094477526070509718),(1450,1094477526070542490),(1451,869297544030929050),(1452,139104060407869),(1453,1094503917571219657),(1456,29319845722916825407553568),(1458,1121529913046376658),(1459,1121530462063894697),(1460,136905573990569),(1461,76473745663672971553325268),(1462,16643981343),(1464,29319808829410534100279318),(1465,10551929440923711389721),(1466,1094498968359362743),(1467,264946977058585753522872246294),(1468,127007620407462),(1470,1008911880251637793),(1471,819742551074037814),(1472,1085497268139204777),(1473,1121528813870252208),(1474,29319698144468883111936022),(1475,869298094524833945),(1476,8412728726838417309849),(1478,7626978365443625745080110658355225),(1480,134702725243050),(1481,10551803340134145040406),(1482,1884207),(1483,5756068777307792465944),(1485,1562802403186245664),(1486,29319845736440270149648410),(1487,1099011914909311159),(1489,1544765462205054998),(1490,1094504467595583690),(1491,1040432681274515591),(1492,9335137974920840192145),(1493,626470506330048875623198916802),(1494,1085497267401105584),(1495,16926990841650492131721238),(1496,188591443240198350519612312467654552942377415793066118),(1497,8966176093294126874824),(1499,1139516820946149533),(1500,1139540462862213293),(1501,1094478076094898330),(1502,103366643630131),(1504,710650428004830577800832614425),(1506,1589839395724034140),(1507,76473450479740094625972418),(1508,119311374540951),(1509,10551929453568162258970),(1510,1085495067505270953),(1511,1121529911972389045),(1513,851282596369686674),(1514,132506990485680),(1515,1085481872359006368),(1516,1013416031648415897),(1517,128657490919471),(1518,869298093987979421),(1519,1035929081647349928),(1520,1085497268072095913),(1522,869295345343209638),(1523,1121523315976634537),(1524,1139547611231781084),(1525,1121529913046130869),(1526,11806461196059701379097),(1527,8560329705974331408578),(1529,1044962120431968425),(1530,1121530463808970968),(1532,1121523315305160857),(1534,5111783787408652626005323712725159),(1535,12765561280205473407007),(1536,9298276039463033012434),(1537,626472622208523650349258932401),(1538,12618090910408166268950),(1540,1085497266528428203),(1541,309521584070535900715876286496),(1542,1139547609419415733),(1543,11437373169657520209951),(1544,1139544312226996437),(1545,1139547609687883957),(1546,1697892797673570336),(1547,9335169527061367455961),(1548,9335079443521531822237),(1549,5132046388157954950503711359869073),(1550,106114683740217),(1551,869297544366366874),(1552,869297544366383261),(1553,36573843362462369216593952),(1554,596758433233301074223644999712),(1555,12765628834750780817487),(1556,626472924513747514806054297794),(1558,134156726722611),(1559,127558852591655),(1560,1062978719844114637),(1561,1139543212648267957),(1562,1139544311153000629),(1563,75264635322574957228515506),(1564,1139540462862344379),(1566,1139544312226742453),(1567,2332704912893443004169322554933273),(1568,1121523865061171369),(1569,8855306451275012636816),(1570,1562797455048327190),(1571,299616249518986732073845473305),(1572,1670886045396910106),(1573,1292583676697788442),(1575,1085495067505336465),(1576,76171292834334579537576138),(1577,76473745654662473696542925),(1578,12617969311018800898073),(1579,1085473625619144864),(1580,9335169527061367455956),(1581,3039579),(1582,1139544311555875029),(1583,1139544858761240749),(1584,1135041812513890484),(1585,623997044361371742119478616244),(1586,12765561280206010277917),(1587,116009685147786),(1588,37783175050993312446734415),(1589,8892357563211104788625),(1590,12214255663),(1592,37782510927659966457446429),(1593,9298280541963685331113),(1594,1139541008456212510),(1595,1094503917571096746),(1596,14020088505352482938909),(1598,4464548965583463874585),(1602,819734302320672799),(1604,1490998),(1605,12765556771658379354138),(1606,133605831155925),(1607,16107618358),(1608,1094503917571219669),(1609,1139544860908757171),(1611,9335115457474271305909),(1612,616566986015765833424005963970),(1613,1585388571379564576),(1614,1094478076094881962),(1615,1058470171877130378),(1618,869295895300276381),(1620,864790096045736000),(1621,869295894964723857),(1622,103366643761299),(1623,1085497266528559277),(1625,1103514961828012178),(1626,571996609764109550677930729494),(1628,873796744135131270),(1629,8966135548799832473746),(1630,1040455772025569414),(1631,8892267485169968095368),(1634,76473561110659443088392348),(1635,111829918476942290041921591),(1636,15369437304),(1637,11437499272096421175334),(1639,123154966773807),(1640,67706967066798643294625839),(1641,1121528813870399654),(1642,9335174031210079281335),(1643,1121528814205796553),(1644,16107962464),(1645,1008893184392683567),(1646,10604380207),(1647,79170072076319),(1648,86871082909743),(1649,12617969311018801094687),(1650,72846525446946367144100034),(1651,9298244509318241452204),(1652,36574286124867380446691360),(1653,12765628834200420999194),(1654,1094503917571063974),(1655,1094503917638443174),(1656,102816753819818),(1657,76473487157030168680571050),(1658,995415378779332754),(1660,1139539913509134509),(1661,702645111263445025),(1663,72846340947976033335263408),(1664,981870484633411611),(1665,1139543212648366256),(1667,819734302320672815),(1668,1135026963334570077),(1669,119856431841327),(1670,1135040155125456974),(1671,1139547611231781052),(1672,1121502421899878560),(1673,123709286932626),(1675,1008923428546740368),(1678,12987016787981905813536),(1679,8892141388778314014750),(1680,134705611301043),(1681,1139516821147680944),(1682,1062978719843827884),(1684,1121528814205984944),(1685,8043744303020015943879),(1686,36574286156395326550442016),(1687,76171477315281164491440278),(1688,8892393620597372297385),(1689,56221839824645732097507474),(1690,9187577560622870315189),(1691,9335174003719671251113),(1693,9335137965575863779358),(1694,1121502422369714342),(1695,9150422813659485626426),(1696,57493593705626474551430957115814404125),(1697,1121523865061171383),(1698,1117015863091470423),(1699,1117015867252736089),(1700,963853889651286094),(1701,1103483076057931942),(1703,15828256725347812728861),(1704,7121294485151041167390),(1705,626464157735231702525732356240),(1706,8892199937224012447774),(1707,1062978719844090060),(1708,8560298174177856389209),(1709,1121522216330772632),(1711,7121262966551994310710),(1712,65288783476248604570755208),(1714,1067476271016509584),(1715,67707852749232456374354064),(1716,1008925627905581208),(1717,1139516820879220912),(1718,1134986279256858705),(1719,139104127549536),(1720,869298094457921712),(1721,119860794843274),(1722,1058471821681836236),(1724,15772459226),(1725,16175112368),(1726,1135033558256771143),(1727,7084252339176946802713),(1728,9150666051479267508390),(1730,869295895300268189),(1731,1121530463808970936),(1732,1121523863249158325),(1734,9187523484988258820246),(1735,9298240006267967209642),(1738,846779546229465235),(1739,8633945524040772264114),(1740,9335137998014611202235),(1744,810742502201352223),(1745,13651113095330339184727),(1746,76473708765689468830515373),(1747,8707921674059747000488),(1748,309521584070549423607439925273),(1749,8412557571359201657000),(1750,564559297457987292910505246854),(1751,65893947393870761792094364),(1752,103367400738063698075312153),(1753,76171514217785310546690228),(1754,68915671624569631903293594),(1756,1094478076094898346),(1757,1094477526137757831),(1758,68915671629080378624761991),(1759,9335169527061367193780),(1760,103367622207080622914215958),(1761,5132063722038993922395282962063532),(1762,136903225057464),(1764,828762948696760467),(1765,968375087236792467),(1766,69823878640316744065187990),(1767,5111783787408689352836095596200105),(1768,9298280542513306992820),(1769,76171514204268461733347497),(1770,1013416031379914905),(1771,1013416030842986649),(1772,11437499272096421175318),(1773,1139543211641364653),(1774,616567892008974100318041473176),(1775,1053941280395296874),(1776,16980484143),(1779,98967590600782),(1782,1139516821147631786),(1784,128654941454504),(1785,9187564043226314096808),(1786,1008905284121591904),(1788,1139544861982597307),(1789,1139547611231748280),(1791,16242262130),(1792,15704719384),(1793,16644915320),(1794,711654509138894875),(1795,6862891406993494630427),(1796,7896044219949998620695),(1797,1035926881885814886),(1798,1139516820946329760),(1799,1916975),(1800,981891933634019483),(1801,11437373169657520111647),(1803,981863889644412975),(1804,1139544311555645621),(1806,123155906297903),(1807,11806208974138932191257),(1809,1135039063398908045),(1810,1121523315305357481),(1811,15033172015),(1812,1835104),(1813,41875225666782005104206695762565955729),(1814,2072813),(1815,16711983320),(1818,1099011913835569335),(1823,117658348077103),(1824,1139543212647907409),(1825,1085497267669303441),(1826,1013428677374115933),(1827,8966135553199758000274),(1828,616567590700032066023480500418),(1829,1121502422235340957),(1830,11437274089915626496022),(1832,9335137998015349260457),(1834,1013430876397371481),(1835,626470506366924345523415040176),(1836,7674750854956036858001),(1837,12765583798204147130397),(1839,42041886293348810070098561461151539345),(1840,1139543212648267893),(1841,1139547611231649980),(1842,1013416031648391321),(1843,13023919262985399754778),(1844,14362001455),(1845,1753174),(1847,72846193342493847952310448),(1849,7896026205551489368087),(1850,2028404384168122559704495900844050),(1852,117657408553007),(1853,129206173704365),(1854,626472924476817976968210743453),(1855,1085497268072161425),(1856,1085494517279621265),(1858,103916131229862),(1862,16912449583),(1863,9298276025712023183453),(1866,13651113095329869389874),(1867,1139536614840287388),(1869,1053968766440915078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fe57b807f1145 0x230e430856b12f5 0x233e2d688bf917e 0x21a44458483116a) (w 0x120e19685a5004e 0x6c40dd871b109d 0x65c1de86511056 0x169401383230906)) (q (w 0x16b42ad8d6c8907 0x167440b48698b62 0x11e644284791032 0x21c23bcc4830ef1) (w 0x230a475c9db0ad6 0x3522476c5ad00fe 0x23b647688f380fe 0x240e27085a5004e))) (q (q (w 0x222444c88a31a39 0x240c1d1492f913e 0x2b5407c43a3925e 0xe8e45a83a281f3) (w 0x25ec1b5836d13d5 0x24bc03f879b10c2 0xb7c18180d9164e 0x209c71787fd0a4a)) (q (w 0x240e59385ad09fa 0x21844bd88af0091 0x2fc453404980fe 0xf1c024889f109e) (w 0x8843cd8e050a7a 0x1eac52787ad164e 0x20414783a31206 0x65c3bc86d503ca)))) (q (q (q (w 0x9c24183bb0772 0x11f42d840498b4a 0xee414a8cdc817f 0x12602482218652) (w 0x230c0ae8477136d 0x16942d885ad15aa 0xee414d83bb03ae 0x5760ae86ae8747)) (q (w 0xe8c27e888b1c5e 0x16940138cdd03ae 0x1cd21d1c3bb0092 0x26da1e3c76b0ab6) (w 0x2c9c357896f1a3a 0x14e466e81d70536 0x1242d280270746 0x262a1d1c3b90776))) (q (q (w 0x3fa241c84d0a06 0x207440440ff9af6 0xbec07f82911046 0x29dc2d1815506be) (w 0x169405f847909c2 0x16c4237832d0646 0x3fe14d809a817f 0x20438e8da10e35)) (q (w 0x3fe14780fe8103 0x16b405f8081117d 0x1242d280271116 0x2fe1d1832d0646) (w 0x25ea1e3c3c710d1 0x16b4593855b058a 0x20340228090858b 0x1a0c239878504d6))))) (q (q (q (q (w 0x3fc2378c4f1af6 0x2c9c68e85af13d2 0xf1c162856f0de2 0x169401380bf0a72) (w 0xe8c19683230092 0x75c013815c808b 0x1fc4b740bf8776 0x169466e80bf1126)) (q (w 0x5762508e0e817f 0x12405f83230101 0x38c442408199ba 0xb160c6807f1072) (w 0x9dc0ae813513da 0xc8c3a085a5004e 0x12402287b5017e 0x90c321863282bb))) (q (q (w 0x14fc2138e0f0aca 0x2c9c03f88610276 0x2040ae827713da 0x2fc19187ab149e) (w 0x1161108049008a 0x229c0dd828f1005 0xc8c19486511056 0x1140cb83bb077a)) (q (w 0x10e2022c5a5004e 0x2cc32b85531a4a 0x4741f184cb0016 0x13cc29885a3021a) (w 0x1b942f88d870c1e 0xc0c5ef87e50ffa 0x80c16d82e91d0a 0x352446185ac8093)))) (q (q (q (w 0x9c2ce88ec8103 0x169407c40bf8b4a 0x228c52540bf817e 0x229405f889f125e) (w 0x9841c785a5004e 0x1c5a05fc04504d2 0x1dfc03a807b014a 0xdb4284801d0c8a)) (q (w 0x22bc4a2891510c2 0x11ec4bd896d1072 0x1a0c49780fb1a3a 0x16b42d7846f0812) (w 0x7659385a5004e 0x8fc2138ad70631 0x1e6c70283530a7e 0x1ed43d5871f149e))) (q (q (w 0x9a405f8b27003a 0x124292838f04c2 0xd942d280271592 0x222c467401d808a) (w 0x1d62d280270093 0x1d459388270b59 0x1e6c4f589ec80eb 0x1d43da88b50e82)) (q (w 0xe2c16d830301b2 0x22d40244075808a 0xe3c3ae85a5004e 0x7403a804984ee) (w 0x28f44dd401d808a 0x33245cf856b0a1a 0x20b452e85e110d6 0xdf41bd852511a2)))))) (q (q (q (q (q (w 0x1694013801d06f2 0x9da00ec04506ca 0xc8c196804906f6 0x20b200ec045003a) (w 0xe2c6a8838f034a 0x1694013801d0d92 0x13cc58b401d808a 0x12619487fd0dca)) (q (w 0x1d614a81d7077d 0x1ee00e832919ba 0x894118852918c5 0x23aa052c32903fe) (w 0x16c423b846f0786 0x1592040c0810b5a 0xb1409a815f0d5a 0x9c04087b50e82))) (q (q (w 0xe843a183290402 0x740fe81ff00f6 0x23cc2ce80450b4a 0xe843a180270b3a) (w 0x740fe81ff00f6 0x25a2040c0450b4a 0x1d0c04080bf80fe 0x7f40ff807b0742)) (q (w 0x20602285a5003a 0x21dc4bd822913a9 0x2c9c39d836d1532 0x1fc09d886081f3) (w 0x34842a680f9031a 0xc0406c835706b2 0x350c1e1822b060e 0x16bc27e846f1c4a)))) (q (q (q (w 0x1d0c19483650b5a 0x1140fe81ff0742 0x168c024807b164e 0x742d280810a72) (w 0xf3c5ba8c6281f3 0x7fc356861507a2 0x3ee194820103fa 0x1eb453f86f70e5d)) (q (w 0x168c02486a701f2 0xd940408539164e 0x7fc03d83a10e86 0x1142d2801d03fa) (w 0x222c03d88ce8093 0x169401380490a72 0x8dc33582388103 0xca437c86391702))) (q (q (w 0xd9414b83bf03ca 0x22fc3d68a7f0652 0x7403d80810e9e 0x15942d28027008a) (w 0x19ec5b880de8103 0x8ac183852901b2 0x1bdc37c86391702 0x16b43d68a7f0652)) (q (w 0x2fc39785a515aa 0x7f40ff83a10e86 0x12403d8081003a 0x1c542d2804506ca) (w 0x7fc1d08743004e 0x124022801d03fa 0x27a2022c07b0b4a 0x16b42d786f108ee))))) (q (q (q (q (w 0x1142b240498b4a 0x6a40dd882a808b 0x200c0d287fe80f7 0x1b2403a807b80f6) (w 0x9c00e8329008a 0xe3c292401d8b4a 0xcb456483bb1b0a 0x12e429240458386)) (q (w 0xdf41c780ff0c76 0x70c1dd8d85077e 0x19ac4b440758cda 0x379a05fc59f0103) (w 0xef414880df8cd6 0x18ec21e89be81f3 0x3e41b2838f0dee 0x156c2d687ad14fe))) (q (q (w 0x351c0e180bf1d1a 0x2fe2d085a5004e 0xaf43a3895d11a1 0xc8c05f8c2118ae) (w 0x9c0228d4700ea 0x70c2d0859f0b4a 0xca45234045803a 0x740e18045017f)) (q (w 0x28ac4c240458aca 0x149416f82b71b0e 0x18f40c882910606 0x2b242d0859f0776) (w 0x73424740f9865a 0xe8413083bf0d06 0x41c29882db07c6 0x1ff43728d87083e)))) (q (q (q (w 0x1bdc37c86a70c72 0x41a07fc365065a 0x109c4ea89df18ee 0xdc424e82a70476) (w 0x31941a883530a7e 0x262c43b897b027e 0x3e41b280ff1252 0x1c7c5278a7f0102)) (q (w 0x16b43da87ab0f5a 0x11456a85a1004e 0x742cf832d0b4a 0x3e628188428103) (w 0x168401380830101 0xeea040c01d0b4a 0x149418183790322 0x2b24040839f1b56))) (q (q (w 0x39a2040c01d065a 0x48c25c40ff9456 0xa4418182b70986 0xeec1dc8191039a) (w 0xf7c1f1848c82bb 0x17c42a284b50536 0xba408385cb0d42 0x80c16d8e850862)) (q (w 0x41e08185a10b3e 0x96c5628a971c1d 0x814130815f84d2 0x3fc0ae81070742) (w 0x168401380811a8e 0x742cf85a5008a 0xde42ed800c820f 0x5c42218a8b1c8e))))))) (q (q (q (q (q (q (w 0x16842cf8103057a 0x9c6a380ff020e 0x167c2d085a50102 0x254c2614107803a) (w 0x190c09e845e82bb 0x19a43358e0f12e2 0x9c6a380ff0f0e 0x167c14885a10b4a)) (q (w 0xa44102815f003a 0x3fc083832302ba 0x2042d280271a8e 0x159400e859f0b42) (w 0x63c4748dcc8103 0xaf45fe41078322 0x64408383070606 0x7fc07d80a51a22))) (q (q (w 0x2ec207dc3290402 0xaf46dd844302b2 0x3ec6a380ff0206 0x7f419485670742) (w 0x9c022808103fe 0x742d0859f0b4a 0x214c14d8564808b 0x26e32e809a8103)) (q (w 0x16946c280751bce 0x20e40d8886080eb 0x98403a808081f7 0x1140cb83bb077e) (w 0x1d600e85a5004e 0x159414881231c1d 0x383a040c197077a 0x19ac07d40ff8c76)))) (q (q (q (w 0x169401380ff071e 0x6c443840818102 0x3ec32e80ff908e 0x1d419180808207) (w 0xd8203ac045003a 0x1e1c12c88530296 0xeec1de832301be 0x6c44354081832e)) (q (w 0xdec06fc855105a 0x1d4040837d06f2 0x11400e85a5004e 0xefc14b8564803b) (w 0x1140cb801d0652 0x14c200ec0771572 0x33243fa40458d8a 0x1de0eb84a280eb))) (q (q (w 0x14c2040c7f51529 0x37ec3a58c8d0c32 0x48e10182f2820f 0x7209ec37b0f99) (w 0x1fc5824159874a 0x51c4ce415d831a 0x4240fa415f9252 0x7fc2874171820a)) (q (w 0x8a61598d968443 0x8e619481ff1b9d 0x2d22090c3910241 0x36b213bc7f5000e) (w 0xb160068209000e 0x1e0a179cc5f0859 0x8946d543198722 0x2a1c6918303060e))))) (q (q (q (q (w 0xca413b435986fe 0xdb63068ce684ef 0xe2e00881ef1a79 0x2112150c2650541) (w 0x3d415a43a18cca 0xad6038882481eb 0xe8e5c989eb10c9 0x261a1e1c86b0869)) (q (w 0x218a1e3c8470a06 0x2a9a204c8290a06 0x1cc4bc438f871e 0x9ac7114435904a) (w 0x10f617788048873 0x1b203cc15100f1 0xf8427f406d8712 0x117e00789488887))) (q (q (w 0x1ef2091ca710245 0xc9c6c6447987ca 0x123605a8d9488f7 0x17a247c1ff1ba5) (w 0x19ac12b405f8c2a 0x1e603c81f884af 0x8e2074c29301d1 0x35ec56241f994e2)) (q (w 0x12861f088f08473 0x21e225cc2031b49 0x1f470744c38662 0x22e0fe808a80fb) (w 0xf12279c2050c9d 0x29c435643c59592 0x9166bd824489ff 0x117a284c5cb0d39)))) (q (q (q (w 0xf6423c445f8026 0x3a61c280e888f3 0x130a250c41b0941 0x35ec73744c383fe) (w 0x13ce14984f28a1f 0x31c2294c19f16e1 0x80427f4545836e 0x15361ef8d1689ff)) (q (w 0x2cc22a9c37b0f0d 0x1fd43eb456784be 0x15be12c824a8ad7 0xd6231dc3231c19) (w 0x9de1bf8a8704ee 0x2e4a1acc57111a9 0xdac3e5463d81c6 0x193e1e7869c8c8b))) (q (q (w 0x20aa328c1a11001 0x664438467b972e 0x6645c946ad9132 0x19ec0cc86508d5f) (w 0x1b561488de68ca3 0x1d4003800d0715 0x1b441bc80a50412 0x1d6130832d1592)) (q (w 0xb6c174805f0dc9 0x9a46c7405f865a 0x440f78600814b 0x7be1048007001a) (w 0x9643fb438b94ba 0x18ec1bf8db9077a 0x21b409f89928def 0xf9c1ac8a6c8e2b)))))) (q (q (q (q (q (w 0x196c4d143598bc2 0x140448d43e7934e 0x4156471b922e 0x226431e88708003) (w 0x29fc63c42ad908e 0x268c333896a8e3b 0x2734333897a8e5f 0x206c133888e8e6b)) (q (w 0xab4491426787a6 0x1ab442342ad930e 0x1ab60cc886687a7 0x31923a1c55b1325) (w 0x28245278351185a 0xdac09c83508e8f 0x21240cc88728ebb 0x1de61918ca48ed7))) (q (q (w 0x389a3c1cb950061 0x1a7a3c2c03102b2 0x1c1452e85df0fea 0x6b440147878632) (w 0x1946328867b109e 0x20b41e18199114d 0x222233dc651051e 0x1c43ff479b912a)) (q (w 0x300c19486f68f7b 0x18ec1bf83bd0776 0x1f5e15d8dca8f9b 0x220a3fbc3eb11c9) (w 0x203a296c42f0a5a 0x196c49e48018376 0x2d1c5a9465b9272 0x1543134803857a)))) (q (q (q (w 0x15743ca40558ab6 0x201618f88488c4f 0x220a404c8011069 0xf40064195832a) (w 0x208e25486a0903b 0x1ebc3b889f30ce5 0x19c461146738f6a 0x19c633985b10cea)) (q (w 0x6540db81ab109d 0x24b40d58888832b 0x22ac0d58766836f 0xfc61f889768ce7) (w 0x19d64c9866911c1 0x27222e3c49d0b8d 0xfc660284e707e2 0x10da3d7c36900a9))) (q (q (w 0x1c0472b48258896 0x210e16f8c92904f 0x2e605c80bb0d49 0x1ffe0df81bd0ffd) (w 0x215644b83711111 0x203a434c8c90b15 0x6d6249885b036a 0x124e44981ab126d)) (q (w 0xd4243bc66712f1 0x1dbc3b183af1426 0x21de43b89ca90f3 0x208a445c1a31071) (w 0x12c435248238d76 0x177c33f48a3857e 0x1d7448a48a58bba 0x2c7a3aec88910c2))))) (q (q (q (q (w 0x10f473948ab95ba 0x22fe1318068916b 0x1b9c5b482a50d3d 0x233e30487b0854b) (w 0x18242fc822518e5 0x256c1f448d19be6 0x4c65d48e9936e 0x35a475c3d1079e)) (q (w 0x35e095813105c6 0x23da171c63f1aad 0x2ddc45b48ed8ea6 0x4243b387b71162) (w 0x198c43747b781b2 0x1c60388818916f 0x1e7c40cc1470a79 0xda463e48f193d6))) (q (q (w 0x20fc47e888e91e7 0x6dc4b5407b80f6 0x26940d5893a836f 0x205247ec87d0cc6) (w 0x6fe4b5892d037e 0x2192481c7a310f1 0x220a48bc88d033a 0x24be42d88350332)) (q (w 0x21124a4c1a31051 0xeca4a5c93b037a 0x198c4ab495993ce 0x3844f2495d928e) (w 0x3384018497d9c3e 0x26c62ed8d749317 0x206a4dbc6b917e9 0x6e63ff883f0372)))) (q (q (q (w 0x25a23ffc2971a21 0x21a24ddc9950cc6 0x21a623185cb08ae 0x1e0a409c4511025) (w 0x21a62cc812510d2 0x18724c5c29b1315 0x11824dfc45108ae 0xb0a4e1c005016a)) (q (w 0x19744b449c98962 0x2d43f749cd932e 0x1fbe7178b42816b 0x1a72049c4510125) (w 0x27224eac6e30bde 0x1b9c34e869f066e 0x2d1468847fd8ffa 0x19744ed49c9867a))) (q (q (w 0x6744a449db92f6 0x225e61388969293 0x2ffa4efc65d132d 0x20524f0c1ab1736) (w 0x27964968889034e 0x176c10085dd0e91 0x252e4a589a493cf 0x25ac4b48e5b10c1)) (q (w 0x219c0ce888e93d3 0x225a0cac1951266 0x166401348979032 0x27d6535818c93db) (w 0x2f52500c0270a59 0x31742c64a078c7e 0x283623185cb08ae 0x269a509c8690e5e)))))))) (q (q (q (q (q (q (q (w 0x1cbc4b583c10cba 0x16644d08a131832 0x27f2509c12510d2 0xa9c50549fd87ba) (w 0x19e441185af06ca 0x26fc30e858d08de 0x16944fe85550c7e 0x16945068e05051a)) (q (w 0x3a5c2d0867510d2 0x282e2d28869141a 0x1eac52788191399 0x1fd416e812f0092) (w 0xd14211849509ee 0x27e4284869f0456 0xfdc32386fb0592 0x118c2e5887d0782))) (q (q (w 0x161c1f485a10aaa 0x284c50585891362 0x2972024c869024a 0x1243c1412f8d7a) (w 0xb7601f8d608093 0x16642d08a011425 0x202449940498092 0x1d1c57741b98372)) (q (w 0x24cc4338e0506ce 0x28e21a2c195131a 0xd0a05ac4f7016a 0x133466282e1004e) (w 0x166405e85ef09f6 0x108e4ea84fa817b 0xebc4f488971261 0x1ed43d58771149e)))) (q (q (q (w 0x984049847d0b5e 0x163466283650732 0x79c2118495099a 0xd1405e86950666) (w 0x2da437185550c12 0x1d2c05a830b0d6a 0x16842cc81950692 0x1fd413088128127)) (q (w 0x1a7c2c68cc505b2 0x24c1e487ef18ba 0x2da4717874b13fa 0x273a049c5990d6a) (w 0x38bc0498c190c26 0x21a402486b50dc6 0x112c59e80ec8127 0x343c3bd8da715ae))) (q (q (w 0x27f450687ef0c7e 0x1ad45b48e2f0e96 0x183c14640bd8b32 0x2f460c80ed8c26) (w 0x38bc37180b50126 0xd2402486b50e96 0x17843c3404990d2 0xb0a049c2070402)) (q (w 0x1334411838d1386 0x26fc30e858d0cf2 0xd240928a0d0c7e 0x27f44348e970092) (w 0x283414640bd8b32 0x166443480bd139e 0x80637d86a0817b 0x1c1414b8291025d))))) (q (q (q (q (w 0x4be31f8a071aae 0xe4c4d88c190cee 0x2f409288690b12 0x19e430e40bd8092) (w 0x20267028350868b 0x204e018801d1c39 0x16244d8812f1831 0xe94409412f8726)) (q (w 0x166402480bd0b42 0x133405a84fa817b 0x115c30785ef07d2 0xe9c18c8d0f0792) (w 0x2da43fe833714ba 0x1ad43a58e2f0dc6 0x21a41a48049017a 0x2d6079892c8093))) (q (q (w 0x2f64fe8a0d137d 0xa32079c9b1178d 0x17be29b83a796b6 0x49450680bd0519) (w 0x16342758ac110d2 0x1ff602485b309a6 0x2b4c24c8b5b07cd 0x1cdc38783b287cf)) (q (w 0x17fc1128a5d056e 0x99434e86a10792 0x143c33f827d0df6 0x107c4e78ac10f3a) (w 0x14b42d687b50ee2 0x162428a83e709fa 0x13ac56087fd1832 0x12427885b30b42)))) (q (q (q (w 0x17ba1f3c55510d2 0x16cc26983e70932 0x1ff42c485151832 0x1242758ac110d2) (w 0x145632e887087cf 0x262a2f7c4a300f5 0x1e742d08acd097a 0xf9c1c98a871832)) (q (w 0x273c02487fd10d2 0x24c1d38c18897b 0x1ff42c4839301e6 0xf9c0248869097a) (w 0x3ce27586a08127 0x1e9438f8351054e 0x2694433813f06e2 0xd4635a851712d6))) (q (q (w 0x16ac05a84770769 0x30b429e43718b5a 0x1ed438f8e051012 0xdc21d3c7ab149e) (w 0x1a741d383c90ebe 0x147c27e84eb0b42 0xd442c6845708a2 0x1ad42698cc506ca)) (q (w 0x21a402480930a2e 0x4fc3a343518aaa 0x1fd427c83c887cf 0xe442758a390d3a) (w 0xf941a88a710802 0x1ad42698cc50b1a 0x124049851710d2 0x1634228850e86a3)))))) (q (q (q (q (q (w 0x21940d88b6104fa 0xd944c6855509fa 0x21a435a84d3198a 0x24c28f883d0a2e) (w 0x265a1f2c9310092 0x24c45b083e50e66 0x33141b284fd0aaa 0x6c443486b509a6)) (q (w 0x263428f883d10ca 0x124049851706a2 0xf9453889de87cb 0x21a4049835112d2) (w 0x24dc2d387a486a3 0x10ac1b283930a76 0x210454384950616 0x25bc5608ac91366))) (q (q (w 0xd4460c89a11322 0x147c28b88690aaa 0xd4602480930a36 0xd4c3508d4f0ec5) (w 0x2b5c6fa823b05b6 0x1ad451a86150c66 0x10421f2c13f06ca 0x1dfc23a83ef0c0a)) (q (w 0xec41d782890226 0x30c06283e5134e 0x1d1c3b4873102de 0x268c499813f035e) (w 0x22e44b5883f10ce 0x145c27e899f129e 0x30e1b2851f0d6a 0x2b5c52e82db01e5)))) (q (q (q (w 0x1ad451a86150c5e 0x13743a38860818b 0xdc42d083a681e7 0x1ad427e80c3018a) (w 0xefa061c3650a3e 0xc466d896b19a2 0x37d419e81cb12d6 0x31635a831914e2)) (q (w 0x3ce07983e70a29 0x214c06f82951a21 0x3cc3d585ad032e 0x29c418c838d018a) (w 0x1ad428b84fd0186 0x112c33a83650a3e 0x331421d845108ae 0x134c2aa8a0d0b1a))) (q (q (w 0x24c43486b50a2e 0x3062061c3510092 0xd4406185891362 0x21a402480930a36) (w 0xf6c2cc858c8093 0x16642c5409387b2 0x2782061c3d907b6 0x19cc3db84fb09fa)) (q (w 0xf2c1e780091256 0x117c4438013001e 0x255c215895109c2 0xc2062c947129a) (w 0x254431780c502b2 0x24c06186fb0b0a 0xf3c1e688eb0d3a 0x15541a4804907a2))))) (q (q (q (q (w 0x20ac0d7884e8093 0x25ea049c92f1292 0xc7c41e40c58cde 0x21840cc883881e7) (w 0x243409d8b3e8227 0x5664258875113a 0x5be4308ab51111 0x1952144c1fd06d9)) (q (w 0x4245a94319914a 0x5340f84351842a 0xdb66dc8bbb00b2 0x1f8a1b8c14d03e9) (w 0x23ec41c81bd00d6 0x1ae4b5892d12ea 0xc021b8c15106e1 0xe9e15e867d0422))) (q (q (w 0x5460a8814d1161 0x16ba1f2c35106d9 0x5d41de43e7961a 0x133426c8e3487df) (w 0x295c5b48ddc8803 0x17ca208c4cd09b2 0x10ae02489150b42 0x10ee43485991419)) (q (w 0x8dc21b80570119 0x9c681863303ce 0x208c635828306ae 0x16342a68383070e) (w 0x18fc05e861d0cf2 0x21a474b85a113fa 0x49421d842b051a 0x2d44b540bd8b32)))) (q (q (q (w 0xe2403e8030816b 0x1f643480bd0856 0x37b205ecb4d15e1 0x21fa141c37f115a) (w 0x1a64141445f990a 0x18fc1a244758962 0x12342304345950e 0xa0c29b880d0962)) (q (w 0x11861bf882306be 0x11de14a828f08e5 0x14c31984570b1d 0xdfc1688daf02c2) (w 0x18ac6fc416193fa 0x115c31744bd8d2e 0x137662e858d0896 0x11dc691823302c1))) (q (q (w 0x1a5c25e81e50f0e 0x118415c82c115e2 0x27f42d0837f150e 0xd14013859909ba) (w 0x1f41bf89fd0876 0x4942cc88690856 0x3864315877a82c3 0x37b440883bb15e2)) (q (w 0x8ac01742c186fe 0x1a7427584f7084a 0x124425e8d570df6 0xec0ba81d705a2) (w 0x288c3fa8af107f2 0x16242cc82c10572 0x126c0978a871832 0x4940b0807906fe))))))) (q (q (q (q (q (q (w 0x9c434842b00fa 0x8b40e5402f8b32 0x1e626984108077 0xa1c429847d07cd) (w 0x18546988dfa825f 0x1d7c1e48a950fea 0x25c097804682c3 0x13f4597823300d6)) (q (w 0x1ad43088b691bf6 0x202023c1e70062 0x11c1e4406b94ba 0x5845b484eb0d3a) (w 0xe1c2288459098a 0x16341b287010706 0x15542708079198a 0x166474b85a10d6a))) (q (q (w 0xbc2158599004e 0x13ac51c404790d2 0x18cc262835716d2 0x1c041c183870896) (w 0x1ad42708cc50b1a 0xd5203cc5a10b32 0x2da43f78473070e 0x1e426684d314ae)) (q (w 0x176c2cc85a113fa 0x10ac023843b0a32 0x11e434802f0d6a 0x108c2d0880d0215) (w 0x27f466287ef099a 0x159c1688cad0b32 0x1d2c5b48337067e 0x37e454384570efa)))) (q (q (q (w 0x10ac0238a7106fe 0x11e434802f0d6a 0x183c1e480270549 0xe24543877d0dc6) (w 0x33c452e40798d6a 0x1e428c86470c56 0x16242c28e7d16ce 0xe245438c190d6a)) (q (w 0xbcc1f782d080f3 0x1e419b87870ace 0x39f45b386e30c26 0xfec5438c190efa) (w 0x16242c385850712 0x10ac01786b5008e 0x1646dc402f90d2 0x23466e40479776))) (q (q (w 0x2d4c107880280f3 0x325c12384c502e2 0x163422b844b0c66 0x138474b84dd141a) (w 0x21a4017811b0802 0xc2040c5a10b32 0xe942cc891b003a 0x126024802f00fa)) (q (w 0xf242fa853709f5 0x4144518acf0656 0x27f414184750fae 0xdfc20082bd198a) (w 0x1f3405f86f6811b 0x16642d0808d1022 0x12415e886900fa 0x42413b408d805e))))) (q (q (q (q (w 0x20441f2836d0c76 0xdfc046813d0102 0x21a403e8049057a 0xe9c52e4049805e) (w 0x7d40238383070e 0x38d42588cd506a2 0x13bc18140478d6a 0xf2408d867d0e96)) (q (w 0x335415e8e35008e 0xbc024842b0d6a 0x18bc4ab402f90d2 0x11e1e883cd0cc6) (w 0x251c061869d0df6 0xbe01783d1079e 0x16ba024cd0d12f1 0x14fc52787ab08ca))) (q (q (w 0x19346d9407d88d6 0x2066948d870c12 0x193a046c6151881 0x1e5c27340c387a2) (w 0x20ec45a887e820b 0xf442ed8b4e8213 0x46e14984ae8217 0x2452097c1db071d)) (q (w 0x218444488390c8a 0x16ec373413d92f6 0x25a424e816e82c3 0x381a0b7c96712f6) (w 0xd0a0b8c18d13d6 0x11fc0f441cb85ca 0xc9c6a58d8683af 0xc005810c83cf)))) (q (q (q (w 0x131c04e877483d3 0x9de3268cae83eb 0x844306832f0315 0xa0e3608bf48317) (w 0xa1e3af82651705 0x632152c9e315b5 0x27606d8117013a 0x36e4eb865d12ed)) (q (w 0x170a160c16d12ed 0x2f62168c1df1712 0x125471a42f38656 0x1aa453a8b40865f) (w 0x1a9c19743459b82 0xd4600e8932865f 0x14c21abc6a91681 0x8b401386e91b8a))) (q (q (w 0x188a1b6c6150d02 0xe9615481398272 0x12ba1d3c2e10e0d 0x185c67f83c98532) (w 0x22ac66343e587d2 0x306060889c87cf 0x19fc34085b90fb1 0x1e7c2a043ef8c2a)) (q (w 0x2a6409a853c87f3 0x33c445043fb86be 0x331c62d8c648803 0x4ec1fc88c48823) (w 0x108e20f86e487f3 0x23b2212c60903a1 0x316c663442b8e1e 0x28444ab443b9a82)))))) (q (q (q (q (q (w 0x4d4624869088a3 0x17845a74457854e 0x7445f744598ebe 0x173223ac60908c3) (w 0x18545508be70ff2 0x2fd4141845888ef 0x16bc2aa870888b3 0x237456d876f1482)) (q (w 0x11bc40a896b037e 0xa1c27988a908b2 0xa0c4968de70c9a 0x1b0c23b860903a2) (w 0xa0e093830b17ea 0x3a6a23ec66108a1 0x219a23ec47d0c7e 0x11fe499891b100e))) (q (q (w 0x5c61d181711231 0xe8e31f8a110cf1 0x112631784491aad 0xa0c248cb9511b9) (w 0x126e0d1897c8507 0x104e5f784130bed 0x235225ec1e3077d 0x165c231857d0df6)) (q (w 0x24b2231c5cb0b32 0x141462a4405880a 0x12f614a84bc898b 0x1d74153834b092d) (w 0x222448a814714aa 0x2dca1a5c8610ac2 0xebc4f884c78346 0x13760d187710e82)))) (q (q (q (w 0x14f2275c19d10c1 0x76c53044f38aaa 0x76c3bc44f98b0a 0xc1c5e486e889f7) (w 0x1ce03988de8a1f 0xdd228ac07f06e9 0x156c2d645178d1e 0x147e30686848a37)) (q (w 0x21a29bc2e11b11 0x2f1428d4087866e 0x162e01385308a77 0x72e37181cb0dd1) (w 0x12d22c7c3370771 0x1a9446680bb0a9e 0x10c615c843106be 0x10022d3c59b004d))) (q (q (w 0x16ae12c82651a1e 0x33fa2f9c77b1b7d 0x17d652f857d0c16 0x19fc13e860313ed) (w 0x318409345f78d06 0x18ac20046059b0e 0x2bac31f887a8c2f 0xd7230ec77b19e2)) (q (w 0x12d2322c35f10f6 0x152e266854b0176 0x338c6ec86d3198d 0x29bc3d2875b01e2) (w 0x193e24e87a10fa6 0x2e3232aca1d1261 0x9c2330c7690fbe 0x19be1de83bb045a))))) (q (q (q (q (w 0x5c12882d515e5 0xecc04e8117043e 0x67440342518232 0x94612883ae85ab) (w 0x24c2339c49d1475 0xc4c4884691922e 0x280c48546d3924e 0x1a4432a46f79136)) (q (w 0x51c49146559232 0x10bc4994691932e 0x7f43268238885f 0x1b6434584e48473) (w 0x2cfc39e89f314de 0x1b6628280e10c46 0xcb45528075077d 0xd610f803480eb))) (q (q (w 0x39c2738a691bb1 0xa0a387c505043f 0x11b42734731978e 0x1d1e26881848e67) (w 0x1d763ed82311469 0x70c5db8aeb0cdd 0x1d8e0a5838906c2 0x2cca3bac983170d)) (q (w 0x4a6094812d0842 0x25a096c4d31989 0x11f455541dd83ba 0x19a446d44218f02) (w 0x7cc17f8abb0f02 0x376c4e741f38576 0x68c21742bb8fc2 0x10be296883f111e)))) (q (q (q (w 0x1e0c2ff86090ced 0x7ce0f9802b05fe 0x246048825d0495 0xaf42e68cd31389) (w 0x2f1c093425d85fe 0x18fc31985cf0866 0xaf412e8247161e 0xbec56481f3001e)) (q (w 0x173c31a89c484bb 0x374430a87f50482 0xaf4159825d0c0a 0x7ce0f982fb1592) (w 0x19da120c3c7134d 0x167408641f383e6 0x14843e3425d804e 0xbfe24989a085f7))) (q (q (w 0x11f619886151ba1 0x11f41838dcd0789 0xacc15e87f50662 0x33ec47143c583e6) (w 0x7ec21281c488fb 0xde41148247091a 0x33242928219158e 0xba0e2c32d0da2)) (q (w 0x1e544cb402f8b3a 0x248c32e89148433 0x1486538828c848f 0x14b61028e49050d) (w 0x18161138aeb1661 0x1b46199852b0dd1 0x14c23bcc42512b5 0x2e0c26a8acd169e))))))))) (q (q (q (q (q (q (q (q (w 0x1dfe6bd8d87024e 0x1de43bf89b51ce9 0x4442708031050a 0x87418581eb04fa) (w 0xa1607183770596 0x7ac14289bd0ee5 0x38c1bb82cb043a 0x9fc0184285863e)) (q (w 0x39c273427f850a 0xdfc03a42858a06 0x2cec3744075954a 0xdde4b1884e8597) (w 0x1b523b9c0e311e1 0x2fc55283bf00be 0x125c4bb405f865a 0x20e444a8c470e76))) (q (q (w 0x7841b2856112f2 0x25ec430819702c2 0x2d2c6b882db05d2 0x259c1918d6b09f6) (w 0x165c4b481470b32 0x5862cd8889122a 0x311c39d834b12ed 0xcac41c813d112a)) (q (w 0x17c1df819b12f2 0x259c24585bd102a 0x222448a81470b32 0x21844bd85610b36) (w 0x17e3c2859712d2 0x65c44a871d0e75 0x18e413483bd05e6 0x25ec2b0805f0d06)))) (q (q (q (w 0x25a448a859b1112 0x21842cc89670b2e 0x1c2202fc785025e 0xe4411c864d0bea) (w 0x25bc4a3805f14e2 0x12f4257405f8f0a 0x17c6f3813d8652 0x17e3c2859b02c2)) (q (w 0x1e1431d85b71865 0x17c14d84ae82c3 0x17e1ba87850b36 0x34f40cdc1f3060d) (w 0x16ec3c241f3865a 0x7cc03a832d1502 0x1d602f8375073e 0xc0c03a81f90389))) (q (q (w 0x7cc1cf83c51b7a 0x17c1968ac914e2 0x584114407586ea 0xdfc0918b211bce) (w 0x2220b0c05f06ea 0xc8c1bc8303091a 0x25bc4a38de71b56 0x36a441c408980be)) (q (w 0x315c097893510c2 0x25dc2cc896706ea 0x166c444807512f2 0x5844bd859712d2) (w 0x22203ac05f0f0a 0x1e142cd8075027a 0x2fc5618be480eb 0x97c34140bf852e))))) (q (q (q (q (w 0xa441bd85bd1b72 0x1e1405f808918ae 0x17c03a82bd06ea 0x1d6445888880bf) (w 0x96c3028a5d1519 0xb8411382bd16aa 0x25045a088348113 0x1ce44f98769075e)) (q (w 0x2245dd40bf8e7a 0x22615e83030612 0x33ca097c9ef098d 0x66c180413d8406) (w 0x66e107833102c3 0x7162cf859704b9 0x2bc20f9c5df0acd 0xf8c23c41f985ca))) (q (q (w 0x8a635a869c841f 0x18d212eca710505 0x66431e42838486 0x3d619280f485b7) (w 0x10820c5c2990315 0x109429642e98012 0xc0e2ed835885e7 0x1162183c67b0125)) (q (w 0xdf43ba4309884a 0xca60e887b08647 0x13fa195ca870cf1 0x1d74222432d867a) (w 0x13e212804e8697 0x572156c3d30559 0x744209415d8312 0xe7e101861c86b3)))) (q (q (q (w 0x1cc21e2c3150e1d 0x9842d543d394e2 0xdb61f7836c8827 0xba21f7c5e11cbd) (w 0x7f419642e9801e 0x2061018080865b 0xfba210c425119d 0xcd400343ef83be)) (q (w 0x12c0a444458676 0x11e63d58c9a88b3 0xd7c595854b0d41 0x1404674448d86fe) (w 0xfd62f483f4892f 0x219a25ec6a71655 0xe3461a44fb827e 0x17e0b6805e89ff))) (q (q (w 0x14b61bf8a870ad5 0xd8e1b18d790019 0x312a2b0c66512ad 0x1fc0db4567893a) (w 0x120c2ad883c8ad7 0x13842d885af0a06 0x3ce079899a8907 0x16ae36486ad107d)) (q (w 0xd8a2efc8430fe9 0x34bc47d45e996d2 0x300467484f7062a 0x1afc16f89790de2) (w 0x20e40d286a70d72 0x172c2d0887d004e 0x30cc4bd855b172a 0xbc09280310aca)))))) (q (q (q (q (q (w 0x5b44b5859d12d2 0x3394692402f8b32 0x13d425482b913f2 0x80c01785090d3e) (w 0x172c2b2816d128e 0xbe0928031172a 0x11346f384491811 0x27e41f4860d19ca)) (q (w 0x251c2ce84f50952 0xf042e5816d12de 0xc42b28125172a 0x9cc33f44f5805e) (w 0x113432084490d06 0x156c378853a84e7 0xfa431c897b0d6e 0x1a9c1398d5705c6))) (q (q (w 0xf0401784f50d3a 0x2e542b281a50b96 0x49401380311072 0x251c4b4896b12de) (w 0x16842ce887d02da 0x2c241b0402f8b32 0x14c0c343c1993e 0x249a029c16702c6)) (q (w 0x24520b1c833063e 0x13d64448969028e 0x1c0a27bc14719d5 0x113c3174605941e) (w 0x2c240b3444f88b6 0x18ee36988f48c3b 0x2fa2139c27305c5 0x19fa134ce6304d2)))) (q (q (q (w 0x25ea31ec6830462 0xdcc49446798ab6 0x22421b9cab110b2 0x14c0c0467b8d7a) (w 0x19e633c896880a7 0x1eea34fc1d50b85 0x7cc31b46ad8eee 0x112c6ab46378c5e)) (q (w 0x412225c5c30c5e 0x1c32082c75907d6 0x206a2f3c5e70bda 0x6d443389330366) (w 0x6d635c8d348367 0x1be416982530e21 0x8761d883af043a 0x94e42783671011))) (q (q (w 0x2c7a190ce050641 0x23022f6cc6514a6 0x37142e1462f893a 0xe3473246d38a4e) (w 0x98413287088dab 0xfa432c89568df3 0x814184860f11d2 0x99437c85810afa)) (q (w 0x127420846598f06 0x25a448a886111f6 0xf340768a5e8823 0x96410286590c66) (w 0x36a076c6f904ca 0x99468787830612 0x331c68340db84c2 0x127463287a10fa6))))) (q (q (q (q (w 0xaa45728cc68cb3 0x20a4432885701ce 0x104432c8d0a8e1b 0x1b8c353870d0cb3) (w 0xc2c19f83490062 0x1be42b885850aaa 0xcfe147805f01da 0x1c3647f83a51119)) (q (w 0x73c1bb83490cb1 0xcfc37586a71886 0x17c538828f0062 0x3b42c2855503fa) (w 0xcfe37c857101b6 0x19744cb8cc71211 0x1f3c3c183090822 0x1ba418583ad0ed2))) (q (q (w 0x15c42c2855504fa 0xd2413280ed0df2 0x10ec519437786ce 0x1bb42d2837711ee) (w 0x1be407686e30d4e 0x21c432e841086ef 0x15541bb87830612 0x1a9c37c85710b0a)) (q (w 0xd2413280ed0dc6 0xc1c3b9884e86ef 0x219424e859b1052 0x16142aa81fd0406) (w 0xddc36886f90ae2 0x2b44156441181da 0x1e0c3a0859b0612 0x155424e8c650f4a)))) (q (q (q (w 0x10ee36883490b0a 0x1ce42cd82db1119 0x24c40d788070ed2 0xc2c208843b107a) (w 0xcfc1bb86d10dd2 0x15c413280db01da 0x4bc44642db8df2 0x6bc09a859b1262)) (q (w 0x246441e893106c2 0x1be42b8825904fa 0xc2c02f86d104c2 0x2202097c0ed0dd2) (w 0xcfe09a813b06c2 0xecc74a8ae71221 0x1e943d087710fa6 0x166c183833f0a7a))) (q (q (w 0x80c13e812f093a 0x16142aa825903fa 0x98437c86e30d4e 0x1ba4185805f0da2) (w 0x127422b412f81da 0x2164432836106ba 0x16142aa8259025e 0x3b437186a70ae2)) (q (w 0x2162097c2610df2 0x256429e4307827a 0x4f219fc13b033a 0x9841328d0f04b2) (w 0xcfc2cd888086ef 0x29c4123433f8aaa 0xddc13e833f1222 0x9946878307093a))))))) (q (q (q (q (q (q (w 0x98412c86f90b0a 0xc2c3744247825e 0x2462076c0ed048e 0xb6c09780ed027a) (w 0x994687825901b6 0x39ac37c857104c2 0x2da42ba40db8b32 0x78453040ed8c0a)) (q (w 0x3b41f78070825f 0x25a42cd888d129a 0x1fc4704071966e 0x80431940ed92d2) (w 0xa9c213889b0476 0x125424e885506a6 0x4fc1b382530a7e 0x213c440888318ca))) (q (q (w 0x8065278a090aaa 0x21c211dc4630f05 0x218452f865d0a46 0x16d42c2859710be) (w 0x25da123c59912a6 0x14f429f849d08d6 0x22da129ca4f0276 0x15541298861048e)) (q (w 0x9c41b042478b0a 0x381442c8aeb023e 0x47e11681350276 0x3406b8325021d) (w 0x98c45f80030016 0x166c0478095045a 0x16042be85850b32 0xf842d985b70b6a)))) (q (q (q (w 0xbac716870481af 0x35c09980a705ce 0x16cc2db857d0b0a 0x3c4a98a5e81af) (w 0x35c0478095117e 0x16d42c085850b32 0x166c257408f8b6e 0x201a047c08f01af)) (q (w 0x2204100810f8ed2 0x2162100c84f1106 0x43a131c13b1c0a 0x16644a9410f848e) (w 0x297c0b68946848f 0xfc06b4247848e 0x2462047c08f048e 0x37c2123cd0104c6))) (q (q (w 0x36c57842db86c6 0x17c1018391077a 0x1c0431e8a8881b7 0x17c45389c915e2) (w 0x22046228c6485cf 0x39ac350848d092a 0x22041fd8792860f 0x226c24e8321180a)) (q (w 0xb9444e8505060e 0xeec185833705b2 0x20ac43f82e7071a 0x39ac2aa888d109e) (w 0x20ba173c05f0212 0x634262811300fe 0x1e943d0874114de 0x42473585550a7a))))) (q (q (q (q (w 0x23c06d82e700be 0x16142da85b70b66 0xc1e2cd85990b2e 0xfcc29f83ed0851) (w 0x141439d8a031532 0x231c48588491796 0x12743b589771372 0x17c7358555060e)) (q (w 0x16cc04780db05ce 0x16642c285b50b6e 0x562190c5970b36 0x155419089dd0ace) (w 0x47c19b805f1cd6 0xb9c103838d0776 0x16d42d9808f01b6 0x16dc5a585990b2e))) (q (q (w 0x23c20acc59b0b0a 0x212c493833f8332 0x1254183837790ea 0x47c0ac86a1091a) (w 0x36c17381090aaa 0x16142da85b3011e 0x2d2c103859b0b2e 0xeec19b82e505b2)) (q (w 0x17c2cc85b7071a 0x125451d8170823f 0x56673586a1091a 0x24641af81350db1) (w 0x6640ac89990e1a 0x219447f899b107a 0xcdc16c82e5023e 0x39ac1c683bb0616)))) (q (q (q (w 0x36c173805f0212 0x16d42db85b3011e 0x166c2cc85970b0a 0x26641538158823f) (w 0xc5448c870d0272 0x2bc44cd86ff0b26 0x15d441e89c90332 0x424735886511fe)) (q (w 0xc54607413980be 0x29543ab880911ea 0x56439d873d054e 0x56602f8e6b02e2) (w 0x10614a80410129 0x17c08481590f79 0xdd402082b50ca2 0x1c042c980c30c7a))) (q (q (w 0x272457883650dfe 0x4e402f8303083a 0x36c2da82e7023e 0x16042db85b3011e) (w 0x16642cb85850afa 0x12741bb41598b36 0x164c131832113ba 0x39ac2aa89c915e2)) (q (w 0x47c09c805f0212 0x23c06d85b505ce 0x15f42c085b70b66 0x166c2cc85970b0a) (w 0x127419f42b582b2 0x20b41e187230fe6 0x4e40ac82b50a5a 0x42406d82e7023e)))))) (q (q (q (q (q (w 0x16642cd805f1cd6 0x15f42c285550b2e 0x16cc2db85b50b02 0x9fc1d840db811e) (w 0x24944038ab31012 0x127449f884910e6 0x1da43c1853d093e 0x1ce452a8a9914de)) (q (w 0x98c0b8873b0e7a 0x24c2aa85991cd6 0x1614047859b01b6 0x1a3c4bb411f8b2e) (w 0x566625818c8273 0xf0c331840310dd 0x56409a813b10c2 0x47c7358139093a))) (q (q (w 0x36c04985550b32 0x4e62c2808f0b36 0x211a131c5991cd5 0x198c422865d0a46) (w 0x210441b883914be 0x16d409c826301c6 0x166c43e8597011e 0x197429189968273)) (q (w 0x26444a68a5f1376 0x165c2da813912d2 0x15943ae8e0e8273 0x4e609c85b50062) (w 0x1a0a131c59b10f9 0x10742da864d0236 0x166c2cc81390606 0x183c52f411b8b2e)))) (q (q (q (w 0x46e08d89ce84ff 0x191c22585cb0f05 0x16cc2db85b50236 0x166409c8303083a) (w 0x30c1f2411b8b2e 0x15f44e7863d0df6 0x4e418185b50b02 0x4e62cd85990236)) (q (w 0x145a15ac6b516d1 0x98c08d81390eba 0x148c52f411b8b6a 0x18fc25284510d7a) (w 0x46c10385b50b2e 0x145c54441398c42 0x46c1c181390b36 0x56409d87b28273))) (q (q (w 0x26ec5578dff093a 0x5660498e6b0212 0x16640ac82b30c89 0x166c06d85550b2e) (w 0xe0c1018585011e 0x19120acc1390236 0xe0c09c81590572 0x223209cc11b0406)) (q (w 0x8ec09241598402 0x80608d86bd0186 0x266447f83a51231 0xc2c0ac811f10ca) (w 0x165c3b28c0d0212 0x166c06d80930b66 0x39ac08d8585011e 0x46e10085990272))))) (q (q (q (q (w 0x26644cd86d911fd 0x91c08f8865107a 0x165c084842b02b2 0x23c2cd80db0126) (w 0x166409c8e6b0b0a 0x1952103c11b0402 0x165c08f8171138e 0x23c2cd80db0126)) (q (w 0x8ee10081390b0a 0x20f441a810f1051 0x165c11d80e31c12 0x23c2cd80db0126) (w 0x166409c8e6b0b0a 0xd9c481410f8402 0x20d4414849d0a7a 0x3640718e09107a))) (q (q (w 0x8ee1238e6b0126 0x8ec08f80f31261 0x15542cc859b021e 0x4e406d808f0b0a) (w 0x81c08d85970402 0x227418f815881e7 0x47e049882b1106 0x3cc4ee8805127d)) (q (w 0x80408d811f021e 0x23c06d81391cd6 0x165c2cc859b0b0a 0x1f9404c814e811f) (w 0x93c0f482a7055e 0x1f2c43c83b11012 0x25844cd887506ce 0x1cfc2158163137a)))) (q (q (q (w 0x1ce43b4873b14aa 0x24c1238e6b16e6 0xc6c18b83110616 0x26e415740db863e) (w 0x43463380991472 0x7a415387e50602 0x21e41d88809049e 0x295439f83670f96)) (q (w 0x2dcc39c87690e76 0x314c30d40999cd6 0x2cec293822b0be2 0x2dac1cc8e850b72) (w 0x9a4731874b1bf6 0x1664489892501e7 0xbec0478a6d0b2e 0x217c0798872821b))) (q (q (w 0x23c536810d0132 0xc5c1888093048e 0x165c06d82fb0636 0x266185859b0b32) (w 0x16e459d8c53191d 0x29b448588f90e96 0x13bc5e740f3811e 0x398c3a588790732)) (q (w 0x21944cc836704d2 0x36c079810d0132 0x1cfc047830b0622 0x91c2cc8e6b16e6) (w 0x2662cd80930b2e 0x2d0443a82d5124d 0x2acc3838e630d4e 0x23c04c83af06ca)))))))) (q (q (q (q (q (q (w 0x1ce43b4873d13e6 0x91c2cc8e6b16e6 0x2662cd80930b2e 0x119c1ba825d12f1) (w 0x37042a084e909fa 0x3b406dc49d180a 0x1cec54c80e30132 0x39ac5b9873d14de)) (q (w 0x24c2cb82470b32 0x38c06d40998b36 0x1cf4537873b1532 0x3b62cc8e6b16e6) (w 0x24f4079cc3304e5 0x2bc39b865d0b96 0x24c449680ed127e 0x91c0478a6d0132))) (q (q (w 0x24e2cd80930b2e 0x24c04cc16d1071 0x43671687088127 0x18943c5410f811e) (w 0x10fc07780eb009a 0x94c0b883530a82 0x22bc39c8a09149e 0x25dc24e8861033a)) (q (w 0x390c670404d92d2 0x3ae1ba859b1bc2 0x29b44e285cf01e5 0x9f4075803081df) (w 0x67402687690762 0x91c2cc8e6b10c2 0xd940b6859b0b2e 0x5b448a404d821e)))) (q (q (q (w 0x13655c804d01d7 0x3374079c48105a1 0x192c35d803112ba 0xe6438487070c7e) (w 0x23c53681ff03fa 0x145c02680930b36 0x12bc24582d08237 0x193420e86bd0186)) (q (w 0x16640478a6d0c96 0x134049859b0b2e 0x12ba026c11b0a2e 0x1c2458e8b391c86) (w 0x166c0478517009a 0x24e2828660809b 0x1362cd804d10f9 0x2b6208dcb4f0c79))) (q (q (w 0x1c2402f812f04ca 0x1a1428b411f811e 0xef41dc85bd046a 0x1ad408f841d04c6) (w 0x13fc53685990b2e 0x145a09cc08f009a 0x107409c8159852e 0x165c1318a6d023e)) (q (w 0x166435a808f09fe 0x172c692411f809a 0x107408d828d139e 0x1aec08f83910dfa) (w 0x23ac2cb859914da 0x23c02684ff00be 0x47e34782628237 0xc411f87cb1071))))) (q (q (q (q (w 0x18fc14b89731bae 0x47c4308375122a 0x1814383841d06ca 0x165c27f811b0e06) (w 0x1664735808f14da 0x25e208dc263009a 0x20e453883a5062a 0x24544bb88fb0226)) (q (w 0x1664735886106ea 0x46c131804d00be 0x376460e8b1e8227 0x1cf43ab873b14aa) (w 0x23fc6e0890c8273 0x1cf4537805f0272 0xfac3068c2e82c7 0xc5437b83f11c26))) (q (q (w 0x266448589dd0a0a 0x1cf43ab8a6f02c6 0x67602f81990d5e 0x12743278c8b0789) (w 0x2194439887510ae 0x19420cec05f033a 0x13dc0b888451462 0x212424e81390c9e)) (q (w 0x67441e88311096 0x46c13182471cd6 0x166c02f81090b2e 0x29c46eb81130b32) (w 0x11a41fc419d809a 0x23d424e81991406 0x246449288591a7e 0x39ac538819d1066)))) (q (q (q (w 0x98c123805f0b32 0x44c2cb811b0b36 0x3b20cec04d1bae 0x246449288590332) (w 0x165c13182471066 0x1346eb859b0236 0x5c409c845e8333 0x91c688819703c6)) (q (w 0x17c6eb81090b2e 0xab209cc5990b36 0x39ac09c81630cba 0x375c0848597048e) (w 0x4e62cc859b00be 0x211a0b1c65d13ad 0x58c09c81718cba 0x375c089819d0332))) (q (q (w 0x56408d8263009a 0x13da09cc263009a 0xaa424e85c718b6 0x15d46ef86010f02) (w 0x4400385350fe6 0x29746f38363001a 0x1b540978723058a 0x1664735808f14da)) (q (w 0x46c131804d00be 0x44a026c1390b2e 0x331a026c04d023e 0x1f4452a8b1f1622) (w 0x46e0b689688227 0x39ac2cb82c101b6 0x29bc39d8a990b32 0x5b427a40db8e7a)))))) (q (q (q (q (q (w 0x165c2cd80db023f 0x165c34784f481b7 0x372447b412f8b36 0xbac1dd80530302) (w 0x4e61ca870705ca 0x4e4654805f0a69 0x1cda09cca6d0bbe 0x202a0acca61142e)) (q (w 0x17c1c983bd1abe 0x56409c81ff0ad2 0x131c0c68511032e 0x23c2cb80db025e) (w 0x1342cd85991cd6 0x36c347883881b7 0x36c071809881b7 0x166c43e85991cd6))) (q (q (w 0x4be716870281b7 0x19dc139810b0eb9 0x29b42cb812f0d76 0x494047804d0cf6) (w 0x133c50b89ce8217 0x19ec085841d0273 0x165c2cc80db02b3 0x36e026808f14da)) (q (w 0x562085c10b0839 0x1340478a6d0b2e 0x122c1a541598b32 0x1cdc49e880f1866) (w 0x23c53681a30342 0x3764089875482c7 0x44e41e8849028e 0x51c23683c51335)))) (q (q (q (w 0x126a0ccc2a90c46 0x275c0a3863f16b2 0x6644cc893f1bfe 0x23c2cb865d02c6) (w 0x25dc0d180ec82c7 0x58c4b4892d09ea 0x5643a9808f0226 0x36c2cc8e6b087a)) (q (w 0x18ba076c59b0b2e 0x22745448aaf1cc2 0x3b4446882b1136 0x39ac06d808f0b2e) (w 0x3b60ac859b0b32 0x76c1dd81f90e0d 0x13404780ed0726 0x170a076c0db05de))) (q (q (w 0x1b8419b83630b92 0xeec3848707045a 0x13e41c981db077a 0x126a089c08f0b2e) (w 0x197449e88470d22 0x165c2cd83751512 0x1de459d830882c7 0x58c33680ef03ae)) (q (w 0x165c08783650dfa 0x56406d808f14da 0x4bc02680ed0226 0x4206dc0eb011e) (w 0x9ac033812b007a 0x6040c3800b0166 0x2afc1f180d100a6 0x194079403d8d96))))) (q (q (w 0x23c53681871aa6 0x14e02680db03aa 0x60c70880f3095d 0x29b42cb857904d6) (w 0x13406d81d50b36 0x23c38386bb0e12 0x1c24383803d0216 0x16640478a6d0b2e)) (w 0x13406d81d50b36 0x29b42cb810a807b 0xf41cb8599011e 0x65809a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,100611824025647),(17,1282437145588709876344517400990511179273355296),(19,1835161),(20,1103488573884522677),(23,1990871),(24,46),(25,693282995252667918627511648273),(26,9740205157030922625030),(28,29319808829440772280672285),(29,76473745663680668939722921),(30,9335169517712297115828),(32,524949448326766583789735116945),(34,616568194535689516738900566168),(35,15839289423),(36,1135043461780512846),(38,139103321931932),(39,76473745668184818658894052),(41,626465669778049030937170509972),(42,37783211944481459865616416),(45,981863889644150815),(47,1581239),(50,9335169527610384793780),(53,76473745663674068514472104),(54,1139514620849135674),(56,626472923812699174713666248794),(57,117653516181521),(58,711652309243273249),(59,1085473625686122641),(60,6493974576756956397615),(61,1008893188151312417),(62,3579082731498452025370),(64,75264561580636857687212205),(65,963853889651286063),(67,1121529913448865973),(68,1094477526070411414),(69,76171514199744520536793233),(70,1121528812863496361),(71,16980386013),(72,70729835085718022287081608),(73,1020135437826175645975857856537),(76,1245208),(77,1080962878159519823),(78,708186330525489717430808944659),(81,1058470170803519626),(82,76171182140359338062487722),(83,534854176828936409132123234440),(84,282270278373146871828672757766),(87,15436611648),(90,1008911880116879393),(92,133605830647955),(94,614090802156015483348577353872),(95,5821665632541562634455208732065824),(96,9335137963375833579550),(97,16376553667),(98,1134992873239355453),(99,1116971880478531615),(106,1103480874954039442),(107,1843344),(109,139103321931928),(111,54408008319310178454085665),(116,8892389092256384262289),(117,1523770),(119,9335142504913444765914),(122,100617461899411),(124,8486186877131357364311),(125,702645111263707169),(127,8855139800492855271457),(128,69823878640316193571020950),(129,1080949682677227553),(130,1400728891425480726),(131,5132066197314019215469570044534936),(132,963870386419859479),(134,16980345020),(141,1785946),(142,75264635291046463315312792),(143,119859250970651),(144,1139543209829400749),(145,1139543762806513837),(146,234),(147,1121528813870317752),(148,4624936620792319960538468557439124),(150,626471412618535671879473528988),(155,1103507265045233832),(156,139102986281117),(158,9335142475223409205418),(164,1825580289944514897476308764278790),(167,7158165463545855164550),(168,842259452384034894),(169,1062978719843852474),(171,284755528881373903497283764250),(173,986391685037965471),(174,86445058993828788485480470),(175,9298140900131283918875),(176,1121499123901980838),(178,3383607),(182,79),(183,856730677555863145197710762062),(184,131951596527640),(188,1121528812326428817),(191,76472675473257231524511897),(197,8892371075658583056529),(202,1008911880251736097),(205,1121499123834757255),(217,1008911880117420065),(218,1121529913650462901),(219,1008911880251097121),(220,1008911879848984609),(223,1008911879311573025),(224,15503745206),(226,120406657876102),(227,9298244509318241558704),(229,75264192533143952200892568),(232,15571148995),(233,106115020071065),(236,37783212025546253091168285),(238,62871263855890825760309384),(243,9187564043223428407462),(244,963857191877664907),(246,4125806661722910743014263376384913609589063714),(247,69823878815973622005727400),(248,873792345753075846),(249,130304208887976),(250,16617236399593237087901235419493253126),(251,8670996634326120333471),(253,873797843311214726),(260,107214464712872),(263,1085496718383653069),(265,623993417178057513059625566343),(267,100066833784966),(268,39881261723601134788936035002602487830),(270,64475265903537215234865257122017591328),(271,284752808613717738307371589657),(272,8929264565456276480169),(273,16913350780),(276,1139547611231699154),(284,9335169526511208628397),(286,1761310),(288,8855446079355061403737),(290,623997044324478254521815269548),(292,102266125508746),(293,128654404575370),(296,239478555724302879372056982676053456799775627191435274),(299,1139547607003177007),(302,1139547611097399374),(307,1008893188419747873),(308,1139547611231649965),(310,127008761127081),(312,1026919682966642856),(313,76473450479740095230066868),(315,1139543210836074669),(317,9664315423),(319,626472924107896624987082825922),(320,16309420259),(321,1085496717980688557),(322,12618009843414642122777),(323,1121528813870252205),(324,9298244509318174343337),(325,93696068076206599713513494),(326,1966310),(336,1080994214576455824),(337,131954281685136),(338,240186966941167111731060932625),(344,11289920815357093109778),(346,1139547611231617193),(349,139102986395821),(352,1982578),(353,837769598330101906),(354,1026919682631073959),(355,1117021362931564587),(356,127008761258150),(357,75264192587205291147804856),(358,1589900968979234908),(360,564568668108990981562980049041),(361,114859759342597481028821024),(365,119858848432296),(366,534850852282936972501587271825),(369,9335137998015014060236),(372,139103657549970),(376,9187577560622870315190),(377,9187573055923462873261),(382,1121528813870309527),(383,1031447472856350753),(386,29319808829428677921341469),(396,76171514199766513923891408),(398,6040436766),(401,7121285480150742540412),(404,1044962122311344342),(405,9335115465721481019580),(406,1121528811387101353),(407,1094477526070108243),(412,6040182814),(418,309521584070549423609117614102),(424,1008911881928704047),(426,1139544862318100653),(427,113643639274792352479641625),(428,1044962122311319761),(429,1121528812863299737),(433,1058465771280498856),(438,75264524664621368161738921),(440,1022419930287661190),(441,1135009371148263485),(442,1966158),(453,8523422700428678496424),(455,1085473624679514269),(461,737310),(462,119857371365423),(463,1139543209426755765),(464,128653061382168),(465,76473450479740094089068732),(467,1139544860908789941),(468,626472924513693461712236642456),(469,9150404801458388541468),(474,8855301930079440609313),(480,8670987648018660417706),(483,8855401009271242760281),(484,132503030800542),(489,626472924403062544563535626318),(490,14794739153262386675778),(499,287236849089221411937397956634),(506,98531328466168114862940166),(511,117661167575174),(512,8929070911222122463402),(514,1116998272918601785),(516,7895909108658951888924),(521,76473745411448850015985837),(524,16712016041),(526,73450656238788712510881960),(528,9187564043226314383574),(529,1121530462198112440),(530,136905372786883),(533,1116998272919207993),(534,9335151511563211866284),(535,1008911880251703329),(536,1094498968627798197),(538,136349106503727),(539,119860459298954),(540,138554573168781),(545,9298244509318174744777),(546,8412584594056007590023),(547,11806461178467179749408),(548,1062978719844090065),(550,129207784546474),(551,129207784546445),(554,53199082463666751790989448),(556,222849156487367541195838472198),(560,1044962122311319752),(568,29319845686869884500394006),(569,564566551271195428713596698780),(570,9187564043226314358984),(571,9335174030110903435433),(572,1855604549021794336),(573,1121523862846480534),(574,1008892088638881825),(575,792349332072929274772731658272),(577,871585958027008451779867836448),(579,100061598367774),(582,76473561196225635710099634),(583,9298280542513239957673),(584,1884238),(585,1031429878388105249),(587,36574286124867380379582496),(588,1139543212648243401),(592,1135044011537080521),(593,1085473625686147217),(594,1139544862318485692),(595,12470512453668838203410),(601,5050916748228279694518374927654944),(602,981902380739747986),(603,1139509673315147823),(604,9335169527061702738093),(605,1089990970954113170),(606,1139531664957333621),(609,9335174016363987919017),(610,12618117929806504124441),(615,1139543211641249949),(619,869297544567718041),(622,1072112597870639041122626953241),(625,12618090910408166268998),(629,702604427185627167),(633,1558366973212639258),(634,981886983951990811),(637,8264843959346414444571),(643,65289853400915678606860424),(644,1099011915513651410),(645,1139516820744831129),(647,75264192524140601371189414),(650,16106512415),(651,1966111),(652,9335174031210683580598),(653,12987070831177367224352),(654,8892357580805304238225),(655,1085494517749383337),(656,139104932905153),(657,76473487400253688167137481),(658,8412544060560386654376),(660,3579078226246335963158),(662,9334921798841533825192),(665,1117015867454570648),(667,136904768463029),(669,309520072655047512639608127520),(674,4612122915974116999197),(677,121510397894811),(678,123159598211216),(680,684626311351885848),(681,869297544030838929),(687,5050916748228279694518374927663136),(688,15705071663),(690,1966127),(692,12886196288),(693,8265006123014907240479),(694,11806479192865622130720),(695,128654740119690),(700,139101979648157),(705,8412728729037172129949),(709,1008925627905638600),(711,1121502422705283248),(712,103),(714,1085496718383227025),(723,1302681),(724,37782289463144991374442527),(725,8264852999535111446559),(742,16242262243),(743,16242229475),(744,1139547059864952989),(746,206716307021912),(751,9335079442970366541992),(754,107),(755,4464575984432851640345),(756,75264635340584410083131564),(758,2332704912893258541233834354253850),(759,596754805902741688888528666657),(761,9335169527061367193785),(762,626470506182456906985476997296),(763,596758433233301089616807788576),(770,139104597278893),(771,13282160193960348811304),(779,599234616539928354955323711670),(782,71032730812567764683939986),(783,1117024664621220008),(787,284755528844466903997535723542),(788,623997044361412295409798979800),(791,36574286205931623916429337),(794,1085496717980573866),(795,1058470170803470504),(797,9150449853955188408377),(798,132506990543017),(802,1053945679448522924),(804,105563719991343),(807,859166961513258265664530341919),(809,1080994218401956012),(811,1135039063399170220),(813,131956831944768),(816,1020135437826175646525613670425),(823,8412584595705812050080),(824,36574175444400737622622240),(825,86744892187379471762055193),(826,15436824666),(827,240),(828,1135026959375114318),(829,1139544311152943261),(830,1121521114201645228),(842,1121529912375042229),(845,9187573052623585460403),(847,8302025743848535466137),(853,13872496542212319518776),(854,2957639),(856,2515308503280075497729613917339700),(857,9335174031210683621558),(868,711654513232846881),(870,9335137998015349399721),(871,1135043461982617780),(873,9187491979583284510880),(887,131951596265496),(888,1116976276981882958),(901,14351864145614343323654),(905,2312442300355490579888528234397714),(906,8486484144393913065499),(907,15089733908562725388294),(908,1085497268072161446),(909,8265105217604838694970),(911,3547451),(912,3285257),(917,3514649),(918,3547417),(919,15436873824),(921,1540279456911450134),(922,16913318012),(923,15705047104),(924,3383583),(927,3514655),(928,3547423),(929,8486484127351483146333),(930,1085473625417687185),(931,66498779342142890883367052),(932,1044962122311057576),(933,1139547611231617208),(934,3186995),(935,138549069316143),(936,8929061901822569136274),(939,3449143),(941,3547447),(942,1139543212648169641),(943,1121528814205984976),(945,9335079428127496331421),(947,711649014735487006),(952,3547457),(956,136904701403248),(957,139104060121269),(958,9187505488733838868674),(959,616566985868110797346587410584),(961,230),(964,2064508),(966,1085496716772614289),(968,2810177),(970,284755528881373903497283764246),(971,3514711),(973,708157923351723369901733822496),(974,1026942225639678146),(977,3514715),(979,71637525804319498481320090),(980,702641815480746012),(983,309520072249192119219465445408),(988,9298280542513911234761),(991,1090000867430719627),(992,1121523315305275561),(993,309521583664748077786442694688),(994,1139547610493149365),(996,623996742166823858302160109778),(999,3383667),(1001,3449203),(1005,1139543212648169648),(1006,69823509818040105039192202),(1011,1139547609687875765),(1014,12618009843415447429145),(1018,1026919683100868776),(1019,7342241038334381252633),(1021,127558852329543),(1023,1121528811319795872),(1024,7084198295981418356761),(1027,11806208973589243494429),(1036,12765561280206010277919),(1038,68915413320603656676008073),(1040,9335119933581074186256),(1042,121510666264714),(1043,626470506071744914045481230512),(1064,10200932376),(1065,702645114417979425),(1070,1139516820207952017),(1083,16644882552),(1086,1294366),(1090,6040502350),(1104,8929070911221921120426),(1108,1121528813870096557),(1113,14315123807345938333762),(1117,1008886590141939808),(1120,4464634531228745654297),(1121,1134992874514653262),(1124,133605831188693),(1126,133605831123122),(1128,76171514199766513923932342),(1130,9003105606939157643476),(1138,3579060207452397232153),(1139,626472924218563573681246240962),(1141,133603750527158),(1143,9187523510829668040886),(1145,37783396411922745173434393),(1150,8634085138376321261601),(1154,15436529718),(1155,15704965174),(1166,9298276039463032750258),(1168,15704997946),(1178,12953329817),(1189,8634085138375918829601),(1218,15436791894),(1236,846824135148410040490903928854),(1243,9187573055923462799541),(1248,12987052816778924843040),(1250,1917158),(1252,1121515067424448672),(1255,1966314),(1256,16912728188),(1260,1966187),(1261,16913399932),(1266,864777999538044961),(1267,15504023734),(1269,10551947470165694996502),(1270,1761433),(1273,3449209),(1274,16926990787607296603275286),(1276,1094503917638443206),(1277,29319698112917294823981078),(1278,1008927827197239452),(1279,36574286124865180886564896),(1281,26599578080272879938953242),(1282,105562780467247),(1283,1139543212648112304),(1284,3383611),(1288,15839617219),(1290,614091710584585833374241325254),(1291,1139539913106366621),(1293,8855419025868775497821),(1302,139104596893867),(1303,19647258443765338347929626),(1306,1139543212648366288),(1311,1139513522008596634),(1312,3514721),(1319,3383643),(1320,29319845736440270149992480),(1323,1121529911972421813),(1324,37783211917454912755327005),(1326,124806650757288),(1328,1139531664957218976),(1334,16980418780),(1335,3449175),(1336,139104932995265),(1337,3383639),(1338,3088727),(1341,9335079443522806939842),(1342,2892119),(1343,3416445),(1345,9150593972441799458873),(1347,16980418748),(1348,16107421726),(1353,1121502422705283232),(1355,1094504467595583658),(1356,3416411),(1357,2842967),(1358,12765664863547799822362),(1359,9335137992517120303182),(1360,1139547611231748312),(1361,1139543210634641553),(1364,1139543209829310624),(1366,15436333086),(1367,15704768542),(1372,1572928),(1382,132505715417264),(1384,113),(1385,15705309280),(1386,1135030266030686301),(1388,74960522106096258035064984),(1389,11806208971939372072977),(1393,29319661219450040407744537),(1396,1135037413930401964),(1397,102816753819802),(1398,3121529),(1400,74960522106096258303393944),(1402,13872496542762679066649),(1406,869297544769216672),(1409,842273747780214938),(1412,129207784136843),(1413,74961665682618988334882871),(1415,1139543212648317098),(1417,1139544862318485724),(1418,1116999922856960055),(1420,309519768837001462063827255318),(1422,139104060407989),(1423,11585073225236054728730),(1426,1085497268072218825),(1428,1134973634403524686),(1429,1139544860908855483),(1430,9187573055923462873301),(1431,1080969476101775532),(1432,1026919682631098536),(1437,9187505493132019597506),(1440,13872496542762007986201),(1445,106115020226720),(1447,8892357587952331268290),(1448,9298280542513307254996),(1449,1094477526070509718),(1450,1094477526070542490),(1451,869297544030929050),(1453,1094503917571219657),(1456,29319845722916825407553568),(1458,1121529913046376658),(1460,136905573990569),(1462,16643981343),(1465,10551929440923711389721),(1466,1094498968359362743),(1468,127007620407462),(1470,1008911880251637793),(1471,819742551074037814),(1473,1121528813870252208),(1474,29319698144468883111936022),(1476,8412728726838417309849),(1480,134702725243050),(1482,1884207),(1486,29319845736440270149648410),(1487,1099011914909311159),(1489,1544765462205054998),(1490,1094504467595583690),(1491,1040432681274515591),(1492,9335137974920840192145),(1493,626470506330048875623198916802),(1494,1085497267401105584),(1495,16926990841650492131721238),(1497,8966176093294126874824),(1499,1139516820946149533),(1500,1139540462862213293),(1502,103366643630131),(1504,710650428004830577800832614425),(1507,76473450479740094625972418),(1509,10551929453568162258970),(1510,1085495067505270953),(1511,1121529911972389045),(1513,851282596369686674),(1514,132506990485680),(1515,1085481872359006368),(1517,128657490919471),(1518,869298093987979421),(1520,1085497268072095913),(1523,1121523315976634537),(1525,1121529913046130869),(1526,11806461196059701379097),(1529,1044962120431968425),(1530,1121530463808970968),(1532,1121523315305160857),(1538,12618090910408166268950),(1541,309521584070535900715876286496),(1542,1139547609419415733),(1543,11437373169657520209951),(1544,1139544312226996437),(1545,1139547609687883957),(1546,1697892797673570336),(1547,9335169527061367455961),(1548,9335079443521531822237),(1549,5132046388157954950503711359869073),(1551,869297544366366874),(1554,596758433233301074223644999712),(1556,626472924513747514806054297794),(1560,1062978719844114637),(1561,1139543212648267957),(1563,75264635322574957228515506),(1564,1139540462862344379),(1566,1139544312226742453),(1567,2332704912893443004169322554933273),(1576,76171292834334579537576138),(1580,9335169527061367455956),(1586,12765561280206010277917),(1587,116009685147786),(1588,37783175050993312446734415),(1590,12214255663),(1594,1139541008456212510),(1595,1094503917571096746),(1598,4464548965583463874585),(1604,1490998),(1607,16107618358),(1608,1094503917571219669),(1612,616566986015765833424005963970),(1614,1094478076094881962),(1615,1058470171877130378),(1621,869295894964723857),(1625,1103514961828012178),(1626,571996609764109550677930729494),(1628,873796744135131270),(1630,1040455772025569414),(1631,8892267485169968095368),(1634,76473561110659443088392348),(1637,11437499272096421175334),(1639,123154966773807),(1641,1121528813870399654),(1643,1121528814205796553),(1644,16107962464),(1646,10604380207),(1647,79170072076319),(1648,86871082909743),(1650,72846525446946367144100034),(1652,36574286124867380446691360),(1654,1094503917571063974),(1655,1094503917638443174),(1656,102816753819818),(1658,995415378779332754),(1660,1139539913509134509),(1663,72846340947976033335263408),(1665,1139543212648366256),(1668,1135026963334570077),(1671,1139547611231781052),(1673,123709286932626),(1679,8892141388778314014750),(1681,1139516821147680944),(1684,1121528814205984944),(1685,8043744303020015943879),(1686,36574286156395326550442016),(1689,56221839824645732097507474),(1691,9335174003719671251113),(1693,9335137965575863779358),(1698,1117015863091470423),(1699,1117015867252736089),(1700,963853889651286094),(1706,8892199937224012447774),(1707,1062978719844090060),(1708,8560298174177856389209),(1709,1121522216330772632),(1712,65288783476248604570755208),(1714,1067476271016509584),(1715,67707852749232456374354064),(1716,1008925627905581208),(1719,139104127549536),(1721,119860794843274),(1724,15772459226),(1725,16175112368),(1726,1135033558256771143),(1727,7084252339176946802713),(1728,9150666051479267508390),(1731,1121530463808970936),(1740,9335137998014611202235),(1745,13651113095330339184727),(1752,103367400738063698075312153),(1754,68915671624569631903293594),(1756,1094478076094898346),(1757,1094477526137757831),(1758,68915671629080378624761991),(1759,9335169527061367193780),(1761,5132063722038993922395282962063532),(1762,136903225057464),(1770,1013416031379914905),(1771,1013416030842986649),(1772,11437499272096421175318),(1773,1139543211641364653),(1776,16980484143),(1779,98967590600782),(1785,9187564043226314096808),(1786,1008905284121591904),(1788,1139544861982597307),(1792,15704719384),(1793,16644915320),(1797,1035926881885814886),(1799,1916975),(1800,981891933634019483),(1803,981863889644412975),(1810,1121523315305357481),(1811,15033172015),(1812,1835104),(1813,41875225666782005104206695762565955729),(1814,2072813),(1815,16711983320),(1823,117658348077103),(1824,1139543212647907409),(1826,1013428677374115933),(1827,8966135553199758000274),(1829,1121502422235340957),(1830,11437274089915626496022),(1832,9335137998015349260457),(1834,1013430876397371481),(1836,7674750854956036858001),(1841,1139547611231649980),(1843,13023919262985399754778),(1844,14362001455),(1845,1753174),(1852,117657408553007),(1853,129206173704365),(1855,1085497268072161425),(1856,1085494517279621265),(1863,9298276025712023183453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305c116822f0a0d 0x18fc72881d11756 0x3bc16d81250c1a 0x7540478a6d0b2e) (w 0x13401e839701b6 0x12ea01ec67700ca 0x34409584df016e 0x3844363805280cb)) (q (w 0xe540bf80cf0e0e 0x23c2cb859b0406 0x14e02680db03aa 0x8245f3835b0519) (w 0xd041b140d187a2 0xfa45a786d30ca6 0x114c536859701a2 0x75429585c30e12))) (q (q (w 0x1c1c360804d01b6 0x4e4029803d011e 0x194a068c04d011e 0x3b637e84530bd2) (w 0xd8c2248bf90b9d 0x170c2cb80ed139e 0x23c029803d0a56 0x3441cb80db03aa)) (q (w 0x10c03240ed809a 0x122c24280070d82 0x1664076835b169e 0x14ac2e18a6d0b2e) (w 0x7540478053007a 0x134068839701b6 0x19615a806a8087 0x51c35383e711f1)))) (q (q (q (w 0x257c4898b690986 0x19402188870412 0x1c40688365072e 0x36c029803d0a56) (w 0x16642cd8e6b009a 0xf60478a6d0b2e 0x177c598806d06b9 0x10e1a48a6d08e6)) (q (w 0x10c31e848b04f5 0xdd44448e2d163a 0xf404785970b36 0x1a5c1e0404382da) (w 0xaec021404d86ba 0x20aa01ec08f007a 0x24b2021c89d0a0a 0xccc5d3405380ea))) (q (q (w 0x1b617283a680cb 0x12746028a9b18c9 0x1d634487b880e3 0x1392047c33715f9) (w 0x34653981650516 0x36e69484531705 0xad471782e100d5 0x219a035ce630e96)) (q (w 0x10340fa40ed835e 0x1f6c3ae829c81df 0x1ae134806a81e7 0x42e31f8c3105c5) (w 0x34da087c3791939 0x123408787f50076 0x193c40c403b8d6a 0x2d6c1f4410f893a))))) (q (q (q (q (w 0xe8c51a41139922 0x2462b780908257 0x263c4dc8da31301 0x2272097c5d90ba6) (w 0x27744cd884b1b62 0x57c5b941399312 0x2220acc84d113e 0x2dd472380bb016e)) (q (w 0x2943184089857a 0xb1452e8cd2814b 0x18545e686e882bf 0x3e607c89a282c7) (w 0x391a0b2c50314a1 0x1684735417f856e 0x14343e1418181ce 0x66630489c4830f))) (q (q (w 0x19ba0cec597004d 0x55460f41a19526 0xfd43568606835f 0xbdc0c3820d080e) (w 0x39c18a8033050a 0x1ed43ad872d0a02 0x156c4e087ab14e6 0xc7c28682a48067)) (q (w 0x2ee40794187837a 0x2c4a079c63f0fb6 0x281c1d141d1904e 0xa1c304835883af) (w 0x75e0eb87da83b7 0x1cca0fcc23117e5 0x17c46b420194e6 0x82609f885a840f)))) (q (q (q (w 0x20e2106c4590319 0x9fc550417182e2 0x72c6a2406b80d6 0x33b4160422f89fa) (w 0x332c137834e8477 0x128c0b8423f8552 0x93e6e1842c848f 0x94e2a586991655)) (q (w 0x4f41218123139d 0x1ad456c413d80be 0xdfc02f8a2d04b2 0xef42098af084c7) (w 0x80c1bf805f0776 0x398c1508ad884d7 0x7f41bf805f1872 0x9ee01e802684df))) (q (q (w 0x9bc0ba818f03c9 0xf46918121051e 0x9ec1318b5704d6 0xa04114426b827a) (w 0x80c1a38a7104a6 0xd741358b5703fa 0xdfc09e827b04c6 0x18ac01d413d80be)) (q (w 0x343c21686b30a32 0xdfc543805f0d6a 0x47201dca71027a 0xdfc02f8df90c2e) (w 0x8a601d85cd007a 0x7e471284150b15 0x1b0c26c852d1a6e 0x4f42e7803d0452)))))) (q (q (q (q (q (w 0x7e414642298076 0x1ba42df8531082a 0x8c411684d914e2 0x19bc09e852d1a6e) (w 0x2a1c01d805f1142 0x1b92129c6c306fe 0x14b469b822d0462 0x472131c13d04a6)) (q (w 0x348c1dd82a103c6 0x37e413181ff05b2 0x98e538837f04a6 0x2b626d80ad01a5) (w 0x792069c33705d9 0x8c414a86eb0b7e 0x34c2968d37045a 0xd740d08175015a))) (q (q (w 0x2a1c129826306be 0x1baa0bac13d06fe 0x34dc116823109a6 0x34c0e7852d198a) (w 0xd740ad80ad0342 0xdfc543876306be 0x1bac2cf812c815b 0x34dc1168231039e)) (q (w 0x17c29688a10cde 0x34e1bf8a870ec6 0x348c1dd81cd0541 0x2b406981ff05b2) (w 0x2b6538837f1bf2 0x92c2cf8c310b19 0x34e26c8cb30016 0x73c069818f06bd)))) (q (q (q (w 0x1b0c37d88a10cde 0x8a40ba8763015a 0x4f41bf8a8700be 0x17e429040ad8076) (w 0x228461c86450c56 0x8c41bf803b00be 0x1f9c2968d37044a 0xa32069c13d015a)) (q (w 0x2c125862b0bf2 0x8c411280d31966 0x1f9c29688a11a6e 0xec0568b2b1872) (w 0x4f41bf805f14e2 0x2b602f80bc8077 0x2f635e82b90919 0x34e42380e71211))) (q (q (w 0x23ea096c5550979 0x17c469866b00be 0x1e5c3fd84e682eb 0x191415382f50eb2) (w 0x4142fe418f9ca2 0x93c153869705ea 0x4161858645085a 0xd7c09a8bcb18e9)) (q (w 0x1d043ad82f5054e 0x17ec1f584e70f32 0x33bc20085f30c56 0x89c11a818f020a) (w 0xdfc14a83b90616 0xee2082c05f0062 0x14b433b829b073e 0x7346a38109020a))))) (q (q (q (q (w 0x4f41bf8e6b03c6 0x5d43c1805f0076 0x4b43ca4105832e 0x223c446812d8c5e) (w 0x37e20d0c82b0182 0x1994353806f1042 0x1544063805b0c5e 0x79401885d10342)) (q (w 0x65c0ba813d1cd6 0xec6a3866d020a 0x4b4432405b8582 0x11e459540c790ea) (w 0x2652096c6a701a2 0x33a433285551b32 0x189c4cd8315025a 0x1d8c063862711c2))) (q (q (w 0x20f2063c37f150e 0x1d8c06388290c4e 0x3662063c37f150e 0xd7c322813509e6) (w 0x1d6c54c82f5054e 0x26343cc8793093a 0x39ac0638b0b1352 0x65c0ba813d06fe)) (q (w 0x16c160803b1a8e 0x2f402d859f017a 0xc2c113818e80b7 0x14b414b860d0772) (w 0x4f41bf8e6b00b6 0xec6a3878302ea 0xa5c72883a080b7 0x4d40ab883c818f)))) (q (q (q (w 0x155416f835f02b6 0xb047008d99094a 0x20bc063852d017a 0x16c08480e7107e) (w 0x4f41bf8e6b1a8e 0x5d43c1805f0076 0x41466e405b832e 0x16e02d81cf0062)) (q (w 0x31e41f80e71351 0x269c0698a1b0431 0x16e02d867681a7 0x180c2d686db1355) (w 0x82c2fd89f30f56 0x27d41f5873d0e72 0x4162d58a031796 0x213c0d8812d19d1))) (q (q (w 0x414415889d111e 0x39ac2e8815b0212 0xb6418581750f06 0x18ac09a80bd0582) (w 0x2bac02c83bd0ade 0x2cac2aa877b19e2 0x17c5788d4705ca 0xdfc02d83bb0076)) (q (w 0x27f430f8748817b 0xe7c1168a870ec6 0xef42b7862b1656 0x33c41728aeb00b2) (w 0xeec02f8af10ef6 0x6946b7410586fe 0xeec18589f5048e 0x4b41058d80825b))))))) (q (q (q (q (q (q (w 0x2f4082810918ea 0x8b401881750f06 0x18ac09a839f015a 0x2bac02c83bd0ade) (w 0x17c578877b19e2 0xdfc02d83bb0076 0x4da01dc27b007a 0xcac34140598bc2)) (q (w 0x234404385cc80b7 0xb02056c05f0c12 0x2f5419540bd8d4a 0xdac2f641058d06) (w 0xa5c6eb412d827e 0x4f63be8c0c826f 0x55e14389b702bd 0x5b40adc4eb1259))) (q (q (w 0x8043d5417590fa 0xd44103418f81e2 0x25a42d489148343 0xc40e7c07f12f6) (w 0x10720f1c597007a 0xbc21882830c1a 0x89428f41e58b96 0x79420e8cef06b2)) (q (w 0x78c21885170506 0x172c2cb8d79005e 0x5d4092887d0f06 0x122c33b41e39572) (w 0xdec0f140d781ae 0x90c026859b070a 0x16641c5404d8b2e 0x34a432185cc8403)))) (q (q (q (w 0xcbc5a0420b88ea 0x13743cc87eb098a 0xd1410cc2c1057a 0x1422114c0e3063e) (w 0x2e12121c7c90d7e 0x38c281846d08ca 0x93e54b82c08497 0x6060c085a71071)) (q (w 0x33a2129c5cb0369 0x1292131c0490cf2 0x230c674426b8d4e 0xadc160426f8092) (w 0x9fe35c82c084f7 0xb02145c69d0581 0x1a8c160428f8d42 0xa962e582c08543))) (q (q (w 0xb02156c6890b99 0x12a416042af8d6a 0xade25582c08567 0xb0215cc4ad0581) (w 0xaf416042bb8962 0xb5635b82c0857b 0x1efa15fc2bf0581 0x1a242e742e18d12)) (q (w 0xb9e3448b5085c7 0xb02176cb530581 0x1f2416042fb979e 0xc0e3448c588603) (w 0xb02183cb2d0581 0x2324160430993f2 0xc6e46682c0862f 0x18a2190cc110581))))) (q (q (q (q (w 0x2e94160432f8d12 0xcfe34484a08667 0xb021a5c8d50581 0x1a2429143518d2a) (w 0xd6e50a82c086a7 0xb021aec6890ea1 0x314416042f185e2 0xdae48e82c086c7)) (q (w 0x12e21bbcbb30581 0x36ec16043798d12 0xdfe5cf82c086f7 0xb021c1cdb90581) (w 0x1a246df438b9a1e 0xe7e344848e8733 0xb021d0ca570581 0x391c16043a397d6))) (q (q (w 0xe9e63b82c0874b 0x48a140c2810581 0x41c16041238d12 0x8863448220820f) (w 0xb0205cc0b90581 0x1a6c16043b991d6 0x1263448048877b 0xb02040c6890101)) (q (w 0x107416043c196aa 0x30e06182c08787 0xb021e2ccef0581 0xbcc1604087810e) (w 0xf965b282c085e7 0xb02134c2690581 0x6d416043e78cf6 0xad615a82c0836b)))) (q (q (q (w 0xb02017c02f0581 0x44c160417f82fe 0x4be344812e8227 0xb0209cc6890271) (w 0x1ac16040898112 0x31e34480c680d7 0xb021f6cc3d0581 0x794160415782ae)) (q (w 0x78e0f182c083cb 0x82a026c04d0581 0x90c160420b8d12 0x94e12982c08487) (w 0x9ba131c68904c5 0x6f4400426f8d12 0x6660cc89ce8583 0x14044e08a7d09c5))) (q (q (w 0x6f404c43ef8aba 0xfce3398b7287e3 0x344a168c0d705a1 0xc4c50240bb8176) (w 0x333c01881b3092e 0x1a9c2ce8e6b086a 0xa4413080310e0a 0x15543268bd50526)) (q (w 0x81453d85710af6 0xa841c38bd287eb 0x4c1e783d106aa 0x2c540ba84968543) (w 0x1a9c1dc803b0b3e 0x25440178e6b0542 0x15ec2b883f512c2 0x8e20bac2ef0aaa)))))) (q (q (q (q (q (w 0x19340ba870904c2 0x2b4c6968e028543 0x180c0d9859d1cd6 0x1a04237851d169e) (w 0xee4150824f04ee 0xe44130825b0d4e 0x1c242678ddb0c0a 0xc8410282ef02ea)) (q (w 0x30a434341758c9a 0x30c13088e70c26 0x9a4157838b0aee 0x5d6326820502ea) (w 0x19b4009877905d1 0xc4335825c84d3 0x29ec309867f0f3a 0xa86326820504d2))) (q (q (w 0x96c1718b0f1389 0x193415087091152 0x8fc1d642a182ea 0x1dc401882c70626) (w 0xaa438f834f0eb6 0x181435386d6847f 0x1fac4e988270626 0xc411f85e50ac2)) (q (w 0x180c1c38365040a 0xde4130864d0d02 0x48c39b81750542 0xde41c3892102ea) (w 0x2fa11fc1750542 0x34ec078815d033a 0x1a9c1cb838706ca 0x8fc3268a1103a2)))) (q (q (q (w 0xa841bc8261040a 0x167c0ba81230062 0x19ac20240bf9cd6 0x6520aec2ef0062) (w 0x57405f803d0b3e 0xa841bc83970b3a 0xe6205fc1750246 0x2d20aec203070e)) (q (w 0xf41bc839702da 0x252a05ac1971552 0x8e412785a70bca 0xe5c130825b032a) (w 0x65c554803d0c9a 0x8e40e0810482eb 0x6fa082c64d0526 0x2aa40ba810502da))) (q (q (w 0x2d40cb82ef007a 0x6cc12b8030816b 0xe5c5388203007a 0xd0c6e24105816a) (w 0x9a41f48cd7004e 0x8140fe82030af2 0x193438286c114e2 0x16341498aa282eb)) (q (w 0x1c1436081750366 0x2fc32682ef0e12 0xf408280b514e2 0x5d60fe8df2820b) (w 0xbbc50b82ad138a 0x6ce1cb864d0716 0x6fe171810b1389 0xe5c326838b050e))))) (q (q (q (q (w 0xe2a0e0c1b3017e 0x6fe1cb864d037e 0x39ec10b80031ae5 0x5d460c82ad0e32) (w 0x7040df84251a52 0x2fc10281fd05de 0x6cc1cb864d0716 0x2e520d9c39706f2)) (q (w 0x75c1388031049e 0x8140fe8203024a 0x6ce32683970366 0xf6434185c10b19) (w 0x7844fe805a837f 0x13640df8121068e 0x7f410187090e0a 0x2aa41488a710c9a))) (q (q (w 0xe4440405b8722 0x216448c891b0e36 0xbbc02d41219cd6 0x271202dc1b3017e) (w 0xb8c2c8891f19f2 0x1a043108198837f 0xc4c13e81ed1396 0x201c1d8830d061e)) (q (w 0x1d8450487d30ed2 0x22f44d78367163e 0x164438a886d1272 0x414326824d0dda) (w 0xaa405f805b0366 0x82449841bf837e 0x1c2424289fc8383 0x1d7c45482ad0256)))) (q (q (q (w 0x193410281750c12 0x17d42d7891a82eb 0x1b5c35387030aaa 0x1db43b789f31482) (w 0x18ec4898911075e 0x7463408603124e 0x2c7c2d784fb1319 0x1da43b78a091482)) (q (w 0x16bc09f8e6683c3 0xebc23f893110b6 0x4fc4cd41e183c2 0x2c7c0e083ab0626) (w 0x2a0c2d787b50e3e 0x2a7a0e0c2ef03c2 0x15540e085f5008e 0x98413b846f03a2))) (q (q (w 0x5d40ae837906ca 0x16c0df80bf0366 0xbbc102864d020a 0x24b460a86d6808f) (w 0x5b40aec40512f2 0x180c02386050d4e 0xde41b282610d02 0x193417781bf02ea)) (q (w 0x16c0d98105017e 0x16e1c684a2808f 0xe541f683531389 0x18fc47e81b6817f) (w 0x14742bd80bf020b 0x4c17f8c190b0e 0x41460d40bf96fa 0x2df40098395017e)))))))) (q (q (q (q (q (q (q (w 0x18c04b40bf85fe 0x32fc00840638526 0x147401f80bf00c6 0x2df417f842f1832) (w 0x18e2c38013032e 0x4a419a833b0021 0x2cc54380118026 0x1ec03380cb02fa)) (q (w 0xe4c64480b51752 0x1624031805f14e2 0x21aa031c00b032e 0x1ee4d08893033e) (w 0x14741f4803f03b9 0x43c14740bf8536 0x218c01d88590197 0x1465c80f7016e))) (q (q (w 0x29c443a800b0026 0x2dc0668010816f 0x2fc26c857310ca 0x2c009855500d2) (w 0xa6c3258bac816f 0xec0658120820b 0x4465c80f71cd6 0x13642b9898d1356)) (q (w 0x2fc0cf80cd099a 0x142aa85ab016e 0x414034807b0026 0x2d4005819704ce) (w 0x65402f8c8914e2 0x1c414740b780c6 0x39ac01d81210a02 0x223406c8cb901ee)))) (q (q (q (w 0x133426c85730022 0x213c36480bf019a 0x1a405b80c1111e 0x322405a807b020a) (w 0x654133805f14e2 0x14009800b00c6 0x4ca008c555032e 0x32009c445006e)) (q (w 0x2072006c3350676 0x341db8133071a 0x134c26d80130ece 0x147472c83e88027) (w 0x221c44786c90026 0x41414d807b0022 0x29c405a819704ce 0x4e0ca805f1912))) (q (q (w 0x1ea2031c00d077d 0x1152034c8bb033e 0x16ac0318069006e 0xa6c64480b50026) (w 0x99c03d805f14e2 0x4e0088197032a 0xde45d81a90029 0x11140038297076d)) (q (w 0x19c0be80cf006e 0x440cb81670946 0xc8c1c985890af6 0x29c405a86ed0026) (w 0xeea01bc05f1912 0xe4c0cb8037001a 0x322453880b50026 0xe4c2f7400d80be))))) (q (q (q (q (w 0x3401bc1970026 0x342b58030801b 0xfa424c8aae801b 0x4c2c388870b12) (w 0x31d43bd4067801a 0x25468f80311ac2 0x10bc28e803f00ce 0x221c1f4819716fa)) (q (w 0x4c2c38589001a 0x19e0e98d54807f 0x18c1db84450ecd 0xdc64480b500ce) (w 0xfc02f8a710726 0x4c0088197001a 0x124c1c98a86801b 0x36009800d1342))) (q (q (w 0x3466c40119512 0x16aa009c1890b0a 0x4a01bc189007a 0x343778037034a) (w 0x62401b85850062 0x2b4c0dd881e8027 0x128c17284a50bca 0x345388bb715e2)) (q (w 0x26402f8393032e 0xc2c5d1400d8b0a 0x9045db82a9180a 0xec44c8923132e) (w 0x17c64480e715a2 0x15ec04c800d1cd6 0xd4a006c0130b0a 0x198c1da893b0a3a)))) (q (q (q (w 0x24dc495892d0cba 0x16141f88e28806f 0xfa401b82c0807f 0xfc49589371266) (w 0x161c2c28099001a 0x442d085890af6 0x3b2006c5850026 0x35fc4994011837a)) (q (w 0x3401e80990022 0x30fc08a80708023 0x223a01bc13f01ce 0x197c23e403f8d92) (w 0x65c02d80ff00c7 0x10428e810280cf 0x21ac0cb806701be 0xf7c1ee81b110be))) (q (q (w 0x3401e803f10ba 0x32aa034c0110026 0x37c6ec82950616 0x30143cc80670eb6) (w 0xec20480e710b2 0x29ec43285a11cd6 0x6c4435885f00d2 0xfc42e805f1912)) (q (w 0x44009800d007a 0x1042448cd880cf 0x18c4d3404192a2 0x15dc0208df500b6) (w 0xdc4c6857314f6 0x65c735803b1236 0x217402f8c890aaa 0x25440088013007e)))))) (q (q (q (q (q (w 0xf403388671342 0xf401f85a1001a 0x4604c8013001a 0x206c41f81ad10cd) (w 0xf4008801390a6 0x19744ad400d801a 0x166c01380988023 0x10605880bc807f)) (q (w 0x16e1f085dd08c1 0x25a445789450045 0x2764069865d00c7 0xf1c32e8d4880cf) (w 0x3364033ce6b00ce 0x168402f85e300d3 0x70c56a81c9032e 0x18a03dc59b0b3e))) (q (q (w 0x38a431080638cd6 0x182401880ad1ab2 0x166c2f18ad500f6 0x65c2d08e6b0b3e) (w 0x1ee19b81c90386 0x256361838d0751 0x166c2d0833700f6 0x29c433b407b8392)) (q (w 0xb6c6f08be0815b 0x167c33b81230062 0x6042aa80708163 0x21844b4891511f6) (w 0x1594707866b1866 0x1684735859f0062 0xec0568d470162 0x70c2d0805f0b36)))) (q (q (q (w 0x119c1f740718392 0x243442b883102ca 0x121c5bf88fb1202 0x2b542d08e6b0312) (w 0x1a2058c59f0b36 0xa44105406995aa 0x2d61cf815f00ea 0x167c2d0805f00d1)) (q (w 0x106c6b240698b36 0xa1c05a82910d02 0xe7c034815f0c12 0x166c2d085e300f6) (w 0x7240e681c3032e 0x1a602f807113ce 0x25ec40a803312f1 0x197c4b4896b1072))) (q (q (w 0xc403480b10cd6 0x70c0e681c900e2 0x166c2cf85e3032e 0xce2d0805f1cd6) (w 0x20c73585e500c5 0xc4713803115aa 0x167c2cd85a10bc6 0x7da009c59b0026)) (q (w 0x18e019839f011e 0x26ac034c6a91181 0x246c4d2855300c6 0x20fc24e80370cc6) (w 0x26344b58867135a 0x2b542d08e6b1342 0x3224009859f0b36 0x5b407d403780be))))) (q (q (q (q (w 0x7dc0e34037806e 0x356c1cf86091152 0xcc5a5859b0b42 0x1ee137897880e3) (w 0x351c018830b0cd6 0x128c14d80711956 0x168402f85e300ce 0x167c2cd8ad50066)) (q (w 0x18a01bc0370026 0x4b448d40638aa6 0x269403489ab00c6 0x26b441f849d0cc6) (w 0x2634480896b10ce 0x39ac00980371342 0x166c56a85a100be 0x4e2cd80270b3e))) (q (q (w 0x25a44bc80490c5d 0x214463680378cd6 0xe3c16d40639cd6 0xe7c72580718aca) (w 0x4c013803100c6 0x168402f859b0b3e 0x19c41f40138066 0x29840138555001a)) (q (w 0x38b43bd400d80be 0xc2041cbb700cf 0x2f74116808300e2 0x1c62cf8393176e) (w 0x19da006c1230019 0x2e72041c1250d9a 0x4fc429849d1a8e 0x20cc12383370aba)))) (q (q (q (w 0xeec414883f107a 0x20c16d838d0a16 0x166c2f18071001a 0xec0198e6b0b3e) (w 0xeea006c5a10026 0xd1a033c38d00ce 0x19c02f80ad0106 0xcc009800d0222)) (q (w 0xb6c14b8676801b 0x341dd83bf0722 0x4c019859f00ce 0x2e0c1568358801b) (w 0x57a009c60903ae 0x4e6bd80131152 0xfa2019c5db00b5 0x16e297842501b6))) (q (q (w 0x8bc2a6847705cd 0x39ac6a386091706 0x153400982e680cf 0x49c3048b83064e) (w 0x35244b540138f82 0x4c120865d00e3 0x1cc4b340839a8e 0x19e2039c5a1102e)) (q (w 0x25e401181871c82 0x22bc4a28839102a 0x19ac2f28e0f12d2 0x6840dc85e30aca) (w 0x20c2b280131c4e 0x167c2d080730062 0x4e2cd800d0b4e 0x19c038865d078d))))))) (q (q (q (q (q (q (w 0x30143c88ada80cf 0x23ec40a81810622 0x19ac4b4892d1072 0x39ac0188e2700ce) (w 0x6e42cf85a10026 0x4e2cd800d0b4e 0x2b345c1854d00b5 0x14cc019867700b7)) (q (w 0x166c2d385a10026 0xc0c1b6815e8027 0x21846f0854d099e 0x157433c80f31866) (w 0x22bc4a280230aaa 0x178c2f2866b1c1e 0x385c18e40678066 0x19e66781b900ce))) (q (q (w 0x1c2039c5a11cf1 0xa8c03980670cd6 0x169c2cf85a10312 0xc4009859b001a) (w 0x95c361804e8027 0x19e43ca404f9c1e 0x35240278ab9037a 0x39c19c866b12d6)) (q (w 0x21440188e6b0066 0x169c2cf859b0312 0x3401885a10026 0x13e0188c6d0cee) (w 0x2c740de85550f29 0x378425b896912d6 0x11c0738ab90cd6 0x351c0188e6b18da)))) (q (q (q (w 0x13c031803f0aca 0x167c2cd85a10062 0xfe00985a7001a 0x2c744308397096d) (w 0x30942aa855d0656 0x39fc0de831f0046 0x25144a3896b12f2 0x19ac6f08969115e)) (q (w 0x351c2f185650bca 0x11e74789aa8047 0x6f433c831f092d 0x19ac4b589790092) (w 0x39a2011ce690046 0xa4c3bf404f8b42 0x3a041054063884a 0x169c00980230aca))) (q (q (w 0x3401f81a10b42 0x1592033c59f0b36 0x19e00980670526 0x2cbc11281610441) (w 0x34245b04073853e 0xa41758e2b06e6 0x361c0c8819309aa 0x1f1423d8537024e)) (q (w 0x57c28181bd064e 0x182414c8e29084a 0x8c019827d00e6 0x169c009803f0342) (w 0x167c2d0859b001a 0x11d2027c067009e 0x10943bf8e810cfa 0xc9c33e81ee80e7))))) (q (q (q (q (w 0x1592019c0330662 0x8c033804f00e6 0x4c2d3859f0b42 0x166c006803f0342) (w 0x362d3803110a2 0x4e23a842100e9 0x1b6a011c16d12dd 0x2c6201fc4e514ea)) (q (w 0x152467a404f8622 0x1ce01183e880cf 0x2e2203ac0231675 0x8c18040838046) (w 0x1e0118006811f 0x1df2056c023065d 0x8c5e340b18046 0x2de0118c98816b))) (q (q (w 0x33fa05fc02306b5 0x8c6da40c18046 0x3360118dbc8197 0x1492067c0231835) (w 0x8c08040d38046 0x37e011858281b3 0xf0a076c0230a39 0x8c16840f38046)) (q (w 0x3fe011827081ef 0xb12080c02307a5 0x8c16541038046 0x43e0118272820b) (w 0x4aa089c0230225 0x8c0af41158046 0x1ae011806a8243 0x802091c02303c9)))) (q (q (q (w 0x8c12141298046 0x4b601181d68257 0x4f209fc02302ad 0x8c02d413d8046) (w 0x45c07781188047 0x33c4375405b8882 0x3340b040ef9722 0x4b2066c203064e)) (q (w 0xecc223827d06ca 0x19ac46c412d8626 0xec4994157928a 0x134161415f935a) (w 0x28a0b0c2df00b2 0x2fc21b81238246 0x5841a583df07c6 0x8ac152802f074a))) (q (q (w 0x1411d82150612 0x5841d240bf8006 0xa9405f82f10b32 0x85400283090456) (w 0xa9465e40bf8476 0x1040c24161817e 0x113c0a982bf0172 0x10dc412862d03e2)) (q (w 0x2240518c9f079a 0x19c3a34041805e 0x75406a40679a26 0x1b3a051c183030a) (w 0x28c18b80df0c1e 0x18d405280670516 0x18dc081805700ba 0x3c0058b0902fe)))))) (q (q (q (q (q (w 0x166c01e81e30082 0xc2411582a5005e 0x8ec0b0805f017e 0x414323808e8083) (w 0x93c10882f900b2 0xa9422680730592 0xf4477808e80af 0x2c1d284b500ae)) (q (w 0x105c1fb84370696 0x113408983a700e6 0x15e02083cb054a 0x166c30e818503c5) (w 0x13441bf843900be 0x1ac05282b9077a 0x93c18383e505aa 0x1041e5844d0226))) (q (q (w 0xa9402b83170636 0x7f430f837680cf 0xc1ff406b8cae 0x11341d382b3086e) (w 0xa9402b83df0082 0x84c01783fe8147 0x104226824f0c6a 0x4ac152805707be)) (q (w 0x1aa051c0670146 0x113412780a3005e 0x19c152805707be 0x13b46954057807a) (w 0x166436e837680cf 0xa94033828b011e 0x34ca033c03d0082 0x14016802b0dbe)))) (q (q (q (w 0xffc1bb804d017a 0x1664079834b1a56 0x10415281b517ce 0xaec0fd402b80ce) (w 0x1f74695836b07fa 0x355c1ee802b011e 0xf402083cb054a 0xb602b833300ba)) (q (w 0xa9401683e31aad 0xddc0018122805b 0xf7c020802f07fe 0x18b401e83e306c6) (w 0x1361528057005a 0xac047802f1a55 0xae026803d0082 0xe94044800b0491))) (q (q (w 0xd2c11280590e92 0x105c1fb83630182 0xf2c15283dd0592 0x97c316803d0082) (w 0xac0268057005a 0xae0cd80068017 0xc2016c02f0b45 0x1c116823300f2)) (q (w 0xbc1d2400786f6 0xaf40aa814d06e2 0x5dc1c08385000e 0x1e0a5838302e6) (w 0x2f9a020c6110789 0xbc026c2a50652 0x19d45ed80578c2a 0x176568899711c2))))) (q (q (q (q (w 0x1ba42e1861901bd 0xd042cd81e30a56 0x65c3ff867680cf 0x166c335805280d7) (w 0x23e03580798062 0x28e47181bd11ad 0x4942b280571729 0x23c04c80a300af)) (q (w 0x69c00a406b80d6 0x24007892b012e 0x170c033887d02f6 0x2ac013859b01ae) (w 0x8c409980a70262 0x272437482d5046e 0xd040cb81ff16d2 0x14ac013400980d6))) (q (q (w 0x19a004c06b0012 0x37540f181d50022 0x58c37483750462 0x9c2cd80d70a56) (w 0x143c2ff400f8682 0x4630883310422 0x49400ac00b0f05 0xcb41ed853080cf)) (q (w 0x1ae14b808d159a 0x2844046c1130519 0x1ac6b481fd0cae 0x23e017800f00ce) (w 0x1ac0478e250519 0x23e017800f00ce 0xcf40478281020d 0xbc007806700d6)))) (q (q (q (w 0xbc03589ce811f 0x23e0478067001e 0x30c09280b50119 0xbc15a82af1ad2) (w 0x1e0a04bc067001e 0x3c0338d690226 0x49437080c3005e 0x335c04689ce8147)) (q (w 0x14c431c83d70836 0x35a435382d50de6 0x1064372408d805e 0x146c3d68a7f011a) (w 0x19c05184fd0ab6 0x23602e8009001e 0x14c420d8cd719b1 0x44c3728ae905aa))) (q (q (w 0x2344a8872f0c22 0x25c0518d6903fa 0x236017800f00ce 0x14c420d8cd713b5) (w 0x44c3728ae905aa 0xbc6b481fd0c22 0x25c051808d12ca 0x23439a800f00ce)) (q (w 0x1064374408d812e 0xdb2051c08d0662 0x248a052c16308a6 0x9044d3893d0f5e) (w 0x29e01789db15a2 0x1cbc055c55b0a75 0x1c433380f8816b 0x2de439a8e6b016a))))))))) (q (q (q (q (q (q (q (q (w 0xdb403982270c72 0x18540b180a50dd2 0x1a9c01783b9014e 0x35f2053cb6905aa) (w 0x2ba41138ae30082 0x58c05286e908de 0xb540fe802f0c2a 0xbc73589db16d2)) (q (w 0x58a020c90f1286 0xbc02089db06da 0x2f9a020cb6905aa 0x10442640a5854a) (w 0x25c04680a3135a 0x1060078067011e 0xbd424f81eb0e25 0xdbc07383110fda))) (q (q (w 0x2d4052865a816b 0x1d6c5398c8f139e 0x175c12a87b50f56 0x140c055851b00aa) (w 0x39ac5b486a70436 0x1560b88349005e 0x11bc1b682cd0905 0x1a9c2ad805502c6)) (q (w 0xbc7358b6905aa 0x25c04680a3014e 0x240078067011e 0x19c714805d0082) (w 0x15642ab86b08013 0x42c619400f82ae 0xae066802a805f 0x16c2020c00d0e5d)))) (q (q (q (w 0x63c54440558a06 0xbc087405d8b62 0x261c1258846805f 0x2c62046c9a70356) (w 0x172047c0e10346 0x24f402f890908ca 0x211c0468241034a 0x269c4c3889912ea)) (q (w 0xa3400589ce80bb 0x25e0ab8716811b 0x22ca051c15707a9 0x55c38540a582ae) (w 0x2d60ab8148814f 0x7d2054c1570151 0x55c12840b982ae 0x60ab8000817b))) (q (q (w 0x16a05fc1570419 0x1c1e0405b82ae 0x3062cd81e2800f 0x92a061c05f0341) (w 0x31c4bf40cd834a 0x35610a835c818f 0x17fa079c59f13a1 0xc5402d40f98fee)) (q (w 0xaac05380a4820f 0x81a052c2f50d56 0x42e2cd805f0c92 0x43e2cd803d13a1) (w 0x73c06a80fd00a5 0x19ac7078ab90016 0xf4002805f0062 0x166c43e859b0b2e))))) (q (q (q (q (w 0x17da002c031172a 0x218432180e913ca 0x22245948a591c1e 0xf4335897906ea) (w 0x1d3c24e80d70b36 0x3f406c8ba70616 0x166c01e805f00ca 0xaa032c10b000a)) (q (w 0x20e41148979050e 0x1d3c33583751112 0x35c2cd803d00ca 0x166c71f810b000a) (w 0x165c2cd839d0b32 0x24466e402b8062 0x2c00380250062 0x85401582ed0182))) (q (q (w 0x166c2cb800300be 0x25e2001c00501ae 0x259c4b488390452 0x17c2b4807f12f6) (w 0xc40018b94800b 0x139c00d80be8007 0x1cfc3cb8119013a 0x38460787590e56)) (q (w 0x27400b80b4800f 0x2e2012c04b0232 0x16c420680170ab2 0x290408c81170b5a) (w 0x2ebc02587590e56 0xae07081a505ea 0x16c400b814500b5 0x290408c818d0b5a)))) (q (q (q (w 0x3840d2872b0e7e 0x15643458b9c802f 0x29c05182b1028a 0x32439287270e9a) (w 0x103c00c809f0992 0xb3c0d28119022e 0x102c05280a88097 0x16c40a2801f0ab2)) (q (w 0x1ce43da818d0b5a 0xb3c02587290e5a 0x1d6457a86db05ee 0x38401580170fd2) (w 0xd200bc50d034a 0x20e200fc40d010a 0x2bd201ac979062a 0x25e402486f515da))) (q (q (w 0x2f841e2863912f6 0x4441a38235044e 0xcf4090404b80be 0xd1c025828880cb) (w 0x2d2c1b2839300ca 0xa6c1c780770e8a 0x19ac4ba805f0222 0x19ac4b880310cbe)) (q (w 0x322407d80310cd2 0x19ac088819700be 0x20540de8ab90062 0x12e0dd80310cd6) (w 0xe5460985890279 0x36c0588bf480cb 0x1824040824480ef 0x16740168677084a)))))) (q (q (q (q (q (w 0x1e0c37685990b42 0x36c05881268103 0xa32042c677084a 0x27141718735005e) (w 0x16740168081010a 0x1e22040c5990b42 0x40a042c6091a06 0x88c669826d0c9a)) (q (w 0x29fc3798085055a 0x1a9c17285af0f5a 0x34a403b846f0c72 0x2043c184251706) (w 0x16742cc85a1005a 0x2060708bae80ef 0x19203bc0770ced 0x251c33c886100da))) (q (q (w 0x1d0a032c5550b3a 0x1b633c87350cce 0x251c33c80db0201 0x19ac7078565172a) (w 0x1de2ce80770062 0x16b431584fd01dd 0x1ce423787ab0cfe 0x23ec070818d08e2)) (q (w 0x383c16d847b1be6 0x2160188b950c12 0x8b40fc84f1024d 0xd841708d728123) (w 0x99473d8283050e 0x244042825904c2 0x383c5ca883905fa 0xb403e8031004e)))) (q (q (q (w 0x8f42cc85a10b3a 0xd82042c67700ee 0x25ea048c25904c2 0xe2449687830abe) (w 0x276430836506fa 0x1e0c09384f10bfd 0x27e11682250462 0xd7c02c8d870f05)) (q (w 0x27c16d8aeb013a 0x1dc048859d0cee 0x21409a813b02da 0x167408f4059847a) (w 0x3b467040858b42 0x144c05886410ebe 0x24b2048c4250b42 0xb940e782db0522))) (q (q (w 0x2440938bf504ba 0x21403e80311c1e 0x19dc04f823d0b3a 0x1663c1805900ee) (w 0xb6a03ec59d0235 0x19e40328861142e 0x15542ce866b1c1e 0x1f402c855d0062)) (q (w 0x38a403b8677013e 0xc5404040598b32 0x1de2cc8e2880cb 0x33740678365145d) (w 0xc146f0886104f2 0x251c5ca8565039e 0x1f61a4866b09ea 0x1f2032c2a900c9))))) (q (q (q (q (w 0x19447d801d04ea 0x1bc4442897909ea 0xc4013866b1072 0x16742708349005a) (w 0x16411e85990b42 0x9ac131407d80ee 0x31f418f8ce906ca 0x9c70788390de2)) (q (w 0x16842ce802d0062 0x1644bc80770b32 0x19dc0b6805f125a 0x3842948016805b) (w 0x9c41c86f1006a 0x22bc4bc802d11f6 0x8f42cc816d12da 0x46c03e807700b2))) (q (q (w 0xe2408640178b3a 0x15740b6867910c2 0x3ac00b85550236 0x5e2ce807700fa) (w 0xb649881471221 0x147c34181f30195 0x69404c40359606 0x16600b89ed00ee)) (q (w 0x27b402c804b1055 0x5e2d0801700ee 0x16617282d9051d 0x15203bc04b1c4d) (w 0x15203ec46f1482 0x1e9a040c18f08ca 0x3b42598b250aaa 0x1b14059891500e6)))) (q (q (q (w 0x7146338d690052 0x49c372821503d2 0x7401981e708f6 0x16545ca8017128e) (w 0x25ac0ce8e0f0aca 0x5545de401d8b2e 0x151448a8861000e 0x14e445783111632)) (q (w 0x38c2cb896b034a 0x163a014c01712ce 0x23ec01485690536 0x94c29b8013003a) (w 0x25ec2b28e0f172a 0x25ac0d280710312 0x5c0ce88390b2e 0x89c23780f88027))) (q (q (w 0x4c6f3808b02f2 0x2e5400b8967128e 0x25ac70785650b2a 0x4e0ce88390b2e) (w 0x9942cd83c91bcd 0xdd406b867f0d0a 0x218416e80de803b 0xa7452c81df01ee)) (q (w 0x7fc02f8325125a 0x75472240858106 0x1e8c3f8816f0de6 0x171434687d50f9e) (w 0x83c04180850e92 0xf44bd89471c1e 0x25a424e859b1112 0x99400b89670b2e))))))) (q (q (q (q (q (q (w 0x35c33f86390d0a 0x20e00e81ff06ea 0xab44e2844308c1 0x2ae2042c03d002e) (w 0xd1447d831f00be 0x20c41c80e300d2 0x25e40248031172a 0x166c444803d12f6)) (q (w 0x259c2cb8969093a 0xb943714083802e 0x83c0418075020a 0xdd44a3801d010a) (w 0x1b8c36282e6803b 0xc40098cdc8107 0x25a418e808b8b3e 0x25ec41c804b0156))) (q (q (w 0x20c27e801d12d6 0x12e19f867f0c72 0x1b9a048c0171cd5 0xe8413f854f15d6) (w 0x5c0b68070813b 0x39ac2828b6c80e3 0x5c7358043002e 0x10e04c80710b36)) (q (w 0x124204fc16d12f1 0x5b41ba801d0c12 0x2e52021c04300e2 0x20c01885650c12) (w 0x1c42cb80668107 0x5c2d140438086 0x28e006887680e3 0x1dc43a0872d0179)))) (q (q (q (w 0x1544fd87b50286 0x1c40068782814b 0x25e4066889c8153 0xc7c7168c248157) (w 0xd9425281248163 0x1ed4353877117da 0x2c4237805513fe 0x2c62cf80ab063e)) (q (w 0x6c00f87210e4d 0x139427380a10192 0x158c1d981170232 0xdbc3b8872d14e6) (w 0x1fac3ef8ce913fe 0xd5c3548c0b0a8a 0x2ac18f80b101e6 0x38c1cd401b8b3e))) (q (q (w 0xc7c338805d0036 0x167c0558539002e 0x38a402180910152 0x10ac015401b8186) (w 0x249c51f803b054e 0x11c5e589eb026a 0xe43ca874110ea 0x4e444e80e70f32)) (q (w 0x26f4465890d0146 0x6c73580431336 0xb41f9401f802e 0x5b4131402b9262) (w 0xa34482802f062a 0x1c400682e3138a 0x7e00d8043003e 0x1ca43a080bd02bd))))) (q (q (q (q (w 0x3443cc891b0ed2 0x31c0348147028a 0xfcc3178109062a 0x223c4d58901093a) (w 0x22e44cf898d0082 0x6c7358043003e 0x2044bc401f802e 0x3222016c90d113a)) (q (w 0x167c0168039862a 0x5c00d8e6b003e 0x20448a40478086 0x16c2d6406991ea) (w 0x1cac520802100aa 0x25b445787590286 0x20410f8dd900ca 0xb408480691912))) (q (q (w 0x6c735801f0b3e 0x1560238043002e 0x4b4612807d0edd 0xa202dc1250c7e) (w 0x16c0798c0b06ca 0x19c4066805d11f6 0x39ac00f859f005a 0x11c02180170036)) (q (w 0x6bc153800680b7 0x24b401d807b02d2 0x16c6448081115e 0x39ac02180550692) (w 0x7c29c80170036 0x7c2cf887d008e 0x1dc01840079c52 0x862003c0070037)))) (q (q (q (w 0xa943c1401f863e 0x49433b802f0077 0x25ec33c88f2808f 0x11e023816d122a) (w 0x11c044803b0249 0x1c00b809f0186 0x11e05589888077 0x129c25f84c1092d)) (q (w 0x139c01080970f1e 0x29cc0a18141098a 0x11bc5e0809316e6 0x22bc48a8975014a) (w 0x38c066801f12da 0x11c18f86710122 0x14e42cf80c310fa 0x1c02180170076))) (q (q (w 0x32d2010c01b1c52 0x64083403b854a 0x1eac08c82f70b5a 0x29cc0a1872d0eb6) (w 0xa1450188e50f32 0xe601080388033 0x2d0416b840d001d 0x4642d6851b0baa)) (q (w 0x1cb43d587df022e 0xa145c2879914e6 0xec3c1400f81ce 0x39ac073800f07d6) (w 0xe4644811b002e 0x840038043013e 0x23ea007ce29024a 0x21f400b8e6b019a)))))) (q (q (q (q (q (w 0x179c4b840398b3e 0xee18a83eb0076 0x45c012816b0b59 0x29cc3a0872d0f56) (w 0xa1450180190f32 0xec0924019862a 0x2044b688af0032 0x10c43e802d0072)) (q (w 0x42429c8e6b000e 0x8400b800f0b3e 0x2272003c01b1c52 0xac441400f96da) (w 0x24b433582068033 0x2672010c31f0856 0x1e643f58c0506ae 0xda41a28918804b))) (q (q (w 0x6600c83af02b2 0x5c33580051111 0xc42cd803d0b2e 0x943b887410032) (w 0x244007803d0042 0x10c00385970b36 0x38c43e400580be 0x166c6448005001f)) (q (w 0x13d2002c0070122 0x7c5b98a730e66 0x23443e8bc10cc2 0x10c482805f015e) (w 0x165c005859b01ae 0x140058877001e 0x1c048859b0b2e 0x3e01b8030800b)))) (q (q (q (w 0x244002803d0b2e 0x1c2cb8015000e 0x17c0b68052800b 0x322200cc0070b36) (w 0xf42cb8019001e 0x5400b8e6b000e 0x4940038597000a 0x2bac08e40058132)) (q (w 0x5c3f386c30a8e 0x30da003c597000a 0x34c13f83a304f6 0x1ca007c0170066) (w 0x35a437282b7083e 0xd4413f82fb064e 0x5c0078e0b12aa 0x359a00ac597000a))) (q (q (w 0xa1c03181271b8a 0x108a00cc005002e 0x132c2a7853115d6 0x5c13f809d0742) (w 0x13200fc597000a 0x1c2010c0170c22 0x73c55c40258312 0x9401e802b8062)) (q (w 0xce24c8114805b 0xa3c1538e4d1911 0x1d5c53784e5092a 0xde002827f0086) (w 0xe66c38045024d 0xee0cc8085139d 0x19ac2b286090039 0x1e0c01280050062))))) (q (q (q (q (w 0x60c05d83a0808b 0x1d422d82db0a6e 0x109418386090b76 0x4fc3af831905e6) (w 0xf406b80090016 0x940608783011a 0x2e002802d008a 0x246a012c0291259)) (q (w 0x940408933009e 0x72c0198c8901e6 0x1402186090a6e 0x39ac071800b0b2e) (w 0x22a012c1ff002e 0x19ac70780250f8a 0x2c01885650c12 0x165466f4025800a))) (q (q (w 0x3ca014c0050c12 0x1bc047881504ae 0x48400888fb0622 0x159448a80250052) (w 0xc455c866b1c1e 0x460058005002e 0x1824009829d0045 0x20c018866b0aca)) (q (w 0x5c0ff8203000e 0x4a003c597000a 0x1824037881504ae 0x1c018866b0aca) (w 0x1e0c00580050022 0x1e6c1f380f2800f 0x1db439e85430ada 0xdc066831100b2)))) (q (q (q (w 0x248456989070dca 0x94c00a81990e6e 0x140ff820304fe 0x1c00585970312) (w 0x5c73580e30bc6 0x15940148de68023 0xc43358e0f00ae 0x4600380050022)) (q (w 0x15946f382a503b5 0xc43358e0f00ae 0x1400b8011003e 0x1e3c180070016) (w 0x2e003800d10f9 0x363338c691325 0x29c000834d0439 0x3942f580510d26))) (q (q (w 0x294454e87ed01ba 0x25c424e8c0509c6 0x4bc00688af063a 0x293c3e78a7f05a6) (w 0x1eac3d6877114e6 0x1b439a85ad0f6a 0x166c2cf8041005e 0x26144e280af051a)) (q (w 0xb8c0038043155a 0x492000c0170016 0x76c33b400b854a 0x2c004800f002e) (w 0x36002887d0b3e 0x14c41d9827d1599 0x16401b84cb0eda 0x72c37280e70622)))))))) (q (q (q (q (q (w 0x66439b89cf120e 0x24400b827f04a6 0x21f42cf80090b36 0x1c000800d000a) (w 0xd0c00c8676801f 0x24006800f05b6 0x1443e859b0b3e 0x63c18001000e)) (q (w 0x600080790036 0x1400b83370129 0x21c1298198800f 0x5c00581da8013) (w 0xc4335804a8017 0x18246c380390d4e 0x1c0028337002e 0x26a003c0010cee))) (q (q (w 0x19da006cde70242 0x3e00b800500d6 0xa1c148833f0415 0x4633b801714e2) (w 0x14003800f001a 0x8409240078002 0x340058676801f 0x140038009001e)) (q (w 0x49a003c7830002 0xec33b8609016e 0x140038ad10ef2 0xcdc00881288013) (w 0xf4002839f0012 0x19c3c18001000e 0x604c80070b2e 0x2b42e14005804e)))) (q (q (q (w 0x43c00240078a56 0x2c0c07f80348013 0x296443081510196 0x7430686090092) (w 0xc455c802b0cd6 0x127401e80d70b2e 0x1400180090122 0x15fc34f40098cee)) (q (w 0x57467284fd018a 0x1244bc85f7007e 0x180c30480f1080a 0x251c496801d11f6) (w 0xf406b800102da 0x24048849d000a 0x46c3c181250cee 0x1172004c0050b2e))) (q (q (w 0x53c320843300c2 0x37c19280f501ee 0x1e340c5860b0252 0x251c4f2801d02b6) (w 0x4018866b0aca 0xc004859b01ae 0xe3c18125000a 0x25e401f80df1ca9)) (q (w 0x1c301860b080a 0x15944a3801d02b6 0xf406b80010cd6 0x32240788197000a) (w 0xc404880090006 0x46c3c18091093a 0x166c43e80050b2e 0x7644bd4003800a))))) (q (q (w 0x25a44308049122a 0x2f5c09481d300fe 0x5c7358137000e 0x67400189350062) (w 0x4013803d01ae 0x4a2003c0310a2a 0x35c000813717ae 0xc400384d70a2a)) (q (w 0x40018935004e 0x142cd887d0f06 0x2859700ce 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h87 h95 h103 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3896,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R Z1795 u103 103),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z353,Z3965,Z353,Z353⟩,Z1187,Z2052,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,(R (R Z1389 u95 95) u123 123),Z2229,Z3223⟩,⟨⟨Z720,Z4116,Z720,Z720⟩,Z1532,Z2369,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z983 18),(R u98 Z1840 98),Z2700⟩,⟨⟨(R u1 Z415 1),(R Z3981 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1231 u87 87),Z2080,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z598,Z4060,Z598,Z598⟩,Z1414,Z2261,Z3355⟩,⟨⟨Z782,Z4134,Z782,Z782⟩,Z1551,(R u127 (R u111 Z2427 111) 127),Z3737⟩⟩,⟨⟨⟨Z186,Z3933,Z186,Z186⟩,Z1057,(R u34 Z1916 34),Z2782⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,Z1280,(R u34 Z2125 34),Z3003⟩,⟨⟨Z630,Z4077,Z630,Z630⟩,Z1440,(R (R Z2302 u47 47) u61 61),Z3467⟩,⟨⟨Z804,Z4151,Z804,Z804⟩,(R Z1658 u128 128),Z2476,Z3800⟩⟩,⟨⟨⟨Z282,(R Z3949 u103 103),Z282,Z282⟩,(R u82 Z1113 82),(R u7 Z1962 7),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z518,(R Z4024 u87 87),Z518,Z518⟩,(R u82 Z1325 82),Z2170,Z3113⟩,⟨⟨Z666,Z4100,Z666,Z666⟩,(R (R Z1497 u95 95) u125 125),Z2339,Z3593⟩,⟨⟨Z822,Z4167,Z822,Z822⟩,(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3900 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),Z2678⟩,⟨⟨Z397,(R Z3969 u103 103),Z397,Z397⟩,Z1197,Z2056,Z2912⟩,⟨⟨Z558,Z4046,Z558,Z558⟩,(R (R Z1393 u95 95) u123 123),Z2236,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,Z1536,Z2375,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),Z1854,Z2732⟩,⟨⟨(R u1 Z423 1),Z3987,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,Z2093,Z2966⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,Z1425,Z2267,Z3432⟩,⟨⟨Z786,Z4138,Z786,Z786⟩,Z1620,Z2450,Z3756⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3937,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1070 u87 87),(R u98 Z1932 98),Z2789⟩,⟨⟨(R Z484 u2 2),Z4012,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,(R u34 Z2137 34),Z3013⟩,⟨⟨Z643,Z4082,Z643,Z643⟩,Z1447,Z2307,Z3495⟩,⟨⟨Z809,Z4155,Z809,Z809⟩,(R u34 (R u1 Z1669 1) 34),Z2511,Z3817⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3953,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),(R u7 Z1971 7),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z524,(R Z4028 u87 87),Z524,Z524⟩,(R u82 Z1332 82),(R (R Z2196 u47 47) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z671,(R Z4104 u103 103),Z671,Z671⟩,Z1504,Z2344,Z3614⟩,⟨Z827,(R u98 (R Z1745 u66 66) 98),Z2604,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1824,Z2682⟩,⟨⟨(R Z402 u71 71),Z3973,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1223,(R Z2061 u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,Z1400,Z2250,Z3323⟩,⟨⟨(R u111 Z757 111),Z4126,(R u111 Z757 111),(R u111 Z757 111)⟩,Z1541,Z2379,Z3716⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,(R u82 Z1009 82),Z1886,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z441 65),(R Z3994 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1260,Z2106,Z2990⟩,⟨⟨Z616,Z4069,Z616,Z616⟩,Z1429,Z2271,Z3451⟩,⟨⟨Z790,Z4142,Z790,Z790⟩,(R (R Z1630 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3941,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u98 Z1942 98),Z2799⟩,⟨⟨Z498,Z4016,Z498,Z498⟩,(R u18 Z1299 18),(R u98 Z2152 98),Z3071⟩,⟨⟨Z652,Z4086,Z652,Z652⟩,(R (R Z1470 u31 31) u61 61),(R u111 Z2317 111),Z3560⟩,⟨⟨Z814,Z4159,Z814,Z814⟩,(R u98 (R u65 Z1695 65) 98),Z2539,Z3835⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3957,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u55 Z1133 55),Z2013,(R u55 Z2865 55)⟩,⟨⟨Z531,(R Z4032 u87 87),Z531,Z531⟩,Z1344,(R u111 Z2201 111),Z3196⟩,⟨⟨Z695,(R Z4108 u103 103),Z695,Z695⟩,Z1514,Z2358,Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),Z1763,Z2624,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3908,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z966 u87 87),(R u98 Z1829 98),Z2693⟩,⟨⟨Z406,Z3977,Z406,Z406⟩,Z1227,Z2067,Z2948⟩,⟨⟨Z590,Z4055,Z590,Z590⟩,Z1407,Z2256,Z3328⟩,⟨⟨Z778,Z4130,Z778,Z778⟩,Z1547,(R u127 (R u111 Z2414 111) 127),Z3724⟩⟩,⟨⟨⟨Z175,(R Z3928 u103 103),Z175,Z175⟩,Z1021,(R Z1901 u103 103),Z2753⟩,⟨⟨(R u65 Z449 65),Z3999,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,Z2115,Z2995⟩,⟨⟨Z621,Z4073,Z621,Z621⟩,Z1436,Z2276,Z3460⟩,⟨⟨Z794,Z4147,Z794,Z794⟩,(R (R Z1654 u95 95) u128 128),(R u111 Z2466 111),Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3945,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),(R u98 Z1949 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z512,(R Z4020 u87 87),Z512,Z512⟩,(R u82 Z1316 82),(R u98 Z2160 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z658,Z4095,Z658,Z658⟩,Z1479,Z2331,Z3578⟩,⟨⟨Z818,Z4163,Z818,Z818⟩,(R u98 Z1731 98),(R u34 (R u18 Z2561 18) 34),Z3848⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3961,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u55 (R u7 Z1145 7) 55),Z2020,Z2897⟩,⟨⟨Z543,Z4037,Z543,Z543⟩,Z1369,(R u111 Z2214 111),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z713,(R Z4112 u103 103),Z713,Z713⟩,Z1527,Z2364,Z3635⟩,⟨(R u82 Z901 82),Z1781,(R (R Z2642 u119 119) u123 123),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3897,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),Z1799,Z2647⟩,⟨⟨(R u7 Z363 7),Z3966,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1190,Z2053,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z550,Z4043,Z550,Z550⟩,(R (R Z1390 u95 95) u123 123),Z2230,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z721,Z4117,Z721,Z721⟩,Z1533,Z2370,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3915,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),(R u98 Z1841 98),(R u55 Z2701 55)⟩,⟨⟨(R u1 Z417 1),(R Z3982 u87 87),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1232 u87 87),Z2083,(R Z2963 u125 125)⟩,⟨⟨Z599,Z4061,Z599,Z599⟩,Z1421,Z2262,Z3375⟩,⟨⟨Z783,Z4135,Z783,Z783⟩,Z1552,(R u111 (R Z2430 u103 103) 111),Z3739⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3934,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1058,(R u34 Z1917 34),Z2783⟩,⟨⟨Z471,Z4009,Z471,Z471⟩,Z1282,(R u34 Z2131 34),Z3004⟩,⟨⟨Z632,Z4078,Z632,Z632⟩,Z1441,(R u111 Z2303 111),Z3488⟩,⟨⟨Z806,Z4152,Z806,Z806⟩,(R u34 (R u1 Z1663 1) 34),(R Z2487 u128 128),Z3801⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,(R u82 Z1114 82),(R u55 Z1964 55),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z519,(R Z4025 u87 87),Z519,Z519⟩,(R u82 Z1328 82),(R (R Z2191 u47 47) u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z667,Z4101,Z667,Z667⟩,(R (R Z1499 u95 95) u125 125),Z2341,Z3595⟩,⟨Z823,(R u98 Z1739 98),Z2594,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3901,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R u34 Z1811 34),Z2679⟩,⟨⟨Z399,Z3970,Z399,Z399⟩,Z1200,Z2057,Z2922⟩,⟨⟨Z559,Z4047,Z559,Z559⟩,Z1394,Z2240,Z3317⟩,⟨⟨(R u7 Z729 7),Z4123,(R u7 Z729 7),(R u7 Z729 7)⟩,Z1538,Z2376,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3919,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),Z1866,Z2733⟩,⟨⟨(R u65 Z434 65),Z3988,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1251,Z2096,Z2968⟩,⟨⟨Z613,Z4066,Z613,Z613⟩,Z1426,Z2268,Z3437⟩,⟨⟨Z787,Z4139,Z787,Z787⟩,Z1623,(R (R Z2456 u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3938,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1072 u87 87),(R u98 Z1936 98),Z2793⟩,⟨⟨Z486,Z4013,Z486,Z486⟩,(R u18 Z1290 18),(R u98 Z2145 98),Z3015⟩,⟨⟨Z647,Z4083,Z647,Z647⟩,Z1452,Z2309,Z3496⟩,⟨⟨Z810,Z4156,Z810,Z810⟩,(R u98 (R u65 Z1689 65) 98),Z2525,Z3823⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3954,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u82 Z1121 82),(R u55 (R u7 Z1974 7) 55),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z525,(R Z4029 u87 87),Z525,Z525⟩,(R u82 Z1334 82),(R u111 Z2197 111),(R Z3123 u128 128)⟩,⟨⟨Z678,(R Z4105 u103 103),Z678,Z678⟩,Z1510,Z2345,Z3615⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,(R u55 Z2606 55),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z953,(R u98 Z1826 98),Z2690⟩,⟨⟨(R Z403 u71 71),Z3974,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1224,(R Z2062 u103 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z579,Z4052,Z579,Z579⟩,Z1401,Z2252,Z3324⟩,⟨⟨(R u111 Z763 111),Z4127,(R u111 Z763 111),(R u111 Z763 111)⟩,Z1542,Z2380,Z3718⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,(R u82 Z1010 82),Z1888,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z443 65),Z3996,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,Z2109,Z2991⟩,⟨⟨Z617,Z4070,Z617,Z617⟩,Z1430,Z2272,Z3452⟩,⟨⟨Z791,Z4144,Z791,Z791⟩,(R (R Z1631 u31 31) u64 64),(R u111 Z2462 111),Z3763⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3942,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),(R u98 Z1943 98),Z2802⟩,⟨⟨(R Z507 u66 66),(R Z4017 u87 87),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1303 18),(R u98 Z2154 98),Z3087⟩,⟨⟨Z653,Z4090,Z653,Z653⟩,(R (R Z1471 u31 31) u61 61),(R Z2327 u125 125),Z3572⟩,⟨⟨Z815,Z4160,Z815,Z815⟩,(R u34 Z1719 34),(R u34 (R u18 Z2551 18) 34),Z3837⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3958,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u55 Z1136 55),Z2016,(R u55 Z2866 55)⟩,⟨⟨Z539,(R Z4033 u87 87),Z539,Z539⟩,(R (R Z1363 u31 31) u59 59),(R u111 Z2203 111),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z700,(R Z4109 u103 103),Z700,Z700⟩,Z1516,Z2361,Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),Z1764,Z2630,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3909,(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,(R u98 Z1836 98),Z2696⟩,⟨⟨(R u1 Z408 1),Z3978,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1228,Z2070,Z2958⟩,⟨⟨Z595,Z4056,Z595,Z595⟩,Z1411,Z2257,Z3333⟩,⟨⟨Z779,Z4131,Z779,Z779⟩,Z1548,(R u127 (R u111 Z2418 111) 127),Z3725⟩⟩,⟨⟨⟨Z177,Z3929,Z177,Z177⟩,Z1023,Z1905,Z2755⟩,⟨⟨(R u65 Z450 65),Z4000,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,Z2116,Z2997⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,Z1437,(R (R Z2297 u47 47) u61 61),Z3462⟩,⟨⟨Z795,Z4148,Z795,Z795⟩,(R (R Z1655 u95 95) u128 128),(R u111 Z2468 111),Z3793⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3946,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),(R u98 Z1950 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z513,(R Z4021 u87 87),Z513,Z513⟩,(R u82 Z1319 82),(R u98 Z2161 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z660,Z4096,Z660,Z660⟩,Z1490,Z2332,Z3579⟩,⟨⟨Z819,Z4164,Z819,Z819⟩,(R u98 Z1732 98),(R u98 (R u82 Z2577 82) 98),Z3849⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3962,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u55 (R u7 Z1148 7) 55),Z2025,Z2898⟩,⟨⟨Z544,(R Z4038 u103 103),Z544,Z544⟩,Z1370,(R Z2220 u123 123),Z3220⟩,⟨⟨Z715,(R Z4113 u103 103),Z715,Z715⟩,Z1528,Z2365,Z3637⟩,⟨(R u82 Z903 82),Z1782,(R Z2643 u119 119),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u34 Z1800 34),Z2653⟩,⟨⟨Z372,Z3967,Z372,Z372⟩,Z1191,Z2054,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z554,Z4044,Z554,Z554⟩,(R Z1391 u123 123),Z2233,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z722,Z4118,Z722,Z722⟩,Z1534,Z2371,Z3652⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3916,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),Z1850,(R u55 Z2716 55)⟩,⟨⟨(R u1 Z420 1),Z3984,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1233 u87 87),Z2088,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z603,Z4062,Z603,Z603⟩,Z1423,Z2265,Z3412⟩,⟨⟨Z784,Z4136,Z784,Z784⟩,Z1606,Z2435,Z3741⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3935,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1059,(R u34 Z1918 34),Z2787⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,Z1285,(R u34 Z2132 34),Z3007⟩,⟨⟨Z633,(R Z4079 u103 103),Z633,Z633⟩,Z1442,(R u111 Z2304 111),Z3489⟩,⟨⟨Z807,Z4153,Z807,Z807⟩,(R u34 (R u1 Z1666 1) 34),Z2488,Z3813⟩⟩,⟨⟨⟨Z288,Z3951,Z288,Z288⟩,(R u82 Z1115 82),(R u55 (R u7 Z1968 7) 55),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z521,(R Z4026 u87 87),Z521,Z521⟩,(R u82 Z1329 82),(R (R Z2193 u47 47) u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z668,Z4102,Z668,Z668⟩,Z1500,Z2342,Z3596⟩,⟨Z825,(R u98 Z1740 98),(R u55 Z2595 55),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3902,(R u65 Z29 65),(R u65 Z29 65)⟩,Z934,(R u34 Z1812 34),Z2680⟩,⟨⟨(R Z400 u71 71),Z3971,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1202,(R Z2058 u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z560,Z4048,Z560,Z560⟩,Z1395,Z2242,Z3318⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4124,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1539,Z2377,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3921,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z1867,Z2736⟩,⟨⟨(R u65 Z437 65),Z3992,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,Z2100,Z2977⟩,⟨⟨Z614,(R Z4067 u103 103),Z614,Z614⟩,Z1427,Z2269,Z3439⟩,⟨⟨Z788,Z4140,Z788,Z788⟩,(R (R Z1628 u31 31) u64 64),(R (R Z2458 u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3939,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1076,(R u98 Z1937 98),Z2794⟩,⟨⟨Z489,Z4014,Z489,Z489⟩,(R u18 Z1293 18),(R u98 Z2148 98),Z3016⟩,⟨⟨Z650,Z4084,Z650,Z650⟩,Z1453,(R u111 Z2313 111),Z3553⟩,⟨⟨Z811,Z4157,Z811,Z811⟩,(R u98 (R u65 Z1692 65) 98),Z2537,Z3830⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3955,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1126,(R u55 (R u7 Z1977 7) 55),Z2859⟩,⟨⟨Z529,(R Z4030 u87 87),Z529,Z529⟩,Z1337,Z2198,Z3177⟩,⟨⟨Z681,(R Z4106 u103 103),Z681,Z681⟩,Z1512,Z2354,Z3616⟩,⟨(R u18 (R u1 Z840 1) 18),Z1751,(R u55 Z2613 55),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3906 u103 103),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z963,(R u98 Z1827 98),Z2691⟩,⟨⟨(R Z404 u71 71),Z3975,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1225,Z2064,Z2946⟩,⟨⟨Z584,(R Z4053 u103 103),Z584,Z584⟩,Z1404,Z2253,Z3325⟩,⟨⟨(R (R Z771 u71 71) u95 95),Z4128,(R (R Z771 u71 71) u95 95),(R (R Z771 u71 71) u95 95)⟩,Z1545,Z2381,Z3719⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3925,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1011 82),Z1898,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z446 65),Z3997,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,Z2112,Z2992⟩,⟨⟨Z618,Z4071,Z618,Z618⟩,Z1432,Z2274,Z3456⟩,⟨⟨Z792,Z4145,Z792,Z792⟩,Z1649,(R u111 Z2463 111),Z3764⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3943 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),(R u98 Z1944 98),Z2804⟩,⟨⟨(R Z509 u66 66),(R Z4018 u87 87),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1305 18),(R u98 Z2157 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z654,Z4092,Z654,Z654⟩,(R (R Z1473 u31 31) u61 61),Z2329,Z3574⟩,⟨⟨Z816,Z4161,Z816,Z816⟩,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3840⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3959,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u55 (R u7 Z1139 7) 55),Z2017,(R u55 Z2869 55)⟩,⟨⟨Z541,Z4034,Z541,Z541⟩,(R (R Z1364 u31 31) u59 59),(R u111 Z2207 111),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z701,(R Z4110 u103 103),Z701,Z701⟩,Z1519,Z2362,Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),Z1769,Z2636,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z981 18),(R u98 Z1837 98),Z2697⟩,⟨⟨(R u1 Z411 1),Z3979,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1229 u87 87),Z2076,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z596,Z4058,Z596,Z596⟩,Z1412,Z2258,Z3337⟩,⟨⟨Z780,Z4132,Z780,Z780⟩,Z1549,(R u127 (R u111 Z2420 111) 127),Z3733⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,Z1025,(R u34 Z1906 34),Z2776⟩,⟨⟨(R u65 Z452 65),Z4005,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,Z2117,Z2998⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,Z1438,(R (R Z2299 u47 47) u61 61),Z3463⟩,⟨⟨Z796,Z4149,Z796,Z796⟩,(R (R Z1656 u95 95) u128 128),(R u111 Z2470 111),Z3794⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3947,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),Z1955,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z516,(R (R Z4022 u87 87) u103 103),Z516,Z516⟩,(R u82 Z1322 82),(R u98 Z2163 98),Z3111⟩,⟨⟨Z663,Z4097,Z663,Z663⟩,(R (R Z1495 u95 95) u125 125),Z2333,Z3589⟩,⟨⟨Z820,Z4165,Z820,Z820⟩,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3854⟩⟩,⟨⟨⟨(R u7 Z319 7),(R Z3963 u87 87),(R u7 Z319 7),(R u7 Z319 7)⟩,Z1182,Z2031,Z2901⟩,⟨⟨Z546,Z4039,Z546,Z546⟩,Z1375,Z2223,Z3221⟩,⟨⟨Z718,Z4114,Z718,Z718⟩,Z1529,Z2367,Z3639⟩,⟨(R u82 Z906 82),Z1792,(R Z2644 u123 123),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u34 Z1802 34),Z2670⟩,⟨⟨Z396,Z3968,Z396,Z396⟩,Z1192,Z2055,(R Z2911 u128 128)⟩,⟨⟨Z555,Z4045,Z555,Z555⟩,(R (R Z1392 u95 95) u123 123),Z2235,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z723,Z4120,Z723,Z723⟩,Z1535,Z2374,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3917,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),Z1852,(R Z2725 u61 61)⟩,⟨⟨(R u1 Z421 1),Z3986,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,Z2089,Z2965⟩,⟨⟨Z609,Z4063,Z609,Z609⟩,Z1424,Z2266,Z3417⟩,⟨⟨Z785,Z4137,Z785,Z785⟩,Z1618,Z2448,Z3745⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3936,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1069,(R u34 Z1924 34),Z2788⟩,⟨⟨(R Z483 u2 2),Z4011,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1286,(R u34 Z2135 34),Z3010⟩,⟨⟨Z634,(R Z4080 u103 103),Z634,Z634⟩,Z1444,(R u111 Z2306 111),Z3493⟩,⟨⟨Z808,Z4154,Z808,Z808⟩,(R u34 (R u1 Z1668 1) 34),Z2499,Z3816⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3952,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),(R u55 Z1970 55),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z522,(R Z4027 u87 87),Z522,Z522⟩,(R u82 Z1331 82),(R (R Z2195 u47 47) u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z670,(R Z4103 u103 103),Z670,Z670⟩,Z1503,Z2343,Z3613⟩,⟨Z826,(R u98 Z1742 98),(R u55 Z2600 55),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3903,(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,(R u34 Z1815 34),Z2681⟩,⟨⟨(R Z401 u71 71),Z3972,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1222,(R Z2059 u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z564,Z4049,Z564,Z564⟩,Z1399,Z2247,Z3321⟩,⟨⟨(R u111 Z754 111),Z4125,(R u111 Z754 111),(R u111 Z754 111)⟩,Z1540,Z2378,Z3706⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3922 u87 87),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1008 82),Z1875,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z440 65),(R Z3993 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1259,Z2102,Z2978⟩,⟨⟨Z615,Z4068,Z615,Z615⟩,Z1428,Z2270,Z3445⟩,⟨⟨Z789,Z4141,Z789,Z789⟩,(R (R Z1629 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3940,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z2795⟩,⟨⟨Z497,Z4015,Z497,Z497⟩,(R u18 Z1297 18),(R u98 Z2151 98),Z3017⟩,⟨⟨Z651,Z4085,Z651,Z651⟩,(R (R Z1469 u31 31) u61 61),(R u111 Z2315 111),Z3559⟩,⟨⟨Z813,Z4158,Z813,Z813⟩,(R u98 (R u65 Z1694 65) 98),Z2538,Z3833⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3956,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1130,Z2011,(R u55 Z2862 55)⟩,⟨⟨Z530,(R Z4031 u87 87),Z530,Z530⟩,Z1341,Z2200,Z3195⟩,⟨⟨Z694,(R Z4107 u103 103),Z694,Z694⟩,Z1513,Z2356,Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z2623,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z964 u87 87),(R u98 Z1828 98),Z2692⟩,⟨⟨Z405,Z3976,Z405,Z405⟩,Z1226,Z2065,Z2947⟩,⟨⟨Z588,Z4054,Z588,Z588⟩,Z1406,Z2255,Z3327⟩,⟨⟨Z777,Z4129,Z777,Z777⟩,Z1546,(R u127 (R u111 Z2411 111) 127),Z3722⟩⟩,⟨⟨⟨Z172,Z3927,Z172,Z172⟩,(R u82 Z1012 82),(R Z1900 u103 103),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z447 65),Z3998,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,Z2114,Z2994⟩,⟨⟨Z619,Z4072,Z619,Z619⟩,Z1433,Z2275,Z3458⟩,⟨⟨Z793,Z4146,Z793,Z793⟩,(R Z1653 u95 95),(R u111 Z2465 111),Z3765⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3944,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),(R u98 Z1948 98),Z2805⟩,⟨⟨(R Z510 u66 66),(R Z4019 u87 87),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1308 18),(R u98 Z2158 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z656,Z4094,Z656,Z656⟩,Z1478,Z2330,Z3575⟩,⟨⟨Z817,Z4162,Z817,Z817⟩,(R u98 Z1730 98),(R u34 (R u18 Z2560 18) 34),Z3841⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3960,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u55 Z1142 55),Z2019,Z2878⟩,⟨⟨Z542,Z4035,Z542,Z542⟩,(R (R Z1366 u31 31) u59 59),(R u111 Z2209 111),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z705,(R Z4111 u103 103),Z705,Z705⟩,Z1520,Z2363,Z3633⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,(R (R Z2641 u119 119) u123 123),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z982 18),(R u98 Z1839 98),Z2699⟩,⟨⟨(R u1 Z414 1),Z3980,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1230 u87 87),Z2077,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z597,Z4059,Z597,Z597⟩,Z1413,Z2259,Z3339⟩,⟨⟨Z781,Z4133,Z781,Z781⟩,Z1550,(R u127 (R u111 Z2424 111) 127),Z3735⟩⟩,⟨⟨⟨Z185,Z3931,Z185,Z185⟩,Z1038,(R u34 Z1910 34),Z2781⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,Z1277,(R u34 Z2122 34),Z3001⟩,⟨⟨Z628,Z4076,Z628,Z628⟩,Z1439,(R (R Z2300 u47 47) u61 61),Z3465⟩,⟨⟨Z797,Z4150,Z797,Z797⟩,(R (R Z1657 u95 95) u128 128),Z2474,Z3795⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3948,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1109 82),(R u55 Z1961 55),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z517,(R Z4023 u87 87),Z517,Z517⟩,(R u82 Z1323 82),Z2166,Z3112⟩,⟨⟨Z664,Z4098,Z664,Z664⟩,(R (R Z1496 u95 95) u125 125),Z2335,Z3591⟩,⟨⟨Z821,Z4166,Z821,Z821⟩,(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3858⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3964,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1184,Z2051,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z547,Z4040,Z547,Z547⟩,Z1381,Z2226,Z3222⟩,⟨⟨Z719,Z4115,Z719,Z719⟩,Z1530,Z2368,Z3641⟩,⟨(R u82 Z907 82),(R Z1794 u103 103),(R (R Z2645 u119 119) u123 123),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
