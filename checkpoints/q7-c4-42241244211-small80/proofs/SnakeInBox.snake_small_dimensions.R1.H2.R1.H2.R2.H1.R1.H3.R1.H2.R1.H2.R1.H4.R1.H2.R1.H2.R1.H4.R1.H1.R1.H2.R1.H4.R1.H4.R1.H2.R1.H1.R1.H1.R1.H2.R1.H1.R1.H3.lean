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
private def s2450152 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3342709) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454609) (lf 1663171) (lf 860261)) (node (node (lf 5301854225) (lf 10469900316) (lf 5301854225) (lf 5301854225)) (lf 15771984011) (lf 15906611405) (lf 7584194641)) (node (node (lf 100615985488019) (lf 117660227125306) (lf 100615985488019) (lf 100615985488019)) (lf 3825639445) (lf 1540279456911376406) (lf 16846315707)) (node (node (lf 85837127663781805736280076) (lf 138553095848026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064487979) (lf 1810525) (lf 3178801))) (node (node (node (lf 581639) (lf 85771570872336) (lf 581639) (lf 581639)) (lf 1417379) (lf 47834058006599) (lf 127558852591782)) (node (node (lf 1812111379) (lf 10604118046) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 62127843434513) (lf 133605898215603)) (node (node (lf 84628054252200188107210760) (lf 15369502784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501828630) (lf 53332287348821) (lf 1139548161054703836)) (node (node (lf 122606352326807) (lf 16644874360) (lf 122606352326807) (lf 122606352326807)) (lf 35738222026805) (lf 121510733455517) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 15503646887) (lf 13490512009) (lf 7181459499)) (node (node (lf 14161436819) (lf 14631067738) (lf 14161436819) (lf 14161436819)) (lf 62126769446953) (lf 118211795902611) (lf 139104664576181)) (node (node (lf 50031738724379) (lf 917571) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023607) (lf 136903762043081) (lf 3514795)) (node (node (lf 35736342749201) (lf 138554706460786) (lf 35736342749201) (lf 35736342749201)) (lf 139100906021021) (lf 15101321375) (lf 3490135))) (node (node (node (lf 11476885643) (lf 136349643374616) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 981896882577490058) (lf 110016382146554406048989228)) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (lf 133602945179827) (lf 6241820693) (lf 1693419987324829752)) (node (node (lf 102815008776339) (lf 119861129461846) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 1558296054712582170) (lf 3408159)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 123710025113761) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (lf 1335331) (lf 11953940565911115726914) (lf 1908965)) (node (node (lf 1187857) (lf 10940039198) (lf 1187857) (lf 1187857)) (lf 3288703019) (lf 5436465227) (lf 7583965233)) (node (node (lf 118208171532423) (lf 15369453626) (lf 118208171532423) (lf 118208171532423)) (lf 12685058227) (lf 122610110881991) (lf 9298289549712696230074)) (node (node (lf 121506572230797) (lf 128657893703776) (lf 121506572230797) (lf 121506572230797)) (lf 1414163272302936090) (lf 53332555816989) (lf 3359031))) (node (node (node (lf 11208302727) (lf 102264245534736) (lf 11208302727) (lf 11208302727)) (lf 1876137) (lf 98531217785703672605851654) (lf 66528037642281)) (node (node (lf 5570224147) (lf 12214255651) (lf 5570224147) (lf 5570224147)) (lf 15906218125) (lf 123709085524113) (lf 1126033512673722546)) (node (node (lf 101715094462601) (lf 133053792796736) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957911) (lf 53332287348761) (lf 9335178535360133824700)) (node (node (lf 999887088878043286) (lf 15435956326) (lf 999887088878043286) (lf 999887088878043286)) (lf 33539064438813) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 106507) (lf 102264782405656) (lf 106507) (lf 106507)) (lf 1384489) (lf 15638143177) (lf 130307900137643)) (node (node (lf 86321931657363) (lf 15704809578) (lf 86321931657363) (lf 86321931657363)) (lf 11879686289) (lf 120410953375891) (lf 136905641074869)) (node (node (lf 50031738740763) (lf 16913031292) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542169) (lf 123709622493337) (lf 3522833)) (node (lf 35736342732825) (lf 139101174472877) (lf 1008928926708973726) (lf 3440987))) (node (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (lf 15637881001) (lf 6241755211) (lf 139104127393965)) (node (node (lf 47830836371463) (lf 123157516910646) (lf 47830836371463) (lf 47830836371463)) (lf 102816619585683) (lf 16443416787) (lf 136904835801273)) (node (node (lf 120409073901723) (lf 14362214486) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 122610379350171) (lf 3178789)) (node (lf 106113677910161) (lf 106115288670369) (lf 1013431976714764448) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 811043) (lf 1679561) (lf 7047274567)) (node (node (lf 114908697043081) (lf 13087522846) (lf 114908697043081) (lf 114908697043081)) (lf 3288702989) (lf 663631) (lf 64329148424243)) (node (node (lf 7895918115861830975622) (lf 133053390143546) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622741) (lf 122609976631447) (lf 1711436585662906428)) (node (node (lf 8117288054694580748428) (lf 138553498501216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102816351084699) (lf 68725718605853) (lf 3522871))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 1026919682631073954) (lf 963880284776317062) (lf 136904835915945)) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (lf 11812552870) (lf 50033618231379) (lf 68727329415253)) (node (node (lf 7969714099905612644488) (lf 1597518) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352135830) (lf 66526963769417) (lf 3187075)) (node (node (lf 1318945) (lf 15704391786) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 139103322218653) (lf 3342661))) (node (node (node (lf 352267) (lf 117657945423896) (lf 352267) (lf 352267)) (lf 3288670217) (lf 1663051) (lf 1126029664987136170)) (node (node (lf 954862087250813074) (lf 16241680498) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751766673) (lf 8043744303020015894674) (lf 9298262528114529304756)) (node (node (lf 87421711769739) (lf 827470) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023577) (lf 136904298930329) (lf 3490073)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 1585320401323098144) (lf 3318163))) (node (node (node (lf 95118293049483) (lf 13087506460) (lf 95118293049483) (lf 95118293049483)) (lf 12550774955) (lf 5436448781) (lf 1135037413527748780)) (node (node (lf 100615582834835) (lf 12214730806) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 14564368533) (lf 136904768684216)) (node (node (lf 8043492070650799079562) (lf 123159932829786) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 136901614182553) (lf 122610245066955) (lf 3309861)) (node (lf 106113677893785) (lf 106115489988768) (lf 1859683) (lf 3285391)))) (node (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (lf 1859747) (lf 1876173) (lf 128108608413863)) (node (node (lf 936845490254913672) (lf 123155906297886) (lf 936845490254913672) (lf 936845490254913672)) (lf 12684992683) (lf 1712209) (lf 1666395090623021106)) (node (node (lf 31338296188951) (lf 12885540928) (lf 31338296188951) (lf 31338296188951)) (lf 16443154581) (lf 972895731106496662) (lf 139104664527069)) (node (node (lf 8117414157133615890572) (lf 1876080) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1126003273486450842) (lf 123709890977997) (lf 3506491))) (node (node (node (lf 110511187370119) (lf 9664593936) (lf 110511187370119) (lf 110511187370119)) (lf 11342766215) (lf 5436416009) (lf 1117020815994978472)) (node (node (lf 12013723795) (lf 639011) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 50033618214931) (lf 139104933028083)) (node (node (lf 7969822190145161560200) (lf 15033983072) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558581) (lf 119311441764505) (lf 3326211)) (node (node (lf 53328528793629) (lf 16241279088) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3342675))) (node (node (node (lf 5033517067) (lf 126454038577176) (lf 5033517067) (lf 5033517067)) (lf 11879653543) (lf 99740291179273090748661770) (lf 1941613)) (node (node (lf 30238650343447) (lf 16912769148) (lf 30238650343447) (lf 30238650343447)) (lf 63225878470707) (lf 5973385299) (lf 66528305946681)) (node (node (lf 120407060603027) (lf 917582) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 9150593986187708924056) (lf 3391773)) (node (lf 53330676293649) (lf 1581121) (lf 123710025212113) (lf 3473761))) (node (node (node (lf 918828892453707914) (lf 123155772080156) (lf 918828892453707914) (lf 918828892453707914)) (lf 129205167038635) (lf 13758980237) (lf 876647)) (node (node (lf 118208171548823) (lf 105565599039546) (lf 118208171548823) (lf 118208171548823)) (lf 8929061901273685835922) (lf 9003002018649834406036) (lf 16980599003)) (node (node (lf 8043618172539877081226) (lf 128657491050586) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 9150418326558640242840) (lf 9224371956933029675162) (lf 3309863)) (node (lf 123708011454621) (lf 614467) (lf 8634112179769926238370) (lf 3424627))))) (node (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (lf 8264866511433774596240) (lf 1728707) (lf 893029)) (node (node (lf 5301854219) (lf 133051376877596) (lf 5301854219) (lf 5301854219)) (lf 129205167022219) (lf 14832738445) (lf 7584194609)) (node (node (lf 118208171532435) (lf 119859250413626) (lf 118208171532435) (lf 118208171532435)) (lf 4094074901) (lf 1540278906820018198) (lf 16846250203)) (node (node (lf 121506840682651) (lf 15033213024) (lf 121506840682651) (lf 121506840682651)) (lf 33539064487963) (lf 53332555817045) (lf 3211569))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 1482915) (lf 56630687899719) (lf 127008761233574)) (node (node (lf 5570207763) (lf 133051511095326) (lf 5570207763) (lf 5570207763)) (lf 15906250925) (lf 62128917192777) (lf 1126034063570518226)) (node (node (lf 84122774184073) (lf 126456722931776) (lf 84122774184073) (lf 84122774184073)) (lf 1396146674501730326) (lf 48934106603545) (lf 1139548161054703804)) (node (node (lf 122606218076311) (lf 16912449637) (lf 122606218076311) (lf 122606218076311)) (lf 35738222026797) (lf 139103053766861) (lf 3440961))) (node (node (node (lf 900812294115631238) (lf 86871619387416) (lf 900812294115631238) (lf 900812294115631238)) (lf 15503515783) (lf 14564335817) (lf 7181262891)) (node (node (lf 7748434236364146507923) (lf 15033172003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 133605361361107) (lf 134706483601589)) (node (node (lf 32437673615379) (lf 1597552) (lf 32437673615379) (lf 32437673615379)) (lf 31339772715033) (lf 119311441666201) (lf 3547567)) (node (node (lf 53328528793617) (lf 138555109113976) (lf 53328528793617) (lf 53328528793617)) (lf 106115557138589) (lf 14967070935) (lf 3539287))) (node (node (node (lf 13624369291) (lf 138548666662936) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 1053954476615417994) (lf 139104127639757)) (node (node (lf 47830836371475) (lf 12214452278) (lf 47830836371475) (lf 47830836371475)) (lf 102816485367955) (lf 7852433429) (lf 136905641238745)) (node (node (lf 120407194820755) (lf 123159664394326) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297241) (lf 1558295504352788506) (lf 3440927)) (node (lf 88521357598865) (lf 1441187618644951072) (lf 123709890961617) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (lf 319523) (lf 1646787) (lf 1941733)) (node (node (lf 5436219409) (lf 100066161770526) (lf 5436219409) (lf 5436219409)) (lf 4094009387) (lf 5436465227) (lf 62129722695729)) (node (node (lf 118209782210711) (lf 126456320278586) (lf 118209782210711) (lf 118209782210711)) (lf 12148170901) (lf 122610110881943) (lf 2072701)) (node (node (lf 121506572181645) (lf 15033303136) (lf 121506572181645) (lf 121506572181645)) (lf 1414162721943142426) (lf 68725718605909) (lf 3408183))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 127008023060679) (lf 108807456308923179341512744)) (node (node (lf 3422773267) (lf 12215148598) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486540) (lf 123159329734856) (lf 2007157)) (node (node (lf 119309428007063) (lf 136352327729216) (lf 119309428007063) (lf 119309428007063)) (lf 101717107859607) (lf 66526426882121) (lf 2056415)) (node (node (lf 122056529404058) (lf 133056342933606) (lf 122056529404058) (lf 122056529404058)) (lf 68723570860061) (lf 123709890928797) (lf 3178821))) (node (node (node (lf 2885787659) (lf 105563317338136) (lf 2885787659) (lf 2885787659)) (lf 3288670247) (lf 14564270217) (lf 138004481728683)) (node (node (lf 99516071190675) (lf 917539) (lf 99516071190675) (lf 99516071190675)) (lf 12953460905) (lf 133605092909203) (lf 139104664330421)) (node (node (lf 85231410240267290920763402) (lf 14362001486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 66524816023605) (lf 136903762026649) (lf 3178773)) (node (lf 53328528777241) (lf 139101174472861) (lf 1843297) (lf 3490139))) (node (node (node (lf 86321394720907) (lf 100066027552796) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 7315497035) (lf 1135037413930598604)) (node (node (lf 47832447049751) (lf 12214640694) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 14295916693) (lf 136905574121688)) (node (node (lf 120409073868947) (lf 133055269191766) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 121510733439179) (lf 3195173)) (node (lf 123705863954577) (lf 869298094524989600) (lf 1013431976714698912) (lf 3342697)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 1368227) (lf 1745097) (lf 6912794663)) (node (node (lf 792721505079361672) (lf 10603839518) (lf 792721505079361672) (lf 792721505079361672)) (lf 7315267629) (lf 5302214727) (lf 1666395641519816786)) (node (node (lf 7896026202252887867526) (lf 136351925076026) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16443187381) (lf 999917878962176198) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 15436914790) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 138001260109995) (lf 68725987057693) (lf 3359035))) (node (node (node (lf 84122371432583) (lf 119856431841296) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 1035937878814244998) (lf 128108608430249)) (node (node (lf 12013707411) (lf 1597475) (lf 12013707411) (lf 12013707411)) (lf 1441962) (lf 63227757764691) (lf 112434528969722038816768052)) (node (node (lf 7969822190145161576596) (lf 14362894422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167352037526) (lf 66526963769369) (lf 3195139)) (node (node (lf 18144022470681) (lf 133056611369066) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187757) (lf 139103053717661) (lf 3342663))) (node (node (node (lf 614411) (lf 119856968712216) (lf 614411) (lf 614411)) (lf 7046832169) (lf 50033081294923) (lf 1126029664986939562)) (node (node (lf 954862087519248530) (lf 16643981347) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751733905) (lf 8929188018558074372242) (lf 9298276040562678857908)) (node (node (lf 102815008792731) (lf 1876046) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 136903761928345) (lf 3522841)) (node (lf 35736342700049) (lf 9298023808194401697964) (lf 1585320401323032608) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 10469621788) (lf 95118293082253) (lf 95118293082253)) (lf 11611234443) (lf 14027432139) (lf 925803)) (node (node (lf 118207768879251) (lf 133053121708086) (lf 118207768879251) (lf 118207768879251)) (lf 8929061901273753084066) (lf 16443482325) (lf 1121530463204868280)) (node (node (lf 8043618172539944263826) (lf 14630559834) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 7084382990303170461848) (lf 122610245066907) (lf 3326245)) (node (lf 123705863938201) (lf 106115221553312) (lf 63229100089443) (lf 3457393)))) (node (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (lf 434217) (lf 1876181) (lf 127008828350631)) (node (node (lf 7674638256168252833928) (lf 15369224222) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611234445) (lf 53331750412361) (lf 134706483716275)) (node (node (lf 48932092846101) (lf 117660629778496) (lf 48932092846101) (lf 48932092846101)) (lf 9002857885867424759956) (lf 999917878962077846) (lf 139104664527037)) (node (node (lf 1302559) (lf 16241279077) (lf 1302559) (lf 1302559)) (lf 1126003273486385306) (lf 139103322218715) (lf 3522875))) (node (node (node (lf 92919001391241) (lf 133050571571216) (lf 92919001391241) (lf 92919001391241)) (lf 15503532199) (lf 14027399367) (lf 1925227)) (node (node (lf 14161207443) (lf 1335374) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 63228026183699) (lf 136905641320661)) (node (node (lf 1269787) (lf 1876163) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 123709622509769) (lf 3350935)) (node (node (lf 18144022437905) (lf 16643981424) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3359063))) (node (node (node (lf 10403029131) (lf 128653061865496) (lf 10403029131) (lf 10403029131)) (lf 12416524455) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 7852433491) (lf 1693419988130267224)) (node (node (lf 102814874558603) (lf 16241279054) (lf 102814874558603) (lf 102814874558603)) (lf 106115288719513) (lf 1794139) (lf 3490077)) (node (lf 88521357631641) (lf 35738222010417) (lf 123710025212065) (lf 3490145))) (node (node (node (lf 2080514059) (lf 15369207836) (lf 2080514059) (lf 2080514059)) (lf 129204227498123) (lf 14832771277) (lf 876623)) (node (node (lf 100615582834823) (lf 12482797626) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 1761367) (lf 16980598971)) (node (node (lf 1286173) (lf 14630649946) (lf 1286173) (lf 1286173)) (lf 9150449853405433495704) (lf 9224371956933029609626) (lf 3244331)) (node (lf 106113677861009) (lf 680003) (lf 8929260084949279064226) (lf 3506547))))) (node (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 8265006124671624773784) (lf 1859779) (lf 958565)) (node (node (lf 5301854215) (lf 136349911810076) (lf 5301854215) (lf 5301854215)) (lf 8633913990596238000266) (lf 15906480269) (lf 7584161873)) (node (node (lf 118209782145171) (lf 123157785346106) (lf 118209782145171) (lf 118209782145171)) (lf 7852171285) (lf 122610110882003) (lf 16846250171)) (node (node (lf 103914386186389) (lf 15369764960) (lf 103914386186389) (lf 103914386186389)) (lf 1414163272303001642) (lf 53332555817037) (lf 3162419))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 1417385) (lf 56630687948871) (lf 1908841)) (node (node (lf 1812127763) (lf 136350046027806) (lf 1812127763) (lf 1812127763)) (lf 12684992653) (lf 62128917192721) (lf 1126034063570518194)) (node (node (lf 101715094462613) (lf 128655746220096) (lf 101715094462613) (lf 101715094462613)) (lf 1396146124410372118) (lf 53332287348809) (lf 1139548161054572732)) (node (node (lf 87971601793174) (lf 16913309820) (lf 87971601793174) (lf 87971601793174)) (lf 35738222026781) (lf 121510733389981) (lf 3506497))) (node (node (node (lf 900812294652502150) (lf 10939990040) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875298439) (lf 15638077641) (lf 58830516477995)) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (lf 11216124826914660876304) (lf 120410819158163) (lf 139104933028053)) (node (node (lf 32437673615371) (lf 16241942642) (lf 32437673615371) (lf 32437673615371)) (lf 66524279136297) (lf 136903762043033) (lf 3383707)) (node (lf 53330676293663) (lf 139101174472885) (lf 14967070879) (lf 3359067))) (node (node (node (lf 13624500363) (lf 86871887822876) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 1679437) (lf 139104127639725)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 133603213615283) (lf 14564368595) (lf 136905641238713)) (node (node (lf 102815008776331) (lf 126458199326806) (lf 102815008776331) (lf 102815008776331)) (lf 106115288703129) (lf 122610379350227) (lf 3490079)) (node (lf 106113677910169) (lf 106115557171377) (lf 123709890961569) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (lf 352291) (lf 1679555) (lf 2007269)) (node (node (lf 82209907429036952849055752) (lf 102265185058846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3020251149) (lf 5436465223) (lf 13577312604388730732592)) (node (node (lf 118209782145159) (lf 128655343566906) (lf 118209782145159) (lf 118209782145159)) (lf 16443154611) (lf 119311441649815) (lf 1711436585663037532)) (node (node (lf 121508719730837) (lf 133055940280416) (lf 121508719730837) (lf 121508719730837)) (lf 103916399648939) (lf 68725718605901) (lf 3424567))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (lf 1876141) (lf 118210990497927) (lf 108807751456828358694338600)) (node (node (lf 5570256915) (lf 12482723875) (lf 5570256915) (lf 5570256915)) (lf 11879669927) (lf 114912656949392) (lf 68727597867123)) (node (node (lf 119309428007049) (lf 138551351017536) (lf 119309428007049) (lf 119309428007049)) (lf 100617327796375) (lf 48934106505241) (lf 2048222)) (node (node (lf 122056529404054) (lf 136354877866086) (lf 122056529404054) (lf 122056529404054)) (lf 68723839311901) (lf 139103322218701) (lf 3227973))) (node (node (node (lf 5033271307) (lf 13087473688) (lf 5033271307) (lf 5033271307)) (lf 3825541159) (lf 15638012041) (lf 129207851638955)) (node (node (lf 99516339658901) (lf 1335408) (lf 99516339658901) (lf 99516339658901)) (lf 11879653521) (lf 133605361344659) (lf 9298276040563618513076)) (node (node (lf 85232590957988797898440714) (lf 14630469710) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953443865) (lf 136904298930377) (lf 3277077)) (node (lf 35736342732817) (lf 139100905971869) (lf 53332555800609) (lf 3539291))) (node (node (node (lf 95117487743115) (lf 102265050841116) (lf 95117487743115) (lf 95117487743115)) (lf 1400875) (lf 5167996941) (lf 1135037413930598572)) (node (node (lf 47832446984199) (lf 15369420854) (lf 47832446984199) (lf 47832446984199)) (lf 133602945163411) (lf 14832836821) (lf 136905574121656)) (node (node (lf 120409073868939) (lf 136353804124246) (lf 120409073868939) (lf 120409073868939)) (lf 136902151184553) (lf 121510733439131) (lf 3227941)) (node (lf 123708011454623) (lf 106115490054320) (lf 1013431976446263456) (lf 3244397)))) (node (node (node (node (lf 873787397950750854) (lf 3375485) (lf 873787397950750854) (lf 873787397950750854)) (lf 1400995) (lf 1876169) (lf 128108608643271)) (node (node (lf 936836693155217544) (lf 117658348077086) (lf 936836693155217544) (lf 936836693155217544)) (lf 7315234829) (lf 647243) (lf 1666395641519816754)) (node (node (lf 7896026205551422750854) (lf 138550948364346) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058197) (lf 8191327264458147414166) (lf 139105067245789)) (node (node (lf 8117414157133615939724) (lf 15705350250) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 138001260044443) (lf 105181121531399715324264476) (lf 3391803))) (node (node (node (lf 110510650499207) (lf 123154966773776) (lf 110510650499207) (lf 110510650499207)) (lf 10847144904496058220550) (lf 5973286983) (lf 136904835670185)) (node (node (lf 14161191059) (lf 1335363) (lf 14161191059) (lf 14161191059)) (lf 1441958) (lf 63228026200147) (lf 112434676543674628493180980)) (node (node (lf 7969822186296669536392) (lf 14631329882) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100617260679318) (lf 123709622509781) (lf 3227907)) (node (node (lf 18144022470673) (lf 136355146301546) (lf 18144022470673) (lf 18144022470673)) (lf 106115557187741) (lf 139103053652125) (lf 3162443))) (node (node (node (lf 2885902347) (lf 123155503644696) (lf 2885902347) (lf 2885902347)) (lf 7046897705) (lf 58829979639883) (lf 9224435015574619766954)) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (lf 864788446778294416) (lf 8929206032956583854226) (lf 2039929)) (node (node (lf 120407194837147) (lf 15435874382) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 8265118743802991411352) (lf 3244315)) (node (lf 53328528744465) (lf 9298010295745849426076) (lf 1585320401054597152) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 15772000427) (lf 14832738507) (lf 925799)) (node (node (lf 87421443301511) (lf 136351656640566) (lf 87421443301511) (lf 87421443301511)) (lf 8929043885775664726162) (lf 14832803989) (lf 16980599027)) (node (node (lf 8043618172539944263818) (lf 15369715802) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 9150449853405433594024) (lf 122610245001371) (lf 3162407)) (node (lf 106113677893777) (lf 1597507) (lf 106993846205060452603936802) (lf 3359091)))) (node (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (lf 10773348927599370633250) (lf 1026937276964864194) (lf 127558852821190)) (node (node (lf 1204243) (lf 126454441230366) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 62128917192783) (lf 134706483585203)) (node (node (lf 48932092911641) (lf 119859653066816) (lf 48932092911641) (lf 48932092911641)) (lf 1499191) (lf 999917328870719638) (lf 139104664395965)) (node (node (lf 1288047087694594070) (lf 16242221170) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 1126002723126591642) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 136349106503696) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 14564270279) (lf 7315742795)) (node (node (lf 12013756563) (lf 14362632278) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 102158438020455122562727954) (lf 136905641320629)) (node (node (lf 32437673631771) (lf 15436636262) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558569) (lf 136904298930391) (lf 3449251)) (node (node (lf 35736342749209) (lf 16912449648) (lf 35736342749209) (lf 35736342749209)) (lf 103916399599773) (lf 15101321435) (lf 3408215))) (node (node (node (lf 11476770955) (lf 10201464856) (lf 11476770955) (lf 11476770955)) (lf 11342766217) (lf 129206375243915) (lf 68727060930637)) (node (node (lf 47830433718279) (lf 105565330604086) (lf 47830433718279) (lf 47830433718279)) (lf 102816619602099) (lf 6241853525) (lf 1693419988130267192)) (node (node (lf 120407060603019) (lf 16643981390) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184567) (lf 1558296054712647754) (lf 3522845)) (node (lf 88521357631633) (lf 1441187618913452080) (lf 123710025179345) (lf 3514795))) (node (node (node (lf 2080514055) (lf 126454307012636) (lf 2080514055) (lf 2080514055)) (lf 12550758539) (lf 15906513101) (lf 843855)) (node (node (lf 118207768879239) (lf 13087752250) (lf 118207768879239) (lf 118207768879239)) (lf 7852171315) (lf 1540279456911474758) (lf 16846315755)) (node (node (lf 51129237069845) (lf 133055537627226) (lf 51129237069845) (lf 51129237069845)) (lf 9150449853405299277976) (lf 9224362949183415074970) (lf 3309867)) (node (lf 123705863905425) (lf 811075) (lf 8929278099347788546210) (lf 3539315))))) (node (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (lf 8265006124671490523280) (lf 630857) (lf 1876195)) (node (node (lf 1216014781417340934) (lf 138548935098396) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 1417261) (lf 8707854109071898132620) (lf 7584161841)) (node (node (lf 100615985488007) (lf 12483076154) (lf 100615985488007) (lf 100615985488007)) (lf 12416622771) (lf 119311441748119) (lf 16846119099)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 1414163272303001626) (lf 68725987057755) (lf 3326259))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 1482921) (lf 47834057990151) (lf 66528037642313)) (node (node (lf 3422740499) (lf 138549069316126) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 123709085556881) (lf 1126034063570387122)) (node (node (lf 119307817394327) (lf 12885819456) (lf 119307817394327) (lf 119307817394327)) (lf 101717107957927) (lf 66526963769431) (lf 1139548160517701820)) (node (node (lf 999887088878043286) (lf 128658296356966) (lf 999887088878043286) (lf 999887088878043286)) (lf 68723839311931) (lf 139103053766813) (lf 3522881))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (lf 8486322021408760414342) (lf 14027399305) (lf 130307900334251)) (node (node (lf 10182981059645284720658) (lf 15436374118) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12953460909) (lf 133605361377491) (lf 139104933028021)) (node (node (lf 50029859659787) (lf 16644595832) (lf 50029859659787) (lf 50029859659787)) (lf 66524279136281) (lf 136904298930389) (lf 3244303)) (node (lf 18143888220177) (lf 106115557073053) (lf 14967038111) (lf 3391835))) (node (node (node (lf 909820593553113227) (lf 10469269532) (lf 909820593553113227) (lf 909820593553113227)) (lf 12416524425) (lf 5436448843) (lf 130307900154029)) (node (node (lf 30238650327047) (lf 119858981978166) (lf 30238650327047) (lf 30238650327047)) (lf 133602810945683) (lf 14832804051) (lf 136905641107641)) (node (node (lf 120407194820747) (lf 128657222615126) (lf 120407194820747) (lf 120407194820747)) (lf 136902151184565) (lf 122610379350219) (lf 3522847)) (node (lf 123705863954585) (lf 106115557171361) (lf 1013431976714764496) (lf 3178857)))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (lf 417827) (lf 1745091) (lf 1892455)) (node (node (lf 97316510998665) (lf 105563719991326) (lf 97316510998665) (lf 97316510998665)) (lf 4094042157) (lf 5436465223) (lf 1990771)) (node (node (lf 6715326495144419672198) (lf 12483166266) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685090997) (lf 122609976631495) (lf 1711436585663037500)) (node (node (lf 6936696433977169445004) (lf 136354475212896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399583387) (lf 51133398229021) (lf 3506487))) (node (node (node (lf 13355901063) (lf 9664315408) (lf 13355901063) (lf 13355901063)) (lf 1876149) (lf 127008023044231) (lf 136904835915977)) (node (node (lf 10134659219) (lf 12483584058) (lf 10134659219) (lf 10134659219)) (lf 11812552870) (lf 1728595) (lf 66528306159669)) (node (node (lf 6789122479188201341064) (lf 639043) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352135846) (lf 66526426882073) (lf 3162371)) (node (node (lf 122056462254230) (lf 138553901154406) (lf 122056462254230) (lf 122056462254230)) (lf 68723570745373) (lf 123709890863261) (lf 3293509))) (node (node (node (lf 221195) (lf 10201186328) (lf 221195) (lf 221195)) (lf 3825606697) (lf 8560262142083443769480) (lf 1126029664987136202)) (node (node (lf 117108525703317) (lf 16241279011) (lf 117108525703317) (lf 117108525703317)) (lf 12953460881) (lf 8929206034056162730178) (lf 9150688575524852891828)) (node (node (lf 87421711769747) (lf 15033172046) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 123709622395033) (lf 3293461)) (node (lf 53328528777233) (lf 139100905906333) (lf 1585320401323098192) (lf 3244381))) (node (node (node (lf 112709673787531) (lf 105563585773596) (lf 112709673787531) (lf 112709673787531)) (lf 10994736873683535806474) (lf 6241787981) (lf 1067481769849749676)) (node (node (lf 87421443301523) (lf 128655075131446) (lf 87421443301523) (lf 87421443301523)) (lf 133603213598867) (lf 16443449557) (lf 136905573990584)) (node (node (lf 6862900449933387776138) (lf 138552827412566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136902151184537) (lf 121510733373595) (lf 3260709)) (node (lf 88521223381137) (lf 106115490054304) (lf 1013430876934635680) (lf 3309933)))) (node (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (lf 1466531) (lf 1745101) (lf 128108608643239)) (node (node (lf 936845490254913676) (lf 119857371365406) (lf 936845490254913676) (lf 936845490254913676)) (lf 11879686315) (lf 647239) (lf 1666395641519685682)) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (lf 16443220149) (lf 999917878962176150) (lf 139105067049149)) (node (node (lf 8117414155484147122316) (lf 917605) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1126003273486450858) (lf 123709890978005) (lf 3440955))) (node (node (node (lf 92919001325703) (lf 15369109520) (lf 92919001325703) (lf 92919001325703)) (lf 12282306727) (lf 5973352521) (lf 1049465172316979368)) (node (node (lf 10403111059) (lf 1597603) (lf 10403111059) (lf 10403111059)) (lf 1392806) (lf 63228026216531) (lf 112434676557187076642734132)) (node (node (lf 7969822190145161576584) (lf 15033172035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 136903762043093) (lf 3293443)) (node (node (lf 35736342749213) (lf 138554169589866) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472891) (lf 9298167940976811344076) (lf 3342667))) (node (node (node (lf 5033385995) (lf 15369175064) (lf 5033385995) (lf 5033385995)) (lf 7046766601) (lf 50033081278475) (lf 1126029114627145898)) (node (node (lf 17044108140563) (lf 16912449571) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 8929206034056095482002) (lf 66528306077753)) (node (node (lf 102814874558611) (lf 15704342606) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 9150562459341049888920) (lf 3375389)) (node (lf 53330676293657) (lf 9298023808193998979228) (lf 123710025212121) (lf 3440993))) (node (node (node (lf 918828891648401546) (lf 119857237147676) (lf 918828891648401546) (lf 918828891648401546)) (lf 102815948431499) (lf 15906480331) (lf 925775)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 8929061900174174208146) (lf 16443416725) (lf 16980599019)) (node (node (lf 8043618171440365453450) (lf 126458467762266) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 9150449853405433594008) (lf 9224371956933029675210) (lf 3211559)) (node (lf 123705863938193) (lf 581699) (lf 133606435250403) (lf 3391859)))) (node (node (node (node (lf 319495) (lf 83572547584016) (lf 319495) (lf 319495)) (lf 1384611) (lf 1630279) (lf 127558852821158)) (node (node (lf 1543675923) (lf 128653464518686) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 53331750412305) (lf 138005018599603)) (node (node (lf 84628054252200188107210772) (lf 123158187999296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828646) (lf 1777753) (lf 139104127525053)) (node (node (lf 122606352326811) (lf 16643981413) (lf 122606352326811) (lf 122606352326811)) (lf 1548349) (lf 139103053766869) (lf 3375425))) (node (node (node (lf 110512261177481) (lf 138548129792016) (lf 110512261177481) (lf 110512261177481)) (lf 12282290311) (lf 15638012103) (lf 7181459531)) (node (node (lf 14161240211) (lf 14630469667) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 133605092925651) (lf 139104664576213)) (node (node (lf 50029859676187) (lf 15705071722) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558553) (lf 123709622509721) (lf 3482023)) (node (node (lf 53328528793625) (lf 136355683172466) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 15101321431) (lf 3424599))) (node (node (node (lf 13624254603) (lf 133051108442136) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 129207314768011) (lf 68727060930605)) (node (node (lf 47832447000599) (lf 12214362166) (lf 47832447000599) (lf 47832447000599)) (lf 100617462112403) (lf 5973385237) (lf 1693419988130136120)) (node (node (lf 120409073885339) (lf 16912449614) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 1558296054712647706) (lf 3359007)) (node (lf 106113677910173) (lf 1441187618913452064) (lf 123710025179297) (lf 3539297))) (node (node (node (lf 5301739527) (lf 128653330300956) (lf 5301739527) (lf 5301739527)) (lf 15772115115) (lf 14027432077) (lf 7584194665)) (node (node (lf 118209782161559) (lf 12482887738) (lf 118209782161559) (lf 118209782161559)) (lf 4094107701) (lf 1540279456911474710) (lf 16846315739)) (node (node (lf 85837127663781805736280084) (lf 136354072559706) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 9224371956382669815962) (lf 3326251)) (node (lf 123708011454617) (lf 1630403) (lf 827491) (lf 3309941))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x271633a867712a9 0x1d7a4e3c4430839 0x272e3cf89c9903a 0x20743cf49cd833a) (w 0x6744e583e0939f 0x262c299885c93a3 0x5240ce49d39376 0x1e9e3a187a693ab)) (q (w 0x1d941f187410f49 0x2766405880893af 0x52448249db8f46 0x277e2fb861c93bb) (w 0x1f5a4f0c5430839 0x202640489e39016 0x17524f2c6df0baa 0x27243e949e7838a))) (q (q (w 0x27ae40e880493d3 0x1e4a4f6c81d0fa5 0x1f443b84793903a 0x10243b8c21d0f5e) (w 0x27ae4f5878893df 0x27c620084050c9d 0x18e24f9c3370661 0x1d0440649f584be)) (q (w 0x1d9e3a18766901b 0xcca4fbc27f056d 0x22024fcc0fb047e 0x27524fdc97b0b12) (w 0xe9444049fd81d6 0xf7c1d2887693ff 0x280e07883309403 0x1752502c0f50359)))) (q (q (q (w 0x26a2503c4a503aa 0x20d2504c6730cf2 0x52505c1c50382 0x6b2506c21705de) (w 0x20443c24a0f83d6 0x1e1610e82db0ed2 0xf72508c341063d 0xa40224a13874e)) (q (w 0x285e18382f0942b 0x286614c829d0e45 0xe1450dc7930f3d 0x7141d383df143b) (w 0x17040f681ac943f 0x247c2cd892c9443 0x200c3d64a23923a 0x187a3d6c4090f9e))) (q (q (w 0x151437847cf8482 0x289e35c86a6944b 0x1f52514c54f0bd9 0x6b2515c8171032) (w 0x22f400a4a2d81f2 0xcdc09c48bd9266 0x1d163a28814945f 0x1e94518c7dd0fb5)) (q (w 0x1e3251ac5d31467 0x1d143af473d8e7a 0x1e364f485d28ebf 0x28de40b88190f41) (w 0x1f4c51cc81d0f89 0x28f63a087989477 0x1d843cac8190f29 0x28f651e87ca947f))))) (q (q (q (q (w 0x230649a88c10029 0x52520ca391029 0x524a4c8d91292 0x52458c9171162) (w 0x52462c8c51272 0x1dba457c8fd115e 0x31c10e874d0fe2 0xfcc14f83d48e9b)) (q (w 0x16a420e476f87de 0xa8c1f847f18b5a 0x2782521c3c90e4e 0x90415749e18a72) (w 0x291e2638512948b 0x5ca524ca3307c1 0x5ba0b9c1750016 0x15da0b7c00f0026))) (q (q (w 0x1e220bac4010806 0x203436f4a4b903a 0x29364ed86de901b 0x1e7a527c7a707c1) (w 0x294e1918a519496 0xc8c52ac7410f1d 0x18343904a578eca 0x202c3df4a598c16)) (q (w 0x140452ec76314b7 0x1eee40e87ba94bf 0x1cf43b14a61900a 0x1d9452a832494c7) (w 0x22ac00a4a6585b2 0x20343e048ab91c2 0x299e13982b2901b 0xf24534c2c707e1)))) (q (q (q (w 0x29b6120833494d7 0x23d22d1c5a30839 0x29be47488e50a4e 0x205a538c7bb0fa5) (w 0x1d043b248179032 0x1d962a286ee8e83 0x8c2539c1650355 0x1eac2044a75858e)) (q (w 0x182c306872294ef 0x269446c823094f3 0x228433b889291b3 0x29f633b891894f7) (w 0x1cec3b94a7f924e 0xc043b8473b843a 0x9f415b47718812 0xe5c19382b68ee7))) (q (q (w 0x3bc0d44a8184e2 0x1bba542c1611507 0x16fc3964a878d72 0x29d61658a749513) (w 0xecc1f68297072d 0x2a3630686a49517 0x2a3e1cc8061072d 0xcd2548c27d1189)) (q (w 0x2302549c213042e 0x2a560b4816502c2 0x6ba54bc27f055d 0x100c28e4a9982ca) (w 0x9fc3294a9b87fe 0x42c0d64a9d8e0a 0x2a863ca878a953f 0x1a92551c325070e)))))) (q (q (q (q (q (w 0x17dc3284aa58d72 0x2aa637c872c954f 0x1f1a555c2410569 0x2abe3de8aad9032) (w 0x1baa558c4b70abd 0x85c1974ab38d72 0x6340694ab58426 0xcba0c6c31509ea)) (q (w 0x19d44a14ab78612 0x2bc0c64ab9927a 0x90455b8a74831b 0x19cc44f4a75956a) (w 0x9043104ab59142 0x2aee12082b6956f 0x2af644e867d1125 0x26ae4d584b712ed))) (q (q (w 0x2afe1d383a5110d 0x2b0644183a51221 0x2b0e1ff84050c45 0x2a4e54d8a930029) (w 0x2c427a818701a5 0x252c33e8964830f 0x24c445d8014958b 0x2b1e18580d29177)) (q (w 0x2b26303860d0d45 0x145a565c27d0565 0x2b3629c84c18982 0x2b3e33c86751361) (w 0x2b4611b82cb0569 0x2b4e304860d0dd9 0x17f239fc73f0fe5 0x1fce00780630ca6)))) (q (q (q (w 0x21e44c8859112e1 0xa64153865295ab 0x182c23e867095af 0xdec113837695b3) (w 0x894115837886ef 0x2b6e15c82b486f7 0x1e5c3fcc80b0ff1 0x207640e87f49017)) (q (w 0x8ac1ba4add8f3e 0x28dc1ef4adf844a 0x20643c54ae18e22 0xe5a572c7f715c7) (w 0x1d143fa4ae785ae 0x1fd60a781a88e8b 0xf52227c269089d 0xc3c1cc4ae9861e))) (q (q (w 0x205c4034aeb860e 0x2bb613882b2900f 0xe1a577c79f07bd 0x2bce1ef8af19436) (w 0x1da457ac8110e5d 0x1fda57bc21d0002 0x2b9419247f79032 0x13c627880d295f3)) (q (w 0x257dc44b0085 0x1a5a397c7310e5e 0x58c46247318d5a 0xc8c4f586e095fb) (w 0x2bfe14b828493d7 0xad2580c0290569 0xada581c2b715fe 0x2c0c582c213042a))))) (q (q (q (q (w 0xcfc1a088609607 0x2c2650d8388960f 0xe2a585c1690af1 0x1d0c3cd4b0d85b2) (w 0x1e6e35687108e87 0x6ba587c103035d 0x181c2fd4b118202 0x1e4c40a45fb8432)) (q (w 0x18403186569627 0x2c5e1f1891e962b 0x2c66119826d056d 0x1c9258dc27f0565) (w 0xc7a58ec6ab073e 0xd044474b1f9542 0x245c1a089469643 0x167e2cf85a29647))) (q (q (w 0xc822d1c4ef0d9d 0x1c82592c3df14a2 0xaca593c727062e 0x2cae14e8b298546) (w 0xa64596c29f0565 0x2cc612c82b2965f 0xadc12c802d048d 0x18415b4b338566)) (q (w 0xb641c34b359606 0x2ce627484d2966f 0x1c9a59dc2cd0569 0x100c2bf4b3d89e6) (w 0x20443da4b3f8802 0x2d06356895e8f6b 0x1c4a5a1c3b70e49 0xd1c4954b458cb6)))) (q (q (q (w 0x2d262cc841c968f 0x10725a5c3ab10dd 0x1841594b4d89da 0x2d4611582d4969f) (w 0x2d4e29a853b0839 0x1f1a5aac54d0839 0x139c20e4ae395c6 0x1bc418986d096af)) (q (w 0x165c5a44b598dd6 0x2d6e29786de9693 0x1bac37782690c6d 0x2d7e13286f096bb) (w 0x193a5b0c281056d 0x211400a4b638e0a 0xc3c1f84845909a 0x20543894b6587e6))) (q (q (w 0x457a87aa96cf 0xf1c0c747ab8812 0xed42dd407180e2 0x139c2f44af5876e) (w 0x87c00a4b698a2e 0xfbc1308378843f 0x18345ac4b6b87e2 0x59c0d54b6d8dd6)) (q (w 0x2dc6175833496df 0x2dce2f6847b0bd1 0x2dd620884170aae 0xe6a5bbc2eb0739) (w 0xa7c1f74b798766 0x110c2f44b7b87e6 0x13bc3904b7d8bd6 0x25840a0887496ff))))))) (q (q (q (q (q (q (w 0x2e0e0f581aa9703 0x10722fcc6070bf1 0x10c201fc229007e 0x29242e84b85887a) (w 0x2e1e25285d49493 0x2a125c4c4f30d45 0x1c92542c5c103ce 0x9a43774b8b8b36)) (q (w 0x10f428b4b8d8dd6 0x29441f14b8f8a3a 0x6744f485d09723 0x15fc23a85789727) (w 0x2e5e06d819c972b 0x2e6638082eb0d51 0x1d825cdc2df0661 0x129c2f54b9d9032))) (q (q (w 0x2b8c1904b9f8402 0x2b8e25b82d90abe 0x2e8622984570f55 0x2e8e222843b0c41) (w 0x2e5c5d2ca3f0711 0x14f428b4ba7827a 0x2eae1d683de9753 0x12b2526ca4d07bd)) (q (w 0x104c2f385e903ee 0x110402245e7882e 0x29c42ea4bad8056 0x7c41f74baf8a02) (w 0x1f1e5ce87c69763 0x2e760a4856113aa 0x12c625c84b10f55 0x12e62a785490839)))) (q (q (q (w 0x15825aac54716a9 0x8c25d9c455027e 0x90c11d801504e6 0xc3418b8396976b) (w 0x2ee64f485d4976f 0x21025ddc13d0339 0x1c825dec81f036a 0x161c2b04bbf8dea)) (q (w 0x2cc659882b69783 0x157c5e1ca3b0ba1 0x1ce43ce87b6978b 0x6b25e3c00108b2) (w 0xbac3524bc983c6 0x2f360f181a49797 0xc8452aca550f81 0x298e5318320979f))) (q (q (w 0x278c2e84bd1833a 0x2ee40ce47bf8f7e 0x297e52f819c93c7 0x1ac0334bb981d6) (w 0x126e24d85d497a7 0x2ec25eac3cb07dd 0x1ec42044bd7876a 0x2f66018861e8f63)) (q (w 0x1e225edc6fd0e59 0x28dc389478993da 0x1f063ee87c093db 0x67251bc1fd0bd9) (w 0x1e9c5d54bdd93d2 0x1ea43c84bab8fbe 0x144c01785168f23 0x2f861d5838697bf))))) (q (q (q (q (w 0x1c4a5f1c1ff07dd 0x1f6e3ed87dd1036 0x144a5f2c7910649 0xcca5f3cbdf0866) (w 0x1bc25f4c031005e 0x28ec2e94beb86c2 0x2fbe075819c97db 0x1ad43d787d10ffd)) (q (w 0x98419946b58812 0x2fce52d84fe97e3 0xcd25fac0bb0661 0x1bc25fbc623005e) (w 0x2fe6318861f04b6 0x1a925fdc23d0c3d 0x10c25fec6bd05c2 0x2ffe30e861f0062))) (q (q (w 0x27d630e89f50c45 0x6b2600c6b9177d 0x16642bb4c0383ca 0x97c31b4c0588b6) (w 0x1a9a604c6f1180f 0x1582605c6bd05c2 0x29c42e74c0d8292 0x1022608c501181f)) (q (w 0xc3436944098f5e 0x1b6a3d7c6a30d52 0x1f743e54c139012 0x1f164e787c48f97) (w 0x17424e7c0eb0641 0x1942304bab9756 0x6b260ac6510c9e 0xe7c1f64c1781ee)))) (q (q (q (w 0x17ac27685ec9833 0x30761da83989837 0x1cb260fc7f1177d 0xb41974c218b7a) (w 0xd743774c238662 0x17ee20285fa984b 0x2b1a50ac25d1429 0x8642fc4ac78166)) (q (w 0xbde10b82f68bf3 0x1b3a268c40309a1 0x183436846cf8c1a 0x17f610c85fc8da3) (w 0xbd2218c3ff0861 0x100c26a42f5842e 0xa1610a828489ab 0x133a230c40108c1))) (q (q (w 0x100c26944cf8806 0x135e20184d689a7 0xbe2123c213048d 0xffc21942f9842e) (w 0x1b3630686cc8867 0xbc2179c21705e5 0x183436942f1842e 0x19be305866e8da7)) (q (w 0x18da231c40108c5 0x182431c46378c12 0x19c630586708c73 0x19b2335c60b0cd5) (w 0x85c50b466d8c16 0x2ce62018b38942f 0x2bfa2d1c60d0b45 0xffc5c24aff842a)))))) (q (q (q (q (q (w 0x2a9e37e8aa6970b 0x18aa137c20d04dd 0xfe422c462b8c02 0x18b6300862c88b3) (w 0x1aca35bc6050d6d 0x83c16d46b38c0a 0x1986301866085b7 0x8d225ec3fb0979)) (q (w 0xfdc21442358416 0x10a610885f487ef 0x2e0a2fac0f31599 0x1be45c54acd8b82) (w 0x309e2e381ae9717 0x1e12582cb051665 0xf9453a420f841e 0x179e2d585e68f0b))) (q (q (w 0x2f1a53ac2151769 0x8643f94b3387f2 0x2e861fc8ba08fe7 0x21fdc3fb0961) (w 0x1ce400044b18e6e 0x1cce39980008e6f 0x872000c7350001 0x1dac10e47358ed2)) (q (w 0x8763b6821c8e73 0x1d423acc8190eb1 0x1f743ad47518fba 0x1d263d487488eb7) (w 0x1d723a9c7a90ea5 0x20443f0475d8f52 0x1dae40887748ed3 0x1ce2399c8130e65)))) (q (q (q (w 0x200c00047399026 0x876401821c8003 0x12c23a7c7d10e9d 0x1f4420444b18fa2) (w 0x1db63ce877e8813 0x1cda3bac79d0f0d 0x84c00a47378f3a 0x88e11180148427)) (q (w 0x5210cc2190029 0x85400a42098412 0x85e10b8014842b 0x52110c2210029) (w 0x222400a477f916a 0x1e7646380148f0f 0x523d4c8d10029 0x21a400a47d1919a))) (q (q (w 0x1f8646a80148fbb 0x52401c8c90029 0x1c1184015904a 0x360068230800f) (w 0x8c2008c0110461 0xff42144231916e 0x10142fc44298bfe 0x17f630385fc8bf3)) (q (w 0x82210cc4050431 0xfd43bf42099166 0x8c649d823087eb 0x1e1a3bfc47d0cdd) (w 0x24f43ce47879122 0x1ea64a287a88f3b 0x1f723e8c9430fa1 0x251c3f047dd90e2))))) (q (q (q (q (w 0x200e49f88028fc3 0x1fca00ac82d0029 0x6cc5d347f380c2 0x204e0a08be09023) (w 0x1cb240cc329142d 0x1c10b48258dea 0x5245cb4869801a 0x22ce1d283de9113)) (q (w 0x22d636f8a6109fd 0x2e2245bc13f17dd 0x13a435448c789ce 0x5440d544e98d4a) (w 0x41c08082189193 0x23461e383f0919b 0x134246ac0bb09a1 0xc5406849458182))) (q (q (w 0x6a40c88195015e 0x2e26122833281a3 0x17aa5d3c7370fc9 0x2ed62d784a703ee) (w 0x1b825e3c1090359 0x1a9a4edc3e313b6 0x30a616b8be1895e 0x2e5a615c00502ed)) (q (w 0x185c1974c2d827e 0xb5c4f94c2f8dda 0x1d8c2978bf293e7 0x306619b8c1897e7) (w 0x157a618c1030429 0x1f2c2af4c339482 0x37c45a4c358ff6 0x30de3e3855e916b)))) (q (q (q (w 0xeac0a08c330e21 0x204c348855e9867 0x272c1ef4c398e22 0x30f616c8bd09877) (w 0x195c61fc29d0ce1 0x2fce06d8bf29883 0x22d2621c0df09fd 0x1fdc34948b5868e)) (q (w 0x311e06d84fe988b 0x20141ef8b1d0dbd 0x31263e187bb0f4e 0x18aa625c5c10e59) (w 0x10a23f4c7390fd2 0x41c0d64ba7974e 0xc8434886de989b 0x31460dd8b96989f))) (q (q (w 0x2cca629c1e71459 0x16446194c5588d6 0x197c32e89ee9867 0x197e1cf83ee8cbb) (w 0x1c4419b86ab0ddd 0x16440a08c3898af 0x4fc2c8855e9873 0x316e18b86ce98b3)) (q (w 0x2ec262ec7f90f91 0x316c3934c5f86b6 0x7445244c5b8e42 0x318e22a855c98c3) (w 0x13f4632c48d0b9d 0x1f245568a5b0faa 0x173c53884fc98cf 0x319c2ae84890926)))))))) (q (q (q (q (q (q (q (w 0x31a62e3872c98cf 0x1072633c4b718cd 0x28b2635c5b30b6a 0x13b45bf4c6d8b8e) (w 0x75c1ef4b7f98b6 0x1352638c35118df 0x31ce28d85130176 0x157a3f6c7ed0cc1)) (q (w 0x1cb263ac13b095e 0x10ac30e4c778e0a 0x1bf42fb87ae98f3 0x31f62fb864e98f7) (w 0x1bd435f84bf0d45 0x1afe36086a4897f 0xfc263fc4910ba9 0x17143964c8183ea))) (q (q (w 0x32162e1872c9907 0xf0c0064c878e06 0x322e381872c9913 0x1c44646ca2b0ba1) (w 0xf7c51985d0991f 0x188c21f861e9467 0x32461db839a887f 0x1a8a630c3a518c1)) (q (w 0x11d460a4c938e32 0xbd260ac5f718fa 0x32561ce839b0612 0xe6a3c6c78d0339) (w 0x2fc2694c9782b6 0x116c6028c998af6 0x16662de84170b32 0x19c2602c08507f5)))) (q (q (q (w 0x2d8e32b8b6304f2 0xfbc09b818d0271 0x326e13c839a831b 0x31ca64ec5350bd1) (w 0x31ca64fc4130876 0x1a5a650c4130856 0xbac1974ca3895e 0x4e405780d2994b)) (q (w 0x1c0c6414ca7826e 0x16942d0841c9907 0x195c2408c3e8b43 0x1dec1374c3f8c9e) (w 0x7740d5477b843a 0x1f6e3ed85d29953 0x554655c5c50355 0xccc18382f6995b))) (q (q (w 0x41c1228caf866a 0x32ce28f86ee9963 0x107265ac33707c5 0x31e229bc5410a6e) (w 0x10f45ff4c798c5e 0x152c20e4cb78c3a 0xdbc1f9454b8aa6 0x13b423d89c69973)) (q (w 0x326664c8576938f 0x32ee3328ad70e4d 0xf7a65ec36f0de1 0xe9c1f04cbf874e) (w 0x19941df87269983 0x1dde3bb82349987 0xe5c1cd80bd05e9 0x6fc06d8bae998b))))) (q (q (q (q (w 0x104c2228b58998f 0x166638185989993 0x1bba665c2e90669 0xc5c3684ccd86ae) (w 0x19941e78726999f 0x1bdc3964cd18dee 0x2fae3188bea99a7 0x335631b82270da1)) (q (w 0x333266bc1b10129 0xa9c3924ccd8d7a 0x336e06c819c99b3 0xe625c4c0fb1711) (w 0x14143964cdd85d6 0x1af417286a699bf 0x338e039809299c3 0x300439183c10b71))) (q (q (w 0x1a92672c6f50d72 0xfb24a2c6a3128a 0x17dc63c4ce78766 0x30e61d58c3898f3) (w 0x2ccc3d9840707ed 0x9402b80a50e6e 0x13fc27e855d0abe 0xb1439c8782804b)) (q (w 0x29dc3da845880af 0x1ce6332872287ef 0xe623c1c5291885 0x19fc38647b38172) (w 0x316a33fc6ad0db6 0x310e37b841d0cc6 0x19fa012c4b70049 0x1f543eb881713b2)))) (q (q (q (w 0x1a1c1f1467f8b9e 0x20242e846878dc2 0x316e20985b89013 0xaf615e82c10e75) (w 0x1a1438688070db5 0xb06356867f0d02 0xfba33fc6910641 0x1894310480786ba)) (q (w 0x33ae35d86a299d3 0xe72371c6e31289 0x28e40124ced85de 0x962e887d30f76) (w 0x1752677c62f0dd5 0x13142bc4cf18a4e 0xe9c16c8b24898b 0x33ce27284d4964b))) (q (q (w 0x175267ac2590c41 0x1f043fd4c139826 0x33e61b886f099ef 0x105c3374cfb8c62) (w 0x33fe25b84fe99fb 0x2932680c4b709f9 0x28341cc4a4d8d5a 0x341608081a89a07)) (q (w 0x310a683ca3d0711 0x1b1c3774c438fe2 0x342e36387249a13 0x1fc2686c4f30839) (w 0x343e2f685eb0a9a 0x1c92688c6630e41 0x31143de4d138d82 0x345606f8ae2988b)))))) (q (q (q (q (q (w 0x1bc268bc2d91545 0xa8c3914d1986da 0xfbc2798cce9a37 0x13bc3684d1d8dde) (w 0x112413286389a3f 0x348e0a0855e9a43 0x84a692c5f713e9 0x1d32693c02d0176)) (q (w 0x46c26f83010146 0x5fc2af824f0522 0x28e41ef83e10302 0x1f7c3e987a70eba) (w 0x137c3b8411b874a 0x5fc127829108e2 0x53c45542918302 0x1d362c98baa89bf))) (q (q (w 0xe723aec35111e9 0x28d4660477184fe 0xeb447b4bab8b0e 0x34ae16782b49a53) (w 0xaca696c3ab0e25 0x1972697c38904da 0x137a313c6270c52 0x27b466044df82a2)) (q (w 0x27b6141839c8c53 0x34c629983511465 0x34ce0a181450e6d 0x2c261d38b091981) (w 0x34d62d785ab0839 0xf7a630c58918c1 0xe7269bc3a10692 0x209a69cc39b0612)))) (q (q (q (w 0x344554d3b8102 0x21aa69ec8ed0022 0x19dc4784d299a52 0x2f126a0c8e31a7f) (w 0x1c69e4d438b12 0x351604088e29a7b 0x351e27784e50d45 0x319a6a4c6170569)) (q (w 0x9fc1cd4c678b0e 0x353609d8d4b8e0a 0x6ba6a7c5f71a8d 0x13942684d5181de) (w 0x2cc412382b69aa7 0x355e18487249aab 0x303e2c38c0f1a01 0x187a4f3ca7113cd))) (q (q (w 0x139446a4d598476 0x174451d855c91ab 0x356e17283969477 0x195c328847708c1) (w 0x23b64768d3c9abb 0xb4c69ec36b07e5 0x35861b283ee9abf 0xb444684d638786)) (q (w 0x3596177839891a3 0x2eb26b3c3c307dd 0x2eb604a809704c6 0x35a60ca80b10331) (w 0x35ae14f82a30e4d 0x31026b6c25f048d 0x1a92620cc7d0bee 0xfca6b7c2e50d7a))))) (q (q (q (q (w 0x8ec1574d7183d2 0xe6c05e83969ae7 0x64c15280769aeb 0xdac4764d778322) (w 0x8cc15b4d7986ca 0x35f60e788649af7 0x35fe37c859f0af1 0x2d726c0c2d90d29)) (q (w 0xc8a5accb5919aa 0x1aac19b869315ca 0x27aa66ac6eb0de2 0x187431186250466) (w 0x361614e82b29b07 0x118c27687030af1 0x294c1f14463883a 0x33ce679851a94a7))) (q (q (w 0x85a6c3c1091189 0xc341784d898172 0x10ca6c5c6a90d46 0x363628e8517087a) (w 0x9f464a44c98992 0x15fc5ca84629b1f 0x3646120833288c7 0x364e10a8213056d)) (q (w 0x69a529c33f14a5 0x75c4294d9582a2 0x36665e388c49b2f 0xf826cdc1030359) (w 0x2bf26cec3a5039a 0x2c7c1c34afd82ce 0x367e08181a8963f 0xb5c16c839d11fd)))) (q (q (q (w 0x214408188449b43 0x33ce679851c9b47 0x1c9439184810b71 0x369e16c86969b4b) (w 0xc7a6d4cad31341 0x17fc57b4dab85b2 0x292c18f43fd87fa 0xf9c1b94dad8f3e)) (q (w 0x36be3778b8d061e 0x19c26d8c71d199d 0x10ac2314db3854e 0x118e54d851d0a2e) (w 0x147608381011179 0x36d6001800b0225 0xccc19781071b11 0x134e27384d29b6f))) (q (q (w 0xbc2334c6690e4d 0x11d41848655071a 0x36e63318bbf0e46 0x1c8c2b5838d0ca9) (w 0x15c4396456b977e 0x1cb42b28724977f 0x285c5df8657071a 0x14dc22489450dda)) (q (w 0x3046dc8403083a 0x351c35c86a50d46 0x339429f83729b77 0x1c8c2b583b7128a) (w 0x8a43058da905e2 0x1b546a38dbb045e 0x1a9435180c11b72 0xefc391456b8d72))))))) (q (q (q (q (q (q (w 0xc1c30488690cca 0x1bbc5c686eb142e 0x1a8c20180c10ad6 0x195a2b5c6b90d4a) (w 0x228223bc65108ee 0x36e641c8ce58102 0x36ee39685051289 0x18dc113827f05e1)) (q (w 0x1a9435180c10892 0x36fe07584fe9b7b 0x247c44781c31055 0x10746de84769b83) (w 0x1a8c20186090892 0x9e432a4dbd9a8e 0x15541b888690cce 0xc1c208841908b6))) (q (q (w 0x370e33a89928cab 0x308432a8bbf16c5 0x351c201856b098e 0x3046de86ed142e) (w 0x1a8c6dd86a50d46 0x13f44a546559a8e 0x13f63e987bb0cee 0x23fc449813d10e5)) (q (w 0x228409e88809843 0x308433b8dbb921e 0x371633b894e9b7b 0x164c2e84dc79316) (w 0x257c43984fd1b93 0x29745f744fd8cee 0x13f44b488a11b7e 0x6c46a08dbd1b8e)))) (q (q (q (w 0x107c017802b025e 0xa0410b82430c46 0xc24172830b032e 0x1ba4318855510d2) (w 0x182c24286670822 0x31f46208657196e 0x15cc2b285bd0b8a 0x2f6c28289450ae2)) (q (w 0x30425784030ad6 0x351c28f86a50d46 0x18c230402b8caa 0xa9c32b84fd8736) (w 0x11dc20e84c30ca2 0x2e34183886904f2 0x1a9406086ef142e 0xac37586090806))) (q (q (w 0x2efc4a244c38d46 0x131c27e46558d46 0xa9c26184130caa 0x9e423b86570ca2) (w 0x1bbc1838869142e 0xac3758609171a 0x1a9435184030182 0x19446d9839a8057)) (q (w 0x1c3d444c388ee 0x1a263c99d001a 0x21a227ec2cb058e 0x22ba32ac2cb058e) (w 0x1ba6484800d000e 0xaba3d4c1631505 0x3400382150426 0x12dc5e24bbf8462))))) (q (q (q (q (w 0x1ba600886e89883 0x2efa6a3c1650735 0x8fc15b4bbf8022 0x1c00687869b67) (w 0x36f644d80111136 0x372e39184f30d9d 0x1c00680111161 0x3ec19a4dcd9242)) (q (w 0x5840d74dcf847e 0x6bc39583989ba3 0x202640486de9ba7 0xdd26eacb2f0735) (w 0x375e12d8307064e 0x187a6ecc43f0861 0x12dc6194ddb8bee 0x377e18783969bbb))) (q (q (w 0x3786130825b055d 0x199437b8dcb1985 0x107c3114dcb877e 0x37961df8cc49bc7) (w 0x1b3a6f3c4e709a1 0xe40984b3d967a 0xadc13a8b029bd3 0x37b633286509bd7)) (q (w 0x37526f7c6f704ea 0x96c15a4dd584e2 0x377a6f9c2611be3 0x2cf43664ddf860e) (w 0x127c25289588d9b 0x161c2c48886967b 0x37de0f381ac9beb 0x14cc4294df98b82)))) (q (q (q (w 0x16244364dfb92fe 0x53c6cf4dfd920a 0x37fe2e38b0e9b3f 0xcd2700c10b1525) (w 0x171c54f4e03847e 0x38163828d5c953f 0x2f1a613c10b184d 0x1c046b24e078b8e)) (q (w 0x21dc2c989809acb 0x127c41e4e099bea 0x2d044ad4e0b92ba 0x33ce3808cf29683) (w 0x33fa706c6b90e45 0x11fc03c47bf8f7e 0x4ba707c0930132 0xfba278c13709e2))) (q (q (w 0x114c1fd4e118762 0xe5415b43fb88ae 0x120433743958e5a 0x1c94391827f08a7) (w 0x8e611c82b49c27 0x381270ac243056d 0x377c1f74e0584fe 0x195a70bc72b0762)) (q (w 0xb44fb4e1984fe 0x2f863558be09c37 0x387620884130b75 0x2df256ace0915a9) (w 0xdb41f94e1f9c3a 0x1c0405f86a69c43 0x114c3924d659aca 0x379a711c72308a7)))))) (q (q (q (q (q (w 0x90c15a4e258ada 0x1c042fe861e9c4f 0x12a420e4e298e0a 0xb415a4e2b894e) (w 0x1fc42cf85b89c5b 0x38be2798c6b08f6 0x1bb43778449180d 0x13bc2098c08980f)) (q (w 0xaba277cc070da2 0x174a604c29d0546 0xf40984e31893a 0x1c8c71787269c67) (w 0xac630b82b09c5f 0x1c8a71ac2990565 0x38de37d86c70776 0x158271cc36d0dd9))) (q (q (w 0x142194e3b88aa 0x1c92219c4d518e6 0x10f44ef4e3d879a 0x18c430f4e3f8892) (w 0x187c13282b49c83 0x170c2314e438476 0x22d629788b488c7 0x391635282e10055)) (q (w 0x1bc2723c41708c1 0x3926317843f064e 0x2a92725c06302f1 0xd741974aa58dea) (w 0x393e16382b29c9b 0x394647a852f108d 0x18e2729c4b71a45 0x14bc42a4e55888a)))) (q (q (q (w 0x14a44c74e578a4e 0x214272cce5710c2 0xfca72dc9630a66 0x397e1658e5d86b2) (w 0x2dcc2f484451a19 0x6b2686c5c10bda 0x105c2564e618b8e 0x396c4b64e638826)) (q (w 0x14a44a54e599cb2 0xc341974e65909e 0x2a4e54988bc9ccf 0x216a734c7450e1d) (w 0xfb2735c9890a52 0xbda736c2c70792 0x39be199832f0172 0xaca738c4470085))) (q (q (w 0xf0c6de4e7384ea 0xa041594e75878e 0x16c24280769cef 0x39e60c981990e4e) (w 0x39ee1b683671b79 0x1a62015c6fd0055 0x39f625b8cff19ee 0x39fe132825f0569)) (q (w 0x336a740c1031b25 0xdbc5f14e838366 0x383637a8e0c9d0b 0x374e0b082e31ba5) (w 0x181c2fc823b177d 0x18242aa86ea9d0f 0x3a2620a860d0836 0xe641cd827d1b11))))) (q (q (q (q (w 0x1db63b687b69d17 0x282c41181d91131 0x282e02f80788f6f 0x3a3616882d311d9) (w 0x10a747cb530bd9 0x33409c4027804e 0xb5c355831a9d23 0x5fc1c38711018a)) (q (w 0xeac3ac8795102e 0x35166a288269d27 0x3a5620884170aa9 0x1dfa2fec4050bf9) (w 0x100c693477f8546 0x141e28388d49a4f 0x31f246ac4f31b61 0x170c5234c7d8dfa))) (q (q (w 0x353e37e8d4e948f 0x35e228ec10b0a39 0x1edc6e04d7986b6 0x358e0f88d628f6f) (w 0x396a6afc1fb1abd 0x171c6294db19cae 0x330e37b8cc298a7 0x21a2676c70119d9)) (q (w 0x1c046b748698022 0x15ae37a856a9adf 0x380a3d4c5c50f51 0x181c3f94dc1821a) (w 0x327e2218c9e8fe7 0x30b265dc6f71975 0x8441fe4c2d8366 0xff63958cf28423)))) (q (q (q (w 0x1eba679c22b1b95 0x1465847af9592 0x331e2948cc69963 0x2d8a1fbc3f907ed) (w 0x18246864b638e0a 0x301e5698c069a1b 0x197260ac6fd1829 0x1804313465d8c06)) (q (w 0x194403284608c4f 0x8c44344dcb8c9e 0x324637d8c9090d3 0x35921fec70707f9) (w 0x2c6c74d6585de 0x34c60eb8d309b1f 0x21a08dc1410235 0x1ba2043c0010e8e))) (q (q (w 0x1b4c35246e99212 0x8fc657474789d2 0x2b861d68ae09c07 0x203668086ad1019) (w 0x10c272bc5810af1 0x2f664ef85f717b2 0x31062c481411881 0xfb2615c0031855)) (q (w 0x18646b64e5b86f6 0xf141f64e978062 0x127c41f4e9986a6 0x127c4394e9b92be) (w 0xd4c1f64e9d9042 0x2e6a750cbbf1d3f 0x11cc2304ea38202 0x3a9e3058dca9d4b))))))))) (q (q (q (q (q (q (q (q (w 0x3aae3038ea98832 0x301a756c14f1a09 0xbb419a4eaf8482 0x3abc1994eb18202) (w 0x3ad60e5886e9d67 0x18e275bc64b0bf9 0xfc275cc61f087e 0x3a8c0084ebb965e)) (q (w 0xacc03081a49d47 0x2f560ef8bd49d7b 0x84a75fc1df1acd 0x364a760cdb7047e) (w 0x253a761c101020e 0xfba250c8350942 0xeac3cd4ec59cea 0x3b265b085fc9d8f))) (q (q (w 0x19c2765c2e1065d 0x288a766c65108ee 0x364a729c5811ca6 0x13f4767c00d0022) (w 0x3b4616382cb0462 0x1c00680110fc1 0x37643114ed39342 0x14742e38a9a9bb3)) (q (w 0x258a28ec009117a 0x263445ec97119fe 0x3b5622a8562931b 0x1afa76bc5fd1d71) (w 0x2dc0b846bf8dea 0x316452087109db3 0xecc1d88bbe9483 0x3b7607f83309db7)))) (q (q (q (w 0x269276fc701072d 0x3b864d0899d0d5a 0x1f844a486ad098d 0x3b84003800d0022) (w 0x3400882189dc3 0x3ae2771c607000e 0xb744344ee58482 0x3ba600882129dcf)) (q (w 0x26e2775c2c719cd 0x25fa776c9bd0d5a 0xfb2777c8850b22 0x3bce1b68ef18596) (w 0x35d41cd806302e1 0x3bde06d8cfe9deb 0xe741cd83bd1dcd 0x3b7e1758ede9df3))) (q (q (w 0x194277dc6fb0e45 0x8fc15a4efd8e0a 0x3c063668efa9dff 0x36f2781c52f19fd) (w 0x3bea782c30f077e 0x1b3a229c6fb08a6 0x114c37d8f0119fa 0x17e4217862099fb)) (q (w 0x33f61898cfc9e0f 0x3c2622284430de1 0xcc267bccf70d2d 0xa8c3284f0b816e) (w 0x8dc15a4f0d9d9a 0x3c46120832e9e1f 0x3b9a72bc4af1cad 0x3c4e1988333047a))))) (q (q (q (q (w 0x1e6a78ac23d1bb1 0x2f8438847458e8a 0x28ac3cd4be18abe 0xb2c6b94a2b8ba2) (w 0x1bb468f86f09e2f 0x63278cc36d0c62 0x7fc1f985e904c6 0x3c5e13f8f169e37)) (q (w 0x3c761b581ff07e5 0xd1c29780df13d5 0x3c7e1208dd893d7 0x1a52790c2d90641) (w 0x37847714e699cd2 0xd9c7714f239bbe 0x3b8a71cc6ed1c72 0x368a792c35706c2))) (q (q (w 0x21126d1c4fb0212 0x1c42b800d0022 0x1be43924f2790ae 0x3400388029e53) (w 0xcca795c9950022 0x35d2796c35f046e 0x1c10a4f2f84e2 0x170c4a64f318022)) (q (w 0x3400388ba9e67 0xcba79ac9530022 0x4f443b4f3785be 0x3cee37d83969e73) (w 0x3ce279ec6b90dd9 0x19e44854f398292 0x3d0622a8b9c9e7f 0x3bea79dc3b71e75)))) (q (q (q (w 0x91c15a4f43876e 0x8cc13682ae9e8b 0x245ab8bde9e8f 0x3ac06c885096af) (w 0x4400388c490a3 0x72c40f4f49801a 0x52466d4f4b839e 0x243433d88fe99b7)) (q (w 0x26cc33d895a9e9b 0x216c33d884e9e9f 0x26d433d895c9ea3 0x262433d894e9ea7) (w 0x5040a488649eab 0x3d6609f886c9eaf 0x212444680db1201 0x211c06d88e49eb7))) (q (q (w 0x6fc41a485190a2 0x3400a48e58376 0x3d264c28f489ebb 0x3400880070f39) (w 0xf141f74f5f9326 0x131e00884c69ec3 0x291e21d8443148d 0x3d8e007801302f1)) (q (w 0x3a0a7b2c0eb0645 0x7a41f84f67827a 0x96612c82b69ed3 0x1afa7b5c27f1661) (w 0x9e46f64f6d85ca 0x3dbe14f82ae9bdb 0xf7a7b8c0f5035d 0xaca7b9c33f037a)))))) (q (q (q (q (q (w 0x12143384f759e1a 0x34663188d18890b 0x16da7bbc7c718b1 0x3de60c9818f00ea) (w 0x20026d3c4b71b4d 0xbf416d86b30eea 0x1bbc68686f085b7 0x1ace0f382fd8aa2)) (q (w 0x1c442e886ab1965 0x32ce07781ac8eeb 0x343630686090dd5 0xfc27bdc00b05e1) (w 0xc9c1574f7d859e 0x103c3d74f7f872e 0x29027c0c4050806 0x3cd2520c3ad0b22))) (q (q (w 0x1a9a7c1c36906e2 0xb441f84f8585d6 0x28a60f38a289f0f 0x3022683cd070ac1) (w 0xa8c04b4f898482 0x7b40d54f8b8552 0x3d40d24f8d8b82 0x19863f786609f1f)) (q (w 0x195a3f7c7a718dd 0x14c424d4c6f88be 0x3e463478e6e8937 0xaca011c0230469) (w 0x39fc75c4f9394ea 0xcec39d4f958c3e 0x53c541433b868a 0x2a0e12089f68e77)))) (q (q (q (w 0x252a7cbc5870ba5 0x1bba7ccc9690cee 0x8ec7204f9b8aa2 0x1fb27cec5f71c83) (w 0xae4159421d843a 0x147c2c085ee8fdb 0x17a42d58e2a9f3f 0x2ed425c85ab8bda)) (q (w 0x3e8e09d857c9f43 0x3e96077814f0349 0x3e9e35484e909a1 0x2f8640b8aad17c1) (w 0x2ba27d4c23b0569 0xd9c3774fab965e 0x12947cb4fad8d7a 0x8cc06a8aa29f2f))) (q (q (w 0x3ec61b38ebe9f5f 0x1cba7d9ce2b0bd9 0x10dc3d54fb581ce 0x124271809f003a) (w 0x17442e9871108e2 0x20540c0817f033a 0x1e4c3ad87411462 0x4f42c983870f32)) (q (w 0xb3c64040498756 0x129451a83e2813f 0x4bc0148afa88e3 0x138e18783150266) (w 0x348a640ce870569 0x136c35b4e878b12 0x1ade3b5873489b7 0x328a3b5c0cd0635))))) (q (q (q (q (w 0x16f42bc4ca38d56 0x3ee671585ee9f6f 0x17a42f585491c55 0x3ef614c83d09f77) (w 0x3efe37a86b90e49 0x2cda032c0651605 0x2f8a7e0c79f0f26 0x120c04b4be386ca)) (q (w 0x3ed60708fb49f87 0x17b27e2c36707dd 0x16bc5aa4fc796aa 0xf727e4c5eb0bda) (w 0x136c34c4fcb943a 0x200421484db8d2a 0x15ae2fb856a9003 0xbc271cc6311c71))) (q (q (w 0x1f944004fcd8182 0x200642888948fcb 0x3e6a7e7c7f10bd1 0x9b45844fd186de) (w 0x90455d82b50572 0x17dc6ec4fd38292 0xa5c15186529fab 0x301c18684ee9faf)) (q (w 0xc4c1878722980f 0x3f6e2f986989fb3 0x4d25fdc26917f5 0xb8435f4fdd807a) (w 0xc3c19746bf8bee 0x16f46454fdf8612 0x3f8e15c8aaa9fc3 0x9d455d4fe59982)))) (q (q (q (w 0x3fa611b8e6e9fcf 0x3eea7f5cb550bd1 0x2b3c4d34fbb83fa 0xd041ef4a099412) (w 0x246433d8924959f 0xf5e14f83d69fdb 0x25fa7f7c4b70e61 0x24627f8c9c30b0e)) (q (w 0x12dc34b4ff38102 0x1e7433c88029feb 0x325e13e8c969fef 0xb245764ff98e56) (w 0x3fee6ea8ed295db 0x53600087550299 0x3ff6153829d0735 0x20d444c8081129d))) (q (q (w 0x1d8440b87749fff 0x25ea3bac9c90fa6 0xafc1f150018ce6 0x3ac5318beea007) (w 0x40162c3871094c7 0x194a803c5f708ed 0xb2415946678cce 0x402e1d68872a013)) (q (w 0x26da806c0bf1aa5 0x19f433d89af0bee 0x8e61668238a01f 0x1a7634e86a10055) (w 0x164c43285c510ed 0x3fcc41546a19bea 0x149c2e84df5911e 0x19ec33989589fe7))))))) (q (q (q (q (q (q (w 0x404e2268042a023 0x2cf4417849d1071 0x339c14b8b78a02b 0x19f44c94b798e56) (w 0x182449d895317fe 0x2e4a673c607082a 0x1cac5474b93827e 0x405e3188620951f)) (q (w 0x1bb427684490aa9 0x1d7442350198dde 0x2d1c425475d960e 0x37c4214b07960e) (w 0x20ca5a3c4fb10a2 0xb34787501b893e 0x8dc5f882b49e1f 0x8c40068f3097e3))) (q (q (w 0x18343058efa9e63 0x1b1c1b486eea03b 0x408635c8944a03f 0x408e008800d02e1) (w 0x2e4a674c41f19d1 0x26742634b938b12 0x1cac1df8c9a898f 0x326e109832e933b)) (q (w 0x2962812c007001a 0x1cac20c841b0b72 0x2c427b80d2a04f 0x40ae27b8ac6a053) (w 0x174a7fec72b1ff9 0xeb44de448b8916 0x4fc4bd502d9102 0x3cc41ce502f9102)))) (q (q (q (w 0x408c1ce503190d2 0x28ca819c72b1e62 0x21ca519c5270682 0x39ba81ac94d0282) (w 0x180436d5037847a 0x20441a50398c0a 0x10141ff861ca077 0x2f965f287c2a07b)) (q (w 0xe6a81fc0750129 0x1cc0ca504184ee 0x3ff413c8650a087 0x21a48194ffd8e56) (w 0xe6c14d818ea067 0x4102822c72b077a 0x3d72820c72b077a 0x289a7aec0070022))) (q (q (w 0xefc81850478e56 0x21a2824c72b0776 0x140bc504b861a 0x1d40c8504d8006) (w 0x414636286eea09f 0x392a821c3cf2085 0x280a725c4871ad2 0x33c0c84a03817a)) (q (w 0x4156066812ea0a7 0xf3c39585b50cd1 0x409643490248cd3 0x415e06683cd0325) (w 0x3b7264dc2171935 0x3c5276ec35505c2 0x17c46f14f158bee 0x416e2308652a0b3))))) (q (q (q (q (w 0x1cac33482790cca 0x96c30f505d8b86 0x392c0ca505f84d2 0x224c2e2894c832b) (w 0x418607a88ba9c97 0x2b400087550295 0x2b63958d5c8003 0x20820a5c72b1989)) (q (w 0x1b823aac1d103b2 0x25626aec3410a4e 0x2b2831c9570cb6 0xee479a50659dc6) (w 0x34832506790e6 0x2572832c5c51e62 0x1f72834c8e30682 0x41ae00680070022))) (q (q (w 0x41b61e783cd0dd1 0x3400380110fa1 0x41c60e88872a0df 0x41ce16c84b70d31) (w 0x232c4cb894113dd 0xf4c152819093df 0x293e52787fca0eb 0x1a8c35280c1142d)) (q (w 0x3f343524a178e56 0x3bea7e6c72b0d46 0x194277dc3970d36 0x1cac6f65077854e) (w 0x41ee28f8132a0f3 0x15f283ec2d70649 0x1044692507f895e 0x378e1198de29a4b)))) (q (q (q (w 0x248e48c867d1245 0x21ba840c5670e4d 0xa5c79850838372 0x421e0dc886ca10b) (w 0x3e9a844c2331b55 0x3b8a845c8690022 0x2082846c3c9078a 0x388a847c1b90386)) (q (w 0x4c2848c22b078a 0x7ec1f85093805a 0x425e4348fa6a12b 0x17142e3872b2115) (w 0xc2418b86a4a133 0x3b8c84c509b8e56 0x42760408014a133 0x358284fc3b11ac1))) (q (q (w 0x448124d61878a 0x35f441150258462 0x19dc4874d7da11e 0x428e0dc8bbaa143) (w 0x429641f8081114d 0x40ec44c50a792be 0x1e7433a87d0a077 0x42ae0f883f0a153)) (q (w 0x1cac0568ea91e61 0x6d443c4ea99dc6 0x8ac3608e22a15b 0xecc7c350af8e56) (w 0xe645478170a163 0x42d680c8724a167 0x42de42e81d7124d 0x42e60e281bf1095)))))) (q (q (q (q (q (w 0x42ee0e281d71085 0x425e0088ee3212d 0x4400680071181 0x6fc0dc8840a17b) (w 0x210c0e58864a17f 0x266483750bfa17e 0x213c299895ca0df 0x42f64ba90bca183)) (q (w 0x3422861c5331225 0xb447b450c586ae 0x431e7988f3a9ed3 0x3d72864c41f0c41) (w 0x75441050cb906e 0x270a7a5cf4b1082 0x2122866c8630a66 0x3ccc4a550c3a186))) (q (q (w 0x39642e18dfa9e67 0x30845cb4dfb8b96 0x164c4af50cf909e 0x14a44b750d190e6) (w 0x7d471050d390c6 0x12744e950d585a6 0x172c2e885d32182 0x70c0ea8842a1af)) (q (w 0x208c0df881ea1b3 0x19dc83750d9a1b2 0x21ca86ecf3521b7 0x220286fc84f0396) (w 0x19dc870c85d0396 0x3f7c73750dfa1be 0x43966d48868a1c7 0x439e1e383c32179)))) (q (q (q (w 0x2752874c8691549 0x17ea875ccff14ba 0x2602876c227206e 0x2342877c9150292) (w 0x43410c48d183ea 0xf1c64450f1820a 0x40de11390369913 0x3411880071dd1)) (q (w 0x346e68d8e229dd3 0x240a39cc3c90e71 0x14345c24dfd9bfa 0x358c7ae450d805e) (w 0x2e160e1908f106e 0x2e6a7aec3c707dd 0x13bc7374b9b81e2 0x20441e44ef95a6))) (q (q (w 0x21da847c95d1cdf 0x187a879cbbb13aa 0x43de11e90f584ca 0x25a2835c87b20d5) (w 0x259a87cc85d0a52 0x14a443a4e6b9cd6 0x11f47c550fb9082 0x2322335c66d0cd6)) (q (w 0x111c022466d83be 0x3742049c093012e 0xaa42424dd181aa 0x40a618c9028890b) (w 0x368a7c2c7011f09 0xc745a34da381f2 0x41060ad9040968f 0x1ce2836c3c120d9))))) (q (q (q (q (w 0x3c28e47398dee 0x2f2e3808bca8a3b 0x3382514c5c11451 0x1bfc6424ce18e02) (w 0x3e960ed8fa4a1fb 0x2322350c70b0d41 0x17145b750ff83ba 0x3c661138f1896df)) (q (w 0x138a78dc36b1e35 0x410482e44e3844e 0x332620a8cc8a0bb 0x872780c6fb1e01) (w 0x7bc7d0421d8c06 0x130e38284c28c07 0x3d12024c1b90091 0x2b4c6034f45844a))) (q (q (w 0x17dc37e86a2980f 0x44060f28c6c9f43 0x283a28ec0130a39 0x110c6644a0f8b82) (w 0x2e4e0dc8b929993 0x8523a6c1d10e99 0x3da2881c1070202 0x16244104f698766)) (q (w 0xa7479851059066 0x431e43490c6853b 0x2122883c1411a85 0x3972884c82903aa) (w 0xd4c7b04e5d85a6 0x442e05e8c269ec3 0x2eea886c59b1289 0xeac408510f81b6)))) (q (q (q (w 0x444e20186a2a223 0x155a88ad0ff1189 0x2dd425685ed1836 0x20cc0dd88528aaf) (w 0x6ec4104c1b912e 0x2ef65de8842a22f 0x446645081b31101 0x17b288dc1b31775)) (q (w 0x6cc88b511d8972 0x10944bb5117977a 0x376288fc50119fe 0x3400891218426) (w 0x3b8c891c231000e 0x106c8868a58a24b 0x85a20dc6f50c1a 0x19d44c3510d85d2))) (q (q (w 0x2822894c98b224f 0x44ae56885fd1dca 0x44b648085271209 0x27144d4867d12b1) (w 0x44c63258abaa25f 0x44bc120872d1d72 0x2162895cad12256 0x25624b2c9650a5e)) (q (w 0x44d645091338102 0x220289bc0b90221 0x44e642e88a1221e 0x26be4d7867d12bd) (w 0x3b8c3c2835307dd 0xb1c1658ee50c0e 0x20d48568898a277 0x39c409c50ad9afa)))))))) (q (q (q (q (q (q (q (w 0x1c0c3284e718bda 0x44fe5ed8a08a27b 0x44e64b49139121d 0x45064c8852712dd) (w 0x41ba89dd13b1555 0xf1c534514396ca 0x3cfe79f890c94d3 0x19e64bb867912f1)) (q (w 0x21e28a2d11910b9 0x17cc73451478366 0x161c4bb51498d5a 0x243c33a890aa297) (w 0x453604088389217 0xea61c583a904dd 0x348a8a7c2c71ce5 0x1e4c51c83871852))) (q (q (w 0x7b41008db8a2a3 0x3fa61138fe8a2a7 0x17f27afc6751ebd 0x4f41c35131a262) (w 0x3ae28abc3ab22ab 0xcbc555869f0596 0xfa415a469f8482 0x217c0d98882a2b3)) (q (w 0x38ac5a98b68a2b7 0x2aaa5b4c4a71536 0x456489d515d8596 0x904396912b0d3e) (w 0xd4c6b3469fa25e 0x3b1e2c88ec69acf 0x208a895c35b07e5 0x445c5de8865038e)))) (q (q (q (w 0x41ac0d98dbc977b 0xb465de82d11e4e 0x445e1cf826d0709 0x224a89dc2cf07d9) (w 0x149c4c55159a19e 0x244a8afc9bb12d2 0x204414512da25a 0x207a8b1c8ff22c3)) (q (w 0xb2c1f951658102 0x45a60fa8e6ea2cf 0x45ae7ab8f39112d 0x28228b6d08f1149) (w 0xf247c3516f99a6 0x4c05b8e8a9f0f 0xab41cb4e8b8222 0x38b47455171865e))) (q (q (w 0x45ce1388f309d17 0x326a8bacee722e1 0x854766517796c2 0xacc14d8092a2f3) (w 0x42e485d888ea2f7 0x45f60ea882aa177 0x45fe382827f1ee9 0x2a4a8c0c1dd1a09)) (q (w 0x32348024a9381fe 0x3046574c8d8b0e 0x16243df5005866a 0x99e1338098a307) (w 0xe6c1cc82e90429 0x5840a987dca30b 0x46261a8885ea30f 0x223a8c5d17d1095))))) (q (q (q (q (w 0x145c7cc5083a106 0xada8c6c51f0a4e 0xa04637518f865a 0x2116549884498df) (w 0xe72549c1ef031d 0x1a1a8c8c27f05d2 0x1f7c3eb87a713b2 0x1a2434289da8d0f)) (q (w 0xdf2342c6870baa 0x326c10f8223022e 0x7144324687908a 0x224a422d08303a2) (w 0x15e24edc919038a 0xf048c250838b4e 0x1bdc32b51858df6 0x4cc57d812ea327))) (q (q (w 0x22c40e2878695f7 0x2dde3808b76a32b 0x465e0b081650fc1 0x46664bb867d1299) (w 0x400a7edc4b71fb5 0x11d4230434f869e 0x466e1a88b5aa007 0x2fd28cec237055d)) (q (w 0x1c0c6374bf58182 0x355e1868d5698df 0x467e05e80bf0d51 0x46860ec81d7103d) (w 0x468e44f8e3b1125 0x16da841c6f92105 0x73c41551a5918e 0x25723aac75510de)))) (q (q (q (w 0x27cc1c351a78cfa 0x27ce3d2879907be 0x2c0a4d6d1a71359 0x1cb400187070e06) (w 0x46a60de884ea34f 0xad415b826122e5 0x10443318c1ea2e7 0x46ae831870e983f)) (q (w 0x144a8d6c27d0739 0x13128d7c40307fe 0x3dc1be44c582c6 0x84c10b8c9b066a) (w 0x12b28d8c223043e 0x41426451b39992 0x23fc2c88d2c8993 0x34b6831894d10e6))) (q (q (w 0x224c439915711fd 0x2fee5fd9036a36b 0x3c82405c80b166d 0xeac59b5037866e) (w 0x20065a38800a36f 0x14ec4d089470839 0x14f48d751b98a7a 0x46f677a8656a377)) (q (w 0x2f228dfc1cd103d 0x14bc42751c181f2 0x7240e98820a387 0x46fe8df8840a38b) (w 0x471e41c81d310b9 0x3ae28bcc22122f1 0x14528e4c213043e 0x8648bc4515885a)))))) (q (q (q (q (q (w 0x472e1508078a2f3 0x17a28e6c0950132 0x36bc7df51cf83ce 0x7b42f44daf8d72) (w 0x5840b287d0a3a3 0xfc41bd8ae8a3a7 0x250c20e437b87e6 0x4c6c551d59332)) (q (w 0x34a8ebc4050806 0x476609881370622 0x341a800d00112f1 0x47148df4d07874e) (w 0x2afc57883dca37f 0x21240e4886c95e3 0x477658388dca3b7 0x477e80886771361))) (q (q (w 0x22ec8f0c67b1005 0x47960408820a3c7 0x479e4db867b12bd 0x200c45d8f411181) (w 0x47a606a810d0f0e 0x47ae0e081b71041 0x21fa8f6d01112ad 0x47c643991ef8cf6)) (q (w 0x1f1c8f9c1490abd 0xe9c69851f593aa 0x215447288989a63 0x2e147a448e5a1b2) (w 0x276e4ed894ea1b3 0x253c48c81d9105d 0x47e63e589f2a3ef 0x1bf48f6d1df23d9)))) (q (q (q (w 0x47f61e18fc4a3f7 0x47fe44b81b710ed 0x21bc42581b3111d 0x480e0de8840a403) (w 0xf8a6cbcd971239 0xd1c6c147c58f8a 0x481e0de8916a40b 0x2732544d1fb1511)) (q (w 0x3a9a4e6cf7301b2 0x2044154ea78c0e 0x48268fd872c9ee7 0x482e20884130b6d) (w 0x468442a81d31069 0x17dc24091a4a343 0x12a42f651a5982a 0x46968d2912ea41b))) (q (q (w 0x4692178c4cb05e1 0x2a268fd91ed1512 0x46964bd86771299 0x2d7240cc0b91031) (w 0x11ec7e14b5d9a1a 0x1bac30a86a29f87 0x1a941b382f0a41f 0xbc661286ef0d46)) (q (w 0x2d7e1b68b5f1c41 0x257c908c6771379 0x480e0db9202a427 0x3882631cc63113d) (w 0x12744bd52158596 0x19dc4bd5217929a 0x486e1b59166a433 0x7c46b18a691dc6))))) (q (q (q (q (w 0x7145e18c0ca43b 0x28de2548a369787 0x246444981c1105d 0x25347438872a43f) (w 0x6dc44c5221929e 0x2116422891f10f2 0x1c8a631d1f318c5 0x1a6c7c48a191ede)) (q (w 0x9047728ee3066a 0x3b7676e80ff1e5a 0x4c252bca570339 0x2a227b7c0c901e6) (w 0x12fc2dc5223904a 0x12fe60a85f70902 0x371a912c6771315 0x48a690492278b7e))) (q (q (w 0x1cd262dc41118b5 0x12fc897434b8696 0x48b654485cb2457 0x1f4c51c91f32349) (w 0x21a4185813521ae 0x375c22684af0a22 0x277c7d086a504be 0x10ac3328719087e)) (q (w 0x160460a85f714f6 0x3a9c2d9841d0b8e 0x488c91685b523f6 0x44bc54491ed2452) (w 0x285c7488fcc93bf 0x30542fb8edd0e32 0x42ec01e912f23f6 0x16cc753841d2452)))) (q (q (q (w 0x171c3db88450b6a 0x277c0d892230b7e 0x2a241bf91fb23da 0x46848c5891e8b67) (w 0xe948a88aee93bf 0x25c448f88791eae 0x20648234aef908a 0x286415745118a22)) (q (w 0x369418783d1053e 0x185c30a851909ce 0x146240cc5bf142e 0x318c48e4dd7a41e) (w 0x1e9c51c83df2442 0x40542e987df0fa6 0xe7c1e8829f1f86 0x12bc27385b91b4a))) (q (q (w 0x33341b182051bae 0x47ec2c08aef1032 0x144419b86b90dd6 0x16fc422837f150e) (w 0x1ae462d8b5d0b8e 0x346c15742058b7e 0xc1c43483cf1432 0x17e43528a17064e)) (q (w 0x47ec1028c6b0c5e 0x2a1c5c68d0d06fe 0x2a242d986b90dd6 0x12fc5ae4205a412) (w 0x12fe2df86b918b6 0x31ac40cc62f225d 0x1bac9048205097e 0x2a242d986b91a1a))))))) (q (q (q (q (q (q (w 0x12fe0da8014840b 0x47b22d9c2012419 0x16fc577ca892456 0x1c643534c63a412) (w 0x6c47be88e49baf 0x324a7e1d0d71dbb 0x47cc60a85f7095e 0x1f4c51c8a7b225e)) (q (w 0x47ec2c08dc71f86 0x1c6450b4c939512 0x324c90e8bb11b96 0xf2c2e385bf06fe) (w 0x46948fd8a890b6a 0x48241028c6323da 0x324e7ab8386942f 0x44bc2fb915d1dc9))) (q (q (w 0x285e1028a1723da 0x139c28985110a31 0x12043178615083a 0x423439c8e0d0bf2) (w 0x2e3417883671dc6 0x1ae45438d0d0dd6 0xdfc8fd8205142e 0x14ec3f842059512)) (q (w 0x1446838891885e3 0x44ba30ac9ff124d 0x26622acc5591c7e 0x175c57749ff8cee) (w 0x47b250bd209040a 0x27842eb84ed0ab2 0x2b245448a170b6a 0x47ec10292090a0a)))) (q (q (q (w 0x2bbe33b88808ab3 0xe1c16b8cdf0d4d 0x50471d87cd0e86 0x14f44a7898910f2) (w 0x127485b4cdf8d72 0x12762e885cf0a22 0x3d5c6498c290abd 0x1f4c51c87df0e86)) (q (w 0x147c90485c7093a 0x36941cf8cdf0a8a 0x156429e86b909da 0x16048fd8a89040a) (w 0x21a471c85f8893b 0x209428290470d46 0x106424e90910792 0x1ae42768da50b72))) (q (q (w 0x8142ac853d1512 0x1f3224ed1a523f6 0xf2c2ae89210fde 0x12bc19b8455073e) (w 0x2b4c4ca885714f2 0x26144ba89531592 0x47ec2c0849d18d6 0x15042a2853d1512)) (q (w 0x31aa24ec2050ab2 0x127450b85b51d4e 0x2a2410285590a82 0xe941c34205a3f6) (w 0xfbc3b089170f2a 0x354194884d2236 0x46bc54d853f0bca 0x16e43ee871d0b7e))))) (q (q (q (q (w 0x3c206840f0b76 0x52416b80130012 0x24d427d851d1122 0x16dc2df91ba893b) (w 0x103e206840f1f02 0x47a428c851f1785 0x100c0048917232a 0x2244009800f07fe)) (q (w 0x115449c84fb0a3a 0x14164988935127e 0x14143e98c5f1f85 0x193c49f8e3b1472) (w 0x1c7435c85b11272 0x52424e840f0e32 0x1aa4351851d1122 0x100449a893123ae))) (q (q (w 0xdfc10284050806 0x8168fd858109f6 0x480c42181c910c9 0x402c4af449da402) (w 0x14661a888528a0b 0x147643981b3109d 0x23d42a0c13f1d05 0x15664308885114a)) (q (w 0x16de4398c591125 0x173e172827110d1 0x22f2cc971a05 0x157471d804f00fe) (w 0x127c2e987d31472 0x171c8e0400188aa 0xe6c2e7839880ff 0x1fbe33d8f2a8b9f)))) (q (q (q (w 0x3b3a000c0810001 0x14fc2f64a17800e 0x2f0e11d90169593 0x30a621782430c45) (w 0x28340ab8215072d 0x22ea2f2cc970bca 0x3262fc15b02ae 0x11d454e4c97a082)) (q (w 0x13b45f344818902 0xa0487844ed89ce 0x340e85088fe99bf 0x7ac2f64205840a) (w 0x7344114da58952 0x1fb41f14e3990ca 0x1446288894e8fdb 0x3a9e44081d11315))) (q (q (w 0x1c1388c091df5 0x30a47838633215e 0xf0453c85e50486 0x488c53c8c6b1412) (w 0x318c8fd82050782 0x96443446339512 0x9fc159839705ca 0x29e4319905d0782)) (q (w 0x47ec10283c12446 0x222a102ca8918c6 0x3b8c87442599a76 0x19ec327893e8c67) (w 0x1c64544c4050802 0x100c498840f0d46 0x8168fd8205080a 0x10ca207d1eb1c71)))))) (q (q (q (q (q (w 0x10ce1028be709da 0x204a276cb4112b9 0x174a589cec71626 0x158451c87d30922) (w 0x41410a4be7892a 0x2bca604c3351b82 0x364419a833705ae 0x2d242194af38482)) (q (w 0x318e2a88cbc8867 0x222a65ec4052225 0x4392400c8511002 0xeac551485185c2) (w 0x251435e908a9a77 0x297652e85029b83 0x224c427911111fd 0x348a71cc95f10e6))) (q (q (w 0x177c3774ec7947a 0xdb41b38bbe9d9f 0x253425b85b69df7 0x3d622dbc94b12be) (w 0x40c2783c19d13aa 0x44cc41c4f59a046 0x402e13f91bc9f87 0x379280bc5bf0bd9)) (q (w 0x166c64f4de58df6 0x40c61898372a047 0x1bba820cfe307c1 0x17f2733c3571cce) (w 0x389c1578dd904ea 0xbc218505d8592 0xd845e1854d1b22 0x4142604beb97d6)))) (q (q (q (w 0x41c61408aba8983 0x1322845c2a9032d 0x57c77c44c98b86 0x42be1308fe89df3) (w 0x435e001800b0221 0x138627080a10f55 0x35c08f80a10339 0x26e433b895a8143)) (q (w 0x6260c4809481af 0x1eae2f481870261 0x27b60b2870513d9 0x662874c54f0b65) (w 0x44463388485054e 0x444e03581510321 0x17ba899ce2b012d 0x462e0fe91518972))) (q (q (w 0x12043f9856908c1 0x330c83c899d153a 0xa7c84047f38cca 0x2472840c6651fae) (w 0x36cc088519599fe 0x1ab45308b5aa343 0x1c143b84a619e06 0x3754598800c8ee3)) (q (w 0x90431151bb84fa 0xe561ca81aea37b 0x22c28e0c6ad16b5 0xcc28f4c1090206) (w 0x5ac2e451eb86aa 0x3fe480551fb82c2 0x16f42e0872b1c0a 0x2fde1228bf69ff3))))) (q (q (q (q (w 0x296c1928de30a05 0x171481d4de38e7a 0x18844c3500b929e 0x298a4c3c41f084a) (w 0x480616c903b827a 0x1c92901c4b70ac5 0x1b1c3779209861e 0x3f64377520d8e56)) (q (w 0x369a907c72b0d8e 0x1f1c2b1480b9016 0x4c84e8930a443 0x4ca84ec009001e) (w 0x377c6625223a056 0x369c62e8d22a453 0x48b616c890ea457 0x165629687ad0b29))) (q (q (w 0x1eb609f9221116d 0x10c2917c3690de5 0x1d748ee5231800a 0x1bd637a90208ebb) (w 0x369a58fc2d9163d 0x3f3a729ce5318ba 0x4c20f5c1eb1b4a 0x7842f44da581a6)) (q (w 0x46bc4994fcf8b62 0x4ec61a8696a043 0x40f45ff469785ae 0x3c0098014986b) (w 0x48ce6f88bbea3bb 0x1312794c59f1e51 0x240a262c41d0b3e 0x32ba879d0f31e0e)))) (q (q (q (w 0x372a91ac005020e 0x294a91bc64f08e6 0x1bba91cc0d9037a 0x48f6363923b9bbe) (w 0x27320f5c5c103d5 0x389c21849cd837a 0x2cec731523f8c42 0x490411d89c4a483)) (q (w 0x9fc3f6524192b2 0x5243cf88ff2487 0x3ac7b28a571496 0x44bc12088e320d2) (w 0x32ba922c23323da 0x90455b8ba32462 0x252c06a80eb11c6 0x2ffc21d861ca463))) (q (q (w 0x492630d89f6a48f 0x385c79a83b31989 0x41148334e178e56 0x21cc62f80cf0326) (w 0x6f40db8e2b109e 0x385c48c9245243e 0x49243108ab70486 0x16f44a6895304fe)) (q (w 0x17642e088931296 0x395492385f70bc2 0x44bc8f685bf1262 0x41cc16c8af89c2f) (w 0x188455b823311c6 0x41cc4714af992b6 0xbc3de8caf0fee 0x10ec2188503000a)))))))))) (q (q (q (q (q (q (q (w 0x48c457c841f0c36 0x256c25b8e1711fe 0x395492385f10bee 0x252c2de894d1262) (w 0x47b42df85c11126 0x487448c443ba25e 0x31441c4884f074e 0x1ff443987670e86)) (q (w 0x257c27686931866 0x310c1368149096e 0x194c2f888ff12b6 0x11cc91b8a9d18fa) (w 0x2e8c41784ad08fa 0x10ec920823b1c56 0x24c439591ed225e 0x252c2de894d12a6))) (q (q (w 0x10ee2df85c11126 0x3d9230dc2751e61 0x8cc12088e320d2 0x9047b288e295f3) (w 0x34d42f74e178466 0x1cc04d803d025a 0x4b610083f28137 0x30542d487191289)) (q (w 0x17dc2df85bd0e56 0x41168348918982b 0x32623c52f188d 0x27dc597909b0476) (w 0x16f42fb80ad1ff2 0xf041cb4ff984fe 0x29844af89cf05ae 0x3c0c3e18791068e)))) (q (q (q (w 0x2aec471523181b6 0x1d9c61688732462 0x48c606d8f030f86 0x490648c81b72489) (w 0x2cbc79a90670762 0x21ca833d12f0476 0x52c62f8be32482 0x27dc12190670736)) (q (w 0x256c918884f1506 0x254c395827f1ff2 0x224c4a585bd129a 0x47b42df895d0b82) (w 0x6c47cf4c5fa25e 0x1f2c0ce8cff23e6 0x12dc0a487410f82 0x2c6658c838aa0cf))) (q (q (w 0x1e3c3cc9231864a 0x25340a482d920ce 0x16fc4a580eb0b7a 0x2b2920c5c11126) (w 0x7fc00583f3055a 0xd1c16b884f1f4e 0x385c1928919066e 0x25742de872b15f2)) (q (w 0x224c2df894b01d6 0x2be611985f70b82 0x3e7e27f8f9f23e5 0x2c1c5826d0159) (w 0x12bc3548d8b05ae 0x1e540ce81b11f3e 0x1e2c3a087c10f96 0x17dc7ca8af90f1e))))) (q (q (q (q (w 0x238c075924112b6 0x10ec2df894b0e56 0x23fc0a4912f23da 0x25342e0889318be) (w 0x378479a4af98b7a 0x1c8465d8fdf0c8e 0x158c2c084510e4a 0x186a7cfc14923e6)) (q (w 0x213c55d835f06aa 0x3e7c3e48a5b188e 0x1aac27682d71e22 0x419c3fd86930d32) (w 0x224c4ae89530e56 0x12dc2f882410b82 0x16fc4a585f712b6 0x21a230dc5bd129a))) (q (q (w 0xc1c005835f1bd6 0x364419a8caf109e 0x17dc30d80d501b6 0x23fc57c82411f2a) (w 0x10ec8f6912f18be 0x224c2df894b12a6 0x1db4137443b8b82 0x164234826f88b2)) (q (w 0xe1c8f985630516 0x1fec3a187cb0716 0x186e0a486990ffa 0x3c943b6c275056d) (w 0x238a57cc5fd1e22 0x186c16b8af905b2 0x224c2f885fd0c76 0x2be64a5895b096e)))) (q (q (q (w 0x177491b920d15b1 0x3cc447192410bb2 0xbc14b8aff195e 0xadc15a8003000a) (w 0x2be472086231bb2 0x25344a985c10e56 0x256c47f85bd0876 0x19141fb4af98b7e)) (q (w 0x14426e843508d2 0x47cc2b1838b20e6 0x1e543fb8dbf0a06 0x1e3c3c587c10f96) (w 0x238c07582d9064a 0x254457c82330482 0x170444988ff0292 0x16fc4a5895b096e))) (q (q (w 0x18da1fbc5bd129a 0x191637786ed0a9a 0xfde4ac83f71389 0xf2439c8d1b07e1) (w 0x44ba57cc72b0d72 0x317e8f68aff8bee 0xa9c14c865123d9 0x346e1638c5f07e2)) (q (w 0x257c1d5859117c1 0x36bc439876105ae 0x177c0fc8bef14c6 0x238c68d81b10bb6) (w 0x252c395835d06de 0x23fc0a4843b0b7e 0x16f44a685c11126 0x257a2efc3f7066e)))))) (q (q (q (q (q (w 0x32fc1cf8d1b9f7e 0xd8c4274daf87be 0x39065f78b9711c6 0xe944af85b110e5) (w 0x1e7c1ef8cbf1b5e 0x390619b8e411392 0x47b47cfc2752011 0x2464720921f2013)) (q (w 0x10ec2df894b0bbe 0x170444988ff0292 0x177e1fb85bd129a 0x3cd2720c1bd1c81) (w 0x390448c836d06ce 0x252c2ef8f83109e 0x23fc0a4843b0b7e 0x16f44a685c11126))) (q (q (w 0x7e48b345df87ee 0x419e76882b49c83 0xf52096c2d30259 0x39047798e7f1e7a) (w 0x177c1fb843b1e6a 0x433c3af8d2c9c83 0xf0c2fb895f0a3a 0x151c1f78945078a)) (q (w 0x1af47d68ecf0c8a 0x252c2de872b044e 0x10ec2e088930b7e 0x2be2322c5df07ee) (w 0x3d723afc6b91d9e 0xe045f04af983f2 0x5243ca91b505ae 0x21cc2c8889311fe)))) (q (q (q (w 0x14743b090ce8703 0x257c57c8e390702 0x45c3228e410ebe 0x16fc4a5894d0e56) (w 0x16f421d85c11126 0x3cd21c0c5df07ee 0x1af41f98b5f053e 0x3e6c2a881ff1d0a)) (q (w 0x14741c0884e8a3b 0xe062ef83f70876 0x257c2fb83a72355 0x1bb479e8cb70d56) (w 0x238a28ec9310de2 0x251419f86171d96 0x1bbc2eb85471b5e 0x14743188f350d7a))) (q (q (w 0x272440b879f138a 0x1cac0de8b970ec2 0x10ec2df894b12b2 0x170444988ff0292) (w 0x177c1fb85bd129a 0x271228ec3811232 0x154435e8f3519f6 0x256428e884f1f36)) (q (w 0x14762ef83f70876 0x4102322c9c512b1 0x2e5c47189c90f3e 0x418a3afc1bd139a) (w 0x401a57cc659154e 0x34b613691ed0e56 0x21cc23981f30329 0x164463e82990536))))) (q (q (q (q (w 0x19648318af90b02 0x1e4c40a870f0e22 0x1d7c4278d2d0712 0x1aec4af841d074e) (w 0x254c49886ab0d72 0x23fc0a485bf1296 0x16f44a685c11126 0x14741c0891907ee)) (q (w 0x65621d86450c5e 0x1d7c1cf83a71a35 0x1bbc7cd85d7109e 0x16fc4a58645032a) (w 0x224c47f81490876 0xfdc2de894d0b82 0x6561c089190bbe 0x213c1d3875f1389))) (q (q (w 0x1bc479e855112be 0x177c1c08919032a 0x256447f814907ee 0x16fc4a585bd129a) (w 0x65621d85c11126 0x3cd21c0c1bd172d 0xfc41b68367058e 0x21cc0fc83b507de)) (q (w 0x252c2de894d185a 0x10ec2e088930b7e 0x318c42743f7832a 0x213a28ec43b07ee) (w 0x147c2a88cff01b6 0x17c41198cd48bbf 0x187a3afc61d0c42 0x3d9434982330be2)))) (q (q (q (w 0x1f0c3de87910fee 0x3ac3af841f0a06 0xd8c37588e30d56 0xcdc2e088930aa2) (w 0x16fc4a5895b096e 0x47b23afc5bd129a 0x104c79a86d120f2 0xc4c4988bff20be)) (q (w 0x140c70b90c895f3 0x1ff43fd87910f82 0x1aac57c85f10d26 0x2be64a5895b066e) (w 0x24643b8813b0701 0x1a6428e8bff85ae 0x17c42fe87670fee 0x177c65b87c30f7a))) (q (q (w 0x213c06d8af90dd6 0x24c44ad84b70ebe 0x16fc4a585bd129a 0x65421d85c11126) (w 0x2f648f6451d8c8a 0x19142fb91ec8ebf 0x318e7fc91ec95f3 0x191428e819512a6)) (q (w 0x12dc62285de8a3b 0x31143af895a988b 0x153465b86ab0be2 0x191428e86f10dda) (w 0x252c2de894d1262 0x10ec2e088930b7e 0x191631889c48a3b 0x16f439585470dc5))))))) (q (q (q (q (w 0x2c5405646e38b7e 0x16f4395827f0986 0x2be43718a87032a 0x130e8f6843b0a3a) (w 0x1bbc2eb8d1116a9 0x191479a46e38e56 0x24c483c86e30d8e 0x9fc328464592a6)) (q (w 0x1d7e0ca91ed0e56 0x47b4395827f08ed 0x2c547fe4af9832a 0x2be45b1867108c2) (w 0x47b4322872b0ebe 0x10ec0ca851d0b7a 0xfdc5ff464592b2 0x1f0c06d87671cfa))) (q (q (w 0x3e6c28f85df109e 0x10ec2e088930dde 0x256c2de894d032a 0x47b42df894b0986) (w 0x3f5a1fbc6450be2 0x1b4479a8c971c8e 0x16dc13f8bb7055e 0x1aac34987fb0f96)) (q (w 0x254c2e0872b07ee 0x252c4ad84b7032a 0x47b42de894d0b7e 0x185c21d86310be2) (w 0x191428e84c30bf6 0x1b1c6618f3487ef 0x18c41fb86e30fe2 0x47b432285fb0c5e)))) (q (q (q (w 0x10ec4a989310986 0x377a1fbc51d032a 0x6dc439443b84fe 0x11440db87ac8987) (w 0xecc56b88731232 0x2aec471814b077a 0x44bc7fc895b096e 0x1cac21d8f3504f2)) (q (w 0x252c2de894d12a6 0x6542e088930b7e 0x47b428e83f704d2 0x16c40fc8a42832b) (w 0x2ecc3ee43f78e56 0x10ee004800f127e 0x1cac18b83090d4d 0x1cac13a90768a3b))) (q (q (w 0x177e1ac8ef08b6f 0x1cac2ef917507d9 0x8bc1d886459dd6 0x2be60fc8d668ebf) (w 0xb84562cf111589 0x355c5624b6386a6 0xd4c3958f610bb6 0x2c4c767896c9767)) (q (w 0xc24186890107de 0x21d41a982d705ba 0x2ecc4b78ac515f2 0x17241a98b6312d6) (w 0x562c55b0336 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,145656971797817566969107077688709546737681),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1324114368224616471),(18,1282437145588709876344517400990511179273355296),(19,900812294585450633),(21,9187577560622870315190),(31,7822338328240803946633),(36,2535548817783202240660741470543901),(43,277328793864097631546246447120),(50,1053953925718565030),(56,58337054090517623562469515),(63,118208171548817),(67,23576488605835282576654342),(73,53198934889711963091337350),(77,310374907388498903651626427580284216221841),(79,106115489833105),(80,708186330525489717430808944659),(86,8670987650769452613770),(104,4503239689706928515274841466798220),(107,1982578),(141,58654213782778251633642296189116481565),(150,1013416031379857553),(165,73148240181321486027882666),(166,1825580289944514897476308764278790),(183,878304192523108507),(185,981886983952629915),(186,1126021967399051459),(195,121508115734677),(196,66800826099905187521110152),(198,66801121396443998319747208),(202,15101321294),(245,76472970819351583290286225),(258,133605495619799),(260,80273610948643),(263,282280554095039643588122443794),(264,29922832695026112912244742),(265,873790146729820294),(266,873792345753075846),(267,873796743799586950),(268,124804368777350),(270,277331515939561726010775109666),(271,873791246241448070),(272,873793445264703622),(273,873797843311214726),(280,107214464712872),(282,1324114368224616454),(284,11342585991),(291,1035927981128999046),(300,819742003264348214),(307,7674678797362602967185),(311,32039412254177978139107338),(322,1053944578930204810),(328,212523165492200682788326650029407069528578917757329434),(334,1067478468093370536),(344,1049465722005487786),(350,123616834470152191827386402),(352,37783396492999085485949016),(360,477899263356943538126392066081),(365,36272091640008663909163026),(376,76472970819354333613318338),(377,1089973376620331187),(378,1089971177462849682),(379,1089973376486105234),(380,1089973376620322962),(382,75263934179643328942039193),(413,123617129618052973334986786),(421,960678044181140015910979174434),(423,11806461178465904492561),(443,1116998273120780440),(445,5111781296717240300404234865836184),(448,10551929459065653248025),(458,999901932754821270),(468,6369414459848823588067810228781066),(491,9298023808193999020188),(506,80273610948675),(507,9335065933821691404445),(509,2028466291749516073564784185065478),(510,9261233907786281304210),(516,14942313105852063088706),(519,711654512695713825),(525,9335147001915733975254),(532,194620672491619),(536,117661167575174),(537,4665518777508067034019119249293506),(541,7018293137742753272594700620652575),(543,127008761258150),(551,65289669010057027776749704),(553,9335151508261589967020),(556,12175328513094859710474),(560,119860459298954),(561,5071174398127919812001342900322442),(568,279803768724115271212572344337),(571,1126029114627170474),(576,129207449002171),(578,16913375373),(581,12986944727638216368160),(589,12987052816778052313120),(590,864778000343957537),(592,1008885488952279121),(600,14942159955973048975366),(604,8412728726838417309849),(606,12470512453668838203410),(607,44131105699797611298676765),(608,8191327264458348617875),(609,702604427185627167),(610,42041906533666638775903650940334629011),(611,1089970077414260850),(612,8486488680434569994374),(615,1089990970954121427),(616,981902380739747986),(617,1089992620221554834),(618,1089990970819895442),(619,1089990970954113170),(621,921139219441970303187357696050),(623,6715331001493094449206),(624,16617236399593237087901235419493253126),(625,57128423450335020332531856),(628,1126033512673747122),(630,1135043461780512846),(631,623997044361362731071933178036),(632,455616342022563348727372857480),(638,1026926829993599111),(642,1134992873239355453),(643,119861331779735),(646,14564253847),(648,1008911880116879393),(650,67103352950441143818174599),(652,8043465029807218630713),(654,1094497319091937461),(667,9187505488733838868674),(672,10551947467966604615705),(677,9187505488733100589209),(683,614086269754220188250242482320),(684,708176662587380121594640662619),(693,9335174031210683621558),(714,168796671290074395025922142542957067337753),(716,8929282601297611768013),(719,9335079443522806939842),(720,8412710713539151020189),(721,1117027414004408500),(725,564568668182813981154997411985),(729,8302034751047320739985),(731,1058470172212830381),(743,75566829870458227945439386),(751,106115490046121),(754,75566829717335840614752390),(755,1013431976446304413),(762,999917329071677587),(764,15705358563),(765,16242229475),(766,16242262243),(769,68917073752772812697968785),(778,864776897878794299),(781,2332739577330310856690096788619295),(787,2535600816102142132265419658395682),(788,309517654212968340240143351840),(789,13282160193960348811304),(790,13282196222757367775272),(793,76473745663674068514472104),(795,128108541313192),(796,136355079848104),(802,68916999835188832144654519),(810,68915929924028158407221394),(814,2535581007851665260734022372622370),(815,106115221422141),(816,14905473674646081077292),(819,9224430495480707129514),(820,1139533315029967005),(821,1135037413930041489),(822,999905230819926155),(823,130307833036972),(824,138554371571884),(828,128658297274458),(831,93696068076206599713513494),(834,36574175444400737622622240),(835,41210571096637259610190926189960413270),(843,54105149440898290397438034),(846,9187573052623585460403),(847,136354341593271),(848,8227950487142316875806),(857,9187491965288492294297),(858,2515308503280075497729613917339700),(859,10884029392041627942946),(863,9335147005214604058805),(870,75567014414489848808702132),(871,1117027414004367540),(872,1135041812513849524),(873,1135043461982617780),(881,5132066197616582729787002551025848),(884,837768498281513018),(890,76473745663672971553325268),(919,14351864145614343323654),(920,13651153631026661179442),(921,14499438098204019736582),(922,14315123789751604543522),(923,15089733908562725388294),(924,1139544861915488429),(925,8191075032089131950227),(926,3449143),(927,3481969),(928,3514655),(929,3547451),(930,13688047119174080364604),(931,76171551124784806201032882),(932,3547409),(934,4612122915974116999197),(935,3318037),(936,3514649),(937,3547417),(938,864776900026572833),(940,3416349),(941,3514653),(942,1116998272919207993),(943,8228117154419229253813),(946,1121530462063755417),(947,3547423),(948,3187043),(949,73751411801025943633633433),(950,15772000422),(951,76169447916704787734986908),(952,129205167079578),(953,12550717579),(954,710652844971044110869247524896),(955,1765467131706925062),(957,262473513392650549699564290058),(959,130307833077937),(961,12618009843415447429145),(962,8523422688884410474673),(963,711649014735487006),(964,2892087),(966,29319845686869884500394006),(968,3547447),(969,3383611),(970,3416379),(973,14020088512500852293692),(974,1035908187906162790),(979,3547457),(980,986376289995923603),(981,4564091871487704361947860422541448),(982,225331384312115152915699851293),(983,76171551124784806201295058),(984,15052993570294320398402),(985,9224218816399394660499),(986,3187019),(987,1008911880251637793),(989,3383639),(991,284755528881373903497283764246),(992,3514711),(994,1562784808583954464),(995,2842911),(997,3514715),(999,127558852821175),(1000,80273610948720),(1005,37782916796576829731733536),(1006,702641815480746012),(1008,1116972981198831736),(1010,8276139231400080858977336694308914),(1012,2271889873848535090615370251567138),(1014,1441245343609454624),(1015,1053941280395296847),(1016,9335079445721964413122),(1017,76473782552662467482706093),(1018,8191075032089131925651),(1019,3416435),(1020,3449203),(1024,963870386419859479),(1025,1053922586415644778),(1027,1121502422705299616),(1028,36574286124867380446691360),(1029,287236849089221411937397956634),(1030,309521584070549424160954171448),(1032,26296350451642499535708185),(1033,11585118278274758623261),(1035,3416445),(1036,16712016073),(1038,3383667),(1042,16980533470),(1058,1008911880251736097),(1064,73449032767664997121982584),(1076,1026919683100868776),(1092,86441553801713006451875865),(1109,819735405792378934),(1111,837749804301860922),(1112,864771402066083904),(1113,11806208973589243494429),(1114,4464634531228745654297),(1115,86441553801710807428620317),(1117,80273610948686),(1118,846818694760842776950768074774),(1120,981864992377716826),(1122,1008886590141939808),(1123,1126033512673812693),(1124,999887088878067851),(1126,1022417731398590602),(1128,106114483200145),(1130,134706416558269),(1132,1135006073687965820),(1138,1008893188151312417),(1142,819754099772031030),(1157,15436562490),(1169,15436611648),(1186,75566866831521262576779476),(1188,1134987379708313724),(1202,8486466127797655748697),(1219,70125962426643834552836167),(1222,846824135148410040490903928854),(1230,9335110969817562456218),(1237,8929260079443331440723),(1238,16644882552),(1239,16913318012),(1250,1884273),(1251,1026942225639678146),(1252,3383583),(1253,2629919),(1254,2398346975798534291481),(1255,11437373169657520209951),(1256,19647258394216945615585302),(1257,1117015863091658841),(1258,10551947470165694996502),(1259,1292568830941724704),(1260,3449209),(1261,1008911880251097121),(1262,8264979067335235330075),(1263,1008911879848984609),(1264,8412692696941886718105),(1265,29319698112917294823981078),(1266,36574286124865180886564896),(1267,12654903332112488210463),(1268,2892063),(1269,4464580488031405129753),(1270,1058448728715944075),(1271,33853022344527157685223464),(1272,137454793089219),(1273,1059731987518848873676346228762),(1274,9150625517433353994438),(1275,15772115110),(1276,101167351931015),(1277,981870488190722141),(1278,86441553801713007995387935),(1279,1876047),(1280,792347517355601883927392223264),(1281,828762947153240211),(1282,999887088878035079),(1283,12987016787981636935697),(1284,1917158),(1285,918845935957803149),(1286,8965991420966902775942),(1287,123705729663121),(1288,11437526296992653131814),(1289,11806479192865622130736),(1290,109962371203209),(1291,1026927379749372072),(1292,1139548161054187691),(1293,2629947),(1294,1445688469694595114),(1295,309514328670813196232205615135),(1296,123708011438230),(1297,8154325639884241059904),(1298,1121523864993988761),(1299,9335178538109382574258),(1300,1013424278857834649),(1301,309521584070576447957808676896),(1302,999917325514956953),(1303,7969714099905478328377),(1304,3514721),(1305,299610809352780439751368302624),(1306,1445708812874547232),(1307,8302034751047320412305),(1308,3383643),(1309,29319845736440270149992480),(1310,2842939),(1311,2580767),(1312,37783211917454912755327005),(1313,9335178522163108225184),(1314,127005875372202),(1315,1094495120404390089),(1316,29319845722916825407553568),(1317,3383607),(1318,309521584070535900715876286496),(1319,1670871199909281824),(1320,2629943),(1321,19647073926779507122053142),(1322,2810167),(1323,16926990787607296603275286),(1324,139105000005852),(1325,3449175),(1326,1292580927314640918),(1327,26599578080260235488083990),(1328,309521584070549423609117614102),(1329,26296202859679909463449626),(1330,10588949044705714552854),(1331,11812577419),(1332,106114483224733),(1333,139101174341792),(1334,127005875388566),(1335,9150593984536427307062),(1336,2892119),(1337,999901932352168075),(1338,69823878671839741628178578),(1339,14315123807345938333762),(1340,139105000005820),(1341,1294366),(1342,12885827648),(1343,1572928),(1344,9224218816401475297453),(1345,129208119943351),(1346,1013412731167121555),(1347,1139547611231617208),(1348,137454792761423),(1349,9224241334399545000109),(1350,1126033512875180210),(1351,1004406083547447435),(1352,8264983612170240573536),(1353,56825306493165181198278796),(1354,842260551895662682),(1355,129205167063206),(1356,999901932284985483),(1357,122060220686486),(1358,129758144315579),(1359,118209782218911),(1360,2580791),(1361,18136064257745605194104854),(1362,1139547611231699122),(1363,1094504467595583658),(1364,16980361435),(1365,15503646896),(1366,3416411),(1367,2842967),(1368,12765664863547799822362),(1369,1139547611231748312),(1370,15704768542),(1371,127558852591799),(1372,1884355),(1373,15503646890),(1374,15436333086),(1375,1134992872366907451),(1376,8929061886975671803965),(1377,15503745190),(1378,552185942173896455961461833759),(1379,116560246309013),(1380,8302034750498034417817),(1381,12550799499),(1382,123705729695889),(1383,11806461178467179749408),(1384,12953510057),(1385,16711983288),(1386,1135030266030686301),(1387,1126029113016426669),(1388,138554371612844),(1389,1359921),(1390,3039553),(1391,1116998273120780461),(1392,37783211921949165929889821),(1393,2332704912893443004169322554933270),(1394,3039543),(1395,1126003273486385203),(1396,9298010295746184970396),(1397,1126002723596443802),(1398,12550774929),(1399,10469629980),(1400,623968930305139101836910133274),(1401,571983612040409045366091284506),(1402,66801195268999683409158331),(1403,2028404384168011861222355525255174),(1405,455612715245090992391564951686),(1406,8265127720761850642528),(1407,16309379299),(1408,11812282503),(1409,128655344058506),(1410,126456052400279),(1411,1116998270905163831),(1412,37781330205425513064038426),(1413,75566055071195379099197599),(1414,11585073224686030372890),(1415,999917325447807123),(1416,999899733261762707),(1417,37783396492986988307562525),(1418,1126029114626760843),(1419,96722330575259264627376160),(1420,1414162721943117850),(1421,15772115120),(1422,1139548159443116093),(1423,34758831188952601950732314),(1424,7084261359569871495198),(1425,1116999922856960055),(1426,309519768837001462063827255318),(1427,1139548160517701813),(1428,15906218154),(1429,1941677),(1430,12684992682),(1431,1548461),(1432,1392809),(1433,262466865186225991416331452422),(1434,128655344058523),(1435,11585073225236054728730),(1436,1103514963975757970),(1437,11342758033),(1438,6510223377),(1439,1126021967331745946),(1440,1135040155125456974),(1441,9335178535359059861691),(1442,14020088508102268911676),(1443,711652309847171095),(1444,8412728729038447247554),(1445,7084252354570109820987),(1446,8412710712439907877058),(1447,11812429963),(1448,864790646137094288),(1449,8412728726839155589314),(1450,9187505493132019597506),(1451,564567761451555793583522513031),(1452,623997044361362754163825082568),(1453,13872496542762007986201),(1454,1121530463070650568),(1455,1121515067424448672),(1456,15771943051),(1458,106115020226720),(1459,1855551773201891388),(1460,564568668182809485801707192465),(1461,74960522106096258303393944),(1462,9298280542513307254996),(1463,120407261962379),(1464,1094477526070509718),(1465,1013431976446238880),(1466,74961702850856956909060248),(1467,1094477526070542490),(1468,8228117154419229171866),(1469,106115221528736),(1470,1013431976714641568),(1471,76473782579687914410311897),(1472,8043744272225300602907),(1473,1013431972620615825),(1474,477896845173195353846318374943),(1475,12987016787981636993041),(1476,1040432681274515591),(1477,1139544861244612796),(1478,136905573990569),(1479,999917328870744214),(1480,1400655221998616608),(1481,3579078226246335963158),(1482,9224371956382669840538),(1483,10551929440923711389721),(1484,1094498968359362743),(1485,828762948898070675),(1486,27808651491856696322809878),(1487,8302034753246612430993),(1488,2028466290842674116885172300431366),(1489,127007620407462),(1490,1292566082363932698),(1491,262474119589653374185372729350),(1492,9187491980683735875734),(1493,309514329630138468605683433504),(1494,7674741838960152158348),(1495,29319698144468883111936022),(1496,869298094524833945),(1498,1013431975707648145),(1499,1126034609567867050),(1500,26599578080272879938953242),(1501,10551803340134145040406),(1502,711654513233231905),(1503,1026919682899542184),(1504,12765709902292852490266),(1505,136904701427881),(1506,29319845736440270149648410),(1507,999917325514956935),(1508,999886538719543441),(1509,1099011914909311159),(1510,716157013416132753),(1511,1544765462205054998),(1512,16926990841650492131721238),(1513,7453250304037310570635),(1514,1139516820946149533),(1515,869297544769020057),(1516,8966176093294126874824),(1517,16309379294),(1518,1589788262728417302),(1519,999917878962176135),(1520,8458383848191200402402953375744026),(1521,1013416031648391321),(1522,1544764912113598486),(1523,3579082731498452025370),(1524,109413756493959),(1525,9187519003930700210345),(1526,1562802403186180128),(1527,10551929453568162258970),(1528,12282306710),(1529,10588976081698453446681),(1530,116010826260627),(1531,1040455771018903687),(1532,1121523315976634537),(1533,8929264587446643253417),(1534,9224493566767821938869),(1536,1139547611231781084),(1537,999905230819893398),(1538,16617195862012035674647215643683971082),(1539,76171514204267911373545639),(1540,64986920965243517267132554),(1541,9224493566766748197045),(1542,12765561280205473407007),(1543,309519770017737215563648335942),(1544,29319845722928921377816598),(1545,36574286156395326617550880),(1546,626471110792954177688757313730),(1547,999899733328912537),(1548,106114683740217),(1549,8043492068451037167649),(1550,9224241334399142174874),(1551,626471413319575002573314826434),(1552,837756402579128347),(1553,101167352135815),(1554,1121530462130938039),(1555,118209782210714),(1556,127008761372807),(1557,981886983818403975),(1558,10551947485558790660121),(1559,75264635322574957228515506),(1560,64986920911189875035816070),(1561,4612208486017445355549),(1562,1044962122311319752),(1563,1292583676697788442),(1564,940939013525403965817992208413),(1565,1292568831210225696),(1566,284744042757759830836367278102),(1567,9298285042264241316042),(1568,284755528844466903999347687453),(1569,5132063721132041249219137427275970),(1571,12618117929806504124441),(1572,6957492967278382196123699555794976),(1573,16779059359),(1574,999899733328912519),(1575,7626953570371634206016490371997718),(1576,10551929440373620023313),(1577,123709487833241),(1578,269902967976462551764787347462),(1579,114857140314784724117061689),(1580,12765709898993713274909),(1581,1008927827197239452),(1582,3039579),(1583,1990883),(1584,29319808829428677921341469),(1585,8966158076696191557819),(1586,12986944727638820380743),(1587,37783175050993312446734415),(1588,16778977439),(1589,9335079443521531822237),(1590,118208238706841),(1591,129207784661131),(1592,11806461196059701379097),(1593,73148203422957272563351750),(1594,1558361479949549659),(1595,15772401851),(1596,9187573052624927908041),(1597,623996742166823858302160109778),(1599,1585320401054588960),(1600,1053967119455486124),(1601,15772377247),(1602,16779010263),(1603,15772377303),(1604,8412584596254762442891),(1605,15772401883),(1606,37783211944481459865616416),(1607,37783211944482009621430304),(1608,1139516821147566234),(1609,94906506713487256108621874),(1610,75566792792319196128297106),(1612,619043167846122103570580537546),(1613,7158165463545855164550),(1614,8302034753247283683488),(1615,8929224050653896777929),(1616,73148535482366097423524041),(1617,1666466566462398514),(1618,1094477526137757862),(1619,534854176828936409132123234440),(1620,999886538988011665),(1621,120407261962394),(1622,120407261962397),(1623,8929061901822569136274),(1624,8929264565456209174663),(1625,999887088878035091),(1626,1441253589946597408),(1627,8560329705974532849858),(1628,1121502421899804825),(1629,1139539913106604205),(1630,137455330025667),(1631,11806479192865622130720),(1632,11806479192865622065184),(1633,1139539913106481325),(1634,75566792796825545340256426),(1635,3579060207452397232153),(1636,1135044011537080521),(1637,842273746773524627),(1638,1121529912375042229),(1639,1135041812513849533),(1640,1139539913106366621),(1641,16980467934),(1643,936828446482432033),(1644,9335178535360200933549),(1645,86441553675610017862246425),(1646,9224466514930870706330),(1647,8670992149968684671127),(1648,1121529911972421813),(1649,6494033124652764766344),(1650,86868935434257),(1651,1876182),(1652,127004733939783),(1653,9224493566767822184658),(1654,1094477525197996179),(1655,1121530463137759433),(1656,12987052816778589241376),(1657,9335169527061300076717),(1658,1044962120431968425),(1659,1544798451580682290),(1660,1121523865060974745),(1661,1121523315305160857),(1662,5132063722038993895348396363292844),(1663,12618090910408166268950),(1664,12618090910408166268998),(1665,1523770),(1666,8191178615430451511443),(1667,309512818472836928721450778650),(1668,1139547609419415733),(1669,9335178538107838890165),(1670,16711983320),(1671,626472923923402159352547131552),(1673,9335178534809304006837),(1674,2332704912893443004169322554933273),(1675,34758831188952051053969430),(1676,1121523315305357481),(1678,623997044361322215168565248160),(1679,1135041812513890484),(1680,136355079987377),(1681,12765561280206010277917),(1682,74962366992199753001443526),(1683,116009685147786),(1684,9297978754048064987190),(1685,12953370769),(1687,1414227044044595226),(1688,37783396411922745173434393),(1689,123615100291544634567647238),(1690,8412728729037172129949),(1691,11806208973589042167833),(1692,1126002723327918234),(1693,309502843506551433487194472470),(1694,869291496448458905),(1695,12214460470),(1696,1490998),(1697,29319808829438021958082586),(1698,100065222246431),(1699,9224218816400468467851),(1700,128108608643248),(1701,129205234262170),(1702,129205234262043),(1703,1094503917571219669),(1704,999886538786676883),(1705,981904030141407378),(1706,126456052400262),(1707,1139548159443640499),(1708,127558852821161),(1709,9224466514930870689962),(1710,113643491624268673533354039),(1711,106114214731921),(1712,1139516820744831129),(1713,106115020071065),(1714,1099011912359174291),(1715,869295345544462493),(1716,8117414157133615882380),(1717,1139548159443607725),(1718,1049465169229701254),(1719,1121529913046163637),(1720,869295894964723857),(1721,127005405561001),(1722,1126003273486385299),(1723,544755278406032920444406988938),(1724,869296444452053046),(1725,1392679),(1726,711654512695975969),(1727,626466576841461225469494444186),(1728,13651113095330338922551),(1729,571996609764109550677930729494),(1730,15906242733),(1731,67707778714526292569571424),(1732,873796744135131270),(1733,75566829861463123251609746),(1734,8486502191235264069766),(1735,9224462010781151740043),(1736,127005942538390),(1737,106662426919046),(1738,8191075032089131925643),(1739,8043645190835213647905),(1740,554664240915659590130463752288),(1741,999917325514956947),(1742,11806208973588706598929),(1743,8191322730618527391891),(1744,75564136312516954435280947),(1745,968361341193633816),(1746,4381525415372983356216728001593480),(1747,111829918476942290041921591),(1748,15369437304),(1749,11437499272096421175334),(1750,1445686270402904102),(1752,1008923974476701785),(1753,12282314887),(1754,963870386017198219),(1755,7158165463547197513866),(1756,86871083188303),(1757,837756402579406875),(1758,810742502202261534),(1759,12617969311018801094687),(1760,41543425789977706497502604660720369832),(1761,15436914801),(1762,15033311328),(1763,1835104),(1764,12987070831177165439005),(1765,9224435015574619898060),(1766,864790096045736000),(1767,100617260572807),(1768,999901932284960791),(1769,6936818044361583542419),(1770,137451504246938),(1771,76473782557167166487675058),(1772,1040455773099180166),(1773,1094503917638443174),(1774,37783212025546253091168285),(1775,1126002723596443818),(1776,12416532649),(1777,1042415336882693115867868577814),(1778,76473487157030168680571050),(1779,995415378779332754),(1780,65289410570967669760229511),(1781,102266192576650),(1782,9335178530411660140717),(1783,139103993348269),(1784,12416581801),(1785,1515689),(1786,105563720646720),(1787,1013431972620607638),(1788,123705729687702),(1789,9150589446846235230297),(1790,8265123232005697019962),(1791,118208171557011),(1792,67103315912809767085621382),(1793,8929061901821495361671),(1794,1058470171877269642),(1795,118208238706823),(1796,1135026963334570077),(1797,1116971880478941265),(1798,1139547611231781052),(1799,53199082463666751790989448),(1800,869297544769216672),(1801,76473782561643825798152363),(1802,15503540359),(1804,1126029114627145915),(1805,129205166858375),(1806,1135028616763613340),(1807,76170628670473784838586524),(1808,1121502421899878560),(1809,9335178535359999344812),(1810,995413179554291858),(1811,15503589511),(1812,9261310487122358526118),(1813,8412728724089973784721),(1814,11812397191),(1815,626473226450018471840713294012),(1816,12987016787981905813536),(1817,65289410570967669760229521),(1818,12685017261),(1819,1139547610761617589),(1821,12765628834750780792858),(1822,9335178535359059763357),(1823,1094503917571219657),(1825,15503999145),(1826,75567051303474946289451189),(1828,75264155684704996470218931),(1829,122601586933790),(1830,1121502422369714342),(1831,12953428138),(1832,9150404799260976144438),(1833,2464493701900816116815082977611822957934862365),(1834,136355079921832),(1835,9224371956378910826579),(1836,1117015867252736089),(1837,74960522106096258035064984),(1838,869295344739156113),(1839,106115154387104),(1840,118208238706838),(1841,14295900304),(1842,963853889651286094),(1843,1121515066753458342),(1844,37783212025555599678210098),(1845,8634085150470546735193),(1846,139101174431917),(1847,1116971880478793759),(1848,37389040611228483354066910387989774470),(1849,15772025005),(1850,7121294485151041167390),(1851,15772024971),(1852,5132068666241372136679530912972944),(1853,9187347845151808798750),(1854,34760233285634986286137366),(1855,1908905),(1856,7932973737444126048390),(1857,10551785325185745502233),(1858,1121520015226929305),(1859,12765583798204147130397),(1860,1121522216330772632),(1861,619034704110857561723146272919),(1862,7121262966551994310710),(1863,564568668182809485254904529056),(1864,65288783476248604570755208),(1865,69289822828910869351608530264234631194),(1866,1008925627905581208),(1867,128106460790951),(1868,1139516820879220912),(1869,1134986279256858705),(1870,702640713217220636),(1871,869298094457921712),(1872,68915893008023661917339816),(1873,68915560944106289157628051),(1874,119860794843274),(1875,1008892085954682913),(1876,71032620132100024831377546),(1877,137454725931226),(1878,8191178615430451536019),(1879,1121530459983372455),(1880,1094475325906346131),(1881,1121530459983372438),(1882,7084252339176946802713),(1883,138004951490731),(1884,1117019716348870822),(1885,106114684657824),(1886,792721506018967691),(1887,869295895300268189),(1888,7158165463546727645322),(1889,873798943695364234),(1890,58337459954917691727519774),(1891,11621863147636018077725),(1892,133056142033035),(1894,9298285042264240914602),(1895,9187577550726460014753),(1896,125357279051953),(1897,1116991675178483832),(1898,12765628834200420999194),(1899,9150675060328125235366),(1900,8043492070650799120522),(1901,8412584596256037666984),(1902,8265010643114659086369),(1903,1094478076094898346),(1904,76171477310752275358351477),(1905,124806650757288),(1906,1117019716348993704),(1907,8412557571359201657000),(1908,1026919682631073959),(1909,106115422945453),(1910,1135040155125457008),(1911,9150566931049000927325),(1914,619035913590084008211354206364),(1915,103367400738063698075312153),(1916,619038936494924349344346079389),(1917,9187505475537685840044),(1918,1062978719843836074),(1919,12282364039),(1920,76473708765686720051503284),(1921,103367622207080622914215958),(1922,76471531802160003930112030),(1923,86445058993852977741291542),(1924,136903225057464),(1925,828762948696760467),(1926,9298285042264240955562),(1927,12282306705),(1928,127005942538418),(1929,69823878640316744065187990),(1930,73450914551752539801723014),(1931,1058472918978617513),(1932,9298280542513239957673),(1933,8302034751046783672473),(1934,1013416030842986649),(1935,1040455773099319430),(1936,11437499272096421175318),(1937,9224394456786942656682),(1938,1121521114201645228),(1939,810742502202212376),(1940,76473561128674390548431036),(1941,1053941280395296874),(1942,100616656593046),(1943,1126003273486409875),(1944,1026919682631098536),(1945,122601586999374),(1946,98967590600782),(1947,828762948898177171),(1948,981870484633411611),(1949,1139516821147631786),(1950,1139547611231748280),(1951,128658297012282),(1952,264946977058585753522872246294),(1953,1139544861982597307),(1954,1035927981665919110),(1955,11811512359),(1956,1008905284121591904),(1957,702645114417979425),(1958,15704997946),(1959,16242262130),(1960,15704719384),(1961,16644915320),(1962,15705309280),(1963,711654509138894875),(1964,5071166967464188801415526418202780),(1965,7896044219949998620695),(1967,1035926881885814897),(1968,1139516820879220896),(1969,981891933634019483),(1970,11437373169657520111647),(1971,10551803352778528759833),(1972,869297544030838929),(1973,15772115113),(1974,1139544311555645621),(1975,65289927079803932852248712),(1976,999886538786676871),(1977,864770298594459679),(1978,1135044560823271594),(1979,10588994098295986184221),(1980,41875225666782005104206695762565955729),(1981,837769598330101899),(1982,106115489857681),(1983,75564800543960885636759722),(1984,1135044561695826115),(1985,1121498023584800846),(1986,1099011913835569335),(1987,1139516820207960209),(1988,130307631538349),(1989,1067467472507240593),(1990,123708011438234),(1991,720663361889706119),(1992,6863017558368784269427),(1993,69823878671839741963722898),(1994,136354945843366),(1995,106390084321065885076029457),(1996,1753174),(1997,1121530462734844057),(1998,1121529913650503849),(1999,15772000401),(2000,1099011915513651410),(2001,9224362949183415074843),(2002,87421711753363),(2003,75566829861467523177136274),(2004,15503589545),(2005,1135011022429954204),(2007,50478224155869445255217178),(2008,1121502422235340957),(2009,564568668182813991052883787921),(2010,117570471175457090184601610),(2011,9224385467731911786650),(2012,564568668109027014758045581457),(2013,68917073752787108832157841),(2014,7084401006900703223964),(2015,1139547611231649980),(2016,11843327642267988451354),(2017,9664593951),(2018,1121502422705283232),(2019,616563056637872157412197679264),(2020,616563056637872157411526312093),(2021,19647258443769736931442730),(2022,73753441132048326315131060),(2023,9335065933273478979741),(2024,1121530462734917785),(2025,571983611118188938019704406047),(2026,8966176092743229816966),(2027,1126029113016328365),(2028,1139548160517415093),(2029,111829881547431942942285874),(2030,65289410679054060817121425),(2031,103916131229862),(2032,15772426459),(2033,15503646769),(2034,96722588789159843437436960),(2035,129208119910573),(2036,1089973376754573481),(2037,616563056637872164009267445920),(2038,15705047104),(2039,111830250545370408986271794),(2040,9298276025712023183453),(2041,12987052816778924843040),(2042,13651113095329869389874),(2043,1053968766440915078),(2044,73450914551760239202132155),(2045,75567014153246980997070968),(2047,123155906691168),(2048,15705260122),(2049,121510666264714),(2050,8929174493463661822102),(2052,1417361),(2053,1008928926775509088),(2054,981904030141407387),(2055,1135040711994867791),(2056,107),(2057,1049431081818857606),(2058,9664471121),(2059,1013428677844271264),(2060,75264635291046463315312792),(2061,8043428987816060264527),(2062,139103590383803),(2063,1139547609419391129),(2064,122060287795286),(2065,626470808192523857961066045641),(2066,8412544060560386654376),(2067,9335083948771970334876),(2068,134700644655253),(2069,134702188167317),(2070,1134992875521056829),(2071,981870488190181403),(2072,9039769388963176186008),(2073,4624941576783459198285937898668188),(2074,981870485908709403),(2075,11437814554856864014358),(2076,206716307021912),(2077,215419400557778545337688121373),(2078,15571148995),(2079,7674768860558251925640),(2080,11806956639297712128032),(2081,76472675437228434505547921),(2082,1116998272918601785),(2083,9335174031209878143154),(2084,76472970810329540158881946),(2085,1103507265045233832),(2086,981886983952621703),(2087,66498483964537087903039633),(2088,1139547609419653304),(2089,66498779112442267255906444),(2090,55617266144289887205113992),(2091,76472675473257231524511897),(2092,127004733890631),(2093,75566571647582887218593930),(2094,8929264580848700932241),(2095,127008761127081),(2096,5866753749205552021582),(2098,71032804622058760063746207),(2099,125357279051942),(2100,1116992768381034553),(2101,810742502202245148),(2102,1139514620849135674),(2103,98967590600816),(2104,129208119910539),(2105,111829881506892948957519927),(2106,41875144472763757057525538908229812372),(2109,6789122479188201341017),(2110,1396214294466838550),(2111,9224362949182877810771),(2112,76473782521130672752828589),(2113,9335052420824926757018),(2114,1026919682966642856),(2115,6862891410292029530143),(2116,11437733490063571353655),(2117,71636972226331059042861204),(2118,1139535513248047272),(2119,136349106503711),(2120,9335178535359999385781),(2121,65288156192370657376403591),(2122,869298093987930257),(2123,619043470298928926162072993960),(2124,73450656261288018413158559),(2125,1094498969231794357),(2126,13087408159),(2127,869297544567718041),(2128,12482895930),(2129,10551974491763392094230),(2130,1134993977180651599),(2131,138549069480060),(2132,126453636219014),(2133,869298093987963033),(2134,1008893188419747873),(2135,1089973376687415465),(2136,869297544030847121),(2137,5071154588063832872629420101435538),(2138,5132068675008150598438717417259160),(2139,864774698855833633),(2140,864774697848676383),(2141,864778000075071521),(2142,981883686357368922),(2143,711654513232846881),(2144,1116976276981882958),(2145,9150422813660022513722),(2146,1139547609419407541),(2147,76472970675220451356410024),(2149,810742502202146832),(2150,9298275989428407902297),(2152,1134992874514653262),(2153,9298122867041077305433),(2154,1121502421430018193),(2155,963857191877664907),(2156,4543737650481146651058823999266847),(2157,98967590600783),(2158,12081004712),(2159,85772108308513),(2160,702645112270495777),(2161,8929075414271926919334),(2162,6789212565475876470904),(2163,8043649714780571410522),(2164,8302034742800446333073),(2165,284753715345052498618726211606),(2166,8929246551057766998185),(2167,9298140900131283918875),(2168,1022435325195247754),(2169,86446239720617418101612566),(2170,1040455770616176806),(2171,1040455771018895529),(2172,963853890657984601),(2173,7895909108658951888924),(2174,16309248215),(2175,999886538987937931),(2176,118210453299353),(2177,7158160953350030549130),(2178,8043483056850581823504),(2179,29319808829438023770046493),(2180,6862873421734660751393),(2181,968374537212387475),(2182,7158178974346951868550),(2183,86441406101644783734988825),(2184,76171071383316655280201876),(2185,66496823753066854013345931),(2186,554664238849610735929219137632),(2187,1414234198319259698),(2188,711654510547968025),(2189,10551803339584254976022),(2190,564568668182777957857818312857),(2191,846820508149126327687409426454),(2192,69823804974943134240817286),(2193,69823878815973622005727400),(2194,8523422700428678496424),(2195,126458870505568),(2196,15436873824),(2197,869295345208918169),(2198,9150593984536695742522),(2199,230),(2200,1130536562880962743),(2201,564568667813780010593399480460),(2202,10604118033),(2203,7896012694752607789190),(2204,708166386865487349836332007456),(2205,106115490054289),(2206,1062978719844098218),(2207,16309338334),(2208,9298167937122211668057),(2209,7121235940555579719792),(2210,711654513232969761),(2211,8264843959342521901081),(2212,309521584070625995801053593650),(2213,8486484127351483146333),(2214,79172354039839),(2215,15772164269),(2216,564568668108990981562980106393),(2217,1013416029835886671),(2218,11584825526706189361181),(2219,11585118260681968443421),(2220,708157923351723369901733822496),(2221,8928926776787827171359),(2222,127006546518185),(2223,1117015867252408409),(2224,837748700830187551),(2225,102264245534751),(2226,684626313499369496),(2228,74960521984485320441847839),(2229,981871590654828571),(2230,136350046224504),(2231,16980426974),(2232,75564800543960335880962225),(2233,1026923531794284710),(2235,71031550067823011211395206),(2236,76171551066211067641282694),(2237,53199119393185895722131590),(2238,7084198295981418356761),(2239,138554237534395),(2240,67102135213101559642742929),(2241,284755528844466903997535723542),(2242,626456299680560257235109888134),(2243,6899798441129537486876),(2244,8928908745346887721017),(2245,564568668108990981562980049041),(2246,8191300207120281772121),(2247,100617327820951),(2248,9224430485583827255443),(2249,1139539913509257386),(2250,846816880412436791966988501014),(2251,9150427321111833264248),(2252,15436824666),(2253,13872496542762008059929),(2254,100617126494377),(2255,1126033512673271955),(2256,64684283623412446816034962),(2257,104580717184511244448808986),(2258,1785946),(2259,122060488884359),(2260,684590028676145183),(2262,1126002723126460555),(2263,122060287959235),(2264,614076899472173896322188918918),(2265,9298280542511763652752),(2266,94907539740198321588387890),(2267,94905289043713214034190362),(2268,8302012232500166361208),(2269,9224398960386234335371),(2270,127008761233591),(2271,702645114417717281),(2272,113643639274792352479641625),(2273,684613669787197518),(2274,702640711069343769),(2275,684626315714240545),(2276,74961924229789240857280646),(2277,918831641232777354),(2278,62871669612204502599942280),(2279,8302034753247350349977),(2280,8302034753247350628511),(2281,842260551895662704),(2282,116561924391024),(2283,1126033510593151158),(2284,534854175943384603354314457224),(2285,6862891440529069260833),(2286,107212048482320),(2287,1917007),(2288,1053922586415644751),(2289,128652659474566),(2290,702640712008851484),(2291,16913350780),(2292,7932964730244871307328),(2293,824258249557745814),(2294,234),(2295,128653330079772),(2296,15704752156),(2297,12765561280206010277919),(2298,27808651527885493341773846),(2299,1008911879311573025),(2300,859185701154617269142688104474),(2301,8265145765399077544083),(2302,1121502422235349149),(2303,8043492070646436339745),(2304,284752505349182113926925770781),(2305,12765664862997775466522),(2306,571996609764109550677863374870),(2307,878307482668359705),(2308,9335178535359059796149),(2309,1135030266232520905),(2310,9335174020214560587957),(2311,9335174027361587495093),(2312,16912449615),(2313,2064508),(2314,136902151053472),(2315,119853277724753),(2316,14630469711),(2317,106114214789273),(2318,124807523049625),(2319,864777999538044961),(2320,1292583126337929242),(2321,606655908033303576105819775126),(2322,15033172047),(2323,14967038048),(2324,75566792796825545541599402),(2325,2353044268041280957057245622231069),(2326,837732760126152755),(2327,9187577554574280925337),(2328,94912114086816708076716054),(2329,1026922431947079852),(2330,8929061901822569209991),(2331,9224435015574619898065),(2332,2398324453952576544793),(2333,75567051303460099660882090),(2334,76473782584177217097867434),(2335,8560329699376321921190),(2337,11806974655895244832800),(2339,8560329705974331482306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2450152,get4 s2450152 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2450152 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be62e481ff16f5 0x33725b1c3b5013d 0x34f476d4bb38e02 0x16be2d7904e97ff) (w 0x1742622c03319ad 0x3240c84c7d8b0e 0x335627a80d2992f 0x110e20984431b49)) (q (w 0x1bc266bc2711c9d 0x134266ec6eb2062 0x1aa427480bf0ae6 0x1c04172909b0732) (w 0x346e1518b1a9a23 0x34b611d90f51ae5 0x1fc451bc54f146d 0x38349144d3d9f76))) (q (q (w 0x369637d82970546 0x36be331845b1539 0x400a70bc5890ac1 0x1b1c711456f8ade) (w 0x94c3f44e398456 0x1bce2a586f284a7 0xfb23f4c15f0af9 0x38943534e419be2)) (q (w 0x1c0411382e50b9e 0x2fc2684d659aca 0x17e22b6c4e70ada 0x2efa712c39704fe) (w 0x3b52723c3bd0772 0x239c47188ef096e 0x1b646d34e4f91e6 0x1e440758dbf1e42)))) (q (q (q (w 0x1f243fc8a5b0f9a 0x2d242f44ecb896e 0x2806500891c9de3 0xfc41f782612109) (w 0x17545388cfe9de7 0x50470b4f5d8a52 0xa3c1818af69c2f 0x28408f8251002e)) (q (w 0xd2a128c12107c6 0xf841ef82bb057e 0xafe2fb80ac8577 0x20e44408b63124d) (w 0x262c0e181b9038a 0x1cac50c84528607 0x286639586028697 0x44ba57bc1b71165))) (q (q (w 0x9fc5044fad8482 0x401e7668a089ffb 0x40c60ab815b0fa1 0x41ba831cfad056d) (w 0xc3c1578de1053e 0x41de4fb8a089bc3 0x41da83cc6511411 0x45ca83bcfad1b22)) (q (w 0x266483b82dd1f5a 0xd541af906ea0ef 0x29b47fe9062a193 0x9441ef4ffda0ee) (w 0x1f448e991ac84a3 0x41de7fe8101020e 0x3ff4195899922e5 0x1c0476b8a08a19f))))) (q (q (q (q (w 0x3a2e1578e8b04fe 0x14043708ce91411 0x1e8c3dd89d913ee 0x3a2c15c83e30f3e) (w 0x26ec06a89690a5e 0x302442e88a1037a 0xcdc4a182b71d86 0x1dcc7fe83290656)) (q (w 0x89c8648ffd0656 0x433c1a98927061e 0xd5c1b0906e9813 0x8ac8674c099812) (w 0x6dc4e84c099812 0x285c15c83b1124e 0x26644a18b2f0566 0x220409d88a1073e))) (q (q (w 0xadc11b823f2062 0x3ff406a9077073a 0xe5a4e8cffd231e 0x27467fe89d1231e) (w 0x2822674cabb1411 0x1c146744e8b8482 0x17e45cc49d193a2 0x9fc65282411a4e)) (q (w 0x43dc5044ca584fa 0xad41978ee719d3 0x32942fe82711332 0x274413f8ffd1812) (w 0x27464e8827f1d16 0x416082810d0fa1 0x2472604c4b717e5 0x240c5008ca5a3fe)))) (q (q (q (w 0x3d641d88be29403 0x25ec0a4890e9d17 0x3ff685c891e9daf 0x1c642d38b8b0405) (w 0xd1c41e471f8e3e 0x1a4427f4b8b903e 0x1d8c4ec8a5b0dbe 0x14bc06c8a631d06)) (q (w 0x15067bb85408d23 0x3d9c7bbca3f22ad 0x3b6c7504f6785b2 0x1d7e1a9875e9d43) (w 0xb1c13883b31efd 0x3c82775c72b1dd6 0x3dfe2808a5594aa 0x42e6297907781be))) (q (q (w 0x212448880df1eb9 0x2c5a867c903120a 0x292c518879f0baa 0x136425e4b178f1e) (w 0x140225ec5010a06 0x2dc3d944d9892e 0x38ce0f78e328f67 0x3bca87ac5e70955)) (q (w 0xe6c0ef8bd515d6 0x17aa87bc1530782 0x52a8abc5b103e6 0x2d328b3c725176e) (w 0x2d3609781330896 0x15262a4854f1885 0x622141c2831a8d 0x198c37941838306)))))) (q (q (q (q (q (w 0x6261b48e370d8e 0x2eba379c0350129 0x27dc7fb4d47883e 0xba410b832d1586) (w 0x33de67b84fe85d3 0x36cc2fe8ce92109 0xb7417589f71dfe 0xca456982e9065a)) (q (w 0x33a62b485c885d3 0x48da661ccc323d9 0x3ff271bc72b15b2 0x42ec42a8899037a) (w 0x258c73e89709dff 0x3fde294881e92c7 0x34d45da81f71fd5 0x11e623c8a0a9fd7))) (q (q (w 0x2c2a505d1951235 0x43e44c54b0b8b8a 0xba419687729ffb 0xcb62e081aa85d3) (w 0x1dce493902d07c1 0x262a2a3c54720a1 0x24a250d0150942 0x301a828c00300da)) (q (w 0x21a41b083331e26 0x3c4e17482dd05d6 0x3a2656983631d11 0xedc80e85df10d1) (w 0x370a85dceeb05ba 0xb2c4e886071dca 0x4522322c3ed0c8a 0x3b344c98f2b0cb6)))) (q (q (q (w 0x131c77190e51dca 0xb5c395886911b2 0x196c165919c8cb7 0xe3416e82eb13a2) (w 0x42ec7758645073e 0x196e13f8efc8c8b 0x207434a85f3132a 0x14cc4c986df100a)) (q (w 0x3c9c304860b0c3e 0x3b8c7a48ed31dc2 0xd6c1ac8869098e 0xb5c3228337064e) (w 0x42ec77582dd05d6 0xd746d48f128be7 0x3bac85d85f30daa 0x1d7c11b90248be7))) (q (q (w 0x39346d486459516 0x17cc39586d506ba 0xcbc39586448ebf 0x464450446458be6) (w 0x432a4cac72b016e 0x25d40dc89991f2e 0x2d3c0b6889b059e 0x84c13e839d02ca)) (q (w 0x1e6c40d8a31132a 0xe7c1da887b0b26 0x24ec6118331065e 0x8bc3038bcb098e) (w 0x2694114872b1516 0x3c44306860b1e86 0x45c41f6481b9342 0x1cac32289851036))))) (q (q (q (q (w 0x2662322c75f0be6 0x18243e789930cea 0xf941cb475f8c0e 0x1cac7758ea11e62) (w 0x19143af835906a6 0x17ec83c43598be6 0xc341978f11055a 0x1c8c3608fd91d32)) (q (w 0x39b481245f38e56 0x1d7e87e82048c8b 0x191419b86ab1011 0x3b7453590989037) (w 0x1d7c72c881b0362 0x17cc366864506b6 0x177c39187270b02 0x25122f9c72b14f2))) (q (q (w 0x1cac46386a30aca 0x2efc1f290248acb 0xf241e289ff07cb 0xf1456883e512a6) (w 0xf922f9c5f30792 0x182c1e483c515a2 0x84c75c90a887cb 0x4400682311dc6)) (q (w 0x1c7c2e44645800e 0x3a6416780fb021a 0x17cc7b083330342 0x1cac1a9832f1aae) (w 0xc348488f3722ee 0x1c7e3958353065e 0x2ae240dc7bf12f5 0x19147d6871f1586)))) (q (q (q (w 0x17cc1f2860b0bbe 0x177e33b88fe87cb 0x17cc1f282c71b09 0x26ec33b895c87cb) (w 0x37221f2c3e50be7 0x21846fd910f13d2 0x22940dc85c312da 0x44aa322c97f0b8a)) (q (w 0x20f4167864503f6 0x25742e288a50102 0x29a4769464592fe 0x45a438fcd671cbe) (w 0x22944ae8645110a 0x45b2322c97f0b8a 0x1c7e38f81f503be 0x270c2c38be712b9))) (q (q (w 0xd6448988850282 0xd6c1678d709137 0x6e4430883d114a 0x221444d81cb039e) (w 0x244c4e186450e3e 0x35f2322c3e506b2 0xb3c18491eb01ee 0xd6c1f783f30ede)) (q (w 0x3eac6b8435b8362 0x3d2c85f82cf1efa 0x3d7a1adc1b106b6 0x3b8c837871f9dca) (w 0xd6c44dcd6714d2 0x226a1adc1b11cbe 0x20479a489b9cbe 0x3cd2463d0cb1b7a))))))) (q (q (q (q (q (q (w 0xb3c49dcbbf13fe 0x3caa4c9c8c712eb 0x3cd433d8ce720ca 0x2b444c989958b8e) (w 0x26662e3894a9327 0x44ba4d0cac51129 0xd4c07f89a59b22 0xfbc18491ea93d3)) (q (w 0x2a2e1a981e501ee 0xb5c17088131105 0x228c1d58be09573 0xcc406a819d10ca) (w 0x12dc3b387431572 0x17445e287df0faa 0xd4c39589a10a4e 0xb848f549a19eae))) (q (q (w 0x2e4c25b80d51382 0x229c443896f178a 0x2a2c7ab89a12282 0xf943228d6313d2) (w 0xb848078fa69343 0x12dc75189c112be 0x1cac8879107114e 0x270627d822f0ab6)) (q (w 0x221c75f8889114d 0x1f7c3b383531382 0x5245f348898ba2 0x25bc2e388a712be) (w 0x222643190cd1112 0xd4c4ea80d51349 0x25be2e887df0ece 0x2f9c86049a594f6)))) (q (q (q (w 0x269429988430292 0x25aa299c9a10c8a 0x12bc5158e930a3a 0x17445e283ab0faa) (w 0x3afc6d88b8110ea 0x156c32285330b8e 0x44ba28ec9a106a6 0x3fbc55c45339e22)) (q (w 0xd4c75f853305ae 0x1f4c3a1881d14f6 0x149c2e8896f0fbe 0x2b444d088890a3a) (w 0xf94322835b1326 0x7d4853451d86b2 0x161c56a889b1d7e 0x264c1a9855b0a3a))) (q (q (w 0x7d48b1451d87ca 0x21d61ac851d1136 0xb8419880d521e5 0x872444c35306b2) (w 0x95423586271c76 0x1b6c38683af11fe 0x1ab451584b51012 0x4fc2b088891222)) (q (w 0x156c43a886d18b2 0x22b447d899305f6 0x1f4c51c87df0ece 0x1f5c4ec87d5102e) (w 0x147448a85870ba2 0xd641f2864506b6 0x37412a82108c4f 0xebc5e28693014a))))) (q (q (q (q (w 0x12dc67f91c10db6 0x20743dd86ad1456 0x17443eb89d90fa6 0xb8429940a58b0e) (w 0x212402380a51222 0x2a2c760890110da 0x22342e38ebf1d46 0xbec1178ad10c4e)) (q (w 0x19141ad899306a6 0xf9428e891511fa 0x27a489640a586b2 0x264c28e80a52186) (w 0x9d450440a586b2 0x8ac83382b30482 0x29406ec2c7045a 0x9560d08ffe8423))) (q (q (w 0x2d8417085fd1dc9 0xd4c1208f111cce 0x1d843ca8d2e86b7 0x21e41cf813d1776) (w 0x95416781f507da 0x24140d881a11132 0x2b447a4835306b2 0x449a0fac0d501ba)) (q (w 0xfcc1f7898b0f0a 0x2b447a48353130a 0x3644894425581ba 0x3d241a9825503ea) (w 0x401a0fac0dd15a2 0x3a7c2fd83e5055a 0xc3418482e11d66 0x1cac19983311b22)))) (q (q (q (w 0x9561a981f501ba 0xebe25b858723e9 0x49c1adc35b0445 0x3cdc12a822713f2) (w 0xd4c89782411586 0x2d0433b8eec824f 0x191472c90151826 0x340a1f2c62503ea)) (q (w 0x17543ef87430716 0x1dc0cb90150276 0x18bc28f8555082e 0x1c8c1f28c252032) (w 0x9b455b86230c8e 0x435c8d0802f1606 0x3741ac872b0222 0x3cdc117878503ea))) (q (q (w 0xb84185830d05ae 0x68409382031e22 0x2aac16781b104aa 0x49e1a9912f0482) (w 0x49c285810d06b5 0x44bc1208ac31e6e 0x49e1a9822704aa 0xfcc1f78785225d)) (q (w 0x49e1178353024e 0x3741ae8e892049 0x41bc771871f024e 0x80e06e81271cbe) (w 0x1b541ae8da92049 0x170c85e80a504ab 0x7d406e8e5f0406 0x2b4481240a5824e)))))) (q (q (q (q (q (w 0x80e36a835d1b52 0x80c1088ad12179 0x49c0fa80dd0b86 0x40941f48bbe83eb) (w 0x49c06e8ad119ce 0x1072052c1f5014a 0x37625489531262 0x3cc2093cd0d1f65)) (q (w 0x1bc20fac25b15d6 0x37aa101c3630aa2 0x8461208dd90006 0x8041acc2cf07e5) (w 0xae45558d4086b7 0x37c28043e5867e 0xfb228ec5290a17 0xacc76d82711df6))) (q (q (w 0x189e5aa86f08a67 0x4394736913f180d 0x3acc6c88237061a 0xd7436a83330662) (w 0x2aac4e242378d3e 0x1c7e4ac82c70c8b 0x1e164ac82411389 0x18dc31191310e59)) (q (w 0xc3428686ed0892 0xb2c32a88511cce 0x24c41ae8ad30daa 0x191434f8e4d0172) (w 0x8dc4ac871f0f0a 0x19167bb8bba846f 0xd4e1a98fdf07dd 0x8de11b81950149)))) (q (q (q (w 0x3934174c2e90665 0x46a4449471f86ba 0x7d47718a8c8f0b 0xbac3808b770532) (w 0x2e6243ac30f04b6 0x100e10a82190806 0xcc419a88751765 0x275c1c0487585d6)) (q (w 0x226e1158de49113 0x33e247dc243087d 0xba419746358c6a 0x24063d981ae85d3) (w 0x167a14ec60b0539 0xc4c5b5459f8c5e 0x223c0da882a8c17 0x46e2207c40f10de))) (q (q (w 0x5948c3486f8a6a 0x25be37d8b4292d7 0xa0a4c9c7071615 0x1c1470c42838e0a) (w 0x15963af85649343 0x2e6a06ec4a701b9 0x53c8c049a586aa 0x132600284c89383)) (q (w 0x444a4ebc72b2101 0x1bec87b49e983ba 0x1cee0ed873a9457 0x37b22d7c1f70b5d) (w 0x181c20d4a8b8e0a 0x106620c8c1e8837 0x1792168c2d10939 0x1c042e745e58e02))))) (q (q (q (q (w 0x2a363838ef88b9f 0x414232dcd1b0cb5 0x40f465b4ab7844a 0x2b1653c8e2e9573) (w 0x469a568d1452271 0x40f49234b0b847e 0x285e1188a169683 0x1dea5a1c6fb2479)) (q (w 0x16fc747420d841a 0x94e30082528ef7 0x42e221dc0130875 0x111c2214601868e) (w 0x2e0614f8da48887 0x15220c4c22f0311 0x16fc5b445498aa2 0x2e4e0b291ba96d3))) (q (q (w 0x43d2262c6f90989 0x34345ac4b9b8826 0x2f2e112917a96b3 0x26a219d1af0865) (w 0x17047e7409b845a 0x10662068418980f 0x459a262c5c50989 0x105c5cd4c138df6)) (q (w 0x2f2e1648bca9737 0x26a219c5bf0865 0xd94003409b83de 0x13c0a64c1f86d6) (w 0x312662484fe984b 0xe644b7856d0d4d 0xeec7714cb7876e 0x5b48d64cf9877e)))) (q (q (q (w 0x222e590888a9a37 0x2c866b181f11de5 0x21e2697c1f90bd1 0x29434f4d678282) (w 0x35c42de869e9ae3 0x35c40f68a7a9b0b 0x344e1e28d129b4b 0x14bc06d849714bd)) (q (w 0x6c434f85bf1062 0x4fc0ff881f107a 0x20441981f91042 0x8046c28da5046e) (w 0x2046de48319ae2 0x3eb41a94d85a196 0x8dc2e08e5f1b0a 0x1a7e4188d710d3e))) (q (q (w 0x1a7c6b8c2c71d75 0x9046e1469f9062 0x2d9415a8bbf20de 0x1a7c72e82cf1ae2) (w 0x44419a469f9062 0x44774800710d2 0x361677789c29063 0x36961db901d218d)) (q (w 0x1cac7548eab0019 0x95612a869e9b63 0x9541a983171d5d 0x201c1ae83f3053e) (w 0x8da12ace5f0d3e 0x8da12ac25522a6 0x2c0a11bc2550cee 0x9566d986230c96)))))))) (q (q (q (q (q (q (q (w 0x9521a9c24105d1 0x2b0c3968d89005e 0x9047888d910e3e 0x294897869f06ba) (w 0x3b2431140a5846e 0x19544288e670a1a 0xccc555915d058e 0xd7436a8da91c9a)) (q (w 0x294005800f0d3e 0x2968978241225e 0x214a11bc4b7186d 0x174c29490d30b0e) (w 0x25fa12ac4fb0baa 0x451c42a435d8a32 0x9d423b4519a17e 0x17dc7ce841d1b62))) (q (q (w 0x170c755894318f2 0x11de35d86bd0e56 0x3c34325cd5710d1 0xa0455382b30546) (w 0x30a431182170476 0x17dc265850f0d4a 0x170c755875f1f42 0x44bc287c72b197a)) (q (w 0x88c1408ecc8cab 0x1b0463d8f810996 0x170c755822b0d86 0x1a7e2fb8c290e56) (w 0x37bc15f8f7b0e8d 0x36c477282750cb6 0x390c38fc5f70e56 0x195489785f70d3e)))) (q (q (q (w 0x11dc28746558b86 0x1d7e5c68db088ef 0x19dc32a8477225d 0x19c46e54477a3da) (w 0x3e743d784170cab 0x22ec13a8f310996 0x254c2e1872b057e 0x44bc2fb8c2908ee)) (q (w 0xa047ba4477a3da 0x44bc2fb872b08ee 0x390c6d84477a3da 0x17dc2e184771bde) (w 0x1a7a23bd1ed225e 0x44bc28784770d7a 0x64c24e4477a3da 0x16c0cc44cb8362))) (q (q (w 0x64a0b9c17902e6 0xd444894179a0ea 0x7ec021450f9092 0x29a234fc1350266) (w 0xf042f247af83e2 0x25340a488fe8bcb 0x52476a48079126 0x1c8666c872090a3)) (q (w 0xafa614c29d0565 0x1cac7ba42bf84ea 0xc0e18188a098f3 0x3efc60082a710d1) (w 0x222c4524aa5954a 0x249c1a089ba9117 0x1cac8594cd991e2 0x370e33b89ba9b53))))) (q (q (q (q (w 0x30026f2c1b114d1 0x32fa153cfbf054e 0xb2473b4c018682 0x228416188229bdb) (w 0x2f0c28486f09bf7 0x2cee11d8b3a9787 0x320270cc58712bd 0x2452640c2cb044a)) (q (w 0x2afe55f886d075a 0x64a717c6c11c79 0x38644a6417382e6 0x38ee0ee8c4c9c33) (w 0x134e2bd84d30afd 0x23942bfcd632159 0x1bac2cf920c9c7b 0x18a22cfc22f0d8e))) (q (q (w 0xa7432b4629874e 0x11d46e54e438c9e 0xe2a23ac5ef0c9e 0x12dc16c8563147a) (w 0x184430989ea9c9b 0x1a6416b8a6c8c23 0x184e34785f10bf6 0xd544d289f91935)) (q (w 0x397666989bc93d7 0x1046534e5f8756 0x247c0e688349cdb 0x145a3aac75510f2) (w 0x2fe47214e898a8a 0x1af47224e8f8bee 0xcc0f181309c8b 0x3a667228e429d27)))) (q (q (q (w 0x336447889cf1141 0x154144820c9d3f 0x229202ac387070a 0x324a750c84306a2) (w 0xa42751c865074a 0x12a47f54291886e 0xcc67144379f92 0x2d4c5cd8e2a9d53)) (q (w 0xbe25cdcbb50ef6 0x81438442f98172 0x28f651e8b368e13 0xb645894bb59a46) (w 0x3abe25b88b49627 0x17ba759c3631f35 0x30b275dc54d1e12 0x12fc3ee4ec98f8e))) (q (q (w 0x2400780131122 0xb3c90d8bbe897f 0x3b567be83c514d6 0x21347938e2b04cd) (w 0xd6c53583c51daa 0x99e2d48f7d059e 0x1fc276ac3c517c5 0x8a41b584b91cda)) (q (w 0x16b42d485b1044e 0x3b6e37b91ec9cdb 0x3b8614f82a30e4e 0x24ce49985bf2041) (w 0x475420e8673127d 0x16b42d4822d0c5e 0x48aa775d12f1dc2 0x23fc43988e3096e)))))) (q (q (q (q (q (w 0x20643f84eef929a 0x3bac37b86530802 0x3b841518297045a 0xa8c70680d69dd7) (w 0x480444b4ef9853e 0x369c4784efd91ce 0x2074777867712f6 0x1bc419b83dd0f3e)) (q (w 0x166c2d885810572 0xe941bf8eeb1dc2 0x23747298a229e27 0x1aac38585cb1e26) (w 0x288e7708eeb0dd6 0x288c44086771ddd 0x3b842cd85b10b02 0xdfc77586eb0d56))) (q (q (w 0x3be414b82c720c6 0x247444488969447 0xe6c0e4813b1896 0xae44818853123a) (w 0x1bac38a859b052e 0x294101829f1dc2 0x222677586f1066e 0x4ec09f839b1119)) (q (w 0x3fd457388f89ca7 0x1f243d387f907c6 0xb44729855f0f9a 0xae444484b71896) (w 0x160414b82250456 0x1bac38a86ab0b62 0x294101829f1dc2 0x80e77586f1066e)))) (q (q (q (w 0xe6c1cb84b70d2d 0xa5c101886d10ee 0x1aac2cd85b10b02 0x3b8477586eb0e2a) (w 0x226c4364203853e 0x6dc3e2855e85a3 0xa5c44d4697827e 0x1f1614f82a31c1a)) (q (w 0x160434b8c4b1119 0x1a5c16388f88d2f 0x1f1437587150572 0x383477582d1096e) (w 0xa5c77085b10546 0x1bc2168c203053e 0xb4677582d1066e 0x80c168889b1205))) (q (q (w 0x383414b8ef91446 0x3b842cd829f0546 0x10ac89742039f32 0x16fc4998c730fe2) (w 0x8b4706820309f6 0x166c2d4829f0546 0x17048e742039dc2 0x1cac0ff8a4285a3)) (q (w 0x2b1c0658da88857 0x469234bcca70272 0xc4409847158b7a 0x375c32947c5826e) (w 0xb5c22888a304da 0x12bc25b91a30712 0x5041d28ea30ac2 0x2194446888f1a46))))) (q (q (q (q (w 0x222651c87930b02 0x21ca451cc15225d 0x288e2d8893395de 0x158425b849512b5) (w 0x288c51c813f0abe 0x16c48f84ae78b02 0x31ce3d98da89897 0x2bac82490850735)) (q (w 0x4ec09f8f5710da 0x4526ebc2610e56 0x2c00691d906aa 0x98415091cb0006) (w 0x16fc2e080950132 0x17642d685a90b62 0x383620a85d70bb6 0x1cac32b8f110bf5))) (q (q (w 0xc02e81150cde 0x8ac04a807908f2 0x32c39184d10d4e 0x329c18a8319158e) (w 0x1cac7068139026e 0x16a42d885bd0b7e 0x175c2ed85d90b5a 0x339c3f844d18b82)) (q (w 0x25404c91cb001e 0x16b42d885bf09a2 0xb52268c5db0bb2 0x20e232bc229045a) (w 0x394e0408e0d8cee 0x3672751c19509a2 0x219444688890f3e 0xc5434b4ee1911e)))) (q (q (q (w 0xdd234bc139194e 0xc1c1948dbd1702 0x1cac6394b8184c2 0x9847828b8118e7) (w 0x47648428d749703 0x9847828b810f8a 0x22544118ee10d2e 0x1cac15c86571d46)) (q (w 0x16c42de85bf0b82 0x1c542eb85db0b52 0x61c1cc465789a2 0x1cac09887c5158e) (w 0xca47168114830f 0x1cac0c387b318e6 0x37c478243298d2e 0x28ba194c6970652))) (q (q (w 0x1d5c0bf83df018a 0x22240a083a50f3e 0x21944478329111a 0x16f42df872b112a) (w 0x175c2ed85a90b02 0x1704268840f0e2a 0x452062c6570b62 0x32c8978e2d1556)) (q (w 0x16a409c8137194e 0x16c42e085d70bb6 0x47b2194c5bf0cae 0x96c774875784ea) (w 0x29e418882b50566 0xc441598fbd0e56 0x22cc46d48958b62 0xcac7b2886b11ba))))))) (q (q (q (q (q (q (w 0x1e7c15a83370466 0x3c1c3b189c90e7a 0xca444a813101aa 0x175c2ed85bf1f32) (w 0x1704268840f0e2a 0xca606286570b62 0x67406a87c5118d 0x103c4e48c4b027e)) (q (w 0x9c415a825b1636 0x176c2eb86970566 0x17042de85b10b52 0x134432b80c50652) (w 0x3b640fa40c58e2a 0x1a5c395901d030e 0xc3c1ef8dcc830f 0x3143cf8187073e))) (q (q (w 0xacc12d827104fa 0xca434b8337056a 0x176c2d485bd0cae 0x1704268840f0bae) (w 0x1e7c45940c58b62 0x223c4468889030f 0x3d5c436432990ca 0x2b9c0c3432b827e)) (q (w 0x245c49087f0830f 0x21ec43887f089a3 0x390c21d46578b62 0x242447e87f08877) (w 0x1a5c01e91608d2f 0x3142e088ff111a 0x3ac4f9882690cb 0x15845ce87cb01aa)))) (q (q (q (w 0x20441083a5092a 0x170438a8f570b02 0x654062803d0b62 0x208c6fd8ee09113) (w 0x1704395803d1112 0x3e6406287150b62 0x4752432c8650b7e 0x1fc449888898cee)) (q (w 0x22562d685a90c12 0x44bc673903d0fe1 0x21962df8865112a 0x223c268803d1ee5) (w 0x3142e088651232 0x13440db865690cb 0x16c4207803d14f6 0x24262df8ce6912b))) (q (q (w 0x412433d8d4b127d 0x3c009893102e2 0x16f401d89090fe2 0x31444a88650b62) (w 0x427453d41718b82 0x24243f849218b82 0x3d620b8c1711242 0x3cba490c2230442)) (q (w 0xe44908f59077e 0x5c420584150082 0x16c4062889510ca 0x24fe39585c10b7a) (w 0x2b9c3cf92430695 0xcdc189856d0d4e 0x35d47cc81330732 0xeec06582e30f66))))) (q (q (q (q (w 0x16fc3958921127e 0x175c2ed85b10b7a 0x170444a88650e2a 0xe402084150816) (w 0x2d321a5c0c502e2 0x2b1c7738307022a 0x15b611583bb1b52 0x45476f8cf323d9)) (q (w 0x11342eb8b4d0de2 0x3d6413b83bf19aa 0x102c01c800b0ada 0x16fc2d485ad0bb6) (w 0x16c402085bd0e56 0x22544328171082a 0x2a0238ac5c1018a 0x16f43958f59077e))) (q (q (w 0x5c420a85b10082 0x3142e0889510ca 0x226c55983749243 0x3d6413b87151242) (w 0x1cac1a5800b0ada 0x16a42d885bd0b7e 0x21942eb85db0b5a 0x105420585c1112a)) (q (w 0x5c401c844d0082 0x170453d4039818a 0xf46fa803904ef 0xe62e080c502e2) (w 0x170446385db14d5 0x31604480391daa 0x4460f811523b1 0x39b40624171814a)))) (q (q (q (w 0x5c2062c5db0072 0x432a0b8c18d14d6 0x3140b8803d14d6 0x175c2d485b10b82) (w 0xe473685bf1daa 0x240a062c7f10bb6 0x3120b8cf390656 0x2ab421d40c59212)) (q (w 0x2fbc099876106d6 0x238408a8cd5027e 0x100449a88711262 0x31420280090026) (w 0x16042de85c10e56 0x3b542eb85db0b62 0x16fc01c80a51f32 0x4566af8230818b))) (q (q (w 0x3cd21a5c4bf1f0e 0x39b421dcdb10fde 0xe476a80c50696 0x17042de85b10bb6) (w 0x31601c85db14d6 0x22447368a6b1b79 0x170401c8ed5018a 0x80c5b540398bb6)) (q (w 0x29411583c907e2 0x311c1338bbc818b 0x1f243b38a5b033a 0x3e642c0855f0f9a) (w 0xe453d80a51002 0x17042df85b10bb6 0x158421083fa84cf 0x1d845dc8aad084e)))))) (q (q (q (q (q (w 0x23cc42f8bef0a5e 0x456c4ad899b119e 0x3e642c08267096e 0x16c401c8a7b014a) (w 0x15621a5c5c10b7e 0x16041a589bf046e 0x375c1b380a51f32 0x29ec11783c507de)) (q (w 0x176c5b285bf0072 0x47d211bc5c10b62 0x218448983fb8366 0x12bc1338427910a) (w 0x375c11b86a7196e 0x29ec40085810e56 0x8bc2e085b10072 0xd9c189830716ca))) (q (q (w 0x16fc2ed83c507de 0x2fcc8794237814a 0x3e643538cb7095e 0xe6409d869084cf) (w 0x99c4be8efd1206 0x239c4bf88530366 0xc1c189823710ee 0xf141f7833706ce)) (q (w 0x2944008f990e56 0x16c42ed803914f6 0x8de2e085bf0b7a 0x40ec4be82d704cd) (w 0x2bd41a389031dfa 0x6cc5b5897f0e3a 0x239c85e885316be 0x2944008f9910ee)))) (q (q (q (w 0x236c1a389ce8ab3 0xb5c3ca873d1926 0x43cc13387610ec6 0x262133c0a51f32) (w 0x4592169c2d3007e 0x2ef4052880104ce 0x32f40ca82d31cde 0x2dac1cf871d15ea)) (q (w 0x29420d909716be 0x176453d82370ab2 0x176c2eb8039018a 0x16f42d885a90b5a) (w 0x99e39585c10b7e 0xd2c4df84b7084d 0x2d7c5b58af50656 0x20047cc85810452))) (q (q (w 0x29ec11b8559014a 0x176c2eb8039018a 0x16f42d885a90b5a 0x99c39585c10b7e) (w 0x1ba425b83fa85a7 0x3694793906b098e 0x8dc2ac826705a6 0x3e6440080c514f6)) (q (w 0x16fc2e0872b014a 0x16a42d885810b7a 0xe42eb85db0b5a 0x2b041f283e0818b) (w 0x217c44189111166 0x44bc2af84b71252 0x1d844e48aad0f3e 0x16fc7cc832b21e6))))) (q (q (q (q (w 0x1704062849d0b02 0x8de2de85b10072 0x1cac26387f31e9d 0xb4e61b819c84cf) (w 0x41ac33d899d10fd 0xb4c09d813f10e6 0x8dc7cc8267096e 0x31424e85810b7e)) (q (w 0x99e2d880390b82 0x2172195c5bf1f31 0xf96427834b8cee 0x99c19583fb81b6) (w 0x46942e08a7b0072 0xb3404c42678b7a 0x24d40408833007e 0x16b42d48897129a))) (q (q (w 0x16f42e085db0bb2 0x26625b82d2807f 0x25a442e89b901b6 0x288c0ca813f0cee) (w 0x31424e85810b7e 0xfc2d880390b82 0xfe2e08a7b04ce 0x47b43328aff08e9)) (q (w 0x425c2eb85db0bb2 0x16fc01f841b0e56 0x1ae45c642678b7a 0x305411e8ac28657) (w 0x44bc8f68267007e 0x1cac8eb88a2847b 0x3dac01f823d23da 0x3a7a01fc26723da)))) (q (q (q (w 0xb5c3b186770e7a 0x4ec5a18397033a 0x1cac0ca8d4b04fe 0x16c4062849d0bae) (w 0x20047cc803f0776 0x29ec2df85c10072 0x9fc1cb423d8b82 0xeec395823d05ba)) (q (w 0x4fc8f8423d807e 0x2ad47a784b705a6 0x12747cc88012002 0x106e536912e84cf) (w 0x16fc13382dd18e6 0x170406285810b7a 0xfc1dd85b10072 0x1b046b2423d847a))) (q (q (w 0x8bc2df83bb047a 0xca444b423d807e 0x32f445191ec84cf 0xca601f872b0d82) (w 0x25f447392011205 0xcdc133823710ee 0x1cac8628d091002 0x31424e85d70b7a)) (q (w 0xfc2d880390b82 0xca42df823d1f32 0x25fc34888e6807f 0x8dc43b885312fa) (w 0x20043ae826702e2 0x31424e85bd0e56 0x3e642d880390b82 0xfc19485bf047a))))))))) (q (q (q (q (q (q (q (q (w 0x43cc4e58a00884f 0x31424e85bd046e 0x8f42d880390b82 0x61c42044758652) (w 0x36c7ad88531096 0x31424e85bd08ea 0x3e642d880390b82 0x61e19485bf047a)) (q (w 0x12dc2af83a523f1 0x3d6c429884b1082 0x3e6424e80d501b6 0xd7448e447582e2) (w 0x17040c38475046e 0xe42d885810b7e 0x16f4194823d018a 0x99a11bc427007e))) (q (q (w 0x210c44788a506a2 0x46244944267893a 0x99c0c38237137e 0x8f47cc8329007e) (w 0x1cac2d88039018a 0xe62de85bf0b82 0x83c611809d1935 0x324c14490d705ae)) (q (w 0xe9440889f307c2 0x267c4a3897f110a 0x1e543a0875d0a1e 0x2e5c4e4879f0ec2) (w 0xcdc24e81711f32 0xd441a68349067e 0x411c4cd820e807f 0xcbc0888d27013a)))) (q (q (q (w 0xa2486b82d71846 0x20444f983e11926 0x1d843ca8741074a 0x3e645cb89c90f3e) (w 0x97c30b8636818b 0x1bd41e88fdf0a9a 0xa9c7df8a871e7a 0x16f42df8911030f)) (q (w 0x220a107c5470072 0xe410780c5030e 0xd2419f849d02e2 0x16f401f8547069a) (w 0x31619b85c10b7e 0x27cc1e885071815 0xe941538fbf150e 0x83c062887712fa))) (q (q (w 0xcdc19f803f1a82 0x2e5c3a080390e56 0x16f40b885bf1f32 0x244a01fc5c1093a) (w 0x1aac5ad888515ee 0xe7c56087251f7e 0xe4395803f07be 0x27243cf876313b2)) (q (w 0x5c42df8f99172e 0xfe2e0849d0b7a 0x158c28184930329 0x3f8c47340c5896e) (w 0xe9419f897707c2 0x21dc4818a010cfa 0x36c01f80c5129a 0x1d8c52d8761155a))))) (q (q (q (q (w 0x3e645cb89c90f3e 0x12742de81710b7e 0x36c062403f8b82 0x1d8c52d8761155a) (w 0x61e2df8f99172e 0xfe1f2803f14fd 0x23c47ca835f21d9 0x8ec2a4880b19f6)) (q (w 0x25ec4dc912f1286 0x16f433b906f23da 0x1aac2df8f9914b2 0x65439580390e4a) (w 0x202c78888f0841f 0x19dc4bd89b9225e 0x83c6ab8313032a 0x1aac2df8f990b7a))) (q (q (w 0x83e39580390e4a 0x246211bc6770c29 0x8dc11ec873074a 0xfc2de8171041e) (w 0x47b201fcd030b82 0x1cac393803f0cca 0x9d46f0403f8072 0x9047ef90e307a2)) (q (w 0x2cdc51f88b6841f 0x26e40db820f11e2 0x47b4897888112f6 0x16fc7cc81950cee) (w 0xe7c2e085bd02e2 0xfe53f8d03007e 0x17dc84d8def07a1 0x83e8f6803f225e)))) (q (q (q (w 0x2ca211bce2b2315 0x97e3959097053a 0x44bc8f685f71ab1 0x1c94360825f1cfe) (w 0x16f42df820f0e4e 0xfc395803914b2 0xa8c72d403f84ee 0xe439380a50856)) (q (w 0x390484b420f8e56 0x16fc2de86b9041e 0xe401f8d1314b2 0x83c84b82cb0e56) (w 0xe468985bd14b2 0xfc2df86b90e56 0x97e11d8f94841f 0x44bc8f682678bee))) (q (q (w 0x1ae410783c9212e 0x344c2de85bf14b2 0x83e3958039007e 0x2947e685f71901) (w 0x29645aa832a8653 0x44ba1aec72b0072 0x83c39090970652 0x344c52c85bf0b7a)) (q (w 0x83e3958039007e 0x1e547908c19166d 0xca63b1873d0ec2 0xca44738f0311e9) (w 0x109e3b18a5b014a 0x244443681b3030d 0x9dc0b888491206 0x3c742e0820f0b7a)))))) (q (q (q (q (q (w 0xca412c4475807e 0x38840d8820121e6 0x3c7440085bd02e2 0x9662df85c1014a) (w 0x964213867715a1 0x20042de81711f32 0x16fc2e080a51e3a 0x109e33b89b884b3)) (q (w 0x11d421382590695 0x9dc01f8f1d032a 0x96601f82cb041e 0x12dc7ed8c5d10a1) (w 0x37643ce82d908eb 0x23b437490bd1e56 0x36c40068011000e 0x131c7748ee31e6a))) (q (q (w 0xe452c8ed50856 0x2942df8f990e56 0x16f41078277007e 0x483485e442b84b2) (w 0xca44bf851f0406 0x6cc88d860114be 0x109423a887710a6 0x16f413b81710072)) (q (w 0x29440082591f32 0x6542df85c1007e 0x214223ac2d90856 0x25dc43e8e830f8e) (w 0x3012263c8591356 0x1eb42c7852d0106 0x456c22a8f4114be 0x25f44cd88cf1106)))) (q (q (q (w 0x5c4212847510be 0x3e6410785bd04ee 0x170401f80a51002 0x11d621581950b7e) (w 0x131c6ec80031605 0x9dc0b88f9908ea 0x6542df85c10b7a 0x11d610785fd0856)) (q (w 0x378c2818425134d 0xb6425b876314b6 0x26cc43f89791d06 0x9dc0b8847510b6) (w 0x2944008f990b7a 0x6542df85c1007e 0x109610785fd0856 0x239c4358ec91c9d))) (q (q (w 0x16fc7cc8425108e 0x9dc0b8803f014a 0x10ac10785c10b7a 0x32ec9068db0884b) (w 0x13fc228851f1ca2 0x1d8c5568a5b0ac6 0x21ac61684b70ec2 0x11d642388f311ce)) (q (w 0x1e5459b8b1d1b4d 0x1d8421384c78fee 0x34ac5de44278e56 0x1b1c6d84507a1e6) (w 0x1c9c392897f0cca 0x2cdc790839f068e 0x11d4213885312fa 0x3e6401c872b084a))))) (q (q (q (q (w 0x1e5412c820f02e2 0x141c3b1873d0ec2 0x16fc0528801032a 0x16f401f82770856) (w 0x32ec48644258b82 0x483422884550dd2 0x12dc489851f0f5a 0x236c0d98f0319fe)) (q (w 0x2124481891110da 0x141c3b18a5b084a 0x83c13b8f990072 0x29440082590b7a) (w 0x6542df85c1007e 0x1b1c77444258856 0x244c48686e31976 0xcdc1a3845108aa))) (q (q (w 0x6cc25b8a570f5a 0x240c488886d11b6 0xe452c88fd1092 0x16f413b81710e56) (w 0x200412c8f99041e 0x16fc2e0803f014a 0x1094119842b032a 0x131c3c58324884f)) (q (w 0xf14774445585b2 0x20ec1008a4307de 0x456c52b83370102 0x1cac01c8a5908aa) (w 0x83c2de827702e2 0x29440082591f32 0x6542df85c1007e 0x109c21282330856)))) (q (q (q (w 0x25f4532911a88ab 0x16f422a887710a6 0x10ac400820f04ee 0x16fc2e0803f014a) (w 0x109621384250466 0x11d488d87c71c9d 0x109c212884710d6 0x83c12c842b1002)) (q (w 0xfc052827702e2 0x16fc7cc80390b7a 0x3148d2403f8b82 0x16fc7cc85bd01ae) (w 0x1d8c52d8761155a 0x201c33b8ed6818b 0x3162de85c1018a 0xf3439283190325))) (q (q (w 0x7dc7879043217a 0x52447380811066 0x16f4395813b100e 0x5c601f85c10072) (w 0x5cc0c98f0b11b9 0x1c94189831907de 0x294476420f879a 0x2964325820f1b9a)) (q (w 0x290c6688fec841f 0x2374787882a84b3 0xfc47468826884b 0x89c21280a50796) (w 0x31440d88259041e 0x3140b88381033a 0x3e6401c85bd0e56 0x31601f85c10b7e))))))) (q (q (q (q (q (q (w 0xcc40b980b70325 0xf3439283130632 0x5c652c8f270c96 0x5c4821904d1795) (w 0x6c40e0881f1e1e 0x294425885313aa 0x83e249850282e3 0x1d8c5568a5b0ac6)) (q (w 0x52425b81710ec2 0x213c429884710be 0x170401c872b018a 0x16fc7cc85bd007e) (w 0x5c62498d00818b 0x16fc7cc83fb0189 0x2daa062c5c114f6 0x47b212cc0a50796))) (q (q (w 0x18cc65e835d0832 0xe452c82a70d72 0x99c897435d8e56 0xfc3958e2f06ba) (w 0x47b2133d1ed0072 0x99c84b835d99a2 0x16fc06283fb9c5e 0x1cac01c8a590b7a)) (q (w 0x99c84b40c5807e 0x29642de83fa84cf 0x16fc01f872b0072 0x10660de892687f7) (w 0x52479084c70f15 0x25fa212c85310be 0x298c0a484970c02 0x19dc20c89b905b2)))) (q (q (q (w 0x6f40c344198b7a 0x253448c880712b6 0xe439584250832 0x3e645a383fb160e) (w 0x17042de80c50b7e 0x1c920c3c5c114f6 0xf2c0fc83ef0c16 0xfc01c872b030e)) (q (w 0x17ba0c3c0c5063a 0x1b9c1b38db10efe 0xfbc393872504c2 0xfdc1e581f907e2) (w 0xfde01c85bd0e56 0xfee18e8df306e5 0x1b1433188890329 0x1cac01c8727030e))) (q (q (w 0x214c19f891c8833 0x106620c91ec884b 0x102c20888190c4d 0xe452c83fb0832) (w 0xfc1fb80c50e56 0x27321fdc1870d8e 0x19dc493885d1dae 0x16f42e0819514f6)) (q (w 0x3141fd8419873e 0xfee01f818707ee 0x1cac1fd84190e49 0xfc0c383f70072) (w 0x42062cd03018a 0xaa403b81310076 0x64c0cc800b016e 0x168c20b80cf02e6))))) (q (q (q (q (w 0x1d411b41878d9e 0xe452c81991cf2 0xfc06281f30e56 0xe45958726846f) (w 0x1c940c382670e56 0xe452c85bd0e4e 0x7cc2e085bf0e56 0x99a0c3c03f018a)) (q (w 0x1cac01c8a590b7a 0xfc0c383cf0b7e 0x24740e0883284cf 0x10c4134862087ef) (w 0x398c01d82390272 0x17bc5d18c43019e 0x44bc4a185490476 0x16fc33b91ed0876))) (q (q (w 0x1cac01c8a590b7a 0x61c1e780c503e6 0x61e0ca8267007e 0xbdc05e80b30321) (w 0x3d8c36582368473 0xf3482b80cd0e4a 0x16f42e0872b0456 0xfc06281f30072)) (q (w 0x8c45fc912e846f 0xdc46d84267880a 0x99c20e8ebb0cde 0x1c9c23e8a590b7a) (w 0x3140f985510bde 0xe439286c5007e 0xd7411b81870e56 0x19ba133c03f0072)))) (q (q (q (w 0xbde38d847d0ebe 0x36c491b8cfb0bf5 0x16f417b91ed0e56 0x8dc0c385510bde) (w 0xf3c06281f30072 0x18ca17bc03f04ce 0x99c1e782f70656 0x31411b81870aa2)) (q (w 0x1cac01c8a59007e 0x3cc48368396807f 0x1cac52c90330c96 0x304c1dd8f6b06fe) (w 0x19dc8f689d104fe 0xfc01c85c1032a 0x466c42940c58b7a 0x61e4b0891d12fe))) (q (q (w 0x1cac52c8c63225d 0x316062803f0072 0x8de45081b71101 0xe401f8cc30189) (w 0xfe5a98ca08073 0x2462062ceb70c45 0xd8c5c442678f0a 0xd76189920885ef)) (q (w 0xa442e843cf8e56 0x1f4c1f083df0ba6 0x1d844e487590f3e 0x2abc6914291874a) (w 0x38421fdc4b719fe 0x19fc27f441986ce 0x18ca213c7bb1496 0x2a1c1958d0d061e)))))) (q (q (q (q (q (w 0x1bf48cf432b9f7e 0x72443c442b8bee 0x11d621c84e088ab 0x2d22263ca0d0ee1) (w 0xa9c19544e1946e 0xcae1d88d5a854f 0x2282283c26b2025 0x143e49388390382)) (q (w 0x14b625b8ecb23e5 0x10722a3c6ad1b4d 0x424a2a6cd4f1c7e 0x5242b145598066) (w 0xe0442d456d896e 0x490a2c7c967113e 0xfdc44b45a38f4e 0x218477b88a487ef))) (q (q (w 0x176e4b689bf12fe 0x228476b838110b9 0x18060028e028703 0x218c45390ef172d) (w 0x2fc05d88748c17 0x189e1758b991f4e 0x3bc2319c5bf1591 0x34f231bc5bd146e)) (q (w 0x9fc70a464b8072 0x19fe1138b508cdf 0x18e2348c2431f29 0x1c3a135c44d04d6) (w 0x1802226c3dd0d16 0x19dc439468b81f6 0x1b8e19b8ae28d97 0x1a2634186890fb5)))) (q (q (q (w 0x1b9e0a8814f0fc1 0x5237ac4771049 0x40c0848da303aa 0x1d7e29e85ec8e2b) (w 0x77487f8e810359 0xf0c1e380108eff 0x32bc1c983348f0b 0x3146ec8005005e)) (q (w 0xe5465840c59d6e 0x9048de8dd9005e 0x9f46188dd88727 0x1e7631182b7005e) (w 0x187630e850d19b9 0x3ab23d6c35114c1 0xcb23e3c1e10b82 0x1f2c2ae432d83c2))) (q (q (w 0x3d461581a48fb7 0x10ac58a81768fc3 0x367a3f9c5f70dfa 0x77c61548118b8e) (w 0x171c08481ad035e 0x20960ef88109033 0xfc241dc5c71f31 0x7dc5cd484197fe)) (q (w 0x17a45cf8b54908f 0x21667e28ef290a3 0x57e383815f1839 0x1bb242fc3470645) (w 0x1cac13f8ddf176e 0x21963828cc490c3 0xa34025806904dd 0x2ab40c083890ac2))))) (q (q (q (q (w 0x142a025c7590f2a 0x1c145db40698a5e 0xd8c198426f84fe 0xcc636484f8851b) (w 0x342a285c3a70711 0xc1c536487d8e56 0x225607b8d909107 0x486a44fc4f72115)) (q (w 0x54c6a548a383e2 0x99467a48b78772 0x233e14f8f22918f 0x447225ec7b90979) (w 0x233c1cb47b983fe 0x233e12082af1e22 0x1362476c0a514fd 0x30940ce48f38f76))) (q (q (w 0x244633b884e9213 0x216a490cbdb01ad 0x21742df8c770ce6 0x24fe5238b489253) (w 0x256e1d38c57197d 0x12b249fc93f0409 0x11ec2df91b32046 0x259e39e8f2092c3)) (q (w 0x1eca4bcc3cd2415 0x8523d9c72b0772 0x341a4bec151029e 0x161453b499b8b0e) (w 0x47f4793499d8b06 0x114a4d3d0d511a2 0x1b0465b445399fa 0x7d412d83911b4a)))) (q (q (q (w 0xad41db901d0df6 0xfb466b82b30dea 0x1b0470941f5876e 0xb2c1638da50656) (w 0x7d61db86fb03ea 0xcae20284011341 0x1bec58a856f1341 0x15be4b783b71a96)) (q (w 0x59463b80390b91 0x1bd61db8d4b02da 0x17ec37a866f042d 0xe5c6ba832b0ade) (w 0xedc37d8e2304fe 0x9bc8f6456f83ea 0x15be1658da50ade 0x2bac1e7819f19d1))) (q (q (w 0x1cb491980390df6 0x1bec2b783ed07e2 0x226a1dbc3b7203a 0x2940fa83b704e2) (w 0xede07a844283eb 0x15be42e80df11e1 0x1bd65c391050ba1 0x25be42a80df1319)) (q (w 0x25bc2e886f513f5 0x206a37ac7c11462 0x206e4c5856f13f6 0x30ac51080b70225) (w 0x35a4c6c0a51f1a 0x183482547018e02 0x26ae06c83e48c1b 0x35a3afc5bf0ebd)))))))) (q (q (q (q (q (q (w 0xca40ce46a98d52 0x24f681e893c8653 0x26ce0a083ab1769 0x35a21ec43d0c41) (w 0x18bc21e49b9944e 0x14f467f8f98887b 0x14dc68449bf8a3e 0x34e47b58ffa8a6f)) (q (w 0x35a500c27f0e0a 0x8147dd4a2199da 0x40842df853f0c6e 0x6dc36582368c6f) (w 0x16fc31b4a2394fe 0x39545a0463789f6 0x372c32a8f8b044a 0x18e41348138944f))) (q (q (w 0x130c48c426b84d6 0x288e5118a7a8987 0x23ce07588f30fa5 0x39fc84b82e117ed) (w 0x9043e782111faa 0x16f475584770c4e 0x47b489785f70e56 0x362c34e86908f9f)) (q (w 0x11dc39580051f4e 0x104c4fa469d8bee 0x3aac38f830d128a 0x3a5c11d85f70e56) (w 0x31e2517c4771faa 0xac3068a4784ea 0x3f5411d85f7145e 0xa7463c4a2f88ee)))) (q (q (q (w 0x104c6e58945061a 0x1cac5178bd90822 0x11dc7ea823b0bee 0x2f642088654928b) (w 0x1cac2de803908ee 0x349432a4a2f8bee 0x29962fb872b1d56 0xafc6e08a2f1d2e)) (q (w 0x25142748fa70016 0x11dc34e8fd50476 0x1cac2de8eab0072 0x3aac7fc44e98bee) (w 0x1f3c274872b0b7a 0x2ae2274d1ed225e 0x29641538aa50c62 0x11dc39586b90aca))) (q (q (w 0x35c47108ee8854f 0x3b123e7d0671da2 0x43544d381bf1cf6 0x6c485f88e51bca) (w 0x76400a48e58b96 0xb3c65c49459162 0x28be28f84fe934f 0x17c715806320a5)) (q (w 0x2966253840108c2 0x2a0616682c9142d 0x177401c84e916d9 0x194c8f64a879cc6) (w 0x34343958369210a 0x11cc23e82650bba 0x11f65438445095a 0xe433f84e90da1))))) (q (q (q (q (w 0x333c18b9096954b 0x3e6c5528e8515f2 0xe42de85c10e56 0x398c2ee8d0d0b7e) (w 0x11f623e8a8704ca 0x3c2401c84e916b1 0x4e2543ce630bba 0x1b4418c8133004e)) (q (w 0x3c245438cfb09d2 0x17842ee80391f36 0x1d5c15940279cc6 0x11f42ee8d0d177e) (w 0x9e013837106d2 0x2d042fe8f9f1dc5 0x44bc67d80270dca 0x11f62df83690bba))) (q (q (w 0x13e426b90090021 0x9c68685d908fa 0x17748978cfb0b7a 0x478223ec5bf06d2) (w 0x3c00984011c86 0x1d5e39584050012 0x48dc75282a31ced 0x16f46d8872b1c86)) (q (w 0x2a1c30b905c950f 0x13dc37591ed1b62 0xda43ab841d08fa 0x12a468685bf0b7a) (w 0x33ec0138195094e 0x36c223ec5dd225e 0x44bc67d85bd1f3e 0x1d5e8f680270bba)))) (q (q (q (w 0x1b2456c8a891c55 0x11f47cd87570456 0x177468680390e56 0x9e2748027032a) (w 0x44921c0c381124d 0x16fc108447d8b7e 0x17f413a86668eaf 0x12b4239847d0eae)) (q (w 0x1b441348b5d06e6 0x1774686872b16da 0x13a401c8cc9004e 0x20c41b944739cc6) (w 0x2db2333c5bf0b82 0x13a42ee82691cc6 0x2aec5ac47578072 0x33242ee82711cc6))) (q (q (w 0x1d5c1b986670072 0x9c2ee8d0d08e6 0xa6442c447389d2 0x23fc7b388728eaf) (w 0x224c4af884f11c6 0x178468687ce9063 0x11ce23987cf8bba 0x291242ccab71d49)) (q (w 0x216472185fb04ea 0x8941b991ed0592 0x9c2f085bd0e56 0x21663e7847309d2) (w 0x224e2df923f0bf5 0x984449865523d9 0x2164333826904b6 0x332423984a70f9e)))))) (q (q (q (q (w 0xe42de872b09d2 0x11ce01385dd1a1a 0x2202333c67b1361 0x21744bd88f10a82) (w 0x19dc2a0c8a1137a 0x12bc26b80bf0326 0x47b44f88e2b09f2 0x1cac0ca8ad909d2)) (q (w 0x17842ec80390b7a 0xc3c188822b1a1a 0x170401385bf06ae 0x135e2ee84730626) (w 0x2d748f68d491c6d 0x8ac01c85bd0cfe 0xc4c375844506ce 0x11ce26b85dd08e6))) (q (q (w 0x16f48f6865b1c6d 0x185c4fb44d78072 0x135c2fe85fb09f3 0x135e2ee84730de2) (w 0x34dc1a682930439 0x16341ef870f07c2 0xb4c1d388170f3e 0x6f425b87611392)) (q (w 0xe0476b890f01b6 0x249c42e897b1196 0x404433b8a7b137a 0xe42df84d71f32) (w 0x1bbc35580270b82 0x35c0ca85dd08e6 0xc5c86d40278b7a 0xfcc5af83ef053e)))) (q (q (q (w 0x11cc37785e1004e 0x9e27481950bba 0x19dc0ca85c11b71 0xa4e33b8194843b) (w 0x207a10ec21d0329 0x210a239c823037a 0x11ce23981d30382 0x2ab452d820f2405)) (q (w 0x20ba107c7610ec6 0x291c71b44d79c1a 0x177601c85bd23da 0x1c3e0a483a7070d) (w 0x9b44878ed70a15 0x44444938653153a 0x220452c80cf243a 0x1f2c6238c5910ba))) (q (w 0x1ff43fd87430f82 0x35c77684b70d26 0x25a44bd89bd1376 0x38ac33b8c5f23da) (w 0x177420285f10c0e 0x874253819504ee 0x1cac2ec85e1004e 0x9e01c85bf0b7a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,145656971797817566969107077688709546737681),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1324114368224616471),(18,1282437145588709876344517400990511179273355296),(19,15101321425),(21,9187577560622870315190),(28,16980386015),(31,40213832673680816874031095290604888258),(36,2535548817783202240660741470543901),(37,567608602161276519391595796357003050434577),(42,6368939089060312379133258705018920),(43,277328793864097631546246447120),(50,1053953925718565030),(52,12618117929805699014681),(56,58337054090517623562469515),(63,118208171548817),(67,23576488605835282576654342),(73,53198934889711963091337350),(76,284754017687187851874803073046),(77,4564057202517696902927929792733329),(79,106115489833105),(80,708186330525489717430808944659),(82,1581239),(86,8670987650769452613770),(98,75869024445398830084874406),(104,4503239689706928515274841466798220),(107,1982578),(110,1013426478417846350),(130,968374535333167216),(138,7195099482442398113937),(141,58654213782778251633642296189116481565),(147,616562149832799962598647005329),(150,1013416031379857553),(165,73148240181321486027882666),(166,1825580289944514897476308764278790),(175,986394433817034909),(183,878304192523108507),(184,103367400738063698075705419),(185,4462669911486872350414054800654482),(186,1126021967399051459),(188,5111711971772808855189187672096916),(193,8154397715624180719752),(195,931005870987166365753912754266),(196,626472924181688086187300266137),(198,66801121396443998319747208),(202,15101321294),(245,76472970819351583290286225),(250,139102583791803),(257,9335174021313803460781),(258,133605495619799),(260,80273610948643),(262,32040223802813787805122570),(263,710612342524821478048868286486),(264,8523413693229826498733),(265,873790146729820294),(266,873792345753075846),(267,873796743799586950),(268,124804368777350),(270,15101321360),(271,873791246241448070),(272,873793445264703622),(273,873797843311214726),(280,107214464712872),(282,1324114368224616454),(283,711654510548230177),(284,599229476797202399425694245004),(286,864776895597092923),(291,1035927981128999046),(296,239478555724302879372056982676053456799775627191435274),(297,277330306866150144393750085666),(298,871585958027008451779867836448),(300,76473708544979550105477272),(303,136354945843369),(307,864778000074915873),(309,74961997971732838896312468),(311,134705946517685),(315,15101321246),(321,1058449279075737739),(322,1053944578930204810),(326,1121496924475826326),(328,390660774542806199975480254115423709274138),(329,15101321329),(334,130304208887976),(339,76473745663675720869339316),(344,1049465722005487786),(349,7870367244415686452791706793541649),(350,123616834470152191827386402),(351,73450914551757489952891018),(352,37783396492999085485949016),(360,1013430876934234265),(361,27808651527870649867649046),(365,36272091640008663909163026),(372,1121499123901980838),(376,76472970819354333613318338),(377,1089973376620331187),(378,1089971177462849682),(379,1121523313090437255),(380,1089973376620322967),(382,75263934179643328942039193),(385,1008909131472306209),(404,3914940843157395123115444261830678),(405,15772180667),(406,123705729720474),(408,75263749811297729922900116),(413,123617129618052973334986786),(421,10201194520),(423,11806461178465904492561),(425,1121523313359126711),(428,106115221422225),(429,123708011643025),(430,1139548159443673269),(443,1116998273120780440),(445,5111781296717240300404234865836184),(448,708167596012793995239099334743),(457,73148535500382694821781663),(458,999901932754821270),(468,6369414459848823588067810228781066),(471,2535585955985303265378411156332566),(475,4239521313466557398395497812738183),(487,1139533316036698293),(491,9298023808193999020188),(498,1245208),(506,80273610948675),(507,8043645194136902647841),(509,284754017687192385712879280150),(510,9261233907786281304210),(513,73449143448125039587704966),(516,14942313105852063088706),(519,864778000343892001),(524,1121502422638174368),(525,12282380438),(530,8043645190834743615543),(531,1022573837773095336522956595222),(532,194620672491619),(533,1094503917570711699),(536,117661167575174),(537,69521647356570215791648968),(539,616563056637872149712663191697),(541,1004422575752052904),(542,1121523315372531878),(543,127008761258150),(545,517519691585273118271856623762),(550,7708107968795989421022639869624376),(551,65289669010057027776749704),(553,626472622208496603462660202668),(554,8264843959344669401113),(556,12175328513094859710474),(560,119860459298954),(561,5071174398127919812001342900322442),(568,279803768724115271212572344337),(569,711652313672458273),(570,136128400686889749762659555718424179056646),(571,16309280983),(572,111611974221965),(574,69823878811474970180681896),(576,129207449002171),(578,16913375373),(581,12986944727638216368160),(589,12987052816778052313120),(590,864778000343957537),(592,15033565265),(600,14942159955973048975366),(604,8412728726838417309849),(606,1010262439420710375717817466898),(607,878288799226003489),(608,8191327264458348617875),(609,864776895596863519),(610,626466576730713201534865498259),(611,73450914385104508235628678),(612,1035948325248360595),(613,544751652661596248284513599521),(615,1089990970954121427),(616,9335065932722649694272),(617,619043167846117597221368316050),(618,1089990970819895442),(619,1179664),(620,1540279456911450134),(621,921139219441970303187357696050),(623,6715331001493094449206),(624,564568668182836512899311280273),(625,57128423450335020332531856),(628,16309297375),(630,1135043461780512846),(631,623997044361362731071933178036),(632,455616342022563348727372857480),(636,1058474021040709819),(638,1026926829993599111),(642,1134992873239355453),(643,128102769434758),(646,14564253847),(647,864777999538323489),(648,1008911880116879393),(650,67103352950441143818174599),(652,8264852999535111446559),(654,12618009843414642122777),(662,299616249518986732075724759071),(665,9187505475537820057768),(667,626472923923357113459729170613),(672,623987672972327153182689853522),(675,916113412467674390415538610231),(676,626470808561485763232178651289),(677,9187505488733100589209),(678,73450914551760238665105602),(683,614086269754220188250242482320),(684,65288156192370657376477319),(690,1099011914909606109),(693,9335174031210683621558),(694,104576326557677776622018591),(695,819738702582046743),(703,67706967156870089911959585),(711,708172432527603088907829780506),(714,168796671290074395025922142542957067337753),(716,8929282601297611768013),(719,626472924034073614946819129525),(720,8412710713539151020189),(721,15975938816553603498016),(725,564568668182813981154997411985),(727,8301958157414907936913),(729,8302034751047320739985),(731,1058470172212830381),(743,8966144543904526303386),(749,6937198175856412664564704217071704),(751,12483174458),(754,9335146982671662686342),(755,1013431976446304413),(761,2031736),(762,999917329071677587),(764,15705358563),(765,16242229475),(766,16242262243),(768,1089973376687194247),(769,68917073752772812697968785),(773,5801393134317497642352485331558432),(774,134702188298408),(776,4464575984432851640345),(777,13651613032275862511698),(778,864776897878794299),(781,2332739577330310856690096788619295),(782,5050894465311299227867765609267351),(787,75566829861467523177210039),(788,37782916774043986778521632),(789,13282160193960348811304),(790,13282196222757367775272),(793,1013428127618302105),(794,1121515067961319577),(795,601707776166420576360981536913),(796,136355079848104),(802,37781108803955435071840278),(805,9335079445720152088721),(810,76171551066228664659706028),(811,1139534415615557660),(813,129207784399021),(814,2535581007851665260734022372622370),(815,106115221422141),(816,14905473674646081077292),(819,15704391759),(820,1139533315029967005),(821,1135037413930041489),(822,999905230819926155),(823,129208119943303),(824,138554371571884),(828,128658297274458),(831,105565264421008),(834,36574175444400737622622240),(835,41210571096637259610190926189960413270),(836,37783101264017565484982304),(837,1089973376687218823),(840,136354945843335),(843,9335065932722649645114),(846,601709892007997357694955995271),(847,4381495708741934918596408827347078),(848,8227950487142316875806),(852,1126024165750882418),(857,9187491965288492294297),(858,2515308503280075497729613917339700),(859,10884029392041627942946),(863,9335147005214604058805),(869,10469908508),(870,75567014414489848808702132),(871,1117027414004367540),(872,1135041812513849524),(873,1135043461982617780),(881,3752530530693246216296961308573718),(883,9150301219222755262584),(884,837768498281513018),(889,7674750846158937096327),(890,4783839275638804109448775151128579016325783584),(896,16845856882),(900,76171587955210463672459450),(903,94905288935630121780789279),(906,64985629549024475609833505),(911,614091710400100373839918563496),(912,1139548161054572717),(919,14351864145614343323654),(920,13651153631026661179442),(921,14499438098204019736582),(922,14315123789751604543522),(923,15089733908562725388294),(924,1139544861915488429),(925,999886538988003475),(926,3449143),(927,3481969),(928,3514655),(929,3547451),(930,13688047119174080364604),(931,76171551124784806201032882),(932,3547409),(934,4612122915974116999197),(935,3318037),(936,3514649),(937,3547417),(938,1008911880117420065),(939,9187505475536880492704),(940,3416349),(941,3514653),(942,1116998272919207993),(943,1121520016703488160),(946,1121530462063755417),(947,3547423),(948,3187043),(949,73751411801025943633633433),(950,15772000422),(951,76169447916704787734986908),(952,129205167079578),(953,96723363592960381469196320),(954,710652844971044110869247524896),(955,1765467131706925062),(957,68917073721255315042222240),(959,67103315962349363724951686),(961,12618009843415447429145),(962,8412584596254762442899),(963,711649014735487006),(964,2892087),(966,29319845686869884500394006),(968,3547447),(969,3383611),(970,3416379),(973,14020088512500852293692),(974,69823804884867294745059479),(979,3547457),(980,986376289995923603),(981,4564091871487704361947860422541448),(982,309521584070549423609721593878),(983,106114483200153),(984,15052993570294320398402),(985,8228090129521117946003),(986,3187019),(987,1008911880251637793),(988,564568668182777957857818583193),(989,3383639),(991,284755528881373903497283764246),(992,3514711),(994,7969808679346279465096),(995,1013410532143898771),(997,3514715),(1000,80273610948720),(1005,1932094823784398922),(1006,702641815480746012),(1008,65893320078456071998611591),(1010,8276139231400080858977336694308914),(1012,75565981279710536294424733),(1014,1441245343609454624),(1015,1053941280395296847),(1016,9335079445721964413122),(1017,73450914551754739026198683),(1018,8191075032089131925651),(1019,3416435),(1020,3449203),(1024,963870386419859479),(1025,1053922586415644778),(1027,981886983951990811),(1028,36574286124867380446691360),(1029,287236849089221411937397956634),(1030,309521584070549424160954171448),(1032,968361891486474387),(1033,11585118278274758623261),(1035,3416445),(1036,8043748796172604792967),(1037,37222805897928568520630582733133504544),(1038,3383667),(1042,968380033428332691),(1048,623978001565770236149292228686),(1053,14966579286),(1056,8412584595155787710617),(1058,1008911880251736097),(1059,68917073752784360053121169),(1064,5050884559977448767558421291729041),(1071,11437526291493953937430),(1072,9187537022178104402101),(1074,73148682903179255057121450),(1076,1026919683100868776),(1079,1013429227600052344),(1082,1094477526070411414),(1086,9335174020214560358581),(1089,1040433231030558870),(1092,116561924390991),(1093,9150449851754554531870),(1098,1040432681274564761),(1101,9335142475223409205418),(1103,606662256222175263997708968090),(1105,106114214764697),(1109,819735405792378934),(1111,837749804301860922),(1112,864771402066083904),(1113,11806208973589243494429),(1114,4464634531228745654297),(1115,1058448728917270685),(1117,80273610948686),(1118,846818694760842776950768074774),(1120,981864992377716826),(1122,1008886590141939808),(1123,127006882013353),(1124,999887088878067851),(1126,1022417731398590602),(1127,75566387144096309264662698),(1128,106114483200145),(1130,134706416558269),(1132,1135006073687965820),(1138,9187347830307059146785),(1142,1499200),(1145,13023797680640209903647),(1149,127008761258119),(1152,75566054927062595414474899),(1156,389297982911288827668288268795826355191814),(1157,15436562490),(1160,10201473048),(1168,15772401778),(1169,15436611648),(1172,1013428126208950296),(1177,1277980),(1181,98967859069096),(1182,15570853990),(1183,73450656270317760542286018),(1186,58033826439365945212018721),(1188,1134987379708313724),(1197,7708108006276379231926934898696224),(1200,75264561508573768171790480),(1201,4543799557756877142689200296312854),(1202,8486466127797655748697),(1203,15532676456459941634070),(1205,842260551895662620),(1207,56829405717592269223790770980137918519),(1210,869293695673106577),(1212,67708000341195045775777949),(1214,7158106903557298151558),(1219,70125962426643834552836167),(1222,557138912031665881535650955416),(1225,990912328639144095),(1226,1004401684494221471),(1228,122606217510990),(1229,309514329630111447007919161370),(1230,117269494288334069109948482),(1232,129207784521915),(1234,100617461899411),(1235,1121502420826005649),(1237,83566574952471),(1238,16644882552),(1239,16913318012),(1241,309519769833269771526138683421),(1244,9335178538107167719538),(1247,103372345069028722682322966),(1248,8191178614880561422481),(1250,1884273),(1251,1026942225639678146),(1252,3383583),(1253,2629919),(1254,2398346975798534291481),(1255,11437373169657520209951),(1256,12550856816),(1257,1117015863091658841),(1258,10551947470165694996502),(1259,9335110969819709972653),(1260,3449209),(1261,1008911880251097121),(1262,8264979067335235330075),(1263,1008911879848984609),(1264,8412692696941886718105),(1265,29319698112917294823981078),(1266,36574286124865180886564896),(1267,12654903332112488210463),(1268,8117283551094550700171),(1269,873798945171775626),(1270,1058448728715944075),(1271,33853022344527157685223464),(1273,1059731987518848873676346228762),(1274,9150625517433353994438),(1275,15772115110),(1276,101167351931015),(1277,981870488190722141),(1278,86441553801713007995387935),(1279,1876047),(1280,1117021912754765944),(1281,828762947153240211),(1282,999887088878035079),(1283,12987016787981636935697),(1284,1917158),(1285,846816881224440323224990384150),(1286,8965991420966902775942),(1287,123705729663121),(1288,11437526296992653131814),(1289,11806479192865622130736),(1290,109962371203209),(1291,125356406571176),(1292,75868507909532171591950481),(1293,2629947),(1294,1445688469694595114),(1295,309514328670813196232205615135),(1296,842266599142613106),(1297,105563720744993),(1298,1121523864993988761),(1299,343046169261793733139993235098508784304273),(1300,1013424278857834649),(1301,9335079428127496331421),(1302,999917325514956953),(1303,1540350375411466262),(1304,3514721),(1305,299610809352780439751368302624),(1306,1445708812874547232),(1307,1013431975439179921),(1308,3383643),(1309,29319845736440270149992480),(1310,12802558334100885135386),(1311,2580767),(1312,37783211917454912755327005),(1313,9335178522163108225184),(1314,127005875372202),(1315,1135036313882058925),(1316,29319845722916825407553568),(1317,3383607),(1318,309521584070535900715876286496),(1319,1670871199909281824),(1320,2629943),(1321,19647073926779507122053142),(1322,12654984380961251581974),(1323,16926990787607296603275286),(1325,3449175),(1326,1292580927314640918),(1327,26599578080260235488083990),(1328,309521584070549423609117614102),(1329,26296202859679909463449626),(1330,5111781311830621047208547242786988),(1331,11812577419),(1332,106114483224733),(1333,139101174341792),(1334,127005875388566),(1335,9150593984536427307062),(1336,2892119),(1337,999901932352168075),(1338,69823878671839741628178578),(1339,14315123807345938333762),(1340,139105000005820),(1341,1294366),(1342,12885827648),(1343,1572928),(1344,125356406612113),(1345,129208119943351),(1346,1013412731167121555),(1349,1139539913509134509),(1350,68916852234211894783967389),(1351,1004406083547447435),(1352,8264983612170240573536),(1353,56825306493165181198278796),(1354,842260551895662682),(1355,129205167063206),(1356,999901932284985483),(1357,122060220686486),(1358,129758144315579),(1359,118209782218911),(1360,2580791),(1361,18136064257745605194104854),(1363,1094504467595583658),(1364,16980361435),(1365,15503646896),(1366,3416411),(1368,12765664863547799822362),(1372,1044962122311344342),(1373,15503646890),(1374,15436333086),(1375,1135009371148263485),(1377,15503745190),(1378,76473782525626574523875516),(1381,12550799499),(1382,123705729695889),(1383,11806461178467179749408),(1385,16711983288),(1386,1135030266030686301),(1387,1126029113016426669),(1389,1359921),(1390,3039553),(1391,1116998273120780461),(1392,37783211921949165929889821),(1393,2332704912893443004169322554933270),(1394,3039543),(1396,9298010295746184970396),(1397,1126002723596443802),(1398,12550774929),(1399,10469629980),(1400,623968930305139101836910133274),(1401,571983612040409045366091284506),(1403,11806208973589243486237),(1405,455612715245090992391564951686),(1406,8265127720761850642528),(1408,11812282503),(1409,128655344058506),(1410,126456052400279),(1412,37781330205425513064038426),(1413,122060489023623),(1414,11585073224686030372890),(1415,999917325447807123),(1416,999899733261762707),(1417,37783396492986988307603485),(1418,1126029114626760843),(1419,770066411365351035276938838048),(1420,1414162721943117850),(1421,15772115120),(1423,34758831188952601950732314),(1424,8412584595705207955609),(1425,1116999922856960055),(1426,309519768837001462063827255318),(1427,1139548160517701813),(1430,12684992682),(1431,1548461),(1432,1392809),(1433,262466865186225991416331452422),(1434,128655344058523),(1435,11585073225236054728730),(1436,1103514963975757970),(1437,15503532177),(1438,6510223377),(1439,1126021967331745946),(1442,14020088508102268911676),(1445,7084252354570109820987),(1446,4624936620792319960538468557439124),(1447,11812429963),(1449,8412728726839155589314),(1450,9187505493132019597506),(1451,564567761451555793583522513031),(1452,76171514204267913521299656),(1453,13872496542762007986201),(1455,1121515067424448672),(1456,15771943051),(1457,106115422724241),(1458,106115020226720),(1459,1855551773201891388),(1460,68917073721255861844885649),(1461,74960522106096258303393944),(1462,9298280542513307254996),(1463,120407261962379),(1464,1094477526070509718),(1465,1013431976446238880),(1466,74961702850856956909060248),(1467,1094477526070542490),(1468,8228117154419229171866),(1469,106115221528736),(1470,1013431976714641568),(1471,76473782579687914410311897),(1473,1013431972620615825),(1474,477896845173195353846318374943),(1475,12987016787981636993041),(1477,9150269686871960772624),(1478,136905573990569),(1479,999917328870744214),(1480,1400655221998616608),(1481,9224398960386234376331),(1482,9224371956382669840538),(1483,10551929440923711389721),(1484,1094498968359362743),(1487,8302034753246612430993),(1488,2028466290842674116885172300431366),(1489,127007620407462),(1490,1292566082363932698),(1491,262474119589653374185372729350),(1492,9187491980683735875734),(1493,309514329630138468605683433504),(1494,7674741838960152158348),(1495,29319698144468883111936022),(1496,869298094524833945),(1497,1094478076094898330),(1500,26599578080272879938953242),(1501,10551803340134145040406),(1502,711654513233231905),(1503,1026919682899542184),(1504,12765709902292852490266),(1505,75264192600714991256404137),(1506,29319845736440270149648410),(1507,999917325514956935),(1508,999886538719543441),(1509,779210706667053190),(1510,716157013416132753),(1511,1544765462205054998),(1512,16926990841650492131721238),(1513,7453250304037310570635),(1514,1139516820946149533),(1515,869297544769020057),(1518,1589788262728417302),(1519,999917878962176135),(1520,8458383848191200402402953375744026),(1521,1013416031648391321),(1522,1544764912113598486),(1523,3579082731498452025370),(1524,109413756493959),(1525,9187519003930700210345),(1526,1562802403186180128),(1527,10551929453568162258970),(1528,12282306710),(1530,116010826260627),(1532,1121523315976634537),(1533,8929264587446643253417),(1534,9224493566767821938869),(1536,96718677800160054364004384),(1537,999905230819893398),(1539,1139534415279677597),(1540,86744892187379471762055193),(1541,9224493566766748197045),(1542,12765561280205473407007),(1543,309519770017737215563648335942),(1544,29319845722928921377816598),(1545,626470808118727856323151970474),(1547,999899733328912537),(1549,8043492068451037167649),(1551,8412584594056007590023),(1552,837756402579128347),(1553,101167352135815),(1555,118209782210714),(1556,130304208928936),(1559,75264635322574957228515506),(1561,4612208486017445355549),(1562,1044962122311319752),(1564,940939013525403965817992208413),(1565,1292568831210225696),(1566,284744042757759830836367278102),(1567,9298285042264241316042),(1568,284755528844466903999347687453),(1569,5132063721132041249219137427275970),(1570,7674534665130150518817),(1571,12618117929806504124441),(1572,344407298161287724538416036308078697906198),(1574,999899733328912519),(1575,7626953570371634206016490371997718),(1577,123709487833241),(1578,269902967976462551764787347462),(1580,12765709898993713274909),(1581,1008927827197239452),(1582,3039579),(1583,1990883),(1584,29319808829428677921341469),(1586,12986944727638820380743),(1587,37783175050993312446734415),(1588,16778977439),(1589,9335079443521531822237),(1590,118208238706841),(1591,129207784661131),(1592,11806461196059701379097),(1594,1558361479949549659),(1595,15772401851),(1596,1135036313882058922),(1597,623996742166823858302160109778),(1598,12987070831177367224352),(1599,1585320401054588960),(1601,15772377247),(1602,16779010263),(1603,15772377303),(1604,8412584596254762442891),(1605,15772401883),(1606,37783211944481459865616416),(1607,37783211944482009621430304),(1608,1139516821147566234),(1610,75566792792319196128297106),(1611,66496823744058005826723980),(1612,619043167846122103570580537546),(1613,7158165463545855164550),(1614,8302034753247283683488),(1615,8929224050653896777929),(1616,73148535482366097423524041),(1617,1666466566462398514),(1618,8043645194137707954209),(1619,534854176828936409132123234440),(1620,999886538988011665),(1621,120407261962394),(1622,120407261962397),(1623,8929061901822569136274),(1624,8929264565456209174663),(1625,999887088878035091),(1626,1441253589946597408),(1628,1121502421899804825),(1631,11806479192865622130720),(1632,11806479192865622065184),(1634,75566792796825545340256426),(1635,3579060207452397232153),(1636,1135044011537080521),(1637,842273746773524627),(1638,1121529912375042229),(1640,1139539913106366621),(1641,16980467934),(1642,995394484165582994),(1643,12953542829),(1644,1116998272918880313),(1645,86441553675610017862246425),(1646,75264192533143952200892568),(1647,8670992149968684671127),(1648,1121529911972421813),(1649,6494033124652764766344),(1650,86868935434257),(1653,9224493566767822184658),(1655,1121530463137759433),(1656,12987052816778589241376),(1659,35063091916325800731099158),(1660,1139535512979595432),(1661,1121523315305160857),(1663,12618090910408166268950),(1664,12618090910408166268998),(1665,1523770),(1666,8191178615430451511443),(1668,1139547609419415733),(1669,9335178538107838890165),(1671,626472923923402159352547131552),(1672,8966135555948537143477),(1674,2332704912893443004169322554933273),(1675,34758831188952051053969430),(1676,1121523315305357481),(1677,1126020315916681355),(1678,623997044361322215168565248160),(1679,1135041812513890484),(1680,136355079987377),(1681,12765561280206010277917),(1684,9297978754048064987190),(1685,12953370769),(1686,127008761004201),(1687,8302034753247350628509),(1688,37783396411922745173434393),(1689,123615100291544634567647238),(1690,8412728729037172129949),(1692,1126002723327918234),(1693,309502843506551433487194472470),(1695,12214460470),(1696,1490998),(1697,29319808829438021958082586),(1698,100065222246431),(1699,60147638590542702428028950),(1701,129205234262170),(1702,129205234262043),(1704,999886538786676883),(1705,981904030141407378),(1706,126456052400262),(1710,113643491624268673533354039),(1711,106114214731921),(1712,1139516820744831129),(1713,106115020071065),(1715,8264843959346414444571),(1716,8117414157133615882380),(1717,1139548159443607725),(1718,1049465169229701254),(1719,1121529913046163637),(1720,12953428128),(1721,127005405561001),(1722,1126003273486385299),(1723,544755278406032920444406988938),(1724,869296444452053046),(1725,1392679),(1726,711654512695975969),(1727,626466576841461225469494444186),(1728,13651113095330338922551),(1729,571996609764109550677930729494),(1730,9298276025714439290973),(1731,67707778714526292569571424),(1732,873796744135131270),(1733,75566829861463123251609746),(1734,8486502191235264069766),(1735,9224462010781151740043),(1736,127005942538390),(1737,106662426919046),(1738,8191075032089131925643),(1739,8043645190835213647905),(1740,554664240915659590130463752288),(1741,999917325514956947),(1742,11806208973588706598929),(1744,75564136312516954435280947),(1745,968361341193633816),(1747,111829918476942290041921591),(1749,11437499272096421175334),(1750,1445686270402904102),(1751,1139539913039519931),(1752,8670974137219241312424),(1753,12282314887),(1754,963870386017198219),(1755,7158165463547197513866),(1757,837756402579406875),(1758,810742502202261534),(1759,12617969311018801094687),(1761,16643981391),(1762,15033311328),(1763,1835104),(1764,12987070831177165439005),(1766,864790096045736000),(1767,100617260572807),(1768,999901932284960791),(1769,6936818044361583542419),(1770,137451504246938),(1772,1040455773099180166),(1773,1094503917638443174),(1774,37783212025546253091168285),(1775,1126002723596443818),(1777,1042415336882693115867868577814),(1778,106114483200033),(1779,995415378779332754),(1780,65289410570967669760229511),(1781,102266192576650),(1782,129204227285131),(1783,139103993348269),(1784,12416581801),(1785,1515689),(1787,1013431972620607638),(1788,123705729687702),(1790,8265123232005697019962),(1791,118208171557011),(1792,67103315912809767085621382),(1794,1058470171877269642),(1795,118208238706823),(1796,1135026963334570077),(1797,1116971880478941265),(1798,9664323600),(1799,53199082463666751790989448),(1802,15503540359),(1803,12765583798203610259485),(1804,1135026959375114318),(1805,129205166858375),(1806,1135028616763613340),(1807,76170628670473784838586524),(1809,9335178535359999344812),(1810,9224407989576258773170),(1811,15503589511),(1812,9261310487122358526118),(1813,8412728724089973784721),(1814,11812397191),(1816,12987016787981905813536),(1817,65289410557456870878118033),(1818,12685017261),(1819,76170997623372407459422380),(1820,9335178538108778414261),(1821,8191178614880561406087),(1822,8265010639266368323617),(1825,9224430507025579278504),(1826,9224493566768426270901),(1827,8412566580757278294173),(1828,75264155684704996470218931),(1829,122601586933790),(1830,284753715308100463677694885914),(1833,9664323615),(1835,9224371956378910826579),(1836,1117015867252736089),(1838,129207515447408),(1839,8670969575337510789149),(1840,118208238706838),(1841,14295900304),(1842,963853889651286094),(1843,1121515066753458342),(1844,37783212025555599678210098),(1845,8634085150470546735193),(1846,626465670110090427011580559513),(1848,37389040611228483354066910387989774470),(1849,15772025005),(1850,7121294485151041167390),(1851,15772024971),(1854,34760233285634986286137366),(1855,1908905),(1859,12765583798204147130397),(1860,9187478466036227055766),(1861,340320254482900294582077290521904299606169),(1863,619045284241137240859051901108),(1864,65288783476248604570755208),(1865,65287861012938631364616327),(1866,1008925627905581208),(1868,75567051298966948011393192),(1869,1134986279256858705),(1870,702640713217220636),(1872,9150296712868308394014),(1875,1008892085954682913),(1876,53199119357155449502834823),(1877,137454725931226),(1879,36574286205931623916429337),(1880,1094475325906346131),(1881,1121530462734835865),(1882,7084252339176946802713),(1884,1117019716348870822),(1886,792721506018967691),(1887,869295895300268189),(1888,7158165463546727645322),(1889,873798943695364234),(1891,11621863147636018077725),(1894,9298285042264240914602),(1895,9187577550726460014753),(1896,125357279051953),(1897,1116991675178483832),(1898,1139534413736353945),(1899,981886980864598043),(1901,2072827),(1902,8265010643114659086369),(1905,124806650757288),(1906,1117019716348993704),(1907,8412557571359201657000),(1908,1026919682631073959),(1910,1135040155125457008),(1914,619035913590084008211354206364),(1917,9187505475537685840044),(1919,1008911880251703329),(1920,76473708765686720051503284),(1921,103367622207080622914215958),(1924,136903225057464),(1926,9298285042264240955562),(1928,127005942538418),(1930,73450914551752539801723014),(1931,1058472918978617513),(1932,9298280542513239957673),(1933,8302034751046783672473),(1935,1040455773099319430),(1936,11437499272096421175318),(1938,1121521114201645228),(1940,76473561128674390548431036),(1941,1053941280395296874),(1942,100616656593046),(1944,1026919682631098536),(1945,122601586999374),(1946,98967590600782),(1947,828762948898177171),(1949,1139516821147631786),(1951,128658297012282),(1954,1035927981665919110),(1955,11811512359),(1956,1008905284121591904),(1957,702645114417979425),(1958,15704997946),(1960,15704719384),(1961,16644915320),(1962,15705309280),(1966,284755528844462396549617623062),(1970,11437373169657520111647),(1971,37783174879836731571675161),(1972,869297544030838929),(1973,15772115113),(1974,1139544311555645621),(1975,65289927079803932852248712),(1976,999886538786676871),(1978,1135044560823271594),(1980,41875225666782005104206695762565955729),(1982,106115489857681),(1983,284752808613717738307371589654),(1985,1121498023584800846),(1986,1099011913835569335),(1988,130307631538349),(1991,720663361889706119),(1992,6863017558368784269427),(1993,69823878671839741963722898),(1994,136354945843366),(1996,1753174),(1997,1121530462734844057),(1998,1121529913650503849),(1999,15772000401),(2000,1099011915513651410),(2001,9224362949183415074843),(2002,87421711753363),(2004,15503589545),(2006,1499303),(2007,50478224155869445255217178),(2008,1121502422235340957),(2010,117570471175457090184601610),(2011,9224385467731911786650),(2012,564568668109027014758045581457),(2013,68917073752787108832157841),(2016,11843327642267988451354),(2017,9664593951),(2019,616563056637872157412197679264),(2020,616563056637872157411526312093),(2021,19647258443769736931442730),(2022,73753441132048326315131060),(2024,1121530462734917785),(2025,571983611118188938019704406047),(2026,8966176092743229816966),(2027,1126029113016328365),(2028,1139548160517415093),(2030,65289410679054060817121425),(2031,103916131229862),(2032,15772426459),(2034,96722588789159843437436960),(2035,129208119910573),(2036,1089973376754573481),(2038,15705047104),(2040,9298276025712023183453),(2041,12987052816778924843040),(2042,13651113095329869389874),(2043,5608458770086332391440),(2046,1008923974476628057),(2048,15705260122),(2049,121510666264714),(2050,8929174493463661822102),(2053,1008928926775509088),(2054,981904030141407387),(2056,107),(2058,9664471121),(2059,1013428677844271264),(2060,75264635291046463315312792),(2061,8043428987816060264527),(2063,1139547609419391129),(2064,122060287795286),(2066,8412544060560386654376),(2067,9335083948771970334876),(2068,134700644655253),(2069,134702188167317),(2070,1134992875521056829),(2071,981870488190181403),(2072,842259452384034928),(2074,981870485908709403),(2075,11437814554856864014358),(2076,206716307021912),(2079,7674768860558251925640),(2080,11806956639297712128032),(2082,1116998272918601785),(2084,76472970810329540158881946),(2086,981886983952621703),(2087,66498483964537087903039633),(2090,55617266144289887205113992),(2092,127004733890631),(2093,75566571647582887218593930),(2094,8929264580848700932241),(2095,127008761127081),(2096,5866753749205552021582),(2098,71032804622058760063746207),(2100,1116992768381034553),(2101,810742502202245148),(2103,98967590600816),(2104,129208119910539),(2105,111829881506892948957519927),(2107,284752808613717738307371589657),(2109,6789122479188201341017),(2110,1396214294466838550),(2111,9224362949182877810771),(2113,9335052420824926757018),(2114,1026919682966642856),(2115,6862891410292029530143),(2116,11437733490063571353655),(2117,71636972226331059042861204),(2118,1139535513248047272),(2119,136349106503711),(2122,869298093987930257),(2123,619043470298928926162072993960),(2124,73450656261288018413158559),(2125,1094498969231794357),(2127,869297544567718041),(2128,12482895930),(2129,10551974491763392094230),(2130,1134993977180651599),(2133,869298093987963033),(2134,1008893188419747873),(2135,1089973376687415465),(2136,869297544030847121),(2138,5132068675008150598438717417259160),(2139,864774698855833633),(2142,981883686357368922),(2144,1116976276981882958),(2146,1139547609419407541),(2148,833266547921461360),(2149,810742502202146832),(2151,40213690672043000916755063430053290016),(2152,1134992874514653262),(2153,9298122867041077305433),(2154,1121502421430018193),(2156,4543737650481146651058823999266847),(2158,12081004712),(2159,85772108308513),(2160,702645112270495777),(2163,8043649714780571410522),(2164,8302034742800446333073),(2165,284753715345052498618726211606),(2168,1022435325195247754),(2169,86446239720617418101612566),(2172,963853890657984601),(2173,7895909108658951888924),(2175,999886538987937931),(2176,118210453299353),(2177,7158160953350030549130),(2179,29319808829438023770046493),(2180,6862873421734660751393),(2181,968374537212387475),(2182,7158178974346951868550),(2186,554664238849610735929219137632),(2187,1414234198319259698),(2188,711654510547968025),(2191,846820508149126327687409426454),(2192,69823804974943134240817286),(2193,69823878815973622005727400),(2196,15436873824),(2198,9150593984536695742522),(2199,230),(2201,564568667813780010593399480460),(2202,10604118033),(2203,7896012694752607789190),(2205,106115490054289),(2206,1062978719844098218),(2209,7121235940555579719792),(2210,711654513232969761),(2213,8486484127351483146333),(2214,79172354039839),(2215,15772164269),(2216,564568668108990981562980106393),(2218,11584825526706189361181),(2219,9335065933272942092441),(2220,708157923351723369901733822496),(2223,1117015867252408409),(2229,981871590654828571),(2231,16980426974),(2233,1026923531794284710),(2236,76171551066211067641282694),(2238,7084198295981418356761),(2239,138554237534395),(2241,284755528844466903997535723542),(2242,626456299680560257235109888134),(2246,8191300207120281772121),(2249,1139539913509257386),(2251,9150427321111833264248),(2252,15436824666),(2258,1785946),(2263,122060287959235),(2264,614076899472173896322188918918),(2265,9298280542511763652752),(2266,94907539740198321588387890),(2267,94905289043713214034190362),(2270,127008761233591),(2271,702645114417717281),(2272,113643639274792352479641625),(2273,684613669787197518),(2274,702640711069343769),(2275,684626315714240545),(2276,74961924229789240857280646),(2278,62871669612204502599942280),(2280,8302034753247350628511),(2281,842260551895662704),(2285,6862891440529069260833),(2286,107212048482320),(2287,1917007),(2289,128652659474566),(2290,702640712008851484),(2291,16913350780),(2292,7932964730244871307328),(2294,234),(2295,128653330079772),(2298,27808651527885493341773846),(2299,1008911879311573025),(2301,8265145765399077544083),(2304,284752505349182113926925770781),(2305,12765664862997775466522),(2306,571996609764109550677863374870),(2307,878307482668359705),(2311,9335174027361587495093),(2312,16912449615),(2313,2064508),(2314,136902151053472),(2315,119853277724753),(2316,14630469711),(2317,106114214789273),(2318,124807523049625),(2319,864777999538044961),(2320,1292583126337929242),(2321,606655908033303576105819775126),(2322,15033172047),(2323,14967038048),(2324,75566792796825545541599402),(2326,837732760126152755),(2327,9187577554574280925337),(2328,94912114086816708076716054),(2330,8929061901822569209991),(2332,2398324453952576544793),(2333,75567051303460099660882090),(2337,11806974655895244832800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2450152 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142e63d86c31f41 0x93c16c833900a9 0x125c2488bae80ab 0x35a127c0db0a52) (w 0x17dc72245d9954e 0x2a841c545dd8dfa 0x13b486888088bc3 0x1b0e37f80d68ca7)) (q (w 0x35a170c2e101ad 0xb9c06b42e585ca 0x1af635e80d685cf 0x35a360c6c101ad) (w 0x1a8c06b46a58d4a 0x1a9e35380d68d47 0x35a37ec6fd01ad 0x1a3c36745f78bee))) (q (q (w 0x1b4634786d08d9f 0x17f237fca0d01ad 0x1a6c06b45fd8d1e 0xbd634782f48d37) (w 0x35a26ac68f09a9 0x1a3c26746b98d72 0x133626680d6899f 0xbca175c2eb01ad)) (q (w 0x1aec06b42f38d1e 0xbbe17780d68d77 0x2ce2176c2ed01ad 0x1a3c2fd47cf8d1e) (w 0x20263478b6c8bf7 0x35a42ccb9901ad 0x302c06b489396e2 0x27c63478ca09363)))) (q (q (q (w 0x3262506c68f1961 0x1a3c6644a598d1e 0x2a263478c9e950f 0x1662550cccd01ad) (w 0x1a3c62145998d1e 0x2a9e3478b7e954b 0x32ba557c68f1a39 0xac06b4ab38d1e)) (q (w 0x2ad63478b588057 0x363a55bcd6f01ad 0x1a3c46a4ac18d1e 0x1b3634786cc91ab) (w 0x3bb23a3c74701ad 0x1a3c7804ac78d1e 0x2b463478f189593 0x35a56ccf8501ad))) (q (q (w 0x362c06b4ae799c2 0x2be67b680d695eb 0x35a57fc68f1a3d 0x2ff406b46bf8d7e) (w 0x2c765f080d6960f 0x35a2b5c56b01ad 0x1a3c0a54b299f3a 0x2cae7e680d68297)) (q (w 0x35a59cd09b01ad 0x426406b4b419e2a 0x13be34784ee9687 0x3fa25a3cfa101ad) (w 0x1a3c8d94b498d1e 0x2d66347900496a3 0x35a5aec68f17f5 0x173c06b4205840a))))) (q (q (q (q (w 0x13b634784ec8b9f 0x35a5b6c68f2469 0x1a3c8574b7196ee 0x2dfe84b80d696ef) (w 0x33125c0c68f2451 0x1a3c82e4b898d1e 0x2e6e68880d69733 0x433a5cec68f1825)) (q (w 0x376c06b4bb58d1e 0x2ece5d980d6976f 0x35a2b2c56501ad 0x21d406b44038806) (w 0x2f663478c9490eb 0x226a2a4c68f0a91 0x33ac06b489b8d1e 0x134e34784d297b7))) (q (q (w 0x35a15fc2bf01ad 0x1a3c17c45e58bca 0x2f8674780d685f3 0x35a01fc68f007d) (w 0x11dc06b471f8e3e 0x8e6347823888ef 0x35a5f9ce9901ad 0x153406b442b8856)) (q (w 0x1fce3f980d68a9b 0x176a432c68f10c9 0x1a3c30045db8d1e 0xe4e34783928c03) (w 0x35a345c68f0d15 0x189c06b44c7898e 0x31634780c48c4f 0x35a5fbceb101ad)))) (q (q (q (w 0x24fc06b4bfb9faa 0x25863478960927f 0x25ba229c68f08a5 0x1a3c37a496f8d1e) (w 0x18de31b80d68deb 0x35a34ec69d01ad 0x13a406b4a6594ca 0xa9e15380d689d3)) (q (w 0x35a5fecc5f01ad 0x177406b450b8a16 0x1776347865281af 0x17a2270c4e11f75) (w 0xa241f0421d843a 0xc4c306832e8ca7 0x187a347c22b044e 0x187e4348ee30c12))) (q (q (w 0x3f72434c615121d 0x75c8be4bff8aa6 0x199413a905a980b 0x37ac0084c0b8cd2) (w 0xccc665836106ae 0xff2199c1010016 0x171c39683950062 0x45fa018c109000a)) (q (w 0x59410b82191e76 0x85e195827f02c2 0x2e4c78b85fb098d 0xcac66b86071dc6) (w 0x9fc38282171a72 0x9fc10b8c9122fe 0x22ea10bd1ed0062 0x38148f143958cf6)))))) (q (q (q (q (q (w 0xc40b4c21902d2 0x38021fec16102ca 0xc41ca4c138b8e 0xcac5ec84c6872b) (w 0xe54401870504fe 0x37fc18e83fd0062 0x304c455439587fa 0xc42e38395161e)) (q (w 0x294c7a8403187fa 0x3e406a88039fda 0x171c0d581b11532 0xae41fe82170e0a) (w 0x31a415b82331596 0x23c2455c03104fa 0x2c3e3d08817168a 0x23dc47483e10b0e))) (q (q (w 0x22ac46e88ef11ce 0x1c142e381ab0362 0xff461382170df6 0x31a456582b90e0e) (w 0x164458748ab8062 0x239c47b886b07c2 0x3fb2587c8dd11de 0x24a45878b4594a6)) (q (w 0x3e406a88ab065a 0x171c0d581b11532 0x1c1c10b86fb0e0a 0xff46138acb0572) (w 0x9f463482b70466 0x34a446e48ab8062 0x3541968929168a 0x6ac0d88a9901f2)))) (q (q (q (w 0x85c37d87050b8e 0xadc1198acb0572 0x9f44558c2718d2 0x238a494c3fd0062) (w 0x21ac87f88270002 0x23dc47483ad0b0e 0x22a446e88ef11ce 0x6c410b837f11be)) (q (w 0x1bec38385c70356 0x309c4558c690e0a 0x200c494803107fa 0x2b2c15b82b90466) (w 0x3e40d88c690e0a 0x9f454c81ab01aa 0x171c10b83fd0062 0xb34164800c8003))) (q (q (w 0x85e76388128063 0x32721fec1b11cc1 0x25416c8e2b127e 0x2cc415c804515e2) (w 0x1845a78e1f0276 0x21e45b781ab00b6 0x75c43d87dd10e2 0xf940e491c5067e)) (q (w 0x6c400085c723b6 0x1bee08480f90206 0x46bc28f8d8310dd 0x23143bf83ff081a) (w 0xcfc0e981d7002a 0x1bec4648da30432 0x171c06a81030212 0x171c0d881ad0362))))) (q (q (q (q (w 0x200e62983e48df7 0x24c4437c6771285 0x1e7c5258f209157 0x17f430b8b6091bf) (w 0xa042fe8dd89253 0x441c08d85d29533 0x263c49588850b12 0x46e489899f11a6)) (q (w 0x149c7f98a711a01 0x7fc4d54a718b12 0xd660fd835895e3 0x4452587c1d707c9) (w 0x30245cb4b45978e 0x226e138889a9813 0x105c208853d1549 0x15dc2728a589827))) (q (q (w 0x296623f80d08aef 0x285a196c1550659 0x357c1678b651ae2 0x16be2d784b8982b) (w 0x3066067818b1f71 0x454260ec30f06e9 0xf469a80750122 0x309653a8f448123)) (q (w 0x1d425c8c190261 0x30660d88b648973 0x8122d5c1f70b55 0x14fc2f44c278b3a) (w 0x30b62fb917e9857 0x2b22618c13b20fd 0x4772564c22b077e 0x134432b8009039a)))) (q (q (q (w 0x241261bc5ad083a 0x310e47c886d03a2 0x245c43881c91099 0x31467e088b29897) (w 0x136a62bcd6712e1 0x1ed43ff84590c7e 0xcfc063874b0e9e 0xc0405184b50682)) (q (w 0x1584459846d009a 0x1e7c0c0817f1a46 0x1e4c3ad87cb0ff2 0xe941c387990f2e) (w 0xc7a026c2d90282 0x1eda011c3210046 0xdac00640a39c7a 0x70c00a40c786ca))) (q (q (w 0x486c6de417f918a 0x6c45348edd0387 0xf2c0d88f7d0146 0x21b429688848603) (w 0xfec429438790ee 0x147c1c381b31092 0x102c25485b31a1e 0x26ac01c8bbd0362)) (q (w 0x3e6428c80a51a82 0xe1e0cd849d03ea 0x195c3f881b31099 0x14642cd8581070e) (w 0x6cc43d43878336 0x38ac3bd445990ae 0xe1c1f281b310e2 0x14642d485ad08b2))))))) (q (q (q (q (q (q (w 0xe1e0cd81b1177a 0x16c477f83cb1db9 0x2f3a1c3c19b070e 0x2f5416c8cff066e) (w 0x2284487897b1ffa 0x281c419445983ea 0x1f0451888bd19fe 0x1466884890489b7)) (q (w 0x14a472c83671e91 0x1464790878f09b6 0xfc41f78261066e 0x6c422c8a691efa) (w 0x350406f81f50796 0xf943a5cf99014a 0x1d3e1c385b10b4e 0x1d6e48c8677216d))) (q (q (w 0x1ed62d88b0f1b8d 0x1d3c3da875b123d 0x2f1c458474f8b62 0x30142e3881121fe) (w 0x6c477f83e5123e 0x3df23adc74f0b62 0x1c5446247b58796 0x171c0d88819035a)) (q (w 0x20942d88a2b0e2b 0x6c43a787b50b4e 0x215c0ea88368fff 0x23243ff4849930a) (w 0x6c42e387b51092 0xe1c180874f0b62 0x40c6c343018b62 0x1fd42e38d98870f)))) (q (q (q (w 0x171c0d888c9070e 0x3bfc1f2875b03ae 0xc062d8874f0602 0x247a22ac1d708a9) (w 0x11561f284551d6a 0x246433d8cd31249 0x1d3e18084550072 0x1d6e42b81c910f5)) (q (w 0x473404a805b0355 0x112c71580390362 0x312c24e875b03d6 0x1d6c3f891bf08aa) (w 0x11542d485ad0e9e 0xfea02dc3011896 0x50406f8d15023a 0x1cb438b8f7c87f7))) (q (q (w 0x112e02d81b10072 0x20cc43b81c710a5 0x7d41fd88288e2f 0x71c0528d411f32) (w 0x1d6e01f912e8e9f 0x20dc41687f10e9e 0xe402d8581038e 0xc042cd87170b5a)) (q (w 0x16b401c875a8e9f 0xc04438887b0b36 0x1bb23adc74f0cae 0xfbc442871d0c5e) (w 0x33ba38ec337068e 0x3fd4442851f0d56 0x1f043fb8f0319fe 0x1c74790878f0f16))))) (q (q (q (q (w 0x37c43682d9225e 0x195c3ad8f9903ea 0x2946a081b10e9e 0x166c225871700b6) (w 0x437a02dc3e50602 0x16e02d8dc70602 0x21e2180c3870359 0x3d2c41a8855038e)) (q (w 0x4ec6558c56870f 0x2bf2225c1f5120a 0x1c5e2e28cab140a 0x1ce41b583651e91) (w 0x190435583ef1312 0xe2c7fa9073073e 0x1f243a187f9166e 0x25c425b8d230f9a))) (q (q (w 0x241416c844b0e2e 0x16040d88f9903ea 0x21e40528d4100b6 0x41aa225c05b2202) (w 0x486c38bd0cb039e 0x6c41f783c9078a 0x1d54856844b00b6 0xd9453587168e3b)) (q (w 0x42b4225871d06d6 0x112e02d81b10eaa 0x3b54535921b21b9 0x1c5e0d8805b0896) (w 0x102c51483b7043d 0x16a40d88229186e 0x432c0e6906a843f 0x29cc10f41cd9b9a)))) (q (q (q (w 0xe402d81b1150a 0x1c7638b81cd0896 0xf461e88b611c45 0x69e07787ab034d) (w 0x1b3c76d83d1043e 0x329c38e825b06e2 0x8a461b854f0082 0xe402d81b1039a)) (q (w 0x10638b844b0b52 0xb5460e8e771c45 0x88a0e6c223044e 0xc54711821f9cee) (w 0xb5401c81cd1ce2 0xc6473841cd844e 0x732114c2270626 0x8a407b80ef0816))) (q (q (w 0x28a422387c501ea 0x1c5c1178c370a9e 0x112c01c80410b52 0x48bc76d81b100b6) (w 0x111c3e280f50452 0x28a422281b10072 0x1c5c1178c370a9e 0x16c22580410b52)) (q (w 0x8ac0d382208083 0x73600283b6834f 0x3dc56f820314cd 0x7340d3800b0886) (w 0x153c5148447194e 0x8ac1168c370816 0x16c0d887170082 0x10622585a90072)))))) (q (q (q (q (q (w 0x10420781b114d5 0x42f429686e8834f 0xdbc1b28ed31b7a 0xfc7cc81f5031a) (w 0x160420a8447225e 0x39b42d6859b0072 0x350402d81b1097e 0x69c020840f014a)) (q (w 0x20da01fc44b0bc6 0x195c3f88a7b036a 0x105401f87b8831b 0x10420784bf031a) (w 0x16c22580390b5a 0x192c4448952807f 0x16c51b85ad0b52 0x21bc06e40418072))) (q (q (w 0x14b434b418d8b52 0x14fc4a38f9903ea 0x24d40c685ed0aa2 0x13440528d410082) (w 0x28dc32b8a7b036e 0x16040d880390b36 0x4ca020c03f00b6 0x2d4354418da052)) (q (w 0x13dc18c902b01a6 0x34e73f8a16816b 0x390a0d3c30905e5 0x255c3778b8d06d2) (w 0x114431f86ab0be2 0x1fdc2ae8da720e6 0x253425b872b155a 0x68c7bc41cd8b8a)))) (q (q (q (w 0x342436483170266 0x1bbc2e085c5019a 0x309420684aa8407 0xad47548097007a) (w 0x2a040398ce30566 0x39fc7d28203142e 0x4ca101c5c10de2 0x2b1407786d1016a)) (q (w 0x12ac20b840d14ea 0x2b4c2e0872b0c2e 0xa3205ac6ef0de2 0x2f32114c0f72446) (w 0x329a0c6c1e3031a 0x48e27b81230632 0xa746b680b5012d 0x2cbc15982b50536))) (q (q (w 0x39fc5698a171502 0xf407a82290de2 0x1bbc0c681230272 0x38dc8f640b583c6) (w 0x193c142422d8b8a 0x25c23c805d090a 0x8b639582ad045a 0x185c1168ecd23d9)) (q (w 0x8b6378872b1ada 0x2ad46ec89290431 0x1b2418b8399045a 0x8ac35e830d1a12) (w 0x48c09c803d016a 0x63407781a301ea 0x1cac37886ef0452 0x3cc205ac1e30b8e))))) (q (q (q (q (w 0x182461a41238eae 0x24bc012418d882a 0x19dc4a688b90453 0x3992116d0111036) (w 0x3e6411690f90cee 0x183c117cdc7045b 0x6c42e3829b814a 0x77c14ecad503ca)) (q (w 0x42d2184c5c10b8a 0xc241ccc6c7078a 0x17042e3872b06ce 0x18c486e430983ca) (w 0xede80c86ed0e42 0xf9c1b68c290e45 0xaaa1dbc3b707d2 0x120c77185fd04ea))) (q (q (w 0x316c38c85b9186a 0xf44614872687a3 0xfa41f386e506da 0xfb21e8c3b70d8a) (w 0xfa638d83e79da2 0x1c9c1e4908d2245 0x36021f4c72b07d2 0x1bd45da85f10ff6)) (q (w 0x18c428f8d411572 0x12840528f991a32 0xfa446a83e6881b 0xedc35583d1081a) (w 0x7a40d8872b0612 0x17042e2902703ca 0xc262e381f503be 0x21cc4a68c41129d)))) (q (q (q (w 0xede40d8d030cee 0x17140d880a51f32 0x170472c81f503be 0xc2618481e50b8e) (w 0xa721e8c22d1ea9 0x17142e081df0612 0x8be56a822e853b 0x17042e38ad50535)) (q (w 0xa6e2e083870b8a 0xa74568841920c9 0xe1e35688b48613 0x26247b48309131e) (w 0x12dc1fd867b120a 0x253c43c899110aa 0x171c7cc898512e2 0xa6c2e285c115aa))) (q (q (w 0xf9e86f80a51a82 0x8b21f4c5dd12b9 0x2b542e380a50c1e 0xf9e1f385c50b82) (w 0x2412184cf690611 0xe1c4c783091366 0x215425b867b1312 0x23a44a788791322)) (q (w 0xa6c1f3898512e2 0x2b542e380a51f32 0x10ea14dc5c50b82 0xc2690d909f19ae) (w 0x238c4af89b311fd 0xf9e25b867b10e6 0x21fc47789b31219 0x400425b83e7136e)))))))) (q (q (q (q (q (q (q (w 0x170456a829b0612 0x171c0528f99053a 0x73c2e943e78b8a 0xfee4c8883f1d36) (w 0xeac206cb371a81 0x28e43a187d307f6 0x12dc69181410f9a 0x392a1fdc0a51266)) (q (w 0xfec20ac97b0cee 0xf9c7558c151a06 0x66c56a829b0612 0x171c7cc85c10e56) (w 0x10ea14dc5c5053a 0xc266b187af2436 0x3cac1c38fb11369 0x12dc33d88ef10b6))) (q (q (w 0x3e642e29001014a 0xe1c7a943e78b8e 0x238c79a84b71f62 0x17141f3894d109e) (w 0x479c2e380a51f32 0xf9c568825e87cf 0x29a42e283090bfa 0x15ba12fc29d0536)) (q (w 0x3dfc83b83e79222 0x188420f8d031a82 0x39641f9833704d2 0x2b4478b823b0596) (w 0x3e6414e829b0612 0x17142e085c7014a 0x33fc4bd441984be 0x3c843c787c109b6)))) (q (q (q (w 0x340c6a083e501be 0x22dc1678e59066e 0x36c45b28fb11d7e 0xc24534825f0832) (w 0x2947cc829d0536 0x97e2e285c10b8e 0xf9214dca6b0875 0x35841f24309a436)) (q (w 0x171453583090876 0x1e3a184c25f053a 0x37c22c8f2109b6 0xb3c6818d41076e) (w 0xd9c1e78e5900b6 0x2d941e283ef066e 0x45c0fa80a51f32 0xa6e1b6829a80b7))) (q (q (w 0x9662e28bd504b2 0x107c83b8b3b0a31 0x9a43108d41076e 0xa6c1bc8e5904b6) (w 0x7d40528f99066e 0x171c2e0805b04b2 0xc2408b819b0b8a 0x10ea12cc29d04be)) (q (w 0xfbc1f983c90596 0x17140cd805b04b2 0x171c12f829d0b82 0x37c790405b8612) (w 0x340212cc8e9120a 0x28e452d87d318ca 0x124c607425f8f92 0x12dc12f855d0912))))) (q (q (q (q (w 0x39dc7d28d9284d3 0x251c50982b91c4e 0x3940768ba08537 0x292c51c8f210aba) (w 0xa6c4cf879f096e 0xb6410b8885136a 0x14942908a6f11a6 0x17042e382690a4e)) (q (w 0x9a214dc4b70cf6 0xa6c495829d8a4e 0x1d14398429b80b6 0x247c4c782d9074e) (w 0xd541b4829b11d2 0x12dc19b805b0b82 0x187c7f385fc8613 0x3dc1208a6d1bb2))) (q (q (w 0xd7e2e38a0d06be 0xa6e2e0829b2449 0xdb66d58ae520e5 0x17c43b682331a7e) (w 0x17146d8827518f2 0xdc48f685c71f32 0xcdc184835f0536 0xd7a14dc5c71f32)) (q (w 0x161c912430986aa 0x486490885c10536 0x1d142a3429b8b8a 0x2e641648f9286bf) (w 0x28d21dbc5c71f4a 0x47dc4178cbf167a 0x25747c18369076e 0xb6410b887306be)))) (q (q (q (w 0x257c70c84b7074e 0x24c44a7891911c6 0xc2414d8953129a 0xcdc02d85c10b8a) (w 0x340c1f285c71f32 0x21a473b8c0a8537 0xc26395867723da 0xd7e47090891585)) (q (w 0x16c2e28309177d 0xc26395839f14f2 0x37bc1b6c5f106d9 0x19dc8f6897b11e2) (w 0x35ec2e38f990b8a 0xcdc1b18309210a 0xe7c53c837106d2 0xe7c53c8a170e56))) (q (q (w 0xc261b883690e56 0x23c41ee8add1b4d 0x1aac33b892712f6 0x2654151829f0e46) (w 0x16c2e2872b0572 0x37bc119836c8547 0x47b44bd88f1056a 0xc2415186770876)) (q (w 0x171c7cc83370b8a 0xd2c1b8836906c6 0x3042151c29b1a06 0x122424981a501aa) (w 0x97c2af855d0276 0x262c4bd915f096e 0x17142e085c70cee 0x19fc2c081e304bf)))))) (q (q (q (q (q (w 0x1b343914309879e 0x29b430f8f89053e 0xc241ba80f70482 0xc2602d872b04c2) (w 0x16c5558df306e9 0xabc3238f9486db 0xf1627384ce86e3 0x316c32386391869)) (q (w 0x1714061814f0566 0x24f2061c5c10b8e 0x30a1e4c40b0c72 0x90c1e4821f01de) (w 0x1cac3078e2306e2 0xc441e2822b044e 0xf3c18983071fb2 0x1cac184836d061e))) (q (q (w 0xd2c2e38f990b8a 0x1a62061c29b0546 0x1e9c40e83df0706 0x28ec3ef87d30c7e) (w 0x12dc7f98bc5004a 0x1ac83040258a4e 0x1ae7d28a93179a 0x68c0c189c70f89)) (q (w 0x254c187831100d6 0xedc50b406b9262 0x2cec635803d00d6 0x940d891f70a22) (w 0x254c19b860f0b02 0x24bc45c85c5129a 0x16c48c894f1262 0x76c11c40258b82)))) (q (q (q (w 0x21cc15080f714da 0x9846308f3506ea 0x941e7836d0572 0x171c7cc895d0a4e) (w 0x24644a785c5129a 0x732012c5c100b6 0x47b43d08cd10b02 0x47dc41782c307c6)) (q (w 0x170433483b70a96 0x16c48c893112a6 0x1624026406b92b2 0x238c035851110e6) (w 0x947c1836306d2 0x25344a78919109e 0x340c14d870b0186 0x17142e085c71f32))) (q (q (w 0x47b2012c33700b6 0x4ec228839b15ae 0x1e7c51c855f0aba 0x17f2026c2710fda) (w 0x98482f8d7304fe 0x144470c804c80d7 0x253c4a683bd077e 0x2aec0a5404d9232)) (q (w 0x1cac79a8271009a 0x253425b805b0b82 0x21ca026c9990b8a 0x54c29385111a86) (w 0xda4575895d0276 0x213c25b806b009a 0x1cac4a6894f1332 0xcdc02d85c50b82))))) (q (q (q (q (w 0xf3c56a404d804a 0x8ac22940c38b02 0x1cac6ef827f061e 0x252414e8a948297) (w 0x17048fd8a91232e 0x30c0a586910b8e 0x2a3c0a9827f0bfa 0xc1c5758ddf1f32)) (q (w 0x171c3958369061e 0x2aea061c5c10b8a 0x1fba0a5ca6d0722 0x2e020e6c27104fe) (w 0x7360e682b307ae 0x734813889b142d 0x1cac0a981a30296 0x1704035805b0b8a))) (q (q (w 0x409c824414b8186 0x1ac1cd85c5039a 0x1cac2e0805b0186 0x63400841cd8296) (w 0xbd40e683bd1dc6 0xe74061806b0b8e 0x736395814b0736 0x904522829f0c3d)) (q (w 0x1cac1ce839b039a 0x52e0a580c300d6 0x9c4771818d1e61 0x171c03580c30296) (w 0x96012804d0696 0x28ec3e987bb02e1 0x2d2026c4b70ba2 0x2d656981e30406)))) (q (q (q (w 0x2574293868512b1 0x17044a78919208a 0x30e2e38f9900b6 0x3ba20a5c1651581) (w 0x34e44fb823b1baa 0x9fc702821923f6 0x171c2e2872b1d56 0x27dc8f641718b82)) (q (w 0x7341218170839b 0x1cac44a814b23da 0x2e9a0b8c02507ca 0x140c83980ed01ca) (w 0x115c24987c10ff2 0xe2c72687990f2e 0x4862072c2d9096e 0x3b60cd8e4b0b8a))) (q (q (w 0x73648791071101 0x315c072c67b01c9 0x24dc4a7890511d2 0xe9446e42039186) (w 0x1d0c1c5838905b2 0x87e0a08e870f9a 0x3e6425b89331a06 0x9b411cc20304da)) (q (w 0x170444a85c50c1e 0x3e64076805b004a 0x76c2e3811702e2 0x185c6f78c788537) (w 0xa7637882d523da 0x441c51d849311fd 0x162425b8a710a4e 0x46e705811a8547))))))) (q (q (q (q (q (q (w 0x147c883804d11fd 0x12dc151811b053a 0x13649985890566 0x5c47cc805b004a) (w 0x6c407685c7022e 0xa6c59882b703b6 0x3f046ce411b8b82 0x20d443c8c57074a)) (q (w 0x46c48f890511d2 0x76c14d82b30572 0x22540b8805b0b8a 0x46e08b80250b82) (w 0x84a14dc5c11b8d 0xa72151c8bb10de 0x1e3c3e08cff0a3e 0x5440d280d5064a))) (q (q (w 0x3e9411982430546 0x16c01282b71662 0x3b42e381171f32 0x2cc4026429d8236) (w 0x942e38f99056e 0xa6c076811702e2 0x13602d85c10eaa 0x28440ec849f162d)) (q (w 0x22ec45885270682 0xa8e0a886e7002a 0x33fc17ac5270be5 0x354192878f0f82) (w 0x8cc12182a3034a 0x13414e82b71f4a 0x3b402d85c105b2 0xae408d85c71f32)))) (q (q (q (w 0x22546a0404d8536 0x340c0268117004a 0x364a026c11702e2 0x4ba14dcac31532) (w 0x5c4681429d806e 0xdc84242a3822e 0xde0998137019a 0x1ff468090590d31)) (q (w 0xb641c587430f86 0xc2625b851f1a82 0x2c40bb80370535 0xa1475583090266) (w 0x1cac0d2813b00c2 0x3e6401288950b8a 0x3b42e3811702e2 0xde14b82ad04da))) (q (q (w 0xdc07780f50535 0x171c02682ad0546 0x25e402140378236 0x334748818f0322) (w 0x13602e8273001a 0x10c7488e4323d9 0x84c10c840b0802 0x942e2872b009a)) (q (w 0x68c077811b022e 0xdc15a823b01ea 0xb645f2404d8b82 0x17628f8d4119fe) (w 0x47ba0c6c6070319 0x87c43987dd0502 0xa8e13684b70406 0xc267aa85271ea5))))) (q (q (q (q (w 0xc2413a876b1b61 0xe147fa839f0d56 0x1f043ca87f719fe 0xb64192878f0f16) (w 0x13405a8d4104da 0x1714307805d0546 0x3b47cc805b031a 0x22540b882f901aa)) (q (w 0x8ec1198117004a 0x171c07780f50536 0xa047a6404d8b82 0x3bc07a804d115e) (w 0x141a026c11702e2 0x46c01b81371602 0x9444a80b50de2 0xcc09b42a3822e))) (q (q (w 0x90c15a803703c6 0x22ba17cc117004a 0x2c40bb84df161a 0x2f34099813b00c2) (w 0xc4e13685c503c6 0x24f410a80c90471 0x4cc09b8ebd0a0e 0x1714307811b006e)) (q (w 0x16c01285c1112a 0x171c08b81711f32 0x13417c826d01da 0x1cf4591835e8473) (w 0x137c3cb8215115e 0x4cc03080b102ee 0x8e40f18bcd0626 0x16c2e282a305f2)))) (q (q (q (w 0x45c012889502e2 0xfd40724215809a 0x82645788bb0412 0xfe4439886701c9) (w 0x39625b8e4d043e 0x3946218dfd1789 0x184104814f0406 0x39613684b70276)) (q (w 0x3945e6811b0349 0x3e6402d85c50c1e 0x13407685c702e2 0x225410a8d410a3e) (w 0x39608b80250b82 0x78c01990550fc1 0x90c15a80371502 0x6342e2804d01ca))) (q (q (w 0x45c0b880250b8e 0x22ec33b87d0809b 0x46e7d2815101cb 0x23c44348a3d1d0d) (w 0x41ca101c90f1102 0x238c288823d149e 0x80c33b891911fe 0x12dc8f68b150be2)) (q (w 0x41ec88342158276 0x23fc28888730162 0x80c10a867702ee 0x2f3409d811b1b8e) (w 0x2a8a058c1e3096e 0x238c6d09035047a 0x19dc101411b91fe 0x5045774203896e)))))) (q (q (q (q (q (w 0x171c7cc82032142 0x1704395811b1b8e 0x174850411b8b8a 0x6442c0825e8407) (w 0x80c05a8e91011e 0xadc11985c71f32 0x23e06682b303c6 0x1e3c22885810fb5)) (q (w 0x22ec1928bd313d2 0x33404788e31b42 0x35407781a30236 0xae401b8a810162) (w 0x1cac15b82b30466 0x9444a818d0b8a 0x3e6407684b700b6 0x38542e3811702e2))) (q (q (w 0x371a012c5c1009a 0x8b201bc933220e 0xdc6e390fb0b12 0x340c20a8f99096e) (w 0x1364ef860f006f 0x3a748c1901b1c95 0x10942d19000811f 0x17547ae87df123a)) (q (w 0x1f0a047c0df011e 0x25bc7aa833f0b46 0x3e644ef891f11d2 0x2c40478d408163) (w 0x3ff2047cf9913be 0xf9404785291b8a 0x171c0cd8f99009a 0x1704012805b0b8a)))) (q (q (q (w 0x23e732894e809b 0x13205acff71069 0x352c8f6404d9556 0xad411d8e4701db) (w 0x171c026818d02a6 0x378c3c183e6809b 0xb643e987d70f76 0x12846818d410baa)) (q (w 0x277c11d8cdd0c2e 0x46e7cc84b7056a 0x127c79087890ba9 0x1094481883301be) (w 0x46c4738e4b10a6 0x277c2e2819b009a 0x171c7cc85c1004a 0x43e2026c05b1556))) (q (q (w 0x109a08dc08f0cee 0x3e64473818701be 0x1f5c4ec87d30eba 0x5c42b78f5c82e3) (w 0x3e6433b849f0baa 0x1efc2c08c4882e3 0x12dc63380df107e 0x20cc41e88271056)) (q (w 0x3e64395834b02e2 0x46c02680c30eba 0x170401289df0b8a 0x13602d8aab0b8e) (w 0x1f0c058879104b1 0x23a448f833f12de 0x3ff2058c8551f32 0x253c05880c38cee))))) (q (q (q (q (w 0x16c01285c5009a 0x1362e38aab0b82 0x400479092431205 0x37c7ae8a0b084a) (w 0x1eec3ef87910f4e 0xf9408dc5d50fa6 0x17147cc8d410162 0x128428f805b13be)) (q (w 0x170401285c7009a 0x30c047404d9556 0x942e385c1011f 0x1e9c65a8d908163) (w 0x1f7c06a856f0187 0x217449385d51eba 0x238a0b8c98b12f6 0x46c3ef80d50186))) (q (q (w 0x246442785d51eba 0x5c433b894d129e 0x171c2e284a11076 0x170402d802513be) (w 0x136058804d0572 0x2c633782191c09 0x1a44061c3c90445 0x374c05885fd1c72)) (q (w 0x1cac307814b0776 0x6345408b3b0b8a 0xda08dc04d0b8e 0x17140cd81b103ba) (w 0xda0b8c5c10b8e 0xd40c1403788aa 0x191c5938c6b1746 0x88c1218e150d22)))) (q (q (q (w 0x2cec39583c923da 0x53c0a8818d1502 0x16c012804d006e 0x183c2e285c70b82) (w 0x191c70a40358336 0x10fc63541838432 0x60c05682ad1586 0x38e4363887d0e46)) (q (w 0xf340a8814f006a 0x46c0b881a5006e 0x1714395860f0336 0x2a04012805b0b82) (w 0xd602685c7031a 0xab403a8bad0c45 0x1cac7868e370caa 0x37c4b3411b8592))) (q (q (w 0xb641c583e50f2e 0x1e5c3fc907282e3 0xb640b8838b084a 0x86470a826d1a82) (w 0x9402d85c50be2 0x47b20b8c5c71f32 0x340c0b881838236 0x4ec0a98151029e)) (q (w 0x942e281dd034a 0x8ba0b8c035009a 0x183c01a817108aa 0x9402d85c10b8a) (w 0x2b541e840358b8e 0x374c71c80c282e3 0x2c6c79881710776 0x115401b8acb15da))))))))) (q (q (q (q (q (q (q (q (w 0x171c2e2872b0336 0x2302061c2b30b82 0x54c0a784df0412 0x7740d28ebd0276) (w 0x9b42e38f990b8a 0xd471380c30566 0x940c6805b0c1e 0xd60268b3b0b8e)) (q (w 0x383c03c84111429 0x389c15a8bcb0126 0x30e2fe879c80f3 0x34e4156827f1586) (w 0x66c03c8a81006e 0x17042e2872b0c1e 0x13459d818d00b6 0xd46da81a30342))) (q (q (w 0x30a01bc0250b8e 0x105203ccac3116e 0x147c6a082d91cfa 0x485c2ea40c39f32) (w 0x258c73e8a311b2e 0x350479082d90f1e 0x340c7cc8e590eba 0x1094592898082e3)) (q (w 0xf920c3c91d1b2e 0xb640c38e7d0a52 0x5c49078dc71a82 0x66c2f886470186) (w 0x17042e28d031f32 0x31ac68541878b8e 0x3e5408d843f079a 0xadc03c8285030e)))) (q (q (q (w 0x16c2e2872b1586 0xd46da81a101aa 0x6345408037004a 0x1e602682c90b8e) (w 0x17c4061c0c319b9 0x38e463580ad0c5e 0x1cac1e686c70e4a 0x185c061411b831a)) (q (w 0x35408d81830be2 0xab40c68a811b6a 0x30e12181130026 0x5c48f685f10159) (w 0xab469c8d030186 0x1cac0cd8a8100f2 0x63402d85c50b82 0x68406a804d1676))) (q (q (w 0x171c01a8db50346 0xc6a03cc037004a 0x193c1e681930e32 0x3543958187144e) (w 0x118405c80af0346 0xa142e2809300ea 0x63459d8f310f66 0x389c5e58113006e)) (q (w 0x13403c82b30342 0xddc2e380351b6a 0x21f2061c05b004a 0x18741e6862f18d6) (w 0xa140c380c30caa 0x4c79880750f66 0xacc0898bcb0126 0x36d401b80791c4e))))) (q (q (q (q (w 0x2cec01a80d50342 0x63402d85c50e56 0xd602680250b8e 0x448a01bcff1131d) (w 0x6341b083571e4a 0x3b04001829a80b7 0x2b0c0c6833300b6 0x90415b85c71732)) (q (w 0x220a03cc04d006a 0x17f41408db71d86 0xadc50b80791dca 0x90459d8ac31732) (w 0xd402685c7031a 0x1e60b08900809b 0x47b2049c6731ff9 0x38540b440c39636))) (q (q (w 0x44e0b08165071e 0xa0c03c8e150425 0x1c1413f832b13ee 0x104c317880880f3) (w 0x3ba40898d388237 0x9fc4fb8f6b00f2 0x6348f6804d0e0a 0xfbc1cf840c80f3)) (q (w 0x46dc442411386de 0x44e08988f51386 0x59656a8fd11b09 0x25c428f81cf0ba1) (w 0x269c7e886ef1066 0x42f44bf887706ca 0x1f2c51881651562 0x44e90d81130f32)))) (q (q (q (w 0x5961f783170edd 0x5941b2836f1da5 0x42f2089d21b0226 0x35e446c906b1626) (w 0x2b541fd416586ca 0x2bec06a805d1ce2 0x345c4734169a436 0x5dc5b0823302d2)) (q (w 0xc5457d80d5016e 0xd641f7876f073e 0x1bdc381811302ca 0x44e90d8a050276) (w 0x54439d82312241 0x486c0898d63243a 0x3e64681804d140a 0x2d2c496411380f2))) (q (q (w 0x149c3424165957e 0xed41f841698682 0x60e4ff895282e3 0x5d20c3c0d5141d) (w 0x48820b7c16f0b3a 0x3bfa0bac9d50292 0x5d4482418d8bda 0x714493419192e2)) (q (w 0x59455f88f88343 0x78e4f384fe82cb 0x23220bfc17f0f0d 0x8ec5b0420383b6) (w 0xfcc6b18ed08413 0x43c095818303e2 0xfca095c0a50006 0x4a40f8821584c6)))))) (q (q (q (q (q (w 0x87e0528003021e 0x812111c1831911 0x88c5d8422d89aa 0xc0878129043e) (w 0x1c40634129814a 0x43c0f881290272 0x60c09580a50006 0x7c416383ea80e3)) (q (w 0x4a4165800c8253 0x33409281f107d6 0x294001810f00e2 0x228c08740718306) (w 0x1c411180a50006 0x97413182ae80e3 0x88c0c280c70272 0x60c03081f1078e))) (q (q (w 0xb1c0638bb0824b 0x18409281830566 0xc087812b00e2 0x60c4234071814a) (w 0x3f48d78220818f 0x4a60fc8b72824b 0x1fc2095c1830839 0x60c4f041398306)) (q (w 0x87e0c18b52830b 0x2d52111c18313e9 0x60c008422f8306 0x360c1800c8023) (w 0x1682003c183000d 0x60c55242318306 0x9660c1854a8473 0x35fa12ec18318d5)))) (q (q (q (w 0x60c231425f8306 0xa160c184fc8507 0x3b4214dc1831c55 0x60c77342a38306) (w 0xc4e0c18b5685f3 0x3f2218dc1831f75 0x60c30143338306 0xd7e0c18f3086b3)) (q (w 0x2d0a1b6c1832049 0x60c5b443718306 0xe0e0c1917286ef 0x173a178c18305e1) (w 0x60c69a43898306 0xe460c18f28871f 0x3bea1cec18316fd 0x60c0f543b78306))) (q (q (w 0xeee0c1843283d7 0x2a321dfc1831725 0x60c26243c58306 0xf460c18a18879f) (w 0x1dea1ebc1831d15 0x60c32543e78306 0xfd60c1908487d7 0x14ca1fcc1831699)) (q (w 0x60c77443fb8306 0x104e0c18b20881b 0x307a20ac1830a91 0x60c21b44198306) (w 0x10960c1854c883b 0x1e12219c1831081 0x60c42844378306 0x110e0c184e0887f))))) (q (q (q (q (w 0x11f2222c1830c6d 0x60c540444b8306 0x115e0c1913288a7 0x24fa22cc1831f8d) (w 0x60c28544618306 0x11e60c1853688c7 0x304a018c1830061 0x60c2d7447d8306)) (q (w 0x2460c180908907 0x16aa242c1830971 0x60c06944898306 0x48e0c1812281a7) (w 0x24ea0c1c0df10bd 0x12ae5b283f31be6 0x11bc08f84750241 0x113622686dc88df))) (q (q (w 0x7c43d78d630385 0x11d653484aa8387 0x64e11881590325 0x3ae2255cd631275) (w 0x2be45458d2d081a 0x17dc616827f0ad6 0x250433b892e8973 0x133e361872c898b)) (q (w 0xf8a1d2c3a522a9 0x3b92268c7a715b6 0x137e2fe84db96ba 0x13864c881f5123d) (w 0x248227bc4771241 0xf8447c44fd89d2 0x27243ca879f070a 0x1cdc25e450b8ec2)))) (q (q (q (w 0x20c042820b0156 0x273c0758c21092e 0x131453d8bef1eca 0x29c29082da8157) (w 0x37242c98ae11776 0x236c474886b0092 0x2ac47588a911ee 0x1eec51884c514f6)) (q (w 0x1e7c3d289c91496 0x59453f8a2307be 0x35c06940a79f32 0xadc15a8297176e) (w 0x12bc4dc892c8157 0x246c294878318fa 0xc9416b82d908ee 0x1d7439e8a5b0fa6))) (q (q (w 0x336c52b87631392 0x212c39588dd01b2 0x5240cd8eff123e 0xb6e47c891d11da) (w 0x1cac1598d3908a5 0x38ec87f88b0897b 0x16fc06345199382 0x14de23b85c88a67)) (q (w 0x243a2a3cc3b0339 0x1b24095454993a2 0x268412185fa8a97 0x153619589f71b26) (w 0x3dac6ea8d3921b9 0xa641af454f84fe 0x15761f882b316ca 0xd6c7be8b2f076d))))))) (q (q (q (q (q (q (w 0x20e22d0c839059e 0x19dc04085a10402 0x8062e0819514f6 0x16860d88cb911c9) (w 0x389c6c983c30021 0x39cc04f90d51cee 0x6740408dbb1072 0xaba2d1c6771286)) (q (w 0xcdc11983ed222e 0x1e5439e8f21064a 0xdfc2d187610ec6 0x29433b88f105b2) (w 0x7c44fd8be68b53 0x321465c8ed712f6 0x3ac06c8f9910ba 0x16ae052867711e2))) (q (q (w 0x15c4119907d0d51 0x1cf47138e4317f6 0x14dc59480d708ee 0x168c2d4876317fa) (w 0x262c47885a10b56 0x44bc1bf80a50cee 0x80653d82010e56 0x2ca406b8e731e69)) (q (w 0x2b4479a45a1a25e 0xedc1f683c30796 0x16841948c211ce6 0x294897820111c6) (w 0xf2c568420186fe 0x39cc1db83ed21ce 0x5248b5867512ee 0x16861bf83291dae)))) (q (q (q (w 0xdfc8b58ba521e5 0x16a65d2819c8b47 0x16ae2fb8ab917f1 0x6f44b885c1112d) (w 0x16be48e88531b2e 0x212c41581bb111d 0x481c426447388e6 0x2ca489745b99122)) (q (w 0x13f48f645cfa3da 0x178e0a485a88bbb 0x1ad2238c1d908e1 0x160e26285850b06) (w 0x2e6c32d8f6b0739 0x2e7c10f458588ee 0x26ec600890e8c07 0x181e4de892711e2))) (q (q (w 0x2564026867d1351 0xe4e02683928c13 0x118e23186c1168d 0x17dc06b8a4706e1) (w 0x29a1b8c5cf0ad6 0xcdc05986512116 0x1bfc11082750b6e 0x18bc47d860d0de2)) (q (w 0x15d435d812b0d52 0x100422d85670ae2 0x17dc5f0802b18de 0xae23b872b0ad6) (w 0xeb443f81530b1d 0x4ec5e08b1d0c7a 0x1f542c384770e56 0x1f4c51c87df0ece))))) (q (q (q (q (w 0x2ecc63a8ad8814f 0xe7c1d386ab1e9a 0x1f4c51c87130e1a 0x3c421d6c7d5102e) (w 0x2ecc1cf83df066e 0x1f7c3d382eb014e 0x161c4768b0f075a 0x29c7f28f4c814f)) (q (w 0x1f7c3d388ed161e 0x17440498e6a814f 0x11dc4768b0f014e 0x402a049c5870b96) (w 0x37bc7ba40a78b7a 0x1a8c354860d04ea 0x31bc75c8213099a 0x183c2fb86910792))) (q (q (w 0x394c53d43ad8e56 0x23b411e82ba8ad7 0x1e9c39788e3014a 0x1f403d80eb01c6) (w 0x149c5c389e30fbe 0x3084417895d12b2 0x15ac4a888b911fe 0x42b42e18f9914f6)) (q (w 0x16f425080a70b8a 0xe9448c40e3898a 0x238c14680a505ae 0x1d0c8518bef01aa) (w 0x275c15942bb8ece 0x3cd48f6856b84ea 0x147c868859f19f6 0x25642ea85d3138a)))) (q (q (q (w 0x24c415d87df0942 0x392c47f88731842 0x42b42e18f990ab6 0x38c05385bd0b8a) (w 0x33ec2b5906e8577 0x407c89791df0cee 0x164c8f286a08ad7 0x174c28f856b214a)) (q (w 0x171485684a10baa 0xaec07180a70b7a 0x20ac16b83a48ad7 0x3546a280a5051a) (w 0x208409e90a317de 0x29ea2c7c8291046 0xaec040861d8b8a 0x1f7c3b387430b1e))) (q (q (w 0x42b405380e30ad6 0x17142e18f990b7a 0x45640408a7a814f 0x29c85685c31f32) (w 0x1752071c5c50b7a 0x210c24f82bb8a52 0x1f4c04088991c96 0x42b405380e31392)) (q (w 0x17142de85c31f32 0x405415d449f8ab6 0x3e6424f894f109e 0x16f42e290ad0b86) (w 0x38c4e487d3014e 0x3e642468a5e81c7 0x208409e80db13c6 0x2d440f88291046)))))) (q (q (q (q (q (w 0x29c0718835105e 0x3e642de85c5215a 0x23cc53d40b58b86 0x7ec4d340e38baa) (w 0x381458a8ac0893f 0x17ec504856b8e56 0x187e79b8f908b1f 0x18de5f7813b0a9d)) (q (w 0x11dc5eb84131701 0xed61da80a50e56 0x9e61de827910c9 0x1982209c2cf124d) (w 0x11ac02982950962 0x60438980a9003a 0x205c0ce8c590ac2 0x1e844e48a390eb2))) (q (q (w 0x2a626285910f3e 0x2a43b982b91635 0xf6446589bd205a 0x25ec44088a10c76) (w 0x249c43489cc8303 0x2aa416780b4852b 0xa547b389bd0652 0x2204450911901b2)) (q (w 0x29c5544295921e 0x290c8a14639893e 0x15a40fd8d5f059e 0x12822b4c6f9016a) (w 0x15a4396463d859e 0x4ec14a885d0df2 0x16f42218fc28ad3 0x15a44de80491316)))) (q (q (q (w 0x22844cb88cb0026 0x217448782d91102 0x58c0b58159052a 0x3a222b4c4c50276) (w 0x2bdc4b48cd90b86 0x1e4c3a0879f17de 0x249c11b83a50f32 0x4ec14a885d0ad2)) (q (w 0x58c45080bf016e 0x243c16c81591102 0x110a0acc8f102d6 0x262c41c81638b7a) (w 0x22848a281b9036a 0x10ac8f642959102 0x29b40ac4443a25e 0x110c89780bd016e))) (q (q (w 0x28cc841886882b3 0x1e9c47889270c0e 0x110e4dd8ff30fbe 0x1bfc2b4cbfd0d51) (w 0x1b0c0058013000a 0x1b0c2b44607899a 0xaa489e4569899a 0x16dc13a8567032e)) (q (w 0x44bc594906f17e6 0x26f4024888123be 0x265c465869b0d72 0x262c4ac86c302b2) (w 0x133c2e288a10b7a 0xb9c16b8607121e 0xaa626285690166 0x1b0c1548bfd0d45))))) (q (q (q (q (w 0x1fac31542a9899a 0x1b6c19d8421068a 0x201414385010dbe 0x1e3c525906f0f82) (w 0x1aac11983250476 0x26a45fe8b2b1bb2 0xaa44dd915f0cfa 0xbb417388f101d6)) (q (w 0x232c002856905ae 0x25a44ac85bd132e 0x133c2e288a10b86 0x44ec05a42a98c0e) (w 0x3c5c83740b5834e 0x487405a82e316f2 0xaa40ac85fd0bf6 0x7d48bf91ec85db))) (q (q (w 0x2ec405a433b8b86 0x2174176833b034e 0xaa419b8cd9068e 0x136205ac9bb063a) (w 0x2d44e7878f0f82 0x16f44ac82d722be 0x25a42e288a101d6 0x123c15d40b58b86)) (q (w 0x1f0442e88e50a3a 0x287c48742ed9462 0x477c33d854f0fca 0x92410d82470c1e) (w 0xad41368781058a 0x214159872f0e6e 0xf7c15c828f009e 0x7141f18a630102)))) (q (q (q (w 0x564465809d000a 0x262c4ac872b0552 0x1e2c3fb831d0b7a 0x22844e78a4b0f3e) (w 0x13142e189690b8a 0xbb424f914c810b 0x273c3c78085124e 0x22842de898b12b2)) (q (w 0x1b542e189690b8a 0xfb41fd81a6810b 0x20441c82cf1cfe 0x64a10dc337063a) (w 0x6c41818295034e 0x16f405982a90026 0x2bb483742478b8a 0x38c4d484a10c62))) (q (q (w 0x17144b482e30cfa 0x170c4ac85bd1316 0x1d4549428f816a 0x12844de80491102) (w 0x243c0d380e30722 0xcfc42e8259051e 0x1124123821b124e 0xcdc37786ed0a3e)) (q (w 0x4c18e80b5010a 0xaa40ac89971196 0x25a44ac80b305ae 0x22842de898b0b86) (w 0x217205ac4c50b8a 0x262c0e28969049e 0x2c1208dea8437 0x3cb48378247a25e)))))))) (q (q (q (q (q (q (w 0x443416f89270436 0x228405a88f1014a 0x170c2de85c512b2 0x1400580131b12) (w 0xa3e579912e816b 0x243c14a88691b76 0x44ba162c0a5124e 0xfe419390c91732)) (q (w 0xaa40f781790b4a 0x2c0098d890166 0x420c16f80a5000a 0xb148a680c102b2) (w 0x1400580131b12 0x5640d788a112b2 0x1400580131b12 0x25640d78ce485c7))) (q (q (w 0x2202176c1591072 0xc0e0d881ef0c8a 0xc9e44082950c89 0xc0c097803d0326) (w 0x4c6c480b305ae 0xf645080050016 0x16041fc81fb0885 0x15e45ff82951316)) (q (w 0x97c84183eb172a 0x3ac01e89bd0df2 0x5641768bc91142 0x2c0098d890166) (w 0x23c448780c1000a 0xaa41798307034e 0x477a01ec96905c6 0x2ce05a89591916)))) (q (q (q (w 0x1324141870323d9 0x1400580131b12 0x228205ac1590182 0x6f442e4193864e) (w 0x97e3b891de834f 0x2c92141cac71375 0xbca171c0d9037a 0xbb615480b3061a)) (q (w 0x10da171c33f05c5 0xbce0f88bb12436 0x2e419783370a8d 0x3b2181c24101aa) (w 0x97c4ac40ed82b2 0x12f441c430782b2 0x264c45089590102 0x2cc1c688d50af2))) (q (q (w 0x1c1c07683070182 0x1832076c2a902b2 0x16f410d8f2d048e 0x4c6c488a112b2) (w 0x2d405980050016 0x3b417680a5124e 0x1b4457f85e6848f 0xf410d82c52106)) (q (w 0x29405a8927048e 0x304059830d05da 0x2c00980051b12 0xaa4076895902b2) (w 0x3c420d403d9142 0x24604884848167 0x23c405ac49101c5 0x3ff40df8927014a))))) (q (q (q (q (w 0x22844ac885d0436 0x41ba071c98b12d2 0xe9210dc5a719a2 0x47b2123d0a3147e) (w 0x71405a42c59916 0xdac1b2906e85db 0x2d44938de505e6 0x25a4450895905da)) (q (w 0x170c2de80e31316 0x7bc8a642ed858a 0x116c095833102f2 0x1cac08d82310afa) (w 0x86e2cf821a860f 0x4d409981ef0a0d 0x1bc410d83070176 0x33ec042833705e6))) (q (q (w 0x324176851f22be 0x25640ac8013000a 0x47b489785bd01c6 0xaa4076890f05b2) (w 0x21645082c50b86 0x26f4493863922bd 0xa540c98247016a 0xb6407580851102)) (q (w 0x228448789590026 0x16f4071898b12d2 0xb1415480ed0b86 0x21405988f0810b) (w 0x170c2de80e3007a 0x237c459403d858a 0xf42e282c4810b 0x174451889f28167)))) (q (q (q (w 0x243c4fd81d1231a 0x29443489271102 0x37e44c540b59376 0x4ec077828d016a) (w 0x148e980bf017a 0x2d66a8814f0166 0x3bc4fd8df71315 0x3b66a8814f0166)) (q (w 0x47b209ac1e71965 0x300a0acd12f0fe6 0x122c70b419381de 0x2cdc3cc87cb1462) (w 0x21a4753815903a3 0x262c4ac8193124e 0x2d447880ed026a 0x474c0a7890f1102))) (q (q (w 0x25ec0028d510276 0x13489740b58166 0x474c0a7815901db 0x4d605a80b3000a) (w 0x7320acc24117ed 0x6947d284af0362 0x8ec21d915f08c6 0x2fec26382bf06e2)) (q (w 0x182489791ed02b2 0x171c2e0898b026a 0x4c00280ef016a 0x2d6059897b0016) (w 0x4d64b490f9175d 0x107c1b892051375 0x23c442e81351242 0x4d64b4856f0bee)))))) (q (q (q (w 0x75421b8f7d1071 0x4d40d890b721c2 0x262c7fe8dd90476 0x47b427e85f709ee) (w 0x56405a885d000a 0x1af40c189ba826b 0xb9c3e186a50f22 0x25a411990dd0a3a)) (q (w 0x13dc6ec8f9f1676 0x2ff4250848d0dfa 0x2174002895923da 0x4d40ac88f1016a) (w 0x17744c541358b96 0x256209ad12f026a 0x1d2c4de858704d2 0x21740cd897b216e))) (q (w 0x56687c85cb12d2 0x15bc40e86130725 0xaec7ae87d301aa 0x21748978ca90942) (w 0x25a430485cb096e 0x25ec09a80b502b2 0xacc14f0166 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429937823),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(17,93702598165047054264844328),(18,1040454120140644467),(19,15101321425),(21,1526541427682356833159441509095952000808728049619353616474),(24,98967925956747),(26,1040454121684197491),(27,9298276029017134923869),(28,16980386015),(30,120407127646320),(31,9335047882586253582369),(32,76472860120840854135791649),(36,2535548817783202240660741470543901),(37,567608602161276519391595796357003050434577),(38,127008559587443),(42,52174531574135881825911143057186021425),(43,277328793864097631546246447120),(45,9187518997881440100524),(46,537320987417808517285672173590),(50,1053953925718565030),(52,12618117929805699014681),(53,1040434330676306035),(56,7121154867514808877195),(60,8523359635189951357043),(63,118208171548817),(66,284745856257174233466464870422),(67,23576488605835282576654342),(71,123159664853081),(72,557131656484337686070839877773),(73,4746655842957007361353084870336603),(76,284754017687187851874803073046),(77,4564057202517696902927929792733329),(79,106115489833105),(80,708186330525489717430808944659),(81,1008905832937685025),(82,1581239),(83,8228234247457905778832),(84,436943330585811472800078864689718490275866),(85,1121525515335024754),(86,8670987650769452613770),(88,8671010166016729825418),(89,14698045552),(90,87421443268720),(97,1532080),(98,75868618540450971573862515),(99,8302034750497094869137),(104,4503239689706928515274841466798220),(105,15637840044),(107,1121525515335147634),(110,1013426478417846350),(113,1008923974879608944),(114,9799024774),(118,14966579315),(130,968374535333167216),(137,2799063426226298178262883138266385265043120243),(138,7195099482442398113937),(141,9298280536464919437427),(145,9187347842402962702496),(146,549710667369847190584061739146),(147,616562149832799962598647005329),(148,8302034751047589175453),(149,116561924391106),(150,1013416031379857553),(154,87421040345200),(156,1139534415615557826),(165,9224214310051323666547),(166,1825580289944514897476308764278790),(172,7895922622209968701537),(175,986394433817034909),(177,1013430325701976209),(178,1135012671697158205),(180,36574175444400187866800160),(183,619038029911384224600941641883),(184,869297544232173725),(185,4462669911486872350414054800654482),(186,27506087995559712257204246),(188,5111711971772808855189187672096916),(191,67705675727151245697269793),(192,41875448773280088379386084183920345114),(193,11437526309087280939033),(194,977399330331181209),(195,123705729622039),(196,626472924181688086187300266137),(198,549710667111678345793808564257),(200,4543799549293695357042302686322710),(202,15101321294),(208,864752707616120863),(211,684608720373817375),(225,869281600038445086),(230,460560846853634004508767567904),(232,156546007539287597799713708712786114355226),(241,240186967199498103152007438358),(245,9335065929973467701393),(250,139102583791803),(256,41376988287241959372722145942594379798),(257,999886538988003467),(258,121510666362994),(260,129208119795851),(262,32040223802813787805122570),(263,710612342524821478048868286486),(264,8523413693229826498733),(265,873790146729820294),(266,869295894494969993),(267,37782326473739374294351901),(268,124804368777350),(269,344407132312296783093466719334352792297584),(270,1013430876934242448),(271,1013429227600052418),(272,873793445264703622),(273,1117019716349132998),(276,156547503123621811077211596800599508926496),(278,8154442783510117376146),(279,1121520016837673154),(280,995415927595483293),(282,1324114368224616454),(283,711654510548230177),(284,626472621950201667229092167795),(286,864776895597092923),(291,29318849468124207614500886),(295,3579060206900091281433),(296,239478555724302879372056982676053456799775627191435274),(297,277330306866150144393750085666),(298,871585958027008451779867836448),(300,1121515617918664857),(302,1139532215182966941),(303,102816283836495),(307,864778000074915873),(309,74961997971732838896312468),(311,134705946517685),(315,15101321246),(316,71031291804397131225342067),(321,1135043453391888496),(322,106114953126023),(326,1121496924475826326),(327,55313890563358362695893018),(328,390660774542806199975480254115423709274138),(329,15101321329),(330,8080547689484381978657),(333,1013426478418247825),(334,55616823422429918951276679),(337,12953485489),(339,76473745609629776360145010),(344,1049465722005487786),(349,12986944724889504055321),(350,123616834470152191827386402),(352,37783396492999085485949016),(360,1013430876934234265),(361,27808651527870649867649046),(365,4543811938369037011041481656680479),(368,100617462112370),(369,37783174906860529969782809),(370,102816485367922),(372,1121499123901980838),(373,102816619585650),(375,102816350888050),(376,9335065932723790733506),(378,136345952133207),(379,1121523313090437255),(380,842273747646120104),(382,75263934179643328942039193),(384,67708037221149852310782048),(385,4685689750140287643089313355522074),(387,6957799542589897555175609923253280598288842369977315104669048738698354719),(388,1117021365481447511),(393,67103537422388229521866887),(397,8302034753245873905809),(404,3914940843157395123115444261830678),(405,15772180667),(406,123709756268701),(409,75263934305757314929655965),(421,10201194520),(423,11806461178465904492561),(425,1121523313359126711),(428,8302034738949739716753),(429,123708011643025),(430,1139548159443673269),(431,98967590625448),(438,828762948831117480),(440,75264303281179431298916466),(443,8302003221998886633617),(445,5111781296717240300404234865836184),(448,708167596012793995239099334743),(449,102816753811622),(451,37783396492984790827851801),(452,846779545558401138),(455,1013431425616593053),(457,8523413693229624975475),(458,968376734893293623),(460,5132068675007412683628227620937880),(462,75565907470199748631527538),(468,6369414459848823588067810228781066),(470,74962071826275776488341618),(471,2535585955985303265378411156332566),(474,8228216236909767401625),(475,1121502422503915692),(477,8486515705333084250312),(479,1126002723260719243),(482,8080516178031825715357),(484,136352529449062),(487,76472638683373868250554515),(488,9261278941581518512273),(491,41542938950239637353168559551859097753),(498,1245208),(499,8302003221452083970208),(500,5111781285532056648456095901614112),(501,1139534413803233425),(506,98967926169768),(507,8043645194136902647841),(509,1121502422638133416),(510,118208171524129),(513,56524034345510701504708722),(516,14942313105852063088706),(518,98967590600871),(519,864778000343892001),(521,97316510761024),(522,76473229073769164979773555),(524,869296444452053127),(525,12282380438),(526,75263934305749616066535569),(530,8671010165468115255410),(531,1022573837773095336522956595222),(532,194620672491619),(533,1058472916428152946),(536,117661167575174),(537,869297544232173721),(541,1004422575752052904),(542,1121523315372531878),(543,616562149832817967101484728465),(546,68010047315124624687243378),(549,8523409194577598709928),(550,63145956778113885530151118148204986424),(551,65289669010057027776749704),(553,12081045649),(554,1008911880117485601),(555,68009899646605239398834316),(556,75263934305757315601023136),(560,8302030246898474434674),(561,9150643533480057020530),(567,209530010150096005081521412084636491548285924710367238),(568,34155733486830477442940945),(569,864778000075456545),(570,106114684551325),(571,14967038066),(572,76473745537560085748187317),(574,626468692572317011062667362419),(576,129207449002171),(577,557138609062179067750801113233),(580,8302034751046850683025),(589,12987052816778052313120),(590,864778000343957537),(591,136902150922385),(592,15033565265),(597,7121235940555579695257),(600,14942159955973048975366),(604,1058472918575923314),(606,1004405532650586257),(607,878288799226003489),(608,8191327264458348617875),(609,864776895596863519),(610,67),(613,544751652661596248284513599521),(614,120410684416114),(616,1950149902479065120),(617,619037123106316535034809565299),(618,981901281160478835),(619,1179664),(621,9150625516331157872755),(623,9150639029878819053683),(624,8265105218154795892800),(625,57128423450335020332531856),(628,15101321330),(630,1135043453391888462),(631,623997043918442713819720876147),(632,455616342022563348727372857480),(636,1058474021040709819),(638,15772426354),(642,1134992873239355453),(645,710635617851608818881090895904),(646,14564253847),(647,864777999538323489),(648,1008911880116879393),(650,67103352950441143818174599),(652,67102467362582377184501824),(654,12618009843414642122777),(662,299616249518986732075724759071),(665,1013428126678753425),(667,1008928926708514930),(672,623987672972327153182689853522),(675,19647258430245742634549270),(676,12281839674),(677,9187582042779671871669),(678,8670879544582354321523),(679,137454725587098),(683,614086269754220188250242482320),(684,65288156192370657376477319),(686,106114684616864),(690,1099002568859426930),(693,71032730835103356953215091),(694,104576326557677776622018591),(695,819738702582046743),(699,619037123143232549430729719923),(703,67706967156870089911959585),(705,2515308503280075556285756197109812),(706,75566534713565092871889010),(711,8486506696482615640179),(714,168796671290074395025922142542957067337753),(716,8670983144970533838963),(720,2776762678867346089271965447441785268572774422),(721,4421956529798799172582221770121238),(724,18136064199188913963876374),(725,75264303285687431120363634),(727,8228229747156544340001),(729,8302034751047320739985),(731,1058470172212830381),(732,878307491057958945),(743,16711491698),(748,1062978720179241074),(749,6937198168602709920719459677266008),(750,1843314),(751,12483174458),(752,1400651923061030938),(753,27505276271257128777539606),(754,9334926302439617380466),(755,1013431976446304413),(761,2031736),(762,999917329071677587),(763,129208120270962),(764,15705358563),(765,15436898419),(766,15705333875),(768,837770146072289395),(769,557140121178954527385664888977),(772,122606217748592),(773,5801393134317497642352485331558432),(776,4464575984432851640345),(777,13651613032275862511698),(778,864776897878794299),(781,2332739577330310856690096788619295),(782,14967070750),(783,6863017558367844589683),(787,75566202636138019198263410),(788,37782916774043986778521632),(790,13282196222757367775272),(793,1013428127618302105),(794,1121515067961319577),(795,708177269005775367171972792351),(798,123158255771729),(802,37781108803955435071840278),(809,11806208974138261200928),(810,76171551066228664659706028),(814,2535581007851665260734022372622370),(815,106115221422141),(819,15704391759),(821,1135037413930041489),(822,999905230819926155),(824,138554371571884),(828,128658297274458),(831,105565264421008),(834,36574175444400737622622240),(835,41210571096637259610190926189960413270),(836,37783101264017565484982304),(837,837770146273615987),(839,134702456807590),(840,136354945843335),(846,581901642158441217897450758258),(847,4381495708741934918596408827347078),(851,1126034061355532402),(852,1126024165750882418),(857,9187491965288492294297),(859,10884029392041627942946),(862,136905640812658),(863,9335110974215340597362),(864,139104664068210),(869,10469908508),(871,1117027411990839411),(872,1135041810500321395),(873,1135043461982617780),(881,3752530530693246216296961308573718),(889,7674750846158937096327),(893,76170849999845027240927265),(896,16845856882),(900,76171587955210463672459450),(903,94905288935630121780789279),(906,37222805979643794931873890287651733537),(911,614089292400851160443544469618),(919,14351864145614343323654),(920,13651153631026661179442),(921,14499438098204019736582),(922,14315123789751604543522),(923,15089733908562725388294),(925,999886538988003475),(926,3449143),(927,3481969),(928,3514655),(929,3547451),(931,76171551124775457265172594),(932,3547409),(934,4612122915974116999197),(936,3514649),(937,3547417),(942,1116998272919207993),(943,1121520016703488160),(946,1121530462063755417),(947,3547423),(948,3187043),(952,129205167079578),(954,710652844971044110869247524896),(955,1765467131706925062),(959,67103315962349363724951686),(966,29319845686869884500394006),(968,3547447),(969,3383611),(970,3416379),(973,14020088512500852293692),(979,3547457),(980,986376289995923603),(982,309521584070549423609721593878),(983,106114483200153),(984,15052993570294320398402),(987,1008911880251637793),(989,3383639),(991,284755528881373903497283764246),(992,3514711),(994,7969808679346279465096),(995,1013410532143898771),(997,3514715),(999,1103499570611110003),(1000,80273610948720),(1010,8276139231400080858977336694308914),(1012,75565981279710536294424733),(1014,1441245343609454624),(1018,8191075032089131925651),(1019,3416435),(1020,3449203),(1024,963870386419859479),(1025,123709487833112),(1027,981886983951990811),(1029,287236849089221411937397956634),(1030,309521584070549424160954171448),(1032,968361891486474387),(1033,11585118278274758623261),(1035,3416445),(1036,8043748796172604792967),(1037,37222805897928568520630582733133504544),(1038,3383667),(1042,968380033428332691),(1048,623978001565770236149292228686),(1058,1008911880251736097),(1068,1017928977057505394),(1072,9187537022178104402101),(1076,864793393506418749),(1082,842273745968218226),(1086,9335174020214560358581),(1089,1040433231030558870),(1093,9150449851754554531870),(1097,842273746773524594),(1098,1040432681274564761),(1103,606662256222175263997708968090),(1109,195),(1112,864771402066083904),(1115,1058448728917270685),(1117,80273610948686),(1122,1008886590141939808),(1123,127006882013353),(1124,999887088878067851),(1126,1022417731398590602),(1127,75566387144096309264662698),(1128,106114483200145),(1132,1135006073687965820),(1142,1499200),(1145,13023797680640209903647),(1156,389297982911288827668288268795826355191814),(1157,15436562490),(1168,15772401778),(1169,15436611648),(1177,1277980),(1181,98967859069096),(1186,58033826439365945212018721),(1197,7708108006276379231926934898696224),(1200,75263934301257564599484531),(1202,8486466127797655748697),(1205,842260551895662620),(1210,869293695673106577),(1214,7158106903557298151558),(1219,70125962426643834552836167),(1222,557138912031665881535650955416),(1229,309514329630111447007919161370),(1230,117269494288334069109948482),(1234,100617461899411),(1237,83566574952471),(1238,16644882552),(1239,16913318012),(1240,9224493548622994382962),(1247,103372345069028722682322966),(1248,8191178614880561422481),(1252,3383583),(1253,2629919),(1255,11437373169657520209951),(1256,12550856816),(1257,1117015863091658841),(1258,10551947470165694996502),(1259,9335110969819709972653),(1260,3449209),(1261,1008911880251097121),(1262,8264979067335235330075),(1263,1008911879848984609),(1265,29319698112917294823981078),(1266,36574286124865180886564896),(1268,8117283551094550700171),(1269,873798945171775626),(1270,1058448728715944075),(1271,33853022344527157685223464),(1272,69823657419017042332819571),(1273,1059731987518848873676346228762),(1275,15772115110),(1276,101167351931015),(1277,981870488190722141),(1278,86441553801713007995387935),(1280,1117021912754765944),(1281,828762947153240211),(1282,999887088878035079),(1284,1917158),(1286,8523233532200489115763),(1287,123705729663121),(1288,11437526296992653131814),(1293,2629947),(1294,1445688469694595114),(1296,842266599142613106),(1297,105563720744993),(1298,1121523864993988761),(1302,999917325514956953),(1303,1540350375411466262),(1304,3514721),(1306,1445708812874547232),(1308,3383643),(1312,37783211917454912755327005),(1316,29319845722916825407553568),(1317,3383607),(1318,309521584070535900715876286496),(1320,2629943),(1321,19647073926779507122053142),(1322,12654984380961251581974),(1324,36890539538093969435535748832676757656),(1325,3449175),(1326,1292580927314640918),(1328,309521584070549423609117614102),(1329,26296202859679909463449626),(1330,5111781309412621797995152076537970),(1332,106114483224733),(1334,127005875388566),(1339,14315123807345938333762),(1341,1294366),(1342,12885827648),(1343,1572928),(1345,129208119943351),(1347,1135044009322422387),(1348,8191336271657335070835),(1353,56825306493165181198278796),(1355,129205167063206),(1357,122060220686486),(1358,129758144315579),(1359,118209782218911),(1360,1121515066753458290),(1361,18136064257745605194104854),(1363,76473782579684614801662067),(1365,15503646896),(1366,3416411),(1367,623997043586536433429639331955),(1368,12765664863547799822362),(1369,6863013045421294633075),(1371,1121520564580032626),(1373,15503646890),(1374,15436333086),(1377,15503745190),(1379,1134973634403524720),(1380,9335169523759543853171),(1381,12550799499),(1382,123705729695889),(1383,11806461178467179749408),(1384,9298280536463375671411),(1386,1135030266030686301),(1393,2332704912893443004169322554933270),(1395,1121511768487010418),(1396,9298010295746184970396),(1400,8301904116411758010391),(1401,571983612040409045366091284506),(1402,75566202600093828680663154),(1407,1135041810835865715),(1409,128655344058506),(1410,126456052400279),(1411,9224493557419087405170),(1412,37781330205425513064038426),(1413,122060489023623),(1415,83569393803297),(1416,999899733261762707),(1417,37783396492986988307603485),(1418,1126029114626760843),(1420,1414162721943117850),(1421,15772115120),(1423,34758831188952601950732314),(1426,309519768837001462063827255318),(1427,1139548160517701813),(1429,73752813929218680074698866),(1430,12684992682),(1431,1548461),(1433,262466865186225991416331452422),(1434,128655344058523),(1435,11585073225236054728730),(1436,1017936124017287282),(1437,15503532177),(1438,6510223377),(1439,1126021967331745946),(1440,71032915261992454740557938),(1442,4543809461581083362354806909968480),(1444,837770698042974323),(1447,11812429963),(1448,9298280524369485758579),(1452,7785363769252576936051),(1453,13872496542762007986201),(1455,1121515067424448672),(1456,15771943051),(1457,106115422724241),(1458,106115020226720),(1459,1855551773201891388),(1461,74960522106096258303393944),(1462,6863013045421898522739),(1463,120407261962379),(1464,842273747041992818),(1465,1013431976446238880),(1466,74961702850856956909060248),(1467,837770147884507251),(1469,106115221528736),(1470,1013431976714641568),(1473,1013431972620615825),(1474,477896845173195353846318374943),(1476,75564800543959236167942259),(1477,9150269686871960772624),(1479,999917328870744214),(1480,1400655221998616608),(1483,10551929440923711389721),(1485,8338932741693915963506),(1486,626465065610260106654147494003),(1492,9187491980683735875734),(1493,309514329630138468605683433504),(1495,29319698144468883111936022),(1499,1058473471284396146),(1500,26599578080272879938953242),(1501,10551803340134145040406),(1504,12765709902292852490266),(1505,75264192600714991256404137),(1508,999886538719543441),(1509,779210706667053190),(1510,716157013416132753),(1512,16926990841650492131721238),(1513,7453250304037310570635),(1516,75564763627946491797192819),(1517,9224493557421100908658),(1518,1589788262728417302),(1519,999917878962176135),(1521,1013416031648391321),(1523,3579082731498452025370),(1524,109413756493959),(1525,9187519003930700210345),(1526,1562802403186180128),(1527,10551929453568162258970),(1528,12282306710),(1530,116010826260627),(1533,8671010163816297185394),(1534,1859698),(1539,1139534415279677597),(1540,299616249482075199291347124249),(1542,12765561280205473407007),(1547,999899733328912537),(1548,106115020226593),(1549,8043492068451037167649),(1553,101167352135815),(1555,1013431426622922866),(1557,8302034753247283249305),(1559,75264635322574957228515506),(1560,9224362949182877229083),(1561,4612208486017445355549),(1562,1044962122311319752),(1564,940939013525403965817992208413),(1566,284744042757759830836367278102),(1567,9298285042264241316042),(1570,7674534665130150518817),(1571,12618117929806504124441),(1572,344407298161287724538416036308078697906198),(1574,999899733328912519),(1575,7626953570371634206016490371997718),(1576,2332638054761113460441623981957146),(1577,123709487833241),(1578,269902967976462551764787347462),(1582,3039579),(1587,37783175050993312446734415),(1590,118208238706841),(1591,129207784661131),(1592,11806461196059701379097),(1595,15772401851),(1598,12987070831177367224352),(1599,1585320401054588960),(1601,15772377247),(1603,15772377303),(1605,15772401883),(1606,37783211944481459865616416),(1607,37783211944482009621430304),(1611,66496823744058005826723980),(1613,7158165463545855164550),(1617,1666466566462398514),(1618,8043645194137707954209),(1620,999886538988011665),(1622,120407261962397),(1631,11806479192865622130720),(1632,11806479192865622065184),(1635,3579060207452397232153),(1640,1139539913106366621),(1641,16980467934),(1642,995394484165582994),(1643,12953542829),(1644,1116998272918880313),(1645,86441553675610017862246425),(1647,8670992149968684671127),(1656,12987052816778589241376),(1659,35063091916325800731099158),(1660,1139535512979595432),(1661,1121523315305160857),(1663,12618090910408166268950),(1664,12618090910408166268998),(1665,1523770),(1666,8191178615430451511443),(1668,1139547609419415733),(1674,2332704912893443004169322554933273),(1677,1126020315916681355),(1680,136355079987377),(1685,12953370769),(1687,8302034753247350628509),(1688,37783396411922745173434393),(1689,123615100291544634567647238),(1692,1126002723327918234),(1693,309502843506551433487194472470),(1696,1490998),(1698,100065222246431),(1699,60147638590542702428028950),(1701,129205234262170),(1702,129205234262043),(1705,981904030141407378),(1706,126456052400262),(1710,113643491624268673533354039),(1711,106114214731921),(1713,106115020071065),(1716,8117414157133615882380),(1717,1139548159443607725),(1720,12953428128),(1722,1126003273486385299),(1723,544755278406032920444406988938),(1726,711654512695975969),(1729,571996609764109550677930729494),(1732,873796744135131270),(1734,8486502191235264069766),(1736,127005942538390),(1737,106662426919046),(1738,8191075032089131925643),(1741,999917325514956947),(1744,75564136312516954435280947),(1747,111829918476942290041921591),(1749,11437499272096421175334),(1750,1445686270402904102),(1751,1139539913039519931),(1752,8670974137219241312424),(1753,12282314887),(1754,963870386017198219),(1757,837756402579406875),(1758,810742502202261534),(1759,12617969311018801094687),(1761,16643981391),(1763,1835104),(1764,12987070831177165439005),(1767,100617260572807),(1768,999901932284960791),(1772,1040455773099180166),(1774,37783212025546253091168285),(1775,1126002723596443818),(1779,995415378779332754),(1780,65289410570967669760229511),(1781,102266192576650),(1782,129204227285131),(1783,139103993348269),(1784,12416581801),(1785,1515689),(1795,118208238706823),(1796,1135026963334570077),(1798,9664323600),(1802,15503540359),(1803,12765583798203610259485),(1804,1135026959375114318),(1805,129205166858375),(1806,1135028616763613340),(1810,9224407989576258773170),(1811,15503589511),(1812,9261310487122358526118),(1814,11812397191),(1816,12987016787981905813536),(1817,65289410557456870878118033),(1818,12685017261),(1825,9224430507025579278504),(1828,75264155684704996470218931),(1833,9664323615),(1835,9224371956378910826579),(1838,129207515447408),(1839,8670969575337510789149),(1841,14295900304),(1842,963853889651286094),(1843,1121515066753458342),(1844,37783212025555599678210098),(1849,15772025005),(1850,7121294485151041167390),(1851,15772024971),(1854,34760233285634986286137366),(1859,12765583798204147130397),(1865,65287861012938631364616327),(1866,1008925627905581208),(1872,9150296712868308394014),(1875,1008892085954682913),(1879,36574286205931623916429337),(1881,1121530462734835865),(1884,1117019716348870822),(1889,873798943695364234),(1894,9298285042264240914602),(1895,9187577550726460014753),(1899,981886980864598043),(1905,124806650757288),(1906,1117019716348993704),(1914,619035913590084008211354206364),(1919,1008911880251703329),(1921,103367622207080622914215958),(1924,136903225057464),(1926,9298285042264240955562),(1928,127005942538418),(1931,1058472918978617513),(1933,8302034751046783672473),(1935,1040455773099319430),(1936,11437499272096421175318),(1938,1121521114201645228),(1945,122601586999374),(1946,98967590600782),(1951,128658297012282),(1955,11811512359),(1956,1008905284121591904),(1958,15704997946),(1962,15705309280),(1966,284755528844462396549617623062),(1973,15772115113),(1975,65289927079803932852248712),(1976,999886538786676871),(1982,106115489857681),(1983,284752808613717738307371589654),(1988,130307631538349),(1991,720663361889706119),(1992,6863017558368784269427),(1994,136354945843366),(1996,1753174),(1997,1121530462734844057),(1999,15772000401),(2001,9224362949183415074843),(2002,87421711753363),(2004,15503589545),(2006,1499303),(2007,50478224155869445255217178),(2008,1121502422235340957),(2010,117570471175457090184601610),(2011,9224385467731911786650),(2016,11843327642267988451354),(2017,9664593951),(2021,19647258443769736931442730),(2024,1121530462734917785),(2025,571983611118188938019704406047),(2027,1126029113016328365),(2031,103916131229862),(2032,15772426459),(2038,15705047104),(2041,12987052816778924843040),(2042,13651113095329869389874),(2046,1008923974476628057),(2048,15705260122),(2049,121510666264714),(2054,981904030141407387),(2056,107),(2058,9664471121),(2059,1013428677844271264),(2060,75264635291046463315312792),(2063,1139547609419391129),(2064,122060287795286),(2070,1134992875521056829),(2071,981870488190181403),(2072,842259452384034928),(2074,981870485908709403),(2075,11437814554856864014358),(2076,206716307021912),(2079,7674768860558251925640),(2080,11806956639297712128032),(2082,1116998272918601785),(2086,981886983952621703),(2087,66498483964537087903039633),(2100,1116992768381034553),(2101,810742502202245148),(2103,98967590600816),(2104,129208119910539),(2107,284752808613717738307371589657),(2115,6862891410292029530143),(2119,136349106503711),(2122,869298093987930257),(2127,869297544567718041),(2133,869298093987963033),(2134,1008893188419747873),(2136,869297544030847121),(2138,5132068675008150598438717417259160),(2142,981883686357368922),(2144,1116976276981882958),(2146,1139547609419407541),(2152,1134992874514653262),(2153,9298122867041077305433),(2156,4543737650481146651058823999266847),(2158,12081004712),(2160,702645112270495777),(2164,8302034742800446333073),(2165,284753715345052498618726211606),(2168,1022435325195247754),(2169,86446239720617418101612566),(2175,999886538987937931),(2177,7158160953350030549130),(2181,968374537212387475),(2191,846820508149126327687409426454),(2196,15436873824),(2198,9150593984536695742522),(2199,230),(2202,10604118033),(2203,7896012694752607789190),(2210,711654513232969761),(2213,8486484127351483146333),(2214,79172354039839),(2215,15772164269),(2219,9335065933272942092441),(2223,1117015867252408409),(2229,981871590654828571),(2231,16980426974),(2236,76171551066211067641282694),(2239,138554237534395),(2242,626456299680560257235109888134),(2246,8191300207120281772121),(2249,1139539913509257386),(2252,15436824666),(2258,1785946),(2263,122060287959235),(2264,614076899472173896322188918918),(2266,94907539740198321588387890),(2270,127008761233591),(2271,702645114417717281),(2272,113643639274792352479641625),(2273,684613669787197518),(2275,684626315714240545),(2276,74961924229789240857280646),(2280,8302034753247350628511),(2281,842260551895662704),(2287,1917007),(2291,16913350780),(2292,7932964730244871307328),(2294,234),(2298,27808651527885493341773846),(2301,8265145765399077544083),(2304,284752505349182113926925770781),(2305,12765664862997775466522),(2312,16912449615),(2313,2064508),(2314,136902151053472),(2315,119853277724753),(2316,14630469711),(2317,106114214789273),(2318,124807523049625),(2319,864777999538044961),(2322,15033172047),(2323,14967038048),(2326,837732760126152755),(2328,94912114086816708076716054),(2332,2398324453952576544793),(2333,75567051303460099660882090),(2337,11806974655895244832800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2450152 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dd44de85b11aed 0x21744b486d5070e 0x2d4423d8a588327 0x26ec1998cd31cc6) (w 0x47b40d480af0326 0x3414478800b0026 0x262c0a785c103c2 0x2cc4bd84b702b2)) (q (w 0x2e0c05a813512d2 0x53c0ac898b0b82 0x2b3405b8a0e815f 0x1efc6e881cc829f) (w 0x3ff44fd90e10c12 0x12dc05a814f1316 0x2cc4bd813512d2 0x81c682414f815e))) (q (q (w 0x73440d8161014a 0x12dc4c58ffd0c12 0x71c059897b12d2 0x220405a885d1072) (w 0x5642e08b1082b3 0x64e09a80af029e 0x872103c33f0109 0x1e3c2c087c1145e)) (q (w 0x87625b8f211a2a 0x26fc2af858123a1 0x2cdc3cc87c10f96 0xd1c1f789bb073e) (w 0x249c0f6821d066e 0x20e40e38141040e 0x81e25b88f10b82 0x1e413f8b2d1a95)))) (q (q (q (w 0x81c487912f23da 0x5640c9856f1102 0x4d44b4814f015e 0x2cc4bd80b510ba) (w 0xc7406f820680f3 0x64c20d88f08327 0x2dc05e91d3121e 0x22040a7815900f2)) (q (w 0x25ec0028969015e 0x4d405a885d0166 0x40c885841a80f3 0x50462840af80f2) (w 0x249c4408869067e 0x243c0d881ed03c2 0x8e458989bc829f 0x145c5d485351376))) (q (q (w 0x6a444080bf171e 0x25ec009814f1022 0x4d405a885d0166 0x243c8f685c70206) (w 0x23c403c800b072a 0x397c0e8414f815e 0x27ec870813b02b3 0x25ec40881a91102)) (q (w 0x40c09a80b50166 0x243c8f689590b8e 0x23c403c800b072a 0x64e0a7898b015e) (w 0x22044fd814102b1 0x32fa0acc90f12f6 0x39740e8c587146a 0x1dfc49384a1067e))))) (q (q (q (q (w 0x64c0d88159104a 0xe54487814f1316 0x4c002895923da 0x2174059897b0016) (w 0x1e42e38135016a 0x44d403cc0af11e2 0x2d60fb80af9072 0x3f0a0a7ccd323d9)) (q (w 0x1e44508013018e 0x26ec2958d00818f 0x2f453b828d0846 0x163402981790e5e) (w 0x7cc4d285810b16 0x2ac490180e90192 0x1f043e589d50702 0x232c04e89f30e82))) (q (q (w 0x2bcc4d4870b132e 0x25ec03c88a11dae 0x243c1d380b30bba 0x27626280a5124e) (w 0x83205ec0c712d2 0xd341a4879f0ca6 0x21744e480590c86 0x6742f1854702ea)) (q (w 0x12dc05e80d501e2 0x17744cb80c712d2 0x1e44508ed7074e 0x25ec0528927121e) (w 0xc0c04e40598166 0x1642df8969225e 0x22844878ed7074e 0x29449380b300f2)))) (q (q (q (w 0x55c8c2405993a2 0x2760058013000a 0xb7c6f98ba906f9 0xe40528a6d0182) (w 0x4146c8800b020a 0x26f401c916f0016 0x148c2ca40bd80b2 0x5d452d846909fe)) (q (w 0xe0406d876323ea 0x22844bd8997096e 0x31e262885d121e 0x2cc06380bd12d1) (w 0x17740bd85cb00f2 0x1644de809d014a 0x2741f58fc2813b 0x22840098059137a))) (q (q (w 0x4c1ac405980f2 0x1640de885d0a1e 0x29449380791142 0x17bc719838e813b) (w 0xf4c14f809a817b 0x120c6b490311406 0x9c4d280bd0bae 0x3c41f58091013a)) (q (w 0x143c0de885d0192 0x29449380590362 0x1e44508013000a 0x2463fb8da680b3) (w 0x40c43de8ac7121e 0x15442418dbf1376 0x1e445080050a3e 0xfac064805911e2)))))) (q (q (q (q (q (w 0x25ec2ee84b70026 0x97c487409b8166 0x17ec08d89bb0a5a 0x400c61f80b9016e) (w 0x17bc05e8581071e 0x9c4b486670136 0x25ec00585bf032a 0x23c405980791142)) (q (w 0x7cc06485dd00b2 0xd6400983eb07a2 0x1e44508fc30026 0x27638286368137) (w 0x3b5c05ec8a123da 0x3b5a063c8a1172e 0x1e445080b316c6 0x480c24a895881d3))) (q (q (w 0x31c0de892701d2 0x1f0c3de8767155a 0x22844d5851f19fe 0x16447880af00f2) (w 0x25ec2ee809b10ba 0x46c2fd40c78166 0x400c1c38c3f1376 0x199c2f789bd071e)) (q (w 0x256439580270072 0x4c25b80c70912 0x1774059897b0016 0x26c42e805911e2) (w 0x14cc4b44059815e 0x16600980af00b2 0x26e4878ed71879 0x256202cc0b500b1)))) (q (q (q (w 0x2be90185030926 0x1d84556897b096e 0x40bc0ce876314b6 0x1e445080b300b2) (w 0x25a42df814e816b 0x31dc8f640c7816a 0x26f461c890f0b7e 0x1e54440897b018e)) (q (w 0x6743b08817155a 0x22840598059205e 0x2d605a896900f2 0x10cc4dd8b13121d) (w 0xfac4de82cf093e 0x45140da89271072 0x4c05a81b1046e 0x228402c888112f6))) (q (q (w 0x17b205ac0b300f2 0x7f429f85bf06ee 0x3ac4b489ab01aa 0x453403c88a1016a) (w 0x2d603c88a112b2 0x2bcc19b8bf51b19 0x232c00280a9197e 0x1e411b88a1205e)) (q (w 0x26f40528927205a 0x41444080b312f6 0x243c4ac867b0016 0x23c402c85bf13a2) (w 0x3acc4dd40a9816a 0x36c3558ac710ba 0x25a425b82d31482 0x25ec4de85910152))))) (q (q (q (q (w 0x2cc450902f1102 0x23c40528927046e 0x2a603c8059016a 0x8dc4878869051d) (w 0x2d447880a5124e 0x3540598059205e 0x23c44e880791142 0x296c05740c7816a)) (q (w 0x6743b08763155a 0x40bc4bd84b7018e 0x249c11b80b31142 0x16405a88f1014a) (w 0x16b42f5405980f2 0x47b2057c03907ce 0x2a4009821f08fa 0x106a063c05912d2))) (q (q (w 0x2c08285170182 0x2d4478805912d2 0x177406380a90072 0x2a626284b080b3) (w 0x1022060c4c50e6d 0x131453b40c7898a 0x41626287b081d3 0x1cca0abc4c50e5d)) (q (w 0x131432e4179898a 0x7de2628d328327 0x3ed2024c4c50091 0x13140a641fd898a) (w 0x81e2628250829b 0xa42043c4c5010d 0x1314484421d898a 0x946262899c8473)))) (q (q (q (w 0x47b212fc4c508dd 0x602134d12f0972 0x2ea20c0c8a1205e 0x11dc5cd428d8b7e) (w 0xa4601c9156851f 0x1c2154c03916f9 0x17048e840718016 0xb16382854e857f)) (q (w 0x379a169c7010c4d 0x440c422d845a 0xb9e052851885bf 0x93a176c0a516d5) (w 0x1cac2c2424f837e 0xc0e026837085e7 0x2d0213cc22b04f1 0x2948d8430d88ee))) (q (q (w 0xcc6052837a864f 0x2fba19dc2451565 0xf521a2c0eb14ba 0xb3c7be8b6508ea) (w 0x9cc15080668693 0xd361a3825e80cf 0x354a1b2c15701d1 0x2a844d8835717ea)) (q (w 0x9f48818a6c86e3 0x4fc04c427d919e 0x266443898115aa 0x152a09fc341189d) (w 0x9641b486ef0236 0x1b433582aa86f7 0x1b613982c91bda 0x1a2c06a87ad10b9))))))) (q (q (q (q (q (q (w 0x17744de89bb0676 0x3e6401c80050cee 0x23b489781950b7e 0x9ce0ca85bd2432) (w 0xaae139836313f1 0x180419a82e121b9 0xc11f8deb17e2 0x225c0b285a28677)) (q (w 0x39f40b984cb1206 0x147c2eb82d70616 0x1a3c7338c231d9e 0x9b427e8f251fbe) (w 0xadc5818deb01a6 0x29431186210be2 0x413401c80050006 0x16fc7cc85c10b7a))) (q (q (w 0xbc06a82ab04e6 0x2af2069c33b005a 0x132c0b2850b21e6 0x175c16b830b02e6) (w 0xd5c7338ecf1846 0x140528fdf0d1e 0x17042de904d0072 0x17720b2c2ab04e6)) (q (w 0xae40b2800716ee 0xadc6f58e2d04da 0x34c01680d50006 0x17f4311402d8676) (w 0x36445f480d39c36 0xbc0694165848a 0xb741c140d3848a 0xb40b280d3066a)))) (q (q (q (w 0x27dc50484e9048a 0x2482016c02d047e 0x27dc01680051566 0x31448540d3847e) (w 0x59611f802d0e5a 0x134c4d6864d0c45 0x67409d897f0e06 0x16747db427381aa)) (q (w 0x182c44384af0e06 0x2592155d1c1188e 0x1934526867d0c46 0x1c0c26983a7109e) (w 0x9cc155885310c6 0x27540ce8bbb0276 0x229a139cf9901aa 0x9cc42188a52382))) (q (q (w 0x447c40342739f32 0x3147338b090a3e 0x2c2c39690dd0c16 0x1eec4ec827316ee) (w 0xf8c3cf87a31392 0xc6f5802d000a 0x3e640b2802f04da 0x43407d82b50572)) (q (w 0xadc06980d5020e 0x3302017c23f13ee 0x3144d783a7143a 0xb4197872d05ae) (w 0x594017833704da 0xae4069810d056e 0x23b411f89f7056a 0x29ec33b81a6805f))))) (q (q (q (q (w 0xbc052826711da 0x334c06980fb020e 0xbe0168921005a 0x6f44c5835910b9) (w 0x250c11b850f038a 0x4aa062c9271142 0x407c362906f0c6a 0xcc3e840d39286)) (q (w 0x7bc09981370192 0x10b423b851a81f7 0x1f44067812b0d9e 0xdd401d8f6f0262) (w 0x7bc4a180fb06ba 0x1cd4124906e8077 0x11c0b981fd019a 0x265c0f7803b0016))) (q (q (w 0x1c9406980d51196 0x3ac7cc80d910ba 0x284201dc8a111e2 0x6244dd8cd91722) (w 0xe5c91c82d710ba 0x33e477182330c2e 0x6044fb82b91fae 0x2d3c58a88a1046e)) (q (w 0x52c0ad816d00c6 0x274447884b917b2 0xa0400589430e0a 0xf82031c209124e) (w 0x21743cf81db10d2 0x6c41928a531496 0xd40d781ab01aa 0x23c448782d9124e)))) (q (q (q (w 0x4367e083e081a7 0x249c4348dbb046e 0x2f4c16a4133921e 0x83422f82870297) (w 0xe1419e83391dae 0x292c3c98dab166e 0xa04023863b132e 0x56e48782d9124e)) (q (w 0x262c22e83eb06f5 0x71466c803117a6 0x1e7c1f083dd0a1e 0x824140894302b6) (w 0x249c450923910ba 0x23c415c80d30266 0x33454940d380c6 0x17c4ac914d0062))) (q (q (w 0x48e442e839f0266 0xc615c89271142 0x17e1408fd70295 0xe9c4de86f70062) (w 0x243c104892701a6 0x18c47882b90266 0xcfc06c809a8063 0x4ce028820c81a7)) (q (w 0x12bc4cd828d1b8d 0x125406085630fca 0x7416c867d0106 0x25640ce80e101aa) (w 0x1f2c4bd88cb0512 0x3e6456787970ff2 0xf6418e8cd917de 0x1e4c3cf83df0672)))))) (q (q (q (q (q (w 0x43459b87990e82 0x7f2060ced7121e 0x30439a805700f6 0x6741ef833d0672) (w 0x1e643c987410f3e 0x232c4cb8b37021a 0x20e202bced7121e 0x1514023807b01f6)) (q (w 0x6747cc80d503fa 0x4ca060c8cb17de 0x1e541c589970c76 0x336439a80c10ec2) (w 0x232c4cb8337067a 0x217476b82d9063a 0x21a41d183a101a6 0x243c31d805707b2))) (q (q (w 0x13fc72b85d08183 0x1e7c3d287bb1462 0x140400d823881f7 0x1d043e081210142) (w 0x3644e7878f0ea2 0x28400b814c8037 0x213a00bc04f0242 0x135a027c95d068e)) (q (w 0xd423140a183aa 0x6940d580bb0606 0x39dc713897d1162 0x3fb4491891711da) (w 0x26a201ac2b316ca 0x9d48ef40bb8476 0xacc01a80bb1276 0x19dc33e81d70362)))) (q (q (q (w 0x72c33b84131102 0x44ba01ac0a103ae 0xedc1bc40bb8486 0x2f2c1f98b6504b6) (w 0x246405282cf0176 0x45c0d880a1006a 0x29f4209403583ae 0x20ba050c2b5059e)) (q (w 0x75c01a80a103aa 0x75401a80a11c1a 0xd60df8a7b03ae 0xacc11d82750955) (w 0x358c15140a1856a 0x2868f6912f0142 0x45e01a80bb87ca 0x24ca099c677105d))) (q (q (w 0x45e08b84d7039e 0x45c53f81d909ad 0x2f34012842a8297 0x1442077c0ef1792) (w 0x2eda0a6cea70cee 0x3a4c01280ab1a42 0x3d450282431c4e 0x379c2fb8af48157)) (q (w 0x27a4120872b004a 0x2ac0728b611192 0x53465688b7019a 0x3e7c59d80ef21ba) (w 0x52c0d88a7f00fe 0x962e5803507ca 0x19dc055c1a11141 0x43a07ac9db01df))))) (q (q (q (q (w 0x11dc54d91af0a7e 0x16f40b78b3e821f 0x13b433b8282829b 0x59691688f082b7) (w 0x11e20b7c5c714f5 0x6261e6887d0b6a 0x340c11983a705b5 0x9bc3108c8d07da)) (q (w 0x14243558aff062e 0x1bc43768a250a3e 0x170c29b870b02de 0x24620d0c5bf0b8e) (w 0x6961d3814917ce 0xe7c1f68b1b1a06 0x185c54b41a7a3da 0x32c00841cb8ad6))) (q (q (w 0x24642a2869f04ea 0xa04072810d109e 0xacc3448cdb0486 0x3544ac88e3056a) (w 0x340c0a489d517ce 0x18bc0d387750396 0x47b455581a10c62 0x16fc2e385c30a6e)) (q (w 0x170c8d2912f02de 0x2f9c58d8ed68197 0x2c6c68141a18cee 0x1f7c3b3884f19b6) (w 0x147c2a28d410ba2 0x170c8d291ed02de 0x9d41588dee834f 0x342437886311e6a)))) (q (q (q (w 0x5bc0d0895f034e 0x469455591ed0196 0x44ba065d12f0b86 0x3645e841a19f52) (w 0x238c42782d9034f 0x340c0a48be70397 0xcdc1ab83691636 0x68421d41cfa3da)) (q (w 0x32c8d281cf0343 0x171c2e1853702de 0x32e8f68e730b7e 0x21cc0c4c35d0311) (w 0x170c39589311c32 0x6244fd41cf8b02 0x73c33b8943137a 0x16242c385810e56))) (q (q (w 0x6840c4c5c3234a 0x452a0d0c0cb0b86 0x73e70c89af0cfa 0x46942c392111c31) (w 0x754668893283ab 0x6848f691a50b12 0x32e2e180cb0b02 0x68613082651785)) (q (w 0x6240ea8d6b0875 0x6842e1872b0b02 0x35346814189a25e 0x1f4c51c8c0d0ac2) (w 0x3f5c80a84510ba6 0x47b4395829f0592 0x174406c8bdc83b3 0x2f9c28f8d41109e)))))))) (q (q (q (q (q (q (q (w 0x4ec17c86ef0eca 0x9fc6a583971bbe 0x10ec8f6872b04de 0x5bc8d2818903b2) (w 0x32c89781a10b86 0x23412b862c8413 0x101c235846d0d1a 0x55c5998b3d0fce)) (q (w 0x7402984bb010e 0x1cfc0ce8c0d0abe 0x1f643b387491472 0x25640a487df0fa6) (w 0xcdc0e5408d9172 0x257c68490c5203e 0x147c16789190c52 0x174c2e884a10d02))) (q (q (w 0x5245f38959011a 0x183c80882b90daa 0x292448c408da25e 0x1bbc09d851f17ce) (w 0x377c69c839f0762 0x340c137827f0412 0x6240ec843b011a 0x44bc8f691a50342)) (q (w 0x171c2e185370e56 0x32c15c816f0b7e 0xa5c14f839a811b 0x2346e340cb8e56) (w 0xd1c0d3408d8b7e 0x6264418d9082af 0xb640d0cb191421 0x292c3c9908f1a8a)))) (q (q (q (w 0x16245f68e16834f 0x55c4278d6310e6 0x394c4ae88e31b42 0x46940a4867f202a) (w 0xf8c5288daa8397 0x19dc48c904511c6 0x11440e582cf0062 0x3c340569193162a)) (q (w 0x1cac75c8233055a 0x47b489782b90a6e 0x1440434031844e 0x1e4c25d80e70716) (w 0xb643cf861b17a2 0x246482288e307c6 0xea056c1491172 0x21741d18663030a))) (q (q (w 0x34c02b8bd1164e 0x33642c081d5079a 0x27ec47881650826 0xb3c056867717ce) (w 0xdfc29b872b0112 0x5248f690110572 0xf2417d822b234a 0x17c4897860f044e)) (q (w 0x5bc04692270062 0xee2e385c30b7e 0x1d0c025877d0751 0x1ec3ef87d50152) (w 0x21cc2c485d300fa 0x186c42784bb1ac6 0x20bc47182d902ae 0x405472988b912ba))))) (q (q (q (q (w 0xc42f8803b0cfe 0x2342df85c70a6e 0x46940a49011244e 0x10ea018c16f0b86) (w 0xf8a01dc2cb058e 0x246482281a70f3e 0xb2421d404b9ca6 0xc401d804b059a)) (q (w 0x2342df85c70a6e 0x170c8d281490572 0xfd455d403182de 0x2d84878404b96ee) (w 0x904772804b0312 0x44bc8f6803116ee 0x16fc2e385c30a6e 0x55a018c37f011a))) (q (q (w 0x2aac897404b85b2 0x5248d2407d8062 0x2cdc50d8ace8113 0x27ec1e590aa815b) (w 0x69e493885d03aa 0x126c0e5c1fd04a1 0x235c4d18a310106 0x3d1c1c541d98b0e)) (q (w 0x7f63c787991422 0x126c4cb88cb0395 0x2f440fe8a310106 0xb6402581a70682) (w 0x2248d28be70cee 0x171c29b816f0062 0x26ec91385c30b7e 0x23403e867711e2)))) (q (q (q (w 0x9b42f08daa8107 0x411415a82b30466 0xd920d3c8e305b2 0x119c02984b50a62) (w 0x303474385d10ba6 0x7f62c487cb1462 0xabc19b8233063d 0xe2c1cf826d07da)) (q (w 0xb643c78799166e 0x7f405088728413 0xca407380e10412 0x238c025884f034e) (w 0x3ccc4a888b912ba 0xc403e80890106 0x171c2e1853709f6 0x489c046816f0b7e))) (q (q (w 0xc40618d028063 0x340c16291ec80fb 0x489c5f3813b0062 0x44bc54191ec8107) (w 0x257a044c0311a06 0x205c166879b19f2 0x2b3c23887a1105e 0x238c4ae82b920d2)) (q (w 0xec401d40a1873e 0x15ac4ac80a11232 0x1b5c346403ba3da 0x207439f831f0d2a) (w 0x1f7c3e987d90f22 0x2a742e982330cb2 0xb3c77a901513ee 0x17c44ac82b9076a)))))) (q (q (q (q (q (w 0xb5c0ab884f0ad6 0x4ec395827f072e 0x171c29b803b1a96 0x1f468191ed0b7e) (w 0x238c2e192270062 0x5bc046895d0112 0x11c04340a18106 0x2f4405880e1003a)) (q (w 0x284822891908e2 0xe5c6ba813b05ae 0x256413f803b1a96 0x14dc395912f23da) (w 0x340c15c85bf0b8e 0x234913803100fa 0x238c45c85c302de 0x170c8d280830112))) (q (q (w 0x9fc1e08b9c803b 0x47b40ea89fb0a92 0x16fc2e385370cee 0x170c91380311a06) (w 0x2e7201dc01d0b02 0x44bc8f6827f1506 0xec70c88730782 0x742c091a50b12)) (q (w 0x14dc91380311a06 0x762df85c70b86 0xc648e814911f1 0xee122842f0c45) (w 0x11e16482c70f6d 0x11c6be8b850385 0x486c1f8807d859e 0xcc3e240838362)))) (q (q (q (w 0x20c07a408981fa 0x7491385c70b7e 0x236067812a8107 0x2c7a050d0871119) (w 0xabc11980a122d6 0x24ec19b83c70532 0xe7c2198b6507e6 0x2946a081b12436)) (q (w 0x3d40d8921b00fa 0x170c29b92270106 0x1f62e3801d0b7e 0x1f491381bf07c9) (w 0xd44214083803a 0x74913807d0106 0x1f66cd801d8b8e 0x2d12041c03507c9))) (q (q (w 0x1c52050c811003a 0x20440a9815502a2 0x6ac04181b10142 0x3d52061c1b1003a) (w 0x71c41a82cf1cee 0x20c1f280c310f2 0x20c0d8801d0602 0x7ac17886028187)) (q (w 0x71c4404157803a 0xb7c072416f9072 0x743368811065a 0x1b2c0e38132834f) (w 0x6c41f281a702de 0x2c4c365416f8186 0x55c71a8ae88387 0xd6c7be82cf0a66))))) (q (q (q (q (w 0x30c00088ab02de 0x186415740018362 0x13cc27386eb0a26 0x115c21f85b30776) (w 0xcc414c82a50a7a 0xc3c167801d07aa 0x30e299835b1efa 0x42c40d98df120d5)) (q (w 0x41f280c314f6 0x6c47be830f059e 0x17a2061c53306b6 0x129c254821f0272) (w 0x6c400e80c3015e 0x6ec26b40af9156 0x453d80af07ca 0x44ba000c0831b8e))) (q (q (w 0x16741c78c2713e2 0x46bc00e853f0bd2 0x12b2041c01d0a7e 0x1042f68b731c3a) (w 0x20c00e853f0bd2 0x4ca057c1b10002 0xa544998a7b036a 0x404184bf015e)) (q (w 0x11842f440af8362 0x2bc00e853f0bda 0x6c40008083097e 0x84c1678aca815f) (w 0x58c85883d71c52 0x2ba473b81248187 0xddc1ad8f7d059e 0x1c2400e853f0bda)))) (q (q (q (w 0x58c78d80c30e5a 0x17d45b983130776 0x13d42798fd104d6 0x14fc2f685e90536) (w 0x1048d7801d21d2 0x2bc222801d0bd2 0x1060d880010a7e 0xd646b188d10229)) (q (w 0x400e80af0082 0x2be84a80008083 0x2bc1e583c70691 0xb3c0d881710362) (w 0x36f40dc8f48815f 0x3e7c4c440c3a0d6 0x357c00041158ce6 0x30e02080af0186))) (q (q (w 0x29ec05781b91265 0x2bc08a898a815f 0xb3c60c80410186 0x4020857f015f) (w 0x106414e80068187 0x1c40bf411581fa 0x2bc856800101e6 0x436473a41258082)) (q (w 0x4ce85683c706d6 0x37a20abc36b0429 0x146a0b1c54301fa 0x5be00e85430882) (w 0x6c40b781570085 0x10e09280af0002 0x10c097813307e1 0x10405780c3024a))))))) (q (q (q (q (q (q (w 0x3d22099c1b10002 0x4bc1b58133008e 0x40d881250086 0x2bc08b80410186) (w 0x10c06182848087 0x10c08a83c707e2 0x40d890ad0186 0x5fa021c041015e)) (q (w 0x2dea006c007001a 0x10c064800d0362 0x10405790ad0186 0x6c490d40478002) (w 0x32023c0470002 0x30c064836b0f5e 0x11c02080af215a 0x1cc2020c0010086))) (q (q (w 0x102021c55f18ba 0x60d8800118da 0x113a020c10907f9 0x1cc0958007085a) (w 0x1eda023c00900ea 0x6c400e8c450bda 0xe3a039c0410002 0x3bfc23985ef0de6)) (q (w 0x2400081b100e6 0x740c640738082 0x2be02080010362 0x17bc1c7818b02c5) (w 0x33c02340c38012 0xcc04481370262 0x2bc07e80c30f6e 0x10400081b100e6)))) (q (q (q (w 0x11c2f68844808f 0x10400081b1003a 0x1edc019903e808f 0x6c429f8185108a) (w 0x11c02080090002 0x12742998472808f 0x40238eff00e7 0x17a2023c0410012)) (q (w 0x1edc207853f071e 0x40d8801d08e6 0x11c22380410012 0x3bfc299849c808f) (w 0x2400080470066 0x403940338082 0xfd2023c0410012 0x1ce15a82b704c2))) (q (q (w 0x16741c7822d0a29 0x1400e80cf0bd2 0x14fc07e81310012 0x22601981b1008e) (w 0x4c40448cd50bd1 0x11c07e853f0f8a 0xcc00281b1003a 0x276c33b80c4800b)) (q (w 0x400e8041000a 0x491289da800b 0x4019c9db01de 0x11e8df8a7e8083) (w 0x6c400e8a2d08a9 0x6c405040898002 0x2c3c8f440a18112 0x2841fe800101f2))))) (q (q (q (q (w 0x286044801d21fe 0x25404b82630089 0x143fa88c4808b 0x44ef80f91b2a) (w 0x251204ac01d0362 0x746ca80950fea 0x277c07c80050362 0x22604480a10002)) (q (w 0x17a41028a89071d 0x11a04ac01d043e 0x200a04bcc530002 0x4458801503a6) (w 0x23240d88811000a 0x22404b81b1003a 0x25e0d89016802b 0x283c002810301c9))) (q (q (w 0x2c12050c0150112 0x6ac53f86fb00c2 0x3504000801d141e 0x2a7c253821f03d6) (w 0x54050800f0362 0x1bc02240618112 0x18cc2f6853b043e 0x6c40078005003a)) (q (w 0x22400a80a100c2 0x1860078532802b 0x1be43681b71119 0x22653d86770985) (w 0x5400080611445 0x540008a2280c3 0x107426086868143 0x7427d829b043e)))) (q (q (q (w 0x129c00280010362 0x16e429f91ae815f 0x2be000801d015e 0x142998013021d) (w 0x5403080a1015e 0x2d605a87d08187 0x39406e85f504cd 0x350406180b50cee)) (q (w 0x7403080a1015e 0x18600a80050002 0x18490f86770a1d 0x1352030c001002a) (w 0x105c23d847f192e 0x403080328143 0x2fc26a4033802a 0x7466940618142))) (q (q (w 0x19dc055898a8143 0xcc04b40ab93b6 0x87c03a8044812f 0x2fc82740458a76) (w 0x3242fa85170256 0x2aa057c01d01e6 0x2d60008015012e 0x5405a853f0081)) (q (w 0xd44476875c8083 0x19dc02c80e4816b 0x11cc0228096817f 0x10477f85b9093a) (w 0x40d880150066 0x2541f34001800a 0x204487f80e4800b 0x560ee801d1c0e)))))) (q (q (q (q (q (w 0x12cc358852119ed 0x292c00f83248067 0x124415d401f81d6 0x747cc404191e6) (w 0x3e7c0368b02808b 0x23a036c241165e 0x124c1a2408f803a 0x257425b814902ea)) (q (w 0x14bc1f2409592fe 0x16a204bc0450be6 0x83c5cb40c38512 0x12dc06d86771dae) (w 0x16f48d285bd032a 0x65433b89d08193 0x23c13b80c901bb 0x9bc91d40ef808a))) (q (q (w 0x47b407cc72b04fe 0x36c413c854081fb 0xe42de91ed0c62 0xb1c1fd41038b82) (w 0x30d403583731dc6 0x46c25b81030de2 0x7433b858f234a 0x170453d80c901fa)) (q (w 0x25c02280ef0b7a 0x65428f808f0072 0x17ca035c3e5011e 0x345448740978a5e) (w 0x2e22064c5811dae 0x10ec8d280c90766 0x2abc6a083670246 0x6f449380a516be)))) (q (q (q (w 0x1cac08e809714f6 0x3e642e080390b7a 0x1ac0d885ef003a 0x23c149851f004e) (w 0x1ae047829310ba 0x23a04bc0c70fc5 0x2802035c06b0bba 0x1722047cb970276)) (q (w 0x1d4c10340c7803a 0x1f7c0a287a70ece 0x2932064c2bb13c6 0x34c44d740ef874e) (w 0x3b40634103839e 0x257412788a481db 0xd4434280e28213 0x3b42e28109003a))) (q (q (w 0x261a087c06b008a 0x203c28086e10c4a 0xd4412084d10f86 0x263c4a7912901b6) (w 0x1714476810f1132 0x456035804501da 0xc648e80311811 0x257208eca5519fd)) (q (w 0x48e47a88a50082 0x48c092c3471a81 0x4547cc80ed0b8a 0x23fa097c06b003a) (w 0x1742098c8db0082 0x28c401082bb04be 0x22e43c781450ea2 0x41dc790804b12a2))))) (q (q (q (q (w 0x20040988d410082 0x3e6407685c50246 0x4bc035801d022a 0x57c16b801a8263) (w 0x24640fa83e902f6 0x43c6a080411172 0x3e64035813106fe 0x3b42ad801d022a)) (q (w 0x3b42e28a7b025e 0x43e24b90768037 0x1e7c8e0924309c1 0x2743b189c913b2) (w 0x253c1a3810f120a 0x22644c788e91eaa 0x3e6407685c50036 0x6e00e806b022a))) (q (q (w 0x6c087c0351b8d 0x199413d85d88037 0x1afc5fd830d081a 0x14da001c003003a) (w 0x1a4407241158036 0x44bc5fe8003025f 0x47b41a88685026a 0x40c485400380d6)) (q (w 0x4c62fb8f948207 0x24c8f341338482 0xc08181332002 0x21d411f896a8207) (w 0xbac4f688cd1126 0x28240499000826b 0xc909874d026a 0x23b41a8810305a6)))) (q (q (q (w 0x1ac00e85f3022a 0x4244b640038036 0x11412789588127 0x29ec04983510d0a) (w 0x7400185c511da 0x4cc7aa400380d6 0xc00d8093a252 0x23b40eb80928007)) (q (w 0x360a001c01b0006 0x641a640938bee 0x1f4c09083230ba2 0x1eec0a287530f22) (w 0x14745dc8cc70f86 0x40e00181248033 0x2d6c18284390b05 0x4842e88c7d2072))) (q (q (w 0x1d4c3e98805023e 0x14745d787c30f76 0x24c897410981be 0x3e6406f8109083e) (w 0x40c6a091a5003a 0xc00d806b0be6 0x17dc1794103a3da 0x1a741198bfa8213)) (q (w 0x1a43e187910306 0x37c8948093083e 0x23a41a3801d1f32 0x42489440699eaa) (w 0x40c4c780691eaa 0x1a6001801b00d6 0x747cc824f11c5 0x2552081c5c514f6))))))))) (q (q (q (q (q (q (q (q (w 0xd1c20f80930c22 0x5c0be85d08127 0x1d9c3a987d3023e 0x2ee400c87c30f76) (w 0xe2200bc3470a3a 0x24c8f64019877a 0x1044a888b9002e 0x1ac53d81230206)) (q (w 0x20042ad8f990036 0xc00e80690b8a 0xe6e380351b8e 0x1d9c4ea808f1225) (w 0x176c45287c301b6 0xc4447401792fe 0x33fc8e089808037 0x240a018c7c3101e))) (q (q (w 0x182c1d3804194c2 0x23b200dc01b07be 0x1e9c3b3801b2486 0x5c01c80b50062) (w 0xc2de85c1008a 0x6e052801d00d6 0xe9c3d392431119 0x3a848e08a4d101e)) (q (w 0x6c06d88a7111e 0x7400b8d41014a 0x1142e080390b7a 0xc2ee806b0006) (w 0x2f4020860a8037 0xc43b387911e42 0x7400b8293068e 0x37c2e080390b7a)))) (q (q (q (w 0x1ac00180450036 0x26ea00bc0030bba 0x229a00dc0030526 0x2982018c92d037a) (w 0x184c8de4041816a 0x2274402841f103a 0x46406d91c1101a 0x19f4018804101aa)) (q (w 0x2942d78267096e 0x3e642e0803900d6 0x6c00185bd003a 0x56c75791a48063) (w 0x16f400d80311a82 0x747cc80030072 0xe001801709fa 0xfbc09683c30895))) (q (q (w 0x47b200bc8d103f2 0x23cc63f40038006 0x296c09f84fe8037 0xd2a018c9d90e7a) (w 0xe001884f0006 0x30ba020c5f71ea9 0xdb435e8b0705c2 0x1a600e872b00b6)) (q (w 0x36ca047ce490255 0x3c4405c8111052e 0x24e00e8d911556 0x2d600e872b06e1) (w 0x2e600e86310b55 0x2f60c491371e21 0x2d22081c19b018d 0x43ac8cc410986c2))))) (q (q (q (q (w 0xd5c05e81119216 0x424081802d0876 0x36c0cd800300d6 0x24a08ac01d1f32) (w 0x43ac79f40938336 0x24c2fd8def0cf2 0x747cc80db00d6 0x13bc04981148233)) (q (w 0x45411580030232 0x8ac12080728127 0x36c03580930222 0x24e08a801d1f32) (w 0x24c088c5dd0205 0x2e5c0a382068127 0x1e9c3b38753067e 0x236c47c88ad120e))) (q (q (w 0x36c67f90eb0f86 0x1d043cf8206822b 0x1e3c52581450ea2 0xcfc16c8f2117a2) (w 0x25cc48e88e71206 0x44406d8115117e 0x1ac00e8f990126 0x24c06e81028127)) (q (w 0x4565978b8881bb 0x47b42b584f910c1 0x3dac59790dc8233 0x1cac13f81191712) (w 0xc8f680dd0126 0x4642fd856a8233 0x24e04980dd23da 0x17e43b8900d01f1)))) (q (q (q (w 0x741728ae7156e 0x24e049811081bb 0x19341d38fa30b51 0x36cc27288ff04da) (w 0x10f42aa91bd0cee 0x2f480c90b52426 0x399c28680e323da 0x6241ab868f1fbe)) (q (w 0xc39588ed0482 0x2f600e85bd0336 0x50c59e8021010d 0x298c0649077028a) (w 0x22e448c894f067e 0x340c33b82d912a2 0x36c0cd80e31a82 0x1ac05e80c99f32))) (q (q (w 0x3e6406d80930b7a 0x1cc7c840bd803a 0x2f4064824101b7 0x7404985bd00d6) (w 0x2a742ba8d38817b 0x1cac8f6867104fe 0x32607e8e950456 0xcfc04e89cb0fd9)) (q (w 0x252c48c8abb11c6 0x38c8f6867704fe 0x2f42de819b003a 0x47b205ed12f0126) (w 0x2f400180d781ae 0x1aa4047802a81fb 0x116c2b8842517b6 0x2e42fb8e430802)))))) (q (q (q (q (q (w 0x16f42ad86d50e56 0x66c001802ba3da 0x44bc05e809301fa 0x23c0268a7a811f) (w 0x1041534093a25e 0xb4c10840418006 0x2ff42e78069003a 0x2f60018a7b0b8a)) (q (w 0x2f407ec30323d9 0x24c047800314f6 0x6c4036408fa25e 0xb4a036c5c113be) (w 0x7439582eb04fa 0x75c49c804100da 0x173c47680b500d2 0x10604785c10006))) (q (q (w 0x1a62de85c51dfd 0x3d5402680410605 0x1a401a80031dfe 0x6f453d4041811e) (w 0x1042e08293124e 0x6f44914041811e 0xd489485c1157a 0xe6201ac08f0082)) (q (w 0xc00e872b06ce 0x5e41a187768083 0xc07e80c680d3 0xc92036c035014a) (w 0x1e4400f832100d2 0x1f7c3e981450286 0x27c80a82bb13c6 0x340c41882d90786)))) (q (q (q (w 0x253c45c80a51a82 0x29ec07186770192 0x3e64001806b0082 0x1b42e288010c1e) (w 0x10601a80a5003a 0x29ec68182cb0401 0xc8f68ad103ea 0x1a6052801d1002)) (q (w 0xb1c10083fb11fd 0x47b453d80e30cee 0xc020806921ba 0x7403685c51002) (w 0x47b2020c035014a 0x453c8f640698172 0x10406b806921ba 0x10689780350006))) (q (q (w 0x654040835b1071 0x1041498277006a 0x23c466b809a80d7 0x1ac19b83670896) (w 0x16f40018ad104ee 0x170440082930072 0xd4052801d0082 0x10602085dd225e)) (q (w 0xd9c225406b821e 0x6cc43b88d1002e 0xd40018c1b112e 0x5e2e085bd0082) (w 0xd9c1f783c30a81 0x1040d88035014a 0xc2e080390b7a 0x1504468883880db))))) (q (q (q (q (w 0x9dc0dd806d0896 0x2b4400b84b70526 0x2947cc80410006 0xe42de801d006a) (w 0x1774897806b0b82 0x1ca001c3e500d6 0x84a00bcd910312 0x27dc0b5816d0486)) (q (w 0x5a01ac32b1402 0x12f46a240178482 0x9fc0ce809d0276 0x8d405487788083) (w 0x1b64ee897080d7 0x457a02ac3db00a9 0x23e00e894b0cee 0xd618485270069))) (q (q (w 0xd54788408f811e 0x1522049c00305ba 0x3e24564409f8cee 0x231c2508d468153) (w 0x141464740b59e6a 0x56c1e2921321a2 0x2d411282710152 0x11404788ed013e)) (q (w 0x340c0498241056a 0x23e026801d0b92 0x27e12084530569 0x23c06a80731b21) (w 0x9046818093013e 0xc5b089ea811f 0x17f406d82411586 0x741bf868b1bb2)))) (q (q (q (w 0x2412049c2410006 0x24c0478f5513ee 0x27e6a0808f8482 0x2a6896801b11fd) (w 0x6c4ae816912b1 0x140205ac01d1f32 0x1d8c6788a5b091a 0x24647f6804111e6)) (q (w 0x172401a80b51256 0x3e6404f80eb009a 0x3e6201ac01d011e 0x21a05ac01d05ea) (w 0x5141f18cf10116 0x1e8c3eb80210286 0x41140188f7f17a2 0x3ac00d88b912ba))) (q (q (w 0x33c2010c2d91f32 0x24ac48c88f30922 0xd405480b50042 0x740478f99013e) (w 0x1044e592428043 0x371a018c01d1f32 0x2d847a640218042 0x3c441748ac31b12)) (q (w 0xd8c12082f71b22 0x45486e40358006 0x33ec39580f904fe 0x1fa2020d1ed0006) (w 0x372427f8873095e 0x27249098a5b0fa6 0x36bc240845b0ec6 0x9648f6872b013a))))))) (q (q (q (q (q (q (w 0x147c6a0801b1262 0x747cc80030082 0x3e646818d4101d6 0x43201ac01d006a) (w 0x119409d89ef0186 0xdfc066837b060e 0x1f3c19e8339074e 0x484c59283370dde)) (q (w 0xc67d89430436 0x744938f9901d6 0xc1a020c04d007a 0x39cc0678fd70aea) (w 0x1f3c02090dd0da2 0x484c59283370dde 0xf412388810436 0xdfc026872b124e))) (q (q (w 0xc67d86771286 0xb6400e8f9901d6 0x149447891df006a 0x747cc851f0a42) (w 0x6c47840418cee 0x747cc86770082 0x64c2148e688037 0x2c94074833d0ed2)) (q (w 0x484c23286ab074e 0xda480f837b0dde 0xb64307800305f6 0x46c04681968083) (w 0x275c2ba845b0ace 0x39cc14f82a11fae 0x25640208087a1ba 0x22e44a8872b0c76)))) (q (q (q (w 0x747cc80eb1262 0x1068f6800319f6 0x21cc28f85210a4a 0x3e6407582d9048e) (w 0x30c40f1408b803a 0x104251808d93c6 0x484c22d85a50066 0xc395901f06f6)) (q (w 0xb6412388731262 0x22c00e8f9901d6 0x24c4395808712b2 0x3ac16c824710e6) (w 0xc67d801d1f32 0x7c0fb4041a3da 0xaf4660810d0f3e 0xce408283a705b2))) (q (q (w 0x198c9098b250066 0x12842518075090e 0x116c4ac808d0932 0x22c45c89510e56) (w 0x91c43985530462 0x11947cc80eb05b2 0x742e4804104b2 0x47b40018931009a)) (q (w 0x24c00d891911c6 0x13400e85c9006a 0x13453d8dc70042 0x860b4897a8037) (w 0x6a019c36306a5 0x19dc4c5804d01ea 0x6e00d804d13b6 0x23fc8968c671229))))) (q (q (q (q (w 0x44ba01acf991206 0x1a14450401b8036 0x10644788a51116 0x17ba026c0eb21d5) (w 0xc2a8811b071e 0x2fa013c039004e 0x6c016819520e2 0x3ac04a8912810f)) (q (w 0x16f4018809a8117 0xa4c47880eb124e 0x9a018c0450036 0x3364060818103e6) (w 0x250c49388f10062 0xe42de8003010e 0xc600d82930b82 0xb600e802d1e3d))) (q (q (w 0xc6897803123d9 0x23614980391379 0x6c04385fd0059 0x18c058402da25e) (w 0x21e1d3880a80c7 0x56c0318ed7121e 0x1644938237004e 0x170401c85bd1286)) (q (w 0x35040d880450526 0x6c018808d005a 0x40dc7cd4027a3da 0x1ab43cb89ad0e7a) (w 0xe9c4058b370d56 0x248c2b5890b0292 0x9c2fd8a09135e 0x6c01c85bd0006)))) (q (q (q (w 0x1140168d4101d6 0x29ec00d85bd234a 0x340a00dc01b0b82 0xcdc4998d412402) (w 0x29c16781fb07e6 0x6c0528f990006 0x10346ec4027803a 0x487490d8007800e)) (q (w 0x746b187af03e2 0x5b42a6402d8006 0xec469c8d750aea 0x9fc66b8f171dc6) (w 0xb401381f522fe 0x6c00e872b0206 0x2d947cf90dc804f 0xc6001921b059e))) (q (q (w 0x1ebc006c0110019 0x6c490d80a3215a 0x9c0d880310006 0x243a008c19b0036) (w 0x56c49989bd1bba 0xc5c7e88293234a 0xe400e8f9917c6 0x9e2de801b0006)) (q (w 0xb40138d710895 0x6c00181ff2436 0x335c1eb40278022 0x7fc90d85bd0e56) (w 0x4401680270006 0x1a008c19b0036 0x448f64007803a 0x18740764011a25e)))))) (q (q (q (q (q (w 0x4600882770022 0x9041aa82e1065d 0x1c9200dc0110006 0x2ce439586c10aca) (w 0x104421840278022 0x1a740138a650caa 0x4400e872b0bee 0x6e8f6801b0456)) (q (w 0xc12080731129 0x1a7411d8bfa804f 0x47b4008801d0e3e 0x44bc063801b004e) (w 0x3f41b188948037 0x44bc00d80c70006 0x445fe828e8037 0x58451040278036))) (q (q (w 0xe741388e150442 0x183c008801d0792 0x3e52018c72b077e 0x9c018823b17fa) (w 0x9e063801b0022 0xcc018c01104d1 0x9e001801b004e 0x1562019cf6b0bf1)) (q (w 0x86427183151aa6 0x67c15b83970d4e 0x9fc13781610346 0xb942fc89ed0ee2) (w 0xc00e872b051e 0x58410c40398022 0xb4c1758dcf16e2 0x1160088003003a)))) (q (q (q (w 0x355415b802909e1 0x32c0b081a3033e 0x9c402283750566 0x44001801d073a) (w 0xa63958039077e 0x4401982f323d9 0x6c01380c70052 0xefc02282688053)) (q (w 0x3741ce8271018e 0x7439580290b9e 0xa6013801b0022 0xa3c17283b91c49) (w 0x1d1a01cc0110e56 0x4e00982ef0bca 0x7439580190739 0x3e3c00140198022))) (q (q (w 0x11400980e4808b 0xefc00c85cf0066 0xe406381db02a6 0x4439580270052) (w 0xe72009c01b0006 0x31c0f2921b213e 0x1cac00d801319ae 0x4e0018011003a)) (q (w 0x118c63784cd025d 0x47b400980110bee 0x1a00cc01101ae 0x29c00885f71f3e) (w 0x1a00dc0130006 0x6c8f640079dc6 0xc0538b3b0032 0x441d640198026))))) (q (q (q (q (w 0x4406b91ed0026 0x159c44f86d28037 0x16dc6f786510aea 0x390c13a82111656) (w 0x4400e872b0bee 0x6c8f68013000e 0x171401540078032 0x1c009801b0022)) (q (w 0x8ec0088130800f 0x1c034800723da 0x2572003d12f0022 0x2dc200cce311fe6) (w 0x86420188590ae6 0x47ec43a401b8022 0x346c6e7801b01e2 0x4400e872b05d6))) (q (q (w 0x1c01880130006 0x6e35b8022800f 0xb3c6af81fb0ab9 0x1c0098003014e) (w 0x294016801104d2 0x442ee912f000e 0x4632003c9210007 0x6a008c0ff16b2)) (q (w 0x1e3c1f18dab0496 0xe8c1d081d90f4a 0xb641a080ad17a2 0x161c46b89a311ee) (w 0x2b2009c14917ce 0x2644474801b874e 0x334a009c1490026 0x44860401d8006)))) (q (q (q (w 0x238a008c00312ba 0x257c1d38fd3015a 0x246447f880712ba 0x3f4c4af40278336) (w 0x5c66f8aba8053 0x136c00e85fc8057 0x9c7e99210805b 0x9e68191a5005a)) (q (w 0x2bc26a84eb02e5 0xc0f7851713e2 0x66418c86ce805b 0x14e433180750e52) (w 0x20e40f7802d030a 0x3e645f385810102 0xe7c30a86f701aa 0x47b404d8a6310ba))) (q (q (w 0x33640b280d3015a 0x5240cd894311e2 0x370c00986771b86 0x1ec0e540138c1e) (w 0xb441782c308e2 0x14c406a89f104ba 0x8f47cc895f0a3e 0x1a145e8884f073e)) (q (w 0x12c05681690036 0x2574471904505b2 0x256449889511172 0x340c0a4819b0026) (w 0x46946e38003004e 0x47b433b8e5c8027 0x257a013c0031fa6 0x340c0138fd3029e)))))))) (q (q (q (q (w 0x398c03040278006 0xfac4f88517095a 0x3e64148841503e6 0x217430a89bd01aa) (w 0x6c8f6809b14c6 0x33640b280d3015a 0x340c0a4894311e2 0x19dc0018013004e)) (q (w 0x7cc615402d9b86 0x213c4af8f990b62 0x12c00d8a63047a 0x238c82282d9015a) (w 0x340c0a4802d12ba 0x46940018013004e 0x4c0cd80c48027 0x19dc4ed401b8006))) (q (q (w 0x9e00d80130336 0x201440a83370899 0x1ff440e8f110f4e 0x186c34983a705ae) (w 0xfac2f884ed12be 0x2574133921f09b6 0x177c33b90111262 0x47cc819b096e)) (q (w 0xb6013801b0026 0x32941fb835910a5 0x6f40cd802d126a 0xb600180270026) (w 0xfac276808712bd 0x19dc4988267243e 0x3e640cd85df0292 0xb46a091a50002)))) (q (q (q (w 0x4e009801b004e 0x298c3b086d90121 0x29fa00dc04d13fa 0x24848f640138026) (w 0x4c016c003004f 0xc60018c8a8027 0x1a2c42740138026 0xcdc1a8861f1936)) (q (w 0x149c0088f988067 0x2d84019401192ba 0x256412080110d0a 0x4c8f6401192ba) (w 0x3fcc00c89ba8067 0xe60328aba8033 0x2bcc10e80d51775 0x1161d3813d0b26))) (q (q (w 0x12e120861f1935 0x16652587930341 0x3152019c033225d 0x2f0438680e700a2) (w 0x1f2c40a819d0716 0x1fec40e87670e86 0x312028c5870ffa 0x30fc2bd40618006)) (q (w 0xec8bc845f162a 0xc38180b30056 0xee35587648057 0x17a46978af121e5) (w 0x13ec4f890210272 0x638006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,223),(2,68010121102125111532847261),(3,1925234),(6,67706487500997274710966305),(8,337599158743664133060015393761708724461600),(9,9150643533478849101855),(10,118208171581585),(11,15503646870),(12,12987624773931600896032),(13,20106906138682655983248190103999471642),(14,2072811),(15,15237402448291596328967),(16,539778430713542864487787716640),(17,93702598165047054264844328),(18,8671010151721199214625),(19,1818738),(20,5111739203730084698628919623155743),(21,623992812715116186595900186736),(22,114),(23,129207717257351),(24,1925339),(25,136352328269855),(26,5111781306087596138159010994724922),(27,9298276029017134923869),(28,8634116669622906708134),(29,1121514517064523893),(30,120407127646320),(31,9335047882586253582369),(32,614076294640216583453972627486),(33,309521584070553929409513275418),(34,314451315660899537973916159017255564468253),(35,864776900563828769),(36,309515236545769524621889232925),(37,571986937915114554884334076019),(38,284753715345052498620269723679),(39,1116976275706552375),(40,2274316929346837185779800220073788976749412770332700524562),(42,6368961373795884011951493940174897),(43,36225235698085299616916780016313040927),(44,124826055280042715063402522),(45,9187518997881440100524),(46,537320987417808517285672173590),(47,5071184293789219972208596759036043),(48,105563720384545),(49,26127163126015799781147010332168127765388042960927),(51,909824443118993547),(53,30829084315358019092299782),(54,8265123232001669980187),(55,6862900449927347257377),(56,869281600038428811),(60,10671513712),(62,118208238706835),(63,118208171548817),(65,1013428124397052057),(66,284745856257174233466464870422),(68,864778000343638049),(69,5030577379782221039558510847983647),(75,1598832848935682120),(76,41875225666765077781346149044970577942),(80,16980467927),(81,1008905832937685025),(82,1581239),(85,123158188507169),(86,299616248522722925113529073690),(89,14698045552),(93,12953296920),(95,123704320245839),(104,4503239689706928515274841466798220),(113,1008923974879608944),(114,9799024774),(119,309521584070535900715809177632),(125,53340344482982234131238060359843840022),(132,1121498574078943347),(134,284745856294081232413839851546),(137,2799063426226298178262883138266385265043120243),(139,106112536551457),(142,284753715345052498620337020950),(147,616562149832799962598647005329),(148,8302034751047589175453),(149,116561924391106),(165,9664471073),(166,9224385467180545163422),(172,319902315404591041514073746078529044799520),(173,138555109056627),(180,36574175444400187866800160),(186,27506087995559712257204246),(195,123705729622039),(200,4543799549293695357042302686322710),(210,3894532158230787802892022227140639),(211,8302003213202793685149),(225,386275075653531644853609783351),(230,460560846853634004508767567904),(232,309514329630138468605683499040),(234,138553095626845),(257,999886538988003467),(260,129362183934674533876162586),(262,32040223802813787805122570),(267,37782326473739374294351901),(268,124804368777350),(272,873793445264703622),(273,1117019716349132998),(276,156547503123621811077211596800599508926496),(279,1121520016837673154),(286,864776895597092923),(297,277330306866150144393750085666),(298,871585958027008451779867836448),(333,1013426478418247825),(337,12953485489),(340,1139534415548457120),(351,1013430876934512799),(352,37783396492999085485949016),(360,1013430876934234265),(367,981902929220067463),(369,37783174906860529969782809),(371,8191178614880561406016),(374,9150454358654194024600),(379,1121523313090437255),(382,75263934179643328942039193),(397,8302034753245873905809),(403,74960558977053760920043654),(406,123709756268701),(409,75263934305757314929655965),(418,26297162157928485549760538),(423,11806461178465904492561),(431,98967590625448),(455,1013431425616593053),(457,8523413693229624975475),(471,2535585955985303265378411156332566),(487,76472638683373868250554515),(498,1245208),(501,1139534413803233425),(506,98967926169768),(518,98967590600871),(519,864778000343892001),(522,76473229073769164979773555),(526,75263934305749616066535569),(531,1022573837773095336522956595222),(532,194620672491619),(554,1008911880117485601),(556,75263934305757315601023136),(569,864778000075456545),(590,864778000343957537),(592,15033565265),(617,619037123106316535034809565299),(621,9150625516331157872755),(623,9150639029878819053683),(662,299616249518986732075724759071),(665,1013428126678753425),(683,614086269754220188250242482320),(694,104576326557677776622018591),(695,819738702582046743),(699,619037123143232549430729719923),(716,8670983144970533838963),(720,2776762678867346089271965447441785268572774422),(750,1843314),(755,1013431976446304413),(761,2031736),(766,15705333875),(778,864776897878794299),(781,2332739577330310856690096788619295),(798,123158255771729),(802,37781108803955435071840278),(815,106115221422141),(822,999905230819926155),(834,36574175444400737622622240),(836,37783101264017565484982304),(837,837770146273615987),(857,9187491965288492294297),(859,10884029392041627942946),(881,3752530530693246216296961308573718),(903,94905288935630121780789279),(925,999886538988003475),(926,3449143),(929,3547451),(942,1116998272919207993),(943,1121520016703488160),(946,1121530462063755417),(966,29319845686869884500394006),(968,3547447),(969,3383611),(970,3416379),(979,3547457),(980,986376289995923603),(987,1008911880251637793),(989,3383639),(992,3514711),(995,1013410532143898771),(997,3514715),(1000,80273610948720),(1032,968361891486474387),(1033,11585118278274758623261),(1036,8043748796172604792967),(1038,3383667),(1042,968380033428332691),(1109,195),(1117,80273610948686),(1122,1008886590141939808),(1124,999887088878067851),(1126,1022417731398590602),(1132,1135006073687965820),(1142,1499200),(1168,15772401778),(1177,1277980),(1197,7708108006276379231926934898696224),(1200,75263934301257564599484531),(1210,869293695673106577),(1222,557138912031665881535650955416),(1237,83566574952471),(1248,8191178614880561422481),(1252,3383583),(1257,1117015863091658841),(1260,3449209),(1263,1008911879848984609),(1265,29319698112917294823981078),(1266,36574286124865180886564896),(1278,86441553801713007995387935),(1282,999887088878035079),(1286,8523233532200489115763),(1287,123705729663121),(1294,1445688469694595114),(1322,12654984380961251581974),(1332,106114483224733),(1341,1294366),(1343,1572928),(1347,1135044009322422387),(1361,18136064257745605194104854),(1363,76473782579684614801662067),(1365,15503646896),(1366,3416411),(1367,623997043586536433429639331955),(1373,15503646890),(1377,15503745190),(1382,123705729695889),(1383,11806461178467179749408),(1384,9298280536463375671411),(1393,2332704912893443004169322554933270),(1400,8301904116411758010391),(1401,571983612040409045366091284506),(1417,37783396492986988307603485),(1426,309519768837001462063827255318),(1434,128655344058523),(1435,11585073225236054728730),(1437,15503532177),(1447,11812429963),(1456,15771943051),(1458,106115020226720),(1459,1855551773201891388),(1462,6863013045421898522739),(1463,120407261962379),(1465,1013431976446238880),(1466,74961702850856956909060248),(1470,1013431976714641568),(1477,9150269686871960772624),(1493,309514329630138468605683433504),(1512,16926990841650492131721238),(1519,999917878962176135),(1523,3579082731498452025370),(1525,9187519003930700210345),(1539,1139534415279677597),(1547,999899733328912537),(1561,4612208486017445355549),(1572,344407298161287724538416036308078697906198),(1574,999899733328912519),(1592,11806461196059701379097),(1595,15772401851),(1598,12987070831177367224352),(1601,15772377247),(1603,15772377303),(1605,15772401883),(1613,7158165463545855164550),(1617,1666466566462398514),(1620,999886538988011665),(1641,16980467934),(1656,12987052816778589241376),(1663,12618090910408166268950),(1664,12618090910408166268998),(1665,1523770),(1685,12953370769),(1687,8302034753247350628509),(1693,309502843506551433487194472470),(1696,1490998),(1710,113643491624268673533354039),(1713,106115020071065),(1720,12953428128),(1737,106662426919046),(1747,111829918476942290041921591),(1750,1445686270402904102),(1754,963870386017198219),(1763,1835104),(1795,118208238706823),(1796,1135026963334570077),(1802,15503540359),(1804,1135026959375114318),(1811,15503589511),(1814,11812397191),(1841,14295900304),(1842,963853889651286094),(1851,15772024971),(1854,34760233285634986286137366),(1879,36574286205931623916429337),(1881,1121530462734835865),(1889,873798943695364234),(1894,9298285042264240914602),(1921,103367622207080622914215958),(1924,136903225057464),(1936,11437499272096421175318),(1966,284755528844462396549617623062),(1976,999886538786676871),(1996,1753174),(2002,87421711753363),(2006,1499303),(2007,50478224155869445255217178),(2008,1121502422235340957),(2021,19647258443769736931442730),(2025,571983611118188938019704406047),(2032,15772426459),(2042,13651113095329869389874),(2056,107),(2058,9664471121),(2064,122060287795286),(2074,981870485908709403),(2080,11806956639297712128032),(2142,981883686357368922),(2144,1116976276981882958),(2153,9298122867041077305433),(2158,12081004712),(2169,86446239720617418101612566),(2175,999886538987937931),(2199,230),(2236,76171551066211067641282694),(2258,1785946),(2266,94907539740198321588387890),(2271,702645114417717281),(2273,684613669787197518),(2275,684626315714240545),(2276,74961924229789240857280646),(2294,234),(2298,27808651527885493341773846),(2312,16912449615),(2313,2064508),(2314,136902151053472),(2315,119853277724753),(2317,106114214789273),(2318,124807523049625),(2319,864777999538044961),(2328,94912114086816708076716054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2450152 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2dcc00284e70b75 0x35457885170bd2 0x19600184fb2042 0x43cc0fc81290009) (w 0xc27d902100ca 0x934105806a800b 0x14f4031800480d3 0x175463e9216800b)) (q (w 0x1d94651851680c7 0xc92035c36f0a8a 0xb64790814300d2 0x3e64035884e80d3) (w 0xb6406a80eb01b2 0x47b2035c00311fe 0x470c4ae40738062 0x47b47f08dc680eb))) (q (q (w 0x21e0528d4080f7 0x2f9c4ac82c112bd 0x47b42f98cd303aa 0xc03991a50292) (w 0x23e293808a811b 0x3cc45d80710385 0x10c257851717be 0x25744ac895f2182)) (q (w 0x3e6466981d517ce 0xb64046851f011e 0x47b4043819b0292 0x340c0018073234a) (w 0xc441f74043805a 0x102c1ff822280e3 0x6c0454087880a 0x13a00dc14905b2)))) (q (q (q (w 0x26ac5e88b8b0102 0xb6429981f90106 0x19429f89aa809f 0x194322921280cb) (w 0x334c043804f1266 0xb640a4801b1f32 0x350403991a523da 0xc0218dc7014a)) (q (w 0x17746e3401b9a06 0x1a200dc0430036 0x278c3c8801f028a 0x95429487df0fa6) (w 0x129443b8d6310a6 0x260441990bd0092 0xb6445f897312f6 0x358c04c401f81d6))) (q (q (w 0x1341d790d311b2 0x10a200fc0eb003e 0x11a426e8435012e 0x6448fa83450c36) (w 0x1b44c184b7009a 0xb3c163801f12e2 0x66c7cc80eb0b42 0xea00fc2d90c76)) (q (w 0x1ac427805106de 0xb640a480e101b2 0x18f43c6403b9172 0x257c00f803b0b42) (w 0x66c6e381d517ce 0x334c0528d412022 0xc8d2814923da 0x257c69791b4803f))))) (q (q (q (q (w 0x1d8424985810f2a 0xd140ba91f50a3e 0x12dc075804d13fa 0xc16c81490336) (w 0x1e5439e92308077 0x1403287610ec6 0xb6400f803b1f32 0x1cc8d2860f0292)) (q (w 0x334c56880a51a82 0x340c001801b23da 0x85a002c003004e 0x28c006401b8b22) (w 0xfcc16582cf058e 0x25d4006401f8362 0x6c45348d632436 0xa2c320820c801b))) (q (q (w 0x15b4029824d05fe 0x2ab47908b370716 0x1ef42ff87910e86 0x17467f8e7d0f86) (w 0x47cc80eb0a3e 0xee0a48d4105b2 0x19dc439800d109d 0x389c73b80e5007a)) (q (w 0x45c0dc81bf059e 0x140cd8dc723da 0x2b8c2e68cfe801b 0x7c10483370f82) (w 0x2946a080011f32 0x3504075819b0292 0x46940008f99014a 0x340c6e38117059e)))) (q (q (q (w 0x1ea006c005001a 0x2df4256401f8b96 0x3201ec0030bd6 0x14b42f9401f803e) (w 0x469401d85e90b02 0x47cc81b1003e 0x1400680a51a82 0x1b8c557401f8006)) (q (w 0x52401d85e90b02 0x7c6458cd3234a 0x350407581b123da 0x140008f99014a) (w 0x9c6818003001a 0x3b32002d12f0006 0x48746b1921b06be 0x7e00181aa801b))) (q (q (w 0x29ea013c0030359 0x117c2694043800a 0xc381800b02ce 0x5dc7ae80ba8017) (w 0x34ac0d580d50942 0x46940728243035a 0x2c4c4ae40498006 0x209433b893312be)) (q (w 0x34ec909404d80f2 0x35411989330276 0x9c5b0866d0356 0x340c16c804d01ca) (w 0x7453d8819234a 0x13e00180050062 0xdc29380632421 0x369a00cc0191c32)))))) (q (q (q (q (q (w 0x1f4c40e91a502b6 0x13c7cc80350032 0x197a00cc031003a 0x2d3c1518aa306ce) (w 0x6ac06a82330276 0x1f4072802716c2 0x29ec40c8d0305b2 0x21ca01ac003000a)) (q (w 0x8a473282170e76 0x1e433b88b912be 0x44a01bc003096e 0x9c6da81ab1ae2) (w 0x75416c80370092 0xd47cc91a51a06 0x29453d80190e5a 0x74307863b000a))) (q (q (w 0x371c001912f0062 0x47b4001892123da 0x274a002c0a51a82 0x257a00cd0c10cee) (w 0x56201ac8731026 0x1f7c3a180350cee 0x322c70491a50ba6 0x77c00e8d0305b2)) (q (w 0x1402181e90942 0x1c8f68dc70006 0xc2f44005a3da 0x12600181ae806f) (w 0x2dd2027c0030351 0xc2f340518006 0x1760018b7280a7 0x2322031c00301a1)))) (q (q (q (w 0xc63b40658006 0x1ae0018a0480d3 0xcca036c0030635 0xc2ab40738006) (w 0x1f600190fe80f7 0x2702040c0031899 0xc09340838006 0x2360018f708117)) (q (w 0x305a047c0030839 0xc22c40918006 0x25600182028127 0xb9a04bc0030aed) (w 0xc65440998006 0x27600181588137 0x45e2001c00301f5 0x2dbc38187a900d6))) (q (q (w 0x1d7c4b082be813f 0x4722051c1ed0a7a 0x47cc40a78432 0x2d946b8840c8153) (w 0x2be59d82cf1a56 0x44bc057814b1b8d 0x392002c0050362 0x1ae0328fa500d6)) (q (w 0x48547d88a6921b9 0x2940028d408163 0x2d61b786b2800b 0x47b2058c0b11319) (w 0x5047d740b9803a 0x24cc0138b610756 0x13416f81a701ca 0x469490982d903da))))) (q (q (q (q (w 0x34089801e809b 0xbb2006ca69014a 0x4ec1cf818f00e2 0x1dc2c0855f0e22) (w 0x1940068051007a 0x1f2c40a893314d2 0x12dc3fd881d0036 0x2bc0268f991fea)) (q (w 0xc4909815b234a 0x10c897800503da 0x47b468182d90172 0x7e2ee8004801b) (w 0x7b405780a30161 0x2d400f80050062 0x348f68005225e 0x35044558043003e))) (q (q (w 0x274c2ea4005814a 0x9c0ed81dd202a 0x1f4c1f182b91c5a 0x79c04f400d8f3e) (w 0x9e344810c803f 0x1bc0e0808f1051 0xf60d888fd111a 0x16742cb829b081d)) (q (w 0x16641178093006e 0x6c40028703029a 0xf447c40438002 0x37c592403d800a) (w 0x149c020404d867e 0x25fa020c8a51132 0x29ea010c9710042 0x146002912f0026)))) (q (q (q (w 0x254037c811014d 0x1c60ed8e0703b6 0x1ada00cc0191b8d 0xd3c63880230746) (w 0x20e442e87a70f22 0x181435787df1196 0x17cc4f285d50d0a 0x1284038875d0032)) (q (w 0xb64307831d002a 0x50405640159b8e 0x74405092128047 0x2744ac40718682) (w 0x128403f80190d0a 0x542f9834100e2 0x320c53f8dc7234a 0x44bc0028d0300a2))) (q (q (w 0x1f44046856e802b 0x27943e980b3084e 0xd042938cf102d2 0x26c2508dc70be6) (w 0xc7453f804102aa 0x66002912f0026 0x21409d80d50091 0x5a430a8881015a)) (q (w 0x646e385f30682 0x3e6453f80410016 0x44bc009831d1a06 0x1640064019800a) (w 0x1f404d80e50276 0x1e42f983411b8e 0xe8c2108252801b 0x2b3c1f18d011aba))))))) (q (q (q (q (q (q (w 0x1abc3d387bb13b2 0x27943ef87d30fae 0x256400684a119e2 0xd0429381691196) (w 0xb643078dc70be6 0x29fc00c80210082 0x140098d031f32 0x732006c31d225e)) (q (w 0x371c2f9852702d2 0x6401084b7001a 0x360028f9914fe 0x44bc00680870029) (w 0x381c032806e801b 0x484a009c08703c2 0x24cc8d285f31626 0x320c0508d030026))) (q (q (w 0x4e006912f00a2 0x37c02781e7109d 0x2b4042813b01aa 0x561a0823d10e6) (w 0x3854567826d1439 0x5433b80bf0c2a 0x3e64005832d0be6 0x16c4624401985b2)) (q (w 0x3bc06f92130dee 0x862f98075109e 0x21742b78a551e05 0x12dc03580210cee) (w 0xc740f085f3234a 0x185401188808043 0x17cc8d280150cee 0xd042f940158042)))) (q (q (q (w 0x340c53f8019002a 0x34002912f00a2 0x3f2a006c0131f32 0xadc15a826d0572) (w 0x560128dc68027 0x44bc0068051000a 0x1ec0c3811c8033 0x301c2d882a90a3e)) (q (w 0x56c75783e48043 0x1ac19691a50042 0x192470a40218be6 0xf3c553809701ca) (w 0x1c0c2cd82a9006e 0xf92005c5990016 0x2c499801f0392 0xb42005c1b10002))) (q (q (w 0x7e20a83eb007e 0x2b346da80b702ed 0x8e00091bf141e 0x56c9098c331265) (w 0x469425b8023003e 0x17cc1a080210016 0x14400c8d0314fe 0x6c4897831d000a)) (q (w 0x21c00680a90002 0x1453f400ba25e 0x2e0058006801b 0x69402b8149004d) (w 0x484c53f8a7b03aa 0x18ec00291a51b8e 0x1aa00cc01d1a06 0x1946c9401f83b6))))) (q (q (q (q (w 0xf7c1198dac8043 0x1fc1f2833f0026 0x1d0c4cb80548027 0x7445d587df0d12) (w 0xe9c00984a10ba6 0x46946e3921303aa 0x24ca009c2d914fe 0x6c02683e5003e)) (q (w 0x29fc8d284b72426 0x6416c80131f32 0x7431d80051a06 0x371c0e28a7a8027) (w 0x140098015001a 0x1b2009c031225e 0xb0c4ad882f0b02 0x4342a8879f102a))) (q (q (w 0x52433b83e50f26 0xe9c02b82e30e1e 0xb648d2921314f6 0x4c00e863b1a06) (w 0x56018800d0016 0x3c00cc0bf1261 0x54007c0130012 0x3e62011cc83002b)) (q (w 0x12b4026805d0a7a 0x1cc04783e5150e 0x9690981e1003e 0x1e4c2c8868316cd) (w 0x40d401a8873021a 0x9e1d382d90cee 0x20547cc853d12b5 0x6c3c984b70f3e)))) (q (q (q (w 0x9c44085911026 0xb648d29213004a 0x3400780231a06 0x2c009801d002a) (w 0xec029808a801f 0x22433b8931243e 0x10c03091a514f6 0x4c18e8005007a)) (q (w 0x5600781b10016 0xf9433b81d3105d 0x6c400f808f238e 0x7c0048018803f) (w 0x12dc00d893300ca 0x6c464191a52426 0x5468182d90152 0x2c00e8013001e))) (q (q (w 0x268f68007001a 0xa041fa83570095 0x2b0c0848abb056a 0x1f443c400b8482) (w 0x1152007c9df118a 0xd8c17e40138122 0x140198a7a802b 0x6e0048d408033)) (q (w 0x2c001868b1cc9 0x5c06a819d0276 0x1e7c4e48c871f32 0x1c0c1d386772082) (w 0x340c53d8fd3234a 0x117c02f4003a25e 0xd8c17b804b02ba 0x24cc01580e31556)))))) (q (q (q (q (q (w 0xc4658997008a 0x9048d28ac30e06 0x29ec6e3912f1fa6 0x42400692131a06) (w 0x7400280190036 0x5a001d1ed000e 0x5a00fd12f0216 0x21c0084023919a)) (q (w 0x6c006912f0cee 0x17f41c9912e801b 0x1f44506912e8023 0x3403c8fad16c2) (w 0xc00d801f0022 0x44bc506800a801b 0x47b400d800d0006 0xc9a001c02d1b8e))) (q (q (w 0x7843e380650102 0x137c5b080228017 0x6c897824109b6 0x2532006c02d0032) (w 0x19dc00e80310052 0x23b48f68d0314f6 0x25ea008d12f0036 0x7401889bd1fa6)) (q (w 0x4448788a123da 0x46897801b11da 0x2db40f087c70041 0x404579401d8482) (w 0x7445d823d206a 0x1c018802f16c2 0x148f68d030cee 0x23b412080110006)))) (q (q (q (w 0xb52003d12f0036 0x2cd401c8067159a 0x42c3e88beb16c2 0x1e415a8017020e) (w 0x4400d8241000e 0x44bc0018005001a 0x2444ef40039156 0x35040d88005000f)) (q (w 0xc9a006c0090006 0x4a008c08300fa 0x6c40408011000a 0x240018d410032) (w 0x3b0c5b08b348023 0x4e5078acd0482 0x350489780190022 0x3400c40118012))) (q (q (w 0x3dc00b400d8022 0x34476800b237e 0x350400c912f0022 0x22a005c0090006) (w 0x1544759806d09e6 0x4aa006c08f093a 0xd8c7318f0900ba 0x103c23980730aa2)) (q (w 0x2c0d880050f6e 0x4600480031a82 0x3400280ab0005 0x2c0d880050022) (w 0x3600480031a82 0x20c04c81d7001d 0x2441f2845502f6 0x1400381b10102))))) (q (q (w 0x1e0048d410362 0x246a08013225d 0x3e001800d000e 0x18c0a880811935) (w 0x3c24256838f08fe 0x1cc73187c7002a 0x194110805a8023 0x1f1c008912f0102)) (q (w 0x2c00680070002 0x3c0d880091a82 0x3c00a80470006 0x14005800d000e) (w 0x240018d410362 0x8f680691156 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h7 h55 h59 h61 h87 h95 h103 h120 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2450152 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3849,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z823,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R u7 Z309 7),(R Z3957 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u87 Z1065 87),(R u98 Z1948 98),(R u55 Z2862 55)⟩,⟨⟨Z550,Z4054,Z550,Z550⟩,(R u18 Z1302 18),(R (R Z2195 u47 47) u59 59),(R u127 Z3163 127)⟩,⟨⟨Z695,Z4132,Z695,Z695⟩,Z1452,Z2329,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z902 82),Z1751,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u1 Z411 1),(R Z3977 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1114 82),Z2021,Z2958⟩,⟨⟨Z590,Z4072,Z590,Z590⟩,(R (R Z1364 u31 31) u59 59),Z2224,(R Z3224 u128 128)⟩,⟨⟨Z757,Z4150,Z757,Z757⟩,Z1501,Z2362,Z3615⟩⟩,⟨⟨⟨Z187,Z3918,Z187,Z187⟩,(R u87 Z961 87),(R u98 Z1829 98),(R u55 Z2713 55)⟩,⟨⟨(R u65 Z452 65),Z3998,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1200,Z2094,Z2998⟩,⟨⟨Z628,(R Z4095 u120 120),Z628,Z628⟩,Z1401,Z2257,Z3337⟩,⟨⟨Z785,Z4166,Z785,Z785⟩,Z1536,(R u127 Z2418 127),Z3722⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3938,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),(R Z1900 u103 103),Z2776⟩,⟨⟨Z524,Z4037,Z524,Z524⟩,Z1265,(R u34 Z2135 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z656,Z4114,Z656,Z656⟩,Z1429,(R (R Z2300 u47 47) u61 61),Z3462⟩,⟨Z807,(R (R Z1630 u31 31) u64 64),Z2470,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,Z830,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z353,Z3962,Z353,Z353⟩,(R u18 Z1077 18),(R u55 Z1961 55),(R u55 Z2869 55)⟩,⟨⟨Z556,Z4058,Z556,Z556⟩,(R u82 Z1319 82),Z2201,Z3175⟩,⟨⟨Z706,Z4136,Z706,Z706⟩,(R (R Z1471 u31 31) u61 61),Z2333,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z909 82),Z1769,Z2665⟩,⟨⟨(R u1 Z421 1),Z3983,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1121 82),Z2055,(R Z2964 u123 123)⟩,⟨⟨Z599,Z4076,Z599,Z599⟩,Z1370,Z2230,Z3228⟩,⟨⟨(R Z773 u95 95),(R Z4154 u120 120),(R Z773 u95 95),(R Z773 u95 95)⟩,Z1508,Z2367,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3924,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z970,(R u98 Z1839 98),Z2736⟩,⟨⟨Z486,Z4008,Z486,Z486⟩,(R u87 Z1211 87),Z2103,Z3007⟩,⟨⟨Z634,Z4102,Z634,Z634⟩,Z1406,Z2262,Z3399⟩,⟨Z789,Z1541,(R Z2430 u103 103),Z3737⟩⟩,⟨⟨⟨Z262,Z3942,Z262,Z262⟩,(R u82 Z1011 82),(R u34 Z1910 34),Z2799⟩,⟨⟨Z530,Z4041,Z530,Z530⟩,Z1273,(R u98 Z2151 98),Z3117⟩,⟨⟨Z660,(R Z4120 u120 120),Z660,Z660⟩,Z1436,Z2306,Z3488⟩,⟨Z811,Z1649,(R Z2484 u128 128),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R u55 Z2600 55)⟩,⟨⟨Z392,Z3968,Z392,Z392⟩,(R u18 Z1088 18),(R u55 (R u7 Z1968 7) 55),Z2922⟩,⟨⟨Z560,Z4062,Z560,Z560⟩,(R u82 Z1328 82),Z2209,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z719,Z4140,Z719,Z719⟩,Z1490,Z2339,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3907,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R Z916 u66 66) 82),(R Z1794 u103 103),Z2682⟩,⟨⟨(R u65 Z437 65),Z3988,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u87 (R Z1178 u71 71) 87) u119 119),Z2065,Z2971⟩,⟨⟨Z613,(R Z4080 u103 103),Z613,Z613⟩,(R (R Z1390 u95 95) u123 123),Z2240,Z3318⟩,⟨⟨Z777,(R Z4158 u120 120),Z777,Z777⟩,Z1527,Z2371,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3929,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z982 18),Z1852,(R Z2748 u119 119)⟩,⟨⟨(R Z509 u66 66),Z4012,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1222,Z2112,Z3016⟩,⟨⟨Z646,(R Z4106 u103 103),Z646,Z646⟩,Z1413,Z2268,Z3437⟩,⟨Z793,Z1547,(R (R Z2458 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨Z281,Z3948,Z281,Z281⟩,(R u87 Z1051 87),(R u34 Z1918 34),(R Z2805 u120 120)⟩,⟨⟨Z541,(R Z4046 u120 120),Z541,Z541⟩,Z1282,(R u98 Z2158 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z666,Z4124,Z666,Z666⟩,Z1440,Z2313,Z3495⟩,⟨Z815,(R (R Z1656 u95 95) u128 128),Z2488,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),Z2630⟩,⟨⟨(R Z404 u71 71),Z3972,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1107 82),Z2011,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z571,(R Z4067 u103 103),Z571,Z571⟩,(R u82 Z1334 82),(R Z2220 u123 123),Z3220⟩,⟨⟨Z723,(R Z4146 u120 120),Z723,Z723⟩,(R Z1496 u95 95),Z2357,Z3595⟩⟩,⟨⟨⟨Z176,(R Z3914 u120 120),Z176,Z176⟩,(R u87 Z949 87),(R u34 Z1812 34),(R Z2699 u120 120)⟩,⟨⟨(R u65 Z446 65),(R Z3993 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,Z2077,Z2992⟩,⟨⟨Z617,Z4086,Z617,Z617⟩,Z1395,Z2253,Z3327⟩,⟨⟨Z781,(R Z4162 u120 120),Z781,Z781⟩,Z1532,Z2377,Z3706⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3934,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z997 82),Z1875,Z2753⟩,⟨⟨Z518,Z4016,Z518,Z518⟩,Z1248,(R u34 Z2119 34),Z3087⟩,⟨⟨Z651,(R (R Z4110 u103 103) u120 120),Z651,Z651⟩,Z1425,Z2275,Z3452⟩,⟨Z797,Z1606,Z2463,Z3761⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3952,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1058,(R u98 Z1938 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z545,Z4050,Z545,Z545⟩,Z1287,Z2166,(R u127 Z3153 127)⟩,⟨⟨Z670,Z4128,Z670,Z670⟩,Z1444,Z2325,Z3505⟩,⟨Z819,(R u34 (R u1 Z1666 1) 34),Z2537,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,Z825,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R u7 Z315 7),Z3958,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1069,(R u98 Z1949 98),(R u55 Z2863 55)⟩,⟨⟨Z551,Z4055,Z551,Z551⟩,(R u18 Z1305 18),(R (R Z2196 u47 47) u59 59),(R u127 Z3164 127)⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,Z1453,Z2330,Z3546⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z903 82),Z1754,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u1 Z415 1),Z3978,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1115 82),Z2028,(R Z2959 u123 123)⟩,⟨⟨Z593,Z4073,Z593,Z593⟩,(R (R Z1366 u31 31) u59 59),Z2227,(R Z3225 u128 128)⟩,⟨⟨Z763,Z4151,Z763,Z763⟩,Z1502,Z2363,Z3616⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3919,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u87 Z962 87),(R u98 Z1836 98),(R u55 Z2716 55)⟩,⟨⟨Z455,Z3999,Z455,Z455⟩,Z1202,Z2096,Z3001⟩,⟨⟨Z630,(R Z4096 u120 120),Z630,Z630⟩,Z1402,Z2258,Z3339⟩,⟨⟨Z786,Z4167,Z786,Z786⟩,Z1538,(R u127 Z2420 127),Z3724⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3939,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),(R Z1901 u103 103),Z2787⟩,⟨⟨Z525,(R Z4038 u103 103),Z525,Z525⟩,Z1267,(R u34 Z2137 34),Z3111⟩,⟨⟨Z657,Z4115,Z657,Z657⟩,Z1430,(R (R Z2302 u47 47) u61 61),Z3463⟩,⟨Z808,(R (R Z1631 u31 31) u64 64),Z2472,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u7 Z363 7),Z3964,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u18 Z1081 18),(R u7 Z1962 7),Z2872⟩,⟨⟨Z557,Z4059,Z557,Z557⟩,(R u82 Z1322 82),Z2203,Z3177⟩,⟨⟨Z715,(R Z4137 u120 120),Z715,Z715⟩,(R (R Z1473 u31 31) u61 61),Z2335,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),Z1780,Z2670⟩,⟨⟨(R u1 Z423 1),Z3984,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1126,(R (R Z2058 u103 103) u120 120),Z2965⟩,⟨⟨Z601,Z4077,Z601,Z601⟩,Z1375,Z2231,(R u127 Z3255 127)⟩,⟨⟨(R (R Z774 u71 71) u95 95),Z4155,(R (R Z774 u71 71) u95 95),(R (R Z774 u71 71) u95 95)⟩,Z1510,Z2368,Z3632⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3925,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z971 18),(R u98 Z1840 98),Z2744⟩,⟨⟨Z488,(R Z4009 u120 120),Z488,Z488⟩,(R u87 Z1213 87),Z2106,Z3010⟩,⟨⟨Z639,(R Z4103 u103 103),Z639,Z639⟩,Z1407,Z2265,Z3412⟩,⟨Z790,Z1542,Z2435,Z3739⟩⟩,⟨⟨⟨Z275,Z3944,Z275,Z275⟩,(R u82 Z1012 82),(R u34 Z1911 34),(R Z2800 u120 120)⟩,⟨⟨Z531,Z4042,Z531,Z531⟩,Z1274,(R u98 Z2152 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z663,Z4121,Z663,Z663⟩,Z1437,Z2307,Z3489⟩,⟨Z812,(R Z1653 u95 95),(R Z2485 u128 128),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R u55 Z2613 55)⟩,⟨⟨(R Z400 u71 71),(R Z3969 u103 103),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1089 18),(R u55 Z1970 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z562,Z4063,Z562,Z562⟩,(R u82 Z1329 82),(R Z2217 u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z720,Z4142,Z720,Z720⟩,Z1491,Z2345,Z3589⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,Z917,(R Z1795 u103 103),Z2683⟩,⟨⟨(R u65 Z440 65),Z3990,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),Z2067,Z2989⟩,⟨⟨Z614,Z4082,Z614,Z614⟩,(R (R Z1392 u95 95) u123 123),Z2242,Z3319⟩,⟨⟨Z778,Z4159,Z778,Z778⟩,Z1528,Z2374,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3930,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z983 18),Z1854,(R Z2750 u119 119)⟩,⟨⟨(R Z510 u66 66),Z4013,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1225,Z2114,Z3017⟩,⟨⟨Z647,(R Z4107 u103 103),Z647,Z647⟩,Z1421,Z2269,Z3439⟩,⟨Z794,Z1548,(R (R Z2459 u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨Z287,(R Z3949 u103 103),Z287,Z287⟩,(R u87 Z1052 87),(R u98 Z1932 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z542,Z4047,Z542,Z542⟩,Z1283,(R u98 Z2160 98),(R Z3123 u128 128)⟩,⟨⟨Z667,Z4125,Z667,Z667⟩,Z1441,Z2315,Z3496⟩,⟨Z816,(R (R Z1657 u95 95) u128 128),Z2499,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z891 18),(R u98 Z1742 98),Z2636⟩,⟨⟨Z405,Z3974,Z405,Z405⟩,(R u82 Z1108 82),Z2016,Z2947⟩,⟨⟨Z581,Z4068,Z581,Z581⟩,Z1337,(R Z2221 u123 123),Z3221⟩,⟨⟨Z724,Z4147,Z724,Z724⟩,(R Z1497 u95 95),Z2358,Z3596⟩⟩,⟨⟨⟨Z184,Z3915,Z184,Z184⟩,(R u87 Z950 87),(R u98 Z1826 98),Z2700⟩,⟨⟨(R u65 Z447 65),(R Z3994 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1196,Z2083,Z2994⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,Z1398,Z2254,Z3328⟩,⟨⟨Z782,(R Z4163 u120 120),Z782,Z782⟩,Z1533,Z2380,Z3716⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3935,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z998 82),Z1886,Z2755⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,Z1259,(R u34 Z2125 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z652,(R Z4111 u103 103),Z652,Z652⟩,Z1426,Z2276,Z3456⟩,⟨Z804,Z1617,Z2465,Z3762⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3954,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1059,(R u98 Z1942 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z546,Z4051,Z546,Z546⟩,Z1288,Z2170,(R u127 Z3154 127)⟩,⟨⟨Z671,(R Z4129 u120 120),Z671,Z671⟩,Z1445,Z2326,Z3521⟩,⟨Z820,(R u34 (R u1 Z1668 1) 34),Z2538,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,Z826,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u7 Z318 7),Z3959,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1074,(R u98 Z1950 98),(R u55 Z2865 55)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,(R u18 Z1308 18),Z2197,(R u127 Z3165 127)⟩,⟨⟨Z703,Z4134,Z703,Z703⟩,(R (R Z1469 u31 31) u61 61),Z2331,Z3553⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z906 82),Z1763,Z2647⟩,⟨⟨(R u1 Z417 1),Z3979,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1119 82),Z2031,(R Z2960 u123 123)⟩,⟨⟨Z594,Z4074,Z594,Z594⟩,(R (R Z1367 u31 31) u59 59),Z2228,(R Z3226 u128 128)⟩,⟨⟨(R (R Z771 u71 71) u95 95),Z4152,(R (R Z771 u71 71) u95 95),(R (R Z771 u71 71) u95 95)⟩,Z1503,Z2364,Z3618⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3921,(R Z191 u66 66),(R Z191 u66 66)⟩,Z963,(R u98 Z1837 98),Z2719⟩,⟨⟨Z459,Z4000,Z459,Z459⟩,(R Z1205 u23 23),Z2097,Z3003⟩,⟨⟨Z632,Z4098,Z632,Z632⟩,Z1403,Z2259,Z3341⟩,⟨Z787,Z1539,(R u127 Z2424 127),Z3733⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3940,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),Z1905,Z2788⟩,⟨⟨Z528,Z4039,Z528,Z528⟩,Z1268,(R u98 Z2145 98),Z3112⟩,⟨⟨Z658,Z4118,Z658,Z658⟩,Z1432,Z2303,Z3465⟩,⟨Z809,Z1643,Z2474,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z379,Z3965,Z379,Z379⟩,(R u18 Z1082 18),(R u55 Z1964 55),(R Z2885 u64 64)⟩,⟨⟨Z558,Z4060,Z558,Z558⟩,(R u82 Z1323 82),Z2205,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z716,Z4138,Z716,Z716⟩,Z1478,Z2337,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3905,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z912 82),Z1781,Z2671⟩,⟨⟨(R u1 Z424 1),Z3985,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u87 Z1156 87),(R (R Z2060 u103 103) u120 120),Z2966⟩,⟨⟨Z611,Z4078,Z611,Z611⟩,Z1381,Z2232,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨(R (R Z775 u71 71) u95 95),Z4156,(R (R Z775 u71 71) u95 95),(R (R Z775 u71 71) u95 95)⟩,Z1516,Z2369,Z3635⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3927,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z972 18),(R u98 Z1841 98),Z2745⟩,⟨⟨Z497,(R Z4010 u120 120),Z497,Z497⟩,(R u87 Z1214 87),Z2109,Z3013⟩,⟨⟨Z643,(R Z4104 u103 103),Z643,Z643⟩,Z1411,Z2266,Z3417⟩,⟨Z791,Z1545,Z2448,Z3741⟩⟩,⟨⟨⟨Z276,Z3945,Z276,Z276⟩,Z1023,(R u34 Z1912 34),(R Z2801 u120 120)⟩,⟨⟨Z532,Z4043,Z532,Z532⟩,Z1277,(R u98 Z2154 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z664,Z4122,Z664,Z664⟩,Z1438,Z2309,Z3491⟩,⟨Z813,(R (R Z1654 u95 95) u128 128),(R Z2486 u128 128),Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3873,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2623⟩,⟨⟨(R Z401 u71 71),Z3970,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u18 Z1095 18),(R u55 (R u7 Z1974 7) 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z564,Z4064,Z564,Z564⟩,(R u82 Z1331 82),Z2218,Z3209⟩,⟨⟨Z721,Z4144,Z721,Z721⟩,Z1493,Z2355,Z3591⟩⟩,⟨⟨⟨Z174,Z3909,Z174,Z174⟩,(R Z940 u23 23),(R u34 Z1801 34),Z2693⟩,⟨⟨(R u65 Z441 65),Z3991,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),Z2070,Z2990⟩,⟨⟨Z615,Z4084,Z615,Z615⟩,(R (R Z1393 u95 95) u123 123),Z2250,Z3321⟩,⟨⟨Z779,Z4160,Z779,Z779⟩,Z1529,Z2375,Z3661⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3931,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z985 18),Z1866,Z2751⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,(R Z1234 u120 120),Z2115,Z3071⟩,⟨⟨Z648,(R Z4108 u103 103),Z648,Z648⟩,Z1423,Z2271,Z3445⟩,⟨Z795,Z1551,(R (R Z2460 u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨Z288,Z3950,Z288,Z288⟩,(R u87 Z1053 87),(R u98 Z1936 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z543,Z4048,Z543,Z543⟩,Z1285,(R u98 Z2161 98),(R u127 Z3151 127)⟩,⟨⟨Z668,Z4126,Z668,Z668⟩,Z1442,Z2317,Z3498⟩,⟨Z817,Z1659,Z2511,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z406,Z3975,Z406,Z406⟩,(R u82 Z1109 82),Z2019,Z2948⟩,⟨⟨Z584,Z4069,Z584,Z584⟩,Z1341,(R Z2222 u123 123),Z3222⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4148,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R Z1499 u95 95),Z2359,Z3613⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,Z952,(R u98 Z1827 98),(R u55 Z2703 55)⟩,⟨⟨(R u65 Z449 65),Z3996,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1197,Z2089,Z2995⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,Z1399,Z2255,Z3333⟩,⟨⟨Z783,(R Z4164 u120 120),Z783,Z783⟩,Z1534,(R u127 Z2411 127),Z3718⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3936 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z999 82),Z1888,Z2767⟩,⟨⟨Z521,Z4035,Z521,Z521⟩,Z1262,(R u34 Z2128 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z653,(R Z4112 u103 103),Z653,Z653⟩,Z1427,(R (R Z2297 u47 47) u61 61),Z3458⟩,⟨Z805,(R (R Z1628 u31 31) u64 64),Z2466,Z3763⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u87 Z1063 87),(R u98 Z1943 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z547,Z4052,Z547,Z547⟩,(R u18 Z1297 18),(R (R Z2191 u47 47) u59 59),(R u127 Z3161 127)⟩,⟨⟨Z678,Z4130,Z678,Z678⟩,Z1446,Z2327,Z3524⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),Z2539,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,Z829,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R (R u7 Z323 7) u23 23),Z3960,(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,Z1076,Z1955,(R u55 Z2866 55)⟩,⟨⟨Z555,Z4057,Z555,Z555⟩,(R u82 Z1316 82),Z2200,(R u127 Z3166 127)⟩,⟨⟨Z704,Z4135,Z704,Z704⟩,(R (R Z1470 u31 31) u61 61),Z2332,Z3561⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z907 82),Z1764,Z2664⟩,⟨⟨(R u1 Z420 1),Z3980,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1120 82),Z2052,(R Z2961 u123 123)⟩,⟨⟨Z598,(R Z4075 u120 120),Z598,Z598⟩,Z1369,Z2229,(R Z3227 u128 128)⟩,⟨⟨(R Z772 u71 71),Z4153,(R Z772 u71 71),(R Z772 u71 71)⟩,Z1504,Z2365,Z3619⟩⟩,⟨⟨⟨Z194,Z3923,Z194,Z194⟩,Z967,(R u98 Z1838 98),Z2733⟩,⟨⟨(R Z483 u2 2),Z4006,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u87 Z1210 87),Z2102,Z3004⟩,⟨⟨Z633,Z4100,Z633,Z633⟩,Z1404,Z2261,Z3385⟩,⟨Z788,Z1540,(R u127 Z2427 127),Z3735⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3941,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1010 82),(R u34 Z1906 34),Z2789⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,Z1271,(R u98 Z2148 98),Z3113⟩,⟨⟨Z659,Z4119,Z659,Z659⟩,Z1433,Z2304,Z3467⟩,⟨Z810,Z1644,(R Z2482 u128 128),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),Z2594⟩,⟨⟨Z391,Z3966,Z391,Z391⟩,(R u18 Z1087 18),(R u7 Z1965 7),Z2912⟩,⟨⟨Z559,(R Z4061 u120 120),Z559,Z559⟩,(R u82 Z1325 82),Z2207,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z718,Z4139,Z718,Z718⟩,Z1481,Z2338,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3906 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z914 82),Z1792,Z2681⟩,⟨⟨(R u65 Z434 65),Z3986,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2064,Z2969⟩,⟨⟨Z612,(R Z4079 u103 103),Z612,Z612⟩,(R (R Z1389 u95 95) u123 123),Z2233,Z3317⟩,⟨⟨(R (R Z776 u71 71) u95 95),Z4157,(R (R Z776 u71 71) u95 95),(R (R Z776 u71 71) u95 95)⟩,Z1520,Z2370,Z3639⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3928 u103 103),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z981 18),Z1850,(R Z2747 u119 119)⟩,⟨⟨Z498,Z4011,Z498,Z498⟩,(R u87 Z1216 87),Z2111,Z3015⟩,⟨⟨Z645,(R Z4105 u103 103),Z645,Z645⟩,Z1412,Z2267,Z3418⟩,⟨Z792,Z1546,(R (R Z2456 u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨Z277,Z3946,Z277,Z277⟩,(R Z1046 u23 23),(R u34 Z1916 34),(R Z2802 u120 120)⟩,⟨⟨Z539,Z4045,Z539,Z539⟩,Z1280,(R u98 Z2157 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z665,Z4123,Z665,Z665⟩,Z1439,Z2311,Z3493⟩,⟨Z814,(R (R Z1655 u95 95) u128 128),(R Z2487 u128 128),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),Z2624⟩,⟨⟨(R Z403 u71 71),Z3971,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1103 82),(R u55 (R u7 Z1977 7) 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z565,Z4066,Z565,Z565⟩,(R u82 Z1332 82),(R Z2219 u123 123),Z3213⟩,⟨⟨Z722,(R Z4145 u120 120),Z722,Z722⟩,(R Z1495 u95 95),Z2356,Z3593⟩⟩,⟨⟨⟨Z175,Z3911,Z175,Z175⟩,(R u87 Z948 87),(R u34 Z1810 34),(R Z2696 u120 120)⟩,⟨⟨(R u65 Z443 65),Z3992,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z2076,Z2991⟩,⟨⟨Z616,Z4085,Z616,Z616⟩,Z1394,Z2252,Z3325⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,Z1530,Z2376,Z3670⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3933,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z986 18),Z1867,(R Z2752 u119 119)⟩,⟨⟨Z513,Z4015,Z513,Z513⟩,Z1235,Z2116,Z3086⟩,⟨⟨Z650,(R Z4109 u103 103),Z650,Z650⟩,Z1424,Z2273,Z3451⟩,⟨Z796,Z1552,Z2462,Z3760⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3951,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1057,(R u98 Z1937 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z544,Z4049,Z544,Z544⟩,Z1286,(R u98 Z2163 98),(R u127 Z3152 127)⟩,⟨⟨Z669,Z4127,Z669,Z669⟩,Z1443,Z2323,Z3500⟩,⟨Z818,(R u34 (R u1 Z1663 1) 34),Z2525,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z901 82),Z1746,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u1 Z408 1),Z3976,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1113 82),Z2020,Z2956⟩,⟨⟨Z588,Z4070,Z588,Z588⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3223⟩,⟨⟨Z754,Z4149,Z754,Z754⟩,Z1500,Z2361,Z3614⟩⟩,⟨⟨⟨Z186,Z3917,Z186,Z186⟩,(R u87 Z960 87),(R u98 Z1828 98),(R u55 Z2712 55)⟩,⟨⟨(R u65 Z450 65),Z3997,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1199,Z2093,Z2997⟩,⟨⟨Z622,Z4094,Z622,Z622⟩,Z1400,Z2256,Z3335⟩,⟨⟨Z784,Z4165,Z784,Z784⟩,Z1535,(R u127 Z2414 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3937,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),Z1898,Z2768⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,Z1264,(R u34 Z2132 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z654,(R Z4113 u103 103),Z654,Z654⟩,Z1428,(R (R Z2299 u47 47) u61 61),Z3460⟩,⟨Z806,(R (R Z1629 u31 31) u64 64),Z2468,Z3764⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3956,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u87 Z1064 87),(R u98 Z1944 98),(R u55 Z2860 55)⟩,⟨⟨Z548,(R Z4053 u103 103),Z548,Z548⟩,(R u18 Z1299 18),(R (R Z2193 u47 47) u59 59),(R u127 Z3162 127)⟩,⟨⟨Z694,Z4131,Z694,Z694⟩,Z1447,Z2328,Z3525⟩,⟨Z822,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2551 18) 34),Z3848⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
