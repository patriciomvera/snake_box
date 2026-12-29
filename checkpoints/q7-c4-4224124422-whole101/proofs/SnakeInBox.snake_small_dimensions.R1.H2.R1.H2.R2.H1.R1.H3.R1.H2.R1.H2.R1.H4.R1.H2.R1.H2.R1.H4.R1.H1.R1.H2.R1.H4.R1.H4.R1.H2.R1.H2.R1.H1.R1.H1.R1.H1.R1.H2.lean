import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539307) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 5973286983) (lf 1630362445917274154)) (node (node (lf 647199) (lf 86871887822876) (lf 647199) (lf 647199)) (lf 15906250925) (lf 12322848423588720623686) (lf 133605831098546)) (node (node (lf 84023517546404981246148614) (lf 1966192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685058197) (lf 16443482325) (lf 3162371)) (node (lf 120409073901723) (lf 4094124085) (lf 139103053766813) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 8560262142083443769480) (lf 68726792478765)) (node (node (lf 3422724115) (lf 119857371365406) (lf 3422724115) (lf 3422724115)) (lf 925745) (lf 114912858284177) (lf 139104933028021)) (node (lf 7896026205551489900690) (lf 12282388631) (lf 118211661586583) (lf 3277077)) (node (lf 121508719730843) (lf 139100906021021) (lf 194620672491619) (lf 3293511))) (node (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (lf 15637749897) (lf 120410416439435) (lf 1080994218401956012)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 12470512451469814947858) (lf 136904835801273)) (node (lf 119307817394325) (lf 94300641405253634983526424) (lf 136903762026649) (lf 3178789)) (node (lf 10805829787) (lf 1441222253529661472) (lf 127008828350631) (lf 3490135))) (node (node (node (lf 95118293049483) (lf 128652524994576) (lf 95118293049483) (lf 95118293049483)) (lf 128655344107691) (lf 14832738507) (lf 132506722107568)) (node (node (lf 1237015) (lf 119861129461846) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1089990970954113170) (lf 139104664395965)) (node (lf 32437673615371) (lf 32439015923739) (lf 120960977617098) (lf 3522863)) (node (lf 88521357631633) (lf 12027664488512367419398) (lf 13282196226605859799080) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (lf 56628540137479) (lf 7047028745) (lf 130307900137643)) (node (node (lf 97316510998665) (lf 117658213859356) (lf 97316510998665) (lf 97316510998665)) (lf 8707709976289488486540) (lf 114363102478534) (lf 66528306159669)) (node (node (lf 87421443301511) (lf 128658296356966) (lf 87421443301511) (lf 87421443301511)) (lf 1499191) (lf 1761367) (lf 3260675)) (node (lf 8043492070650799079562) (lf 68723570860085) (lf 995415378645057692) (lf 3408193))) (node (node (node (lf 9740205152083120300038) (lf 3342709) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046832169) (lf 58829979639883) (lf 13429788191944845393964)) (node (node (lf 5570224147) (lf 131951999451166) (lf 5570224147) (lf 5570224147)) (lf 7583703057) (lf 1080978823360118984) (lf 1117027414004367540)) (node (lf 1253401) (lf 3825655861) (lf 118761685827734) (lf 3522841)) (node (lf 6936696433977169445004) (lf 1135011022429913260) (lf 15705358563) (lf 3244363))) (node (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (lf 7181017131) (lf 981897982156300426) (lf 62129722695729)) (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 11289668611578937106450) (lf 118211795902611) (lf 1121530463204868280)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 1117012018828214424) (lf 3309861)) (node (lf 1318945) (lf 178126521466952) (lf 127558852591782) (lf 3391835))) (node (node (node (lf 112711552966797) (lf 86871619387416) (lf 112711552966797) (lf 112711552966797)) (lf 3288703019) (lf 15906513101) (lf 1666395641519816786)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 4094107701) (lf 7852433491) (lf 139104597278908)) (node (lf 50031738707979) (lf 1414162721943142426) (lf 990912328639266970) (lf 3359031)) (node (lf 88521290514576) (lf 113812943986823) (lf 136904835915977) (lf 3506535)))) (node (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (lf 127004935774343) (lf 15638012103) (lf 1062978719843958954)) (node (node (lf 792721505079361672) (lf 128653330300956) (lf 792721505079361672) (lf 792721505079361672)) (lf 352295) (lf 1712209) (lf 13724936101522781667380)) (node (node (lf 118209782161559) (lf 131957099724906) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501828646) (lf 47834326425623) (lf 3350935)) (node (lf 8043618172539877081226) (lf 8389107765) (lf 6376087639) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 12175328513094859710474) (lf 132507057873069)) (node (node (lf 10134659219) (lf 113261912113206) (lf 10134659219) (lf 10134659219)) (lf 131953275011240) (lf 63227757764691) (lf 66527500640313)) (node (lf 84628054252200188107210772) (lf 8120639543) (lf 66526426882121) (lf 3359007)) (node (lf 8117414155484147122316) (lf 12483739806) (lf 57731273482279) (lf 3457359))) (node (node (node (lf 11476885643) (lf 86871082516496) (lf 11476885643) (lf 11476885643)) (lf 7181000715) (lf 5436448843) (lf 13577380161132188794928)) (node (node (lf 99516071190675) (lf 138550948364346) (lf 99516071190675) (lf 99516071190675)) (lf 102816485367955) (lf 133605361377491) (lf 68727329366109)) (node (lf 7969822190145161560200) (lf 833265998702641304) (lf 12765570287955625001034) (lf 3457321)) (node (lf 18144022437905) (lf 14228750536) (lf 62129454243913) (lf 3244381))) (node (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 7315267629) (lf 15906480269) (lf 134706483716307)) (node (node (lf 30238650327059) (lf 1785946) (lf 30238650327059) (lf 30238650327059)) (lf 7852236853) (lf 7852433429) (lf 1056863)) (node (lf 120407194837147) (lf 103916399648939) (lf 68725718605901) (lf 3506487)) (node (lf 160532187676712) (lf 127008023109831) (lf 132506789159081) (lf 3228009)))) (node (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 126455112851590) (lf 14027399305) (lf 1941613)) (node (node (lf 936845490254913672) (lf 100066161770526) (lf 936845490254913672) (lf 936845490254913672)) (lf 7583703085) (lf 12396576851988690042896) (lf 136905641320629)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 12416639155) (lf 12617996332616565440534) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 6376054815) (lf 3293509))) (node (node (node (lf 900812294115631238) (lf 3391869) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653513) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 50033618214931) (lf 13872528070709319761976)) (node (lf 101715094462613) (lf 8120639541) (lf 119311441764505) (lf 3522847)) (node (lf 2214846491) (lf 3825606689) (lf 1612345848116068390) (lf 3342675))) (node (node (node (lf 42333143965709) (lf 117657408552976) (lf 42333143965709) (lf 42333143965709)) (lf 129205167038635) (lf 7315529805) (lf 132506789224625)) (node (node (lf 117108525703317) (lf 128656685744206) (lf 117108525703317) (lf 117108525703317)) (lf 133603213598867) (lf 1089990970954121427) (lf 14020102025498824900668)) (node (lf 50029859676187) (lf 1531963) (lf 121510733439179) (lf 3359023)) (node (lf 2214830097) (lf 56630687899719) (lf 66528037642313) (lf 3162467))) (node (node (node (lf 647179) (lf 128653061865496) (lf 647179) (lf 647179)) (lf 12684992683) (lf 5436465227) (lf 134156727894226)) (node (node (lf 47830836371463) (lf 136354072559706) (lf 47830836371463) (lf 47830836371463)) (lf 16443154611) (lf 14295916693) (lf 1056893)) (node (lf 120407060603019) (lf 12550824091) (lf 139103053766869) (lf 3391803)) (node (lf 12081004712) (lf 963883583378350214) (lf 1117024664621220008) (lf 3391851))))) (node (node (node (node (node (lf 141838208024582) (lf 3178861) (lf 141838208024582) (lf 141838208024582)) (lf 3691307015) (lf 7047028807) (lf 1630361895557480490)) (node (node (lf 9961593097067841011718) (lf 100066027552796) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 12684992653) (lf 114912858300615) (lf 2007157)) (node (node (lf 87421443301523) (lf 1982578) (lf 87421443301523) (lf 87421443301523)) (lf 16443220149) (lf 14832803989) (lf 3187075)) (node (lf 120409073868947) (lf 4094124077) (lf 139103053717661) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3228021) (lf 13356032135) (lf 13356032135)) (lf 7046766631) (lf 1663051) (lf 68727060930637)) (node (node (lf 5570207763) (lf 1294366) (lf 5570207763) (lf 5570207763)) (lf 7583703085) (lf 132505178595473) (lf 136905641074869)) (node (lf 7896026202252887867526) (lf 100617327796375) (lf 118761685926086) (lf 3211543)) (node (lf 121506840682645) (lf 139100905971869) (lf 194621209362531) (lf 3342663))) (node (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (lf 8560118009301034123400) (lf 129206509461643) (lf 1135037413930401964)) (node (node (lf 14161436819) (lf 113262180548666) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 12470512453668838203410) (lf 136905574121688)) (node (lf 119307280490633) (lf 101717107974297) (lf 136903761928345) (lf 3195173)) (node (lf 10805829783) (lf 1441222253261226016) (lf 127558852821190) (lf 3539287))) (node (node (node (lf 112710479093899) (lf 131951059927056) (lf 112710479093899) (lf 112710479093899)) (lf 128654404575370) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 17044108140563) (lf 1753174) (lf 17044108140563) (lf 17044108140563)) (lf 3825639475) (lf 1744981) (lf 139104127525053)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 990912328639266970) (lf 3162419)) (node (lf 88521357598865) (lf 12027736546106405347334) (lf 136905372803303) (lf 3408231)))) (node (node (node (node (lf 9799024774) (lf 3285391) (lf 9799024774) (lf 9799024774)) (lf 10847144912192706764806) (lf 99135754527527676485877768) (lf 129207851638955)) (node (node (lf 114910844559501) (lf 119857237147676) (lf 114910844559501) (lf 114910844559501)) (lf 3288686631) (lf 13960339658) (lf 68727597867093)) (node (node (lf 118208171548823) (lf 131956831289446) (lf 118208171548823) (lf 118208171548823)) (lf 31339772796967) (lf 48934106587207) (lf 3285391)) (node (lf 8043618172539944263826) (lf 68723570860077) (lf 1135028616763703452) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 50033081278475) (lf 13429788193594314162220)) (node (node (lf 3422773267) (lf 136350046027806) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 941365585509941392) (lf 1135041812513849524)) (node (lf 48932092846103) (lf 66524279136309) (lf 118211594469526) (lf 3244315)) (node (lf 8117288054694580748428) (lf 1532087) (lf 16242229475) (lf 3342667))) (node (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (lf 58827831877675) (lf 1053955576194228362) (lf 13577380161132188991568)) (node (node (lf 46731190542357) (lf 128655343566906) (lf 46731190542357) (lf 46731190542357)) (lf 11289920813158069854226) (lf 133605361361107) (lf 136904768684216)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 1794139) (lf 3326245)) (node (lf 18144022470681) (lf 1679561) (lf 127008761233574) (lf 3440987))) (node (node (node (lf 918828891648401546) (lf 100065759117336) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094009387) (lf 14027432077) (lf 1666395641519816754)) (node (node (lf 47830836387863) (lf 133055269191766) (lf 47830836387863) (lf 47830836387863)) (lf 3825639445) (lf 6241853525) (lf 139104060407996)) (node (lf 85232590957988797898440714) (lf 12685107379) (lf 120410617757850) (lf 3408183)) (node (lf 88521290481808) (lf 127008023060679) (lf 136904835915945) (lf 3539303)))) (node (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (lf 127005875298439) (lf 13490512009) (lf 129758144315562)) (node (node (lf 936836693155217544) (lf 131951865233436) (lf 936836693155217544) (lf 936836693155217544)) (lf 166029477363750) (lf 62127843434573) (lf 13724936103172250435636)) (node (node (lf 118208171532435) (lf 136355146301546) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501828630) (lf 12617996333166656897094) (lf 3449251)) (node (lf 1286173) (lf 8389107757) (lf 6376087631) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 120410416455883) (lf 139104127639757)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 131953275011216) (lf 63228026200147) (lf 13872528070710125199448)) (node (lf 84628054252200188107210760) (lf 66524279136297) (lf 66526426882073) (lf 3408159)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 57731273252903) (lf 3490127))) (node (node (node (lf 13624369291) (lf 100065222246416) (lf 13624369291) (lf 13624369291)) (lf 58827831861259) (lf 6241755211) (lf 13577380161131920359472)) (node (node (lf 117108257235091) (lf 119860592590926) (lf 117108257235091) (lf 117108257235091)) (lf 133603213615283) (lf 120410953375891) (lf 68727329366077)) (node (lf 1269787) (lf 1116994424628740264) (lf 12765570287955625000986) (lf 3162411)) (node (lf 2214846489) (lf 1630279) (lf 62129454243881) (lf 3293533))) (node (node (node (lf 647185) (lf 119856968712216) (lf 647185) (lf 647185)) (lf 7315365933) (lf 8707854109071898132620) (lf 134706483716275)) (node (node (lf 47830836371475) (lf 126458467762266) (lf 47830836371475) (lf 47830836371475)) (lf 12416622771) (lf 14564368595) (lf 25636634718)) (node (lf 102814874558611) (lf 103916399648923) (lf 68725718605853) (lf 3522871)) (node (lf 1417385) (lf 118211393151111) (lf 136904835670185) (lf 3309929)))) (node (node (node (node (lf 11208302727) (lf 3424627) (lf 11208302727) (lf 11208302727)) (lf 126456052375686) (lf 15638143177) (lf 68727060930667)) (node (node (lf 7674638256168252833928) (lf 102265185058846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 401449) (lf 132505178595533) (lf 139104664576213)) (node (node (lf 118209782145159) (lf 138554706460786) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957911) (lf 119311441748167) (lf 3383707)) (node (lf 121506840682651) (lf 139100906021045) (lf 6375989279) (lf 3342661))) (node (node (node (lf 900812294652502150) (lf 3416479) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637815465) (lf 120410282221707) (lf 139104396091565)) (node (node (lf 12013723795) (lf 128655075131446) (lf 12013723795) (lf 12013723795)) (lf 63225610018867) (lf 63227757748243) (lf 136905641238745)) (node (lf 101715631349911) (lf 3825541145) (lf 136903762043081) (lf 3178785)) (node (lf 2214846487) (lf 1441184869865881632) (lf 1612345298024710182) (lf 3359063))) (node (node (node (lf 86321394720907) (lf 119856431841296) (lf 86321394720907) (lf 86321394720907)) (lf 129204227498123) (lf 7315628109) (lf 132506990739664)) (node (node (lf 810733705035423890) (lf 131955220676686) (lf 810733705035423890) (lf 810733705035423890)) (lf 837769598330101906) (lf 981902380739747986) (lf 14020102025498824769596)) (node (lf 50031738724379) (lf 33539064487979) (lf 121510733439131) (lf 3408175)) (node (lf 2214797329) (lf 56630687948871) (lf 66528037642281) (lf 3260771))) (node (node (node (lf 253959) (lf 131951596797976) (lf 253959) (lf 253959)) (lf 15906218155) (lf 5436465223) (lf 134156727894194)) (node (node (lf 47832447049751) (lf 138553095848026) (lf 47832447049751) (lf 47832447049751)) (lf 12685090997) (lf 14832836821) (lf 8658034801)) (node (lf 120409073885339) (lf 12550758555) (lf 121510733455517) (lf 3440955)) (node (lf 1368103) (lf 1035941177416278150) (lf 1925227) (lf 3441003))))) (node (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (lf 6912663591) (lf 7047094345) (lf 130307900334283)) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 114363102478534) (lf 68727597867123)) (node (node (lf 100615582834835) (lf 2031736) (lf 100615582834835) (lf 100615582834835)) (lf 16443154581) (lf 16443416725) (lf 3195139)) (node (lf 120409073868939) (lf 4094124061) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 891803995751907463) (lf 3277173) (lf 891803995751907463) (lf 891803995751907463)) (lf 3825606697) (lf 50033081294923) (lf 68727060930605)) (node (node (lf 1812127763) (lf 126454441230366) (lf 1812127763) (lf 1812127763)) (lf 3288670225) (lf 132505178579089) (lf 139104664330421)) (node (lf 7896026205551489900678) (lf 828762948696850582) (lf 972895731106496662) (lf 3277079)) (node (lf 121506572181645) (lf 139100905906333) (lf 194621209395299) (lf 3375433))) (node (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 129207314768011) (lf 1135039063399170220)) (node (node (lf 7748434236364146507923) (lf 119859250413626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225610002451) (lf 120410953392339) (lf 136905574121656)) (node (lf 119307817394313) (lf 136901614297269) (lf 1117012018962530504) (lf 3227941)) (node (lf 10671579287) (lf 630857) (lf 127558852821158) (lf 3211609))) (node (node (node (lf 95118293082253) (lf 136349106503696) (lf 95118293082253) (lf 95118293082253)) (lf 1053944578930204810) (lf 13758980237) (lf 1990771)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 4094074931) (lf 5973385299) (lf 139104597410012)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 120960977617050) (lf 3277107)) (node (lf 88521223381137) (lf 118211393167559) (lf 132506789404873) (lf 3424615)))) (node (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 14027399367) (lf 129758144512202)) (node (node (lf 114910844559497) (lf 1277980) (lf 114910844559497) (lf 114910844559497)) (lf 401451) (lf 13960339654) (lf 68727597867061)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 31339772796951) (lf 48934106587159) (lf 3293443)) (node (lf 8043618172539944263818) (lf 68723570860061) (lf 1135028616763637916) (lf 3473729))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (lf 89464347826477860678582280) (lf 58829979607051) (lf 139104396091627)) (node (node (lf 5570256915) (lf 138549069316126) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 1728595) (lf 1135043461982617780)) (node (lf 31337759285257) (lf 3825655849) (lf 1777753) (lf 3375389)) (node (lf 8117414157133615939732) (lf 1532063) (lf 16242262243) (lf 3375437))) (node (node (node (lf 11476770955) (lf 83572547584016) (lf 11476770955) (lf 11476770955)) (lf 3959775243) (lf 1053962173263995018) (lf 13577380161132188991536)) (node (node (lf 10182981059645553156114) (lf 131953878499386) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11289920815357093109778) (lf 120410819158163) (lf 1121530463204868280)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 51133398278219) (lf 3162407)) (node (lf 18144022470673) (lf 1745097) (lf 1908841) (lf 3473755))) (node (node (node (lf 918828892453707914) (lf 102264782405656) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 30238247673863) (lf 136353804124246) (lf 30238247673863) (lf 30238247673863)) (lf 7852204085) (lf 7852466261) (lf 1139544861982818492)) (node (lf 87421711769747) (lf 12685107371) (lf 1810525) (lf 3424567)) (node (lf 88521156264080) (lf 118210990497927) (lf 136905372803273) (lf 3178857)))) (node (node (node (node (lf 581639) (lf 3506545) (lf 581639) (lf 581639)) (lf 100066833784966) (lf 14564335817) (lf 1062978719843958954)) (node (node (lf 936845489248239752) (lf 136349911810076) (lf 936845489248239752) (lf 936845489248239752)) (lf 1450033) (lf 62127843434569) (lf 139104933028083)) (node (node (lf 118209782145171) (lf 138554169589866) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501730326) (lf 12617996333166656897046) (lf 3482023)) (node (lf 51131384569877) (lf 8389107741) (lf 6376087583) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 129206509478091) (lf 139104127639725)) (node (node (lf 12013707411) (lf 119858981978166) (lf 12013707411) (lf 12013707411)) (lf 131953274978448) (lf 63227623530515) (lf 13872528070710125199416)) (node (lf 88520954929301) (lf 66524279136281) (lf 12691760790363645214744) (lf 3440927)) (node (lf 1302559) (lf 4094107681) (lf 1612345848116297798) (lf 3244369))) (node (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (lf 10994736881380184383498) (lf 7315497035) (lf 132507057856721)) (node (node (lf 117108525670547) (lf 1687630) (lf 117108525670547) (lf 117108525670547)) (lf 133602810945683) (lf 133605092909203) (lf 68727329235005)) (node (lf 17044376608787) (lf 1116994424628740248) (lf 12765570287955624935450) (lf 3244331)) (node (lf 2214846481) (lf 47834058006599) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 253963) (lf 1245208) (lf 253963) (lf 253963)) (lf 7315234829) (lf 1695823) (lf 134706483585203)) (node (node (lf 47832446984211) (lf 128657491050586) (lf 47832446984211) (lf 47832446984211)) (lf 12685058227) (lf 14832804051) (lf 8658067577)) (node (lf 120407060603027) (lf 103916399583387) (lf 12839352759550854397980) (lf 3211577)) (node (lf 1482921) (lf 127007486173319) (lf 1080992019110232232) (lf 3342697)))) (node (node (node (node (lf 13355786375) (lf 3473779) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 14564270217) (lf 62129722712141)) (node (node (lf 1204243) (lf 113260301500446) (lf 1204243) (lf 1204243)) (lf 7583703081) (lf 114912858316945) (lf 139104664576181)) (node (node (lf 6715326495144419672198) (lf 138555109113976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416639143) (lf 119311441748119) (lf 3211529)) (node (lf 86322065875085) (lf 103916399599773) (lf 1859683) (lf 3162439))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 129206375243915) (lf 132507057627309)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 63225878454323) (lf 63228026183699) (lf 136905641238713)) (node (lf 101715094462601) (lf 8120639529) (lf 119311441666201) (lf 3244321)) (node (lf 2080595991) (lf 1441222253529727024) (lf 128108608643271) (lf 3424599))) (node (node (node (lf 95117487743115) (lf 1179664) (lf 95117487743115) (lf 95117487743115)) (lf 129205167022219) (lf 100344827939109294114947084) (lf 132506990739632)) (node (node (lf 954862087250813074) (lf 136353267253326) (lf 954862087250813074) (lf 954862087250813074)) (lf 1089971177462849682) (lf 1089988771796639890) (lf 14020102025498287898684)) (node (lf 32437673615379) (lf 33539064487963) (lf 121510733373595) (lf 3440943)) (node (lf 10625473221738958618640) (lf 56630151012359) (lf 13282160193960348811304) (lf 3309923))) (node (node (node (lf 5301854215) (lf 136349643374616) (lf 5301854215) (lf 5301854215)) (lf 12685025453) (lf 6376005711) (lf 134156727763122)) (node (node (lf 47832446984199) (lf 1884262) (lf 47832446984199) (lf 47832446984199)) (lf 12416622741) (lf 16443449557) (lf 1056889)) (node (lf 120407194820755) (lf 846779546229620890) (lf 139103053766861) (lf 3473723)) (node (lf 3691323431) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3457387))))) (node (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 6912532487) (lf 7047159881) (lf 130307900334251)) (node (node (lf 44533509398537) (lf 113260167282716) (lf 44533509398537) (lf 44533509398537)) (lf 15906218125) (lf 114363102478534) (lf 66528306159701)) (node (node (lf 118207768879251) (lf 2064508) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424759956) (lf 9003002018649834406036) (lf 3227907)) (node (lf 6862900449933387776138) (lf 8389107771) (lf 1135028616763703500) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 22541666230281) (lf 22541666230281)) (lf 3288670217) (lf 58829979623499) (lf 13429734148749316948012)) (node (node (lf 3422740499) (lf 128653464518686) (lf 3422740499) (lf 3422740499)) (lf 7583703081) (lf 132505178546321) (lf 1135043461982863540)) (node (lf 7896026205551422750854) (lf 1515577) (lf 118761685926038) (lf 3375385)) (node (lf 121508719730837) (lf 851282596235411612) (lf 133606435250403) (lf 3162443))) (node (node (node (lf 5033385995) (lf 3473791) (lf 5033385995) (lf 5033385995)) (lf 3959791659) (lf 1053962173398221003) (lf 1974385)) (node (node (lf 1220629) (lf 1523770) (lf 1220629) (lf 1220629)) (lf 63225878437907) (lf 133605092925651) (lf 136905573990584)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 977398781112287384) (lf 3260709)) (node (lf 87971601793174) (lf 696393) (lf 1044962122311188646) (lf 3359067))) (node (node (node (lf 112710479126669) (lf 138548129792016) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 14832771277) (lf 63228563054643)) (node (node (lf 47830433718291) (lf 128657222615126) (lf 47830433718291) (lf 47830433718291)) (lf 7852171315) (lf 6241820755) (lf 139104597409980)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 120960977551514) (lf 3309875)) (node (lf 88521290514584) (lf 127007486189767) (lf 132506789404841) (lf 3457383)))) (node (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 14564270279) (lf 129758144512170)) (node (node (lf 114910844690577) (lf 126454307012636) (lf 114910844690577) (lf 114910844690577)) (lf 401447) (lf 13893189830) (lf 13724918087124272185396)) (node (node (lf 118207768879239) (lf 138553901154406) (lf 118207768879239) (lf 118207768879239)) (lf 31339772698647) (lf 48934106488855) (lf 3326211)) (node (lf 8043618171440365453450) (lf 4094074909) (lf 1135028616360984732) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 12175256455500821782538) (lf 132507057873101)) (node (node (lf 5570453523) (lf 102266795671606) (lf 5570453523) (lf 5570453523)) (lf 97318323159184) (lf 50033618231379) (lf 2039929)) (node (lf 48932092911641) (lf 3825655833) (lf 66526426882133) (lf 3391773)) (node (lf 8117414157133615939724) (lf 1499295) (lf 1892455) (lf 3440975))) (node (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (lf 7181131819) (lf 1679437) (lf 13577312604388730732592)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 133602945179827) (lf 133604958691475) (lf 2072701)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 51133398278171) (lf 3211559)) (node (lf 2214846493) (lf 1745101) (lf 66528037642343) (lf 3490139))) (node (node (node (lf 139271) (lf 113259898847256) (lf 139271) (lf 139271)) (lf 4094042157) (lf 14832738445) (lf 1666395090623021106)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 4094074901) (lf 7852499029) (lf 1139544861982818492)) (node (lf 87421711769739) (lf 12685107355) (lf 68725718605909) (lf 3473719)) (node (lf 368681) (lf 127007083520135) (lf 136905372803241) (lf 3211625)))) (node (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (lf 126456052383911) (lf 15638077641) (lf 129207784521898)) (node (node (lf 936845490254913676) (lf 138548935098396) (lf 936845490254913676) (lf 936845490254913676)) (lf 401453) (lf 62127843434513) (lf 136905641320661)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (lf 1396146124410372118) (lf 12617996333166656798742) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 95509714816837451367415836) (lf 6376054863) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (lf 12416589993) (lf 113813212455051) (lf 130307900154029)) (node (node (lf 14161191059) (lf 1490998) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 63228026216531) (lf 13872528070710125068344)) (node (lf 84122774184073) (lf 3825639449) (lf 136903762043093) (lf 3490079)) (node (lf 18144022454295) (lf 4094042145) (lf 1612345848116297766) (lf 3162451))) (node (node (node (lf 909820593553113227) (lf 113259361976336) (lf 909820593553113227) (lf 909820593553113227)) (lf 102815948431499) (lf 6241787981) (lf 132507057856689)) (node (node (lf 99516339658901) (lf 126457662455886) (lf 99516339658901) (lf 99516339658901)) (lf 133602945163411) (lf 133605361344659) (lf 14020102025498824900700)) (node (lf 32437673631771) (lf 1116994424628641944) (lf 12765570287405265141786) (lf 3309867)) (node (lf 2214830105) (lf 56630151028807) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 5301854219) (lf 126454038577176) (lf 5301854219) (lf 5301854219)) (lf 11879686315) (lf 44535523139655) (lf 133605898215603)) (node (node (lf 30238650327047) (lf 131956025983066) (lf 30238650327047) (lf 30238650327047)) (lf 12148170901) (lf 16443416787) (lf 8658067569)) (node (lf 102814874558603) (lf 12550824107) (lf 12839492372788570325020) (lf 3359035)) (node (lf 1482925) (lf 127008023044231) (lf 1117020816129196200) (lf 3359083)))) (node (node (node (node (lf 11208417415) (lf 3506547) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 15638012041) (lf 62129722712109)) (node (node (lf 1812111379) (lf 117658348077086) (lf 1812111379) (lf 1812111379)) (lf 401425) (lf 132505178595529) (lf 139104933028053)) (node (lf 7895918115861830975622) (lf 12416639127) (lf 119311441649815) (lf 3211535)) (node (lf 121506572230797) (lf 139100906021037) (lf 63229100089443) (lf 3211591))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (lf 15637881001) (lf 129207314800843) (lf 139104127393965)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 63225475784723) (lf 12470404365078758055954) (lf 136905641107641)) (node (lf 119307280507017) (lf 8120639513) (lf 136903762043033) (lf 3293473)) (node (lf 10551960966121102983190) (lf 1441222253529727008) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 112709673787531) (lf 126453501706256) (lf 112709673787531) (lf 112709673787531)) (lf 102266125508746) (lf 14027432139) (lf 132506990543024)) (node (node (lf 954862087519248530) (lf 138552290541646) (lf 954862087519248530) (lf 954862087519248530)) (lf 1089973376486105234) (lf 1089990970819895442) (lf 139104664527069)) (node (lf 50029859659795) (lf 33539064422427) (lf 120410684874907) (lf 3457327)) (node (lf 88521357631641) (lf 56630687883271) (lf 13282196222757367775272) (lf 3342691))) (node (node (node (lf 647175) (lf 138548666662936) (lf 647175) (lf 647175)) (lf 11879686285) (lf 5302214727) (lf 1099011914909499570)) (node (node (lf 84023517438318590189256710) (lf 1917034) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16443187381) (lf 14564368533) (lf 1056881)) (node (lf 120407194820747) (lf 1548349) (lf 121510733389981) (lf 3506491)) (node (lf 6912548903) (lf 1646665) (lf 1630362445917470762) (lf 3506539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf4248fc4d10a45 0x10342454921882a 0x1c442f4923891e 0x249e42087e0924b) (w 0x1e1c398c8410e61 0x1d76418875c9253 0x173c482492b8fca 0x21043c3492d91fa)) (q (w 0x24c60b281be925f 0x1e3a499c49d0915 0x20c4417478f8e32 0x1ad449ac78b105f) (w 0xaa41e149378786 0x24ee0b288c69273 0x123249ec5a70b85 0x14f41e8493f882e))) (q (q (w 0x250e42087589283 0x1bca4a2c5cf0d65 0x20b24a3c71b107e 0x210441f49499082) (w 0x1dde42087769297 0x7c43cc87d50e91 0x1c543f3494d8792 0x20b24a8c5bb129f)) (q (w 0x254e379894b9296 0x24bc3ac4955928a 0x25243b447598786 0x255e21f85609293) (w 0x17e24acc521091d 0xfcc247495b846a 0x257e22f892092bb 0x117c2464961891a)))) (q (q (q (w 0x2596420880c92c7 0x259e24e84a107a1 0x1ce24b4c43707a1 0x20ac402496b8e32) (w 0x7c4314874512db 0x18a44b6879692df 0x81414946298792 0x25c615083c292db)) (q (w 0x212a4b9c8490de5 0x1ce639c86f30e32 0x224a3acc7590525 0xf4c2464975870a) (w 0x25e64b3848492ef 0x23c24bdc10f0a51 0x123a4bec8e30b22 0x1104247496192c2))) (q (q (w 0x23c42ca88a292ff 0x260e0ea885c9303 0x2a358c6b10ca5 0x20cc3b1498585b2) (w 0x1d8e0f882cb0e82 0xef24c3c3310621 0xbfc3564989870e 0xa742ed864c9317)) (q (w 0x103420a8528931b 0x1f864b287e0931f 0x126c1e849918c96 0xb6a4c9c40d07f6) (w 0x9ec373499585e6 0x1ddc3c3499784f2 0x266e316865a9333 0x1e5a4cec4f312bd))))) (q (q (q (q (w 0xf243e8899f9056 0x268e29f86ca9343 0x18324d2c6950cf9 0x17b436149a78c5a) (w 0x1c6e38d88369353 0x1ec24d5c347028d 0x1f5c3d947b19026 0x26b6389876c8f67)) (q (w 0x26be41c883b0f11 0x2a4d8c5911141 0x1f1a4d9c17502f2 0x1c5c3bf47c79082) (w 0x26de41d8778936b 0x26d43e749b98e66 0x26ee37c8906936b 0x2a4dec9b31189))) (q (q (w 0x26f44dfc17302ee 0x27061f88484937b 0x159a422c8450de5 0x25024e1c57d0866) (w 0x1c543af49418a72 0x27162cb88e28ebf 0x62a4e3c3270629 0x1da20c5c18d0012)) (q (w 0x252418a418d9082 0x272649a86b68ed3 0xc544e5c18d0f0d 0x273e15b8364939b) (w 0x1cdc18a87170ee1 0x1ef641887bc93a3 0x21043dd49d38e6a 0x1cd24eac82d0f77)))) (q (q (q (w 0x2e409349d7935a 0x1d8638c876093b3 0xf42476c33111d9 0x20ec41c49db8afa) (w 0x1c5e38b873693bb 0x241239bc53f0d8d 0x278645b89df8662 0x7c43ba88350e85)) (q (w 0xb3438587648eeb 0x1e4c1e4470b8e8e 0x7c4388874a93c7 0x1d2e05e85648e23) (w 0x228a4f2c6950d8d 0x26dc3b549e78b32 0x27ae34a867a93d3 0x1f224f6c5a70c1d))) (q (q (w 0xfc424649ef9076 0x27ce1f2848c93e3 0x1b0a4fac7e50b71 0x1c4c4fa49f78d2a) (w 0x23a42f188e48e27 0x23a637d890491cb 0x24124fac6390cbd 0x41c0a649f98dfa)) (q (w 0x1d763ae876c93f7 0xc0428181a701bd 0x1db621e8056834f 0x23824d8c9b1113d) (w 0x26c64d885990b2a 0x23ca4fec4410ac1 0xe1444b49ff896e 0x24bc41f4a01870e)))))) (q (q (q (q (q (w 0xe5441fc6f30782 0x23241c2888e925f 0x28162e785b89407 0xd02503c7e10ca5) (w 0x279c47143418eea 0x28262cf88a68eeb 0x240c505c59f11fd 0xbde17b80de941b)) (q (w 0x283e446815911e1 0x28462c283a50361 0x14e4509c4c90a4d 0x8bc11a8660942b) (w 0x197420b85f6942f 0x1f5c4244a198cbe 0x23a647489009093 0x286e20a841b0cc1))) (q (q (w 0x16b250ec7151021 0x23c250fc0530c26 0x288644689070ae6 0x127c511c5e50841) (w 0x9e41428612944b 0x28a62348644944f 0x1232515c8410fed 0x93c1b34a2d87ea)) (q (w 0xd52518c38d145f 0xf0a1aac35703ea 0x12b42b54357853e 0x28d6418881a9467) (w 0x1fda026c04d0121 0x210440b47f792ca 0x25961f9848c9083 0x28de0f981f706a5)))) (q (q (q (w 0x85a51cc237055d 0x8144794a3b8462 0x28ac41b4a3d916a 0x1b6c38d8816947f) (w 0x205e11f84208e37 0x23c2520c787077d 0x1c02521c8d50b26 0xc3a08a459066)) (q (w 0x9241288a4783e2 0x292e34288aa9493 0x1f8a526c83b1031 0x244a527c8191076) (w 0x292c4564a518662 0x1c0c38080029497 0x1c0e20683fc8e03 0x2a529c0210919))) (q (q (w 0x252435c4a5582fa 0x1c0c2454a57862a 0x20ec3ad4703891e 0x21f23bcc77914b3) (w 0xd9a52dc32f0662 0x93c46749999332 0x297e0c0856494bb 0x1e02530c49f07a1)) (q (w 0x186436e47198e32 0x298e19788708f03 0x20da532c2050b75 0x1c543b74a678eee) (w 0x29ae221848e94d3 0x29b602880530c2d 0x2352537c43f091d 0x29c64e2897d087e))))) (q (q (q (q (w 0x183a539c3310785 0x1c543c64a758c5a 0x23542cd88a28e2b 0x29de4c0843f0b37) (w 0x204253cc6830dc9 0xb0c46347158e2a 0x1a0c1bf86e894f7 0x27a64f4831094fb)) (q (w 0x19ba53fc62d0dc9 0x15e44ed4a818586 0x2352541c56113b7 0x134c2b549c5938a) (w 0x13f43544a858306 0xefc4e58312950f 0x1edc41987409513 0x296440c4a8b83e2))) (q (q (w 0x19a430c8a789033 0x2a36038885c94f3 0x1a0c3744a8f9146 0x2a4e0c185649523) (w 0x1df454ac8130ff9 0x1bac18186e4952f 0x1f9e53487e69533 0xd92534c5bb0622)) (q (w 0x93c3004a9b8586 0x2a7e54b8366953b 0x18643724aa18c02 0x2a9641d87f89547) (w 0x13dc26e4aa78ed6 0x2aae24f848c9553 0x2162556c6190dd5 0x20c43fd485983c6)))) (q (q (q (w 0x19a42fe881b9036 0x2ac638c8362955f 0x1fe2559c5e50cb5 0x81418847f994b2) (w 0x2ad628086ea94b3 0x1e9a3dbc8330f6d 0x10fc2b547a79066 0x2ae62e686b8956f)) (q (w 0x218a49cc6f11271 0x1b7255dc2a1053e 0x28fc36e4abd8c36 0x2afe2e686c2947f) (w 0x15aa560c3e50a51 0x186c3284ac389a2 0x1f9641887e4958b 0x20c6149892b0b71))) (q (q (w 0xf42495c3f1091d 0x1da435a4ac787ca 0x7c011852a9593 0x2b3627d83d09597) (w 0x2b3e233898f0a4e 0x2b1a568c3e50909 0x14a2569c48f08ce 0x8ec2fb499d933a)) (q (w 0xf4256ac65b0cbe 0xfcc2954ad789fa 0xf4427d856495b3 0x2b763ae829295b7) (w 0x103c1e84adf862a 0x2b8e27a83d095c3 0x1b0c36582ff0d55 0xad40f982b295cb))))))) (q (q (q (q (q (q (w 0x119c5718ace8567 0x121a15ac3e50ace 0x1c6c3364acf8ab2 0x1c6e37882c3071a) (w 0xc52573c0530915 0x1b0a574c5b90fce 0x17343654aeb8d06 0xbcc1a84aed864e)) (q (w 0x1b1c11f85f495df 0x1f842dc4af18d86 0x1b2a3f0c6f10ca6 0x103c2464af38476) (w 0xc522879295eb 0xb0452347938792 0x281c2db4a458572 0x1ab2503c5cf040a))) (q (q (w 0x2be63708af78606 0x19ea503c6f1140d 0xdfc3754afb8b3a 0x2bfe27e86e495fb) (w 0xc5a580c4f30ac1 0x22dc150820515ba 0xdc1e84add9202 0x162c1e7858c806f)) (q (w 0x1636029848e8b17 0x13442934b03838e 0x15f421c8566960b 0x25ee4a0897a960f) (w 0x1594584c5010cf1 0x10fc2424b0b8996 0x1b0c11f86c6961b 0x14ac2078526961f)))) (q (q (q (w 0xc4c4e583c29623 0x2c5603888529627 0x1592385c70b03e1 0x6fa58bc56b08c2) (w 0x1cca58cc59901d6 0x252c35b4b1b9076 0x2c76342894b8de6 0x154458fc9ef1085)) (q (w 0x10ac3c94b218de6 0x10342e4442b884a 0x169c33c4b23882e 0x1584029844a964b) (w 0xa140fc4b278aca 0x2c3c37282fb1653 0xe541df4b2b8d8e 0x27241df4b2d8df2))) (q (q (w 0x11b432149c98dfa 0x180c1b0866e965f 0x148428f850686c3 0x2cce30d85fc9663) (w 0x2cd600e84130075 0x178c3304b37847a 0x1f2658d87c89673 0x12641e4899f0f69)) (q (w 0x12e425787928933 0x211e42386f28f6b 0x5642aa499f9026 0xa045974b1b8852) (w 0x25ca597c6610cb6 0x2c8259dc7cf0fae 0x204c3e64b3d8dee 0x10a430185510ffa))))) (q (q (q (q (w 0x1ff60ab81be8f9b 0x122a59fc3f10a55 0x1f5c40f4b418846 0x1eaa40fc7cf0cd2) (w 0xc218870f0f0a 0x2d16319860c9687 0xadc33e4b47886a 0x275c1894b498d06)) (q (w 0x83c2f385c49697 0x1bcc42487c0969b 0x2d3e39c89309093 0x210a5a8c8430de5) (w 0x20e637988391076 0x1e6c1e448438dae 0x2d4e41b86d88f37 0x6fa5aac3210a4d))) (q (q (w 0x26bc36e47398e72 0x26464c885b496af 0x1f025acc6550d85 0x2412f47c18fae) (w 0x1c644254b5b85b6 0x2d7e379836916bb 0xe341b28a670db9 0x2d8e221800a96c3)) (q (w 0x212c3b9c7910ee5 0xcd45b2c6f30626 0x842934b6781de 0x12442424b698a46) (w 0x2db63b9831696d7 0x2dbe5b483fb0a45 0x20425b8c3490d95 0x267e3258811933e)))) (q (q (q (w 0x16d25b9c0fb037d 0x8c43654b758b9e 0x19ea5bbc5eb0b8a 0x83c2e24b798632) (w 0xb3c33d4b7b8bd6 0x2cac3744b7d8d32 0x1e5e3cb83c89657 0x2dfe2e2802307f1)) (q (w 0xfd42e54b818b86 0x170c4ad85ca9707 0x2e162f186c292b7 0x2d025c3c4430915) (w 0x1a543724b898922 0x2e3621a848a9717 0x16ea1b4c16506d1 0xb3c33e4b8f8026))) (q (q (w 0xf4c2444b918d32 0x2e4e1a585468913 0x15525cac59d0b69 0x4442a44b9782ca) (w 0xf225ccc5230a56 0xbe435647998f32 0x1ae25cdc6790d02 0x1c541e0495392a6)) (q (w 0x18a61388628973b 0x2e7e21a849b0915 0x16d42dd82230bc1 0x2e865cf83d08447) (w 0x1f3a5d1c5410d8d 0x6142b547cf8fae 0x2d765ae86f28faf 0xc4a5d2c5cd0b69)))))) (q (q (q (q (q (w 0x1ac0d84ba781f6 0x2eae06c85069753 0x1b925aecb5d06c9 0x1542244bad8af2) (w 0x154a5d7c60f0c1a 0x197258fc6f3163e 0xf6c2404bb18b9a 0x2ed61f885229767)) (q (w 0xf0a5dbc5e30cb5 0x2d417b4bb9865e 0x2be62808af885ef 0x25125ddc6ff1201) (w 0x41c50a49458df6 0x28460348a10942b 0x24c2512c3e71449 0x1bec4c649318b2a))) (q (q (w 0x24be37c892e931b 0xa386c70d0005 0x1c14001470f8e1e 0x1c1e38380028e0b) (w 0x7c2001c7090005 0x1d0c0f847098e82 0x1d0e3a281f08e83 0x7c23a2c74703e1)) (q (w 0x1d4411641f18e92 0xf263ca83c8845b 0x1172205c7a50815 0x212c379445d8f5a) (w 0x1cbe41d872e8de7 0x1ca2116c8130459 0x20cc3ec47298f22 0x1d26419879c8e8f)))) (q (q (q (w 0x1d4a3a6c8330e99 0x20d438247519066 0x1d0641a87408e0b 0x1fc21e4c8350791) (w 0x20ac41147539056 0x1c1e41587068f23 0x1e5a3a1c82b0e85 0x202c3ed47959056)) (q (w 0xe40580028f2f 0x1cfa3a2c80b0e89 0x1f543d0473f8faa 0x1e863ea87d28f3b) (w 0x1e62386c7d50e19 0x1e1438747998faa 0x1e1637c89888e1f 0x287a3d2c59916e5))) (q (q (w 0x14bc3cc47ad80a2 0x10a45d947d38a62 0xc6e18d89948fab 0x193436c83b30d69) (w 0x251c50e89dd105a 0x122a3ecc84716a2 0xe141df47db88c2 0x136c061867a8fe3)) (q (w 0x204e236865e9017 0x1e1a411c63915a9 0x2044328482b928e 0x20d628d848c9067) (w 0xd9241dc70d0ecd 0x275428a484b870e 0x55c1b249898d6e 0x2dce219848a943f))))) (q (q (q (q (w 0x2c225d9c1590f49 0x13dc3404b0989ea 0xa043214bbd8cf6 0x19025dfc65b0cc2) (w 0x1c425e0c6e9050a 0x1a5c5c24bc38726 0x2e761c38b9c978b 0xf0a5e3c4c71769)) (q (w 0x2d5c1e04bc99056 0x2f3605e84da9797 0x1f7a5e7c59d0d01 0x24d435c4bd18e1e) (w 0x196c14a85cd0786 0x1c3c3dc4bd38cbe 0x2f5e256867c97ab 0xcf43b14bd9856e))) (q (q (w 0x2f7607081c697b7 0x2f3e15b84ad179d 0x25a57dc2b715f5 0x299c1b34bdf852a) (w 0x2cbe2f18b2e94cf 0x198430c82951795 0x20ca5e5c5e30cb6 0x9f415748338c36)) (q (w 0x196c32f86eb0bce 0x28d43d74be18c72 0x3bc4c447af8cd2 0x15443e787e89313) (w 0x1fa621483db0b6a 0x197a5f1c82b077d 0x2f9614a86dd0c32 0x2f9e00283fd0919)))) (q (q (q (w 0x2fae2458be9889a 0x19125f6c4f70dd1 0x2fc630b8bef84f6 0xcd44c44bf38c1a) (w 0x2fd63cc87f29313 0x201a5fbc62d175d 0x17725fcc6270f32 0x1efa5fdc7410fde)) (q (w 0x167c28985fd152a 0x2ff625b842907b6 0x29ba5ffc1810acd 0x188c4a64c0187a6) (w 0x2f043724c038c4a 0x1b92602c69f1783 0x10fc5f94c078d3e 0x302e25685269813))) (q (q (w 0x194a606c6830d8d 0x154a38ac3c30e2a 0x1baa607c1590ae6 0xc0c3544c118606) (w 0x1f2e51a87ca9827 0x37240fc81f0aa1 0x30560d981af0166 0x1baa60bc5cd0cb5)) (q (w 0x1832609c6e51826 0x124432d4c1988c2 0x2c862148b209837 0x149a60ec22b0bb9) (w 0x16141e84c1f8216 0x308e3758c218b06 0x19ba612c153038d 0x131c5d54c278b3a)))))))) (q (q (q (q (q (q (q (w 0x1c444044c298d36 0x2bfe27d8afe9857 0x2f426f4c2d9826 0xfac617c5290a46) (w 0x30ce40286269863 0x30d61f585e50b85 0x19aa618c3cd1861 0x70c2934c378b3a)) (q (w 0x30ee1f585c29873 0x14a261ec1110a51 0xf2c5d74c3f87d6 0x310e2d38c349883) (w 0x3116208840d0cb5 0x311e32f84170cb9 0x2e6a624c10b0a51 0x42c0e34c4b8b4e))) (q (q (w 0x1832627c1df189b 0xbb43484c518b4e 0x131c33c4c538d72 0x314c3594c558d36) (w 0x315e34e867a98a7 0x18e45934c59859e 0x114c2404c5b8c5a 0x118c2254c5d88ae)) (q (w 0x3186222856698bf 0x9f432e4c6382f2 0x1acc60e86b698cb 0x319e2ce85c2983b) (w 0x19ac33480af097d 0x18bc21c860c897f 0x31ae087852a98d3 0x18a2636c4650125)))) (q (q (q (w 0x173c325865308b6 0x116c22985fc8c53 0x31c638887f498df 0x97a639c3eb0a45) (w 0x5e45614c7584f2 0x31e6019824298ef 0x31ee2e584110b89 0x16d263ec36f0dd5)) (q (w 0x1b7c33c4c17982e 0x31442308bae98ff 0xfdc2944c818b4e 0x321662285229907) (w 0x321e20a841b1335 0x19ea642c62d190a 0x1b9a644c69d05a6 0x1e1c1e14c8b8ce2))) (q (q (w 0x323e06780c4991b 0x1372645cc8b175d 0x1e12648c5670182 0x20fa649c2a7067a) (w 0x3e42154c95870e 0x32661ed8512992f 0x300c19e82a70779 0x1b7436d868d0d16)) (q (w 0x183412c86449937 0x188c3254c9d8c2e 0x17945df4c9f8926 0x3846054ca18796) (w 0x3296256866c9947 0x159a653c6391825 0x137400480c10896 0x2c406f4ca9964e))))) (q (q (q (q (w 0xefa655c14f02a2 0xf4253ec94b14fa 0x2fba656c57f0af6 0x2fbe306861708da) (w 0x25a657c1171905 0x8c10a4cb18506 0x32d631c86e49967 0x32ce2e28cb30b85)) (q (w 0x17145bb86cb063a 0x18bc252865a863b 0x12ec0798518996f 0x32ee317860c9973) (w 0xf4265ec5ed07a1 0x97a65fc53b0a6e 0x183430b863700a2 0x330e2f485c29983))) (q (q (w 0x2e0261dc5e91875 0xf42662c5c3081e 0x2b92663c5430a82 0x178c5c28cc98a02) (w 0x13ec23389209997 0xf342f68ae49243 0x32466488560999b 0x1592667c387077d)) (q (w 0xe1c1e04cd182ea 0x33562f1831c99a7 0x335e35083450d89 0x1ba25a2c4391689) (w 0x336e3508cd98736 0x2c1e583863318f9 0x33761e6841715c9 0x337e4228a350cd1)))) (q (q (q (w 0x1b0c670c5cd0b71 0x33961a286c699c7 0x1baa673c3030d55 0x33ae31a8ce9874a) (w 0x1b2a676c69f0d85 0x17bc32e8cef846e 0xcc0a74cf18c5a 0x33d613b82ae99e7)) (q (w 0x1aaa5cecb9d0ca5 0x24a67bc5f503ea 0x12dc64c4cf98392 0x3392424c8491933) (w 0x135c3404ce58d32 0xc762d3831c99f7 0x198a67ec9db1715 0xa143744cff8556))) (q (q (w 0x340e30c86e69a03 0x2fc18c837905b5 0x118c2b04d0585e6 0x15f45c54d0788da) (w 0x13446838cbe9a13 0x343623383d09a17 0x343e34c82d30cf9 0x342665f8d0b1a11)) (q (w 0x1b9a685c0650121 0x18e45c54d118c76 0x132c4ed8d1387a2 0x202e40586789a2b) (w 0x122261dc5a71875 0xfc44b04d178846 0x346e21f848a9a33 0x170a68ec62f07a1)))))) (q (q (q (q (q (w 0x13cc4ab4d1f87e2 0x348e21184849a43 0x258268bc4911a2d 0x10cc6484d258a36) (w 0x34a621a83d09a4f 0x1b1a695c27b04bd 0x1a7c5784d2d8d46 0x108c2474d2f879a)) (q (w 0x278c3d384309a63 0x19bc17386928f4f 0x13dc4ab4d338cd2 0x30141e84d358a02) (w 0x349e1e78d26980b 0x25de2e689770b69 0x301e4ed8c0707a1 0x30ba69bccad0acd))) (q (q (w 0x151269cc3cd07ca 0x34ee3168c8715fe 0x32ea690c4fb1a41 0x34c0624cbb886a) (w 0x34f634286da81a7 0x1c4269fc3cd0b11 0x16da6a0c2a3054e 0x1d8a100c5d70402)) (q (w 0x10442464d4385c6 0x1e64413868e9a8b 0x351e29b89608d1f 0x19e26a4c4611599) (w 0x35362638d4b8d2e 0x353e26b81830ad5 0x196a499c4351265 0x178c4e08d5188c6)))) (q (q (q (w 0x118c2454d538936 0x355e21a84849aab 0x2efa530c49b14c1 0x35661e8849f0bda) (w 0x149a568c49f15a1 0x178c18e4d5b89aa 0x35762658678863b 0x18b46438aff07a1)) (q (w 0x358611b86609abf 0x15126b1c40f12c1 0x24c26b2c3cb079e 0x127c4f94d6781f6) (w 0x35ae17a82da9ad3 0x2efa6a8cd51177d 0x12326b6c48d0822 0x11845714d6f8946))) (q (q (w 0x35ce24d8b729ae3 0x2efa164c7650591 0xf4c21985b50b9a 0x123a6bac48d0916) (w 0x13342b24d7787ea 0x2e0e1098b829af3 0x1722668c4d719a1 0x137a6bdc21307ea)) (q (w 0xfc45354d7d89e6 0x360611785c89aff 0x360e06080b9167d 0x36162e1841b12b5) (w 0x1b2a653c3cf194d 0x330a6c3c5eb069e 0xe141b34cc387ce 0x362e23483d09b13))))) (q (q (q (q (w 0x36362f583490d89 0x12326c7c3cf0c81 0x12dc28a4d9187d2 0x31264a08c489b27) (w 0x144a6cac16d038d 0x26d41b34d97896e 0x366e36f86c29b33 0x1b9a6cec6a10d8d)) (q (w 0x13f43624d9f88da 0x1b9449086c29b43 0x369635d86e49b47 0xd9a6d3c69d0dcd) (w 0x11b432d4da98e32 0x1f6c1e84dab87a2 0x36be3f385b49b5b 0x369631c8da50cb5))) (q (q (w 0x36c61e884f3164d 0x1aaa6d9c70d104d 0x1a2c6014db589fa 0x11940354c038d1a) (w 0x36e60ad85529b6f 0x2a6ddc9e10d69 0x36fe00f8dbd817a 0x9526e0c3f30a51)) (q (w 0x22fa6e1c7090ea2 0x169c30b4dc5867e 0x123c24e844c9b8f 0x372e27989609b93) (w 0x2b641f98dcd8a52 0x2d5e5ab8cd29b9f 0xefa6e8c0811161 0x1c226e9c3390722)))) (q (q (q (w 0x1c326eac2970536 0x18aa6ebc15f02c6 0xcdc1df4dd988b2 0x12944fa43378702) (w 0xa5c14d81f093eb 0x2cdc12086ca9bb7 0x10542464b37966a 0x13f427986789bbb)) (q (w 0x136a6f0c5a71bbf 0x11a43094de389e6 0x379e0218b429bcb 0x37a62b380c10ac1) (w 0x1ba26f5c44d0915 0x13cc5e64ded8746 0x37be22f844c979b 0x24c04b82391669))) (q (q (w 0x6bc05981b29be3 0x31442d38bf08167 0x37ce20d83d097e3 0x37d62d38de1198a) (w 0x37de16986990cf5 0xf426fcc27d0cbd 0x37f64e18dfb87ce 0xcbc4f0853f10e9)) (q (w 0x3806245859a9bff 0x184c36d824514cd 0x2bfa701c5a90d06 0x2e40054e058c32) (w 0x121a704c5631c0f 0x253c60b4e0b87e6 0x38364ed8564982f 0x383e08a811b0015))))))) (q (q (q (q (q (q (w 0x25747044e118eea 0x24844c0859b0eea 0x332666486c29c13 0x33de5728cf715e1) (w 0x17fa709c49f0909 0x293c3344e158c32 0x386634186c89c2f 0x2c1e88469170d)) (q (w 0x18343ba83f307ca 0x148a70dca770b36 0x38764ab8b0d1242 0x387e70e83e51505) (w 0x13142d58e1b091d 0x29dc70f84d309a2 0x387e4c0859b0eea 0x1ea2710c48f0b35))) (q (q (w 0x1fdc32947a98e86 0x36fc29447f78c06 0x7ec52b4e238a46 0x295e2e185cb0b9a) (w 0x6342e4882d1571 0x2ec00583131596 0x295c2d6867d056e 0x14dc43a8905066a)) (q (w 0x3874378853909fa 0x384445b852d01c2 0x26041f88bb512fe 0x25842cd8775167e) (w 0x166c3ba83f1176a 0x14ac704848494af 0x26043ba852312fe 0x81418a4ab98b36)))) (q (q (q (w 0xcd40708a5711fa 0x384445b8cbf120a 0x250443a852b12fe 0x26042cd8ab90866) (w 0x241a565c7750a46 0x1adc30c868515fe 0x63454a882d0bfa 0x2b2c29686f10ede)) (q (w 0x241419a842311fe 0x25fc70888b7197e 0x10cc4a088750a56 0x283448185231572) (w 0x1dd42cd89811c3a 0x166c4b08a5711fa 0x258255cc7750a46 0x148c2d48ab91bbe))) (q (q (w 0x26042cd87751c3a 0xe347014ab994ae 0x2fc46386810cfa 0x2b9c446800b0306) (w 0x241c2b68467195a 0x341c541856102a6 0x295c3788433162e 0x166c55c83e507e6)) (q (w 0x2d82565c9810eea 0x61430988c70c32 0x2e415b800b00a2 0x149c33e8153111a) (w 0x2b0c483856d0af6 0x387c4ab8d211a6a 0xfcc52b86f114ee 0xf9456583d11302))))) (q (q (q (q (w 0x2d863ba859b1572 0x149c05d89fd0015 0x16a46ef8bbd1612 0x260456583d116c2) (w 0x2ae41f283f314ae 0x16ea565c7750b36 0xcbc3f3c3150fce 0x22dc47e8a0d040a)) (q (w 0x13ec29380e11c22 0x21d452b8acb07a6 0x2ae41f9800b142a 0x180a5b0c7750b36) (w 0x22341278385153e 0x108c463815302ea 0x2d842b08a930aca 0x2b2c50688ff1302))) (q (q (w 0xfcc0058a5711fa 0x2a7e2cd87751572 0x15ec36d838d1119 0x1bc44fe8b618ada) (w 0x2a7c2208a83120e 0x26043ba859b07ca 0x17342da87e313ba 0x2ae41e98acb141a)) (q (w 0x1b2c6068a5711fa 0x2232606c7750a6e 0x54c0ab85630af6 0x17fc36983669c07) (w 0x1f8c55287eb0e32 0x23f42e685b5049e 0x2b2c66489fc8da7 0xf942208a830a6e)))) (q (q (q (w 0x26043ba859b1572 0x4e406d4e09953e 0x158c283817905fa 0x16d43f189dd16c2) (w 0x38242e686bd0da6 0xf4c3788c0d1c06 0x23f45658a0d11fe 0x2a0c483800914ae)) (q (w 0x2ae41f28a9f0882 0x149c45189810b36 0x2a2a06dc7750a6e 0x12fc12582bd0bae) (w 0x21041b383650b6a 0x20dc1c68719124e 0x15ec5b0888d107a 0x26042a589e70de2))) (q (q (w 0x24144fe868509c6 0x1f5c4638e0301b6 0x2a7c2208a83120e 0x23f44c088ff141a) (w 0x2ae41f283d314ae 0x2b2c48187750b36 0x14470340db9146 0x348430b856b0a4e)) (q (w 0xfcc4c080db14ee 0x16ac2cd87751572 0x122a06dca571596 0x10cc2b0813988ce) (w 0x2ae41f280db07a2 0x36e3ba89810b36 0x260426289610b35 0x12fe06d87750a36)))))) (q (q (q (q (q (w 0x26442e68ae51259 0x131437886cf0c36 0x1dd44c080db09a2 0x1c64517450791fa) (w 0x1a0c1bf86691042 0x240c25686e50dd6 0x1dd44c080db09a2 0x6144638507120e)) (q (w 0x23fc506856702a6 0x23f42d5800b1c36 0x38841e983f107e6 0x124424d84691202) (w 0x12fc26884d30b36 0x1dd406d84c507a2 0x12fe2cd848b1302 0x12fc283c3e5091d))) (q (q (w 0x2a3225fc7750b36 0x36c26283d10942 0x26042cd84bf0866 0x2c4b288a30eea) (w 0x134c2cd84bf0882 0x12fe3ba898101b6 0x36c25f85591c01 0x12fc2ac8ad31302)) (q (w 0x166c4c080db098a 0x117c25540db8eea 0x166e4cc83c0897f 0x290c65689db1401) (w 0x1bc41978a888baf 0x1dd61978b128da7 0x2a41ec9cd0785 0x2ec0054981822e)))) (q (q (q (w 0x159c27a8d0c9323 0xbe416d49cd8ad6 0x2836340867913cf 0x123c517cdef0919) (w 0x29de31086d894af 0x14ac293840f07f5 0x240c26886809513 0x2a7e15b82c31517)) (q (w 0x134433c82f90d01 0x2b2e1358a469573 0x134455c82db0d01 0x1dd637887749573) (w 0x36c52ac17f14a9 0x2c5c56d4ad39486 0x20f6197883c95b7 0x170c2e582350429))) (q (q (w 0x2d866e68b3e9627 0x30364c98d5515a9 0xb0c5e8cbd10b49 0x93c1268011014e) (w 0xa4c18a83110b76 0x1e1c4a1818d124e 0x343610286f10786 0xa4a6e6c16f038d)) (q (w 0x1de41b34def849e 0x198448047798526 0x93c47f4e018b9a 0xe140ec83c09c07) (w 0x3846067814a9c13 0x24026ffcdff116d 0x25042dc8c0d125a 0x21d44938a150a7e))))) (q (q (q (q (w 0x34341de81d70f0e 0xe1410280070de2 0xa1c0364e1b87a6 0x197c245809708c6) (w 0xa7c480885d0946 0x37fc70d82950542 0x223429585271622 0x360c0b680c111fa)) (q (w 0x290c0048113038e 0x231c1d788b712fa 0x2a70dc0db075a 0x387e4b28e1d95ce) (w 0x240442e8e218946 0x14a2712c2a1053e 0x389e1f98ad909e6 0x38a660f84f90295))) (q (q (w 0xc9c1978dff10ea 0xf4c44681d91a1a 0x389c0058b0302de 0x388442e849b07a2) (w 0xeb446383af116e 0x71c70f898f1c4a 0x25f45218e1b01b6 0x76424e885c9c43)) (q (w 0xc9c27b8d0d07a2 0x173428d86cb15e2 0x12441e987e1125a 0x38ae2d78901040a) (w 0x14fc68681d710e9 0x24b471585271bfe 0x5bc1e9888d0fc2 0x38941d688c71606)))) (q (q (q (w 0x71c70f898f0922 0x16bc4be8a431c36 0x36c1d788b7040a 0x23f23f0ce211202) (w 0x2c58187e107e2 0x25f452180db1b9e 0x76c49c47e19c36 0x264c24e890110ba)) (q (w 0x24e61e884370916 0x24b43c28d2f120d 0x3432581c9010542 0x387e197829f03b6) (w 0x128c245804f1be1 0x24e45818e1f10ba 0x6344a787870b72 0x23f410283150ede))) (q (q (w 0xf4c1f883e50a3e 0x3841d688c71486 0xcbc70d81170016 0x25f43f0810b10ea) (w 0x147e06d83af116e 0x240449cc4a310b9 0x24e2581c2a1053e 0x194c1e1890103b6)) (q (w 0x2004552880f0f1e 0x17242ce85cd0c06 0x7ec10288fd1626 0x23fc1278b0315be) (w 0x123c24884230886 0x21d4197851f091a 0x38408b810b0016 0x22dc4638e1b0fc2))))))))) (q (q (q (q (q (q (q (q (w 0x290c4be83af075a 0x1fda28fc0db0de2 0x128c24789010846 0x180a3f0c4910de2) (w 0xf0c3c38a2b1a62 0x17343f0885d03b6 0x1bc42e585c90b3a 0x2e44e647f79606)) (q (w 0xfd41f884830246 0x1fdc53788fe901f 0x4a4591851f101e 0x5f46bb800a901f) (w 0x36c21f89cd02fe 0xfd452a81c695bf 0x23fc06d880f0fee 0x1fde28f8b2315be))) (q (q (w 0xfd42418a551399 0x2a407c51f01b6 0x11040e381090206 0x35de28f80db139a) (w 0x22341c289991c11 0x54c0c08171118e 0x1fda4ccc0db0de2 0x26646bb8875065e)) (q (w 0x16742e687e110ba 0x23fc40785cb0b92 0x81447e8b2315be 0x2c0c0fd851f0612) (w 0x1fde1d780da8fc3 0x93c407c3ad118d 0x1f845918adf11fe 0x23f40fd851f01b6)))) (q (q (q (w 0x1f863fb88b7040a 0x1b4a4ccc59d0c05 0x19f40eb89030586 0x32b4280888d1402) (w 0x2f443a85651c1a 0x2c1e881030176 0xf9c2198441118e 0x122c1d680e107ea)) (q (w 0x147c06d81c7091a 0x1fdc45b820511fa 0x28b452a46d38fc2 0x81447e87e10da6) (w 0x1fdc45b851f01b6 0xa541508e008da7 0x1d7c4a782930b72 0x23fc12783670efa))) (q (q (w 0x122c246843f07a6 0x22341c281530da6 0x23f40c088c702e2 0x36c28f8a55145a) (w 0xf4c68688fc8fc3 0x7c424785a7065a 0x1c34481843f0c2e 0xb0415c82c311fe)) (q (w 0x9141278247049a 0x250c3bb829306ca 0x343637883c10f0e 0x23f45788a071209) (w 0x2b7c6908d350b3a 0x93c47f843f0c2e 0x1de44808491048a 0x128c24e84a107a2))))) (q (q (q (q (w 0x2c0c68681d910ba 0x223400683850fc2 0x6040b88a55118e 0x22dc28f80db02a6) (w 0x1b2a0c0c6d30fee 0x21d46bb8543082e 0x22dc19389e1065e 0xc523bcc1810fee)) (q (w 0x3723f0c18d17ba 0xc140e3800b0212 0x1ba422080b709f2 0x16042b28567035a) (w 0xdfc1c28907111a 0x1f843c383bd0f0a 0x36c3788b030ef2 0x1b4c3fb88b70a3e))) (q (q (w 0xab404c47798302 0x1ac3208035140f 0xa1c1e880dd03f2 0x110405b84f9060a) (w 0x6bc37486eb087e 0x16042b28567035a 0xe14483888d1386 0x1bc41de878506fe)) (q (w 0x1ae3bc81810a3e 0x40c56fc4410015 0x36c0e3848b0212 0xcbc43a8bdd8a3e) (w 0x1fdc45b806b1aef 0x1f82035c7790302 0x36c03587871aee 0x60436987f7116e)))) (q (q (q (w 0x2f7459a406b8ef2 0x198404c8241091a 0xa8414f890110ba 0x6043bc806b052a) (w 0x1ae06d83ad118e 0x240c256859d1501 0x2714561856b0c2e 0x1b4e54889068303)) (q (w 0x241a3bcc1811c05 0xd8c56e83870c5a 0x11143068181048a 0x2c4c47e859f11fe) (w 0x26dc526866f0b3a 0x240c16183130ed6 0x231c25684d10a42 0x44c00580e1075a))) (q (q (w 0x42c43a832f022e 0x36c1d788b7138a 0x1f861f58b128303 0xd8c2cf85d711fa) (w 0x1dac54a89b70c06 0x16b416183130ede 0xebc45b89c51206 0xeb446388ff049e)) (q (w 0xe0c1de47f781b6 0xae43868ddb03e2 0xc4c0fe82030582 0x20043c78773062a) (w 0x1fdc55c859d0c06 0x108c22288ff049e 0xf40c0856b0aca 0x44c43a800b065e)))))) (q (q (q (q (q (w 0x71c07081170216 0x22dc4e2851f0de2 0xeb4463806b075e 0x934386418181b6) (w 0x1c641de83671bb6 0x1fac16082b90f1e 0x81437885bb14d2 0x2a7c4f483648fd7)) (q (w 0x23f410287eb0b3a 0x149c1e983f71bfe 0x3445b89c50a56 0x23f41fb85ca8fd7) (w 0x1b1a3fbc1fb040a 0xc4419389e11bfe 0x19b42ce86830fee 0x1dec4d68a350cde))) (q (q (w 0x134448182c306ca 0x22341c287eb095a 0x54c0b88ad3038a 0xeb445b88c70302) (w 0x271428f80db075e 0x11b4322406b80d6 0x185c695860c8303 0x1dee20d85c88a3f)) (q (w 0x1fae2938b1115b5 0x172a3bac29f0ee9 0x10344e649e987e2 0xf42534c48f0916) (w 0xfc45894a8187d6 0x2b4e256866e953f 0x81e10381ff148d 0x1ba4373846d0b11)))) (q (q (q (w 0x1ac0e080da95b7 0x108c30c861295bb 0x1ac0e180da966b 0x122c15a848e97bb) (w 0x134c6e7800b0882 0x1d4438442b58fd6 0x35de150883c9a57 0x22da700c1c300d5)) (q (w 0x387e06d8e1b875e 0xa4a710ca4d0cd9 0x134c3f54e258ec2 0x38b66e7800a9c57) (w 0x8b2717c2c30621 0x1c2404185d3004e 0x1c0412382b90e3e 0xc4402088c70e0a))) (q (q (w 0x1e344a1818d0526 0xf0c07280ed0f0e 0x6d4378832f1aee 0xeb423a806b0392) (w 0x9e06d82a1040a 0x1c8c19680ff0629 0xae4382870d03e2 0x91c126806f0582)) (q (w 0x6343bb829306ca 0x38240ad87871286 0x1bc4463888d070a 0x217447880db036a) (w 0x9c43a81df03c6 0x1ac10282a1056a 0x2f741d68e1f0a12 0x2ee2013c0db15ba))))) (q (q (q (q (w 0x267459f40ed8542 0xfc4495848d17ba 0x2d82013c02711fa 0x13cc692422d87e2) (w 0x93c14a8758856b 0x21d447f865f065e 0x122c29f843508c6 0x1bc41e88993181a)) (q (w 0x9c480806b0392 0x8141d688c71b9e 0xebc45b822d11fa 0x36c15a8b110a56) (w 0x167433f89028eb3 0xc442dd82b70586 0x19fe102818d124e 0xdfc1c386e9120d))) (q (q (w 0x19fc3c383bf0f1b 0x14e429b84fd14b6 0x14ac1e9875909f6 0x1ac0e486f1056a) (w 0xeb446383af116e 0x19fe06d822d11fa 0x36c1d6878d118d 0x21740f188748eb3)) (q (w 0xf041df829f065e 0x36c03581c90de2 0xc4416189028f1b 0x16e42e686c313be) (w 0x1e343c3818d124e 0x131c27b84f50eb2 0x81406d83ad118e 0xa542e688308eb3)))) (q (q (q (w 0x23fc32f865b049e 0x264c245843508c6 0xf4c1f2875907a2 0x81433f85270a52) (w 0x373c463822d11fa 0x36c1d788b7075a 0x1ac0e180271202 0x2b041e8402781b6)) (q (w 0x1d664c789cc8cff 0x1e3620d84110a51 0x20c63c3818d0621 0x31a44a18def11fd) (w 0x23f42d58787040a 0x241414a8bcb19a6 0x11b438d865f0d0a 0x32b41e88907111a))) (q (q (w 0x72437889db0bae 0xebc45b8a4300d6 0xeb4463856d1206 0x9143bc45d781b6) (w 0x290c4a188410526 0xebc45b806b0382 0x37fc365471b81b6 0x22dc19389df0ef3)) (q (w 0x23f2493c0db075e 0x7ec102859d0b8a 0x210438d899d8cde 0xa5449383c30f0e) (w 0xb0c2eb878d0cc2 0x13143ac8901118e 0x159c2b58903095a 0x290c0e486f11586))))))) (q (q (q (q (q (q (w 0x22dc03581c1075a 0x175e06d8027075e 0x634420899d0621 0x1bc449383c30f0e) (w 0x231c161806b0392 0x36c1d788b7075a 0x334c1bf86d28e37 0x29343c383630cda)) (q (w 0xa4c3ad8943136e 0x16b447f87f7049e 0xf4421d84390016 0x724378871b0f1a) (w 0xb0c2ac84c5095a 0x134448183ad118e 0x290c03581c10fd6 0x1b4e06d83af116e))) (q (q (w 0xc443acc28b06c5 0xefc3c3818d0eee 0x21d4446832f070a 0xa7c42e81e303c2) (w 0x1bc446382c30da6 0xebc45b83ad0392 0x7043f584d11206 0x1b4e52180db00d6)) (q (w 0x2e722ebc0270bae 0x1e344ed890708fa 0x1b4c38d85670b9a 0x175c15088c711aa) (w 0x1fac25684d11206 0x36c37883ad0382 0x9c521806b0392 0x175e039885c88fb)))) (q (q (q (w 0x11f4369c17d1c55 0x38040138a4301b6 0x1b84673402781b6 0x132427d852688fb) (w 0x1d6e14f8cd28e37 0x5c43fbc5810acd 0x140048122924f 0x27145388a68933b)) (q (w 0x291a521c02712fa 0xfc05582b90c3e 0x1bc40768e1a94e3 0x2b0603581c901b6) (w 0x1e1c5158aad0c01 0x10fc47f824f1582 0x160449388750846 0xe1c446890703be))) (q (q (w 0x271403580db070a 0x2ab61bf802712fa 0x54c52a800d1a19 0xa4c12788ff1486) (w 0x9c4be89c501b6 0xa841e087871286 0x1bc4556806b0392 0xd9c53886009287)) (q (w 0x93c3bb8a2b06c6 0x23fc3c3820303fa 0x290c1e089430846 0x1bc445b81c114d2) (w 0x271403581c901b6 0x2ab4150802712fa 0x13724a1c0db075e 0x250c4074a7189ea))))) (q (q (q (q (w 0x2ab6480894381b6 0x1972560c20511f9 0x186414a88ed11ca 0x18041e083bf0b3e) (w 0x1ddc54a87870c06 0xb0c0e483630efa 0x18ec05b8ba891db 0x1ba42b286eb1552)) (q (w 0x23bc44481e10b02 0x23b41bf8387070a 0x3745d448eb91d6 0x334427b869d0c76) (w 0x160437485650dd6 0x2224476c1df03c2 0x298a56ec37f070a 0xf041df829f10b2))) (q (q (w 0x22cc03581c90de2 0x216601380db075e 0x2c531c3e91555 0x1a0458584d707a2) (w 0xd8c30182b70b3a 0x21643c387771456 0x290c473824f11d6 0x29a421184330882)) (q (w 0xeb446383af1166 0x250c55689c50382 0x36c035802712fa 0x2b7447748598de2) (w 0x93c4758859070e 0x108c219844111ce 0x1bc44598a691486 0xebc4e28aad1286)))) (q (q (q (w 0x1ac0e083ad118e 0x2166013897d01b6 0xe1448388ed1119 0xeb4463837f070e) (w 0x2ab453484410866 0x25f406d806b0382 0x3832473c027138a 0x1592475c3d10996)) (q (w 0x311426b85a918fe 0x298c246800b1bfa 0x290c47583cd093e 0x2ab453484410866) (w 0x25f406d806b0382 0x35b2476c027138a 0x27841df4943893e 0x14044008b850f1e))) (q (q (w 0x16a42b2860309f6 0xf4458584cb0b3a 0x1bc447388ed1286 0x10cc21183af0392) (w 0x93c4e28aad14d2 0x1ac0e08a4311fe 0x36c1d688c712fa 0x2c0c32f48e7804e)) (q (w 0x18041e08619052a 0x1df43bb8a950f0e 0x108c0e486f106c6 0x93c4e28aad14d2) (w 0x1ac0e08a4311fe 0x239c48182c312fa 0x22dc01383ad118e 0x3832013c0db075e)))))) (q (q (q (q (q (w 0x1bc61e6857917da 0x21d442e80ef0ee9 0xe1444681df03c2 0x239c48182c3004e) (w 0xeb44638859116e 0x1ac0e480db075e 0x1ae2f185c4804f 0x36e15c838906c5)) (q (w 0x34723bac3e70ef5 0x2e94361477b9436 0x239e2cf88f490b3 0xff2476c41107f9) (w 0x167c335497d881e 0x290e2f6865a938b 0xddc307863503f1 0x1b1c587899505e6))) (q (q (w 0x156465f880a955b 0xddc1b586170dd2 0x2b7634a86790cf6 0x2d864ca8df30d89) (w 0x19e40618aad15ba 0xb6a556c6950cf6 0x118417a861506e2 0xdc631986e50dce)) (q (w 0x7e431a839f0dcd 0x1b1c587899505e6 0x18546ef8aac8c2b 0x19ec33c80c306e2) (w 0x198432243718d2a 0x1b141a881f3046e 0x331c1e8895f0836 0xddc6fb860f0c2e)))) (q (q (q (w 0x19e4061837116c2 0x185a30acddf0cf6 0xfe2556c60f08c6 0x145c38b130a36) (w 0x11a431785f504be 0xb6c0fb81f50796 0x2b760618aad06ee 0x2b74306843d04bd)) (q (w 0xb6c4ca81f70d8a 0x30c30a8aad06ee 0x214230ac67b0cf2 0x215a56ec0730102) (w 0x2b7656e889d00e2 0x2044514b61812a 0x2e9656088b6973b 0x22325d4c0fb0a29))) (q (q (w 0x55c4434bb9872a 0x183a5e5c8c3113a 0x1e944544bdd8c62 0xc42472c8bd11ca) (w 0x239645e88e513ae 0x192c3d286f71159 0x1dbc3b88a1d0e2e 0x15cc59e464b8622)) (q (w 0x275e45a88c11106 0x23bc44487871659 0x275c188864b031a 0x12440fd88e51362) (w 0x2c1fa848d0b96 0x108c2e682b70886 0xfe4589418d8b5e 0x193a325c449000a))))) (q (q (q (q (w 0x1dbc50e864f8542 0x224a444c9d70622 0x222447b88a902b2 0x108c2e682b7031a) (w 0x7ec24684911362 0x110c00583f50b96 0x36fc00d81490392 0x110c00583f50b96)) (q (w 0xde41a881b10c96 0x2c2426584f9075a 0xdc457883d11a9a 0x2ab45ee8327095a) (w 0xa1c14286190c2e 0x7e44ca82590c1e 0x1b0c58786c705e6 0x19ec33c80c30c2a))) (q (q (w 0x30241d68b60831b 0x19e406189951016 0x1bfc48c464b8cf6 0x26c4f98adc9113) (w 0xeb43c683510276 0x105c3258417083e 0xa040c683cd083e 0xdc4556860f050e)) (q (w 0x7e44ca825917ba 0x1b0c58786c705e6 0x19ec33c80c30c2a 0x185655886f2831b) (w 0x1c343ab464b870e 0x156c27a84de91cb 0x19ec5de898a91df 0x26c623486429317)))) (q (q (q (w 0x924ebc65d0cc2 0x169c2e54ab187ea 0x2d862d385c4967b 0x1aa25f6c4f509b5) (w 0x34043724ab5956a 0x31fe31a860e981b 0x1972353cab50d4d 0x1f7c2d14ab58c5a)) (q (w 0x1206214848099cf 0x234a680c4d51511 0x1b9a686c85b00e6 0x167c45c4d1d8d2a) (w 0x1e064ee87809a4b 0x2f5a320c46d0c81 0x186c4534bd78d06 0x1b9c32086e89a9b))) (q (q (w 0x149c5b4811c8c83 0x35de13d81f89adb 0x308423389db0b11 0x5e42b34def8a02) (w 0x38261e784aa9c03 0x19ea70fc2370cb9 0x1932715c2ff05e6 0x38ce1508e318b9e)) (q (w 0x17142e1840d142d 0xab40fc4e358be2 0x52271cc2ab1c6f 0x304453f4e3b806a) (w 0x37bc3754c118c5a 0x178c32e4def8dce 0x37e631d8df89c7b 0x1b9a0c3c053030d)))))))) (q (q (q (q (q (q (q (w 0x358271fc6a10736 0x18b43734d618bde 0x390e21485549c83 0x1592722c4a707a1) (w 0x385c2da4e4782f6 0x30bc00383fa9c2f 0x186c4cf4e4989be 0x32fc6f1499f8dee)) (q (w 0x169c5bc818c9c97 0x393612785fe96f3 0x393e20d840f1279 0x39460f985f91965) (w 0x6324c4c5331311 0xf42729c67b059e 0x14c0c84e558bd2 0x30841d286ee9caf))) (q (q (w 0x167c4a888469cb3 0x22fc299886a92a3 0x397620b85f89cb7 0x397e482853310e9) (w 0xbe433a80c305bd 0x16d4527866e8ceb 0x398672f88e2949f 0x398e291841116dd)) (q (w 0x36e2732c7a90861 0x279a733c4ad0f9e 0x149c33c80bb0642 0x279e5de8ddf098e) (w 0x275c36284fd0ef5 0xf2c4a1477b8d96 0x275e2f789d69287 0x24a4c1c9831145)))) (q (q (q (w 0x35242454e69883a 0x39b6027806c9cd7 0x53a6f2c45f1bc9 0x35c0a84e6f81c2) (w 0x1a9635283d09ce3 0x37bc374846915ad 0x54256bc4151242 0x17de2fb841b083e)) (q (w 0x39ce1e583cf0a8d 0x11f25e6c51d1799 0x304477447d8a02 0x36de0278db691df) (w 0x334a5d6c69b1759 0x16545cb4cd38df2 0x2b1637b8ac4972f 0x34f273ac49f1485))) (q (q (w 0x1bdc55e4d3d8dea 0x2ea62cc8ba8957b 0x2c6a6c9c5911b25 0x14e46144b1b8b26) (w 0x1f562c987d49853 0x32622cac595181d 0x166465c4c0f8b26 0x2bd620a8af48b33)) (q (w 0x38ca64cc6f51ba5 0x164c4244cb98df6 0x275e0f989d69093 0x2c724aac6fb12a9) (w 0x164c3e64b1d8dea 0x1fa62cb87e88f9b 0x2f4a3ecc6f50fb1 0x1c0924bd38dfa))))) (q (q (q (q (w 0x160c61441218242 0x30a637b8c9e824b 0x34e264fc5911b2d 0x1be43ad4d398a76) (w 0x3b637f80ec8eb7 0x3252590c5931641 0x1be43254c958df2 0x2ff62cb8bfc8c97)) (q (w 0x18a2583c57d160d 0x1ab433d46298df6 0x169c5bf46ad977a 0x167c2db4b7f927a) (w 0x374e21f8a689b2f 0x1122719c3db0b71 0xfec2944e7788be 0x39ee02a87029cf3))) (q (q (w 0x39f62e28c7b0bf1 0x39fe48785cf1239 0x97a740c065012d 0x3a0e307860d00aa) (w 0x1b12638cc710bbd 0x125c46a4e858606 0x10fc491449790ba 0x183c55686449d0f)) (q (w 0x24242e789129d13 0x3a361d386e89d17 0x3a3e00284430e05 0x240c4788d9311c5) (w 0x3a4e21486029d23 0xea0c4c0b90311 0x11c40364e95883e 0x18ec3538d1080db)))) (q (q (q (w 0x3a662ac85229d2f 0x1e0a74dc4f70d55 0x396c45947838e8a 0x33de2808cf69cb7) (w 0x19e274ec5cf0d69 0x13445b44e9f89a2 0x3a8e0bd85669d43 0x184a752c4450fad)) (q (w 0x1a9c37341818302 0x14ac2078acc9d4f 0x363c3544ea98a4e 0x1b1a6c7c6411d4e) (w 0x1b2a755c69f09f6 0x15aa756c417082a 0x20e469e4eaf8846 0x2f5c36d48398dea))) (q (q (w 0x1f3c41b8bd78aa6 0x2272758c973128e 0x36d43654eb387b6 0x3ad616183129b6b) (w 0x3ade1a2834903f1 0x3ae646b82051161 0x393275dc1571115 0x19aa3fcc2930ff2)) (q (w 0xb0c2cf8e4d1036 0x3af62f18cb29037 0x206633588190525 0x1b1275fc6a103f1) (w 0x93c5504ec18d2a 0x235421488f09543 0x3aee0b28eba9d87 0xc42762c6bd0dcd)))))) (q (q (q (q (q (w 0x2a9e1028e4d154e 0x2a9a763c63b03f1 0x2fd2553c2c30b3e 0x8a42f0845509d2) (w 0x180c337866b0806 0x2a9c14985b70b76 0x253c3af859f049e 0x1dac526876f152a)) (q (w 0x1dae10282c30622 0x21c2553cae316d1 0x2ba2438c0fb01d2 0x93c45d4ae3840a) (w 0x5944404ae9915e 0x5644424bf582b6 0x21ac07588b29d93 0x3a443b487190e2))) (q (q (w 0x74442e48b3840a 0xa4c3ae8e2e83a3 0x23fc47e824f040a 0x1d7648188b7118e) (w 0x1802765c071114d 0x3b2c4304ecd8846 0x1bca767c24f1d97 0x3b461028e259c4a)) (q (w 0x3b4e45f82051219 0x198276ac0711155 0x13443f54ed78946 0x104420d891e8fd7) (w 0x103420a891e9db3 0x2c2208e629db7 0x247c33e85bd0176 0x35242808b091d42)))) (q (q (q (w 0x1fac5618ed907a2 0x3b662688565162e 0x2b2a76ec0fb0629 0x149a565c2930082) (w 0x1a0c57d4edf9322 0x1f9435a89870b6e 0x31fa57dc82f135a 0x20446a4c7f84b2)) (q (w 0x3b8e2eb88d49dc3 0xf02772cb9d11a9 0xb0418b4ee78542 0x11c623886449dd3) (w 0x3bae11082ed03e1 0x41c776c10f0015 0xd341a2811c9ddf 0x27e2778c009000a))) (q (q (w 0x161a779c9bb0d42 0x3bd60d681a900ce 0xef277bc7c11d21 0xac2444c7851112) (w 0x8e41584ef9846e 0x2f2277dc0970126 0xd3c0fc4bc98662 0x149a77fc34d1dfb)) (q (w 0x36642aa4f018176 0xa1c14080969e07 0x3c1e2b681ae9e0b 0x346a313c8070c4d) (w 0xe445e14f098922 0x3c2e02082549787 0xa4a786cd411051 0x4c1054f0b9e16))))) (q (q (q (q (w 0xcac3884f0f8526 0x16c0d4432b8666 0x3c4e11780989e23 0x3c3a78acc7b07a1) (w 0x7e23a6c7090e9a 0x122a787c39f0736 0x135c5494f178c0a 0x3c6654a85fe9527)) (q (w 0xf4278dc43f1bd1 0x8bc6594f1d94c6 0x3c862208dbe9e3f 0x1c02791c4410915) (w 0xa5464a4f2582c2 0x3ca62f186c49e4f 0x122a619c7431865 0x36a43794f2b8c12))) (q (q (w 0x192e013864a9b53 0x31142464f2d848a 0x3cc621a86129e5f 0x10e43094f338c5e) (w 0x358c1e84f358c5e 0x1a045de84da9ac7 0x27744f78bd69e6f 0x3ce62348d1a97af)) (q (w 0x1e3c79dc0270de5 0x3dc3804f3d8782 0x3d062f38ab49e7f 0x276a7a1c0cf024d) (w 0x12846c84f45988e 0x13a627486929e8f 0x26dc7a4c02716a1 0xbe43744f4b86ca)))) (q (q (q (w 0x1a0c6524f4d85ea 0x3d3e27f81b2994b 0x2a6a7a8c6950dd1 0x1bec74e4f538eee) (w 0x3d5e2ce8e4c9eab 0x16dc2dd84030bc1 0x286c23683d08bc3 0x7f41884f598cbe)) (q (w 0x6f418b43338666 0x3c960ae8f249eb7 0x3c479f4f5d8e12 0x80c0fe8a449e7f) (w 0x18527afc247049a 0x18e41e84615849e 0x3d8e34f8a609ec3 0x13a633584e90cdd))) (q (q (w 0x1c443a388290b42 0x169c1b84f658e12 0x3da630f8e4c9ecf 0x19aa7b5cb231565) (w 0x1f740f885a10d12 0x3dbe4ed86e89edb 0x3dc603d80750e19 0xb6a7b9c2470525)) (q (w 0x16f42434f758186 0x3de634d86e89eef 0x194432684050bbd 0x197a2efc26f04e6) (w 0x1a6c78a4f7b8c5a 0x21c444f4f158b4e 0x3d6627d8f589efb 0x29a27bfcf7103e1))))))) (q (q (q (q (q (q (w 0x147c7c0c61700a2 0x9c7934f83887e 0x357634b8d5c9e4f 0x3e1613b82810c25) (w 0x32f27c3c2a11929 0x18f632f86610c7a 0x18f4722c4a51c89 0x3e2612783628c7b)) (q (w 0xd9c1b180ab1a85 0x3e360138c949f17 0x3e3e17f82fb0dcd 0x1bba7c8c59f0cdd) (w 0x2a7c9c56d06fe 0x106c6104f95820a 0x3e5e4f28ec11ea2 0x2aca7ccc5a718b1))) (q (q (w 0x18cc78a4f9b894e 0x1ae427686909e2b 0x30ac31546918d6a 0x3e7622a862a9857) (w 0x3e7e2f284a70cc1 0x17227d0c2a1107d 0x20a42744fa3881e 0x1a843204fa5858e)) (q (w 0x308e7cd8c228c83 0xd2c2f485430d95 0x2d4455286029f4f 0x1fd42f04fa98b3e) (w 0x3dc46ed4fab8e22 0x33ee16b8cfa9f5b 0x2fa254ec4291539 0x2d043004be995ea)))) (q (q (q (w 0x3ec61a18e709f5f 0x19727d9c4190291 0xcc4441477b8ef6 0x20ee41d82cc9f6b) (w 0x3b5a7dbc29f14e5 0x1cac0b54fb98bce 0x2ac41d416b8e0e 0xcb415283c28e57)) (q (w 0x3ec5a587a4854b 0xe5e3c183969077 0x221a31bc6370c25 0xf6c5324783872a) (w 0x3eee19487089697 0x3ef61e885f30d95 0x3efe142827d1c79 0x218a31bc2590c6d))) (q (q (w 0x1ec6eb4fc180e2 0x3f1604088dc9f87 0x1b1427d841b0a8d 0xab43304fc78d8e) (w 0x22627e4c4a30bde 0x37144354fcb9ba2 0x3bc4344dc594b6 0x2f727e6c50910e2)) (q (w 0xd343634bdd84b2 0x2c527e8c6a11f9f 0x1a544054fd381f6 0x3cc63198f309fab) (w 0x194a7ebcd290c19 0x114c5a148119022 0x3f663cf83e29687 0x3f6e10283db12a1))))) (q (q (q (q (w 0x214a7eec07310b5 0xa7c7efc8650662 0x22a27f0c3c1077e 0x182462f4fe38102) (w 0xab47a0460980aa 0xbde28282f698bf 0x1b2a7f2c7011005 0xadc5ae4fe79472)) (q (w 0x3fae11d82ae9fd3 0xe1c64a828d1b51 0x8bc32e4c9582ca 0x3fbe62384be9fdb) (w 0x22ac44c833117c5 0x3fce2f186ca9fe3 0x238647080fb1169 0x3b727fac15f0f25))) (q (q (w 0xd340fc4ff79396 0x3a061558e809ff3 0xf8a7fdc0670125 0x84c5584ffd8802) (w 0x6ba558c02b021a 0x1c0c84fff80ca 0x128c7405001800a 0x40161bf8288a007)) (q (w 0x24a803c165115d 0x19c0d55009806a 0x403634f86c6a017 0x395a7ffc3a51ffd) (w 0x6aa807c4730166 0x51a808c57b01b2 0xe8c0d6501381ae 0x2974489501581ae)))) (q (q (q (w 0x405e2f3866094bb 0x402679c34719e5 0xe1442741018e46 0x18d41d28d1c8e47) (w 0x406606b814a909f 0x2f2280dc4050d1d 0x3ee280ec6fd0542 0x17c476b4fb9855a)) (q (w 0x1be464a501f855a 0x408602d8092992b 0xa227d0c6ff1f41 0xa2603282590c62) (w 0x2d72807d00f035d 0x1a6436350238586 0x8147195025869a 0x3ed67da88949c67))) (q (q (w 0x409e458833111b9 0x40a61a785eb0d89 0xe94815c3a303f1 0x150406c814aa05b) (w 0x40c62c086eaa05f 0x40ce16184b70cdd 0x40d61d482830355 0x19e433d80c31329)) (q (w 0x59c0b4870ca06f 0xf443198fd6a073 0x3ef66978fbca077 0x15a281ec39f03f1) (w 0x12c43c94569895a 0xda612783688963 0x12dc6c981b70aa5 0x40fe13b81f8836f)))))) (q (q (q (q (q (w 0x8146cb50418476 0x411604088a4a087 0x39f27f1cfe311b5 0x2242395047842a) (w 0x93c4884089811a 0x1e0432f408d919a 0x7360e6888c8f03 0x242a7e0cfc11151)) (q (w 0x9ec628504987b6 0x140c06e504b9b8e 0x235a826c1a9035e 0x17cc2a3504f8102) (w 0x414676089e51bbe 0x15a829c62d1d05 0x59447d505588c2 0x3614294505791a2))) (q (q (w 0x416e2338586a0b3 0x1c442d816510a9 0xf3c2a4505d837e 0x41860bc8562a0bf) (w 0x245282cc3f120b1 0x2702831c8d1049e 0x39745da8c311e42 0xfc468f8d8512b6)) (q (w 0xfc4294495b9cfa 0x419612e86169e43 0x149c295840f0a91 0x41a62e78952a0cf) (w 0x862835c29903e1 0x173c408506d8046 0xb2c7b887669023 0x1ff4498888aa0df)))) (q (q (q (w 0x41ce30d8842a0e3 0xf3c21c8bef1921 0x41de0298702a0eb 0xea83cc17f0fd5) (w 0x41ee04880970832 0x1b274ac2411d29 0xa1c238406d850e 0x3f361848fcc88e3)) (q (w 0x25c2240c5930901 0x1bec71849718dfe 0xa2615582889c63 0x177a74bc1f71d2d) (w 0x165c7ed41ef83de 0x6de2c881b68b2f 0x326a2c8cd1b1ae9 0xe7414445df8dfe))) (q (q (w 0x164e2c98e428513 0x3eda64dc41519b9 0x1bf45e44cdd8dfa 0x20ce37b88329793) (w 0x41d231ec2ab0c79 0xf347044d7598d2 0x390e0ad88909c13 0x22927dbc5cd0cc5)) (q (w 0xa147444eb39d66 0x223c0ad88f29fb7 0xb2600182c8a0eb 0x73642e81cd1145) (w 0xf820e5c1cb1119 0x2f646dc507d8f46 0x2f663bb87c706ca 0x27a482c823512b5))))) (q (q (q (q (w 0x13442b0495b9a3e 0x287e1c68a1ea0b3 0x82a639cc7307a1 0x1d043b1874f0002) (w 0x82e6818e308003 0xa4a3a7c15b0b25 0x140433e4d038542 0x420602a848aa0ff)) (q (w 0x121a841c1791a6d 0x270c1e850858942 0x7940a3508787ca 0x40ac0d65089819e) (w 0xcc01a8c211ffe 0x3c34348508b819e 0x4236263867c9e1b 0x1592847c1e50351))) (q (q (w 0xe0416550918b02 0x42564158356a127 0x137c1e684f31cf1 0x3e4625b8f909cf3) (w 0xf4273cce791511 0x9e474b50979046 0x3cba84cd05314ea 0x108c5b54f2f94c2)) (q (w 0x426e211870296d7 0x29f64a3878714f9 0x427653a827920a5 0x12327a2c6e31e89) (w 0x104c0a6509f94c2 0xa5466950a1881e 0x17c401b8420a147 0x17c65308484806f)))) (q (q (q (w 0xff2852c2690ec5 0xbec1d350a1a142 0x2fc0608680a14f 0x42ae2518b86a153) (w 0x12c2856cb090b0d 0xf4c6b744b18976 0x3c8e2518f22a15f 0x1faa858c2bd040d)) (q (w 0x303474650b3822a 0x147c1fa85aa9d1b 0x42d6002843f14de 0x42de432807311b9) (w 0x197c3098f8504bd 0x389c26f8ad8a173 0x1a6c84650bb800e 0xb5c26a8680a11b))) (q (q (w 0x1c8e3918854a17b 0x52285fc43b0ac1 0x5dc02b50c189f2 0x35e60be8d78a187) (w 0xefa862c9af19a5 0x10441fd47238e46 0x42fe85f8b26a18f 0x1582864c2a10c99)) (q (w 0x16b2865cb27088a 0x3f347be4d7f9afe 0x285c00d82149efb 0x3f362f285c90842) (w 0x2bc2866c46117dd 0xaec4c34cf799ee 0x356e0898d5aa19f 0x434624580050899)))))))))) (q (q (q (q (q (q (w 0x247a630c17f18c1 0x2bbc33d50d39502 0x22ba577c6c7161e 0x220e45d88831462) (w 0x275a518c5e31989 0x3af42f185c5045e 0x4356226848e93af 0x435e5b785a71419)) (q (w 0x5240a782fd01bd 0x21b40eb8884a1b3 0x237c2c988fa90db 0x2cec2c950db922a) (w 0x3fc60138ff0a1bb 0x1bd637a86f7122d 0x154e01381650aa5 0x9c45b8bc91209))) (q (q (w 0xa543c08788a1bf 0xe1c6e290df077e 0x2c8447f47819376 0x416e704905aa1c3) (w 0x74643a81d11145 0x36e2871c0a70ec5 0x3fa475850e59676 0x3fa60ad8eb1804e)) (q (w 0x190a4e7c9cf17ad 0x2f5e32f846d1e0a 0x439e1e583cd0b0d 0x197c36d82952189) (w 0x161c577846d0d06 0x149c59784f50b52 0x15b41d781c30f02 0x416c0ef83871376)))) (q (q (q (w 0x2a723c0c58b03c2 0x197c4308619147e 0xe1c7c68295053e 0x26ec2b6905b1fba) (w 0x180c5e78550947f 0x1ddc214824f1f12 0x28ae0138a2b0f8e 0x71416d82f51e21)) (q (w 0x1404293867d0016 0x161c55384f50a06 0x439c2c58bd708ce 0x3c9c553c3af1ab6) (w 0x1e041ac88d5147e 0x1a0c36389e08f03 0x20dc1de86db064e 0x28ac41b8be50f0e))) (q (q (w 0x26ec2b6905b11fe 0x42c80c4a3f870e 0x1a0c3638dc503f2 0x20dc1de86db064e) (w 0xaac577c9470f0e 0x28fc5538295055a 0x26ec2c5856d075e 0x7241c3835911aa)) (q (w 0x1e0647880270f02 0x217251fc6991709 0x3faa0edc87503b6 0x184c32f865b04ee) (w 0x13d46b8858708da 0x356c86b4aa7a1ce 0x11b4793865e979f 0x2f3c27a858708ce))))) (q (q (q (q (w 0x1e048738359075e 0x3e141568aee97af 0x1184553865f052a 0x13d42c3846708da) (w 0xd642b683af179e 0x1e044dd90e70b16 0x9c5eb81c9070e 0x2cec2a94781920e)) (q (w 0x197a577c4ad154f 0x93c7814b3ba146 0x169c23690ac979f 0x1ddc4e74bd79902) (w 0x7e24e7c7870f12 0x119c4094be58c62 0x235486e88fe9027 0x11b456a4f11804e))) (q (q (w 0x1e047724f2788ce 0x11847c288128f03 0x2dc62f78b709fbb 0x24027f5c3871d61) (w 0x1b7480cc8ff0c36 0x416e5a889dd070e 0x1e042b680270dea 0x3fa61c68fe8a147)) (q (w 0x28124e7c027139d 0xf5c81c88b70412 0x399447e8c0303e2 0xebc5b784ad0aa2) (w 0x188c312868d02d2 0x324c0b288a3004e 0x3ac436e86db1202 0x27744f786f30f1e)))) (q (q (q (w 0x9c42287e516a2 0x2f5c48286f5070e 0x17ec3c0856d21ce 0x416a312c8f12146) (w 0x1bd601387810ada 0x19c45f74c0397ae 0x12b42a8842315e2 0x2d444f7856d16de)) (q (w 0x189460190e70dea 0x20da312c0270f02 0xc6a37acabd1456 0x1be431247818176) (w 0x300e6a688a88c4b 0x1896483862511e1 0x54c0b28c4f1145 0x162c2b689bb1fd6))) (q (q (w 0x189427d90e70a92 0x1bd447f458b91e2 0x235447883871202 0x15b45eb858b165e) (w 0x189427d858708ce 0x15444da8f888deb 0x19e433d84ad056e 0x28ac41b86db0d06)) (q (w 0x9c47f83870852 0x1bd42d488d51376 0x22da4dac8f10ada 0xebc12282951da2) (w 0x28ae01386131eb2 0x2222597c3af1bfd 0x24041508b2f1056 0x26ec47e83871456)))))) (q (q (q (w 0x118437a89b5004e 0x13ec2c3846708da 0xa8448046f58c4a 0x334c14a8f591057) (w 0xe1c0b281d3139e 0x15b447888a310ea 0x26ec27d858708ce 0x18942c586f50a7e)) (q (w 0x464506458b920e 0x25ea312cd5b0a4e 0x9c4a346f587da 0x26d61c2888c9113) (w 0x23544fc90e111e1 0x16142b68c73095a 0x15b487049cf8b06 0x12b446a89f911e2))) (q (w 0x2232312c5a90c4a 0x27bc47f874f8e9e 0x28ae4fc802716a2 0x93c0ad83851e05) (w 0x9c47f888d1d86 0x165f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(19,95),(27,4888595568657767060404891605606545),(38,6494024117452704669832),(53,1121528813870399654),(54,130302598029450),(68,71334740848004539675189385),(70,1080992565912535083),(89,8117414157133615882380),(105,64383048328715367900954771),(109,11585118260682304167978),(118,1441214006856777753),(128,118477903405421912725274630),(144,963870386419859607),(146,9335146994218279608473),(156,121509928083658),(181,27202970889757340920266758),(192,76171182131344440615600298),(195,7490215850328657715346),(196,8043492070650799120522),(197,981886983952629915),(198,9187577560622870315190),(211,121508719665298),(219,7018560508610361091499881717309471),(229,85764121813017),(230,86871888756769),(232,86871620321313),(237,10201727009),(247,911232676960712175905661231149),(248,222104838832168),(256,13208413748962376736809),(259,3800263490556664102922),(261,911200342474988358849300062256),(273,891425031574052344718489616454),(278,127008023109782),(324,8892389092256384262289),(338,11806492698165737947153),(345,16107577488),(346,119311441748175),(356,17531416866987303042629638),(379,134702188167317),(397,837771247530205330),(398,9187573055923731357912),(405,1842038771873669164),(409,1396182408629731369),(411,11806492700365566509081),(416,36269877760486248263516184),(426,136351858475160),(427,1441222253261094929),(432,7505387856700126030729720984199195),(436,11585037213481465954335),(440,9335174031210683580598),(459,37478951172067865624117276),(484,216059672625224),(517,124523196739434889154707464),(533,27506161805062804009533446),(558,124523344331401877609070604),(568,138554573168781),(574,134706416558269),(576,12322906976431257542726),(580,114363102478407),(587,113259362263121),(588,3099417838839076028432),(600,34759827421229969580310534),(607,941365585442832528),(628,921139219441970303187357696050),(643,118211393175753),(655,1058470170803519626),(681,12765561280206010277919),(692,990912328102002771),(709,76171292748756839694975035),(710,113812742299787),(712,886441239347285044675279118434),(713,12765628834750780792858),(714,12765709898993713274909),(715,38689869460746877604061239),(716,12618090908207934595091),(717,38687840102695747849551898),(747,1179727),(751,940931148534689195368192213052),(752,891425031574052344718489354278),(760,1085484072322023622),(763,614088687900872197106937569428),(772,130305953980587),(778,4722848419710847377458),(786,337600488032596289049064504862010584285343),(787,14905473674646081077292),(788,61147003124512628533347499552801423432),(795,1058458625931436205),(798,1121528812594897041),(800,76473745650166568704188588),(805,68723436568618),(807,1657386792527921232),(826,134704335896755),(831,7969961830324536705174),(839,36272091640008665385730100),(840,7627107077052457967525339045756980),(850,1139545409590984885),(851,9150688575525389566132),(854,9298276039463032750258),(856,911162559004888571988586995760),(873,986406526565662867),(888,1139531116543705242),(889,28992077918),(890,968386083560824967),(896,213856219643910),(897,1035945575932575878),(898,216055242899462),(899,218254266155014),(900,213308745809960),(901,34456525915544702910005266),(902,222652312666118),(903,224851335921670),(904,224853617901608),(905,1896072624640409638),(906,38689795660247137419395104),(907,3514655),(908,3547451),(909,995413729444282515),(913,792337845949288195908287332368),(916,3547417),(917,34456525915544701768908806),(919,3416349),(920,3383583),(923,1121530462063755417),(924,4722789838828884672534),(927,3318049),(928,216057524879400),(929,218256548134952),(930,220455571390504),(931,3187043),(932,3187015),(933,990912324880752787),(934,747746613329252432615513079848),(935,104577839262752164763263035),(936,3186987),(937,3252585),(940,11584825526706189508647),(941,1441220604194979857),(942,73148646198841742230749232),(943,3481903),(944,3547439),(945,34456378341592113233592338),(948,1697887849535553558),(949,297140370178357800864439533623),(950,8670893046035924484235),(953,3547447),(954,1040450824827379878),(955,3383611),(956,9187523502030756167737),(957,76171514199765411257778348),(960,102266997989527),(961,927827293534535741),(962,1441220604195176496),(966,128107534688406),(967,3547457),(968,3252597),(969,3099395317538511470598),(970,218258695880776),(971,3285347),(972,222656742391880),(973,224306009833544),(974,3318087),(976,3318109),(978,10551929453568162258970),(979,32039633624114613744893962),(980,181972664418344),(982,1090000867430719627),(983,1508769654561849426),(984,3481935),(985,3514703),(986,27506272503542194532073478),(987,3187027),(989,3383639),(990,3449175),(992,3514711),(995,3383643),(996,2842911),(997,3039579),(998,32342381650910976496230442),(999,3514715),(1001,1824024375511933004),(1002,100949254004974105169363023),(1003,986403780672577675),(1004,37783396497502685851615326),(1005,121509995208909),(1008,8523413693780588937350),(1010,3449191),(1011,31133455732197912253612054),(1012,2170475350252355925755882562535503),(1013,1094495120403939478),(1016,11806492700365767835677),(1019,1139531115805253786),(1020,32644945174211963858010150),(1022,86441664356061815668711446),(1029,9003105606939157643476),(1031,1302586),(1032,38690090848697360352673840),(1033,132505983885488),(1035,65289669010057027776749704),(1036,35063091961341453757923366),(1037,35063092006408789804146743),(1039,287236849347507371761057022026),(1041,76473708761179823231574216),(1045,1966129),(1047,3449209),(1048,1445686270402904102),(1049,4612194984015461744688),(1050,977399330801057999),(1052,4612231017210527318076),(1053,26296202859679909463449626),(1054,38687655585709916623675414),(1055,576512433376854048),(1056,3383667),(1057,4722929496601989464156),(1058,28186771550),(1059,28455207006),(1060,38689869442725882091987023),(1061,1414199006430904346),(1063,9335174031210683146397),(1068,108208048433055081740124230),(1078,837755302798901281),(1080,963870386016215063),(1089,777497073694674804765800972314),(1092,3383424),(1113,8486186851288941322263),(1136,8043744286519219970071),(1138,164378196393990),(1139,8634058074443668545626),(1140,16644964481),(1141,9335146996416699236506),(1142,1049465171377447046),(1143,133055739748507),(1167,1094495120471548102),(1168,14832836817),(1169,13893189833),(1170,126453501706271),(1171,1139531115805270173),(1172,2629919),(1173,127008023109834),(1174,136354877808745),(1175,563001633689305117),(1176,10551947470165694996502),(1177,129206509478033),(1178,3088705),(1179,38690090862208706440200224),(1180,132505178595344),(1181,102260688543771),(1182,1094503917638443206),(1183,128106997817542),(1184,119311441690777),(1185,1135039612953682121),(1186,13872496542763753201752),(1187,27717009502),(1188,3088695),(1189,4722911482202540408888),(1190,3099395317540793450536),(1191,3481959),(1192,38689869460746878073749542),(1193,4722911475605470642232),(1194,4464634545523806421080),(1195,1058466873409683663),(1196,968389932254576791),(1197,74962330121229603585056975),(1198,118211393175687),(1199,119311240405195),(1200,119311240388806),(1201,113813212455110),(1202,118211460325511),(1203,116562259992721),(1204,954876934080757899),(1205,3547423),(1206,1360143716006101034),(1207,37480722275684918531293224),(1208,175929444204576),(1209,28723642462),(1210,1080949679992578107),(1211,13208918209852317950050),(1212,954876934013632657),(1213,968386083359498375),(1214,1035947225669755014),(1215,120410416398475),(1216,968361341193699466),(1217,10604380193),(1218,1094477525801844870),(1219,1396182408629731366),(1220,316949224343168704206558650393),(1221,9298276039463032791218),(1222,1657391190910009385),(1223,118211527385238),(1224,98416425255046),(1225,8892366588004559020166),(1226,837771247731761298),(1227,139104596893867),(1228,1630427866859126826),(1229,1139543212648366288),(1230,963870386017198219),(1231,4612194984016132948048),(1232,191870416814152),(1233,1121523864993988761),(1234,1139547611231568050),(1235,1139543212648317130),(1236,1121530463808848073),(1237,55314591967526261657600136),(1238,3449143),(1239,3121473),(1240,1135037413930442924),(1241,120407060603014),(1242,10469482555),(1243,3416379),(1244,2580767),(1245,2064513),(1246,707150362641645626),(1247,102814874558598),(1248,1040449725382910154),(1249,1139531116141191322),(1250,13651113095330943262770),(1251,1396217593001721878),(1252,4464634531777025081376),(1253,2629943),(1254,986403230916870298),(1255,42041865983705432100931534747388723357),(1256,1292563883072208918),(1257,2810143),(1258,3088727),(1259,76171514199766513923932342),(1260,7896026205551691227270),(1261,139103053766856),(1262,3416445),(1263,16643465271),(1264,16644489273),(1265,213310893555784),(1266,1139547611231617208),(1267,1094498968695120058),(1268,1040455773166624934),(1269,1139547611231699122),(1270,1094504467595583658),(1271,3416411),(1272,127008023118031),(1273,118211460325577),(1274,1139543210634641553),(1275,1139547611231748312),(1276,2031745),(1277,65289927187888124550340744),(1278,990912328639307915),(1279,8486484121853924925523),(1280,138548934582331),(1281,1035930179346415677),(1282,13208413754460270542886),(1283,8892267485169968095368),(1284,8633787858466026315806),(1285,128650578813027),(1286,8966135548799832473746),(1287,119857236664347),(1288,9334975834338937225364),(1289,972895731307430035),(1290,118211795427475),(1291,132505111175335),(1292,9150670557827942449320),(1293,132505715417264),(1294,3481969),(1295,11585118260681968443421),(1296,138553096110173),(1297,72846304000435343800713352),(1298,8892371093803075444872),(1299,129206173802669),(1300,1135039063399211180),(1301,74962034594945630414168123),(1302,127007553347719),(1303,8634058125027915120778),(1304,75264524642109967430238414),(1305,120410080493651),(1306,3449203),(1307,136351858475181),(1308,101716705247376),(1309,126456253825191),(1310,1035947773277192231),(1311,9187573055923462799541),(1312,1855553419247812640),(1313,1121528814205796553),(1314,17833685210871661313736710),(1315,1918659564040838266886),(1316,3947837442596651810822),(1317,9298275992726473170974),(1318,3416435),(1319,34760454700612563551961138),(1320,1117021357562339383),(1321,114363102060679),(1322,120407194820742),(1323,1053962173465280650),(1324,1396172513092231218),(1325,136349642858551),(1326,1117021362931564587),(1327,990912328639144095),(1328,132505379938511),(1329,132505044328583),(1330,1612345298024710199),(1331,1715904447336759322),(1332,120410416431258),(1333,129206509420683),(1334,129207784136843),(1335,129207314800838),(1336,1089992620221554834),(1337,11806492734450561318944),(1338,1139543212648317098),(1339,114852675792886373519163437),(1340,111834973357709642949214290),(1341,102262299353139),(1342,626464155521392693811075285024),(1343,1139544862318485724),(1344,1040449725651321031),(1345,1139531116342493384),(1346,986406529451647123),(1347,1117027414004408500),(1348,8486470663288824971398),(1349,1017933926738837618),(1350,1179679),(1351,1294480),(1352,139102986403957),(1353,1094495670428459155),(1354,3481963),(1355,2974011),(1356,139104060407989),(1357,11585073225236054728730),(1358,13355929156955451023419),(1359,8523413693780991590534),(1360,3984978645767349035034),(1361,139104597278829),(1362,3416427),(1363,38689094629935189986861087),(1364,1103514963975757970),(1365,132505044328646),(1366,129207784546474),(1367,35063092006408789468790858),(1368,8523328107792261324935),(1369,1085497268072218825),(1370,1139543212648366256),(1371,1058466323049865370),(1372,73450582456316567458594962),(1373,16107307057),(1374,14020088508102268911676),(1375,136905573990505),(1376,15435489319),(1377,1094495120404332698),(1378,13577366650333239574576),(1379,968390482010407111),(1380,316949224343213723158590046230),(1381,747734221765796387574675292166),(1382,121510599164104),(1383,8154447284910453022918),(1384,1085485721589465289),(1385,1666447868322136114),(1386,9150670557827942711496),(1387,139102785249468),(1388,968389382498336903),(1389,9335151499467107565724),(1390,13825720464),(1391,986402131471908998),(1392,119311240364231),(1393,3837386676579871416342),(1394,9298280542513307254996),(1395,114363102093451),(1396,1053944579600334891),(1397,136904768684149),(1398,136903694032953),(1399,63775559774543507226058783),(1400,9187577558973267247304),(1401,1121515066820534441),(1402,14564319433),(1403,1135043461982617789),(1404,136355885326525),(1405,8539496120686536751460354921783334),(1406,139104060407869),(1407,139104060383445),(1408,990912329109119178),(1409,14027448369),(1410,1094495120471548054),(1411,1139539913039519931),(1412,133605831188693),(1413,1094498968963555482),(1414,1058466322915647686),(1415,136905573990569),(1416,118211594494102),(1417,1040455772025569414),(1418,100065222246431),(1419,120410617782426),(1420,10551929440923711389721),(1421,104576031414278396255133725),(1422,4612231017210527285304),(1423,4722789871818260496410),(1424,4722848418613416312911),(1425,127007620407462),(1426,1099011915513651410),(1427,8634067138824709456076),(1428,130304812941480),(1429,1139547611298758872),(1430,1441220603993653277),(1431,70730204155699235404865595),(1432,73752592532275843088703636),(1433,13356005721448725102666),(1434,129204025663563),(1435,1121515067826962569),(1436,1121528813870252208),(1437,96722957962777731638190112),(1438,1094503917571063974),(1439,1040449725517127830),(1440,13960339531),(1441,32039965665507386935296006),(1442,1139539913509396685),(1443,1139539913509298381),(1444,133604756594739),(1445,13208332681419566997559),(1446,1085494518957400233),(1447,38689094625413994817773590),(1448,27918336094),(1449,15200693646216236204092),(1450,972895731106373811),(1451,316950432973831391612175253536),(1452,9187577559523492823249),(1453,6863008549520195027115),(1454,4722789854223926706202),(1455,4722789853673566847002),(1456,1094503917638443174),(1457,1058459725509836934),(1458,4722789852024635015190),(1459,38690090763120168722120729),(1460,118761685926023),(1461,113812741693515),(1462,1950088878576943126),(1463,8486475169637500305608),(1464,1121528812863414441),(1465,120410483581133),(1466,13208413754460270772294),(1467,1121523315976634537),(1468,9187577560622870356153),(1469,1121523315976364201),(1470,1121529913046130869),(1471,73450914556265487358607560),(1472,8560329705974331457736),(1473,1040455772629557383),(1474,1121530463808970968),(1475,129206576603275),(1476,13892198475),(1477,1139547611231781084),(1478,129206576603341),(1479,1612345298024710151),(1480,1121529911972389045),(1481,75263639121825537983979703),(1482,1612413468148555846),(1483,12765561280205473407007),(1484,74961333870937287085834423),(1485,9298276039463033012434),(1486,1294415),(1487,132506923425997),(1488,1085496717041328328),(1489,1121530461929537689),(1490,15436529703),(1491,11437373169657520209951),(1492,12617969311018801094687),(1493,73752592536779443454320793),(1494,1139544312226996437),(1495,8707921672962785788108),(1496,132506990280809),(1497,86441553801710807428620317),(1498,1040450275608510671),(1499,1121528814205984976),(1500,10470006845),(1501,1966209),(1502,133605831123122),(1503,9298244509318241714380),(1504,9335151511563212128460),(1505,224858516987944),(1506,9187573055923462799573),(1507,8966158070098450620623),(1508,544987235649716256),(1509,7600896314770914394139),(1510,119861331779735),(1511,264947581558443100428623634458),(1512,4206335084793312657414),(1513,72846488431799447536992288),(1514,186368428949510),(1516,68626344792006845190309010120823250970),(1517,299615945996093090830559313938),(1518,1085496717980688557),(1519,936836693155217457),(1520,76473450461721297466007696),(1521,576512433376919584),(1522,1085497818096238760),(1523,8486466158589753491595),(1524,4746653365567026173940073724739787),(1525,579425459663930110651060027592),(1526,995415378779332754),(1527,9298240006267967611082),(1528,76171292834334579537576138),(1529,9298240006267967471818),(1530,711654509138894875),(1531,76473450479738995181469900),(1532,33853944816845430664527916),(1533,33853797224871843798024232),(1534,284758853980834210783664201807),(1535,990912328102273183),(1536,129207314800711),(1537,8855491084563197567006),(1538,76473745650166570851860680),(1539,9335174027361318961352),(1540,76171182131347190535807180),(1541,118761685434451),(1542,139104597278893),(1543,103367400792108542938767439),(1544,1139543212648267957),(1545,9335169527061367455956),(1546,544757697290793403921059741836),(1547,128457260727661745998151750),(1548,1062978719844114637),(1549,132506990739537),(1550,7627077366491404415415201427030088),(1551,972895731106177177),(1552,139103053611165),(1553,76473450484245341574242449),(1554,87971601760283),(1555,1666456664415027250),(1556,13577366650333038239821),(1557,37480832969660159670714408),(1558,9335169527061367455961),(1559,8929206035155875692742),(1560,8929264583050610270409),(1561,33853944816841031007174696),(1562,1085494518957662409),(1563,1666456664482406450),(1564,972895731106193567),(1565,9187573052624927908041),(1566,972895730301067417),(1567,1040450275608436886),(1568,8707921672962785788105),(1569,8966203116541158547657),(1570,132506990485703),(1571,132506990485680),(1572,968386083359547545),(1573,76171477315286115515269330),(1574,968361891486449817),(1576,1094504467595583690),(1577,7627107077052457967525339046019156),(1578,1139544311555875029),(1579,1139544311555596466),(1580,1139544311555612853),(1581,76473450488742895968469198),(1582,12322848430735546228806),(1583,9335137998015349203089),(1584,1058466873409265803),(1585,1058466873409249419),(1586,1085497268139172013),(1587,127558852591715),(1588,1085496717980950733),(1589,968389381894381703),(1590,7674768884197953249416),(1591,1630361895557636173),(1592,36271648864101102147436584),(1594,103916332474506),(1595,8966104026352293486731),(1596,70124486732194071539032209),(1597,127008761258150),(1598,1139540462862295195),(1599,1139539913509134509),(1600,73450951463264434129682638),(1601,1040450275608019079),(1602,9335137998014275797193),(1603,1139543212648243401),(1604,1139544311555645621),(1605,5132051339918259620950751416254652),(1606,1855553418979311648),(1607,63475173277808086433841299),(1608,8929215044004330766538),(1610,4612109406824099479583),(1611,1845914700889494800027447644577810),(1612,1441220608355901472),(1613,1135044011537080521),(1614,76171182131347189529133243),(1615,12618090910408166268998),(1616,9298244509318174605513),(1617,118761684885527),(1618,1666466566462398514),(1619,9335169527061703000269),(1620,599233709292125307270466224332),(1621,534854176828936409132123234440),(1622,121510733349021),(1623,1040450275608092807),(1624,7674696811761380884625),(1625,1044962122311057576),(1626,1139544862318362829),(1627,1085496718383489169),(1628,1657391190910009447),(1629,1085496717980852429),(1630,1121528814004502732),(1631,136903762043084),(1632,8670987640872774353051),(1633,1121523315976560841),(1634,8560329705974532849870),(1635,136903761952921),(1636,9298280542513307295960),(1637,76171514204273961841959128),(1638,9298280542513911234761),(1639,11806492736649853075488),(1640,1094495670428213395),(1641,1441220604195110944),(1642,1121528813870399704),(1643,1139547610493149365),(1644,1139544860908806325),(1645,1139547609687875765),(1646,1441218404903288849),(1647,4722888963654916227154),(1648,1612416766616059942),(1649,108208048433055081739894822),(1650,1121529912375042229),(1651,224308023312483),(1652,1139540462862180509),(1653,1139539913106366621),(1654,1139547610493419733),(1655,1121523865061040297),(1656,9335174030111171870889),(1657,65288746528717261354746001),(1658,97318256050320),(1659,623997044361407791259945992392),(1660,936828446482432033),(1661,1094498968963309715),(1662,9335174031210750632136),(1663,8892393620597372199057),(1664,73450730012249808406995078),(1665,166033839439910),(1666,12416606363),(1667,130306826453197),(1668,9335174031209609765079),(1669,6494033124652764766344),(1670,119860593033306),(1671,1121529911972421813),(1672,1139544862318100653),(1673,76473745663681218024734920),(1674,76473745663681217957617864),(1675,113804889907271),(1676,1040450825364340943),(1677,129207314809039),(1678,1139547611231781052),(1679,1044962122311327951),(1680,1058466323519676623),(1681,114363102445643),(1682,8486321992267675230262),(1683,8929215044004330725581),(1684,1058462474557808840),(1685,164380478373928),(1686,1121515068766748853),(1687,9335174029561080512725),(1688,13893156939),(1689,921139219441970303187357958226),(1690,1103511116020621519),(1691,986399382491603098),(1692,9187568539678377894089),(1693,9335169526511544508630),(1694,14020088512500852293692),(1695,995415378108162204),(1696,224857711607857),(1697,34456489031063754745643026),(1698,128107064975561),(1699,1121515618656968902),(1700,121510599155912),(1701,1121529913046376658),(1703,1094495119531794579),(1704,9298244509318241714379),(1705,9187564043225576104141),(1706,130306088231117),(1707,1058460275534569670),(1708,76171514199766512648708300),(1710,1121529913046425813),(1711,1139543212648243404),(1712,1121528812326559913),(1713,119311240388812),(1714,136354006221005),(1715,86441553801713007995387935),(1716,132505581248713),(1717,851282596369686674),(1718,65289927304997658451706002),(1719,132505044304017),(1720,121510196502728),(1721,132505849684173),(1722,76171255918323485374070989),(1723,130304208887976),(1724,990912328840241299),(1725,1044962121035997319),(1726,1089990971155439762),(1727,8929264587998345420939),(1728,1044962120431968425),(1729,1040449725315375251),(1730,9150666051479267909830),(1731,1121523315305160857),(1732,1414162721406165018),(1733,130306356682952),(1734,1121530463137489065),(1735,626472622208523650349258932396),(1736,114363102470279),(1737,12618090910408166268950),(1738,720663362091008147),(1739,13208386729564038815782),(1740,1562782060006162458),(1741,9335174027911947329752),(1742,1139547609419415733),(1743,1139544860976062652),(1744,1121523865128444088),(1745,9335174031760506552529),(1746,76473745654662473696542925),(1747,1139544312226742453),(1748,4722789854223926640666),(1749,8892375600151817486536),(1750,995412079841763528),(1751,1400676665629884486),(1752,70730278001255868154872008),(1753,205060126621702),(1754,76171514217785310546690228),(1755,111611974123661),(1756,104575551798932480008347677),(1757,113648177448561211406712936),(1758,116008611299462),(1759,116009685147786),(1760,972895730904776839),(1761,32038674276311596202786826),(1762,136351656902713),(1763,1094503917571096746),(1764,70730204169238078947467402),(1765,119311173279942),(1766,720663362091008139),(1767,118211392749703),(1768,113261911916575),(1769,129207314800794),(1770,26038665265),(1771,1824007878944710662),(1772,13429788193594314203180),(1773,27112407089),(1774,119310904795334),(1775,133605831155925),(1776,1094503917571219669),(1777,981904030141407378),(1778,129206643695786),(1779,3911061066183835009030),(1780,120960977551507),(1781,8634058125577939419274),(1782,1139544860908757149),(1783,1139540462124204220),(1784,7674741838960152158348),(1785,128107668996300),(1786,73450914551754191149842636),(1787,1121529913046163637),(1788,1139543210836074669),(1789,1040448076048335047),(1790,76473081472792229632860314),(1791,119311441510457),(1792,990912328102027403),(1793,15703957547),(1794,139102785282157),(1795,85222285721734),(1796,117112015798416),(1797,968388282987135111),(1798,1139531116342476954),(1799,118209782145162),(1800,65288783381671362860073107),(1801,1085481323207401670),(1802,1630433364417462314),(1803,35063091988392191936053318),(1804,1121523865061097589),(1805,1302582),(1806,936862532349608070),(1807,1085497268139139241),(1808,1878064824006098994),(1809,972895730300936330),(1810,576512432571498534),(1811,968391031765778567),(1812,534855084593230290777869066390),(1813,133605830893749),(1814,968387729405657226),(1815,11437499272096421175334),(1816,13577348635934797389872),(1817,13208337187767973437495),(1818,1085494518957547689),(1819,1085466478122467473),(1820,132503232192657),(1821,65289410570967669760229521),(1822,1121528814205984944),(1823,1139547610761617589),(1824,1139544862318485692),(1825,8633778846318163615771),(1826,132505379938449),(1827,990912328639144093),(1828,4908912642396202648349303235002568),(1829,9187460452737296728210),(1830,1630362445917470779),(1831,1094503917571219657),(1832,74962256293718161576345773),(1833,9187577560622870315189),(1834,1121524415823773900),(1835,8043694749126906568850),(1836,9335151509361906786461),(1837,9150548930945954291766),(1838,1117024664621293736),(1839,136349643120727),(1840,136353804386393),(1841,8597218685024632193230),(1843,129665079103057033033113629),(1844,8006823787224095662220),(1845,995414828620832968),(1846,918845935957803149),(1847,7969822190145161461783),(1848,65288783476248604570755208),(1849,119311374590104),(1850,1121528814205788361),(1851,981899631557959818),(1852,599232500292500697545736077446),(1853,8486466158037581258886),(1854,9150666051479267508390),(1855,9298276032309361516649),(1856,8892267487368991449233),(1857,1062978719843827884),(1858,1121523863249158325),(1859,129207314800841),(1860,9298240006267967209642),(1861,9150639029324163661929),(1862,9335151500564874297500),(1863,1058472370632253579),(1864,12618662937388286410774),(1865,13355924648408021327914),(1866,128103306305670),(1867,9335169527061702738093),(1868,8154447287659701821638),(1869,1135041812513841332),(1870,113643749955257346237980728),(1871,1099011914909573335),(1872,1094495120471548039),(1873,990912328102273181),(1874,1058466323049701515),(1875,9335169527061367193780),(1876,995413729243398294),(1877,1139547609755197624),(1878,136903225057464),(1879,120410617364555),(1881,8486430102296889712670),(1882,11437499272096421175318),(1883,136901614297260),(1884,1035941176207327271),(1885,981870484633411611),(1886,9187564043226314096808),(1887,1139547611365474472),(1888,1139547611231748280),(1889,119860592730187),(1890,9335174027362258354361),(1891,1139543212782157992),(1892,6862891406993494630427),(1893,128653464830058),(1894,1630414672786972714),(1895,1053929183887450155),(1897,1117019163639873575),(1898,136350046027793),(1899,1085495067438088337),(1900,1094502817254269082),(1901,1094495120404390089),(1902,11437373169657520111647),(1903,7969961829223145488518),(1904,1687583),(1905,1687696),(1906,1687710),(1907,1441222257086529568),(1908,11437247068317056942099),(1909,1819518574713471015),(1910,968358042658816138),(1911,118207768879242),(1912,9187311814154826997899),(1913,16443154561),(1914,5111707026057354508643886771110033),(1915,15828396406213748391958),(1916,131953811923116),(1917,8855373998671816433804),(1918,1121498024121827481),(1919,136901614207129),(1920,972895731106341011),(1921,232760536037143348928926007322),(1922,1067467472507240593),(1923,6936696433977169379421),(1924,129207314800721),(1925,91284894117785883143143462),(1926,62476312257366017395477460530892275761),(1927,139100906021032),(1928,8634004038394227417114),(1929,7674606734820158611592),(1930,76473598089726430331855014),(1931,1067482319538487503),(1932,1914089222441812010),(1933,1058466873409659027),(1934,1085484072322039943),(1935,8560329705972183736487),(1936,1040450275608486038),(1937,1085487920612253835),(1938,1751932692720738310),(1939,9150670554528803823816),(1940,1121530463808970936),(1941,1067482318263410859),(1942,94016633266226),(1943,1085497266797142217),(1944,1139539912234213546),(1945,1085496716705767594),(1946,1085496717511073962),(1947,8966135553199758000274),(1948,1067482319001608397),(1949,3539072),(1950,70372771102752),(1951,1751930493697449994),(1952,9335137998015349260457),(1953,529893348768813499840763961478),(1954,9335137990317962666160),(1955,113812943544455),(1956,3408000),(1957,576493741612089370),(1958,139102986346675),(1959,66498926925102680015872140),(1960,1139547611231649980),(1961,15237528551830545948698),(1962,13872496542763753201720),(1963,1630427866926506043),(1964,1085489020795486384),(1965,11437229051169768464411),(1966,17833574498879822037737478),(1967,265742618007527463),(1968,1139543212782420168),(1969,9335174032310597722319),(1970,61479310120983581885907971940762877992),(1971,9335174031210683621558),(1972,13355951674954057474093),(1973,1085497268072161446),(1974,8195009592078595304595239553302568),(1975,1139544860841803964),(1976,27179343890),(1977,1360119526280503334),(1978,950361788171845811),(1979,8597223194671103729866),(1980,1139544311153205436),(1981,1139543212648169648),(1982,7896026205551489114135),(1983,234211372563685394),(1984,8670987648569691422859),(1985,1058470171944542394),(1986,129206173704365),(1987,563012082136997920),(1988,1414189110893436978),(1989,6368958884011645846577117779017768),(1990,68723436552224),(1991,139104060121269),(1992,111829881547431942942285874),(1993,1139544861981777981),(1994,824242854582894726),(1995,9335174031207529119901),(1996,9335147005214604058805),(1997,1085497268072161425),(1998,13429788193594314154028),(1999,1085494517279621265),(2000,62128715694112),(2001,1044962121707233446),(2002,8276139231400080858972935762116627),(2003,1121523314298642585),(2004,38689869460746878073782314),(2005,7261399777570449922909246547361830),(2006,28590590910482),(2007,13356379571894910541866),(2008,65288746582760457151651976),(2009,65289705903524282327285908),(2010,1116992773615460380),(2011,1085497266528452713),(2012,1085494517682217105),(2013,1747427995192492072),(2014,626472924366146531820909822121),(2015,1121528813870096557),(2016,131951999713392),(2017,222657211785243),(2018,136353267253279),(2019,9187577548526832779416),(2020,1121528812259319953),(2021,113261912768566),(2022,72846304000435343800713398),(2023,1121530462130839705),(2024,1139547609419391129),(2025,819734302857355287),(2026,76473745663672971553325268),(2027,8707921672962383143112),(2028,14462706763836066160646),(2029,76171182140359338062487722),(2030,1085496717645291693),(2031,1116992772810154000),(2032,96723215973965199523151904),(2033,131955221053552),(2034,200662080110598),(2035,9187523502580042137744),(2036,73446966471072129072193565),(2038,1085497268139008167),(2039,72846488436349784127045776),(2040,74960116142588953004081182),(2041,1121528813870317752),(2042,225330477396380492665574211590),(2043,11843201539279130247199),(2044,1121498023584923801),(2045,7674768860558251925640),(2046,12027736552154121953286),(2047,76472675437228434505547921),(2048,981886983952621703),(2049,8892262983769364078737),(2050,8707655931444491026493),(2051,6863008500583537827867),(2052,7674750846159474008204),(2053,66498483964537087903039633),(2054,1139547609419653304),(2055,321263112565330333312722423503567937839244),(2056,66196547657538609962229900),(2057,55617266144289887205113992),(2058,76472675473257231524511897),(2059,1085494517749383337),(2060,131957099831405),(2061,297140974715045566830726447156),(2062,544997683627483168),(2063,1085481323140030609),(2064,7674566196924947456136),(2065,38689869402176441069002778),(2066,1121529912375025817),(2067,1117005969499996217),(2068,1121530463137374361),(2069,1139514621117661341),(2070,139100905865373),(2071,75263491412736369298186390),(2072,1139540462795194525),(2073,111829881506892948957519927),(2074,5111711970866114490478215791067284),(2075,9003105606937009922230),(2076,1824007880823758854),(2077,9335110971468507898056),(2078,1139514622124392616),(2079,98967926169768),(2080,128105185681579),(2081,13208386729564038815799),(2082,126454441230415),(2083,74962256293718160368271494),(2084,8855473044873370263623),(2085,1094503917571096749),(2086,465519862336850895076083253388),(2087,126457662455839),(2088,626472924476808980763803721880),(2089,9335137998015013798060),(2090,8154384211972057038987),(2091,9298140900131283918875),(2092,1094495670428688586),(2094,708167595791243879977809338390),(2095,1117012018358452376),(2096,8117553796212875042955),(2097,1135035761441079339),(2098,1058470170803527819),(2099,9150553451042148909206),(2100,38690090848697360352739384),(2101,1819516375354712104),(2102,126457193234599),(2103,4206100871776380903442),(2104,708167594684214036332414230550),(2105,38690238436166247341867100),(2106,8486484144393913065499),(2107,8486466158036507517062),(2108,8966104026349407748235),(2109,53198934889711963091337350),(2110,15052930516600733884422),(2111,1094496219781808306),(2112,114363102224523),(2113,986399382491603083),(2114,932356187030601873),(2115,76472638732920062094139546),(2116,55616380669045303061651592),(2117,626446022704158281875865084041),(2118,1139544310817661106),(2119,56825306493165181198278796),(2120,1139531116342124698),(2121,92487031332919954129707026),(2122,576512433108287505),(2123,76473708761179823500034248),(2124,76473708765689471985008826),(2125,1035945575932018763),(2126,9335137998015013822650),(2127,132505379922118),(2128,569517102945257196904988704902),(2130,282266651374322594358569009170),(2131,851282596570955932),(2132,133605830647955),(2133,1085496716705276043),(2135,132505043869767),(2136,284757341052438048398643445770),(2137,8966104026351018393747),(2138,8929282597998271348871),(2139,136353267449976),(2140,72846488553444473883279498),(2141,8929206034605582499975),(2142,1094498968694874259),(2143,8634067138824709456011),(2144,65289853522512868277403784),(2145,7453326872378002735243),(2147,1049465170840576134),(2148,1657395039200706664),(2149,8117553796213143863435),(2150,9298240006267967611085),(2151,11437526324480443850790),(2152,8634058125577939419271),(2153,73450766923757856256327884),(2154,8634058125027982229642),(2156,534854175943384603354314457224),(2157,856730678146176996341057290266),(2159,136351656050720),(2161,34456378341592113233592343),(2162,38689094629935189986861085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b44788a2b11a9 0xd64312858b139e 0x22340e788a28c4b 0x3b0c5cb88a2939f) (w 0x2ec3404a2b91fe 0x28aa5ebc527141a 0x15b4515cb5113de 0x23c4013862513f2)) (q (w 0x28ae0138a2a8c4b 0x274601389d1037d 0x313e06781070291 0x31541e883af0fc1) (w 0x32042d38caf08da 0x28c1988bda8fc3 0x65c6dc83bf05d6 0x1cbc4f7878f04d2))) (q (q (w 0x1bcc5ae8da9107e 0x22340ad838516a2 0x9c332856d120a 0x18b462340a393f2) (w 0x24044968f0c85d7 0xf0c1c0829505d6 0x20fe48286cf077e 0x20b441f83af13c1)) (q (w 0x1f8437989470f1e 0xf444fc86250cca 0x9c2c585850b06 0x38460585528de7) (w 0x5945a8873913de 0x28c4fc86f31146 0x1622051c0270ada 0x32042d3846d18aa)))) (q (q (q (w 0x1b7c5778b248de7 0x9c2c5856d1902 0x28e05188f0907f 0x2232577c3cb1a7d) (w 0x12b4592c02721ca 0x1bcc577856d16de 0x228a5edc6250b16 0x1f862c587e1107e)) (q (w 0xef4451811913c1 0xa54294837f0aa6 0xbac6228c8b095a 0x281241fc62d190a) (w 0xa84102881108f6 0x21143f283af116e 0x2e545eb447b804e 0x149c291811107a6))) (q (q (w 0x154c0e984ad10ea 0x2404496847b1146 0x1e1c3e787e5107e 0x23f44a38973108a) (w 0x23544828c210fc2 0xd642b68bdb0b0a 0x9c05186250b16 0xef2051c9f911e2)) (q (w 0x2cbc478447b8542 0xc6a3f0c56d0c4b 0x16a4731867b09aa 0x1f8461085e90f1a) (w 0x1a5436189e506b2 0x2de218dc58b0146 0x289c1d3483f8d2a 0x2bbc56d8d7105f6))))) (q (q (q (q (w 0x13d44f2869506b2 0x1bfc24b8714928f 0x16c55d81db1202 0xe8c17e816f0352) (w 0x45c0e183510016 0x13541938c490232 0x228c37f8aa6892f 0x125c01388f11202)) (q (w 0x30842f684110f1a 0x398c25689470b0a 0x27942b6831b107e 0x1a5436185cd161e) (w 0x2b52051c58b0146 0x1bcc793431b9bde 0x13ec2c487e115de 0x266224bc58b0146))) (q (q (w 0x12b43418679049e 0x2d44590894b154a 0x9c47f8ec311aa 0x24144a08875067e) (w 0x1614051852d0ada 0x23c42c5849713f2 0x162c24b85851abe 0x1d3c46a44978146)) (q (w 0x15b45a889ef11fe 0x1c5624b88e9004e 0x12b44aa8b4916b9 0x2c9447e815b070a) (w 0x23a4482888d1202 0x15b438a86f3004e 0x28c2c584970a5a 0x2d9445b471591e2)))) (q (q (q (w 0x19f40708119056e 0x252c25686831d52 0x23542b68a2b1642 0x21d419f802711fe) (w 0x41a447e474f920a 0x21d419f874f1c9e 0x24144808c211282 0x125c47480a30a5a)) (q (w 0x9c2c587150b0a 0x37141e1449791e2 0x3b0c0ad8bce8e2b 0x1d3e01388ff111a) (w 0x1d3a41fc15b17b1 0x13ec56d837f0ada 0x28c24b858b0d2a 0x14ec2c58c2111e2))) (q (q (w 0x1dfa3a7c0a3092e 0xbd41b3867d1cce 0x184c51381f9048a 0xdfc34a899b0bde) (w 0x102a3bfc02702b6 0x1e6c24a83d70ba2 0xf041df8d41025a 0x32c3bf89011776)) (q (w 0x1e1c39681970192 0x23f40ad81d717b2 0x14b446a8875111a 0x9c1bf853f0d2a) (w 0x32e013883e8193 0x11b423080c911e1 0x162456d844f08ce 0x1a5427d856d0de6)))))) (q (q (q (q (q (w 0x1d3c05184970b16 0x28c24b853b1842 0x9c5f140a38b16 0x65e3c188de825b) (w 0x214a205c9af1dcd 0x35b224bc85f040a 0x13d483f458b9e02 0x1cb605188c68de7)) (q (w 0x1d3e02d806504c5 0x1cb639683ad1dc9 0x241a3bfc26306f9 0x8c42e44783a032) (w 0x102e2058abc907f 0x2bea4a3c3ad1739 0x13ec5b749998662 0x22cc45249af89ea))) (q (q (w 0x81445e48b3840a 0xadc3404a2b9216 0x2bee0138bc8954f 0x9c482901d1201) (w 0x2c7e0138b1e964b 0x196a18dc62d0635 0x26bc7244b2f8bde 0x6fa5a4c72d16de)) (q (w 0x9c28941bf804e 0x155601385548a27 0x145a2a8c0270aa1 0x9c28c4517804e) (w 0x145601385148a33 0x24ba2abc0270aad 0x9c58e492f804e 0x1ff601387fc963b)))) (q (q (q (w 0x2d9a5a8c02716c9 0x9c4a54b5d804e 0x1f6601387d89297 0x25ca422c0271089) (w 0x9c4234973804e 0x207e013881e908f 0x2d7a4c4c0271311 0x9c39c4b5f804e)) (q (w 0x2d960138c5c8e73 0x267a5b3c0271b71 0x9c4a8499f804e 0x2de60138cde92a3) (w 0x210a4aac02712a9 0x9c41c4843804e 0x2e560138f029073 0x20ca30ac0270c29))) (q (q (w 0x9c7c34833804e 0x2f3e0138fa89793 0x36a25ecc0271c49 0x9c64a4bdb804e) (w 0x302e013901c97c7 0x408a624c0271f41 0x9c8344c5d804e 0x3206013907298e7)) (q (w 0x4172645c02720e1 0x9c4a94c93804e 0x3256013909492a7 0x2d3a408c0271021) (w 0x9c53e4b4f804e 0x178c31d8db4804f 0x1b9253ece3d1e52 0x1f0428b4cdf96b2))))) (q (q (q (q (w 0x21c47be88989a7f 0x350618c899490e3 0x344a6a6cd510915 0x197a4d4c6951352) (w 0x1462689c6311f0a 0x246b649d393a6 0x123424583fd089a 0x6fc4988ec89ab7)) (q (w 0x36a621989c09adb 0x2e147f982ff1d35 0x36e602d81aa9b6b 0x284a17fc2ff06a1) (w 0x46c6e04a13822a 0xc941d586749b83 0x1e342fa46758d8e 0x14004811e9c4b))) (q (q (w 0x399e11082929ccb 0x31e2758c4d3167d 0x31e610785e7068e 0x2ce2764c69f1709) (w 0x38f2768cbb70502 0x8ac6384f018c62 0x1d36733874c98e3 0x1b2c33a82351c49)) (q (w 0x27c0df4f038a4e 0x3c0a04fc0e30262 0x4022781c53f0696 0x3c362c18c211c8a) (w 0x3c9e0d5892102a1 0x3df60a489210135 0x6ca0cfc19f0125 0x20dc2ef408b8116)))) (q (q (q (w 0xe1c79d88890f1e 0x50c0494f878df2 0x27747a44fa18366 0x6ac0a1809a9f53) (w 0x5bc0d54feb80ce 0x7d42fc501980b6 0x408e1278b5ea03b 0xf42013c6fd004d)) (q (w 0x171466182311b42 0x103c2434da18bd6 0x10542078b0ca0b7 0x19bc3e58556a0bb) (w 0x41a621185568f97 0x155a838c4b7163d 0x3e3c3635073896e 0x9f4141809aa0ff))) (q (q (w 0x428e2cf8912a12b 0x1fa23e4c7c90aad 0x3f9431547e98b3e 0x42b623084489fcb) (w 0x122c04a804f00d9 0x53405b80de80db 0x7b60f68c1f0216 0x44c50880b70a4d)) (q (w 0x249a508c16d03f2 0x137c61c50c58866 0x26ec0f68a11218a 0x2c06789fa83db) (w 0x7ac0348473086e 0x25943ed81ed03d2 0x3872034cef303f2 0x7ae2c281af0166))))))) (q (q (q (q (q (q (w 0xeb445b832f0eb9 0x32ac5478875075e 0x37e413f8a7503d6 0xe40fc827700d2) (w 0x16ac779896507a2 0x29842f685ef0cae 0x27943658ff30d8e 0x7e2034c2951376)) (q (w 0x7ae31d86c31de6 0x7b64dd8e750bda 0x7e21ddc9b50775 0xf4431c875d9f1e) (w 0x1a44dd823703da 0x1f6c37749b593f2 0x196c35e89b51bf2 0x8dc0f683d10c72))) (q (q (w 0x27e40348a611376 0x197c2f68f6080d3 0x27e453080690cc2 0x289a034cbbb1376) (w 0x7e42918df90906 0x29fc7c784f50dce 0x1a7c3638b0f0c5a 0x120e5dd89f91376)) (q (w 0xc7c1a88c1f0761 0x7e41cf84f50a4e 0x1a7c58786c705f6 0x18ec37289bb13f2) (w 0x1b1c58782fb03f2 0x1a45dd89f90d3e 0x1dac45b46bd9376 0x1dae47e88ff1206)))) (q (q (q (w 0x27e434f84f50dd1 0x36bc75a49b59376 0x23fc48188b70b3e 0x3f446ad49fb91fa) (w 0x19541d689db03f2 0x231c37386e91a22 0x173458789bb13f6 0x38436383270d86)) (q (w 0x148c5b483d3063e 0x315435e89b50a4e 0x3b2436384830b52 0xf3c5dd89f90d3e) (w 0x1a64dd8069079a 0x32fc4dd87db1969 0x14dc530865b0d76 0xf4c4b0431f9776))) (q (q (w 0x18e418f80688907 0x1a45dd89bb197e 0x38fc81e86e680d3 0x1a44fc431f9376) (w 0x19646768a6080d3 0x9dc84082628d7b 0xacc35e89ba936b 0x2d9a159c9f9136a)) (q (w 0x12dc1c2815b1b32 0x265a35ec903111a 0x39ea4dac9bb0d3e 0xc7a132c265000a) (w 0x2d644fdc65d0bde 0x1a7c03489b504ca 0x26ec1598a611d92 0x37aa132c9f91776))))) (q (q (q (q (w 0x2eec32f90810c72 0x9964dd82b304ca 0x1b1c159c2fb03f1 0x265c3738b0f136b) (w 0x2e8673a8ba09423 0x27e45d0869f1421 0x9944dd8bbb0c5a 0x284632c86c284cb)) (q (w 0x2c2447f824f0d79 0x238c372856d1842 0x231c2d488f100d2 0x3b244dd869f13f6) (w 0x126c1e8869f1422 0x2d644fc849f1376 0x127c24d83d10d3e 0x1e1a35ec9bb13f2))) (q (q (w 0x2c0c1dd888d0196 0x1c01c81490392 0x350405d8351118e 0xc9c17d831f0632) (w 0x3aac678867d06fe 0x15b461084f50a06 0x18b453f85ab1bde 0x1a7c76486bd14ea)) (q (w 0x127c24d88f107a2 0xe613289f91376 0x198431c85ed17d5 0xc7e7bd865f1672) (w 0xeee4dd8df90565 0x1af618f86571d89 0xeec35e81eb0cb5 0xe46b089bb00d2)))) (q (q (q (w 0x17b46cd41eb93f2 0x167c48149fb9cea 0x23fc12788fd0bfe 0x195c3654a11918e) (w 0x2a646fc81f89873 0x1184655c9bb0dd6 0x17bc5f38a75089a 0x2edc32d848b0b56)) (q (w 0x7ac4f28c391cea 0x1a44dd8039063e 0x233201cc26513f2 0xe45dd41eb8586) (w 0x1a7c2bc8b2a8073 0x27ec4ed42659376 0x2cae6b086ca93f7 0x10cc1e885ed03da))) (q (q (w 0x29844fd89a91922 0x9965dd82651376 0xe24d4d08100ad 0xe603489f904ca) (w 0x9964fc8d610775 0x231a61ccaf50071 0x1864211836f1542 0x54c374837f15fe)) (q (w 0x26ec4ed84f31c1a 0xf4401c88ff09fa 0xdbe21f8c390866 0x37a42798d1509b9) (w 0xe403489db1506 0x2eec1b789bb1872 0xbd40fc436f93f2 0x8c47a8867d1f7e)))))) (q (q (q (q (q (w 0x178c2e185c90b5a 0x2a5c7c44d5b9e52 0xdac2ce88c71c9a 0x19e41bf8619056e) (w 0x26ec7a88b8b0cfa 0x38bc45b4a9791fe 0x26ec66d8345118e 0x3efc3774d99864e)) (q (w 0x1dcc6cc81f90c76 0x171464f81fb0f86 0x2a5c2d689031b42 0x178c7948d5b07a6) (w 0x23c403488e30a5a 0x126c6af892106de 0x298427984fd1376 0x18ec57f4d5b8072))) (q (q (w 0x36ca6ccc0391376 0x59c0b48017802e 0xd9c6c98c9f1a66 0x1fec38c87bd146a) (w 0x231c508824f1002 0x238c25b89bb0d9e 0x23f447f89030b3e 0x195454c81f89423)) (q (w 0x36864dd86c50bde 0xdfc50883ad151d 0x7e411b865d0c32 0x1b0437486af05f6) (w 0x23c42968d991b42 0x126c6af892106de 0x356c53084fd09c6 0x26ec03480390916)))) (q (q (q (w 0x356c2d4867913f2 0x29846af84fd09e6 0x26ec4fc848b0936 0x2eea360cbbb0072) (w 0xe44dd84351abe 0x36942264a118d82 0x39c00b4be797ce 0x28d46c98c9f1a66)) (q (w 0x17f200bc4b70f7a 0x167c00b87fb1c0a 0x21d401e86791206 0x13f42798541089a) (w 0x1b3c4af849b09c6 0x1bf4211852d1376 0x1a44718bbb13f2 0x1b0447e836f11e2))) (q (q (w 0x284447f85a90072 0x2eec6a48a1117ce 0xe403489bb13f2 0x5e360836f1872) (w 0x13f479482650dd1 0x2edc6a4863907a2 0x26ec4fc8bbb1ab6 0x5c3608c390072)) (q (w 0x23d47c48e42802f 0x15940a98aa08073 0x120c28940698c32 0x39e29684ad09e6) (w 0x1ef4073806917d1 0x122c21185fd0ff6 0x18e430c8cbf11c6 0x167c1bf8cdb118e))))) (q (q (q (q (w 0x3d342d489eb1206 0x3ca447e862d11fe 0x7e477986e904ca 0x3f244dd8cab0c76) (w 0x1b1c4fc80171776 0x7e477986e904ca 0x2eec7e48cab0c76 0x1a64dd801713f2)) (q (w 0x39e00b84a31775 0xaac0fc8ef320fd 0x3f2407389bb0cbe 0x9964fc80171776) (w 0x3f4459b865700d9 0x1b7c0fc848d0d86 0x7b461082650c76 0x3f2407380691376))) (q (q (w 0x5e4fc80171776 0x13ec4dd86391ac5 0x2eec0738069002e 0x7b473a8e6a83db) (w 0x1a44fc8bbb002e 0x43444be401781ce 0x2352034c48d197e 0x305c3df40e7802e)) (q (w 0xf6c5fe8c0f0c32 0x93c74941ed8b3e 0x39c2da87e3154a 0xb1c3e542658b3e) (w 0x92c7f2436f897a 0x3e4c2c9448384a6 0x1c643e786c186ce 0x120c74988010ffe)))) (q (q (q (w 0x1efe21486cf06de 0x1f3451a84ef0cd1 0x278c74984b30ff6 0x5a40b387010906) (w 0x9941eb83dd0f7e 0x2eec32389bb0d9e 0x2aba132c59f01ce 0x28d42a78d3309de)) (q (w 0x1b022a7c5fd0ff6 0xdba129c16904a6 0x153c2a8416782ce 0x20a43cd84b30aae) (w 0xf5c12981670e1e 0x1f3c2db85b50032 0x1fec3ff87190fca 0x1aec13285fd1002))) (q (q (w 0x113c31c865b0b9a 0x167c0f688e3197e 0x2eec29689bb0d9e 0x39c21489f90d5e) (w 0x32fc0518cb48033 0x240c34a8ddf1016 0x5c4dd88f10032 0x1b1200ccbbb13f2)) (q (w 0x34540618d410836 0x28e34a89eb0cf2 0x8dc0fc8cd70ed5 0x1984362863b064e) (w 0x28c32386af0cb6 0x16a447e88ff0032 0x26ec4fc8bbb06b2 0x276c6d28db082cf)))))))) (q (q (q (q (q (q (q (w 0x32a436f816683db 0xf3420d8a430a76 0x6405181ed0796 0x5c4dd88ff0b52) (w 0xd6447e8bbb13f2 0x240648de28033 0xbd412f85ab0cfa 0xe9c309860d11e2)) (q (w 0x11844ed8fdd0dce 0x369435d856d0b0a 0x357c316899b089e 0x26ec1ac8019190e) (w 0x665dd89f9002e 0x32a2051c94701cd 0x231a064c6950dbe 0x1fe200cc0190146))) (q (q (w 0x156c1be88c7049e 0x1400382631bc6 0x103c2e481fb042a 0xbcc27d867d07a2) (w 0x3adc1dd81f90dd2 0x16b434a8ec1046e 0x23fc65f8cc50b3a 0x266c14a86190c72)) (q (w 0x178c59c8bb71da2 0x27e400b89bb0032 0xd244ca40199776 0x19e417980c303f2) (w 0x28e4fc89bb13d6 0x59e10282c31031 0x23f20f6c5d701cd 0x380c1b342539462)))) (q (q (q (w 0x2eec4dd837f213a 0x2ff41294265918e 0x238c073852d0c32 0x2c9c47888ff0a6e) (w 0x5c49084a51abe 0x13cc27e86791206 0x27e45dd80191c8a 0x647228aff1376)) (q (w 0x16b2129cbbb1376 0x13cc6af8253152e 0x7b472284a509fa 0x24845dd89f91376) (w 0x9b41b340198032 0xb0c18b425384e6 0x1f542cf87ae86df 0x8143f3441b896e))) (q (q (w 0x23fc47e832f0b3e 0x1b0a259c875116e 0x1b065c2854f9cc6 0x1b845b78def176d) (w 0x30c4259476b8d82 0x26ec3b584b3990a 0x38429183d30cca 0x149c08c8c1f002e)) (q (w 0x12cc4dd476b8032 0x38429183d30cca 0x28e2259c0190a4e 0x3fcc71e8fbf1c8a) (w 0x1bac2598b6f176e 0x5c360869f183e 0x6429381191376 0x12cc7b047af8ed6))))) (q (q (q (q (w 0x149c34f81190f5e 0x27e447186c1183e 0x6400b89bb096e 0x4662a584ad1776) (w 0x184c259c0090891 0x265c1d68d411fba 0xbcc0fc862d14fe 0x17bc2f1867d0b52)) (q (w 0x27944fb86950cf2 0x6400b89bb1206 0x152c08c89f90f7f 0x3fba08ccbbb095a) (w 0xe9c6fc827d0c7a 0x1b9454c86eb0d3e 0x5c462d80171376 0x5c2b0856514be))) (q (q (w 0x3e3c36643a79376 0x1f2e00c89bb1de6 0x93c47e859f02cd 0x642d688ff19aa) (w 0x129c0f641679206 0x1f361d389db1486 0x4644fc89bb11e2 0x17b46cd8bbb095a)) (q (w 0x27e447883a713b6 0x644dd84ad0232 0x1f344fc41199776 0x17b46cd89bb1776) (w 0x644dd83a713b6 0x2aba1d3c9f91776 0x1b0c47e86830b3e 0x18641e684dd186a)))) (q (q (q (w 0x27dc2d6890311fe 0x2421189f90032 0x26ec31686390896 0x33b41e847cd802e) (w 0x27e400c86390f9a 0x429c36647cd9376 0x276c34f8bff0dd2 0x249c4fc801907a2)) (q (w 0x6436147e39376 0x206c45b47e793f2 0x30d45b888c711fa 0x1b7c06481f917fe) (w 0xf343f386830d42 0x240c2d687cd0fc6 0x27e400c801713ee 0x23fc31c863b0c32))) (q (q (w 0x293a064c9bb0c5a 0x238c46383db0586 0x240c66d859f116e 0x7e447e83af098a) (w 0x178c1e889db1a2a 0x3242e685ed0bde 0x18ec31c862d11fe 0x26ec4fc81191776)) (q (w 0x11c85840c9874e 0xd8c2db86030156 0x1c644a78a9504ca 0x19a41278821103a) (w 0xe7c2cf8267118e 0x1a0c47f81f906fe 0x31a454c86eb1206 0x34542d588fd196a)))))) (q (q (q (q (q (w 0x17bc2f18c0713b6 0x26ec4fc85cd0bda 0x19a663286ea84cb 0x26ea3e6c9bb0afa) (w 0x1b8436146698cd2 0xa547c281668fc7 0x1a0c1d78c47116e 0x19a42ac87e30dce)) (q (w 0x644fb87cd180e 0x59e46389bb13f2 0x7e44ed8cef188d 0x26ec3e5801902ce) (w 0x39140f6416793f2 0x1b9434f865b03db 0xe9c064826502ce 0x26ec4fc8bbb0232))) (q (q (w 0x31146f740c9875a 0x1b0c61786e10cb6 0x644fb84f509b2 0x3f9a0b3c9bb13f2) (w 0x1bac34f827d1c8a 0x19744dd80190dca 0x27e45dd81670cb6 0x392426c41678192)) (q (w 0x2e2c372869f04cb 0x32400c80171376 0x2eec0b385e30bda 0xeec68e43a793f2) (w 0xf44233826513ca 0x17bc2f183a709ea 0x5c4dd81670bda 0x3244fc8bbb0032)))) (q (q (q (w 0x26ec05189e482cf 0x40e2051c9f90032 0x209c2da855707ba 0x1ffc34987e50f9e) (w 0x167c2fe8aaf0ff6 0x336c46380a31206 0x138c34f84f505c2 0xf440fc88fd0b52)) (q (w 0x17342f685ef0bc6 0x1abc5dd89bb0d9e 0x28e47f842913f2 0x10a42cf8aeb155d) (w 0x27e400c89f71206 0xfac26c43a79376 0x23f476485c307a2 0x28c4fb85ad074e))) (q (q (w 0x18ec31c862d11fe 0x644dd81670c32 0x23c44fc81191776 0x16b466a40a38192) (w 0x7b45db41678c5a 0x28c3df866502ce 0x26ec4fc8ec90192 0x32aa0b3cbbb0032)) (q (w 0x2fdc22f8461165e 0x27e400b89bb0c1a 0x9f47db8e1683db 0x238c34181f907b6) (w 0x1ebc37586e51532 0x23fc2cf81191376 0x23f433285ab03da 0x27e405187bf02ce))))) (q (q (q (q (w 0x106a1ddcbbb0192 0x1ebc37288e30d06 0x26ec1dd849107bb 0x7b447f88fd11e2) (w 0x1efc33281670b56 0x2eec06489f90146 0x23c41ee89ba8777 0x16ac0f688ff11fa)) (q (w 0x28c3df866502ce 0x306c5dd80c913f2 0x2eec4fc83bb0bde 0x1a0c55f87e88777) (w 0x15b43b5881f11c6 0x23fc214859f0776 0x23c408c801903da 0x19940b385ab11fa))) (q (q (w 0x3244fc80a30f7e 0x1b0447141ed9776 0x1fec3f285b507b6 0x2abc2fe85cd0d06) (w 0x23fc214859f074e 0x23f40f686190c5a 0x23c405187bf02ce 0x5c4dd89f90192)) (q (w 0x5e08c8bbb0032 0x290a00cc1591129 0x178c5c040a38c76 0x46633c89028193) (w 0x2d6200bc0171739 0x17b433041678d3e 0xe9e31d8ce883db 0x5440a7801f1e85)))) (q (q (q (w 0xd3c01989a30486 0x90e2f78b71055a 0x27dc5bb8cf10b59 0x5c07343bb8bde) (w 0x39e4448c8c802f 0x1b0c31d8d611d7d 0x3b1a1eec65b0d96 0x7e21f5c3dd0bde)) (q (w 0x13661ee841b8bde 0x1b9c375869f1b59 0x13646fc83dd0bda 0x6243bf43eb87d6) (w 0xc7c75483ad1de2 0x18b432b8adb09ea 0x38fc4fd8c210c72 0x7dc1ee85ed19b6))) (q (q (w 0x1a8436382fb05e6 0xd5c391418987d6 0x1b4444878703b6 0xc9c00b86e91842) (w 0x195c35086c705f6 0x3f4474a81890bda 0x25947c783dd07d6 0x1b1c17d8f6f0d7a)) (q (w 0xf742f683eb0d42 0x62625b851880db 0xc7e1e889db1af1 0x260c1eec0170259) (w 0xfae03684a306fe 0xfac193900d14c1 0x1fc444643eb80da 0x298226cc017118e))))))) (q (q (q (q (q (q (w 0x59e24f8def02ce 0x23121f5c06d07d6 0x337a334cc8b1ada 0x1af62b686939ec6) (w 0x26d42f78e1f0d99 0x240a360c6e30dc2 0x32c52046e398ba 0x56c37189e5064e)) (q (w 0x231c4ed81d911e2 0x5c42e88b7111a 0x1b8436083a5073e 0x128c1d7849f06fe) (w 0x18b46f7416782ce 0x1af40b386928d83 0x2eba036c06d07d6 0x1baa0b3c60d08be))) (q (q (w 0x18ec53a8fdd04f2 0x1af603688d48d27 0x1b8607481d31079 0x1b8e5c0840d0b85) (w 0x1ac2391ca1d108d 0x1ac642380e7143a 0x2c623b5c5731fd1 0x1f0428c477f83a6)) (q (w 0x1efe7108f488f5f 0x1f2e2ab847f0a31 0x33e23e6c4a30cbd 0x4344d547e38056) (w 0x5c4b9402f805e 0x19c252809a8fcf 0x108601084208fd3 0x2a3fcc2fb1d09)))) (q (q (q (w 0x16f436147fb8182 0x7d40fb82b08fff 0x1b0c17f86ca9003 0x206654a884685ff) (w 0x186c37b888916a5 0x207614783149037 0x39a40fccc713c9 0x10cc6fd48218542)) (q (w 0x20f64b3848b091a 0x1c2a410c6ff1041 0xb943854947814e 0x19060fb8640932f) (w 0x1b324d5c22917f5 0x13ec2a346cd998e 0x26ee18585e0936b 0x24da4fcc7b312e5))) (q (q (w 0x197c32d82950b9a 0x3a9c49083ba926f 0x266c0fa862d0dd6 0x27ee2d685ab0bce) (w 0x2112508cf17176d 0x30426d4a418fca 0x3a8a527c4f50ab6 0x29042db4a5f8872)) (q (w 0x2a5e21485569483 0x291a557cfa90db9 0xd9c02080110496 0x2afe7a489b70e72) (w 0x3cf2575c9f90fa9 0x2cde1c28aff802e 0x34fc4b94b5383b2 0xbbc5234b5987b6))))) (q (q (q (q (w 0x4c4113800f04de 0x3e09983c3013e 0x144a04fc387155d 0x103c6a442278f6a) (w 0x1592177c48b091a 0x1fc20c3c561030e 0x3c1df440f839e 0x2abe00b8f48801f)) (q (w 0x180a5c0c1cf125d 0xcc446748199032 0x23dc0b288cc973b 0x2f9e22d8c329777) (w 0x28625b6cb6d1e75 0x2d7a50cc1f30c76 0x26e450f4be98586 0x287e37b89729373))) (q (q (w 0x333a5fdcd5f0d79 0x155a4e5ceb51396 0x13942614bfd895a 0x2e825ffc5170a32) (w 0x9e43074ba18c5e 0xe043844c0f8dd6 0x305e0de8f3f06ca 0x1ce45a88f251f75)) (q (w 0x3cec38c8a45182e 0x9c45f34c17802e 0x306e30d8ecc97cf 0x29844ed8d3514fd) (w 0x10fc7c04c33893e 0x30e622f8c6c986b 0x5323a5c0b90e95 0x79471d40318062)))) (q (q (q (w 0x3dec11d899a988b 0x1bd61e586f498b7 0x1b02632c10d1f29 0x2b32175cf7b05d6) (w 0x2b360a3814b083a 0x6a2636c2951e81 0x66c0cf4c8b82e6 0x22e047808a8337)) (q (w 0x1b1434f8ae10d95 0x1a8431986cc811f 0x3d620cfc34d1c7e 0x74c45146cd9242) (w 0x282c47e41d390ea 0x2b161508ac49417 0x39b20c4c3db0311 0x27144484ae188ca))) (q (q (w 0x24043c190c8938b 0x13dc26f4c8d802e 0x32a615088da993f 0x32ae6be8c9f0d8d) (w 0x36e266ac43d0c25 0x7244e7898302ee 0x724048898299bf 0x33b66bf89e899d3)) (q (w 0x176002805d20f5 0x2f14794854106a1 0x7cc0fb863d0d2e 0x31c62028c7099df) (w 0x3ca2678c3cf21a9 0x151a67cc3450d32 0x3ca47f984fd1436 0xb8c1128f7e9437)))))) (q (q (q (q (q (w 0x3bc28b4d33852e 0x34d600290768a2f 0x1ff24b1c963091d 0x258c1e849b99372) (w 0x3506836848c9a7f 0xfc426a81150a55 0xd2c66380309ab7 0x358e2be8d268063)) (q (w 0x25c26b6c9670919 0x1a7c7b748319062 0x13147064d79879a 0x46c6e74d7f879a) (w 0x1b665f806c9b33 0x25c04a802b03cd 0x1a6c265867c83cf 0x368684889ce9b37))) (q (q (w 0x329a6d2c6950cf1 0x1be46674dad8afa 0x1bfe37f8ee6999f 0x406263cc2ad18f1) (w 0x27f485f4daf83c2 0x27f64fe90ca9b63 0x35d202ec1f300b9 0xf344d74d75968a)) (q (w 0x102e37b840a935f 0x32024e5c6f91395 0x1bec4084c818dee 0xde1e680369023) (w 0x1baa121c1e50485 0x7947f54db38c72 0x380e0f28f0c9bd7 0x24da4ccc6fd1331)))) (q (q (q (w 0x5c1e046fd8dfa 0x1bee37d8c728783 0x27a49bc1f714f9 0x129c01b409f8df2) (w 0xc60868030806f 0x238a37cc1111e05 0x14fc7504a7d8f4a 0x2c6058812698e7)) (q (w 0x38f459c8cef1361 0x33be2f585a89363 0x3816374846d1a39 0xf8a70bc3311131) (w 0xfdc0054e1d8b66 0x41e43f5852b02fa 0x34647114e1f89a2 0x2a7c4f483f1000a))) (q (q (w 0x248c6c5848a9a33 0xe2e1c58a769b17 0x155c2a881531e0d 0x388622f844694ef) (w 0x23f44818a0b1481 0x1e063c0867c9483 0x2eba0e5c1cb10e9 0x410432d4e238c8a)) (q (w 0x2ab431781670cbe 0x62c02581b282cf 0x40d40d6418b8322 0x179c7f685c49c77) (w 0x234c0b288c29c87 0x59454b4e49913a 0x135416c8680952f 0x39b6171872a9cd7))))) (q (q (q (q (w 0x2e2a73dc317062a 0x273a594cf511652 0x1ac2742c1c9035e 0x24b46dd46b18552) (w 0x23a64748901120a 0x22ba6ddce171155 0xcc448b4b9d973a 0x3a744554eb7917a)) (q (w 0x59c5fb4e9d914a 0x3b1611e80249d7f 0x3b1e7a882851715 0x4222766c331199d) (w 0x25046274ee7820e 0x3bce08380c49de3 0x2804442839511a1 0x3c0e34e8dec9403))) (q (q (w 0x144a0c5c18b0359 0x119c3ed4f0787b6 0x159c538856a9e1b 0x2d5e1c38b5694e3) (w 0x3d063068d770c2d 0x260a7a1c4412105 0x398428a4f59875e 0x3e0682488da9edf)) (q (w 0x3e4e45c80fb1149 0x36aa63acc750c25 0x228a6d5c4fb1242 0x76442e4f95875e) (w 0x111463b41d9911a 0x18d45138d1c98ef 0x169c5bb8f409f53 0x394e34c8e529f6f)))) (q (q (q (w 0x11142938e070ac9 0x381e82c84d116d2 0x78e01581e30291 0x3cf27ddce531e81) (w 0xf9484f4fe59576 0x30846d983d09fcf 0x322e0678c8a9b67 0x1a02533ca670db9)) (q (w 0xb5c26a8d5b0b52 0x3fa64ee8aae9ab7 0x3fae2f18dab1995 0x14a429385bf0ce9) (w 0x2b8a2dfc1110696 0x244a7f6c3db01f6 0x2b52539c8bb14e6 0x3fbe32d8d459a8a))) (q (q (w 0xbf60a782fd0291 0x23140ac8bf51109 0x1a5458748859d76 0x3aee1c2888697eb) (w 0x21ca806c24f17b5 0x401c45a5019865e 0x40d65fa81f8a00f 0x224e45481cf1125)) (q (w 0x21a281ec2a10ca1 0x3d2a820c8ab0a66 0x2d9c1c284ad154e 0x2a9e4b987cf02b6) (w 0x2f6a5b3cac30e59 0x3402824c15b070a 0x19946664d01800e 0x37547b98708999b))))))))) (q (q (q (q (q (q (q (q (w 0x3ba27b9c329065a 0x11642fe4ee981ea 0x8842db445188a2 0x18d460742218456) (w 0x41b64b08adc981f 0x7b25d0c3cf1741 0x1b1a0f6c3d114c2 0x132c690867d1a0a)) (q (w 0x127c53089cd0d2e 0x2fd41594d05887e 0x42a2159cf5113ca 0x14e429350778b4e) (w 0x377c76f5079898e 0x3de276fc4c7177a 0x27c43964f798b06 0x59e6348166a0ff))) (q (q (w 0x2f643c3830b0f09 0xe1c12788890c2a 0x40de81b86c6a107 0x75e43a81d71119) (w 0x429e465859f1191 0x25b2692cd251175 0x36b46af50b1849e 0x348482e83d0a17f)) (q (w 0xace76382b29a43 0x30663168c1917ed 0x1ac71e822f1d79 0x254c2878314845f) (w 0x16dc2d287df0656 0x3cec3b98847129e 0x1a5440f8fc68657 0x378472783d0a18b)))) (q (q (q (w 0x393e360899a9bc3 0x12ac25f84670ac1 0x2e52864cedb09a2 0xc040d74b958852) (w 0xc06004805b01ba 0x155a075c0eb169d 0x194a865c4b702ca 0x1ea421747238e46)) (q (w 0x5223d4c45504e6 0xe5444750d189e6 0xa540734395921e 0x24fe1f4893ea1ab) (w 0x25ca74eca4b1d39 0x24b43914ef79dee 0x435e48080170542 0xbd47a68d9f198d))) (q (q (w 0x38126cfcfd105f2 0x24843ed4e058d2a 0x1b942348d548fb7 0x207c4f286950fb6) (w 0x1f6e0038d9f05be 0x16a42de8ab120d9 0xd2c1d786c51016 0x202e21a8433079e)) (q (w 0x2ac64638f8d120d 0x23ec456816516bd 0x79a6cfcf8d20c6 0x79e14a8abb1bd6) (w 0x3a1401590950751 0x79c55881c91306 0x400440586bb0cb6 0x122c219846308ca))))) (q (q (q (q (w 0xb3c1d587db075e 0x79e086834b064a 0xeac405c9831561 0x43419283ab0fb6) (w 0x298455d834b075e 0x79e1e781e7093a 0x2ac2836c4350a3d 0x3a1417b81e51576)) (q (w 0x9041d4814d029e 0x202a17bc5f503e6 0xbdc32f82951c72 0x118c22f84652002) (w 0x233217bc3cb0866 0x260c55d8d9f0e46 0x1584248849d14c2 0x2e0c83682f70916))) (q (q (w 0x1b1c33a85cd0ce6 0x5c16781e70d96 0x1f6c15b8005075e 0xeac1a5810d064a) (w 0xa5455841e7879e 0x118c232865f1d0a 0x2e0c2fa849b0916 0xeac80083cb0b5a)) (q (w 0x10d46f2848a85ef 0xbd412f86c505ee 0x349c0fa81f705f2 0xebc00381e705be) (w 0x43419287db000a 0xf420f3c3ab0696 0xbe416f8697127e 0x79c66386cb0d8e)))) (q (q (q (w 0xd2c0868325000e 0x68c0a741e78756 0xf442c7841f0062 0x1404663834b021a) (w 0x3c3466386cb0d8e 0xeac19287db03ce 0xf42018c34b021a 0x68e75686c70a0a)) (q (w 0x35044b18cc7029a 0x834109834b021a 0x6e018801b0046 0x231c4808bc9120d) (w 0x22a4792877e8063 0x233419b83af1baa 0x1c5c3c782a110f6 0x5c3f38f3b01ce))) (q (q (w 0xeac463414d801a 0xbde7928b1883cf 0x31241c187091f2a 0x21d448083370676) (w 0x2c62232c00d002e 0x53219bc3371eba 0x6c47181e708ca 0x3cec3c787e70e2e)) (q (w 0x22a20a6c3ab002e 0xcde43d88cd066e 0x3752232c5e31af5 0xe04456887f05ee) (w 0x1b3437742f7999e 0xbdc1f5863b0d7e 0xa5c19b81f9118e 0x25c41bf82950536)))))) (q (q (q (q (q (w 0xd141a4812d01ce 0x6c471800d064e 0x3cec3c787e70e2e 0x74a17bc3ab002e) (w 0xa843914337875e 0x173400b84911202 0xd1651684651af6 0xd2666789291261)) (q (w 0x21fc45690571631 0x17d65b98f1c88cb 0x61c36283a30835 0x1a7c6fc84f305ee) (w 0x1c6bc83eb13b6 0xf3400d83370756 0x2f3c48a441b8bea 0x19ce487891b20c6))) (q (q (w 0x1e3c3218b3b03cd 0x19cc16f8f3b03ee 0xcdc1d58007002e 0x10fc2118b730036) (w 0x357420d83450916 0x17d452985a9064a 0x106c6a885ef1a82 0xbdc1a2848b087e)) (q (w 0x79e1d7801b066e 0x23ec45680eb10fd 0x22945f188f281d7 0x6c19b82f685bf) (w 0x2fec03442f7875e 0xfac57a8547079e 0x3c947a5406988ea 0x228c17682b70e12)))) (q (q (q (w 0x18646a086d9064a 0xa5c330865f0bde 0x4b441b82950536 0x3ac1c388891e7a) (w 0xbdc5298069118e 0x6c19b81e7075e 0x5c00683ab11c6 0x3702034cd99068a)) (q (w 0x79e034849b197e 0x128c00b8c9510b9 0x6c19b806905ef 0x1954362434583ce) (w 0x241c6108f630dde 0x3cf47c6888d06fe 0x231c42e8b0316a6 0xd14193849f0946))) (q (q (w 0x79c1d5801b066e 0x4012034c01700d2 0x79e1e183bf052a 0x1a60348d990299) (w 0xcdc00d853f1b81 0x30e4705401b80d2 0xac1f9897b12ce 0x1a60868e270392)) (q (w 0x22a0a6c3432025 0x259c06c814909f6 0x342c032827d0126 0x3641f485448687) (w 0x8340178cf3004a 0x273c0a6834303f2 0x3d640158069075e 0xbe086801b0392))))) (q (q (q (q (w 0x2b62034c4f921a1 0xbc19b410d8236 0x53674389da805f 0x83605e80b9156d) (w 0x2b9c21b805f1351 0x171411f8e7c80bf 0x107c12085f8866f 0x252c27586d68687)) (q (w 0xef45e1879b0d16 0x176444488370f0e 0xd16444880d0c9a 0x183a20dc4a314a5) (w 0x41a4245441f9fb6 0x35ac57c867c89d7 0x244c52e8b948a8b 0x3c7c2e245f5919e))) (q (q (w 0x2a7c00f8dce8c87 0x24845e3465593d2 0x19ce396907f14c2 0x1b1a33ac53f183d) (w 0x131c34b85270f02 0x2caa35fc3d10d17 0x131c5b746d78bde 0x37323bfc3cd0a6e)) (q (w 0xfc469f478183c2 0x202e5da84c70fb7 0x2f5a3ffc7ff0a45 0x14aa48dc5230b7a) (w 0x19e433e85bd0176 0x246c2de8e6a8cf3 0x19e633c86bb0a46 0x18a248dc2cf1e6d)))) (q (q (q (w 0x2a547d74929901a 0x1604751493f908e 0xe7c31d86ea9353 0xa6c19d80e69563) (w 0x1ce405485568677 0x25ce4b987cf02be 0x1baa4b7c45912dd 0xcd418a46098c12)) (q (w 0x145e299851695b3 0x29fa58cc34d060d 0x3cc3e54b2b9e8a 0xf9c70947cb8972) (w 0x2d4e11d8d809677 0x1ce4096835d16a1 0x1ee45ff412d802e 0xcfc29980268f73))) (q (q (w 0x208e1e58822804f 0x12b42b3842306c1 0x19ba1b0d0910b02 0x1c043ca82bf096a) (w 0x18ac6158803100a 0x5413882290c92 0x365c5ec84030086 0x3d245268847129e)) (q (w 0xafe2cf881908aa 0x206a25ac59d1b09 0x27e424046498d0a 0xdfc1d9820a8903) (w 0x1bdc1c68f4a8417 0x201630c8a9c8def 0x37d240dc6191ead 0x240a4fcc5a718d2))))))) (q (q (q (q (q (q (w 0xedc5ec4b3d967a 0xc046d74b7397b6 0x36bc27f8300972b 0x3814481430182de) (w 0x1afe65f86be978f 0x258c5ebc0671be1 0x27cc1e84d27893a 0xdc448149f392ce)) (q (w 0xb0c3ac8e2e86e3 0x34fe30c809e8eb3 0x22f26a0cde11c0d 0x3a426aec87b01de) (w 0x15926b5c87501de 0x1a0448140c38186 0x197c6238dee8d03 0x360652283629af7))) (q (q (w 0x12b42ce86670d01 0x367e51a8f649b33 0x2e2a4d2c9a51205 0x32fc7de4df58e5a) (w 0x382e2f48fa29c0b 0x240a6ceccbf1b39 0x224c79e4d019a02 0x224e00b88cd12ea)) (q (w 0x28fe7688a3f03f1 0xd0c2fc823f02a1 0x194c1dc8952847f 0x222440685d9092a) (w 0x3bc43a4e13802e 0x11ee00b847a9c4f 0x3052391c0170e45 0x244213fc27f04fa)))) (q (q (q (w 0x5944254e8b9d16 0x15c431188429097 0x57c3e54623802e 0x110465690608f97) (w 0xb0c1488b6c9087 0x240a5b6c01717d2 0x169c72949ed93da 0x3c3667086ca9d23)) (q (w 0x240a268c4d11205 0xb4c48142cf859e 0xb5616a890285a7 0x240a34cc6991205) (w 0x19ec481469d8d3a 0x19f633e89028cf7 0x1aa22d3c5a71205 0x199435546a98cca))) (q (q (w 0x26164c289028d57 0x240a2d6c6650b59 0x19c448146778cee 0xf0e00b83c28ce3) (w 0xb721dec0170779 0x199426f42dd8cca 0x1a5634a890289bf 0x1ada34dc69b1205)) (q (w 0x5c35c46b7802e 0x1ace00b86b28d73 0x240a35ac0170d69 0x132c48144c7898e) (w 0x133e26789028997 0x138226ec66509b9 0x135c48144e18cca 0x135626a890289af))))) (q (q (q (q (w 0x1b72328c0170ca1 0x5c32646dd802e 0x1b6600b86d88c9b 0x240a36dc0170db5) (w 0xb6448146978d2e 0xb5e16b890285b3 0x194a1dfc017077d 0x19943d64653802e)) (q (w 0x2b0e56189028f5b 0x16aa554c6651551 0x199454345ab8cca 0x2b963328ae4950f) (w 0x240a585cb0b1205 0x5c5a84b9b9736 0x2e2e5c5890296a3 0x240a5aec01716b9))) (q (q (w 0x312c4814b919722 0x304e3328c129897 0x240a617c665185d 0x31544814bc5978a) (w 0x310e621890298ab 0x222249ec93d1205 0x5c4a54889802e 0x307600b8c1c9297)) (q (w 0x3cea092c1251205 0x5c4224f1d802e 0x211e00b8846908b 0x314a590c0171641) (w 0x5c4c44c53802e 0x2d7e00b8b5e9313 0x240a584cb091205 0x2eb44814bbd977a)))) (q (q (q (w 0x1ce600b8738975b 0x240a665c6651995 0xc744814c3b9876 0x31466288902863b) (w 0x240a618c6651861 0x3424481491f923e 0x32463328c909a13 0x240a64dc6651935)) (q (w 0x33944814d159a2a 0x353e6a7890299cb 0x30b2424c0171091 0x19946534c2d8cca) (w 0x377e6ef8902994f 0x240a69cc6651a71 0x2ae44814cd199a2 0x6360c689029573))) (q (q (w 0x240a5f8cbf11205 0x23ac4814df79bee 0x33263328cc891d7 0x1a9a23ec66508f9) (w 0x199447746a78cca 0x254600b895091df 0x240a5bcc01716f1 0x262c4814e2b9c56)) (q (w 0x27ae4f589029317 0x240a356c6ad1205 0x3a844814b7f96fe 0x3a7e74f89029d43) (w 0x240a74bc6651d2d 0x279c4814d1d9a3a 0x315e62b890293cf 0x363a753c6651d4d)))))) (q (q (q (q (q (w 0x3b044814d8f8cca 0x343e68789029d83 0x240a506ca0d1205 0x5c7a54cfd99fa) (w 0x3b6676c89029e3f 0x240a76dcedb1205 0x322448147eb8fd6 0x185600b86149913)) (q (w 0x240a792cf511205 0x3e5c48149e593ca 0x3cf67cc89029e77 0x240a62ccc591205) (w 0x3cdc4814b7d96fa 0x3d267b389029e6f 0x7ba348c0170d21 0x371c48141ef802e))) (q (q (w 0x2a4e54989029b8f 0x240a5e7c017179d 0x5c5ec4f159e2a 0x3d2e00b8ff097b3) (w 0x2f6a1abc01706ad 0x5c1524bdb802e 0x165e00b8596854b 0x31727a8d04b1205)) (q (w 0x19944ad4c5d802e 0x3d5e828890292b7 0x35d24a9c01712a5 0x5c64a4d758cca) (w 0x3d6685e8902992b 0x240a67dccfb1205 0x199484c4f5da11a 0x2d3e00b8b4e9ecf)))) (q (q (q (w 0x42ea6d6c6651b59 0x199473c4f958cca 0x3e5e33290b49cf3 0x240a7ccd0b31205) (w 0x1cb44814fa3a152 0x1c5600b87148e5b 0x240a7d7d0591205 0x213c48140cb8196)) (q (w 0x3ef68698902909f 0x2c7a4ccc9991205 0x5c3b54b1f802e 0x199467b476b9206) (w 0x36d63328db499ef 0x41c249bc665126d 0x5c0734fdb802e 0x1b8600b86e081cf))) (q (q (w 0x240a132c66504c9 0x36944814fd59faa 0x27de4fb89029b4b 0x103a74dc6651d35) (w 0x207c481440f802e 0x2fa600b8be8903f 0x1fc255fc017157d 0x5c7f047f1802e)) (q (w 0x3e00b800e9fc3 0x2d625b0cb611205 0x5c5644b59802e 0x206600b88189593) (w 0x2baa4fdc66513f5 0x33e44814aeb802e 0x26c64d8890299f3 0x358a655c6651955))))) (q (q (q (q (w 0x19946be4d638cca 0x5c3328a409afb 0x31ce63989029483 0x240a3dfc0170f7d) (w 0x19946764d9b9b36 0x327e3328c9e99db 0x240a1c5c0170715 0x19945384d4b9a96)) (q (w 0x3b1e763890294e3 0x240a7d4cfa91205 0x381c4814ff1a06a 0x2d9e5b389029c0f) (w 0x240a7dbcfb71205 0x394c4814f039e06 0x2ca659489029ca7 0x41227f2c0171fc9))) (q (q (w 0x5c3585001802e 0x2d5e00b8b568d63 0x299a802c0172045 0x2fd44814a67802e) (w 0x31de63b890297eb 0x240a682cd051205 0x39ac4814d5b9ab6 0x5c55389029cd7)) (q (w 0x29ce00b8a72954f 0x240a7ddcfbb1205 0x5c86a46738ce6 0x3ae00b80eaa027) (w 0xcea7bccf791205 0x4314481433b802e 0x3fae3328feaa047 0x403248dc91b1205)))) (q (q (q (w 0x387c481500d802e 0x40d683b89029c3f 0x240a6f0cde11205 0x5c78845458a8a) (w 0x3a7600b8e9c9e23 0x240a405c80b1205 0x1a2c48142b38566 0x3b7e76f89028d17)) (q (w 0x240a582cb051205 0x43244815049a0f2 0x40f600b903ca097 0x79a1a2c0170689) (w 0x40dc48141e7802e 0x414600b9082a06f 0x3bda3bfc77f1205 0x42fa77bc0170cca))) (q (q (w 0x19e448150598cca 0x24fe00b893e8cf3 0xcaa4b9c01712e5 0x5c2cd432b802e) (w 0xafe00b82be8b37 0x1202379c6f31205 0x27e44814481802e 0x5e00b8b7293f3)) (q (w 0x240a35fc6bf1205 0x19946b54b739a82 0x35066d389028ccb 0x240a6b5cdf51205) (w 0x40944814a3f947e 0x240e74889029b4f 0x924bac9751199 0x419c2a4851b083a)))))))) (q (q (q (q (q (q (q (w 0x37d62cf8e928a93 0xf72748c6850d69 0x37140735025865e 0x1ba431c86a4a0c3) (w 0x167c78c46a58dd6 0x16a45be4f19908e 0x2544464506799f2 0x282472650699196)) (q (w 0x6ba838c8a5114e 0x365a059c0b30322 0x31c432650778b9e 0x410c4574c718ca2) (w 0x396283cc8cb1192 0x2094274463f8c7e 0x420e1618b50a0ff 0x252a846c2c32009))) (q (q (w 0x426633e90958d06 0x324282fc3cb20bd 0xdfc57f4b019602 0x15f464850a98dd6) (w 0x2de2859c3cf0872 0x1ef442250b58b3a 0x2c526c9cd932177 0x22243c350bd8946)) (q (w 0x2b32862c3bd217f 0x3be2281c3cf0a06 0x2b3604880931c8a 0xea2864c0bf0cf9) (w 0xadc33e43a984fa 0x434e21c8faea1a3 0x2d5e14a861916ad 0x179461081d921bd)))) (q (q (q (w 0x35ec14a82ab1966 0x2be634a8af91c86 0x3b1c68e827d1e89 0x1bf27a2c63b1c87) (w 0xeb476a50d593c2 0x22544328b37119e 0xa5415581d915f6 0x276c31d8c470b02)) (q (w 0x3b5613e8a18966f 0xe9c0ec837f1fc1 0x1bac1848df91c8a 0x1e3c31d8bad166e) (w 0x2cde31d8e431e3a 0x1af40518e450bad 0x404a721c9db0af2 0x331c3318875065e))) (q (q (w 0x17b42be8e431242 0x33fa721c63b13b6 0x7647214cff894e 0x18ec4ed85ed19fe) (w 0x54c62e4e438b02 0xf74185866aa1bb 0x232446590a71b2e 0x43864228a350fca)) (q (w 0x317433681530ad1 0x76487045698586 0x37e431e845f0ad2 0x211451a8683074e) (w 0x29d42f68c070b9a 0xdfc7df82790b56 0x2cdc558863b0dd6 0x19747218c0d0d3e))))) (q (q (q (q (w 0x18ec72186eb04fa 0x117c76a8e9688bf 0x1d641de4569966e 0x1dcc3c78a5d0662) (w 0x3c74161871906c6 0x117c74b839f06fe 0x1a0c35a466d966e 0xe7c33688c69c87)) (q (w 0x19b659b845f1d2e 0x117c74b839f0761 0x233a76acb370612 0x79c4e487871ea6) (w 0x7040e2814b1cc2 0xd4c76a8e0d02a6 0xdfc0f9830903ee 0x9e482c8283073e))) (q (q (w 0xf4427b85050d06 0x18ec5958c471b5a 0x117c74b827d0cda 0x437470641c1966e) (w 0x21b20f3c309173a 0x54c0e28c5d03c6 0x273c18f8e0d0016 0x148c0f381c103b2)) (q (w 0x2cac1e8850509ee 0x183c82c84450b7a 0x311c32e866d0c26 0xe9413e82790ad2) (w 0x36b474b837f073e 0x70631d8b3708be 0x3840f3ca7b16a1 0x304c1d28aee8507)))) (q (q (q (w 0xc7e1e6863b1d2e 0x143422fc2c30f7d 0x24144a581e7118e 0x189446341e791c6) (w 0xaac3e68c0d0ada 0x70431d8e5903b2 0x70418f81e70d06 0xc7e1d28e9683cf)) (q (w 0x14160fb839f1d4d 0x39dc3d68283038d 0x183c1d881d90f9a 0x9f413c8a271bf2) (w 0xc240f38e97074a 0x18ec28281c90382 0x143679783d083cf 0x1b9c34d85d711aa))) (q (q (w 0x1bac2c281e70c76 0x18ec6bd45698c76 0x15a62b481d88baf 0x15a62b482ab0bad) (w 0x75a2ebc27d1961 0x151433e80bb0a06 0x391434d86e509ea 0xe941a981d90bae)) (q (w 0xc240f38569073e 0x72431d81f303ee 0x7244a08e2883cf 0x12940eb8e450216) (w 0x7240ec89cf0bae 0x7cc0fb8353074a 0x29847f743538612 0x1b9c39686730d36)))))) (q (q (q (q (q (w 0xd4c31d8e970dd6 0xc244f081c103ce 0x2a9c2ce8b4a83cf 0x238c478888d11fa) (w 0x1f947638d6b0ada 0xe21a9c8d5108a 0xb0c62e909d0c2a 0x1c6446383530b56)) (q (w 0x18ec0ec87cd1e3a 0xe947df837f0382 0xe60f3839f04fa 0xeb446387e10dd5) (w 0xaac17587cd139e 0x18ec0e0803903b2 0xd4e2f68cfe8073 0x18ec1a98c21074d))) (q (q (w 0x331c03986bc86a7 0x21740ed83a70b0a 0xe60f3803906a6 0x30820f3c1f31d79) (w 0x238a051c3a70146 0x12043ea83d3185e 0x1ec447888ff11fa 0x34742d58c19108e)) (q (w 0x11d42c183a50c76 0x1473b43538d7a 0x16b47b58f85042a 0xd4c71e81e71842) (w 0x1af423a80a30922 0x34740e081f30612 0x28e1d383a50c76 0x238c42287bd0cc9)))) (q (q (q (w 0x28c2968cbf198e 0x18ec68e83a70b0a 0x2432051c3a50382 0xc7a1a9c8cf2162) (w 0x404c50c431f8146 0x129605180390662 0x1cb42e68e3311c5 0xaac3e68cff11ba)) (q (w 0xca485883968a8b 0x21941ab829f054a 0x1d843f285451fc2 0x36cc78e88450f1e) (w 0x1b3c2528913121a 0xe40e082670612 0x1bac7bc80a30326 0xa961d2863b063e))) (q (q (w 0x308c5598a61216d 0xe9431d8f791b66 0x311c14a8afa86af 0xe415283571b66) (w 0xe9418f8f790146 0x253c42342a58c76 0x1734252c5b706af 0x1cc46e8a610cb6)) (q (w 0x2bec48688651da6 0x40fc53a89ed0b3a 0xa9417582950556 0xe40f981f70612) (w 0xe9418f8f790146 0x26ec27440a38c76 0x1d1438888250fea 0x35ea152c329065a))))) (q (q (q (q (w 0xa9480983dd06fe 0x18ec13386cf0c8e 0x211451a87e50072 0x151614d8faa863f) (w 0x1a4c5fb847517f5 0x1aec73a8daa8ad3 0x18ec35e88d90baf 0x18f403988608c4b)) (q (w 0x1bac373869f0c4a 0xc7c2cf90a7073e 0x16ac2b486af0c76 0xdfc1ee431f8382) (w 0x18ec74b8505173a 0x18ec8098d7a8c4b 0x19d44714665873e 0x2c6c25689ff114a))) (q (q (w 0x235a336c8f31642 0x21dc33686bd0bae 0x1b9c2b68665065e 0x2424447839f0dd6) (w 0x18942b4831f1192 0x18ec1848aaf13de 0x16ac0e080a30072 0x175e1c28c5c863f)) (q (w 0xa92312d075111e 0x56c1228a7511ce 0x1fc454d83630662 0x99c3678647070a) (w 0x1e3c16185ab0072 0x28d43f28f1d0e32 0x28c18f8625108a 0x167c44846658382)))) (q (q (q (w 0x1a0c2b489c48cdb 0x15a631d86e71d2e 0x29d4198866d0549 0x15a41bf827907ba) (w 0x1f9451a86250cca 0x16ac18f82c3108a 0xe413386cf0c8e 0x79a18fc1c10146)) (q (w 0x1b9c74b8683186e 0x278426c45698c76 0x18961848f1d0f1e 0xd6416185691f7e) (w 0xc7c05180390612 0x1baa2b4c845146a 0x3efc2d68e4f15de 0x199631d81e70bc6))) (q (q (w 0xefa336c15b11f1 0x2374339c6b5126a 0x15a446347ada04e 0xc2418f86650a0a) (w 0xc7e05181c10c76 0x2252282c3310ce5 0x24122b4c5050cda 0x18ec32e85cd0a0a)) (q (w 0x37e468e465d8072 0x12cc16d46658c76 0x11d42d486f31f52 0x119c35e90370b12) (w 0x3b1c34a86651242 0x7dc184865d1c7a 0xc7c05181c10c76 0x43542fa44b386b2))))))) (q (q (q (q (q (q (w 0x17341ac87ad1a1a 0x3ddc57c45f58cb6 0x15b415580390bea 0x2b5432d84611fba) (w 0xc7c5778d1d08ce 0x70437385010b12 0x18ec259827d0dd6 0x17342b483090146)) (q (w 0xc7c68e80390cb6 0x1b9c280858908ce 0x9f437580a30382 0x1412259c63b0966) (w 0x1bac467827d1762 0x15a601c863b1562 0x2e7428290131761 0x2bfa282c309119e))) (q (q (w 0x14042c48813052a 0x18ec282839f0dce 0x15a405180390382 0xe7c46345058966) (w 0x12cc2828d1d0ad3 0x1892259c31f0c76 0x1a0c68880a3073e 0x2792282c0390966)) (q (w 0x1e1c49084d9064e 0x23c444680cb0cca 0x18ec372856d0ad2 0x1a0c2828d11073e) (w 0x28c01c81c10966 0x34744ef40cb863e 0xc7c31d80cb06fe 0x119c32f829501ce)))) (q (q (q (w 0x1bac37385010b12 0xe405180cb06fe 0x364a01cc63b0382 0x4224471852d01c2) (w 0x3e3c6a08ee71ce2 0x28e1d180350392 0x32e46a8b2111fd 0x12b425b82d50cf9)) (q (w 0x28c31686df0196 0x238c2c088f10ada 0x260c61080351de2 0x28e2c281d30392) (w 0x113482d8a250e05 0x160400480070c5a 0xd477885831c8a 0x17da065cc210b0a))) (q (q (w 0x196c73a82ab0eba 0x407c0658f9b0f9a 0x260c7228c210392 0x28c0e980cf0b06) (w 0xaac032809a8147 0x32c50381f88197 0x308472280350146 0x160c0e4898303a6)) (q (w 0x3bb40a440a3939e 0xd470181a500b6 0xf444c181c903a6 0x273c2c185850146) (w 0x49c32b8420834b 0x3ec417e8e711f1e 0x32c05182ad03f2 0x2640e489cf006a))))) (q (q (q (q (w 0x74c01a81c9034a 0x16141e889831c8a 0x19f20d2c9cf0b06 0x59434e88c705a6) (w 0x1f043e78f11036e 0xab40fc87e715ea 0x14f46f188e30132 0x32c0d2852d190e)) (q (w 0x23c41e88e45006a 0x15b40e4898303a6 0x16142c085830146 0x2292051c8a3139e) (w 0x32e0fd820518f6 0x6960028a811625 0x3ad480c812f1b25 0x6de3b98f1c825f))) (q (q (w 0x386c4718e27025e 0x74c2c08875118e 0x4bc1d681d2825f 0x37c420e8522825f) (w 0x3845a8431f8126 0x44c4c044219b9a 0x12cc26f8b108967 0xb0c21084b31b2a)) (q (w 0x231c70d81c9065e 0x74c43a83d1075a 0x160c2c08585025e 0x80c18b412f83ae) (w 0x3e8c05d87ea8843 0x4342282cab91516 0x5a45f445698d06 0x17d651a884482d3)))) (q (q (q (w 0x3d922fbc1b7062d 0xcbc64a46258706 0x76c43a88b710ba 0x199619883be8cbb) (w 0xc52336c7af0fcd 0x3332339c8b52032 0x1efa064c0c91462 0x12dc62e8fdb0daa)) (q (w 0x3fa455e46d58586 0x1d7630d8f188dbf 0x14523d6c26d04a9 0x275435c47afa176) (w 0x25a42f847b18a2a 0x124432845f19ad2 0x1f260b287c88fab 0x1f8642d88551926))) (q (q (w 0x108c00584410756 0x202a3f8c4ad00e2 0x1fc2409cced1646 0x14746e0848f1306) (w 0x1fc607080bd1146 0x23323e4c7c91261 0x2f04018486d9042 0x74c27b84f50756)) (q (w 0x44424689670946 0x123c22184370fe2 0x2f428e8dc10016 0x21143de8f6e8fe3) (w 0x47c00d88e311cf 0x1fc405e84ad01c2 0x132c1e8411f98ca 0x294c4b185ad1646)))))) (q (q (w 0x6aa49ac5cb14de 0x7244c1805b0b1a 0x14c0d54969939e 0x13e44b44981809e) (w 0x25a64bf8bed09b6 0x1f2647887c9118d 0x2314445824f1b11 0x26dc4f7855711ea)) (w 0x222e33488850e66 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,53174921293816299727917475598088454154),(11,265735470309449754),(12,9150287688078612226075),(13,136903090692231),(19,9335043359741346840601),(23,113811735502881),(24,138554572750880),(27,72845750544066088493457553),(28,139104395567159),(38,6494024117452704669832),(46,6494033124652429222027),(47,936862535705043083),(52,7859263322892843270280),(53,1121528813870399654),(54,9335174030109829619916),(68,71334740848004539675189385),(69,66498631664601462463430801),(70,1080992565912535083),(71,9335174025161289031864),(79,68726725247035),(81,1139543211708235809),(88,7896026205551422775430),(89,4462669911486872350414054800588938),(97,990912326558498963),(100,623997044324473768516387455091),(101,8338833631706928701470),(105,64383048328715367900954771),(109,11585118260682304167978),(115,3758489632),(117,623987672086856398450318598176),(118,1441214006856777753),(128,118477903405421912725274630),(134,968389382498607239),(140,134155586912370),(143,63778474828531546857857162),(144,963870386419859607),(146,9335020892325443477618),(150,2176968032515577339926),(151,1139532211961094177),(156,121509928083658),(166,1139539913173852367),(179,8892389113699075989684),(180,4243160996958571937803),(181,27202970889757340920266758),(192,76171182131344440615600298),(195,66499000698567076326113426),(196,103367400792108542871592982),(197,4462669911486872350414054800654482),(198,9187577556224219463794),(203,1135020366264647741),(205,8154397715624180719752),(207,76473745627647470988599449),(209,9187451441139525550229),(210,69823804979456633365512331),(211,121508719665298),(219,311),(223,1288047087694594070),(224,1139543211574140983),(229,85772107784223),(230,86871888756769),(232,86871620321313),(233,10604445729),(235,10470228001),(236,10470162465),(237,10201727009),(241,65287861012938631364616327),(243,9187564043226314096813),(245,8855274888140710928435),(246,9187564032779678744752),(247,111234457600773039487164461),(248,222104838832168),(256,13208413748962376736809),(259,3800263490556664102922),(261,911200342474686613275548295225),(262,1058466322848080019),(272,1612345298024603689),(273,891425031574052344718489616454),(275,6936809416135599331503817682403334),(278,127008023109782),(279,9187564045975429071030),(287,614090803631881119930512515220),(289,616566985314505793359047762065),(297,1414190210337841178),(306,569518312498392242719450267763),(319,544757696995631995089851752600),(321,837752551536787511),(324,8892389092256384262289),(338,503677388511116232134092336718140674596908),(345,1139547609688113266),(346,119311441748175),(351,307043890381960378622180409382),(356,17531416866987303042629638),(359,100617462112370),(361,102816485367922),(362,99517816004722),(363,100617327632498),(364,102816350888050),(366,819754100241612915),(367,69521278119894782356971552),(373,1139543212648005808),(375,121510599196879),(379,1085482423053385760),(382,7969808679346279465096),(383,9187523502580377649304),(384,544759207414955676838015410315),(397,76473708761182573486997692),(398,9187564045425673175154),(399,532377693172994132397702389900),(405,20106885893416393068330141798646513702),(409,1396182408629731369),(411,9150666051479267647654),(413,2751725593),(416,36269877760486248263516184),(417,136355549880457),(418,309521583996839002460630941736),(420,37782289436121743336136726),(425,747790745615525802462866235440),(426,136351858475160),(427,359),(432,503678055741790088286143465109240276279323),(436,11585037213481465954335),(439,11437499272096353927190),(440,9335174026812032729202),(453,14020088509751536082989),(458,1135033560404377661),(459,37478951172067865624117276),(467,1139543211641249949),(468,1135011022429913265),(477,9335174030110903435433),(478,175925887434800),(479,175925887434784),(480,175925887369248),(481,175925618933792),(484,216059672625224),(494,4026990624),(501,9335174030109896728734),(517,4612194984015327363104),(519,1441184320109928477),(525,1085481319784390791),(527,9298240006267967348906),(528,1396146124410241031),(533,27506161805062804009533446),(552,1630361895557537869),(558,124523344331401877609070604),(559,522480784196984887),(562,5801393134317497642352485331558432),(568,138554573168781),(573,175929444237368),(574,134705007009907),(576,481935193277063238),(577,2515296122368783587787465577086982),(580,114363102478407),(587,1035927979517337616),(588,3099417838839076028432),(594,57181517660198),(600,34759827421229969580310534),(601,118208171532426),(602,9150666051478663774307),(607,941365585442832528),(611,118211795902578),(613,120410819158130),(615,117112149532786),(616,120410953375858),(618,118211661160562),(619,120410684416114),(620,1441254145809383456),(622,963886882650996851),(623,981901281160478835),(624,981902380672106611),(628,921139219441970303187357696050),(629,12766083761535063834650),(641,8154420248466060157078),(642,8338914727845095194738),(643,118211393175753),(646,1085497266797142220),(649,1540279456911474758),(650,1540279456911474710),(651,12618117929805699014681),(652,1540278906820018198),(655,1058470170803519626),(674,7261399777570449922909246882938918),(676,614083851644317516068470046855),(679,75264635318065312367788238),(680,1558296054712647754),(681,12765561280206010277919),(682,1558296054712582170),(683,1558295504352788506),(692,115456573587507),(709,65289927304997659861041304),(710,113812742299787),(712,886441239347285044675279118434),(713,12765628834750780792858),(714,12765709898993713274909),(715,4243233078744013463607),(716,12618090908207934595091),(717,2213875027614258954266),(723,129208120270962),(725,15436898419),(726,15705333875),(735,75264229494199290384801945),(747,517946396431851546),(751,940931148534689195368192213052),(752,891425031574052344718489354278),(760,8892299034010014236811),(762,371),(763,30239925518358),(772,9335043406478376927403),(778,58827899101234),(785,563013732679770189),(786,503638508511097502809358146676074482122792),(787,14905473674646081077292),(788,61147003124512628533347499552801423432),(795,1058458625931436205),(798,1121528812594897041),(799,9335151492319476555933),(800,9335174029561348718773),(801,1044962122311057585),(804,4612231017211802509372),(805,68723436568618),(806,1657386792527921200),(807,1657386792527921232),(808,1657386792527724592),(809,1657386792259289136),(810,1040455773166624950),(814,12215058576),(818,1441218405239021600),(820,86446239720617418101612566),(822,47834259308566),(824,134705409843314),(825,93699794620288599509483542),(826,1121514518809403545),(827,124808731189362),(828,616564568016476080483823935602),(829,134155586650226),(830,134154512908402),(831,7969961830324536705174),(832,124258908258418),(837,9187451444438664429682),(839,36272091640008665385730100),(840,931043344219167655751412285492),(841,9335137998015013953709),(842,139104933027954),(843,136905641074802),(844,136905640812658),(845,139104664330354),(846,139104664068210),(850,9335137989766931775669),(851,9150688572223633391731),(852,1117027411990839411),(853,1135041810500321395),(854,9298276030114096889970),(856,4464621021529240764433),(857,1693419988130267224),(858,1693419988130267192),(859,1693419988130136120),(860,1693419987324829752),(862,1139547611097399374),(863,9187446934790850691186),(864,9335137998013873062076),(870,132505983983792),(873,986406526565662867),(874,37783175023969513712836634),(875,1121528812863619241),(876,1711436585663037500),(877,1711436585662906428),(878,1711436585126035516),(879,563012083009683516),(880,247724370334834713),(881,8560329705974331482318),(888,1139531116543705242),(889,121510330515570),(890,118210990121095),(891,4612194957624229470234),(892,9187559539076192723097),(893,544997684231733304),(894,72846488431799449416040480),(895,175929444237344),(896,213856219643910),(897,1035945575932575878),(898,216055242899462),(899,218254266155014),(900,213308745809960),(901,34456525915544702910005266),(902,222652312666118),(903,224851335921670),(904,224853617901608),(905,1896072624640409638),(906,11807033199947459985440),(907,3514655),(908,3547451),(909,995413729444282515),(913,62129386946608),(916,3547417),(917,34456525915544701768908806),(918,995415378846400626),(919,3416349),(920,3383583),(923,1121530462063755417),(924,17594266632214),(927,3318049),(928,216057524879400),(929,218256548134952),(930,220455571390504),(931,3187043),(932,3187015),(933,120960977133715),(934,747746613439941906456316837930),(935,1053936331586150541),(936,3186987),(937,3252585),(940,777520040665260331767880409137),(941,1441220604194979857),(942,4612203994514123972650),(943,3481903),(944,3547439),(945,34456378341592113233592338),(948,1697887849535553558),(949,563012631691485213),(950,8670893046035924484235),(953,3547447),(954,1040450824827379878),(955,3383611),(956,9187523502030756167737),(957,76171514199765411257778348),(959,9187514494833447780466),(960,716158662482206859),(961,138554573144173),(962,1441220604195176496),(966,128107534688406),(967,3547457),(968,3252597),(969,3099395317538511470598),(970,218258695880776),(971,3285347),(972,222656742391880),(973,224306009833544),(974,3318087),(976,3318109),(978,10551929453568162258970),(979,32039633624114613744893962),(980,269898132273184108093777444874),(982,10994750418568285085706),(983,48384350765078),(984,36573843362474465589395478),(985,3514703),(986,27506272503542194532073478),(987,3187027),(988,1010262439420710375717817466898),(989,3383639),(990,3449175),(991,63779392602162),(992,3514711),(995,3383643),(996,65893319727128563497033750),(997,104584701379487241093767187),(998,1085497266461343889),(999,3514715),(1001,1824024375511933004),(1002,1657439569421631536),(1003,986403780672577675),(1004,4612231017761558331496),(1005,1040449725651345608),(1008,4422025850815033419321468602466320),(1009,7674534665130150518817),(1010,3449191),(1011,428),(1012,72845344589573134576918664),(1013,986406526230118514),(1016,64987548262639410370298007),(1019,1139531115805253786),(1020,136904768463029),(1021,116008879734918),(1022,10551803340134145040406),(1023,75264635322574959376261330),(1024,16107610289),(1026,13356510121307381817403),(1029,8523368657784718033010),(1031,1302586),(1032,544997684231667760),(1033,69823436044573510108233867),(1035,65289669010057027776749704),(1036,58830449360938),(1037,1630433372470599739),(1038,1396146674501820438),(1039,9335174009766783688818),(1040,7583760416),(1041,9335169526511208890573),(1045,1966129),(1047,3449209),(1048,4169216392477416931360),(1049,563012083009585200),(1050,977399330801057999),(1052,563016481593065532),(1053,26296202859679909463449626),(1054,1040451924674601105),(1055,1044962120432033961),(1056,3383667),(1057,8080619774019407945867),(1058,420),(1059,424),(1060,4243215057748501389391),(1061,11585118278274758623263),(1063,9335174026808475754610),(1068,108208048433055081740124230),(1078,1080966169043075104),(1080,963870386419859479),(1089,777497073694674804765800972314),(1090,8043618172539943247899),(1092,413),(1093,38884340902563838286378503979757985814),(1097,8855274911783164182576),(1113,8486213926214093299735),(1136,8043744286519219970071),(1138,164378196393990),(1139,9150548914448917741590),(1140,13873068568094002561140),(1141,9335038901779036323954),(1142,1049465171377447046),(1143,121510196109427),(1153,1121525515335147634),(1165,68312352552513623454531698),(1167,986407080079966322),(1168,14832836817),(1169,13893189833),(1170,126453501706271),(1171,1139531115805270173),(1172,68457757101329665834318438384343318600),(1173,127008023109834),(1174,136354877808745),(1175,68722698223645),(1176,10551947470165694996502),(1177,129206509478033),(1178,571994494623927941041799487623),(1179,75264524642086874934255731),(1180,132505178595344),(1181,102260688543771),(1182,1058473471284658290),(1183,936862529195171882),(1184,119311441690777),(1185,1135039612953682121),(1186,13872496542763753201752),(1187,34456525915544702910005271),(1188,3088695),(1189,66528238829624),(1190,3099395317540793450536),(1191,3481959),(1192,517972787932479526),(1193,66527433523256),(1194,544999334170386520),(1195,1058466873409683663),(1196,968389932254576791),(1197,74962256293718162583183475),(1198,118211393175687),(1199,119311240405195),(1200,119311240388806),(1201,13893214406),(1202,118211460325511),(1203,116562259992721),(1204,529902115288971275458982273057),(1205,3547423),(1206,1360143716006101034),(1207,37480722275687667310362664),(1208,175929444204576),(1209,409868250168680467),(1210,1080966175620202557),(1211,13208918209852317950050),(1212,954876934013632657),(1213,968386083359498375),(1214,1035947225669755014),(1215,120410416398475),(1216,8117481711128026448011),(1217,10604380193),(1218,842271545871089778),(1219,1396182408629731366),(1220,4464634531228745654297),(1221,9298276030114432434290),(1222,1657391190910009385),(1223,118211527385238),(1224,98416425255046),(1225,8892366588004559020166),(1226,837771247731761298),(1227,34456636623030742931537938),(1228,127243907139973097386860582),(1229,1139543212648366288),(1230,963870386017198219),(1231,563012083009781840),(1232,191870416814152),(1233,1121523864993988761),(1234,1139547609016713330),(1235,1139543212648317130),(1236,1139531115805499549),(1237,33853797224871843798065196),(1238,3449143),(1239,1035949424760234190),(1240,5111783787106199814651092227203186),(1241,120407060603014),(1242,995414829023428760),(1243,3416379),(1244,37781108803955435071840278),(1246,707150362641645626),(1247,102814874558598),(1248,1040449725382910154),(1249,1139531116141191322),(1251,1396217593001721878),(1253,37783174879837282938126358),(1254,986403230916870298),(1255,10604478497),(1256,16926990787607296603275286),(1257,1292580927314640918),(1259,76171514199766513923932342),(1260,7896026205551691227270),(1261,139103053766856),(1262,3416445),(1264,16644489273),(1265,213310893555784),(1266,1139547609419415666),(1267,1017931727581429874),(1268,1040455773166624934),(1269,1139547610090455154),(1270,1062978720179241074),(1271,3416411),(1272,127008023118031),(1273,968390482010407057),(1274,1139543210634641553),(1275,1139547610493419634),(1276,596758131850837821648973447282),(1277,9335137993614417010803),(1278,990912328639283339),(1279,8486484121853924925523),(1280,138550948626493),(1281,1035930179346415677),(1282,13208413754460270542886),(1284,8633787858466026315806),(1285,128658296430691),(1286,8338874179505261527154),(1287,119857236664347),(1288,75264524660127115389829327),(1289,972895731307700371),(1290,118211795427475),(1291,132505111175335),(1293,75264524642103368145567896),(1294,3481969),(1295,28723617905),(1296,138553096110173),(1297,72846304000435343800713352),(1300,1135039063399211180),(1301,1080990366620844071),(1302,127007553347719),(1303,8634058125027915120778),(1305,120410080493651),(1306,3449203),(1307,136351858475181),(1308,101716705247376),(1309,126456253825191),(1310,1035947773277192231),(1311,75264524642104469267742834),(1312,1053968764360261670),(1313,1121528814205796553),(1314,17833685210871661313736710),(1315,1918659564040838266886),(1316,3947837442596651810822),(1317,9298275992726473170974),(1318,3416435),(1319,121510397894811),(1320,1117021357562339383),(1321,114363102060679),(1322,120407194820742),(1323,1053962173465280650),(1324,1396172513092231218),(1325,136349642858551),(1326,1117021362931564587),(1327,8670960626971792859293),(1328,132505379938511),(1329,132505044328583),(1330,1612345298024710199),(1331,37782916774041237999403034),(1332,120410416431258),(1333,129206509420683),(1334,129207784136843),(1335,129207314800838),(1336,8080637785666051260531),(1337,96723216208173269390852128),(1338,1139543212648317098),(1339,856711332602670283501880361034),(1340,111834973357709642949214290),(1341,102262299353139),(1342,10552501410720838311962),(1343,1139544862318485724),(1345,1139531116342493384),(1346,986406529451647123),(1347,1117027412326383731),(1348,8486470663288824971398),(1349,1017933926738837618),(1350,1179679),(1351,1294480),(1352,139102986403957),(1353,990912327095312498),(1354,3481963),(1355,104576031409769848825667615),(1356,139104060407989),(1358,13355929156955451023419),(1359,8523413693780991590534),(1360,3984978645767349035034),(1361,139104597278829),(1362,3416427),(1364,1103499570611110003),(1365,132505044328646),(1366,129207784546474),(1367,416),(1370,1139543212648366256),(1371,1058466323049865370),(1373,16107307057),(1375,2170366398229017461856369264246802),(1376,15435489319),(1377,986406529451376754),(1378,1657393389933256784),(1379,968390482010407111),(1380,36574286156372784414244886),(1381,747734221765796387574675292166),(1382,64079894509589725363404936),(1383,8154447284910453022918),(1384,1085485721589465289),(1385,1666447868322136114),(1386,9150670557827942711496),(1387,139102785249468),(1388,11437526291493953937430),(1389,9335151499467107565724),(1390,13825720464),(1391,986402131471908998),(1392,111611974221965),(1393,3837386676579871416342),(1394,9298280537014675341427),(1395,114363102093451),(1396,1053944579600334891),(1397,3948067152569081397327),(1398,136903694032953),(1400,9187577558973267247304),(1401,1121515066820534441),(1402,14564319433),(1403,1135043461982617789),(1405,66524144861216),(1406,139104060407869),(1407,4026925088),(1408,8117553800061971415155),(1409,14027448369),(1410,986407080079573106),(1411,1139539913039519931),(1412,124259646742642),(1413,1017933926604423282),(1414,1058466322915647686),(1415,136905573990569),(1416,118211594494102),(1417,1040455772025569414),(1418,100065222246431),(1419,120410617782426),(1420,75264635128894884081246356),(1422,563016481593032760),(1423,50583642456090),(1426,136355548422176),(1427,8634067138824709456076),(1428,9335174018562608398450),(1430,1441220603993653277),(1431,1121528814205796521),(1432,73752592532275843088703636),(1433,13356005721448725102666),(1434,129204025663563),(1436,1121528813870252208),(1437,1085494517682487497),(1438,1058472919313989746),(1439,1040449725517127830),(1440,13960339531),(1441,32039965665507386935296006),(1442,1139539913509396685),(1443,1139539913509298381),(1444,69521389070625237620080840),(1445,13208332681419566997559),(1446,1085494518957400233),(1447,409860003831472150),(1448,30790016974870),(1449,127006882013353),(1450,972895731106373811),(1451,8744553896798023278624),(1452,463919145969901590),(1453,6863008549520195027115),(1454,544983387359035417),(1455,32438948806682),(1456,1058473471284396146),(1457,1058459725509836934),(1458,1504253408134668358),(1459,8154429267762761384050),(1460,118761685926023),(1461,113812741693515),(1462,517946396431826966),(1463,8486475169637500305608),(1464,1121528812863414441),(1465,71032915289033846801662066),(1466,13208413754460270772294),(1467,1121523315976634537),(1468,63779392733266),(1469,1121523315976364201),(1470,1121520564311597170),(1471,71032952232058840738758770),(1472,68722698215453),(1473,1040455772629557383),(1474,1121530463808970968),(1475,129206576603275),(1476,13892198475),(1477,1139547610761887858),(1478,129206576603341),(1479,1612345298024710151),(1480,1121511768218574962),(1481,75263639121825537983979703),(1482,4462655047742924050855373231497355),(1483,12765561280205473407007),(1484,74961333870937287085834423),(1485,9298276030116244635762),(1486,1116994974383554617),(1487,132506923425997),(1488,1121528814138679501),(1489,1121530461929537689),(1490,15436529703),(1491,11437373169657520209951),(1492,12617969311018801094687),(1493,73752592536779443454320793),(1494,1139540462795399282),(1495,8707921672962785788108),(1497,86441553801710807428620317),(1498,1040450275608510671),(1499,1121528814205984976),(1500,10470006845),(1501,8855419042361449373723),(1502,124259109585010),(1503,9298244509318241714380),(1504,9335151511563212128460),(1505,224858516987944),(1506,9187564043225643262066),(1507,1139547608681250930),(1508,68727060520992),(1509,7600896314770914394139),(1510,119861331779735),(1511,517972787932512298),(1512,4206335084793312657414),(1513,72846488431799447536992288),(1514,186368428949510),(1515,62871706681335235315171473),(1516,3221569574),(1517,32989308600346),(1518,1085496717980688557),(1519,936836693155217457),(1520,76473450461721297466007696),(1521,562999985160060959),(1522,1085497818096238760),(1523,33853944816850376856051752),(1524,517946396431958042),(1525,579425459663930110651060027592),(1526,995415378779332754),(1527,9298240006267967611082),(1528,76171182131349938308202610),(1529,9298240006267967471818),(1530,1139547609419292786),(1531,76473450479738995181469900),(1532,33853944816845430664527916),(1533,9335174030111171772494),(1534,1558361475654434842),(1535,846853145309220564801958363154),(1536,129207314800711),(1537,8855491084563197567006),(1538,76473745650166570851860680),(1539,9335174027361318961352),(1540,76171182131347190535807180),(1541,66528037232672),(1543,1139539913509404845),(1544,1139543212648267957),(1545,9335169523761758765171),(1546,544757697290793403921059741836),(1547,146093548989188213655050731526),(1548,76473450479738995382894798),(1549,13356357008817132494890),(1550,931039717331005828323848421448),(1551,972895731106177177),(1552,139103053611165),(1553,76473450484245341574242449),(1554,87971601760283),(1555,1666456664415027250),(1556,13577366650333038239821),(1557,37480832969660159670714408),(1558,9335169523761758806131),(1559,8043753311868605218931),(1560,8523377665534265466995),(1561,9335137998014544224463),(1562,1058470171944542347),(1564,923349534779777160),(1565,9187537021627811831922),(1566,972895730301067417),(1567,1040450275608436886),(1568,8707921672962785788105),(1569,8892389116448459006066),(1570,65289410557456870878118033),(1572,7583793184),(1573,76171477279255118197964914),(1574,968361891486449817),(1575,65289927079803932852248712),(1576,1062978720179503218),(1577,931043344219167655751412547668),(1578,1139534964968824946),(1579,1139534962686836850),(1580,1139534962821079154),(1581,1139543212648169641),(1582,517946946456313882),(1583,9335137998015349203089),(1584,1058466873409265803),(1585,1058466873409249419),(1587,127558852591715),(1588,1085496717980950733),(1589,968389381894381703),(1590,9335137998015349202993),(1591,1630361895557636173),(1592,7464223873909382567510261274902572),(1593,9187464955233519591538),(1594,8707921659766699933834),(1595,8670956121169920614514),(1596,8892371075658583056529),(1597,127008761258150),(1598,1139540462862295195),(1599,1139539913509134509),(1600,563013732679901276),(1601,1040450275608019079),(1602,9335137998014275797193),(1603,1139543212648243401),(1604,1139534963089514610),(1605,56826413324833400894414988),(1606,1657463217445486696),(1607,63475173277808086433841299),(1608,8117553798412569755763),(1609,86446239720610821031845910),(1610,3758358545),(1611,1845914700889494800027447644577810),(1612,1441220608355901472),(1613,1135044009322422387),(1614,76171182131347189529133243),(1615,1103501769634365555),(1616,9298244509318174605513),(1617,118761684885527),(1618,1666466566462398514),(1619,9335169526510537777267),(1620,131955220398129),(1621,9187460449436949430387),(1622,121510733349021),(1623,1040450275608092807),(1625,1044962122311057576),(1626,1139544862318362829),(1627,1085496718383489169),(1628,1657391190910009447),(1629,1085496717980852429),(1630,1121528814004502732),(1631,136903762043084),(1632,8670987640872774353051),(1633,1121523315976560841),(1634,8560329705974532849870),(1635,136903761952921),(1636,9298280537015010918515),(1637,76171514199764863985320051),(1638,9298280541962477576307),(1639,1441220604195176480),(1640,990912325082046578),(1641,1441220604195110944),(1642,1062978718434410635),(1643,1139547610493149365),(1644,1139544860908806325),(1645,1139547609687875765),(1646,1441218404903288849),(1647,8117409652433872838689),(1648,1612416766616059942),(1649,108208048433055081739894822),(1650,1121515066753458290),(1651,224308023312483),(1652,792720405232156705),(1653,1139539913106366621),(1655,1121524965713928361),(1656,8634058128326718439562),(1657,65288746528717261354746001),(1658,97318256050320),(1659,623997044287575774020696080499),(1660,9187564043223428407410),(1661,1017933924591100018),(1662,9335174027361318928498),(1664,8486470661086043594866),(1665,166033839439910),(1666,75264524660120517112094834),(1667,130306826453197),(1668,9335174018015335997554),(1669,6494033124652764766344),(1671,1121511768487010418),(1673,1085496716772851885),(1674,76473745654661923538010226),(1675,113804889907271),(1676,8523413693781327339702),(1677,129207314809039),(1678,1139547610761625714),(1679,1044962122311327951),(1680,1058466323519627468),(1681,114363102445643),(1682,8634112154473641828406),(1683,7637875372410832879761),(1684,1058462474557808840),(1685,164380478373928),(1686,1121515068766748853),(1687,9335174029561080512725),(1688,13893156939),(1689,256733219595214866),(1690,1035945575932190859),(1691,986399382491603098),(1692,9187460451637516640371),(1693,9335169526511544508630),(1694,14020088512500852293692),(1695,130300517253179),(1697,34456489031063754745643026),(1698,74962293209728157436477647),(1699,1121515618656968902),(1700,121510599155912),(1701,1121520566325100658),(1702,9298244509318241714383),(1703,986399381619105906),(1704,9298244509318241714379),(1705,9187564043225576104141),(1706,130306088231117),(1707,1058460275534569670),(1708,76171514199766512648708300),(1709,8634044614227690414194),(1710,8855256894083166822423),(1711,1139543212648243404),(1712,1121528812326559913),(1713,9335038907277064642675),(1714,136354006221005),(1715,86441553801713007995387935),(1716,132505581248713),(1717,76473745632143375913828466),(1718,116562125701265),(1719,132505044304017),(1720,121510196502728),(1721,132505849684173),(1722,8670987648570161209459),(1723,130304208887976),(1724,1139547609620979900),(1725,1139543212715114672),(1726,981904029939548275),(1727,1139531116678127770),(1728,6368825186185023938097789209231366),(1729,1040449725315375251),(1730,9150666051479267909830),(1731,1121523315305160857),(1732,1414162721406165018),(1733,130306356666570),(1734,1121530463137489065),(1735,626472622134709627167352127603),(1736,114363102470279),(1737,517963990832963606),(1738,720663362091008147),(1739,13208386729564038815782),(1740,97863179329587),(1741,1139531116543623282),(1742,9335174015815440072885),(1743,69953138594112420575669741950050074664),(1744,9335038905074752634913),(1745,9335174031760506552529),(1746,1139547610090717298),(1747,1121515066619011186),(1748,8523382168583667310797),(1749,1085495068377948360),(1750,9335169526510470668403),(1751,8117283551094550700171),(1752,1053963273782313099),(1753,9335137985368885264541),(1754,76171514199764863649734771),(1755,111611974123661),(1756,66496823744058005491163275),(1757,1116992773749678110),(1758,116008611299462),(1759,116009685147786),(1761,32038674276311596202786826),(1762,136351656902713),(1763,1058472919582457970),(1764,70730204169238078947467402),(1765,119311173279942),(1766,720663362091008139),(1767,118211392749703),(1768,113261911916575),(1769,129207314800794),(1770,26038665265),(1771,1824007878944710662),(1772,13429788193594314203180),(1773,27112407089),(1774,119310904795334),(1775,124259378307186),(1776,1058472920589369458),(1777,981904030141407378),(1778,129206643695786),(1779,3911061066183835009030),(1780,120960977551507),(1781,4462667441652123926058495919726737),(1782,1139544860908757149),(1783,1139540462124204220),(1784,7674741838960152158348),(1785,128107668996300),(1786,109412029908202684592807978),(1787,1121520564580032626),(1789,1040448076048335047),(1790,76473081472792229632860314),(1791,119311441510457),(1792,990912328102027403),(1794,626472924366146531271154008233),(1795,8670960626972531286130),(1796,117112015798416),(1797,1121523315372531878),(1798,1139531116342476954),(1799,118209782145162),(1800,65288783381671362860073107),(1801,4464621020979418177569),(1802,1630433364417462314),(1803,819742001720664094),(1804,1121523865061097589),(1805,1302582),(1806,98531328466168114862940166),(1807,8523382168580378509426),(1808,1053962173599563979),(1809,623994324019996184319509495980),(1810,8855486620552029077654),(1813,124257230561394),(1814,968387729405657226),(1815,11437499272096421175334),(1816,13577348635934797389872),(1818,1085494518957547689),(1819,1085466478122467473),(1820,132503232192657),(1821,623988277582909994478114914452),(1822,1121528814205984944),(1823,1139547610761617589),(1824,1139544862318485692),(1825,1693488158186733624),(1826,132505379938449),(1827,990912328639144093),(1828,8043708259925788049435),(1829,9187460452737296728210),(1830,1630362445917470779),(1831,9335137998015416565948),(1832,74962256293718161576345773),(1833,1121525514999603314),(1834,1121524415823773900),(1835,8043694749126906568850),(1837,9150548930945954291766),(1838,1117024664621293736),(1839,136349643120727),(1840,136353804386393),(1841,8597218685024632193230),(1842,963857191877664907),(1843,1360118426768850985),(1844,8006823787224095662220),(1845,1017931725836279922),(1846,34456525938062699905761286),(1847,7969822190145161461783),(1848,65288783476248604570755208),(1849,119311374590104),(1850,1121528814205788361),(1851,981899631557959818),(1852,569518312461471699435135221875),(1853,6287829244992428595538186706436102),(1854,9150666051479267508390),(1855,9298276032309361516649),(1856,8892267487368991449233),(1857,1062978719843827884),(1858,8117414156033902870561),(1859,129207314800841),(1860,9298240006267967209642),(1861,9150666053128802877545),(1862,9335151500564874297500),(1863,1058472370632253579),(1864,13872514559911175979064),(1865,13355924648408021327914),(1866,128103306305670),(1867,9335169526508390031475),(1868,8154447287659701821638),(1869,1135041810433212531),(1870,7626810007714714941075601494573086),(1871,1099002568590942322),(1872,986407080079450226),(1873,990912328102273181),(1874,1058466323049701515),(1875,9335169523759611019379),(1876,995413729243398294),(1877,1139547609755197624),(1878,136903225057464),(1879,120410617364555),(1880,8523382168583599734931),(1881,8486430102296889712670),(1882,11437499272096421175318),(1883,1117024661197946937),(1884,1035941176207327271),(1885,927827290380279867),(1886,9187564043226314096808),(1887,76473450479738995181469876),(1888,1139547610493157490),(1889,119860592730187),(1890,7305743912039919829127),(1891,1139547609687761010),(1892,9335174030110903435477),(1893,128653464830058),(1894,11806479223651947700256),(1895,1053929183887450155),(1896,1121528813870252205),(1897,1117019163639873575),(1899,1085495067438088337),(1900,1049459124130234482),(1901,986406529921523826),(1902,11437373169657520111647),(1903,8338896712343852466290),(1904,1687583),(1905,1687696),(1906,1687710),(1907,64986551913254707258335368),(1908,11437373171306787553299),(1909,1819518574713471015),(1910,968358042658816138),(1911,118207768879242),(1912,64987289796530653948436616),(1913,64987511238522682488291475),(1914,5111707026057354508643886771110033),(1915,981902374229180438),(1916,131953811923116),(1917,8855373998671816433804),(1918,1121498024121827481),(1919,136901614207129),(1920,9187564045425672847533),(1921,1139531664151781490),(1922,1067467472507240593),(1923,12618036865563303231567),(1924,129207314800721),(1925,91284894117785883143143462),(1926,108208048306936699987476518),(1927,139100906021032),(1928,1053955568677117978),(1929,7674606734820158611592),(1930,76473598062703732787036274),(1931,1067482319538487503),(1932,517973337956999210),(1933,1058466873409659027),(1934,432),(1935,32989308665882),(1936,1040450275608486038),(1937,1085487920612253835),(1938,1139547609687883890),(1939,4239479217460481894408915371786376),(1940,1121530463808970936),(1941,1067482318263410859),(1942,94016633266226),(1944,1139539912234213546),(1945,1085496716705767594),(1946,1085496717511073962),(1947,8338910223695174844530),(1948,1067482319001608397),(1949,9335174000970690699378),(1950,9335110974215340597362),(1951,1751930493697449994),(1952,1058470170803470504),(1953,986402131270672523),(1954,9335174030110097776754),(1955,113812943544455),(1956,9335174026812368273522),(1957,9150404802557564420126),(1958,139102986346675),(1959,66498926925102680015872140),(1960,1058472919582482546),(1962,13872496542763753201720),(1963,626472923849565622568469332082),(1964,1017931725567844466),(1965,11437229051169768464411),(1966,1139528917520367730),(1967,265742618007527463),(1968,1139543212782420168),(1969,9335174032310597722319),(1970,61479310120983581885907971940762877992),(1971,76473708761182573218447475),(1972,13355951674954057474093),(1973,1085497268072161446),(1974,8195009592078595304595239553302568),(1976,27179343890),(1977,14316033520725496619046),(1978,950361788171845811),(1980,1139527816330846322),(1981,1139543212648169648),(1982,4482848325663525781442146834940040),(1983,234211372563685394),(1984,8855473096552094556231),(1985,1058470171944542394),(1986,129206173704365),(1987,4612231016110881308731),(1988,1414189110893436978),(1989,6368958884011645846577117779017768),(1990,68723436552224),(1992,111829881547431942942285874),(1993,8486322015906839584791),(1994,8043748803866770071667),(1995,8670956116773820227699),(1996,8080642278820318175346),(1997,1085497268072161425),(1998,13429788193594314154028),(1999,1085494517279621265),(2000,4462667441651496664702395689869452),(2001,124255217016946),(2002,8276139231400080858972935762116627),(2003,1121523314298642585),(2005,7261399777570449922909246547361830),(2006,28590590910482),(2007,990912328974811250),(2008,65288746582760457151651976),(2009,65289705903524282327285908),(2010,1116992773615460380),(2011,75264303281175584350568562),(2012,1085494517682217105),(2013,9187537018878160076914),(2014,69823546729544850863652978),(2015,1121528813870096557),(2016,131951999713392),(2017,222657211785243),(2018,136353267253279),(2019,9187577548526832779416),(2020,1121528812259319953),(2021,113261912768566),(2022,72846304000435343800713398),(2023,1121530462130839705),(2024,1139547609419391129),(2025,819734302857355287),(2026,76473745587107379573063794),(2027,8707921672962383143112),(2028,14462706763836066160646),(2029,517964540790104090),(2031,1116992772810154000),(2033,131955221053552),(2034,131951059501088),(2035,1085485721925050569),(2036,381),(2037,76171514199764863985188979),(2038,31435871731116144759070751),(2040,9335174016363585175666),(2041,1121528813870317752),(2042,225330477396380492665574211590),(2043,11843201539279130247199),(2044,1121498023584923801),(2045,7674768860558251925640),(2046,12027736552154121953286),(2047,76472675437228434505547921),(2048,50031738830877),(2049,8892262983769364078737),(2050,58827831918618),(2051,8043618185727237677083),(2052,7674750846159474008204),(2053,66498483964537087903039633),(2054,58827899101210),(2055,321263112565330333312722423503567937839244),(2056,66196547657538609962229900),(2058,76472675473257231524511897),(2059,1085494517749383337),(2061,297140974715045566830726447156),(2062,1117024664621220021),(2063,1085481323140030609),(2064,7674566196924947456136),(2065,76473745564587181741637746),(2066,32989040082969),(2067,1117005969499996217),(2068,1121530463137374361),(2069,1139514621117661341),(2070,139100905865373),(2071,75263491412736369298186390),(2072,1139540462795194525),(2073,111829881506892948957519927),(2074,1058472916428152946),(2075,75264635300050911911919730),(2076,1824007880823758854),(2077,9335110971468507898056),(2078,202317723697232),(2079,98967926169768),(2080,9150296712869919252510),(2081,13208386729564038815799),(2082,126454441230415),(2083,74962256293718160368271494),(2084,968391028141899890),(2085,8080642293117458972786),(2086,465519862336850895076083253388),(2087,126457662455839),(2088,563008781253271600),(2089,9335137998015013798060),(2090,8154384211972057038987),(2091,9298140900131283918875),(2094,1058466323519627465),(2095,136354006147224),(2096,1116992773346951200),(2097,1135035761441079339),(2098,1058470170803527819),(2099,9187564044872695849074),(2100,70730646787462470421659686),(2101,1819516375354712104),(2102,8670987641972487307402),(2103,4206100871776380903442),(2104,896339319089276680710371368990),(2105,12765664862997775466522),(2107,108203325485551235583762470),(2108,886435798775119776134854410298),(2109,53198934889711963091337350),(2110,15052930516600733884422),(2111,990463861641951598581708652594),(2112,114363102224523),(2113,517946396499173398),(2114,932356187030601873),(2115,76472638732920062094139546),(2116,55616380669045303061651592),(2117,626446022704158281875865084041),(2118,517972784979566618),(2119,56825306493165181198278796),(2120,1139531116342124698),(2121,92487031332919954129707026),(2122,134698295296056),(2123,76473708761179823500034248),(2124,7748434218219788238904),(2125,1035945575932018763),(2126,9335137998015013822650),(2127,132505379922118),(2128,569517102945257196904988704902),(2129,9150638968851158327395),(2130,282266651374322594358569009170),(2131,8634112156672665083962),(2132,1139540462861156384),(2133,1085496716705276043),(2134,995415378242396298),(2135,132505043869767),(2136,11142315362309506523184),(2137,9335110967620351402099),(2138,124802355322962),(2140,72846488553444473883279498),(2142,8892272009661792043039),(2143,321),(2144,65289853522512868277403784),(2145,7453326872378002735243),(2146,4026990640),(2147,1049465170840576134),(2148,1098993768202395762),(2149,104576326557677776622018591),(2150,9298240006267967611085),(2151,11437526324480443850790),(2153,8670960626972464095346),(2155,136355549855824),(2156,534854175943384603354314457224),(2157,856730678146176996341057290266),(2159,136351656050720),(2161,34456378341592113233592343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26040f280710fc1 0x38421184431116 0x228c7328969095a 0xeac26d84f917da) (w 0x123c05e87f1023e 0x36e208fc11f12fe 0x19b447147e183ca 0x14841e980e1095a)) (q (w 0x218208fc11f0fe3 0x222e429885f2086 0x241a358c6b110b9 0x23f42cf8b331782) (w 0x2abc552890111fe 0x128c4b384f70996 0x294c4b18a6f151e 0x8424785590846))) (q (q (w 0x24d408f80bd024e 0x2f40938021003e 0x108c3e44969823e 0x2054551864e8f93) (w 0x22244948550902b 0x1ec429888150f9e 0x241447e8901125a 0x1b3c15988f113c2)) (q (w 0x17ec27b84e301c2 0xf3c226801f167a 0x123c211800509b6 0x106c52984910042) (w 0x378c5f684e1151e 0x2f409388e312d2 0x3fd240ac4ad023e 0x155c298857102c6)))) (q (q (q (w 0x1f043e785150aa2 0x24144808907143e 0x2bc447180e111e2 0x113459e88a3102a) (w 0x14256848f0846 0x1384010801f001a 0x13dc27183cf079a 0x2a3c6f1841b09b6)) (q (w 0x47c05e812712d2 0x131c2908d6c8837 0x3bb240aca8f0836 0x2212494c41b017a) (w 0x1ce40a9837d0362 0x107c23881f705ba 0x6c62d5860f1d12 0x3c743b98a3d0ce5))) (q (q (w 0xa6415d81f08ce7 0x25b46eb8f5b053a 0x19cc45b8901174a 0x3c7439c87610ee6) (w 0x91447e800d01c2 0x13d427c80e10362 0x2594251851d185e 0x4744518521151e)) (q (w 0x205405e811f1252 0x2c0c39141b18836 0x17242e684911202 0x25942518dbf0362) (w 0x47c494811d151e 0x6c620d8521017a 0x34bc4f486050dc9 0x241419a88208ce7))))) (q (q (q (q (w 0x22dc480896990ea 0x128c24781b10ce6 0x47c494811d12ca 0x30bc27a80bd193e) (w 0x106c28e8521102a 0x155a0d8cdbf151e 0x74a339c7e70f9e 0x148453581b11252)) (q (w 0x106c2908a6f0836 0x20564ac841a8363 0x17345bc8e1910c9 0x2184445859f20ee) (w 0x81442287e500e2 0x3c743b98205138e 0x3847e08925162a 0x36fc4f4851d095a))) (q (q (w 0x6c42d688150882 0x427c20d84d1023e 0x35b420d84c50a42 0x249620d84c50a42) (w 0x1a0c6018bc11159 0x2a945318b790bfa 0x2c4528aaf1412 0x36fc4f48925114e)) (q (w 0x1564219844107a2 0x13142d688150846 0x106c05e84ad09a2 0x148452b48158362) (w 0x7c54f821a924b 0x106c0d885ad023e 0x7244c089ce8437 0x324c3f086689253)))) (q (q (q (w 0x25664c0848e8cd3 0x22144bfcb6d118d 0x19a40e488b712b2 0x4743f387170b1a) (w 0x2f445180e1000a 0x148461784f509f2 0x47c20d88150a3a 0x14846788c2e8b1b)) (q (w 0x6c4334c41b0a3a 0x19a22c6c8150b1a 0x1ce2334c1b1102a 0x1b247ef4885941e) (w 0x222c09d83150b9a 0x1f844ac8b15092e 0x1ce40a98071110a 0x21143b987e519be))) (q (q (w 0x19a4002811d1e3a 0x13d410d89e90b1a 0x30bc64f85ad09f2 0x147408f80bd01c2) (w 0x6c420d88150a42 0x125c73d413b9146 0xf458a807100f6 0x1f84546421b86b2)) (q (w 0x1408e88a302ee 0x86a2c6c0bd023e 0x86e78e87390ee6 0x10640a882310429) (w 0x1234002880b1026 0x16346b6821b03d2 0x131c451851d01c2 0x47420d85210276)))))) (q (q (q (q (q (w 0x7a605e811f000a 0x369c10a8e5d0b91 0x35b40fa821b091a 0x131c2f8800501be) (w 0x10661bf8fe481bf 0x6bc0308db7091d 0x5dc26385f10832 0x1844b3902080c3)) (q (w 0x7a409a813701be 0x228c290851d01c2 0x47420d813b098e 0x18605e811f000a) (w 0x16c0f290091ae1 0xdf206fc96712f2 0x24ac0d280550cee 0x119c2c383a10436))) (q (q (w 0x37c0bb84c7091a 0x119c24240df898e 0x18406f8589086e 0x131c451881501c2) (w 0x47420d85210276 0x18605e811f000a 0x123a06fc1372041 0x38403084ad0f92)) (q (w 0x106c29088a3102a 0x131c4b3898280c3 0x186030841b0276 0x10dc027900907a1) (w 0x184246404f92f2 0x13a030c41b0a42 0x6c4492404f92ce 0x18620d8061102a)))) (q (q (q (w 0x208208fca6114a5 0x146209ac8a91b76 0x2f6439187c10b66 0x23f4150824f0fce) (w 0x4ee48088ff118e 0x136c1e684f715e1 0x1820d2c0bd179a 0x186475341b1875e)) (q (w 0x21c22e82cd120e 0x1641c28b2d032a 0x1c743cd80cd0052 0x1c4418387210eca) (w 0xadc05087450e82 0xbc420480c709e2 0xc4c114837f04de 0x1c5433281330262))) (q (q (w 0x1a0c3c787290ee6 0x26243d887c30f76 0x397c1aa89050a2a 0x21d419784ad01c2) (w 0x1424091800d116e 0x1af45e04029817a 0x358c2ac843f09e6 0x16623a84e109ba)) (q (w 0x11d408f84f30d79 0x2862ac8bec810f 0x2f0202ccaa900b1 0x1b946f18463087e) (w 0x21c02c86950566 0x16605e80a1120e 0x47c26589cb101d 0x18407088211202))))) (q (q (q (q (w 0x16602c81b1116e 0x2cf452982f70349 0x138426d83cf089a 0x7c010802900b2) (w 0x2f42848123133a 0x6c445b832f0846 0xbdc246402990ea 0x148402cc8211202)) (q (w 0x21d4197802911c6 0x39a014c1b1116e 0x10cc26d4087865e 0x56c2ab40c7879e) (w 0x336478888d118e 0xa408480bd16c5 0x1f3c066411f80c2 0x70c4c080cd8fce))) (q (q (w 0x136c22684f9075a 0x31c0508423095a 0x2f403080290216 0xa40848adf023e) (w 0x29a2014c061017a 0x238a050c061038a 0x3841e985210a32 0x1fc424740c7895a)) (q (w 0x1f0406340298052 0x47e1e9866c818f 0x172c27085a70899 0x45c6df80bd126a) (w 0x36f40108963091e 0x2bc4473412380c2 0x136c1e681db0946 0x16ac2d4867114de)))) (q (q (q (w 0x3982098cdcb095a 0x42408b81b1031a 0x3843d784f700c2 0x136c27088e3095a) (w 0x113405e8061022e 0x76c251813a8267 0x4cc2af8dd3075a 0x238c24881230262)) (q (w 0x424529848f12c6 0x3846de8021022e 0xa403080bd095a 0x35c427c89808043) (w 0x76c0eb84a113e6 0x1484247848d12c6 0xa40e481b1133a 0xeb406641238042))) (q (q (w 0x72424784231302 0x136c5f684f9023e 0x8405e84ad01c2 0x184091810b11c6) (w 0x110405040298052 0x2582010c0210052 0x8429140298a72 0x28626f872c80c3)) (q (w 0x18e0319055035d 0xc52066c5ef1345 0x15fc050411f836e 0x32ec0b34123879e) (w 0x4ce0778ad88263 0x13940568bd50985 0x1f41ed8b590cda 0x2e9a09dc739007e))))))) (q (q (q (q (q (q (w 0x15f4811416793c2 0x145425689a4832b 0x1f9c5a887c1056e 0x172445240ef81de) (w 0x7ec1e985b30b9a 0xcd4099851712a6 0x1f0478e877310d2 0x1abc44f90410fce)) (q (w 0x69628d897c8267 0x20620d8c30f01cd 0x8479041c3849e 0x86e65f81e9976a) (w 0xfc401442cd9aa6 0xdfc175402983d2 0xcc41e18665052a 0x169c65d8de085ef))) (q (q (w 0xf442808b72860f 0x169c6218c691d3e 0xcd607d866c8627 0x30b21aacc331a35) (w 0x7a43168d5f1aa6 0x10662e68e428813 0x17ac28d883f1d81 0xdac0fc8ff1134a)) (q (w 0x370a20dc39f0736 0x84459e443784d6 0x302479c860c88bb 0x169c7c144c3887e) (w 0x10fc7438a8289c3 0xfc46a344e589a2 0x377c68c44f183d2 0x314228bc5a703d2)))) (q (q (q (w 0x15e460245219a7e 0x161e2658d4a8abf 0x344c5b88ce503f1 0x172e6828d1a8b1b) (w 0xc74334c30713f1 0x29d481f8f7a8cef 0x1c762d38b4d1e7a 0x1c860f489211381)) (q (w 0x169c62884691939 0x1e6e2678d4a8e53 0x8c005844316fd 0x19140f98e7d0bf2) (w 0xf9c69445f98b4e 0x7d41678cb28f5f 0x83c16d42cf8b4e 0x169c5b082cf1e82))) (q (q (w 0x1ec6722865e859f 0x1bb627e85830dd9 0xaa615481d501cd 0xf423ddc6a307a1) (w 0x411475c47c38872 0xf442628a828f93 0x202e65f86ca8fe3 0x135429583e51a01)) (q (w 0x34e26480d2901f 0x39b2409c4a312c9 0x1e9418b8edd007e 0x3b0240ac96b0ee6) (w 0x3ac241fcf5719de 0xa6c6154115822a 0x1ab2138c2710542 0x106433d48858b4e))))) (q (q (q (q (w 0x2c145a28de08833 0x378461f488b8b4e 0x254c48248e787a2 0x249649e85cd13c2) (w 0x84c49286bb0319 0xfdc296893d167a 0x3942492c5a71906 0x3d6474183cb0d26)) (q (w 0x10f46b5800b1cd6 0x239c3198c51086a 0x24942d38c551116 0x135476f8c4a8d27) (w 0xb3a445c5a70012 0x411a167c2db203a 0x118c16786ad03ea 0x283426388e70796))) (q (q (w 0xb3e492888b0b4e 0x239c49ac4c70a4d 0x419416748e79bc2 0x169c317800b08c6) (w 0xb3e492888b11ce 0x2e1c16783af1dc9 0x2c02a8c5108d2 0x239c55689251116)) (q (w 0x2df40fc42cf8b4e 0x3eda445c5a716f6 0x2c4c506851b1ca6 0x10f412d825d1116) (w 0x239c55689250012 0x96e34982cf0b4e 0xb5410a81f316b5 0x3d6433c868116c2)))) (q (q (q (w 0x96c00584d51cd6 0x239c5568925059e 0xf7212dc6930b4e 0x22243c386ff1d6e) (w 0x236c8138820859f 0x1a4e4f088208cf3 0x222e03f80790e01 0x2bec05382e51baa)) (q (w 0x245c75b83150622 0x19e434988bd1456 0x239e1678845135a 0xc4479f82e50e11) (w 0xa6c1478075062a 0xb3c57d89ad052e 0x3adc48b88bd108a 0x2586070822c92b3))) (q (q (w 0x7846ca496591c6 0x1ec147881492f3 0x205607d8f1d01ce 0x1aca4c4cfc3037d) (w 0x16d62ea85b50802 0x29d22eacc191821 0x1a0c33d499d84ba 0x2d943c949bb856e)) (q (w 0x10ac2a88557007e 0x10ae25b85310a5e 0x17a2a8c5d51d7d 0x1626396858908ce) (w 0x2cf22eac967170d 0x7e492801f07ee 0x36123c9ca2f1255 0x1c34313492587e2)))))) (q (q (q (q (q (w 0x4422a804304ea 0x15540cc86dd0152 0x1cbc4ee81bf0b2a 0x1e1c3c487310f8e) (w 0xa345ed41998ae6 0x9d64ba88cd1126 0x34844ab84671a35 0x2a2c5828d010b52)) (q (w 0x2e606080bf0172 0xf041df82251f15 0x1b6a2b9c78f0e32 0xadc4ee867d0d06) (w 0x3ec3fe89b90e66 0x1fd42ee438d871a 0x189e033908e8b2b 0x39a397cfad17b1))) (q (q (w 0x41c7544731851e 0x1e262cf89108e67 0x3c1a3e3c1c9038d 0x12b461347fd8a9a) (w 0x25d608385269127 0x47a4e0c4d51de5 0x2d4208fc8bd1456 0x228a2b4c94b0ad2)) (q (w 0x6d44e741cb8396 0x2860508bec938b 0x9d213fc1f704fd 0x11042b5815302f2) (w 0x2b9a4e3c3af0756 0x22a4038886312ce 0x8ac13983409393 0x312435882e90256)))) (q (q (q (w 0x144c39186511042 0xf4c2488abb0a32 0x1104247848b107a 0x203447184ad0612) (w 0x272442287bd1112 0xebc2658179139e 0x4ae2688d3509a2 0x11040958a610915)) (q (w 0x1104534412b8996 0x104e20980928683 0x232a328c4411245 0x102e46688d10816) (w 0x240c3846715cd 0x5e41d5812b075e 0xc8475446b18682 0x2c2437985a91d1e))) (q (q (w 0x61c32886b107a2 0xd04095800902f2 0x1bfa190c3af0756 0x102c1b287770f0e) (w 0x15b44e78153138e 0x1446e38a831402 0xf44280867d056e 0x1104190848b08ce)) (q (w 0x240bc81870ca2 0xd0409583af0756 0x3b2c80288c68817 0x19f415b840b1e46) (w 0x122c23383d10a02 0x61c32883211b8e 0x54c02881790256 0x241d583af0682))))) (q (q (q (q (w 0xebc547412b8882 0x312445443219e46 0x3124431440b82fe 0x9d2205c40b00e2) (w 0x5fc0a983211892 0x9d60bf89cf1402 0x1c0a190c15717b5 0xd02328c441000a)) (q (w 0x141c421427584ea 0x263c24245078882 0x847a183e5090b 0x141e32884410a0e) (w 0x4ac220800914e1 0x141c495827502f2 0xd0213ac44104ea 0x121213ac275030a))) (q (q (w 0x35fc01089db210e 0x24538856b0ace 0x121613a812b0882 0xf9424684150a45) (w 0x102a283c8ef13b6 0x29844b38def06fe 0x273c57389231b16 0x11042838561098a)) (q (w 0x5e413a83af0256 0x3c8c547440b890a 0x17047c18bc10ad7 0x3a3417a82fb064a) (w 0x358c0bc83af0dd2 0x34d42478c9109ee 0x102c13a85610042 0x1214220812b0756)))) (q (q (q (w 0x4ac49189da8257 0x22da095c2750882 0x274c3d2427598ba 0x3b34489440b81f6) (w 0x121648a88bb1196 0xb6c0fb856b1451 0x362c7d785790de6 0x184c68d8e8f0b56)) (q (w 0x4ac2208009186a 0xd040bf818500a2 0x125c4a8885e89ef 0x1414451807110c2) (w 0x3c8c247870307a6 0x6140958441000a 0x13dc2d4834102fe 0x16a42828d34892f))) (q (q (w 0x4ac1a0818509ee 0x1eac30e842e8ad7 0x22bc3878e4d1032 0x349445d88bd15d2) (w 0x2abc55280fb01e6 0xdfc28386ea885f 0x39341b388c10c32 0x22ec5748883115e)) (q (w 0x1c640bc81531a4a 0x6145578aa51e3a 0x141e27b812b0682 0x1c3c2e8907d12a1) (w 0x23344649079040a 0x175c4484579a11a 0x141c07885791196 0x1f94008842f11c6)))))))) (q (q (q (q (q (q (q (w 0x11d42b588450e72 0x5e40a9803d0a96 0xd040c284f7092e 0x445ff442f8256) (w 0x1c2452287b707be 0x9bc3e0829d11c6 0x2f6428282e50582 0x42345af900d0fce)) (q (w 0x226c454824f040a 0x152c44c88a7114a 0xb1418b429d8b52 0x1ec10285790a0f) (w 0x1dcc5b688c91196 0x6ec42287e51e3a 0x22dc2b586510a12 0x13dc24b829d085e))) (q (q (w 0x54c095803d08ea 0xa761a0817f030a 0x5fc0bc8f230399 0x54c4bf442f8682) (w 0x238c45b80fb030a 0xd04220829d1256 0x265433e44978256 0x132c6d885010a06)) (q (w 0x240e681cb107a 0x24ac4ec818502f2 0x724002817f0256 0xd0402884411b8e) (w 0x2b4c54141cb853a 0x28d461a88ad0b3a 0xb0c42288a70dee 0x125c440889b211a)))) (q (q (q (w 0x22dc21789010396 0x5fc0c2817902a6 0x4ac1a084411246 0xd040bf88a28397) (w 0x20f47e98738839b 0xa7449588e302a6 0x72c09583410882 0xe34448442f839a)) (q (w 0x231c80288bb122a 0x15b4280867d056e 0x10bc2658a831b62 0x248c0c2817902a6) (w 0x72c095892b11c6 0x1442208dc7039a 0x26e21c6c29d0682 0x223446389070586))) (q (q (w 0x3ec20584ad1506 0x248c0c2817902a6 0x7340e5848f07a6 0x110449588e3071a) (w 0x4ac45b829d0682 0x4ac78d800a8257 0x72e2688564830b 0x365a0e6c2b70189)) (q (w 0x16c4326429d86ae 0xd064448bd9101a 0x39c1c9833d0e11 0x22243c38c9915fe) (w 0xd8c022836486af 0x3c7c1868738871b 0x27dc5fa8e24861b 0x11062d3898a885f))))) (q (q (q (q (w 0x283224bc3e71f99 0xe940d944f78b4e 0xd2c0a5450380ca 0x3ad41da83628ad7) (w 0x211478e89ad0e32 0xafc78c45798586 0x7ae0f588bc857f 0x16c62f189370ef5)) (q (w 0x175e1d18c210d49 0x402328c2ad202d 0xac17e41018e0a 0x3641e846a5821e) (w 0x1a2e29b868a8d63 0x1bce123824d148d 0x2f6c123824d1489 0xd9678e871906ca))) (q (q (w 0x32ca37bcba50bed 0x1c143cf47b78b4e 0x33c28181f88f3f 0x436486085268a07) (w 0x220e80688fe9087 0x2f62491c8391209 0x32b48694937974a 0x262e26a90c892ff)) (q (w 0x26562948d7d0a55 0x26e608b8dcf1dc5 0x174c17280a71595 0x16e41888315011a) (w 0x24224e3c20512da 0x271c46b88f30902 0x1d843b987e5218a 0xa547c28f1d108a)))) (q (q (q (w 0x30e451b863d0922 0xf4456680930122 0xf4c0ce832702e2 0x78c0a7884300d2) (w 0x340038c1f0a52 0x26e401586f5038e 0xebc45b83ad1b9e 0x3fa0cec1c9022e)) (q (w 0xc5405380030e4a 0x2784102850914b2 0x1dcc3b0896d0082 0x24207fc8b71e3a) (w 0x23f20f1c09908d6 0x78c14a800d01fe 0x67429f89410392 0xac1d78129036a))) (q (q (w 0x176c56540ff9372 0xc5486282e5014e 0xcc44c38953011a 0x1d843b98a5d1c8a) (w 0x19c78e8bd90126 0x1470f825b031e 0x14b40e3800d000e 0xebc45b853f0a72)) (q (w 0xa541fb802503f6 0x25044dc802b03c6 0x7241d680ff195e 0x2a44500419d822e) (w 0xb0c62e87bf06fe 0x26544778171118e 0xfdc29584ad033a 0x22dc1d6815301fe)))))) (q (q (q (q (q (w 0x1c0e483af038e 0x5c40eb40ff822e 0x265407f81c9038e 0x676003811707ee) (w 0x12064788ec30ce5 0x23fa339cbc7197d 0x54c6e784818902 0x14ac268825b095a)) (q (w 0x71c0ce811707ee 0x23fa0cec1170392 0xebc45b88c7211a 0x45c0e38153075a) (w 0x3fc0ed47258392 0x39dc5eb84489087 0x210c0eb8171132a 0xeb46e787250a3e))) (q (q (w 0x140e485ab038e 0x67407f8117000e 0x12b42ab88f08e4b 0x11240338df10a56) (w 0x54c00284231cee 0x75c0b887e70f9e 0x45c6e781c701fe 0x38ac36248438392)) (q (w 0x1a6431786570b52 0xb413f81f90562 0x417c049809708e6 0x3c4c10b42b180ce) (w 0x392c1e88549083a 0xebc0ce80070562 0x3fc0eb81710e5a 0x210c0e48dcf038e)))) (q (q (q (w 0x1c94294852b09e6 0x7dc60a419d822e 0x1204309825f04f2 0x263c254806708d2) (w 0x12b4279819d1c8a 0x54c00285290a56 0xeb40eb81710e5a 0x7246e781c701fe)) (q (w 0x6764218725022e 0x3054309837f1105 0x78c13f880104be 0x12a41e7806708d2) (w 0x85e46381d70392 0xadc5af82910621 0x2da46e284fd0cfa 0x3c743b984c70d16))) (q (q (w 0x24c722821684f3 0xfb413c83d100ce 0x1cb4421819d003a 0x54c0eb88c702e2) (w 0xeb40e388b71b9e 0x45c00281c9075e 0x2e6a0cec72501fe 0x6740ed42178b52)) (q (w 0xfb440b40ff81fe 0x19c03283d103f2 0x3fc3f18982833b 0x74a13cc0ff03a6) (w 0x3640ce427f81fe 0xac352814f0292 0x9e413f810f1306 0x3fc4e780ff0392))))) (q (q (q (q (w 0x260c0158ffa833b 0x3fc0e48941139e 0x67607f81d3033a 0x74a13cc0ff1305) (w 0x9e607f82790056 0x241c419861311fd 0x11a461c84910dd6 0x7e413e903f052a)) (q (w 0x78c352814f046e 0x391448086f507a2 0x9e4087814901b2 0x260c0ce89cf03a6) (w 0xf4409180ff0392 0x259c00386f516d2 0x724087814901b2 0x260c4e781d304f2))) (q (q (w 0x2042091c19d01fe 0xfdc0f188fd052a 0x241413c84910392 0x391448089410a7e) (w 0x260c0e981230a72 0x74a0a4c0ff033a 0x1c8a13fc0ff18d6 0xac62e786fb0772)) (q (w 0x14fc482852d0922 0x48c29c8e451202 0x3fc0ce898303a6 0x35c1d481e287db) (w 0x9e40e481910356 0x144c1846b139e 0x67449084690dca 0x74c0918941000e)))) (q (q (q (w 0x12d45bc419181fe 0x23f40c88faf0d0a 0x12b4372890707da 0x2414490814904fe) (w 0x2504234895f0a7e 0x74c09185391c8a 0x52607f819d1306 0x1734444882d0d65)) (q (w 0x241429682110b8e 0x3fc0e981230a7e 0x23f41fb852b0ce2 0x1aa41d281f912aa) (w 0x524341830315ee 0x2414296810f139e 0x14e472289010a7e 0x6744c181d30246))) (q (q (w 0x844012414981fe 0x124415888fd07ee 0x14fc482852d04f2 0x14e44c18e451202) (w 0x74c087819d0246 0x5241cc839d03f2 0x29da012c0ff139e 0x23fc21487e70f9e)) (q (w 0x14ac25684df0e52 0x23c415888fd07ee 0x124400386eb1d46 0x14fc482852d021e) (w 0x3914480846912be 0x260c29c896711aa 0x11ac0e48921004a 0x48c4e7819d1282))))))) (q (q (q (q (q (q (w 0x2e720a4c0ff03a6 0x84c25688b708be 0x17341fb85c904fe 0x1a1415886b311fa) (w 0x2224483882d163a 0x2cc7d78a870dde 0x940d980d70292 0x257c23584691202)) (q (w 0x14e44a089051c8a 0x48c29689210a7e 0x12440e989cf1306 0x72400280ff033a) (w 0x6bc1bf8648804b 0x16c631817911fe 0x3fe4c189cf0392 0x48e26981750ac5))) (q (q (w 0x940918e010015 0x3cb402b4123939e 0xb0c4c189cf00b6 0x526012800b118e) (w 0x22dc088898f0125 0xd402d81c90292 0x2d9c4c181d3195a 0x2c0bc81230256)) (q (w 0x31120a4c9cf004a 0x41c0678cad1282 0x74c091857f0292 0x241a091c983139e) (w 0x273c26981751b42 0x5e43fb89068293 0x9409181490016 0x32c2fb4123939e)))) (q (q (q (w 0x44445b80810586 0x24411b814f01c2 0x25041e881f9006a 0x36446a8fff0b5a) (w 0x111421d81cb01ae 0x16c494812b02f2 0x524483800b0b02 0x273c0e980250392)) (q (w 0x32e09188c71306 0x1f840d780d70751 0x103474c814980b6 0xf4401a80930122) (w 0x16c21d90111282 0x260c4e781d30392 0xd477841798d9e 0x38ea0c8c57f195a))) (q (q (w 0x3bcc0c881ad05ea 0x5e400580cf09a6 0x273c0e980250392 0x2a0bcc6cf1306) (w 0x26cc0bc419182ea 0x944e781230196 0x48e08986d28197 0x32c09180250015)) (q (w 0x5e60e48c4c8247 0x1e04070832f2105 0x3ef20cec87503b6 0x32b42d48edb1cd2) (w 0x141463b857b0afe 0x16c45b819d0396 0x5e40ed88c7075e 0x48e06581c90246))))) (q (q (q (q (w 0x7240918c4d03ad 0x940658a550196 0x317484a898a8197 0x14b429f8dff120a) (w 0x54c1d788b7183e 0x63c44683850182 0x71c0eb88c70196 0x48e0eb810b0392)) (q (w 0x436a0bcc9670915 0x288441b87cf0dba 0x18e444487e71402 0x18647828efb0c5e) (w 0x24c01a83d108e6 0x11a43098882831f 0x16240c7898f07a2 0x22dc065817918ba))) (q (q (w 0x12c0298153075e 0x76409181c700a2 0xe140e481d70216 0x4122025c8c7111a) (w 0x22341c2804b18ba 0xebc0e388b702a6 0x7240eb88c70216 0x48e4bc800a8097)) (q (w 0x2e9400b418f8966 0x110c02b892b048a 0x940c7816f00b6 0x67602588c7075e) (w 0x131c18085a716dd 0xcbc841872d13ce 0x1e04070810b10ea 0x231c1e683af116e)))) (q (q (q (w 0x9e6012818f0392 0x24ac5818245126d 0x16c2218b8700ae 0x9e40ce818f02a6) (w 0x12c1d780cb004a 0x15a429681e8833b 0x1a2c4f389050b52 0x8443a832f2106)) (q (w 0x63c3c080e10216 0x231c1d788b7004a 0x1720c7c04b033a 0x42c02b826104ee) (w 0x15e0b7878100b6 0x3141bf82b70c29 0x132406a871b035a 0x15c259800b02da))) (q (q (w 0x67447f818f088e 0x32c01281c9118e 0xea02ec3cf0096 0xee04980970472) (w 0xf42062c16f1729 0x1e0409140d59622 0x1cb2091c04b004a 0x349c4f9416da106)) (q (w 0x21d4062832f02da 0x48c070810b0966 0xebc45b805d118e 0x17602580cb0392) (w 0x37340128d950015 0x1740e481db0216 0xa84828404b8096 0x48e54b88a280bb)))))) (q (q (q (q (q (w 0x422a0b6c04b1dc9 0xaca0c7cc4f0182 0x131c291419d8a7e 0x9e634b867c84c3) (w 0x4442b5427f898e 0xadc13f8c5d116e 0x34bc48383871096 0x5944e780d90392)) (q (w 0x74c0f48aaf136e 0x25040f488a321ae 0x23c424e84a312ce 0x32c0e98983118e) (w 0x5b60b684910096 0x228c256816509d5 0x5b41d881110a4e 0x12c06588f1118e))) (q (q (w 0xac626a852684ff 0x9fe3f387cf04fd 0xe0c1c38b751855 0x167c78c82e503fe) (w 0x93c1b48951201a 0x2abc4db88ff1ab6 0xfb60b288450fca 0x16745ba8b9f1201)) (q (w 0xf4c1f684350a3e 0x23c44638b991146 0x17c005844f0196 0x14e41e8816d1306) (w 0x21143f280250a7a 0x12c13f88fd120a 0x23fc5ef90b087db 0x1d841f688b71266)))) (q (q (q (w 0x23f446381c91e3a 0x14f429c83d100ce 0x9fc4e7816d1306 0x154c52543ed8096) (w 0x2de42b68c210f9e 0x3042cf81ab0fce 0x2c47f80cf09aa 0x12b40d2804f1aae)) (q (w 0x23f41e8806707da 0x14f44e788c711e2 0x940e4827f0a72 0x12c0b689830196) (w 0x74a13fc04b03a6 0x1a143ec43ed8096 0x2c7778e108877 0x18643068baf087a))) (q (q (w 0x173c7aa83270876 0x16ac1f680250392 0x32c444882d139e 0x2414342827f11fa) (w 0x310456a443b8096 0x1a141c386d8888f 0x10ec2238900889f 0x113c30c85ab02da)) (q (w 0x9fc4448837120e 0x10ee46380cb120a 0x111e47f824f1be9 0x3a0a22fcaaf154a) (w 0x173448086630556 0x10ec29686b312aa 0x1a144c185ab02da 0x20dc227845f0c32))))) (q (q (q (q (w 0x22244168907120a 0x23c413f88d511fa 0x10ee02588c70196 0x19ac34486871299) (w 0x30f445b82c30402 0x187c5ba83d307ae 0x21143f2859f0c3a 0xfec0c7852487af)) (q (w 0x10f41e5800b1dde 0x940e4860d175e 0x17f20c7c983139e 0xf5e2cf842907ae) (w 0x13b429a83c90f89 0x124c24a86fb0d6a 0x1864718864f0772 0x173c1eb88ff031e))) (q (q (w 0x23c42d581290a12 0x2224416880d120a 0x23f45578a4d154a 0xfb4463843b11aa) (w 0x2404065804b04fe 0x304c1e68ad4831f 0x167c21485fd0c32 0x28c6538bf711fe)) (q (w 0x2abc55288f10b56 0x231a1e4c8d511fa 0xf5e46a88f1088e 0x30841eb86331825) (w 0x63c29c853d1282 0x2abc552843b0792 0x12c06589cf11fa 0x63e1f6827f02da)))) (q (q (q (w 0x38c21e4c1071a01 0x240437d83d78772 0x10f423986190c5e 0x10ee4828889101a) (w 0x250421d812311fd 0x23f43f387cf0a5a 0xfea091c98300b6 0x12b409185290826)) (q (w 0x1cb40b681c91512 0x235406588f1118e 0xfb41e4800b00b6 0x63c4e7802504fe) (w 0x24a091c04b1306 0x11e432743fb826e 0x18643178901125a 0x10a447f83d108e6))) (q (q (w 0x23c425684c70aae 0x222440687e70f9e 0x104c09f8b6e8827 0x26040a98093006a) (w 0x16c09180df0356 0x7244c188d50016 0x12c4e7816d004a 0x63c1e480cb0e5a)) (q (w 0x3202091c27f07da 0x241c57889010d06 0xd40fc8c212006 0x2e1c81088ff0066) (w 0x260c4e781d30392 0x41c158418f8ada 0x1cb46d3818f0016 0x9fe0e9853f004a))))))))) (q (q (q (q (q (q (q (q (w 0x28540a5863d1ff1 0xac629f8107019e 0x3564351834d0e6d 0x2c5c3818f00be) (w 0x308467b8fc90562 0x260c4e780251a72 0x9fc0e481d30a7e 0xc9c84188b6831f)) (q (w 0x39e436580e10222 0xd46178ef1218e 0x63c5a489af0796 0x260c4e7802504fe) (w 0x63e0e481d30a7e 0xc9c6558e631345 0x38408888b72106 0x9fe29f80251cf2))) (q (q (w 0x28545448c4504c9 0x9413f8107019e 0x74c29f8983139e 0xf44060900a84cb) (w 0x41c0678a150a4e 0x327c1e9885884ff 0xea2158c5270a52 0x1cdc0c58303205a)) (q (w 0x1f94158813d026e 0x23fc019859f108a 0x16c5c39021012e 0x99469c827f0016) (w 0x23f44c189cf004a 0x231c0c781d30a7e 0x12c0b681230392 0x2241e8413d8196)))) (q (q (q (w 0x6cc72b828101b2 0xd41d4814903f2 0x16c81080970066 0x273c0e981c90016) (w 0x203c13f40899306 0xea404b4265820e 0xac602d818b04ff 0xacc6d382650111)) (q (w 0x32c012818f027a 0x14fc4638983139e 0x12c0e4816d03a6 0xbec13f40898246) (w 0x149c0a580c10352 0x33c083816d0392 0x4f61c388388247 0x1cb4091853f120a))) (q (q (w 0x241c03384610e42 0x32c61083d1118e 0x48e2b68089142a 0x3b920c7c53d1889) (w 0x48c03381ab1b06 0x12c0e4818f07a2 0x33c0448a15020e 0x12c4e7804b1306)) (q (w 0x33242df82748247 0x15b447881651246 0x308448388c7070e 0x32c0f4872d1862) (w 0x228c02589cf0112 0x4dc293418f8096 0x4de06c84df2042 0x62c17d902d0561))))) (q (q (q (q (w 0x149c26f80d90296 0x32c0e4811119e6 0x2c4c189cf02da 0x63c012804b0246) (w 0x54c1bf8c5c84cb 0x72409b81ab0316 0x16c463816d0196 0x273c01281230016)) (q (w 0x22dc0c7804b1306 0x2cc4130413784ca 0x99630c8aa084c3 0x52c13083d108e6) (w 0x7e4214830305f6 0xcc01a827d11fe 0xdfc04980971b8e 0x24a40c5815300a2))) (q (q (w 0x231c0b681c90356 0x7a446a80cb11e2 0x48c005805b0112 0x12c4c189cf004a) (w 0xfea028c137031e 0x2c02d816d0392 0x1444c180250246 0x53a09bc04b139e)) (q (w 0x26e019809b046e 0x4dc04d902d04fd 0x2c02d816d0392 0x35c4c180250246) (w 0x4de02589cf00a2 0x7e41e88281201d 0x24c04b8033006a 0x14406b80d9026e)))) (q (q (q (w 0x260c005805b031e 0x32c01281c9139e 0x146091816d0096 0x260c4e781c91f41) (w 0x241c2b6813c826f 0x24144e7853d1842 0x3524390872d0a7e 0x14f4044816d026e)) (q (w 0x2c02d80cb118e 0x260c4e780250246 0x241a09bc04b00a2 0x273c2b68c211a7a) (w 0x18cc54e88fe827b 0x11cc6f581490c32 0x2abc55289dd027a 0x273c02d88c70392))) (q (q (w 0x10a4132413d9306 0x24a447f815308e6 0x23c4396825b0fc2 0x23544c189cf00b6) (w 0x18647f4844e8293 0x16c49484728317 0x4f20c7c983139e 0x62c0c78d490342)) (q (w 0x50c81689070292 0x24c46a8033027e 0x16c09b837f0fb6 0x23c400583d1120a) (w 0x14fc4e78983118e 0x48c02885390a7a 0x12c06580250392 0x12c0e9808902da)))))) (q (q (q (q (q (w 0xd476d90208097 0x2c5c3998cad0016 0x7240bd84d10396 0x260c4e781d3004a) (w 0x1cb40d740518096 0x7240bb85d500b6 0x33c4e040898096 0x94005898502e6)) (q (w 0x32e4e781d30096 0x2214480881111f9 0x68c7228295120a 0x24c56680910922) (w 0x16c4a089830392 0xe842ea872d19be 0xe741cc81f90066 0x260c0e980510112))) (q (q (w 0x1db402580cb139e 0x32c0bb825d00b6 0xdac4c1804b139e 0x32c4c180510112) (w 0x602044c04b139e 0x1cb41ce84432156 0x3640928cdf0352 0x74c0e4825d0112)) (q (w 0x16c025817700a2 0x2264c189cf0196 0x32c02d90c30095 0x6a2091c983139e) (w 0x3b9209bc0d70732 0x8dc79380d912ce 0x7e4019804d0126 0x260c02d813704ae)))) (q (q (q (w 0x74c4e780cb02ee 0x3c9a09ec1c90096 0x388411b896701b2 0x4fe01980930122) (w 0x1cb406c8ac7009d 0xe740d781a900c6 0x4f4091813f03f2 0x5dc02d8089026e)) (q (w 0x12c0e480510196 0x13e4c189cf03a6 0xeac028c2dd06f9 0x2c0bb825700c7) (w 0x7dc032839d1916 0x74c02580250392 0x2260278983139e 0x724025813700c5))) (q (q (w 0x32e1d5804a80c7 0x2c72091c2ad0fd1 0x2414065852d1bfe 0x241c0e9804f0a7e) (w 0x32e4e7804b0742 0x335430c8fe90db1 0x4f6342864911fe 0x13c09e8b0f1209)) (q (w 0x74c01981231202 0x273c4c1808903f2 0x44467941238392 0xf3c3558122827b) (w 0x337a091c04f120e 0x74c23e86ab01b2 0x33a209fc9cf0742 0xcc0e48151046e))))) (q (q (q (q (w 0x26a0a1c98303a6 0x3641e8840d01be 0xe8406581230286 0x2240fc806306fe) (w 0x4dc4c1804f0012 0x12c0e989cf02ee 0x30c4474409b8392 0x13c357868501fe)) (q (w 0x17cc36440df9202 0x20b406f8905069e 0xf4404d80371112 0x4fc0a180d9034e) (w 0x241c065813d0246 0x260c031837f0742 0x4dc0fc8009009e 0x12c0e989cf02ee))) (q (q (w 0x30c201bc0890392 0x81448388fd1352 0x4f445b8bd91066 0x74c02581c9082a) (w 0x12440278983139e 0x119c1b68e84809f 0x240406c804f07a2 0xa5415682371e4e)) (q (w 0x15402688ff0126 0xcc01b824504ba 0x7240bb813703f2 0x260c4e781d30096) (w 0x8dc7be40378112 0x6ac0fc80331dce 0x5cc08380cf026e 0x940e480370016)))) (q (q (q (w 0x260c4e781d30096 0xb4406940378112 0x311401983d103f2 0x3bc40b98107019e) (w 0x16c033800b1282 0x273c4c18089006e 0x12c01281c903a6 0x14a2012c04b075a)) (q (w 0x7401580dd09fe 0xa541bf8d0b0366 0x78401283c3077e 0x7e485f8065022e) (w 0x237c4458708806f 0x39c1c383830536 0x12e16082b907ba 0x3c9404c8e4511cd))) (q (q (w 0xf74073837f052a 0x3d7401b802d0b5e 0x1cb415b804b1e06 0xebc0128e2f0622) (w 0x78408b81c702e2 0x32da016c1b7040a 0x184c2db84490b9a 0x414c316825f0b3a)) (q (w 0x1de201bc2050072 0x8ec0f1404b864e 0x38941208e05009b 0xc9c01288e70096) (w 0x3d741bf8db2809f 0xf4c16d8365132a 0x17343c685b90bae 0x18e42287e5040a))))))) (q (q (q (q (q (q (w 0x42c453989a310f1 0xdc03183650766 0x54c0068025009e 0xcb419783270b5e) (w 0x3c743b088890f0e 0x373c01688450fca 0x71c0b883ad075e 0xde00581e1022e)) (q (w 0xe1c43f89a31239 0x1692027c5cd06ca 0x26543a383b32162 0x16e41e98f7306ca) (w 0x1f9401b804f0b6e 0xcb478e88450ec2 0xb4193832f0662 0x54c6e7800d040a))) (q (q (w 0x78408b81c702e2 0xb61d788b70016 0x54c2ab8ec311fd 0x5c46e787e70f9e) (w 0x14ac25681e1038e 0x5c4478811707ee 0x23f40f08117038e 0xfdc4ca825a806f)) (q (w 0x5c4016803711fa 0x2c08b81e1038e 0xde3198b8a805b 0xb61d6802d118d) (w 0xb6016811312f1 0xc0201dc31f0075 0xbfa027c1e11242 0x18e74a86cb047a)))) (q (q (q (w 0x24c156865905fd 0xa0a044c0630122 0x1e041d7810b1b8a 0x26e1d68e1b005a) (w 0x7846d784f90189 0x26c26880a0818b 0x2401080c509ea 0x28601687810216)) (q (w 0x15c7108cad0395 0x5bc00483af09ee 0x16c3c0810b0076 0x2dbc04d81e1000a) (w 0x28401d84a70946 0x16c00283ad03c2 0x15e01687810216 0x78428e804f0075))) (q (q (w 0x1e04085805b000a 0x78404480568077 0x42c02d8005075e 0x13e016803b0f02) (w 0x94826837f059d 0x784004816f00b6 0x15e1d787810216 0x2260fa880120f5)) (q (w 0x9f48168ef915e5 0x15c03180910752 0xec0278089209a 0x1e040b7805b0216) (w 0xeb401680050012 0x81a016c1e1075e 0x14aa01dcbd9007e 0x2112027c529056a))))) (q (q (q (q (w 0x372202bc32b0e26 0x18e0028a2d07ea 0x3dcc123830b06c5 0xca41da888b0e12) (w 0x2c7a044c761065a 0x2d3a048c7391946 0x1d241f1409b81f6 0xf4c78640a193c6)) (q (w 0x8418a8523064e 0x57c39c40c581c2 0x4c00a89508197 0x114023881881a7) (w 0x11e6eb8dda808b 0x276a06cc2251ccd 0x37615989f70bd2 0x366206fc3872049))) (q (q (w 0x8145a58317056e 0x41e1c1874c81ff 0x2352089c5811119 0x321c727411796b2) (w 0x2f1427d8f4e8247 0x4de032863d1f7e 0x23c209ec7830db1 0x2524717413f9276)) (q (w 0xdba0a1c5cd0d72 0x1e64775414981f6 0x5be3828fd882db 0x1c5c45b813f0f49) (w 0x22da0b8c8e30fce 0x5ce471873901f6 0x39020bbc3cb07f1 0x22520c0c69d0746)))) (q (q (q (w 0xe1c7a5418b9766 0x4140ba8c8e831f 0x33f20d0c4d705ae 0x68e2a18cc70c66) (w 0x15ca0c7c18f1159 0xe1c80641a7852e 0x1a9c0fa82ae835f 0x3a5c1758e411846)) (q (w 0x31b40fc41e38c5a 0xdfc1d183a50782 0x3b3448341e383c6 0x3ec12d88e28477) (w 0x2f4093423d81c2 0x2f60a8814b0056 0x3f6c0798b4320e5 0x1d403d822d11c6))) (q (q (w 0x1f9c5a787cf01c2 0x17ec463814b82ca 0x39a120c08111aa 0x3dc40f88ddb067a) (w 0x403416382bd0706 0x236478e871906d2 0x6d44618e4911ba 0x24e424542578102)) (q (w 0x8b447190730846 0x2d3c4f780e100e2 0x231c130c165155e 0x1c82120c24104ae) (w 0x7a42048c871a92 0x9964b08b4e84af 0x3d7213acbe31229 0x7e213ec4c716aa)))))) (q (q (q (q (q (w 0xa061d3827f9e06 0x1b02141c2e520dd 0x2bd424b42b1a13a 0xad62c18c2114c2) (w 0x1c742d3849f0561 0x22341c2900c8563 0x3084168c16511fe 0xbee24683e705bb)) (q (w 0xb4217fc33d148d 0x90477088c70562 0xdfc767859a85a3 0x2f8414a83d11ef2) (w 0xe9c0fc8fb9202e 0x12341f382d10bae 0x6d4463816505f6 0xb461208ee10562))) (q (q (w 0x1ba41bf900d1d95 0x128c530869b05ba 0x231c0b282d1093e 0x90477082b1036a) (w 0xb94053906e8563 0xb760da83b085a3 0x2f8c46f42b18562 0xbee15880811186)) (q (w 0x110c48d8f5103f1 0x24f2180c5a70012 0x2ef41e883e70bca 0x7a4180800b05ae) (w 0x2d345c18cbb1bc2 0x128c54743038b4e 0xcae5f18866863f 0x40144b982832019)))) (q (q (q (w 0x128c245842302ca 0x9d418480710656 0xac417d8303118e 0xd2448342758482) (w 0x131c6e28b3f01c2 0x27c424d8a611282 0xac412088c703d2 0xd22120c27505f6)) (q (w 0x241445b833101f6 0x9d447182b1120e 0x9064788241118e 0x50a0d3c1a71f19) (w 0x27a468f852d03f6 0x1f3c275414383d2 0x2354251813f0fce 0x12dc0da89830102))) (q (q (w 0x90401288e311e2 0x3ee4051828084eb 0x241c0d788fe8503 0x59414083030507) (w 0x260c4e288f1118e 0x90446a8275036a 0xb5471d42b18102 0x33c3d78b09177a)) (q (w 0x2c589851f206a 0x128c51685a72156 0xa040e481d30506 0x231c0b282b1139e) (w 0x260c04088d504ea 0x90612088f1036a 0x1c2213ac43112e5 0x20446142819e7e))))) (q (q (q (q (w 0xb56127874c8563 0xa840a583390706 0x1e3c3b089710dfe 0xc2423a85af1e3a) (w 0x3b8412089051202 0x231a0a5c8f1118e 0x52c770817104ca 0x14bc050414b91e2)) (q (w 0x19b46c98401002a 0x1f3c2ab84530102 0x2867ed84b70fce 0x9447185af0376) (w 0x52c478813f120a 0x5c612089008297 0x2412132c92503d1 0x96c47180f305fe))) (q (q (w 0xe0c03d807501c2 0x20846248b4f05d2 0xe0400042fb918e 0xa845ec80d90706) (w 0x297437f897106d2 0x3c743c787610e32 0xbfe18485af1226 0x8b447180f3148d)) (q (w 0xce419e838301c2 0x312403d8075169e 0xbec46382ff1042 0x3b840a582411202) (w 0x208415082d485f7 0x1d8437f83830702 0x23c217fcf1d0f1e 0x2408e42fb85f6)))) (q (q (q (w 0x18c11680290f26 0x22fc11e8b4e823b 0xc0e0a588c705f6 0xadc5b0882f0831) (w 0x359c41d81fb0e6a 0x169c45b823d13a2 0x9944f088e302ca 0x9042d388c70606)) (q (w 0x8f617d8ee10296 0x2172132c0291b89 0xfc4132811d0552 0x26c45b411d836a) (w 0x3b840b8811d11c6 0x26e463823d05f6 0x4b4070822d11c1 0x231447c88b50662))) (q (q (w 0x26e77082fb0136 0x91c79b809d0ec5 0xcf478f8bdb056e 0x47601283b50672) (w 0x2d8463d86b1047d 0x27b20b8cde10b4e 0x340c0fc82450c6a 0x83e79e81fb041e)) (q (w 0x8f624e805f20d9 0x1e140b8820f120d 0x1e3c3b0811d047a 0x240409f82a11e3a) (w 0x74c46389051306 0x273c0e482410b4e 0xc2404d814b036a 0x14bc24c411d9dc2)))))))) (q (q (q (q (w 0x254c391861d0a62 0xe0400085db131a 0x403400b83b50706 0x2034150824f200a) (w 0x240409f88ff1112 0x9042d788c7120a 0x7540a5802511c6 0x3b8418484750136)) (q (w 0xe0c5224001823a 0x4c23d807503fa 0x2d443c787731dba 0x231c48089e11e3a) (w 0x9447188b701f6 0x6120809b0002 0x19474090111c89 0x2bec460401783ca))) (q (q (w 0x302c45b40659f1a 0x2d845368ed88137 0x7c54583231322 0x42e208ec5a704b6) (w 0x4ac21f862d1866 0x6d418f8d1a8297 0x8f67708001041f 0x29a47cb81911119)) (q (w 0x231c4808c49070a 0x3b84095843f047a 0x477084e10002 0x17e40f98e828323) (w 0x84c59e8c7b1cfa 0x47428f800b0872 0x13da08ec5a719f6 0x169c58584cb206a)))) (q (q (q (w 0x241c1c38d3c847b 0x241a11fc56d0146 0x32b42c083ff1f0e 0x420a120c9cf0ada) (w 0x96e45b89e101f6 0x1a2132c3e72109 0x324401080698056 0x9946568957030a)) (q (w 0x7240008ee1087e 0x260c4e781d3004a 0x1482154c1b50322 0x160462589070ab2) (w 0xbee4e7856d0af6 0x3ec40fc8e391a15 0x288a181c02b18f2 0x8f41e88e4507de))) (q (q (w 0x169c3348c690606 0x2d140b843038056 0xec42d3811d0426 0x318c668800b0606) (w 0x74c0e4800105f6 0x6d44c189cf118e 0x4761548191004a 0x231c0c8c25b11c5)) (q (w 0x2bf48064213804a 0x383430081530c32 0xf446f484cd0846 0x128c24683e713b6) (w 0x2974038886504b7 0x45448988cf1ac6 0x4ac2d68b830016 0x553)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019715812147231),(1,220453289410566),(7,53174921293816299727917475598088454154),(11,72845861084894750093549713),(12,9150287688078612226075),(13,136903090692231),(15,1058472920454586482),(16,14161666199),(18,1761313),(19,9335043359741346840601),(20,127008023109785),(22,118208171581585),(23,113811735502881),(24,138554572750880),(27,9335174026811630264434),(28,139104395567159),(29,31131758532657341230440466),(34,58830448975883),(35,3357541635535877136390),(37,1121523864993972281),(38,8597106069191733158024),(39,118211393142934),(40,465521978768795551508016021619),(43,2454453844411180794473893188698150),(44,113812741488672),(46,563012083009413175),(47,936862535705043083),(48,972895730905170071),(49,8634116677870652891271),(50,9297978734806208741408),(52,64383085141138172070207623),(53,1121528813870399654),(54,9335174030109829619916),(67,30239791251481),(68,1072150977612830373816752676882),(69,66498631664601462463430801),(70,1080992565912535083),(71,9335174025161289031864),(72,65289926773522866186215450),(77,100063679225888),(79,68726725247035),(80,299616249887921613548036505622),(81,1139543211708235809),(88,7896026205551422775430),(89,4462669911486872350414054800588938),(92,8486488680432690946162),(94,35893496844314223907341769931154948241),(97,990912326558498963),(98,59489240974911546821687636308655530022),(99,235859405758615),(100,623997044324473768516387455091),(101,409845160357314579),(102,9187564034427402395801),(105,63229100089351),(106,968390482211733654),(108,166030081343529),(109,11585118260682304167978),(110,9335174024612539990130),(111,562982392705581081),(115,3758489632),(117,623987672086856398450318598176),(118,1441214006856777753),(119,626472919716927443170583044121),(127,886458763679773548575596142614),(128,25993897478173524536410118),(131,6125540258509114407266811015200810),(134,968389382498607239),(137,139103053766684),(138,8523382168583600005267),(139,927798153993445398),(140,134155586912370),(142,1117021915707818015),(143,8855473083357954768918),(144,963870386419859607),(145,9335137998015416705212),(146,9335020892325443477618),(149,14698537099),(150,2176968032515577339926),(151,1139532211961094177),(152,1085496717980836020),(153,7895918115859816964126),(154,9150666024536668110878),(155,616566985867926131068355354738),(156,121509928083658),(157,282281462117727569246406565910),(158,114857251103395483030028348),(159,119859249930267),(161,4685796232328693161147684136353847),(164,93695994163116321102151711),(165,9335137998014544208058),(166,1139539913173852367),(179,93700901424897285605965855),(180,4243160996958571937803),(181,27202970889757340920266758),(182,35364179619045444489150503),(183,30830486416546749686562822),(184,41210936229538909918150507829535121522),(185,963870377963151386),(187,963883583713894534),(188,116562125734033),(192,9335137998011993661554),(194,1058466873409659014),(195,66499000698567076326113426),(196,103367400792108542871592982),(197,5801383212056397883288890477117471),(198,9187577556224219463794),(199,76171477040524195503800350),(200,9150548930943471018015),(202,76473745564589931191795826),(203,1135020366264647741),(204,53337808909400814550790875937740398618),(205,8154397715624180719752),(206,9335174018564957085810),(207,76473745627647470988599449),(208,8080498149338524049522),(209,76473745627640326176055410),(210,1035947225468428422),(211,1072093857159130172446988386336),(215,68726657867802),(216,247724370401951767),(219,311),(223,1288047087694594070),(224,1139543211574140983),(225,58830449360955),(229,990912328974418034),(230,7748326147773932134451),(232,86871620321313),(233,10604445729),(235,10470228001),(236,10470162465),(237,10201727009),(241,6490997545790706143305672766152736),(243,9187564043226314096813),(244,127008090284239),(245,8855274924974552252467),(246,9187564032779678744752),(247,111234457600773039487164461),(248,222104838832168),(256,13208413748962376736809),(259,3800263490556664102922),(261,911200342474686613275548295225),(262,1058466322848080019),(263,1085496717511090207),(265,9150422830153904431135),(267,76171477274750968814780530),(269,1121523315238363340),(272,1612345298024603689),(273,891425031574052344718489616454),(275,6936809416135599331503817682403334),(278,127008023109782),(279,9187564045975429071030),(285,11807051180804623753248),(286,71032915284526946693070962),(287,940907275791693306180028293153),(288,66801231919247815847927841),(289,616566985314505793359047762065),(297,1414190210337841178),(299,76473450479741743759220851),(301,4036779286737045930262330794642502294107021354),(304,596756922039106047840857882655),(306,1040445326933696657),(312,558506282278354993),(314,6693457639999320171120349900070922),(316,1121513419297931378),(318,9335025397028340818034),(319,9335043387784330190962),(320,16624648679265192862998538),(321,138554169057306),(324,8892389092256384262289),(334,517972787999858726),(338,503677388511116232134092336718140674596908),(340,33069295926479448373785591703873369705718316163103),(344,113262180384799),(345,1139547609688113266),(346,76473450461721847154524317),(351,37480943641132247355310118),(356,17531416866987303042629638),(358,1121528813870309583),(359,1117024661197520928),(360,4206132398073284124695),(361,102816485367922),(362,6125552650300996912119509047181356),(363,100617327632498),(364,102816350888050),(366,12483739679),(367,69521278119894782356971552),(373,1139543212648005808),(375,121510599196879),(379,96723400707168341942788128),(382,7969808679346279465096),(383,4169446101897540190240),(384,4766938251050645703121184612245618),(387,8892389116448593272946),(390,18136064266755552825303066),(393,8892389116448727556210),(397,76473708761182573486997692),(398,9187564045425673175154),(400,270248416054075421),(409,1396182408629731369),(410,391858252256043039),(411,9150666051479267647654),(413,2751725593),(416,4169450606049607680042),(417,136355549880457),(418,309521583996839002460630941736),(425,747790745615525802462866235440),(426,1139543212648259791),(427,1747465383017054240),(432,503678055741790088286143465109240276279323),(434,2213875031462415384582),(436,11585037213481465954335),(440,9335174026812032729202),(453,14020088509751536082989),(454,1414163272303001611),(458,1135033560404377661),(459,37478951172067865624117276),(467,1139543211641249949),(477,9335174030110903435433),(478,175925887434800),(479,175925887434784),(480,175925887369248),(481,175925618933792),(484,8486470661086244921458),(491,111225640025577860217905185),(494,4026990624),(501,9335174030109896728734),(517,26297162157928485549760538),(519,1441184320109928477),(525,76473745609623726764548210),(527,9298240006267967348906),(528,1396146124410241031),(533,471006293541859169428238257925715126272006),(535,626472924366146531821647741042),(539,32038784983802034270830602),(544,76171477279255116385763442),(552,1630361895557537869),(558,8671010155020405497970),(562,5801393134317497642352485331558432),(568,138554573168781),(573,175929444237368),(577,2515296122368783587787465577086982),(578,792357796619918102712984354848),(580,114363102478407),(588,3099417838839076028432),(594,57181517660198),(600,34759827421229969580310534),(607,941365585442832528),(609,9298240006267967594703),(613,120410819158130),(615,117112149532786),(616,120410953375858),(618,118211661160562),(619,120410684416114),(620,1441254145809383456),(622,963886882650996851),(626,9335110967620418527346),(628,921139219441970303187357696050),(629,12766083761535063834650),(632,136904701567183),(635,71032915243979706371031154),(641,5131994377749018893908951772061841),(642,8338914727845095194738),(643,11437499269896189689875),(646,1085497266797142220),(649,1540279456911474758),(650,1540279456911474710),(651,8671010164368804855922),(652,1540278906820018198),(655,1058470170803519626),(674,7261399777570449922909246882938918),(679,75264635318065312367788238),(680,9335137998015014060238),(682,1558296054712582170),(683,1558295504352788506),(687,626472924366164547869290889416),(697,1072090530620873365907048841248),(700,4243016879570600337430),(707,1121520566727778418),(709,65289927304997659861041304),(710,616566986015693764833307975794),(712,886441239347285044675279118434),(713,12765628834750780792858),(714,15053047625036465766440),(715,4243233078744013463607),(716,12618090908207934595091),(723,129208120270962),(725,15436898419),(726,15705333875),(728,76171514199764861501964403),(730,113652235457531251960594505),(741,9187564045424867795058),(751,940931148534689195368192213052),(752,891425031574052344718489354278),(760,8892299034010014236811),(762,371),(772,9335043406478376927403),(778,58827899101234),(785,563013732679770189),(786,503638508511097502809358146676074482122792),(787,61964384938171274156474513),(788,61147003124512628533347499552801423432),(795,1058458625931436205),(798,1121528812594897041),(799,9335151492319476555933),(800,9335174029561348718773),(801,1044962122311057585),(805,68723436568618),(806,1657386792527921200),(807,1657386792527921232),(808,1085494517749325969),(809,1657386792259289136),(810,1040455773166624950),(814,12215058576),(818,1441218405239021600),(822,47834259308566),(825,9335174016915689930866),(826,1121514518809403545),(827,75264524660127114853007474),(828,9150666037732418633760),(829,134155586650226),(830,134154512908402),(831,7969961830324536705174),(832,124258908258418),(837,1121514519010951282),(839,36272091640008665385730100),(840,931043344219167655751412285492),(841,136351656583200),(842,139104933027954),(843,136905641074802),(844,136905640812658),(845,139104664330354),(851,9150688572223633391731),(853,1135041810500321395),(854,9298276030114096889970),(858,1693419988130267192),(859,1693419988130136120),(860,1693419987324829752),(862,1139547611097399374),(863,9187446934790850691186),(864,9335137998013873062076),(870,132505983983792),(874,37783175023969513712836634),(875,1121528812863619241),(876,1711436585663037500),(877,1711436585662906428),(878,1711436585126035516),(879,563012083009683516),(880,247724370334834713),(881,8560329705974331482318),(886,9335115470120399896733),(888,1139531116543705242),(889,2176950011520534855686),(891,1035927973544738838),(892,9187559539076192723097),(893,544997684231733304),(894,72846488431799449416040480),(895,175929444237344),(896,213856219643910),(897,1035945575932575878),(898,216055242899462),(899,218254266155014),(900,213308745809960),(901,34456525915544702910005266),(902,222652312666118),(903,224851335921670),(904,224853617901608),(906,11807033199947459985440),(907,3514655),(908,3547451),(913,62129386946608),(917,34456525915544701768908806),(918,995415378846400626),(919,234210272917839890),(920,3758415904),(923,1121530462063755417),(924,17594266632214),(927,3318049),(928,216057524879400),(929,218256548134952),(930,220455571390504),(931,3187043),(933,120960977133715),(935,1053936331586150541),(936,3186987),(937,3252585),(940,777520040665260331767880409137),(941,1441220604194979857),(942,4612203994514123972650),(943,3481903),(944,3547439),(948,1697887849535553558),(949,563012631691485213),(953,3547447),(954,1040450824827379878),(955,3383611),(957,76171514199765411257778348),(959,9187514494833447780466),(961,138554573144173),(962,1441220604195176496),(964,8855491060922825105507),(966,128107534688406),(967,3547457),(968,3252597),(970,218258695880776),(971,3285347),(973,1121520566324584562),(974,3318087),(975,179771359182854),(976,3318109),(978,10551929453568162258970),(979,32039633624114613744893962),(980,269898132273184108093777444874),(982,10994750418568285085706),(984,1085497266796888209),(985,3514703),(986,27506272503542194532073478),(987,8671014676762847412338),(988,1010262439420710375717817466898),(989,1121531011081502901),(990,3449175),(991,63779392602162),(992,3514711),(993,1058466323184050376),(995,87421510402081),(996,8486430115495794229287),(997,104584701379487241093767187),(998,1085497266461343889),(999,3514715),(1001,1824024375511933004),(1002,1657439569421631536),(1003,986403780672577675),(1005,1040449725651345608),(1010,3449191),(1011,428),(1013,986406526230118514),(1016,9335038907826619105480),(1020,136904768463029),(1021,116008879734918),(1022,846782120142559458392667709515),(1023,75264635322574959376261330),(1026,13356510121307381817403),(1029,1121523864994152632),(1032,544997684231667760),(1033,1085485721588998279),(1034,34457595853725325345423391),(1036,58830449360938),(1037,1630433372470599739),(1038,1396146674501820438),(1039,9335174009766783688818),(1040,7583760416),(1041,9335169526511208890573),(1045,1966129),(1048,4169216392477416931360),(1050,977399330801057999),(1052,563016481593065532),(1054,1040451924674601105),(1055,626472924144713527747822157938),(1056,3383667),(1058,420),(1059,424),(1060,4243215057748501389391),(1061,11585118278274758623263),(1063,9335174026808475754610),(1078,1080966169043075104),(1080,963870386419859479),(1090,76171477279255116050219122),(1092,413),(1093,26105995282),(1097,1666456670857748530),(1113,8486213926214093299735),(1138,164378196393990),(1139,9150666050928169631776),(1141,9335038901779036323954),(1142,1049465171377447046),(1153,1121525515335147634),(1167,986407080079966322),(1168,14832836817),(1171,1139531115805270173),(1174,136354877808745),(1175,68722698223645),(1176,10551947470165694996502),(1177,129206509478033),(1178,972895731307430002),(1179,126456051400746),(1180,132505178595344),(1182,1058473471284658290),(1183,936862529195171882),(1184,119311441690777),(1185,1135039612953682121),(1186,13872496542763753201752),(1187,34456525915544702910005271),(1189,66528238829624),(1190,3099395317540793450536),(1191,3481959),(1192,517972787932479526),(1193,66527433523256),(1195,1058466873409683663),(1196,9150666024533581103135),(1197,74962256293718162583183475),(1198,118211393175687),(1199,119311240405195),(1201,13893214406),(1202,127007485247511),(1203,116562259992721),(1204,1116976278055346208),(1205,3547423),(1206,1360143716006101034),(1207,37480722275687667310362664),(1208,175929444204576),(1209,409868250168680467),(1210,972895731106128019),(1211,13208918209852317950050),(1213,968386083359498375),(1214,1035947225669755014),(1215,71032472544650382047158386),(1217,10604380193),(1218,842271545871089778),(1219,1396182408629731366),(1220,14943150779228091572246),(1225,8892366588004559020166),(1227,34456636623030742931537938),(1228,127243907139973097386860582),(1229,1139543212648366288),(1230,9335137998015013806219),(1231,563012083009781840),(1232,191870416814152),(1233,1121523864993988761),(1234,1139547609016713330),(1235,1139543212648317130),(1236,1139531115805499549),(1237,33853797224871843798065196),(1238,3449143),(1240,5111783787106199814651092227203186),(1242,995414829023428760),(1243,3416379),(1245,124252666609715),(1246,707150362641645626),(1247,102814874558598),(1249,1139531116141191322),(1250,10469253151),(1254,986403230916870298),(1255,10604478497),(1256,16926990787607296603275286),(1259,76171514199766513923932342),(1261,139103053766856),(1262,3416445),(1264,16644489273),(1265,213310893555784),(1266,1139547609419415666),(1268,1040455773166624934),(1269,1139547610090455154),(1271,3416411),(1273,968390482010407057),(1274,1139543210634641553),(1275,1139547610493419634),(1277,9335137993614417010803),(1278,990912328639283339),(1279,8486484121853924925523),(1280,138550948626493),(1281,1035930179346415677),(1282,13208413754460270542886),(1284,8633787858466026315806),(1285,128658296430691),(1288,75264524660127115389829327),(1289,972895731307700371),(1290,118211795427475),(1291,132505111175335),(1293,75264524642103368145567896),(1294,3481969),(1295,28723617905),(1301,1080990366620844071),(1302,127007553347719),(1305,120410080493651),(1306,3449203),(1307,136351858475181),(1308,101716705247376),(1309,126456253825191),(1310,1035947773277192231),(1311,75264524642104469267742834),(1312,1053968764360261670),(1313,1121528814205796553),(1314,17833685210871661313736710),(1315,1918659564040838266886),(1316,3947837442596651810822),(1317,9298275992726473170974),(1318,3416435),(1319,121510397894811),(1320,1117021357562339383),(1325,136349642858551),(1326,1117021362931564587),(1327,8670960626971792859293),(1328,132505379938511),(1330,1612345298024710199),(1331,37782916774041237999403034),(1334,129207784136843),(1336,8080637785666051260531),(1337,96723216208173269390852128),(1338,1139543212648317098),(1340,111834973357709642949214290),(1341,102262299353139),(1342,10552501410720838311962),(1343,1139544862318485724),(1345,1139531116342493384),(1346,986406529451647123),(1349,1017933926738837618),(1350,1179679),(1353,990912327095312498),(1354,3481963),(1356,139104060407989),(1358,13355929156955451023419),(1360,3984978645767349035034),(1362,3416427),(1365,132505044328646),(1366,129207784546474),(1367,416),(1370,1139543212648366256),(1371,1058466323049865370),(1375,2170366398229017461856369264246802),(1376,15435489319),(1377,986406529451376754),(1378,1657393389933256784),(1379,968390482010407111),(1380,36574286156372784414244886),(1381,747734221765796387574675292166),(1383,8154447284910453022918),(1384,1085485721589465289),(1386,9150670557827942711496),(1387,139102785249468),(1389,9335151499467107565724),(1390,13825720464),(1392,111611974221965),(1393,3837386676579871416342),(1394,9298280537014675341427),(1397,3948067152569081397327),(1398,136903694032953),(1400,9187577558973267247304),(1402,14564319433),(1405,66524144861216),(1406,139104060407869),(1407,4026925088),(1408,8117553800061971415155),(1409,14027448369),(1410,986407080079573106),(1411,1139539913039519931),(1412,124259646742642),(1413,1017933926604423282),(1414,1058466322915647686),(1416,118211594494102),(1417,1040455772025569414),(1418,100065222246431),(1419,120410617782426),(1420,75264635128894884081246356),(1422,563016481593032760),(1423,50583642456090),(1426,136355548422176),(1427,8634067138824709456076),(1428,9335174018562608398450),(1430,1441220603993653277),(1431,1121528814205796521),(1433,13356005721448725102666),(1434,129204025663563),(1436,1121528813870252208),(1437,1085494517682487497),(1438,1058472919313989746),(1439,1040449725517127830),(1440,13960339531),(1443,1139539913509298381),(1445,13208332681419566997559),(1447,409860003831472150),(1448,30790016974870),(1449,127006882013353),(1451,8744553896798023278624),(1452,463919145969901590),(1454,544983387359035417),(1455,32438948806682),(1456,1058473471284396146),(1457,1058459725509836934),(1458,1504253408134668358),(1460,118761685926023),(1461,113812741693515),(1463,8486475169637500305608),(1466,13208413754460270772294),(1467,1121523315976634537),(1468,63779392733266),(1469,1121523315976364201),(1470,1121520564311597170),(1471,71032952232058840738758770),(1472,68722698215453),(1473,1040455772629557383),(1474,1121530463808970968),(1476,13892198475),(1478,129206576603341),(1479,1612345298024710151),(1480,1121511768218574962),(1481,75263639121825537983979703),(1483,12765561280205473407007),(1485,9298276030116244635762),(1486,1116994974383554617),(1487,132506923425997),(1488,1121528814138679501),(1489,1121530461929537689),(1490,15436529703),(1491,11437373169657520209951),(1492,12617969311018801094687),(1493,73752592536779443454320793),(1494,1139540462795399282),(1495,8707921672962785788108),(1499,1121528814205984976),(1500,10470006845),(1501,8855419042361449373723),(1502,124259109585010),(1503,9298244509318241714380),(1504,9335151511563212128460),(1505,224858516987944),(1506,9187564043225643262066),(1507,1139547608681250930),(1508,68727060520992),(1509,7600896314770914394139),(1511,517972787932512298),(1512,4206335084793312657414),(1513,72846488431799447536992288),(1514,186368428949510),(1516,3221569574),(1517,32989308600346),(1518,1085496717980688557),(1521,562999985160060959),(1522,1085497818096238760),(1523,33853944816850376856051752),(1524,517946396431958042),(1525,579425459663930110651060027592),(1526,995415378779332754),(1527,9298240006267967611082),(1528,76171182131349938308202610),(1529,9298240006267967471818),(1530,1139547609419292786),(1532,33853944816845430664527916),(1533,9335174030111171772494),(1534,1558361475654434842),(1536,129207314800711),(1538,76473745650166570851860680),(1539,9335174027361318961352),(1541,66528037232672),(1543,1139539913509404845),(1544,1139543212648267957),(1547,146093548989188213655050731526),(1549,13356357008817132494890),(1550,931039717331005828323848421448),(1552,139103053611165),(1554,87971601760283),(1556,13577366650333038239821),(1559,8043753311868605218931),(1565,9187537021627811831922),(1572,7583793184),(1573,76171477279255118197964914),(1577,931043344219167655751412547668),(1578,1139534964968824946),(1579,1139534962686836850),(1580,1139534962821079154),(1581,1139543212648169641),(1582,517946946456313882),(1583,9335137998015349203089),(1584,1058466873409265803),(1587,127558852591715),(1588,1085496717980950733),(1591,1630361895557636173),(1592,7464223873909382567510261274902572),(1593,9187464955233519591538),(1594,8707921659766699933834),(1595,8670956121169920614514),(1596,8892371075658583056529),(1597,127008761258150),(1598,1139540462862295195),(1599,1139539913509134509),(1602,9335137998014275797193),(1604,1139534963089514610),(1605,56826413324833400894414988),(1606,1657463217445486696),(1610,3758358545),(1611,1845914700889494800027447644577810),(1612,1441220608355901472),(1613,1135044009322422387),(1616,9298244509318174605513),(1618,1666466566462398514),(1620,131955220398129),(1621,9187460449436949430387),(1622,121510733349021),(1625,1044962122311057576),(1626,1139544862318362829),(1628,1657391190910009447),(1629,1085496717980852429),(1630,1121528814004502732),(1631,136903762043084),(1632,8670987640872774353051),(1633,1121523315976560841),(1634,8560329705974532849870),(1635,136903761952921),(1637,76171514199764863985320051),(1638,9298280541962477576307),(1639,1441220604195176480),(1640,990912325082046578),(1641,1441220604195110944),(1643,1139547610493149365),(1644,1139544860908806325),(1645,1139547609687875765),(1646,1441218404903288849),(1647,8117409652433872838689),(1648,1612416766616059942),(1649,108208048433055081739894822),(1651,224308023312483),(1653,1139539913106366621),(1658,97318256050320),(1660,9187564043223428407410),(1661,1017933924591100018),(1665,166033839439910),(1666,75264524660120517112094834),(1667,130306826453197),(1668,9335174018015335997554),(1671,1121511768487010418),(1674,76473745654661923538010226),(1675,113804889907271),(1677,129207314809039),(1678,1139547610761625714),(1680,1058466323519627468),(1681,114363102445643),(1682,8634112154473641828406),(1684,1058462474557808840),(1685,164380478373928),(1686,1121515068766748853),(1687,9335174029561080512725),(1688,13893156939),(1689,256733219595214866),(1691,986399382491603098),(1692,9187460451637516640371),(1693,9335169526511544508630),(1697,34456489031063754745643026),(1698,74962293209728157436477647),(1701,1121520566325100658),(1702,9298244509318241714383),(1703,986399381619105906),(1704,9298244509318241714379),(1706,130306088231117),(1707,1058460275534569670),(1708,76171514199766512648708300),(1710,8855256894083166822423),(1711,1139543212648243404),(1712,1121528812326559913),(1713,9335038907277064642675),(1714,136354006221005),(1716,132505581248713),(1719,132505044304017),(1721,132505849684173),(1722,8670987648570161209459),(1723,130304208887976),(1724,1139547609620979900),(1725,1139543212715114672),(1728,6368825186185023938097789209231366),(1731,1121523315305160857),(1732,1414162721406165018),(1733,130306356666570),(1734,1121530463137489065),(1735,626472622134709627167352127603),(1736,114363102470279),(1741,1139531116543623282),(1742,9335174015815440072885),(1743,69953138594112420575669741950050074664),(1745,9335174031760506552529),(1746,1139547610090717298),(1747,1121515066619011186),(1748,8523382168583667310797),(1749,1085495068377948360),(1750,9335169526510470668403),(1752,1053963273782313099),(1753,9335137985368885264541),(1754,76171514199764863649734771),(1757,1116992773749678110),(1762,136351656902713),(1767,118211392749703),(1768,113261911916575),(1769,129207314800794),(1770,26038665265),(1771,1824007878944710662),(1772,13429788193594314203180),(1773,27112407089),(1774,119310904795334),(1775,124259378307186),(1776,1058472920589369458),(1777,981904030141407378),(1778,129206643695786),(1779,3911061066183835009030),(1782,1139544860908757149),(1785,128107668996300),(1787,1121520564580032626),(1789,1040448076048335047),(1790,76473081472792229632860314),(1791,119311441510457),(1795,8670960626972531286130),(1796,117112015798416),(1797,1121523315372531878),(1799,118209782145162),(1800,65288783381671362860073107),(1801,4464621020979418177569),(1802,1630433364417462314),(1803,819742001720664094),(1804,1121523865061097589),(1805,1302582),(1806,98531328466168114862940166),(1809,623994324019996184319509495980),(1810,8855486620552029077654),(1814,968387729405657226),(1815,11437499272096421175334),(1816,13577348635934797389872),(1818,1085494518957547689),(1819,1085466478122467473),(1820,132503232192657),(1822,1121528814205984944),(1823,1139547610761617589),(1824,1139544862318485692),(1826,132505379938449),(1827,990912328639144093),(1829,9187460452737296728210),(1830,1630362445917470779),(1831,9335137998015416565948),(1833,1121525514999603314),(1834,1121524415823773900),(1837,9150548930945954291766),(1840,136353804386393),(1841,8597218685024632193230),(1845,1017931725836279922),(1847,7969822190145161461783),(1848,65288783476248604570755208),(1849,119311374590104),(1850,1121528814205788361),(1853,6287829244992428595538186706436102),(1854,9150666051479267508390),(1855,9298276032309361516649),(1857,1062978719843827884),(1858,8117414156033902870561),(1860,9298240006267967209642),(1861,9150666053128802877545),(1863,1058472370632253579),(1864,13872514559911175979064),(1865,13355924648408021327914),(1866,128103306305670),(1869,1135041810433212531),(1870,7626810007714714941075601494573086),(1871,1099002568590942322),(1872,986407080079450226),(1874,1058466323049701515),(1875,9335169523759611019379),(1877,1139547609755197624),(1878,136903225057464),(1879,120410617364555),(1881,8486430102296889712670),(1882,11437499272096421175318),(1883,1117024661197946937),(1884,1035941176207327271),(1885,927827290380279867),(1886,9187564043226314096808),(1888,1139547610493157490),(1889,119860592730187),(1890,7305743912039919829127),(1891,1139547609687761010),(1892,9335174030110903435477),(1894,11806479223651947700256),(1896,1121528813870252205),(1897,1117019163639873575),(1899,1085495067438088337),(1900,1049459124130234482),(1902,11437373169657520111647),(1904,1687583),(1906,1687710),(1908,11437373171306787553299),(1911,118207768879242),(1914,5111707026057354508643886771110033),(1915,981902374229180438),(1918,1121498024121827481),(1919,136901614207129),(1920,9187564045425672847533),(1921,1139531664151781490),(1922,1067467472507240593),(1923,12618036865563303231567),(1924,129207314800721),(1925,91284894117785883143143462),(1927,139100906021032),(1928,1053955568677117978),(1930,76473598062703732787036274),(1931,1067482319538487503),(1932,517973337956999210),(1933,1058466873409659027),(1934,432),(1935,32989308665882),(1938,1139547609687883890),(1940,1121530463808970936),(1941,1067482318263410859),(1944,1139539912234213546),(1945,1085496716705767594),(1946,1085496717511073962),(1947,8338910223695174844530),(1949,9335174000970690699378),(1951,1751930493697449994),(1952,1058470170803470504),(1954,9335174030110097776754),(1955,113812943544455),(1956,9335174026812368273522),(1957,9150404802557564420126),(1958,139102986346675),(1965,11437229051169768464411),(1966,1139528917520367730),(1967,265742618007527463),(1968,1139543212782420168),(1969,9335174032310597722319),(1970,61479310120983581885907971940762877992),(1971,76473708761182573218447475),(1972,13355951674954057474093),(1973,1085497268072161446),(1974,8195009592078595304595239553302568),(1976,27179343890),(1977,14316033520725496619046),(1978,950361788171845811),(1980,1139527816330846322),(1981,1139543212648169648),(1983,234211372563685394),(1984,8855473096552094556231),(1985,1058470171944542394),(1986,129206173704365),(1988,1414189110893436978),(1990,68723436552224),(1992,111829881547431942942285874),(1993,8486322015906839584791),(1994,8043748803866770071667),(1995,8670956116773820227699),(1996,8080642278820318175346),(1997,1085497268072161425),(1998,13429788193594314154028),(1999,1085494517279621265),(2001,124255217016946),(2002,8276139231400080858972935762116627),(2003,1121523314298642585),(2005,7261399777570449922909246547361830),(2006,28590590910482),(2007,990912328974811250),(2009,65289705903524282327285908),(2010,1116992773615460380),(2012,1085494517682217105),(2013,9187537018878160076914),(2014,69823546729544850863652978),(2015,1121528813870096557),(2016,131951999713392),(2018,136353267253279),(2019,9187577548526832779416),(2020,1121528812259319953),(2021,113261912768566),(2022,72846304000435343800713398),(2023,1121530462130839705),(2024,1139547609419391129),(2026,76473745587107379573063794),(2027,8707921672962383143112),(2029,517964540790104090),(2031,1116992772810154000),(2033,131955221053552),(2035,1085485721925050569),(2037,76171514199764863985188979),(2038,31435871731116144759070751),(2040,9335174016363585175666),(2041,1121528813870317752),(2043,11843201539279130247199),(2044,1121498023584923801),(2046,12027736552154121953286),(2048,50031738830877),(2049,8892262983769364078737),(2050,58827831918618),(2051,8043618185727237677083),(2054,58827899101210),(2058,76472675473257231524511897),(2061,297140974715045566830726447156),(2063,1085481323140030609),(2065,76473745564587181741637746),(2066,32989040082969),(2067,1117005969499996217),(2068,1121530463137374361),(2069,1139514621117661341),(2070,139100905865373),(2071,75263491412736369298186390),(2072,1139540462795194525),(2073,111829881506892948957519927),(2075,75264635300050911911919730),(2076,1824007880823758854),(2077,9335110971468507898056),(2078,202317723697232),(2079,98967926169768),(2081,13208386729564038815799),(2084,968391028141899890),(2085,8080642293117458972786),(2087,126457662455839),(2088,563008781253271600),(2089,9335137998015013798060),(2091,9298140900131283918875),(2094,1058466323519627465),(2096,1116992773346951200),(2097,1135035761441079339),(2098,1058470170803527819),(2099,9187564044872695849074),(2100,70730646787462470421659686),(2101,1819516375354712104),(2102,8670987641972487307402),(2104,896339319089276680710371368990),(2105,12765664862997775466522),(2107,108203325485551235583762470),(2108,886435798775119776134854410298),(2111,990463861641951598581708652594),(2112,114363102224523),(2116,55616380669045303061651592),(2117,626446022704158281875865084041),(2118,517972784979566618),(2120,1139531116342124698),(2121,92487031332919954129707026),(2123,76473708761179823500034248),(2124,7748434218219788238904),(2125,1035945575932018763),(2126,9335137998015013822650),(2127,132505379922118),(2128,569517102945257196904988704902),(2129,9150638968851158327395),(2130,282266651374322594358569009170),(2131,8634112156672665083962),(2132,1139540462861156384),(2133,1085496716705276043),(2134,995415378242396298),(2135,132505043869767),(2136,11142315362309506523184),(2137,9335110967620351402099),(2138,124802355322962),(2142,8892272009661792043039),(2143,321),(2146,4026990640),(2149,104576326557677776622018591),(2150,9298240006267967611085),(2151,11437526324480443850790),(2159,136351656050720),(2161,34456378341592113233592343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e346678d330c29 0x2a94154891d070e 0x2744448aaf0f0e 0x4ac2d68b830016) (w 0x47448988cf0002 0x92e12583628553 0x4c1968c170706 0x5243d28ba702c2)) (q (w 0x26b438c865511c6 0x211478e82c30e2e 0x244c15488bf0fce 0xaa608e85ad119e) (w 0x2e0c09581150015 0x1c412d885c822b 0x2c08a8d63049e 0x307212dc12b1706))) (q (q (w 0x1fbc0ab8575078e 0x1d0455f87a10fa6 0x1b6419e845b03e2 0x333c64c88390716) (w 0x96c48383870d0a 0x238c47f800b013a 0x16bc5c188c7022a 0x409585ad0a96)) (q (w 0x20b478e878f0c8e 0x2abc5528889106e 0x45608e8ee10552 0x50e45b83310285) (w 0xaa408a88c70322 0x456770811d0b5a 0x231c1c182d511fd 0x20841508c4905d2)))) (q (q (q (w 0x1d842d783091202 0x64608e81151e3a 0x22dc4f082c3174d 0x21144d68191118e) (w 0x16b408a895b11c6 0x123208acee1023a 0x42442668a611bfa 0x13340e6419182ea)) (q (w 0xdfc03383d10c2a 0x12340d681ab07ce 0x4144448837047e 0x33c47f88c70392) (w 0x28b4005817503a6 0x273c09589830946 0x241477080010426 0x6ae08a811d036a))) (q (q (w 0x6b41bf81b92019 0xbc00580cf02ea 0x6ac48082130482 0x231c48289cf11fe) (w 0x6d408a81c903a6 0x4770812b023a 0x6ae1bf900c822b 0x4ac2688e0f167d)) (q (w 0x8fe1f38aaa839b 0x103a12dc4a31459 0x1e1c0ab8385061a 0x3aec80642a99112) (w 0x6d404088d91796 0x21d463c885c85f7 0xe9c013807103f2 0x2a013c5811e06))))) (q (q (q (q (w 0x1fac47143039b62 0xc8e2ce867a863f 0x3622195c78708f5 0x9c446824f02ae) (w 0x15ca013cf1d0e32 0xe1c7c68297049e 0xc2478e8027120e 0x23fc00081cd11c6)) (q (w 0x241477088c7023a 0xbfc4804027822a 0x9c47f88c7039b 0x9e184811d0b5e) (w 0xbc0d0c1a10015 0x6d401381d3139e 0x4770812b022a 0xf9c24f8fcc8003))) (q (q (w 0x600082dc804f 0x236208acf1111e1 0x1f424142ff8102 0x31bc74989730bfa) (w 0x4fc76188d5022a 0x1b3c17f8a0b11e2 0x2a942d585510c8e 0xbfe4638001155e)) (q (w 0x3d9a190c3850641 0xac21a4c0010b56 0x3c6217dc34905f6 0x235c127859f14f2) (w 0x211451a808111b2 0xbec2c08b27095a 0xbfc6d683490562 0x42fc17b42b18002)))) (q (q (q (w 0xbfe56887f085f7 0x20642fe89730905 0x2e5c22d8b4f0022 0x128c546436f8bfa) (w 0x2a941b784230916 0x23fc3f38aaf0f9e 0x43238a0b11e2 0x231c1a482b10d9e)) (q (w 0xbfc21181c286df 0x55c1b0888c8387 0x201c31542ff82a6 0x3dc440c838308aa) (w 0x3cc127900d1c9a 0x191c36781c311c6 0x1ce45578aa511fe 0x2abc51a8aa505fe))) (q (q (w 0x36b450588ff108a 0xac41a488c706de 0x114c6f341c38002 0x447ed90cb01e6) (w 0x1a9c17c83248563 0xdfc10583270c32 0x31244108cb903f6 0x203402783d3140a)) (q (w 0x26c42287e51112 0x2d3c07082b111c6 0x4fc48288fd1202 0x1f3c770847511e2) (w 0x17ec0e180010fce 0x3e0c7e2420b918e 0x3c2432743498b56 0x12b40de866c86c3)))))) (q (q (q (q (q (w 0x54c0ab888d2122 0x18641b0436f87b6 0x2034770843f0c1a 0x23f448088890b9e) (w 0x70c00085ab0692 0xb1c103420b8416 0xda403a861f0702 0x240483b8cb91892)) (q (w 0x23fc463890511fa 0x1f94444880d11e2 0x82c78e8719108a 0x24221a4c0010386) (w 0x302c45c42d585aa 0x1d43d443619216 0x31240ff88190702 0x22244068cb9049e))) (q (q (w 0xe9653e88b686d3 0x41dc770847506d1 0x231c48288fd1202 0xd242a58a0b11fe) (w 0x70c10588450fca 0xcf45f341c38002 0x3e3464c86db0db2 0x241c3428387199e)) (q (w 0x1e1c41b88c7120a 0x191c2fd81c31112 0x1cba105c1c30062 0x139c4a64349840e) (w 0x16d41c5822518de 0x2a941ee88391932 0x1e1c41688370fca 0x2abc1c38f8d16f2)))) (q (q (q (w 0x241c3428889108a 0x23fc463890511fa 0x40e1820b1416 0x17fc7ce88188387) (w 0x202441484e906b6 0x28d41c083830e22 0x87c14e420b908a 0xf74073820b0452)) (q (w 0x10c386421f8b3e 0x1ce440c80110453 0x13a4163835d06b6 0xe0c38881f11052) (w 0xd764228a350702 0x194c1b4c27312dd 0xce419e83b31c62 0xa34190438b8b9e))) (q (q (w 0x31241c588208643 0xea6444880d0bf6 0xea1e3d01f212d 0x16a21f1c3810706) (w 0xfb645b850505ee 0x21721f7d0911119 0x7e40388a61078e 0x223478183a711aa)) (q (w 0x3ec09643c78102 0xf1a096c9e1116e 0x41f784cb0226 0x241c0ab81530386) (w 0xf8a1e3c13f118e 0x23fc62482a1049e 0x23f41b788d5087e 0x44c2b3815d1202))))) (q (q (q (q (w 0x238c000815302ae 0x55c1f781c309a2 0xf1c09f88c702a6 0x3ec18f436f920e) (w 0x2b1c027431f81c2 0x20a4348404f973e 0xf9484b43c78e22 0x16a462a8a61213e)) (q (w 0x2b2c2d2822087c7 0xe041c187dd040e 0x312441080751ee2 0x21143f285fb0542) (w 0xf421f7cf1d0ec2 0x2e7c6af827d1ad2 0x104456a427d87c6 0x128c6a2899a87ef))) (q (q (w 0x19821fdc62d10ba 0x113400288ed1c72 0x128c24688230916 0xfec2d48c5910ba) (w 0xb74770827d00e2 0x266a13ec0010386 0x235a16ec62d07ee 0x20437f89710716)) (q (w 0x20343c381b51fc6 0xea447e43f79112 0xcf487143a99202 0x208480283810706) (w 0x240418488ff1892 0xcf47bf43a98752 0x312441083810706 0x41d4873887f7)))) (q (q (q (w 0x231c482827d0386 0x26c48043a986de 0x4b609688e28137 0x241413e83a90135) (w 0x9f65ea84c08137 0x425a04dc09b120d 0x464005869b1b22 0x436086800a8753)) (q (w 0xffe3168c8515a9 0x401480687672125 0x103e48984099ee2 0x132c84b83e90015) (w 0x2174251848d0752 0x52c2d48cfb00e2 0x3f120a5cee10256 0x3c7a1d4c5fb07ee))) (q (q (w 0x2a2c68382b715fa 0x276c1d485a90896 0x13445888a8300a6 0x43439c80e10fd6) (w 0x2c4405c8a8300a6 0x1ce407084d10fd6 0x23f41f7890080a7 0xea6184840e821b)) (q (w 0xea41fd84091221 0x14c47180f3021a 0xc240a587390022 0x70c00088c7120e) (w 0x1bea029c09b06de 0x2c14466810d8a5a 0x2e7407d88e307da 0x446788c9115e))))))) (q (q (q (q (q (q (w 0x16a20a5c0e10386 0x14147d780d50872 0x21f42c0812509a2 0x3ec074889511c6) (w 0x49607088bf0552 0x10e430286ed01a9 0x276c541837f030e 0x2c4405c86650b52)) (q (w 0x22dc28287eb160a 0x52c09283a509a2 0x1e1c0e1809b036a 0x1f9c38b80e11112) (w 0xdbc00080530e72 0x16a44bf89408173 0x13442828b051622 0x3a444b88e310fe))) (q (q (w 0x234446082a901f6 0x14c39c80e10172 0x26c1b781c30002 0x26e82583fe80a7) (w 0xa6c14b80a71a85 0x3e3439c8f1f07ba 0x231c1c3813f0612 0x40205cc1c300a6)) (q (w 0x2f6c19f80a70082 0xe1c6678ecd1e3e 0x4fc39c8011118e 0x14c28488890f0e) (w 0xe4c57f4101920a 0x58c104872a824b 0x2e743d28edd174e 0x446488c5115e)))) (q (q (q (w 0x3cc852414b8386 0x401c39c8f1f17b6 0x1946678ecd067a 0x326405c814b070e) (w 0x21143c38717135a 0x40447188890fce 0x14c36781c3120a 0x155c2b7827c80cb)) (q (w 0x1dc214859312e6 0x1ce43f380110f9e 0x1c046ed83568173 0x1e1c64c80751ee2) (w 0x376c1e041019112 0x15ec22282168297 0xf720b1c8950016 0x46c0b18875067e))) (q (q (w 0x1fac56181cb0222 0x4460a984d11f32 0x7c208dc13b11f9 0x1d94165864b04d2) (w 0x46c07c80030e1a 0xf7419c8f8d044a 0x374c18488d5070e 0x5740b081530a96)) (q (w 0x19b400a81008007 0x2c2c5cd84ad037a 0x5740a980030b52 0x55c088890511c6) (w 0x70c00083870d9e 0xe02988c700ca 0x89419c80a72149 0xf7439c8f1f17b6))))) (q (q (q (q (w 0xe1c18489051f1a 0x14c0e188c70006 0x31dc77787ea8007 0xc342d48fb502a6) (w 0xf7445b85050552 0xf746e2812d070e 0x14c00188c7070e 0xe0e180650002)) (q (w 0x13a029c3e51a51 0x1232027c0e12092 0x26a029c48b00a6 0x250433f406589a2) (w 0x62407c842a8137 0x1ecc42483db0f96 0x3e63f387cf0f82 0x235401780250e05))) (q (q (w 0x1f3c839842301f2 0x447e82130fce 0xc01288e3120a 0x23fa07cc8f1027e) (w 0x3914575869b14fe 0xab401980990922 0x28c1d38f0303f2 0x273c01288e30392)) (q (w 0x23544c181d311e2 0x155459a86dc8223 0x2d6429887b48237 0x155c0dd807d00ee) (w 0x325a096c02511c6 0x1534783866d0a62 0x1f2c2b8856f025a 0xf6c3f387cf0f82)))) (q (q (q (w 0x45209dc02511c6 0x2f6c122813b0236 0x23c40888907070e 0x1f3c4448837036a) (w 0x314a088c8d50fce 0x155425784250fa6 0x1f3c444882d163e 0x1e5c41287dd0fce)) (q (w 0x4b43e987fc822b 0x1ecc3ee811516ca 0xf6c3f387cf0f82 0x4b208ac02511c6) (w 0xf6c2c9842916ca 0x384a096c02511c6 0x4ec61485df0fa6 0x16943ee8115070e))) (q (q (w 0x24042e78b75025a 0x238c46a83db0222 0x20343c388f1004a 0x1f3c3d98889106e) (w 0x44642287e50fce 0x7e480f8c5b17d5 0x28c1d388231e06 0x2e3a08ac4a3004a)) (q (w 0x1f7402087010b4a 0x14c43e9850b13c6 0x16d41298bf8825b 0x1a04341859d0db2) (w 0x1f9441684ad0cfa 0x17ec78e8719108a 0x91408d856f0ae2 0x20dc3f387cf17b6)))))) (q (q (q (q (q (w 0x1f9c3e784eb1112 0xe1c42582b70506 0x191c2518115120e 0x1c644c188f1139e) (w 0x23f448281111e3a 0x115c3144115836a 0x14c4629413b878a 0x15dc3e887910f2a)) (q (w 0x1554273813b02af 0x2eaa09dc5cf0aae 0x308434d83b9021a 0x124425089670ca6) (w 0x4362e784ad0916 0xee431485310df5 0x12444b3865309c6 0x108c0868b1f0916))) (q (q (w 0x9447185fb0276 0x2224416880d039e 0x4362e787e70f9e 0x193a09dc9a10aed) (w 0x139c0ab861d08ae 0x20b440685570aaa 0x55e3f387cf1112 0x142c3da80131409)) (q (w 0x1a0c08c41638a62 0x4662568163128a 0x58e298852f0275 0x144c27783d90275) (w 0x46458f8163128a 0x23fc0ab8427085a 0x238c483810d0b52 0x260c0e989cf039e)))) (q (q (q (w 0x1f9c3e08889105a 0x173c01288450fca 0xc00088fd120a 0x1b441eb410d836a) (w 0x267a08cc9450df6 0x464298812d0932 0x155427384b90ae2 0x75401288e30aae)) (q (w 0x1f3c444882d101a 0x173c42287e50fce 0x1b7c08d88fe825b 0x12644cf87a68237) (w 0x15c42b781190a62 0x91409680490236 0x173c086838717b6 0x44423a81151202))) (q (q (w 0x203441688370f9e 0x9447188890fce 0x23f447880f903aa 0x4fc48288c70002) (w 0x1a400540498006 0x51c1a3850280d3 0x33c8458105202a 0x724017800b02ea)) (q (w 0x4ac4c189cf03a6 0x27845d28edc81f3 0x44c77080f9116e 0x26b40e788e3120e) (w 0x1240da8025108a 0x12c207cc0010006 0x1f428c80770a62 0x116c0dd83db16b2))))) (q (q (q (q (w 0x238c34288390db2 0x1f044448837004a 0x1ee2086c8fd0fce 0x146403b80af0e1e) (w 0x4340dd87c100fa 0x1f9c01288e307b6 0x1de1c38f1f11fa 0x15b40058f1b0505)) (q (w 0x1b3c1098839005e 0x1dc46a812b070e 0x231c48281b901f2 0x12400180010a96) (w 0x128c68d828280fb 0x3b72057c1b51306 0xbc45b89e11ebe 0x24041208cd10016))) (q (q (w 0x2354095807d015e 0xe1c78f8bdb00ee 0x273c0dc80f90d9e 0x238c0da88c7120a) (w 0x21144d680490a96 0x60008003004a 0xc9c1bf8ead1c9d 0x2ad414a80e715fe)) (q (w 0x1a7c72240039336 0xbe316899b1b46 0x19440fc8cd71d79 0x3b22024c5e31da2) (w 0x12472286e30a6e 0x2ddc5f240498bc6 0x169c0988de1175e 0x1b5c51f40779206)))) (q (q (q (w 0x1a641a686c480fb 0x3e634f83d0815f 0x672086c2a70785 0xcb408641118e5a) (w 0xdc65f82b2821b 0x3fac29d8cca8227 0x36d421c8cbe822b 0x46608a85650ace)) (q (w 0x1a547a28d8d03f1 0xc9c2d8412d99f2 0x4ee6698ccf052a 0xbaa0a3cbef0acd) (w 0x427453a905304ee 0x131429b8b6e82af 0x61e29d8ccc82c7 0x17b45218b570cc1))) (q (q (w 0x153a0c4c56d195a 0x67626886951a12 0x6ee14b828d0ae5 0x178c01785ad0091) (w 0x70e325890e8093 0x14043a589fd0015 0x13143ff852716d2 0x72c72a8ae48397)) (q (w 0x75610881f88397 0x8260f485370fb5 0x1eda109c6971745 0x378210bc5e51c6a) (w 0x34e410442259aca 0x34846da89568413 0x10fc59d8ba11fd6 0x94e2c089ce8483)))))))) (q (q (q (q (q (q (q (w 0x2c340e880b71f65 0xf9c82e8265156e 0x10fc0e48cad02ea 0x1a0c3df40b7841a) (w 0x85e2d3821683a3 0x169c11e8c6907a1 0x20475c831684d3 0x9f660085ba84ef)) (q (w 0xa0e15e83890c29 0x401480682d10e71 0x3c43cf83e08553 0xafa165c0fb01ee) (w 0xaec52442d18eba 0xc5c03d830d858a 0x292219ec845135a 0xb1415d82d107be))) (q (q (w 0x41e418b90690ba6 0x232c45788c9040a 0xb4642287e5135a 0xfc102807b1cf5) (w 0x2504030809a867f 0x6fa030c3d107ca 0x26e4b58773067e 0x20e04187050e3d)) (q (w 0x140433e433f8022 0x10cc2338fae868f 0x134c4ba43579b52 0x134c3a5852686df) (w 0x3f407f866c8713 0x2d2c03c8ee917a2 0x1dcc2fd820507b6 0xe9642287e51e3a)))) (q (q (q (w 0x19ba0a6c14d0309 0x3dd46d243a78b42 0x3abc40c43a993d6 0x211451a866f095a) (w 0xf1616d867a8787 0x12321ebcf8114c9 0x9447142dd85ba 0x26400e88ec87cb)) (q (w 0x3e0c4498956803b 0x17a407c86c68133 0x10fc1328cac81f3 0x40cc2d340998132) (w 0x5dc22443ed8b3a 0xd8a0bbc51f1626 0x445143ef8de6 0x1dcc560898687ef))) (q (q (w 0x241446382c31e3a 0x91c14c829287f7 0x173c78e80570ec2 0xe041e34057840a) (w 0xf7441682a70546 0xa66198888915f6 0x2402151cc0b1201 0xa8c1f288fd00ae)) (q (w 0x15e46383fb0bf6 0x241213ec59d04f9 0x39141ff405780ae 0x18b45d6806509a2) (w 0xa9e17d805680cb 0x23f417dcb4b11a9 0x2bfc1bf831a878f 0x2ad44cd8295093e))))) (q (q (q (q (w 0x21143f285b70b9a 0xa548544409921a 0x238c55a80650e5a 0x1f942db8b4b0b9a) (w 0x102446e862d108a 0xc24153890d1da6 0x15c0ab859d07f6 0xa9e25182dc80cb)) (q (w 0x8dc11c8e6f0629 0x3c742e68773156a 0x8140c081f9094a 0xa9c47e81db03b2) (w 0x55c2ce803907f6 0x1940128d3b0392 0x1f941e3418180ae 0x16741988181108a))) (q (q (w 0x1941f2805702ae 0xe1c4834057920a 0x19619888c707ba 0x3f4386418180ae) (w 0x8e67748088846f 0xd92153c5a514c9 0x38407e82dd984a 0x3c743b98205062a)) (q (w 0xcc41b2d0c50536 0x23f44838387078f 0x6040e483e5118e 0xb7202bc05707ee) (w 0x431407080fd0536 0x60678e8773062a 0xc4202bc0571209 0x329473142dd9376)))) (q (q (q (w 0x3fc21fdc6cb0d8e 0x1cb2204c84f1b4e 0xda0cec113033a 0xda207cb8d08ce) (w 0xde2048cc70b0a 0x2b2a204c07b1595 0x81418b8ee901fa 0xf4220ac35b0827)) (q (w 0x106669c8cbf1a5e 0x23244b68041086d 0xe0c2098f64884b 0x208417484250586) (w 0x1e1c1508c49021a 0x3c743b987611112 0x2404209c845146a 0x3e0c5a3841911c6))) (q (q (w 0x1b3c35785fb0b56 0x3cec56d442580ae 0x3124410837f064e 0x1a2c48084278d2a) (w 0x408c792442989ca 0x3124410837f064e 0x12343028da28857 0x16dc1e985cd091e)) (q (w 0x10ac4858a2b14ca 0xdc42ce8429081e 0x1f9418484250d2a 0x1932212c057108a) (w 0x12c2e6872306d2 0x222440686cf0612 0x238a025c2e90542 0x434410804b0826)))))) (q (q (q (q (q (w 0x1e1c36786af1892 0x14fc1fd404b9112 0xfee07e870086d3 0x21ec1b488e31dd2) (w 0x3dcc03c8327065e 0x236c0f58e2f062e 0xc2402588cd1456 0x28d478e87730ec2)) (q (w 0x18cc68e404b908a 0x7ae624842b06fe 0x238c0f583d71215 0x12c1b8859d033a) (w 0x1f942fd8309084a 0x2392025c057108a 0x441358255014e 0x38bc18883150082))) (q (q (w 0x3d921ebc20512da 0xe0c717838103fa 0x11ec1eb88c90586 0x23c24644258542) (w 0x40f432684910b9a 0x25b4122860f0c32 0x3d92214cb470542 0xb0c215c363048e)) (q (w 0xcb419484291192 0x17ec2128327076a 0x222440687870d9e 0x3c7438c87730ec2) (w 0x16ac0258845146a 0x10a648080570d5e 0x331c19380ef10e9 0xf944fb8ec10a5a)))) (q (q (q (w 0x10c610284a481df 0x3bc21bc5cd11fa 0x10a41b8840f0b3a 0x10a602580570612) (w 0x10ee15083d708f5 0x91c18b83fb0e11 0xca446382c31dd2 0x25b4020843b065a)) (q (w 0xfee15085fb040a 0xed419683290855 0xfec46482c3084a 0x1b3c02b86af0bf6) (w 0x8e471743fb87ca 0x233451588db0473 0x22243c3830907f6 0x3c7438c87730ec2))) (q (q (w 0x12c1f28845146a 0x1f9417d43fb8852 0x167447e83e5108a 0xfec02b830906e2) (w 0x1c02025c04b0852 0x81477483170022 0xd8c1238f650e12 0xed41968329071a)) (q (w 0xbee16183e5084a 0x16e43df85cd1c31 0x14a429383d3095a 0x3c743b9831701c2) (w 0x22b21fdc8450fca 0xfea214c8a91792 0x111e471842b8a7e 0x243c209887f040a))))) (q (q (q (q (w 0x20845e480ed064e 0xb0c44487870d5e 0x113e02580308893 0x23c436a81651145) (w 0x3a1222bc90707ca 0x1864238809f0ada 0x9140a9860f083e 0x241c1c3864b18ba)) (q (w 0x16ac02588c70586 0xbec48c409f889e 0x1dcc3b088890f0e 0x211451a8f1d0e32) (w 0x117e07087c688b7 0xe9e3ef84bb074d 0x119e38887090e02 0xcb419482050406))) (q (q (w 0x54c22f8b51062e 0x192c62e838d048e 0x231c161845b070e 0x1dcc38c8a35013e) (w 0x113c1f28f1d108a 0x12c02b86af0bf6 0x116e0a9845e813f 0x3ba407e838d0e01)) (q (w 0x23da235cf73062e 0x3e0a239cbc917c6 0x1ec522427d84fa 0x212c1268247065a) (w 0x24044518d0308f6 0x235413e88f1070e 0x231c4838205074a 0xf9404f804b11fa)))) (q (q (q (w 0x1d844448787089e 0x21143f28f1d0e32 0x243c1d288de84fb 0x1d1c00a82a688f3) (w 0x25b41268f730106 0x81477481810772 0x1dcc3b083e50392 0x6d442287e51e3a)) (q (w 0x1bc12687008107 0x11ec7748d031ee6 0x23f44808ba50106 0x11d44638907070e) (w 0x27c184804b0bf6 0x22243c3844f07ca 0x9f478e87730ec2 0x23f41d288d48097))) (q (q (w 0x27c0258083918e 0x2fea025c44f07ca 0x5a204fc475168e 0x3ba407e8701049a) (w 0xcbc43f842b11c6 0x38bc18b8f73064e 0x1d8448788fb040a 0x5a61618f1d0ee6)) (q (w 0x238c47e8dff07f5 0xc5c052870101fa 0x31741c6828b0e12 0xa5c14d83270652) (w 0x3e3466783870c96 0x231c1618f8302d2 0x12c18485ab013e 0x1c643b988890f0e))))))) (q (q (q (q (q (q (w 0xec213ec0571e3a 0x3f9c35f42a78612 0xcb420a444f8d16 0x2bfc073896d05d2) (w 0x105678e87730ec2 0x128c3e68f170319 0xa7c0f688670d2e 0x113c4718415052a)) (q (w 0x2e7c1848bfb121e 0x113e02b804b08ea 0x21dc2e6859d0861 0x1a5c109818d0d8a) (w 0x333c14a832703da 0x231c22780df1f1a 0x22243c3827d173e 0x7b602b804b0612))) (q (q (w 0x1b2a13ec3f312f5 0xfce6638213197a 0x1bda218c457118d 0x5a41c38c5d08b6) (w 0x3e0c21888c70586 0x15c0f685ab013e 0x10da0b4c3090096 0x634361844f8b3a)) (q (w 0x18c473a83d10d2e 0x331c1a7834d03f2 0x196a22bc30907e6 0x394c2ce8605086e) (w 0x3f24801848b03f2 0x115c0ed81d70946 0x7b40e48169173e 0xf420b4c0570096)))) (q (q (q (w 0x58e65f8ccd02c6 0x3dca0f6c63d03f1 0x8147178ee91116 0xc5a21bc8df121e) (w 0xa2c6ed8ee9046e 0x192c7c68329049a 0x1e1c1618437199e 0x3c743b987611112)) (q (w 0x31a40b188e3118e 0x16ac0ab816900ae 0x3f447141638096 0x31746ed83692072) (w 0xc5c43a83270652 0x37c66783871f1a 0x241c4788ba50586 0x1e1c1848163118e))) (q (q (w 0x28d478e87731112 0x55c02b8169108a 0x8e20b1c04b0b56 0xf9446388d5174a) (w 0x1c643b9830902c6 0x2c5a0b1c1691e3a 0x247c2958cbf038a 0x13442ce8a6507a6)) (q (w 0xec442287e50a0a 0x19d443b41c58612 0x714464890f01be 0x71618483b109a2) (w 0x1d6c446802d10b9 0x23c446389070ed6 0x22243c3819d038a 0x15c0b183b102d2))))) (q (q (q (q (w 0x18bc3d8419d8612 0x21bc42b83f30426 0x7141d288fc838b 0x1d6c7c68327052a) (w 0x231c23c80df199e 0x5a444487870096 0x674471816300ae 0x55c2278002833b)) (q (w 0xe02b804b033a 0x58c001808307c9 0x2dc78d400382d2 0x1c3401f8be88097) (w 0x38bc19981f10522 0x3f407a83830702 0x2d441f290c50ee6 0x208415082c31e3a))) (q (q (w 0x22ac70b88a91136 0x302c46640578612 0xe0c6cf4083919e 0x3124422832d0652) (w 0x245c4108bc9016f 0xc2d785fb0546 0x2fa2041c0830586 0x38bc3e381530522)) (q (w 0x3c745a8877301c2 0x5a646381638586 0x20c001811d00ae 0x1d643c2419d8662) (w 0xe1c3c787730e32 0x1c3425d866e846f 0xc5c3a382030b42 0x91c22f81f10e12)))) (q (q (q (w 0x3c7c1b1838d02a6 0xca43b98719146a 0x3c7442283b5065a 0x67446782c302c6) (w 0x17ec02b808307ca 0x15e001811d0b5e 0x22243c382f70475 0x20e02b8905118e)) (q (w 0x3db20cec0fd0841 0x67438689050666 0xdfc1b1838d048e 0x19ac25d86831c82) (w 0x1dcc38c8a350cde 0x16bc2fd8f1d108a 0x55c2ce82c307ca 0xc02b8083118e))) (q (q (w 0xcc40b188a280af 0xe3412384668473 0x192c19683290477 0x22ac48e8163070e) (w 0x1c6451a819d0472 0x17ec78e88450ee6 0x231c02b82c307ca 0x20c001811d0b5e)) (q (w 0x58c11b88ac80af 0x55c15140839e3a 0x8e600180570b4e 0x2412126cee91115) (w 0xb6c44242398472 0x179426b8cb303ea 0x169c11e82691896 0x241411c806484d3)))))) (q (q (q (q (q (w 0x252c3b982dc80cb 0x17345b042399e3a 0x169c11c895303f6 0x2d841198cb28473) (w 0x7e2119c5a70686 0x53c17e8a370462 0x2c4c06387708547 0x40c084831509ee)) (q (w 0x228c0fd82a301c2 0x8cc03281c9023a 0xc02b85a702ae 0x3c541e240c78612) (w 0x7cc0a78e830206 0x31c73e833703ea 0x1940e4811d1146 0x15c2d381570466))) (q (q (w 0x8e2063c3090006 0x89419880c71cc2 0x15c0018065004a 0xe1c19540c7920a) (w 0x231c48389011112 0x42648280c70662 0x1d0c2ee868d0d69 0xa6c0ee873d0ea6)) (q (w 0x4314416829f052e 0x14c41c388890ed6 0x191c2d783e50a66 0x241c4788239118e) (w 0x9a4032811d0662 0xc2400180570212 0x30ba02bc905018e 0x1cdc4d1869f0b7a)))) (q (q (q (w 0x331c7e840658a7e 0x331c07c86ca818f 0x31c31986e681f3 0x31d2084c6a10746) (w 0x15f421c86eb18c2 0x33145bb411d8c66 0xa84326414f8bd6 0x170c118808e8473)) (q (w 0x2082134c5eb0b8a 0x231c48082c3016e 0x1b3c35785af0bf6 0x197205bc0570006) (w 0x47400283f900ca 0x257c6af812318ea 0x3d8c7f98ead16a6 0x368c51c82af0d3e))) (q (q (w 0x18b455a899b005e 0x2dc2f181570072 0xc02b8309054e 0x3e46758efc800b) (w 0x42401290b304a6 0x75c0978dec805f 0x301a032c6a1018e 0x7e431a8cb30bd2)) (q (w 0x946ba826900ca 0x2a6402a90ac816f 0x18cc5568b470c1a 0x2d1c134405580ca) (w 0xc9c07c4065829e 0xec4097846102c6 0x1947a081f9181e 0x15c18480b700aa))))) (q (q (q (q (w 0x231c00280250006 0x74c01789ce80ab 0xcbc07c8874805f 0x42cc0178163064e) (w 0x14012800300ae 0x17d41f6402f918e 0x154017806591e2 0x141f28003118e)) (q (w 0xbe3228e82800b 0x29b40054055800a 0x45465f81190712 0x9042e180c90046) (w 0x15c02a85e300d6 0x51a011c003000a 0x8c63484391982 0x54c5194023800a))) (q (q (w 0x28d41618be90cde 0x1674122860b108a 0xca419683ee80ab 0x3c7438c8163076a) (w 0x32fc0e540b78586 0x19bc25d80b6818f 0x231c1618031033a 0x21143b98a350762)) (q (w 0x31c471859d1e3a 0xc02b80050046 0x332c2b040b78612 0x75c57f41099b6a) (w 0x331c27f808b1402 0x7e43fc86a3170a 0xa541568feb07a2 0x2edc71e8c9b0956)))) (q (q (q (w 0x1405b82410bc6 0x29c2045c00300ae 0x163c10a819b000e 0x382c20e8a17055e) (w 0x36ac49086cd09f6 0x22c30281091602 0xc2405b85e3018e 0x8c001800500ae)) (q (w 0x184c02a88c68117 0x15604584390046 0x211451a8a7b0cdd 0x167402a8d07095a) (w 0x1232011c08b0046 0x331c7e740558b82 0x43419486248117 0xc205bc8211892))) (q (q (w 0x1421840c7800a 0xcb411d83628213 0x67404183b50652 0x21143b98719146a) (w 0x231c16183e51e3a 0x31c084c109036a 0x1400185af0bf6 0x361c7fc41158046)) (q (w 0x241a08cccc71fe6 0x2f8c478411d800a 0x1e1c09d41239146 0x474463813b9112) (w 0x45400280570006 0x128c5088642823b 0x2e8408c81db1dae 0x19446341578bc6))))))))) (q (q (q (q (q (q (q (q (w 0x941f281570192 0xc240118115023a 0x8e00280570006 0x1e1c420903311e1) (w 0x1674463890719a6 0xb340f3829511c6 0xc2406382411e02 0x8c002800300ae)) (q (w 0x3ca419380e680cb 0xa541558e090d56 0x1940638ed11e02 0x7dc002800300ae) (w 0x17d404c40658046 0x1f1a04cc983139e 0x3e5c005820d02fa 0x231c161812b0132))) (q (q (w 0xe9a04cc00300ca 0xca419680890e22 0x1e1c38c8a3508f6 0xe1c4448f1d108a) (w 0xb0c483890111aa 0x142d785fb118e 0x1941f2802304ce 0x3e12044c0990006)) (q (w 0x3c0464d82ab097e 0x15c04c80891da2 0x8e01180050006 0xc2d785fb0211) (w 0x160118065000a 0x15c0028f490061 0xf42011c3090006 0x196004879b20da)))) (q (q (q (w 0x136c0fb83cf005d 0x19427b8f3705b6 0x169c7a484c31986 0x11140bf81468113) (w 0x1edc0f9802e8133 0x147c21c83d10bd2 0x169c7a4823d0132 0xf3c0fb8e22805f)) (q (w 0x13dc79b84db05b6 0x240bb40998b4e 0x2662d38099000e 0x22404c802f0761) (w 0x15c7a48023004a 0x8e00283090006 0x37841e8840d00f9 0x63449e81310d2e))) (q (q (w 0x169c01185e31206 0xc240018057000a 0x161e6855e8007 0x242a011c53f06dd) (w 0xb1483f402f8f12 0x34c02bca490e8a 0x1bfc1948d0304d6 0x21b410285cf0ba6)) (q (w 0x429c83c88cb119a 0x22243c383091192 0x28d43f28f1d0ec2 0x111a044c003108a) (w 0x21e42098205064e 0x1e1c4888909084a 0x28d416187731112 0x3c743b088450112))))) (q (q (q (q (w 0x3b448986af0006 0x22243c389111816 0xecc71740998006 0xb0c30a82052162) (w 0x40e48188a3c818f 0x31c40f882030c32 0xa84410810d1a06 0x31c48583611406)) (q (w 0x18541bf83810706 0xb0c04c824f211a 0x20343c383090112 0x3c743b987611112) (w 0xb9c5bc40898d9e 0x340c2888a490cde 0x29942e980fd01ea 0x232c46682d1040a))) (q (q (w 0xc2446490a720f2 0x28d43f28f1d0ec2 0x10ea04cc003108a 0x244448482fb0662) (w 0x1dcc3b088890f0e 0x211451a8f1d0e32 0xf9404c86cf0006 0x117c7c940c98112)) (q (w 0x4234063857902a6 0xf9404c80c9049e 0x1dcc3b083090112 0x121c46140899e3a) (w 0xf4c211847f0922 0x23445328b33158a 0x232485388cb119a 0x21143f28889101a)))) (q (q (q (w 0x2240018aaf154a 0x244422484848133 0xc44487870612 0x70a064c0990112) (w 0x426161824f018e 0xe1c102846b07c9 0x245448480c9046e 0x22404c82c30212)) (q (w 0x3c743b087730e32 0x276c60240898006 0xe4c63840999ac6 0x270c60240c98c36) (w 0xa84539411593b6 0x2dc488411d9222 0x28d416188890f0e 0x74437340b7908a))) (q (q (w 0xfc30c8701015a 0x340c3848c710406 0x1e1c150810d12e2 0x3c743b08889101a) (w 0xe041bf908d049e 0x51e16186150706 0x35e40abc4dd2121 0x2dc0a3890082ef)) (q (w 0x1b3c2d78b250d5e 0xc446380030112 0x13e406784dc8113 0x2de2c09091035a) (w 0xe0c07a81fd148d 0xfc2bc8d030702 0x23fc127908d0c2a 0x1dcc161819d0ec2)))))) (q (q (q (q (q (w 0x51e1f280031e3a 0x54c0dc845f1151 0x2444046908d0af2 0x22400188c7028e) (w 0xea417a86408113 0x224001830913d6 0x5f60788aca828f 0xca41c9880d18e1)) (q (w 0xa844108c491112 0x17a4077417f9816 0x40b47928c210b0a 0x244a0cdc6952052) (w 0xd4a0cece8b0532 0x224605819d0542 0x3c743b086cf118e 0x24da0cec9010006))) (q (q (w 0x231c12783090542 0x42c20d6c00311fe 0x242c48b83c7076e 0xf9447f88a3035a) (w 0x3c743b0819d0392 0x6760018001118e 0x3da20d6c4631b15 0x1cf43a387430b46)) (q (w 0x3d444541b58e76 0x1f4c11387a88387 0x176470e861d0086 0x168c3488e4d0c06) (w 0x7c43ef87a31052 0x1f9c3e0882d0e22 0x80c0fe8aaf154a 0x3c743b0824f1a06)))) (q (q (q (w 0xcc423d83830702 0x7720e5c8890f0e 0x1e40da8a4516ba 0xe041c181cb00e6) (w 0x11ec0fe8203070a 0x16bc36783311a06 0x1d84444878707ca 0x93c5578aa51e3a)) (q (w 0x4463890511fe 0xc5928089033a 0x12b41ea851280e7 0xadc15c90991356) (w 0xf941db82971f12 0x67678e871912a6 0x291438481c316a1 0x1ce0398900836b))) (q (q (w 0x2f620e1c53f03d1 0xae413883bd0616 0x115468e837f1f12 0x1c645528e4d0c32) (w 0x3c7455788190f0e 0x167447f824f1112 0xc3678073028e 0x241a039c8c70112)) (q (w 0x2eaa02ec90100ba 0x1a5c2bd85410996 0x80c18a4089907a 0x1cc02e88fe828f) (w 0x245202ec8c70006 0x51a039c9111792 0x206c2e2414781fa 0x128c00e848c8397))))) (q (q (q (q (w 0x814867401d9dae 0x38ba0e8c8c9072e 0x1b3c18481d1174a 0x3c743b9833107ba) (w 0x64c57d829b052e 0x644378815683a3 0x50e184814311e2 0x23c46d6844b124d)) (q (w 0x40e4380803d0286 0x7c45f48153014a 0x38bc101828b1baa 0x74446383811d6a) (w 0xa5c78e877307ee 0xf741bf8afb0536 0xc2d6833100ba 0x22243c3833109b2))) (q (q (w 0xb40f0801c807b 0xcc464a83f710ba 0x29657d829500ba 0x215c42d88050dd5) (w 0xb4282872d10c2 0x50e1fb80030612 0x2e9446a824d1ba9 0x16a4052814311c6)) (q (w 0x1dcc57d80030612 0xdfc5578aa51e3a 0x325401e88c70702 0x3932052c33107ba) (w 0x1984430840d18ce 0x36cc30c85e51f3e 0x3de446380a51af6 0x2abc5528c950006)))) (q (q (q (w 0xf741bf8afb052a 0x136401e833100ba 0xf619888890f0e 0x18546ea82c11115) (w 0x2412052c32915fe 0xf1c47e403d807a 0x24da0a1c3e50392 0x93c1848143076e)) (q (w 0xf447f83f7118e 0x7f40da41438006 0xc8a0abc01300f2 0x186430a8e4d056e) (w 0x64637486e506fe 0x173432d80271ec1 0x1adc35a8a610a5a 0xad40c886830d36))) (q (q (w 0x1cfc29981dc804f 0xae446a81f1033a 0x185414f82970536 0xcc447f83e5218a) (w 0x17940e58f6a833b 0x3de45ec8db303f6 0x9c0ce837f076e 0x20b432383090326)) (q (w 0xcc45578aa51112 0x9e47f824f0b5e 0x173441283810d21 0xa5432d8797218a) (w 0x206404b86190b46 0x122c2118ae10c02 0x2a94444882d0946 0x23ac4784097955e))))))) (q (q (q (q (q (q (w 0x54c0ad8f9f13ea 0x4314806819d052a 0x16bc19888ff0c8e 0xe040ab8bd882b7) (w 0x23540ad83b70706 0x58c01381d9012e 0x50c2d788c7049e 0x401c86cf0662)) (q (w 0x23fc1f281c907ee 0xf402e87e70f82 0xed430a40278006 0x9fa01ec1630586) (w 0x241204bc2b51f72 0xaec1cb4027804e 0x2f1c6ce90228287 0xea417982f51e9a))) (q (q (w 0xa6c0a1415793d6 0xf74073831104de 0x25b20a1cf1d0ee6 0x286a0adc249052e) (w 0xeec11880f9197e 0x8bc75e86430c72 0xa920b1c5e30b8a 0x1c642cf820b0496)) (q (w 0x2abc55287e51e3a 0xcb44228a350586 0x1dcc3988e2e833b 0x21e20dac8c71e3a) (w 0x8140638149088e 0xb0c78e87730ec2 0xe0c1018a468293 0x18540ae81611eb6)))) (q (q (q (w 0x1dcc0a48909200a 0xe320a4c2c31e3a 0x3ba420a87010766 0x3dcc21588e301fa) (w 0x814063831710f2 0x3c7438c87730ec2 0x31e19783270586 0x42c081817711e5)) (q (w 0x77c00981c72072 0xecc50181f117b2 0x18540a9837f0706 0x242443b824f200a) (w 0xcb40a488a3018e 0x6d41938329065e 0x9c46380030586 0xc18485a902ae))) (q (q (w 0x3e7c6104013804e 0x136442e82950322 0xc9c64a80e711fe 0x58c2d686951d82) (w 0x1e1c55280130bc6 0xc244638889155e 0x4e013805d0006 0xc18485ad02c5)) (q (w 0xa92063c05d004e 0x5a445140fd82b6 0xf9478e8773174e 0x40e46382c30026) (w 0x231c081819d11f9 0x1abc367805d0c8e 0x40e00188ff004e 0xbcc7a681951fa9))))) (q (q (q (q (w 0x27ac1d4903709e6 0x16a408186951b4a 0x9401380030612 0x31e06381038026) (w 0x42e1e58dab1969 0x31c34a89f701de 0x9c00981030bc6 0xe442a2401380ba)) (q (w 0x22243c383bf01ce 0x3eaa013c8450fca 0x42446340c7865a 0x4c78e87610ee6) (w 0x251a077c00311fe 0xc4418a83910536 0x22243c383bf01ce 0x3542081cf1d0ee6))) (q (q (w 0x427c24583d319c2 0x35cc6ac410994c2 0xc24000818e8293 0x4c48341578026) (w 0x126c6aa865e82c3 0xc9c0b4c87507e6 0x37c077805d1dc2 0x1e1c6678f8d052a)) (q (w 0x55c0b088c71112 0x24120abc8a3118e 0x22243c381611d9a 0x3dcc1884161918e) (w 0x1e403f888b148a 0x238c0848ee911be 0x16a418485050b0e 0x21143f2877301de)))) (q (q (q (w 0xa6c0ad820500ba 0x1d8446389152162 0xc009890f1e3a 0x222c4018dd880f3) (w 0x237c7748a9d15d6 0x784016801d11c6 0x1e447d9001112e 0x56c14a829f10ce)) (q (w 0x418c48790b1040a 0x1dcc3b08647122a 0x4c5578aa51e3a 0x5840ab88c70006) (w 0x29446a401d80ba 0x37c0b4402d91fe 0x333c1938f8d052a 0x333c01688890f0e))) (q (q (w 0x1740b0801d070e 0xc444878701de 0x7241b2401d918e 0x41441dc88fd07ca) (w 0x222c19f402d870e 0x37540dc803f062a 0x81480683b90582 0xe1c828864b01b6)) (q (w 0x260c48388fd010a 0x93c78e87190ee6 0xedc1dc8180807f 0x72448790b1040a) (w 0x231c01f802d07ca 0x4c78e876111fe 0x52200ec01d0006 0x2f0c2ca402d8b0e)))))) (q (q (q (q (q (w 0x1140a38d80807f 0x1c443ef80458b46 0x36c14b829b201a 0x20c4839051070e) (w 0x16bc19888c7049e 0x1c643b98001003a 0x23fc1f280131e3a 0x11203cc1610006)) (q (w 0xa5c14d900d0e8e 0x36c01e8dd50772 0x22ac52e9051070e 0x23fc03c88cf123a) (w 0x1dcc000801d0b5e 0xc0098f1d0e32 0x241a000c16107ca 0x186471e829520a2))) (q (q (w 0x2abc55288c71c9a 0xc244eb859d11fe 0x74001801300ba 0xe45b80018002) (w 0x12009c021085d 0x34b41e84005879e 0xf4200ec187197e 0xf60c38cbf1426)) (q (w 0xe2a022c4cf04f1 0x22241678821101a 0xc1d783f680bb 0x1d841c0810680f3) (w 0xa8478e8c491042 0x40e688fe80ff 0xe1d780028107 0xe041c1835f0075)))) (q (q (q (w 0xa846249073013a 0x22a445288a10016 0xec86588f08077 0x2abc28f89ef0846) (w 0x2d1c20c88e31d1e 0x3e0c03c83b10036 0x32aa01dc8c70b56 0x32fc4f985271426)) (q (w 0x384158893311c6 0x208439c8867064e 0x246482b88fb00e2 0x11d4557847313de) (w 0x3e0c2fd80790762 0x231c01d88a30b56 0x139434584268077 0xec480807903d6))) (q (q (w 0x5d409c858e814b 0xb5c26b8045156e 0x4ac21f81850016 0x27ca022c0790036) (w 0x384206dccbf126a 0x119400581e5198e 0x24cc06d88e31d1e 0x219c0708a01064e)) (q (w 0x1c449886ff12e2 0x1c5c3c3891911f6 0x10a43f3888908e6 0x11403c83b10036) (w 0xec05283b1118e 0x1160a682088077 0x108c43490cb10e5 0x3d9430980f90676))))) (q (q (q (q (w 0x9141ad86191e62 0x2934406807f18e2 0xe041c1832713de 0x20841508aaf1112) (w 0x17ec35780011892 0x238c0a686cf0b5e 0x1e41d8801b008a 0x1fe1a580f8808b)) (q (w 0xec46380451201 0x2d8c7a040458062 0x2dec6618b7d00ca 0x6c01d80450b4e) (w 0xf4201dc0790762 0xd485089671aae 0x41484480cf205e 0x72400d8e8f0016))) (q (q (w 0xd2c4c189cf004a 0x12c005403583a6 0xd44e7801b0256 0x97a022c0790762) (w 0x3cc424e805f19d6 0x12e03c807f0b0a 0x1b4421190b50c21 0x91c63890cb0c32)) (q (w 0x27bc40682bd048a 0x3c7c5ed8fdb218a 0x24041508aaf1112 0x12dc2d786af027e) (w 0xf9402288f1070e 0xd40258907118e 0x74c4e7898300f2 0x12e451803b0762)))) (q (q (q (w 0x330c03283010015 0x11402585a716f6 0x1e41d8801b006a 0x13a201dc03b004a) (w 0x1d47b882c9104e 0x2934174804580f6 0x2c04e8aaf1892 0x1abc00090a710da)) (q (w 0x1e400d89010076 0x23a025c12b0762 0x123421983d10822 0xd22032c96702f2) (w 0x2184005824f013a 0x1c403a82d500ca 0x1d841c08383064e 0x478e8c491042))) (q (q (w 0x4ac00d89010542 0x1e401d80050762 0x2202002c6cf0096 0x41c41c286192062) (w 0x14552837f1136 0x240401d8aaf1892 0x27403d8a48800b 0x234400582210eba)) (q (w 0x1f9446588c9214e 0x208462482e9108a 0x418c1038bd88097 0x2f2416a809d00ea) (w 0xba4025800b0706 0x3c7462488210ec2 0x226a025c2a10002 0xec002804b0852)))))))) (q (q (q (q (w 0xec403c801b1202 0x29c33740058256 0xba402280cb097a 0x23145578c49149a) (w 0x233444d90a710da 0xec03c86af0002 0x7c42e98a408097 0x19603a8f71040e)) (q (w 0x38c47186f910f1 0x574802873901e6 0xb52047c079058e 0x2084174838300ca) (w 0x1d8400082a11892 0xd741b340659e3a 0xbc5dd821f01b2 0x194485808d1222))) (q (q (w 0x26dc5528761011e 0x1e43578aaf1e3a 0x14025803b0762 0x3e9410340658d9e) (w 0x7fc526842d0e22 0x2abc40c82e90706 0x93c0738aff17b2 0x282445088a70542)) (q (w 0x12c03288a9114a 0xec03c86af0d9e 0x2a002c031000a 0x6c018c12b19f6) (w 0x34ba025c5a900f2 0x2eec5af40659bbe 0xadc0328427011a 0x12c46385a913d6)))) (q (w 0xaa4039408d80f2 0x231c239808d20ae 0xec1d880010096 0x4ac213404b800a) (w 0x27ac03282d70016 0x226c4548bc9115a 0x6c2d480050096 0x1601d80790762)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1523871),(2,8855473097106817007648),(7,53174921293816299727917475598088454154),(9,5132066196407472388682942389018738),(11,72845861084894750093549713),(12,9150287688078612226075),(13,136903090692231),(14,623997044324401698825708150899),(15,1058472920454586482),(16,14161666199),(17,1121516718168154259),(18,1761313),(19,2535598339919610714131736020959264),(20,127008023109785),(22,623997044324487279315605119090),(23,8855491124144945102947),(24,8338914723446846963826),(26,75264303276667035645624353),(27,9335174026807401980018),(28,139104395567159),(29,1080993117078241438),(30,623997044324401698825640763507),(31,37783064406563713448386600),(34,61479310120983581590561909477451489298),(35,3357541635535877136390),(36,76473745654668520271782003),(38,8597106069191733158024),(39,72846451569883780872028183),(40,465521978768795551508016021619),(41,1058464124160835791),(42,1040456322452676775),(43,4125806661722910745488932868929089597750968326),(44,113812741488672),(46,5030631847935171377664461749674016),(47,936862535705043083),(48,968390482010407065),(49,8634116677870652891271),(50,76473745650164372231331954),(52,527426233476203905599208038538),(53,1121528813870399654),(54,9335174030109829619916),(59,75264524660127114785833074),(60,2031802),(62,9187564043225643221106),(63,9335174024611533086873),(65,8855491099954816442400),(67,30239791251481),(68,616563963110808357464184070258),(69,1121530461325533337),(72,65289926773522866186215450),(75,5132046386645912025092207265587314),(76,5132066196407619976145780923236467),(77,1072090532207288853195393327126),(79,9335174030111171952847),(80,299616249887921613548036505622),(81,1139543211708235809),(87,1121523862712033394),(88,7896026205551422775430),(89,4462669911486872350414054800588938),(91,5131991912145547659635698408038515),(92,2535583483127539239161829783756826),(94,35893496844314223907341769931154948241),(97,990912326558498963),(98,59489240974911546821687636308655530022),(99,59485386977857125768495071762244272166),(100,61147023404446352143336129904047980592),(101,409845160357314579),(102,9187564034427402395801),(105,63229100089351),(106,968390482211733654),(108,166030081343529),(109,75263565303319644351897714),(110,9335174024612539990130),(115,3758489632),(117,623987672086856398450318598176),(118,1441214006856777753),(124,9335174024611533095065),(126,4126125196258468221875584620486876022484443191),(127,886458763679773548575596142614),(128,4612230971576566300678),(129,309519466347278630025223782432),(132,886441239347352600868712931366),(133,9335151512112833700045),(134,1441214006856851488),(136,76473745551076932749303922),(137,9335174026811630346354),(138,626472924366164547868888203418),(139,927798153993445398),(140,9187564043224837619865),(141,7708172355278779772847694530707482),(142,96723216235223459558146080),(143,8855473083357954768918),(144,963870386419859607),(145,981871588574453792),(146,68722698330144),(149,14698537099),(150,76473745654668521144508530),(151,1139532211961094177),(152,1085496717980836020),(153,7895918115859816964126),(154,9150666024536668110878),(155,616566985867926131068355354738),(157,623997044324473712984405270560),(158,114857251103395483030028348),(159,119859249930267),(161,307043888500162773132316508188),(164,76171514199766513118511311),(165,1819630175345082400),(167,9187519004480456212649),(173,1360145918250639405),(177,9335174030110903517366),(179,93700901424897285605965855),(181,27202970889757340920266758),(182,35364179619045444489150503),(183,30830486416546749686562822),(184,41210936229538909918150507829535121522),(185,963870377963151386),(188,116562125734033),(190,50179594204055519082128993680099565574),(191,4612194984565754224672),(196,5050916745209433633302956179152928),(197,5801383212056397883288890477117471),(198,9187577556224219463794),(203,1135020366264647741),(204,53337808909400814550790875937740398618),(205,626472924033776341080682717217),(207,76473745627647470988599449),(208,66195440839381188409868402),(209,76473745627640326176055410),(210,1035947225468428422),(211,1072093857159130172446988386336),(213,103911029956634),(214,130306356666573),(215,68726657867802),(216,247724370401951767),(219,311),(221,130870426101180830799241248),(223,1288047087694594070),(224,1139543211574140983),(225,1121523315238363289),(226,41377110011414071529736563980801081360),(233,10604445729),(234,1040430481513177223),(241,6490997545790706143305672766152736),(244,127008090284239),(246,9187564032777866510481),(247,111234457600773039487164461),(248,222104838832168),(256,13208413748962376736809),(259,3800263490556664102922),(263,1085496717511090207),(265,1121513417552896114),(267,8892389116447519326322),(269,1121523315238363340),(271,60150082125198666234387639801284591648),(272,1612345298024603689),(273,891425031574052344718489616454),(274,9150643533480527052914),(276,222656137936902),(278,127008023109782),(281,74962256311735307656568946),(284,202317723697256),(287,132506654990537),(288,623997044324491785664011559027),(289,616566985314505793359047762065),(299,76473450479741743759220851),(301,1085494517682020487),(304,596756922039106047840857882655),(306,1040445326933696657),(312,558506282278354993),(314,6693457639999320171120349900070922),(315,767592345192441855355444781078),(318,968387733029593223),(320,16624648679265192862998538),(321,563013182521040949),(324,8892389092256384262289),(334,517972787999858726),(337,614083548195174838264646516872),(338,503677388511116232134092336718140674596908),(340,34458333727990772299718682),(344,57491443557272826046170042417432182807),(345,1139547609688113266),(351,37480943641132247355310118),(357,23576710133417695275835402),(358,1121528813870309583),(359,1117024661197520928),(361,102816485367922),(363,100617327632498),(364,102816350888050),(367,69521278119894782356971552),(373,1139543212648005808),(375,121510599196879),(379,96723400707168341942788128),(383,61484137663792733836753941482558447643),(385,8634067138824708964486),(387,8892389116448593272946),(390,34760565164878382554742790),(393,8892389116448727556210),(397,76473708761182573486997692),(398,9187564045425673175154),(399,8080367521303252688919),(400,32438881607709),(410,391858252256043039),(414,284758549830647679442032517142),(416,4169450606049607680042),(418,309521583996839002460630941736),(419,995412629731557490),(426,1139543212648259791),(427,8523382168583600185458),(430,20605468108577185647608628124340977695),(436,7505108117011849831872943969165362),(439,986407080079597715),(440,9335174026812032729202),(458,1135033560404377661),(459,37478951172067865624117276),(478,175925887434800),(479,175925887434784),(480,175925887369248),(481,66194370739048437453832234),(484,8486470661086244921458),(491,6288294727676274688678202649796656),(494,4026990624),(497,626472622171603138406864511090),(498,704545),(501,9335174030109896728734),(505,9187564028380088311922),(509,5050854846392788943917650935169062),(511,626472622171607642006491906256),(516,747734221765796387574675398674),(517,26297162157928485549760538),(519,9335174026810757849202),(524,5132066196407472397690141375299699),(525,76473745609623726764548210),(527,9298240006267967348906),(531,76473745551075277307519008),(535,626472924366146531821647741042),(541,6491138687271034112440052677541943),(544,76171477279255116385763442),(552,1630361895557537869),(558,8671010155020405497970),(568,138554573168781),(573,175929444237368),(580,114363102478407),(588,3099417838839076028432),(609,9298240006267967594703),(616,120410953375858),(618,118211661160562),(619,120410684416114),(626,9335110967620418527346),(632,136904701567183),(643,11437499269896189689875),(646,1085497266797142220),(650,1540279456911474710),(651,8671010164368804855922),(652,1540278906820018198),(674,7261399777570449922909246882938918),(683,1558295504352788506),(707,1121520566727778418),(709,65289927304997659861041304),(710,616566986015693764833307975794),(712,886441239347285044675279118434),(715,4243233078744013463607),(716,12618090908207934595091),(723,129208120270962),(725,15436898419),(726,15705333875),(741,9187564045424867795058),(752,891425031574052344718489354278),(760,8892299034010014236811),(772,9335043406478376927403),(785,563013732679770189),(787,61964384938171274156474513),(795,1058458625931436205),(798,1121528812594897041),(799,9335151492319476555933),(800,9335174029561348718773),(808,1085494517749325969),(809,1657386792259289136),(810,1040455773166624950),(818,1441218405239021600),(822,47834259308566),(825,9335174016915689930866),(827,75264524660127114853007474),(828,9150666037732418633760),(829,134155586650226),(830,134154512908402),(832,124258908258418),(839,36272091640008665385730100),(841,136351656583200),(842,139104933027954),(843,136905641074802),(854,9298276030114096889970),(858,1693419988130267192),(859,1693419988130136120),(860,1693419987324829752),(862,1139547611097399374),(864,9335137998013873062076),(870,132505983983792),(876,1711436585663037500),(879,563012083009683516),(880,247724370334834713),(891,1035927973544738838),(894,72846488431799449416040480),(895,175929444237344),(896,213856219643910),(897,1035945575932575878),(899,218254266155014),(900,213308745809960),(901,34456525915544702910005266),(902,222652312666118),(903,224851335921670),(904,224853617901608),(906,11807033199947459985440),(907,3514655),(913,62129386946608),(917,34456525915544701768908806),(924,17594266632214),(933,120960977133715),(935,1053936331586150541),(936,3186987),(941,1441220604194979857),(942,4612203994514123972650),(943,3481903),(944,3547439),(948,1697887849535553558),(953,3547447),(954,1040450824827379878),(955,3383611),(957,76171514199765411257778348),(959,9187514494833447780466),(961,138554573144173),(966,128107534688406),(967,3547457),(974,3318087),(978,10551929453568162258970),(982,10994750418568285085706),(987,8671014676762847412338),(989,1121531011081502901),(990,3449175),(991,63779392602162),(992,3514711),(993,1058466323184050376),(996,8486430115495794229287),(998,1085497266461343889),(999,3514715),(1002,1657439569421631536),(1003,986403780672577675),(1010,3449191),(1011,428),(1013,986406526230118514),(1020,136904768463029),(1021,116008879734918),(1023,75264635322574959376261330),(1029,1121523864994152632),(1032,544997684231667760),(1033,1085485721588998279),(1034,34457595853725325345423391),(1036,58830449360938),(1038,1396146674501820438),(1039,9335174009766783688818),(1040,7583760416),(1045,1966129),(1048,4169216392477416931360),(1050,977399330801057999),(1054,1040451924674601105),(1055,626472924144713527747822157938),(1058,420),(1059,424),(1080,963870386419859479),(1090,76171477279255116050219122),(1092,413),(1093,26105995282),(1113,8486213926214093299735),(1139,9150666050928169631776),(1141,9335038901779036323954),(1142,1049465171377447046),(1167,986407080079966322),(1168,14832836817),(1174,136354877808745),(1175,68722698223645),(1177,129206509478033),(1180,132505178595344),(1182,1058473471284658290),(1183,936862529195171882),(1184,119311441690777),(1185,1135039612953682121),(1191,3481959),(1192,517972787932479526),(1196,9150666024533581103135),(1197,74962256293718162583183475),(1198,118211393175687),(1201,13893214406),(1202,127007485247511),(1203,116562259992721),(1204,1116976278055346208),(1205,3547423),(1206,1360143716006101034),(1208,175929444204576),(1209,409868250168680467),(1211,13208918209852317950050),(1214,1035947225669755014),(1217,10604380193),(1218,842271545871089778),(1219,1396182408629731366),(1220,14943150779228091572246),(1225,8892366588004559020166),(1227,34456636623030742931537938),(1228,127243907139973097386860582),(1229,1139543212648366288),(1230,9335137998015013806219),(1234,1139547609016713330),(1235,1139543212648317130),(1236,1139531115805499549),(1238,3449143),(1240,5111783787106199814651092227203186),(1242,995414829023428760),(1246,707150362641645626),(1247,102814874558598),(1249,1139531116141191322),(1250,10469253151),(1254,986403230916870298),(1255,10604478497),(1256,16926990787607296603275286),(1259,76171514199766513923932342),(1261,139103053766856),(1262,3416445),(1264,16644489273),(1266,1139547609419415666),(1268,1040455773166624934),(1269,1139547610090455154),(1271,3416411),(1275,1139547610493419634),(1277,9335137993614417010803),(1279,8486484121853924925523),(1284,8633787858466026315806),(1285,128658296430691),(1290,118211795427475),(1294,3481969),(1295,28723617905),(1301,1080990366620844071),(1302,127007553347719),(1306,3449203),(1308,101716705247376),(1309,126456253825191),(1310,1035947773277192231),(1315,1918659564040838266886),(1316,3947837442596651810822),(1317,9298275992726473170974),(1318,3416435),(1319,121510397894811),(1320,1117021357562339383),(1325,136349642858551),(1327,8670960626971792859293),(1328,132505379938511),(1330,1612345298024710199),(1331,37782916774041237999403034),(1334,129207784136843),(1337,96723216208173269390852128),(1338,1139543212648317098),(1346,986406529451647123),(1349,1017933926738837618),(1350,1179679),(1353,990912327095312498),(1354,3481963),(1360,3984978645767349035034),(1362,3416427),(1366,129207784546474),(1367,416),(1378,1657393389933256784),(1380,36574286156372784414244886),(1381,747734221765796387574675292166),(1383,8154447284910453022918),(1386,9150670557827942711496),(1387,139102785249468),(1390,13825720464),(1393,3837386676579871416342),(1398,136903694032953),(1400,9187577558973267247304),(1402,14564319433),(1405,66524144861216),(1407,4026925088),(1409,14027448369),(1411,1139539913039519931),(1412,124259646742642),(1413,1017933926604423282),(1417,1040455772025569414),(1418,100065222246431),(1419,120410617782426),(1420,75264635128894884081246356),(1422,563016481593032760),(1426,136355548422176),(1428,9335174018562608398450),(1430,1441220603993653277),(1431,1121528814205796521),(1433,13356005721448725102666),(1436,1121528813870252208),(1438,1058472919313989746),(1439,1040449725517127830),(1440,13960339531),(1443,1139539913509298381),(1447,409860003831472150),(1448,30790016974870),(1456,1058473471284396146),(1461,113812741693515),(1466,13208413754460270772294),(1469,1121523315976364201),(1471,71032952232058840738758770),(1472,68722698215453),(1476,13892198475),(1480,1121511768218574962),(1481,75263639121825537983979703),(1487,132506923425997),(1488,1121528814138679501),(1490,15436529703),(1491,11437373169657520209951),(1492,12617969311018801094687),(1499,1121528814205984976),(1500,10470006845),(1502,124259109585010),(1503,9298244509318241714380),(1504,9335151511563212128460),(1505,224858516987944),(1506,9187564043225643262066),(1507,1139547608681250930),(1511,517972787932512298),(1513,72846488431799447536992288),(1516,3221569574),(1517,32989308600346),(1518,1085496717980688557),(1521,562999985160060959),(1526,995415378779332754),(1528,76171182131349938308202610),(1529,9298240006267967471818),(1530,1139547609419292786),(1533,9335174030111171772494),(1534,1558361475654434842),(1538,76473745650166570851860680),(1541,66528037232672),(1544,1139543212648267957),(1549,13356357008817132494890),(1552,139103053611165),(1565,9187537021627811831922),(1572,7583793184),(1578,1139534964968824946),(1579,1139534962686836850),(1583,9335137998015349203089),(1588,1085496717980950733),(1593,9187464955233519591538),(1597,127008761258150),(1598,1139540462862295195),(1599,1139539913509134509),(1604,1139534963089514610),(1605,56826413324833400894414988),(1606,1657463217445486696),(1610,3758358545),(1612,1441220608355901472),(1616,9298244509318174605513),(1620,131955220398129),(1622,121510733349021),(1628,1657391190910009447),(1629,1085496717980852429),(1631,136903762043084),(1633,1121523315976560841),(1635,136903761952921),(1638,9298280541962477576307),(1639,1441220604195176480),(1643,1139547610493149365),(1644,1139544860908806325),(1645,1139547609687875765),(1646,1441218404903288849),(1647,8117409652433872838689),(1649,108208048433055081739894822),(1651,224308023312483),(1658,97318256050320),(1665,166033839439910),(1666,75264524660120517112094834),(1667,130306826453197),(1671,1121511768487010418),(1674,76473745654661923538010226),(1675,113804889907271),(1677,129207314809039),(1678,1139547610761625714),(1680,1058466323519627468),(1681,114363102445643),(1682,8634112154473641828406),(1685,164380478373928),(1688,13893156939),(1691,986399382491603098),(1692,9187460451637516640371),(1701,1121520566325100658),(1702,9298244509318241714383),(1703,986399381619105906),(1707,1058460275534569670),(1708,76171514199766512648708300),(1710,8855256894083166822423),(1712,1121528812326559913),(1719,132505044304017),(1721,132505849684173),(1723,130304208887976),(1725,1139543212715114672),(1731,1121523315305160857),(1733,130306356666570),(1734,1121530463137489065),(1735,626472622134709627167352127603),(1741,1139531116543623282),(1742,9335174015815440072885),(1745,9335174031760506552529),(1746,1139547610090717298),(1747,1121515066619011186),(1749,1085495068377948360),(1757,1116992773749678110),(1762,136351656902713),(1767,118211392749703),(1768,113261911916575),(1769,129207314800794),(1770,26038665265),(1771,1824007878944710662),(1773,27112407089),(1774,119310904795334),(1775,124259378307186),(1777,981904030141407378),(1778,129206643695786),(1785,128107668996300),(1787,1121520564580032626),(1789,1040448076048335047),(1795,8670960626972531286130),(1802,1630433364417462314),(1803,819742001720664094),(1805,1302582),(1809,623994324019996184319509495980),(1810,8855486620552029077654),(1814,968387729405657226),(1819,1085466478122467473),(1820,132503232192657),(1822,1121528814205984944),(1823,1139547610761617589),(1824,1139544862318485692),(1826,132505379938449),(1827,990912328639144093),(1829,9187460452737296728210),(1834,1121524415823773900),(1837,9150548930945954291766),(1840,136353804386393),(1845,1017931725836279922),(1848,65288783476248604570755208),(1849,119311374590104),(1855,9298276032309361516649),(1858,8117414156033902870561),(1860,9298240006267967209642),(1861,9150666053128802877545),(1864,13872514559911175979064),(1866,128103306305670),(1869,1135041810433212531),(1870,7626810007714714941075601494573086),(1871,1099002568590942322),(1872,986407080079450226),(1874,1058466323049701515),(1875,9335169523759611019379),(1877,1139547609755197624),(1878,136903225057464),(1881,8486430102296889712670),(1883,1117024661197946937),(1884,1035941176207327271),(1888,1139547610493157490),(1889,119860592730187),(1890,7305743912039919829127),(1891,1139547609687761010),(1896,1121528813870252205),(1897,1117019163639873575),(1899,1085495067438088337),(1900,1049459124130234482),(1902,11437373169657520111647),(1904,1687583),(1906,1687710),(1911,118207768879242),(1914,5111707026057354508643886771110033),(1915,981902374229180438),(1919,136901614207129),(1921,1139531664151781490),(1922,1067467472507240593),(1925,91284894117785883143143462),(1927,139100906021032),(1931,1067482319538487503),(1932,517973337956999210),(1934,432),(1938,1139547609687883890),(1940,1121530463808970936),(1941,1067482318263410859),(1945,1085496716705767594),(1946,1085496717511073962),(1947,8338910223695174844530),(1949,9335174000970690699378),(1951,1751930493697449994),(1955,113812943544455),(1956,9335174026812368273522),(1957,9150404802557564420126),(1958,139102986346675),(1966,1139528917520367730),(1969,9335174032310597722319),(1976,27179343890),(1980,1139527816330846322),(1981,1139543212648169648),(1983,234211372563685394),(1985,1058470171944542394),(1990,68723436552224),(1992,111829881547431942942285874),(1993,8486322015906839584791),(1994,8043748803866770071667),(1997,1085497268072161425),(2001,124255217016946),(2003,1121523314298642585),(2005,7261399777570449922909246547361830),(2006,28590590910482),(2010,1116992773615460380),(2013,9187537018878160076914),(2014,69823546729544850863652978),(2015,1121528813870096557),(2016,131951999713392),(2018,136353267253279),(2019,9187577548526832779416),(2020,1121528812259319953),(2021,113261912768566),(2026,76473745587107379573063794),(2027,8707921672962383143112),(2031,1116992772810154000),(2033,131955221053552),(2038,31435871731116144759070751),(2040,9335174016363585175666),(2041,1121528813870317752),(2043,11843201539279130247199),(2046,12027736552154121953286),(2054,58827899101210),(2061,297140974715045566830726447156),(2065,76473745564587181741637746),(2066,32989040082969),(2067,1117005969499996217),(2068,1121530463137374361),(2069,1139514621117661341),(2071,75263491412736369298186390),(2077,9335110971468507898056),(2078,202317723697232),(2079,98967926169768),(2081,13208386729564038815799),(2084,968391028141899890),(2087,126457662455839),(2091,9298140900131283918875),(2096,1116992773346951200),(2097,1135035761441079339),(2098,1058470170803527819),(2099,9187564044872695849074),(2101,1819516375354712104),(2105,12765664862997775466522),(2107,108203325485551235583762470),(2112,114363102224523),(2116,55616380669045303061651592),(2125,1035945575932018763),(2127,132505379922118),(2129,9150638968851158327395),(2131,8634112156672665083962),(2133,1085496716705276043),(2134,995415378242396298),(2135,132505043869767),(2142,8892272009661792043039),(2146,4026990640),(2150,9298240006267967611085),(2151,11437526324480443850790),(2159,136351656050720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231a025c2e90191 0xec00285af0106 0x378c5f682b2800b 0xb5c26b89a480e7) (w 0x20e00d812b0016 0x259c246805f1bf5 0x16f4490848c811b 0x7e44f28ec11d8e)) (q (w 0x36944d28b910632 0xd72047c6951b1a 0x1d84127859f01b2 0x415c15440a59e3a) (w 0x23f484d8bce8193 0x93c1d880250036 0x1e401d88c711fe 0x6ac05940d9800a))) (q (q (w 0x19c478805f02ca 0x1fc04c8c21093a 0x72403c80d91986 0x74c1d889c5004a) (w 0x16b447f88c71306 0x5e202fc0050076 0x4ac0058105205e 0xd2c4c181c90036)) (q (w 0x5940d7407f83a6 0x23fc46380b391e2 0x36602f89070076 0x36403f8c1b1201) (w 0x2abc552805f120e 0x93c1d889c500f2 0x14463803b11fe 0x20c0328fd480bf)))) (q (q (q (w 0x241c01880b280cb 0x9400d85a900ca 0x18fc815403191fe 0x3cec40f8fa71b1a) (w 0x682032c34b0d2a 0x3e8a03fc1d30256 0xc9477a896700aa 0xb5c08280cf205e)) (q (w 0xd2c4c181c90016 0x1403f81d300ca 0x1561d880790036 0x260c02a82130119) (w 0x1e400281d30696 0xbb480d40558762 0x323423d86d9158a 0x299c550856f08a6))) (q (q (w 0x1e1c3be8a1d0c36 0x93c1b38777106e 0x59402a837f1202 0x194483807f11e2) (w 0x231c47f805f0062 0x1e400d86af03a6 0xec400289c50076 0xf400540059146)) (q (w 0xac4855893311c6 0x2abc03889ef10ce 0x11d482b88fb169e 0x3e0c2fd83b10036) (w 0x1e42d58005013e 0x16ac7c188c70246 0xbfc0528bda8063 0x93c47e8a0b043e))))) (q (q (q (q (w 0x2abc5528a4d11fe 0x1b3c01886470d5e 0xee4638079000a 0x403202ac03111fd) (w 0x4fc02fc21f014a 0x2abc552805511fa 0x1436786470d5e 0xee01d88c700f2)) (q (w 0x1c442a84a30b21 0xec00288c9214e 0x15601888450fca 0x5d43a580c30649) (w 0x3f2444882190312 0x218419083270946 0x2c0388f8d199e 0x141d8801b122a))) (q (q (w 0x1e444487870256 0x126c01e870280cb 0x1d6c42f403d8036 0xf42118bcf121e) (w 0x93c00d84a30016 0x1fe30c87cc807b 0x21143f2859f0b21 0xa0c7d68f8c8107)) (q (w 0x2c04e8083121e 0x1e1c02a8065007a 0x141d8801b1112 0x4ac01d803100f2) (w 0x415c02f890e807b 0x216a02ac0790d5e 0x1d6c78c829500fe 0x15416f8f8d17c6)))) (q (q (q (w 0x1e1c46388ff049e 0x191c5578889154a 0xec018803d000a 0x11d45d08bfa8063) (w 0x3efc7b186ee8077 0x2dec0fc863b1da2 0x2bd46d5803b0b5a 0xf62f183eb19ae)) (q (w 0x1c442a84a31a99 0x219c14a8ed680ab 0x4ec831807117b2 0x1542d6806b03f6) (w 0xf412080790bc6 0x1e41d880050062 0x98409188fa80bf 0xec401e805f118e))) (q (q (w 0xc603c80050062 0xf603c803b0009 0x36946ef81a5213d 0x6c1f5803d0b52) (w 0xf600280790762 0x3414690843f0b19 0x17e00283b100f2 0x25f4075834b0d95)) (q (w 0x36c24688e311da 0x1ce443380e10946 0xec400d905700e2 0x19603c803d000a) (w 0x1941c381bb1f19 0x17c46380011e3a 0x17e0188005173e 0x322016c5a90059)))))) (q (q (q (q (q (w 0xe1c0d340658002 0x3c7447f824f00ca 0xf402f802d0002 0x231c03c80050062) (w 0xf6183831c805b 0x35645308d07176d 0xb5c26b867d0d2e 0x6c095800b025a)) (q (w 0x2bd42798b928037 0x178c1f5808f1d82 0xaa448a405f859a 0x154091800120ae) (w 0xec400d805f0bc6 0x1e4002802d007a 0x2f3a00dc8a30062 0x419c0f6402d9682))) (q (q (w 0x23fc127802d0426 0x74c1a588fd006a 0xb64c18fc90946 0xc1403387f90365) (w 0x3ca46d5811903f2 0x178c7688fa71fe6 0xd2c2518fc9005a 0x74c4e78983118e)) (q (w 0x72403c80050762 0x2ce2001c0030036 0x3b92002c2951606 0x2bb439140038006) (w 0xa00dc2a11042 0x6a2000c0011c36 0x9c2001c0bf016a 0x1cc6d2402d8672)))) (q (q (q (w 0xd61ac80008063 0x156486875d1239 0x24547458a511d21 0x222441688bb1226) (w 0x15602a891680bf 0x2032c75d1159 0xe6c000406b85a6 0x1fe1cc800080f3)) (q (w 0x2041c2590001 0x2614000408f84ba 0x2960c18000813f 0x2059c17b0001) (w 0xdf400040b586e6 0x30e1d08000817f 0x2064c03504a9 0xeb400040cf8756))) (q (q (w 0x36e1bb800081b3 0x206fc3790001 0xdac00040e386f6 0x3be1b6800081d7) (w 0x2082c2d90001 0xe740004107873e 0x48e1ba80008233 0x2096c0351379)) (q (w 0x353c0004139960e 0x4fe66d80008277 0x20a3cc7d0001 0x37dc000414d8fae) (w 0x57671f800082af 0x20b0ce470001 0xd478541659d4a 0x5d6687800082d3))))) (q (q (q (q (w 0x20bbcc890001 0xd41cb41799526 0x60631b800082f7 0x1caa0b5c03502d5) (w 0xa240004183806a 0x61e4df8000830b 0x20c4d0650001 0x3c3c000418f99be)) (q (w 0x65663f80008323 0x20cec0350e15 0x67c00041a197ba 0x69e7358000833f) (w 0x20d4c0350f59 0x106c00041ab94be 0x6ce5428000835f 0x20520dac9a90001))) (q (q (w 0x267400041bb806a 0x72e66c8000838f 0x2028c0510001 0xd44cb40019916) (w 0x26e01a809a839b 0x40a0a1c0350285 0xd40224103806a 0x6d42c08608806b)) (q (w 0x349433740458186 0x29e07880a70152 0x2d605a855b1e49 0xf020e8d0a31219) (w 0x2ee448341d78f1e 0x23020ebcf1d03ae 0x22620ecc8b90eba 0x1fb411141db95f6)))) (q (q (q (w 0x35320eecf3f0596 0x229a0efc59f12ee 0x22aa032c8a500ca 0x76445e41e183b6) (w 0x19445441d99176 0x27ac05a8da480cb 0x79e34b8af0816b 0xcd20f5c0110e71)) (q (w 0x238c47888b7096e 0x59e0b388b683e7 0x410a0ffcff7077d 0x230448789151cfe) (w 0xc444598b508413 0x239a105c845135a 0x17445c420d9ba6 0x340c4108ed30662))) (q (q (w 0x91402ec8470ebe 0x4d44ac85fb0d9e 0xa844b688fc8427 0x211c3af8245042b) (w 0x3b7210fc8b70433 0x88e4548a2b1d6e 0x84c1f288b7043e 0x363a109c845135a)) (q (w 0x84c0778ea704f6 0x340c4b687c88427 0x22dc7f1821f8542 0x16ac26188470ebe) (w 0x3dc43118274844f 0x7c403a86850f56 0xe447698a3d0e22 0xb3c02e8d030726))))))) (q (q (q (q (q (q (w 0x11d44ac88470ebe 0x282117c13511ce 0x28f44528f930372 0xa84681896d1da6) (w 0x22dc1f288470ebe 0x8bc1f288b70446 0x8741138845135a 0x9142fd808303f2)) (q (w 0x76460589588143 0x15602f805500ca 0x2404104875d11f9 0x284423894f00be) (w 0x2562032c213048a 0x17ec367805d80ba 0xa4420440a1826a 0x256441082a105d2))) (q (q (w 0x6540fc809d043a 0x284167837f00a2 0x16ac42381350ebe 0x8ac11c40a180ca) (w 0x99c30c81f10427 0x1c346c78ea7044f 0x14403d8075013a 0xb3c410837f05d2)) (q (w 0x4d44ac8889101a 0x10ea050c0650142 0x26b445b88fd13c2 0x211c42287870ebe) (w 0x24b4821422f9112 0x26b4111822f11fa 0x22dc4238845129e 0x3a22050c0a107ca)))) (q (q (q (w 0x2922113c60f044e 0x154104861b0426 0x2747b8822700be 0xdfc174805100f6) (w 0x20344a782cf1042 0x16ac4448847026a 0x4d44ac80a100ca 0x89e20f80be8427)) (q (w 0x11c40288003017d 0x2fa001c60f083e 0x8ee1bf8237856e 0x16ac0e780031119) (w 0x36ec74e40038392 0x186c4968238839f 0x17c1048889101a 0x22dc11181cf0006))) (q (q (w 0x253c4d6821307ca 0x22244238845105a 0x2b2a001c0650142 0xa44032c051013a) (w 0x43410a80a1848a 0x2084174837f0f0e 0x211c3af807b1892 0xd20e7c8890542)) (q (w 0x8e41a085b30b32 0x340c1508889101a 0x2622104c8470ebe 0x9cc0f8820701e6) (w 0x211c3af8d030412 0x1d4624882105d2 0x7e4471821d0142 0x374c0ca8419116a))))) (q (q (q (q (w 0x73c45c88b1168e 0x1abc2d5808100f6 0x1f0438b86cf0006 0x1d7c5578a4d0fce) (w 0x2084174837f108e 0x5a2079c2a11892 0x81e13581cf9a56 0x2264102896d021a)) (q (w 0x1e1c2fd80f3114a 0x208417488470ebe 0x3ce44482a11892 0x1fcc0f8820503dd) (w 0x14404e870d1596 0xc357810d0432 0x2084174837f0f0e 0x1d7c03a807b1892))) (q (q (w 0x222440682a1108e 0x91405583c28413 0x32c0288739116a 0x22ec01a809d014e) (w 0xc35782091a4a 0xdfc5578a4d0d9e 0x3cc624882105d2 0x9140698064806b)) (q (w 0x229c102896d021a 0x3cc01a88a51132 0x2084150837f05d2 0x211c3c3875f1892) (w 0x6540fc40359112 0x9b469581a880cb 0x6a65658afe81e7 0x262406583291bb6)))) (q (q (q (w 0x238c10e80fb1dba 0x65447b841903f2 0x3f8c03d8b471ba6 0x211438b875f135a) (w 0xc2d587e7108e 0xd451588bd1152 0x3dc1c78a488413 0x47c1ee829b014e)) (q (w 0x56c152814301ce 0x29343af894f057e 0x2444557884712a2 0x242c5158209005e) (w 0x1b3c01a88a9117a 0x7c201ac0030d5e 0xe4c0a1c8f31bae 0x6c448784c30e72))) (q (q (w 0x31245ec896d043e 0x20841948787021a 0x1d7c44482a100f6 0x1ec0508209908e) (w 0x2084086837f0652 0x1e1c2d582a11892 0x22dc423875f1112 0x84e3a880c88143)) (q (w 0xe4c1c887090082 0x814624810d1a06 0x2844528899115a 0x222442387870ebe) (w 0x12c48740a18bf6 0x27402842159212 0x25b410ccacb048a 0xca403d8215040a)))))) (q (q (q (q (q (w 0x3124410810d06fe 0x222440687870542 0x3f2a10fc8470ebe 0x2ccc14889511a2e) (w 0x34940ec88bb158a 0x2a9410f88b91182 0x87e444880d155e 0x11dc21184871139)) (q (w 0x2b1459983d30922 0x22b41028a0912a2 0x87c4528899114e 0x2abc4448aa5101a) (w 0xc42050c6af0142 0x5a210fc2bb0652 0x1d546ed8aff0726 0x108c4b987071ee2))) (q (q (w 0x130c49988f717e6 0x17ec7f1807b00ea 0x22a403888631232 0x9a11ec8470ebe) (w 0xbc488815b018e 0x26b410f823d004f 0x211c422875f129e 0x22f448589191456)) (q (w 0x1abc2d580350142 0x2ec84440038006 0x19405f80510066 0x340c21d8245064e) (w 0x1e1c48085ab0bf6 0x26b4423875f1112 0x30c0e98983108a 0x22dc47e8205139e)))) (q (q (q (w 0xf7c2e9830c8067 0x254414e8f91057e 0x814478803311fe 0x74c47e80c3016e) (w 0x940e486cf139e 0x293448088b707ca 0x9141134033955e 0x2e9418b8d03056e)) (q (w 0x22dc1f285ab01f6 0x21144d688470ebe 0x23fa01ac9011146 0xcb4162807b1492) (w 0x3b7410f8d03062e 0x22dc1f280fb174a 0x21144d688470ebe 0xf4c5b58eb280cb))) (q (q (w 0x8144a88ac51666 0x229445388ad1412 0x2034019803500ca 0xf945578889154a) (w 0xe0018901116e 0x29d431680ef1d4d 0x2bea019c0030b56 0x2ee76980a1851e)) (q (w 0x376c4c382c51ee1 0xafc4a840c79226 0x1d7c4b680c7044f 0x21144d6821f108e) (w 0x9ac0e882a4818f 0xa340738aff15f6 0x211c4a78647018e 0x3eb2063c845146a))))) (q (q (q (q (w 0x24344c38afb058a 0x1b3c05d821f018e 0xefa05dc845135a 0x3a9c1bf8aff005a) (w 0x3c6440c861908aa 0xb644487870d9e 0xf4c0408d6f1161 0x214c01682910b76)) (q (w 0x349445f88bb00e2 0x211c4a780bb1172 0xdfc12282368177 0x2824102802d0622) (w 0x22ac4538e171e96 0x26b405d88a51132 0xb60018033108a 0x4c4451808117f5))) (q (q (w 0x7e47e488d88067 0x1c411380bb90c2 0x3f211bc2050102 0xa3405d80e70b3e) (w 0x191c11b808100e2 0x211c4a7875f0d5e 0x33205dc845146a 0x3f2482740cd869e)) (q (w 0x7e407ec07110be 0x1b3c01c80bb046f 0xcc45180bb916e 0xb600185ab005a) (w 0xc5403a8f3f1ba9 0x24741988afb043e 0xce1028845135a 0x90603d80f10201)))) (q (q (q (w 0x18450a90ab0015 0x91e6e28fdf04fa 0x32ec12382410629 0x21144d6820500e2) (w 0x375479f83148483 0x26b4813821f15f6 0x91e03a8081108a 0x90447183311db9)) (q (w 0x26b42d58003048e 0xb40198205108a 0x291c6ed81248483 0x122c21189731ee2) (w 0x8746e984a311f2 0x7e446e8865043e 0x20403a80710482 0xb4102803300f6))) (q (q (w 0x26b400185ab0342 0x101c01f4125908a 0x87458e86b5007f 0x7e434283310cca) (w 0x20b4092890d121e 0xb432388890f0e 0x4962d580030342 0x199435a803f0d6d)) (q (w 0xfe1988787105a 0x90676b888b1139 0x1ad44c385cd058a 0xe4441689ad0e12) (w 0x211414a829710a2 0x32541ee821d1112 0x385c0fc820503b6 0x229452588ab115a)))))))) (q (q (q (q (q (q (q (w 0xc0d0802d024a 0x108c4b941258b56 0x374c25188b50916 0x214c03d8fcb0202) (w 0x226446088bf00e2 0x4960168003024a 0x94412482810679 0x167c4a88201057e)) (q (w 0x433c423894f122a 0x92e42289ad040a 0x211451a80a70201 0x92c198831500f6) (w 0x29e1028845135a 0xf4c0408d6f11b9 0x7440388a6510ca 0x29e423894f014e))) (q (q (w 0x1a1457d829b007d 0x191c053890d121e 0x10c52341d19112 0x3c6440c80d30c42) (w 0x10c00a8a488087 0x299433590cf058a 0x22b450482050402 0x229452588ab114e)) (q (w 0x26b4423894f03a2 0x22dc00ac845146a 0x4960168003024a 0x3ec4718cbf07f5) (w 0x8141888317064e 0x3b720e8c845135a 0x178420183e10456 0x92e1028a650b6e)))) (q (q (q (w 0x14a474d83d319c5 0x3ec4718cbf0a4e 0x238a126c20501c2 0x16e433685cd1016) (w 0x1232127c847129e 0x37540d442539272 0x1d403d8701065a 0x74415d82c50ebe)) (q (w 0x211c4a7824d062a 0x8dc1028845135a 0x49409881a1005a 0x862098c5ab0006) (w 0xa7c1e08bd906fe 0x1d7c4448787043e 0x214442289ad108e 0x3b940d4c21d1f92))) (q (q (w 0x8140d081f90022 0xc0928131114a 0x1bc42842198b56 0x1dea037cfc90352) (w 0xc9c0378add1c72 0x21144d68219062a 0x22940fc82050bde 0xb42d581a10262)) (q (w 0x93a037c003024a 0x167c3338861215e 0x1c3c3f987a30496 0xc5416283271ee2) (w 0x4241e7824d03a2 0x211c4a786af0c8e 0x1ec1028845135a 0x42603880750102))))) (q (q (q (q (w 0xb8c1108a490085 0x1ce418a83170156 0x410c4a8840303ba 0x42446c88df0b3e) (w 0x81403d808100ea 0x211c4a786af0c8e 0x1132021c845135a 0x3a540a283fd06de)) (q (w 0x14404a80070012 0xa146bb82871e0a 0x12346a6865f079e 0x128c155863d0916) (w 0x235c42f81f91286 0x10c040807101fa 0x494016806f1146 0x3f247e540098006))) (q (q (w 0x6840fc807110a6 0x128c0ef406f9132 0x1bc45d8fcb162a 0x22e444c8847129e) (w 0x16ac01681250012 0xf4c0f940098006 0x23542518dd3091a 0xb601289830102)) (q (w 0x1782037c0030012 0x29442cf83310442 0xe40fc40958c8e 0x235404a81091f92) (w 0x2047b887f31306 0x81418a8317058a 0x253c1f288b701f6 0x23f442289ad108e)))) (q (q (q (w 0xe004800300de 0x143c5248b1d057d 0x80470b831501ea 0x26b4423894f219e) (w 0x8144a883df108a 0xe00188a28013 0x1b3c2fd828d00b9 0x7c46eb809080bb)) (q (w 0x43447c89410ada 0x41847a68aad04d6 0x2fc167895915f6 0x1745ec8245041a) (w 0x22243c382e10b56 0x1ec102800300f2 0xb3c1508aca80bb 0x1e9408683170156))) (q (q (w 0x174471822301f6 0xc170820500f6 0x22243c387e70e2e 0x21144d688470ebe) (w 0x242c605890c80bb 0x384712405d80ba 0x32fc19386c3062a 0x1be35081f51b3a)) (q (w 0x3aac3628df30d8d 0x1bc4718edd064e 0x4fc42289ad040a 0x17340cf406f8d42) (w 0x242c076823910ee 0x57430c863300de 0x20343c3800300ba 0x7dc744405d9112)))))) (q (q (q (q (q (w 0x7f414d8bd880df 0x2562d582088123 0x25448582050479 0x16ac02e806f048a) (w 0x1c2202ec00305c2 0x81c681406f8426 0xa846248971065a 0x22944548205012b)) (q (w 0x1e1c00182e100ba 0x17ec423875f1112 0x100c165405d916e 0x410c4a882510213) (w 0x4746818475067a 0x239c4ac8971065a 0x22243c380790c82 0x814423894f0ebe))) (q (q (w 0x204165833c824b 0x410c20182510ba6 0x8144a88847129e 0x17c02a89590263) (w 0x4c403a806e80ab 0x25c41968d0304d6 0x1d7c44487871892 0x246202fc205108e)) (q (w 0x154357805f004e 0x1d7c1708205024a 0x2432013c847129e 0xcc41bf82150c82) (w 0x242c1508c4912e2 0x22244068787004e 0xc5c054866e804f 0x340c0698a49058a)))) (q (q (q (w 0x282410290430ba6 0x9c45288a9114e 0x211c4a7875f05c2 0x9e4228a35135a) (w 0xf4c2488d231031 0x41dc5ba88110522 0x254202ac847129e 0xa4424884230912)) (q (w 0x23040ec8ac51666 0x3f2c02a88bf0c82 0x22ec62482a106fe 0x9c45c88bd1a4a) (w 0x211c4068a9500ba 0x2f62013c0031112 0x33343dd4055840a 0x7600e88e280bb))) (q (q (w 0x235c0df8dd30285 0x80c0fe81b10726 0x2f6457f80810e2e 0x229400182e10fce) (w 0x3cfc283406f921e 0x26b414780751ee2 0x1bc6ed8dd5108a 0x1be452800305c2)) (q (w 0x176663805d0115 0x17443b828d010d 0x16ac0378245155a 0x572037c0270006) (w 0x9c001806f0c5a 0x21e57d890c80df 0x222401f40a980de 0x243c34280a90536))))) (q (q (q (q (w 0x1bc48680270c8e 0x1a0c25386fc8153 0xbac720831b19ea 0x2a403c8a750c5a) (w 0x16ac037890d0662 0x1be013800303ea 0xadc05f837f0781 0x1541228aad03a2)) (q (w 0x2a644487870b56 0x32ec0e882c5148d 0x1ec00182e10b56 0x2a414b829b00ea) (w 0x9da092c02700de 0x37547b88f3f058a 0xb8405481251bb6 0x1d442289ad0006))) (q (q (w 0xe4c0e740a980de 0x39c57f832d024b 0xcc423875f040a 0x3c428341318bf6) (w 0xa6c14b8a470287 0x1ec03a80a90262 0x26b4102800305c2 0x21a2054c06f108a)) (q (w 0x9141978aad00ba 0x82a098c05501ce 0x21a419790250476 0x5162d58aad00ba) (w 0x5763e684a31e55 0xc9c471836910d1 0xc5c18880f501ca 0x57444e888b058a)))) (q (q (q (w 0xa7c6ea8851028a 0xb842d58131052a 0x26b410280270006 0x2a40378845146a) (w 0x21442e6824081cb 0x1ad414a8dd5058a 0x292c0f0898719ba 0x2a407288ab1b76)) (q (w 0x814013800305c2 0x26b4444882d0f0e 0x152054c06f108a 0x29d41758245052a) (w 0x16ac03780a900f2 0x5a2037c0270006 0x1bc45b40a98eae 0x189c2cc801c80df))) (q (q (w 0x21dc0f880d71ee2 0xcb4447837f0726 0x24bc57f8327065e 0x128c24683d301ce) (w 0x20403888d710be 0x243c3f387c105c2 0xa3c0a18f70803b 0x5400e80d79bb6)) (q (w 0x26b4013800305c2 0x7603788a5108a 0x39609f82ef0d79 0x235c42f84a3010e) (w 0x7406b808100e2 0x9c00182e1114a 0xf0200ec845135a 0x92c2cf80c904d6))))))) (q (q (q (q (q (q (w 0x1c3c3aa87a30fea 0x50c03d80810e0e 0x10435782050c8e 0x154043c8a30083) (w 0x211c4a788890f0e 0x5400e8845135a 0x3eb206bc02700de 0x21144d682e10286)) (q (w 0xa5c7d54131840a 0x35c0988a090536 0xc17080150d5e 0x211c4a780270c8e) (w 0x5600e820500de 0xc4404380c71b75 0x15412280bf056e 0x211c4a788890f0e))) (q (q (w 0x1b3c1028845135a 0x1b3435e408780f2 0xa54451813f0102 0x35c06388a281af) (w 0x81400a86cf010e 0x1bc0138003003a 0x180c1488950802b 0x122c246842307a6)) (q (w 0x2a547e58b150946 0x349444c88b9108e 0x9c03780151176 0x374c83988f0802b) (w 0x1f3c30b88d50846 0x1f9c12281b90102 0xf942d588fd00aa 0x9e02e81d2803b)))) (q (q (q (w 0x9c6dd83d72189 0x9143af89ad155a 0x229402a8847108a 0x17ec45b85ab003a) (w 0x23fa00ec003002a 0x20446a84a303be 0x211c4a7898311fa 0x22ac4b1802680df)) (q (w 0x2544004889d07a6 0x229c50482050b2e 0x741f2806f114a 0x760018015116e) (w 0x9e451802d0029 0x23f410283b91db9 0xb642289ad07ca 0x8140ad80090a89))) (q (q (w 0xb445288a71412 0x9c423875f129e 0xf9400182e1003a 0x263238015116e) (w 0x2fc182818f04c5 0x28c6088f4d0396 0xc0fb800900f2 0xd400a4009802a)) (q (w 0x22c117401d8012 0x3d344808aad025e 0x242d580bf05f2 0x7400180790bf6) (w 0x20ac02a401d802a 0x2445b801d048a 0x19400a401d91fa 0x2e2444e4027803a))))) (q (q (q (q (w 0x22b42cb8b33158a 0x240401388a71412 0x211c54a8889101a 0x7447e83e50012) (w 0x1c32013c015116e 0x7c41ef88ab0286 0x254412890770ba6 0x8bc681904302b6)) (q (w 0x23f432082050446 0x253c4d6802700f2 0x7442388450ebe 0x541f288b70012) (w 0x102a001c00305c2 0x6640a5400993fe 0x27444783951ee2 0x238c409800b030e))) (q (q (w 0x123447983d30012 0x1c442f84a31a36 0x29b432385fb05c2 0x20446b890f0b56) (w 0xfa004c00302a6 0x3f448688890d0a 0x243c00481f9043a 0x262d581a10c8e)) (q (w 0x32fc6e787fb0a4d 0x1c40808864802b 0x37545c08894803b 0x204c0c38f3f0202) (w 0x32ec00a8033003a 0x38403a81eb14da 0xb840a9873901e2 0x1740718aac802b)))) (q (q (q (w 0x237c437810111ba 0x3a40f58081002a 0x560a9873901e2 0x87c79f8dd521bd) (w 0x1d41028cbb049a 0x21144d68847129e 0x33446e401d8e72 0x237c43781f90202)) (q (w 0x3c44718015003a 0x1ce40f580fb01d2 0xc0a980810012 0x1462004c5ab0342) (w 0x24451401581fe 0xe440794009916e 0x31240bf8209021a 0x1e1c2fd890f1216))) (q (q (w 0x362c7eb401d9112 0x149c65f8537086a 0x34e47ca800b0182 0x2a2013ca6d0986) (w 0x25647b883930542 0x17ec0138033059e 0x3c407088470ebe 0x1c5c3d288e30e72)) (q (w 0x9e10281530fce 0xb6150810d1595 0x3f8c10f80338dfe 0x1d400e8205004e) (w 0x16ac39c81eb01e2 0x22243c3800302a6 0x21144d688470ebe 0x434092401d8012)))))) (q (q (q (q (q (w 0x81410f86ff0542 0x7445288ad1152 0x1d7c44487870bf6 0x2442289ad108e) (w 0x14042864009916e 0x1b9c2ae8461215a 0x71c4d381230dd6 0x762d58a750c5a)) (q (w 0x434194830f1595 0x25c437f82a1004f 0x29471640359216 0x16ac5368b470832) (w 0xb3c10f802c807f 0xd4102803f12b2 0x1d7c444878703d6 0x38442289ad108e))) (q (q (w 0x1ce407d88e301e2 0xc0a98009003a 0x1bfc13580c8805b 0x3f8c7b887571a06) (w 0x3c403a802d1d72 0x211c39c87870ebe 0x54c040801d1112 0x228c00485fb0006)) (q (w 0x17441654009916e 0x16da00ed04312a2 0x253c0178a650212 0x2542016c205108e) (w 0x2364017d0430212 0x4c40208054806b 0x22243c380a70086 0x23f44d68847129e)))) (q (q (q (w 0x17a01fc009108a 0x81401f802d043e 0x20439c807511fa 0x21144d6800302a6) (w 0x2ea01fc8a30012 0x218425180c701ca 0x253c01782050d9e 0xd2017c205108e)) (q (w 0x81400e4035840a 0x7410f8094803b 0x81401a802f005a 0x1c4040807511fa) (w 0x22243c381530e72 0x1f9478e87730ec2 0x8ac02b401d908a 0x34c1468afb01ce))) (q (q (w 0x21143f29043146a 0x81410f82270492 0x229c5048f1d0ee6 0xfc367801d114a) (w 0x2645b80090006 0x32a44b880271891 0x3c4471822d11b6 0x1ec39c87a501c2)) (q (w 0x25ac44487870102 0xca00ecf1d0ec2 0x3c743b088890f0e 0xb6278895a804f) (w 0xcf405f821d0321 0x1dcc18b82b7048a 0x41ac149402f9e3a 0x3dc4171802f0122))))) (q (q (q (q (w 0x1dcc0a18317062a 0x24fa017cf1d0ec2 0xce444880d0faa 0x291c15d832916a1) (w 0x7f40de807b00ea 0x13b4200816c806b 0x16645a885150f7e 0x187401a80ab015a)) (q (w 0xa3c14880330c3e 0x54c3f387c1005e 0xb44718901037a 0xbe004801d0b5a) (w 0xce3f981ef03e1 0x234c0288045110d 0x3dc44c4809d02aa 0xca41bf86410066))) (q (q (w 0x25c46058c49021a 0x1e1c04088db0cf2 0x3c744b58889101a 0xca01fc1bd02a6) (w 0x26419488f51bae 0x302c624810d1986 0xbc488811d12e2 0x16bc00e803f005a)) (q (w 0x1e1c03d85ad0012 0xa4a017c889101a 0x87c1968a491bb6 0x9cc49f403f862a) (w 0x2bfc43280350946 0xfc147829115f6 0x1d84038807b1ee2 0x16b40b18f1d0ee6)))) (q (q (q (w 0x2dc47c4035837a 0x3f7c06181e513d2 0x3ed40fd833114b6 0x57c0aa814316a2) (w 0x54c0de80350156 0x58c78e877300e2 0x1e944b240358b5a 0x10678e896b0e72)) (q (w 0x2841234035806a 0x2072021c08111ba 0xd40de8a7314a2 0xbc0b180430082) (w 0x222478e87870ee6 0x1802017c5ad0012 0x446ed82c50452 0xc5410f83110c32))) (q (q (w 0xa54147828d1af6 0x36ec7a581e106fe 0x1dcc2d6800902c6 0x229c5578aa51e3a) (w 0x3d40134035805e 0xf4c28c8011061e 0x228407c84b712c6 0x26443483270652)) (q (w 0x4d407689711986 0x22a4772802d113e 0x1f9c3c387c1006a 0x16b4004802f1112) (w 0x1a0c37e4011916e 0x9e3168e410d82 0x9c03c8c5f03f1 0x2b7446e90271f36))))))))) (q (q (q (q (q (q (q (q (w 0xe445180090102 0x3792013c0110c5a 0x27ec75683d101de 0x368c1578a390d3e) (w 0x38f45db85e30092 0xe4316802702c6 0x228a013c0090022 0x4e4469402d8086)) (q (w 0xcc437898901f2 0xc9c196832f0652 0x3124406896b037a 0x222478e801d1042) (w 0x3f8c04086af0b5e 0x240088027005a 0x3ff45d440279146 0x1e747b884bb0b32))) (q (q (w 0xca43e0880d0066 0x31243f38889065a 0x2404016c07b1042 0x1abc27888e30076) (w 0x228c00480110b5e 0x2562017c02708ea 0x4412b802912d2 0xbc01388a30012)) (q (w 0xb6605802c8067 0x228c00485af12b2 0x238c017802708ea 0x1dcc40e40358066) (w 0x296c78e90610087 0x23e40f18018808b 0x3c7439c878f05ee 0x238c07d803506aa)))) (q (q (q (w 0x228c013802f0066 0x4645b80090022 0x666ea83291659 0x3b9427880290089) (w 0x11d401640278012 0x6f401388e31202 0x2477285af003a 0x1004065816e803b)) (q (w 0xa677b81f311e2 0x5ac3808019125d 0x166428c84b711f6 0x374c01383d311c6) (w 0x1e3c0a981bd04a6 0x1f9c78e80410f82 0x240088ee5003a 0x66038807b00ea))) (q (q (w 0x9e432825b0015 0x5ac01f828f125d 0x152c013809d0e1a 0xb14080402d8256) (w 0x1dcc47f802d02ce 0x1d478e80410ec2 0x238c07d807100f6 0x275c48385ad0caa)) (q (w 0x11d4014402d8b5a 0x1ec03a88e301f6 0x4400e85af005a 0x3b9400c85ad0caa) (w 0x2645b88a30012 0x22008cc99008d 0x20340254009819e 0x6644488211892))))) (q (q (q (q (w 0x353200ec0790c81 0x110c0c440299272 0x2cc1328d36805b 0x13340108068805f) (w 0x72465683d102c2 0x74c4e789830256 0x33c2d68b128067 0xcc1f384a1145a)) (q (w 0x3b84017843f0866 0xd600489cf1306 0x2cc01a80cf0005 0x155a001c009139e) (w 0x6e43f387cf1a62 0x12dc01281f307a6 0x2406783e511e2 0xca001cee10006))) (q (q (w 0x228a004c4331942 0xf6c00a40038006 0xce21f81b2802b 0x2fa001c0d90005) (w 0x1ac0ba8607149e 0xacc0c883510dce 0xdc434a89e517ea 0x3eec2f487c2806b)) (q (w 0x19e201fc14f0f6e 0x3c72020c8a30102 0x38c79a40458136 0x11e26887eb01aa) (w 0x39c024c2970205 0x20fc7e38b288097 0xe4c08140518d2a 0x3647724057a04a)))) (q (q (q (w 0xf2c2f58b7e80bb 0x55c0418e2303f2 0x24b44cc405f8b4e 0x22dc5d288fd120a) (w 0x6448340658006 0x39a00cc2a111fe 0x15a034c2a1004a 0x22dc5d28907065e)) (q (w 0x47a02bc00310ea 0x22f2037c8211aba 0x355c72540799042 0x135421789210a36) (w 0x139406785170042 0x162a041c0030226 0x20c4d280eb0ce6 0x1e2a041c003019e))) (q (q (w 0x20c38a851700ca 0xc48082a1019e 0x6946ee406580ba 0x1cc27980070a8e) (w 0x2b5c78b40838006 0x20c4d280eb1a3a 0xdc401a840f1a42 0x17400180cf1e92)) (q (w 0x754589403580ca 0x65481d83e718f6 0x33c2d38c57177a 0x1bc47140838006) (w 0x7e41fa845c810f 0x5dc0168195013e 0x20e00185a70106 0x33c01a8dc5010d)))))) (q (q (q (q (q (w 0xd6032805d0106 0x3cca032cdc500dd 0x18b40368d1d01de 0x843c6406d8006) (w 0x18b456a899b07fe 0x1be0758f5c8043 0x8424f8a610636 0x86041800300da)) (q (w 0xa5445f8ed30dc1 0x24e43168f7b17a6 0x21342518bd280db 0x228c038806d10fa) (w 0xec6e2862d1cc2 0x33c04180350042 0x6bc5e3402180ba 0x240201ac0030436))) (q (q (w 0xd40678dc500d2 0x3a7c213403580ba 0x16a462a89010d2a 0xd60018021006a) (w 0x240401a8dc51041 0x1bc56b4035819e 0xfc4246800314c2 0xd402e803b83d2)) (q (w 0xfac41a8da480d3 0xf8c0018c5514c2 0xc01a80690b52 0x301201ac02100ba) (w 0x2fd43ba8e73136a 0x33c02883510462 0xd4001801d00ba 0x208445440698042)))) (q (q (q (w 0x371447180790376 0xc067803500d2 0x28ec762835080d3 0x4541f48bc12046) (w 0x4ac05a809f1386 0x27ac6d2810500e6 0x16a4090801d0d2a 0x17406780690042)) (q (w 0x1a403280350006 0x196067803511c6 0x13cc79280eb1349 0x178c57a85471b56) (w 0x194001803507d6 0x37c6cd406980ba 0x1b600183d111d6 0x1b431c81471385))) (q (q (w 0xc0dd406d93b6 0x22aa037c0cf116e 0x238c03788990266 0xd40348dc500df) (w 0x29846b04069819e 0x55c6ef805106a2 0xc02e80cf07d6 0x1a42d48065006a)) (q (w 0xd403740218042 0x74c06780211b8a 0xd6278805c8043 0x2402028c5a70985) (w 0xcbc0dd40198032 0x228c45b88750006 0xd6067803511c6 0x15a032c0030b95))))) (q (q (q (q (w 0xd606780350042 0x37ea02cc3f100b1 0x33c04f8b13177a 0x8d40fc40698006) (w 0x3cdc49e8b3d00d6 0x1e034800707ea 0x1c9c4b58075001d 0x3c744358e5b0f0e)) (q (w 0x238c43881bb1112 0x33c01a8dc500b2 0x3e451800300ba 0x10fc019895d0015) (w 0x10c07340338256 0x33c02b40359e3a 0x76a007c00f0042 0x81444c80030092))) (q (q (w 0x8645288ab115a 0x3a021c1b71db9 0x235a007c0d903a6 0xc78e80810136) (w 0x11600180448093 0x381c18990cd1f79 0x169c2c3800f0a7e 0x14401f40578006)) (q (w 0x3d242c380570cee 0xfe00185a7019e 0x15e58580df1779 0x10202cc0830081) (w 0x106001805900a2 0x15c634821707a1 0x104028c0030b4e 0x3472020c0cf007e)))) (q (q (q (w 0x2fd47f881910c6a 0x68c00780031b4e 0x2a02bc00f0006 0x31cc268802302ca) (w 0x79a02cc003001e 0x15fc0d5405d879a 0x122c248801a80d3 0x184a00dcee5087e)) (q (w 0x150c23489cd01c6 0x3f02035c00f198e 0x1ac02e89670036 0x10fc001848b0082) (w 0x40fc79a401b9dca 0xc9c0e283f3055a 0x65c03881ff10ae 0x4a400180811d72))) (q (q (w 0x1644718065001e 0x3bfc00b885680b3 0x1a41f980710102 0x19400780030166) (w 0xc6d388a300b2 0x33c00d8057001e 0x50404940178082 0x1aec237802b1632)) (q (w 0x196c2b381f919ea 0x3bc0058b2f0cbe 0x1ac04780db01c6 0x10e479a81810276) (w 0xc0078cc70c5e 0xac00b8fca8057 0x5e067801b00ca 0x1d7c3c383290129))))))) (q (q (q (q (q (q (w 0xbc403a81828037 0x20c44e88ac9001a 0x2404496800b03fe 0x3ec5d289e1120a) (w 0xc21f813b0256 0x228c45b803311c6 0x3600b80411dca 0x3a840878539008d)) (q (w 0x13441e481650016 0x122015c00f0006 0x11e471803381f6 0x228c020800d0056) (w 0x36ec010402b9f96 0xac1aa8041041e 0x122a00bc017001a 0x10fc00b8899217a))) (q (q (w 0x36067800d0056 0x3eea00bc0b31ba5 0x361c1e8800b087a 0x14fc61d801f034e) (w 0x7e00185a7001e 0x53c5568e550f6d 0x63434b801f00be 0x7e0018f490b4e)) (q (w 0x330c7eb81ad07a1 0x169c0c68697003e 0x2172010c003001a 0x17403080711266) (w 0x3c77280030a7e 0x112015c8a30042 0x238c45b88fd01f6 0x2084102801a8083)))) (q (q (q (w 0x22944548889108e 0x8401580411132 0x2564349801b8bf6 0x6e06788a30036) (w 0x86001803d00ed 0x1dfc6d381ed15b9 0xc007853f019a 0x11c006801b0042)) (q (w 0x3f2c006801b0042 0xf615587cc8057 0x7e4038863110be 0x24e48248052808f) (w 0x11c10280c500e2 0x8442289ad0fca 0x3c29f8da7019a 0x11e006801b0006))) (q (q (w 0x18c401e804510bd 0xd3c1a6807103f2 0x238c5d080fb07e6 0x84015800f008e) (w 0x22dc00680030036 0xb4003402b9146 0x68477086551976 0x6c00680030b4e)) (q (w 0x8140e68986800f 0xa5c14d904f001b 0x2bec1ee89ad01e2 0x241419888450092) (w 0xac0038dd10006 0xcc40278034805b 0x22dc001800f120a 0x6e016802b0036))))) (q (q (q (q (w 0x102015c04511f9 0x33c45180070036 0x3c0018036800f 0xb63b486b88037) (w 0xd631680a30dd5 0x3c5b0804d02e1 0x2c40a840378006 0xdc10882310546)) (q (w 0x8cc0ca817703f2 0x72400785a7044a 0xd400d8983004a 0xc00389cf0186) (w 0x194c22c8498806f 0x1dbc2978a1d1972 0xc540168fed07b2 0x23f45d2892d15c6))) (q (q (w 0x3ec19882a1006e 0xf9445b8983010a 0xd4480801b120a 0x228c00389cf0186) (w 0x8633b80208037 0xf442118bfd1a95 0x330c0dc893317e2 0x23c455789ef003e)) (q (w 0x1c00d8983007e 0xc01080030b4e 0x39c200fc007004a 0x2d4415b88850882) (w 0x273c0e4800f0466 0x22dc1f280fb0036 0x27840018025044a 0x2f2010c007003e)))) (q (q (q (w 0x11043408f3701a2 0xc2d3800f110a 0xb415b8b50805b 0x8944f0802100a2) (w 0xc01281c9003e 0xf9407d801b1306 0x273a00fc007116e 0x1a3a00bc007002e)) (q (w 0x8e42b785710ba2 0xed4079811b0db2 0x91476e832d0652 0x20344d680750372) (w 0x211402a87cf13ba 0x23c450f8aaf1112 0xc1508ee5002e 0xf9400d89070bf6))) (q (q (w 0x7c47e8ba5116e 0x7e200bc6af000e 0x3c00182431b4e 0x331c5d081168037) (w 0x24040c2801b0a5a 0x260c4e7800f002e 0x23f445b83e501f6 0x10a00bc007003e)) (q (w 0x7c5d2801713c2 0x228c00383e5116e 0x15f45944007819e 0x37434a8cc72052) (w 0x5e0078003003a 0x37434a810b198d 0x6e2f1800f0006 0x7e4fb8417159d)))))) (q (q (q (q (q (w 0x36947f885431a29 0xc0ab800f0382 0x1abc00b80188043 0x2f146ac40178b5e) (w 0x3c0018d73198e 0x5c04088d50036 0x2f041f4801e802f 0x4544e1809f0a86)) (q (w 0xc34a800f0256 0x369405a831f0092 0x6e2d4800313d6 0xc0c0a684610b1d) (w 0x13440118a8b013e 0xc2c3800f18e6 0x242c1ca86fe803f 0x3ec44480450f0e))) (q (q (w 0x6c2d4801f11c6 0xc7c015401b802e 0x5c001801b0166 0x264c76c8bbe8037) (w 0x247c00f812d162e 0x3c639853f09a2 0xc2d485870a96 0x238c0a48032803f)) (q (w 0x161c00d8021003e 0x1c00180170b52 0x79409b8e36802f 0xc2f180af1362) (w 0x1604792401b801e 0x5c45b401f8186 0xadc07d8b50802f 0x13d43ff89a511c6)))) (q (q (q (w 0xc9c2f483d11612 0x11b466380f913ee 0x7e476381071a3a 0x3c00e86952052) (w 0x1abc00380190006 0x40a40fc40198b5e 0x178c05786950072 0x2b7200ec00f0006)) (q (w 0x70c5e2807d1c8a 0x86001800f0a7e 0x221c469815902e5 0x8c00281d68047) (w 0x6400e80210102 0xa456e4005802e 0x74002801b00e2 0x1600380190bc6))) (q (q (w 0xc429f80130221 0xc4f58da5020a 0x5f40224013801e 0x1d7c03d8215040a) (w 0x211c1968329101a 0xa844108c491112 0x1abc2d480131202 0x4e0038017000a)) (q (w 0x3fc4082853f1bc5 0x3c01c89eb1b4a 0x3dfa00cc00302ae 0x12c078832d0652) (w 0x23f45d2804502b6 0x211c3af890711fe 0x16a400180130032 0x22dc00b8005000e))))) (q (q (q (q (w 0x22dc59280059146 0x5e72286508027 0x20446a823f00d9 0x207457d40198026) (w 0x26b404088dd204e 0xec772401d908a 0x25c0c540218026 0x1c5c1988fdf11f2)) (q (w 0xe400187e70376 0x238c07d801d00e2 0x4c00280190042 0xd5c4a04019916e) (w 0x3c0018ee103d2 0x135c1a381788043 0x2194013883d020a 0x6ea011c12b0006))) (q (q (w 0x1c400e80230662 0xc01088e301f6 0x8645b8013000a 0x23c446a80110171) (w 0x3f1457d890711fe 0x22243c3801d01ee 0x640108003000a 0x2a32008c509000e)) (q (w 0x2cfc26a800b1026 0xfc429c85f11dde 0xc007801103d2 0x27840dd40118026) (w 0x14001801111c6 0xc0064011916e 0x207407888fd135a 0x2bec33282970536)))) (q (q (q (w 0x22243c389050662 0x140088845135a 0x1606788a3116e 0x3de40cd85a91fa9) (w 0x3c001801f0186 0xc9c817400d804a 0x27c5d38127011a 0x3b92008c2b7020a)) (q (w 0x273c4c1800f0112 0x4f2009c0050006 0xed433d81490d06 0x5476e82b711aa) (w 0x23f45d286f70b0e 0x20dc07d80130b52 0x1ef44d689071112 0x273c00688450fca))) (q (q (w 0xf9445b80070006 0xdfc36f4013800a 0x91424c80bf0ade 0x3dc200ac5ff08a2) (w 0x168c79b87dd013a 0x16bc00180150b3a 0x11d403181870022 0x323456284051dc2)) (q (w 0x3c00d89010f06 0x260c04280250392 0x23fc4838889101a 0x21144d68aaf154a) (w 0x1c00189cf001a 0x4c47883e5116e 0x2740ce400d800a 0xadc171832d1e6e)))))))) (q (q (q (q (w 0x2e9437b815b1dba 0x4c00685a911fa 0x211442389ad0ebe 0x1c47f802501f6) (w 0xc00283e5116e 0x3d1c225400d9146 0x16c033800b11d6 0x16040da81791d0a)) (q (w 0x2cc4c180070186 0x460018005139e 0xd145e18ce708a1 0x1e0c1508ac508f6) (w 0x2a9447f80031202 0x22244068787155e 0x24141988907000e 0x22009c8b7001a))) (q (q (w 0x20446a802f0946 0x7f41028ba50026 0x260c00883311dba 0x26b40068905139e) (w 0xf9445b8007108a 0x122c7614009800a 0x40f430084910846 0xb940bd82730492)) (q (w 0x2224406878708f6 0x7e47bc80168023 0x240401c80a31e06 0x3b740fe8ba50022) (w 0x1b3c061833102ce 0x273c0c9898311fe 0x2a9400689050006 0x1c42289ad155e)))) (q (q (q (w 0x2400283e5116e 0x4204000800a8023 0x600780bf0e9e 0x16742f38e150cc5) (w 0x1ab40fc82950516 0xdfc08c807f077a 0x18c25181870002 0x8145d280131dca)) (q (w 0x59c76e82b703fa 0x26b400480110662 0x22244228aa50f0e 0xc4e781c9155e) (w 0x22dc003898311fe 0x14006890507ca 0x6c80cf1146 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h48 h55 h59 h61 h95 h96 h97 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3809,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u23 (R u7 Z320 7) 23),Z3940,(R u23 (R u7 Z320 7) 23),(R u23 (R u7 Z320 7) 23)⟩,(R u82 Z1115 82),(R Z1979 u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z536,(R (R Z4137 u48 48) u112 112),Z536,Z536⟩,(R u82 Z1331 82),(R u98 Z2160 98),Z3317⟩,⟨Z660,(R u32 Z1501 32),Z2365,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),Z1850,Z2762⟩,⟨⟨(R u1 Z414 1),Z3971,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 (R u23 Z1191 23) 32),Z2044,Z3004⟩,⟨Z561,(R u95 Z1379 95),Z2211,Z3417⟩,⟨Z707,Z1536,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1012 82),Z1893,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,(R Z2088 u33 33),Z3117⟩,⟨Z604,Z1418,Z2265,Z3488⟩,⟨(R u95 Z753 95),(R u32 (R Z1630 u31 31) 32),Z2636,Z3722⟩⟩,⟨⟨⟨Z281,Z3913,Z281,Z281⟩,(R (R Z1071 u81 81) u87 87),(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1288,(R Z2116 u97 97),Z3222⟩,⟨Z632,Z1464,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨Z805,(R Z1768 u33 33),(R Z2673 u50 50),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,Z937,(R u34 Z1815 34),Z2736⟩,⟨⟨Z391,Z3950,Z391,Z391⟩,Z1126,(R (R Z2007 u71 71) u119 119),Z2969⟩,⟨⟨Z543,Z4153,Z543,Z543⟩,Z1341,Z2170,Z3323⟩,⟨Z666,Z1507,(R Z2377 u112 112),Z3615⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3849,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z983 18),Z1866,(R Z2778 u50 50)⟩,⟨⟨(R u1 Z421 1),Z3977,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1202 32),(R Z2058 u112 112),(R Z3015 u114 114)⟩,⟨Z565,(R u32 Z1395 32),(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨Z718,(R Z1548 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3665⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u23 Z1027 23),(R Z1900 u97 97),Z2872⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,(R Z1256 u17 17),Z2094,(R Z3121 u123 123)⟩,⟨Z613,Z1429,(R Z2275 u112 112),Z3495⟩,⟨Z777,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2645 u119 119) u123 123),Z3735⟩⟩,⟨⟨⟨Z293,Z3919,Z293,Z293⟩,(R u18 Z1077 18),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z518,Z4120,Z518,Z518⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z638,(R (R Z1473 u31 31) u61 61),(R Z2327 u125 125),Z3572⟩,⟨(R (R Z827 u96 96) u112 112),Z1779,Z2681,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z953,(R u98 Z1828 98),(R Z2749 u119 119)⟩,⟨⟨(R Z400 u71 71),Z3956,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u23 (R u7 Z1141 7) 23),Z2011,(R Z2990 u50 50)⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,(R (R Z1363 u31 31) u59 59),Z2185,Z3328⟩,⟨Z670,(R u32 Z1513 32),(R u63 Z2394 63),Z3620⟩⟩,⟨⟨⟨Z176,Z3861,Z176,Z176⟩,(R u82 Z998 82),(R Z1875 u33 33),Z2783⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1230 u87 87) u96 96),Z2067,Z3091⟩,⟨Z588,(R u32 Z1401 32),Z2231,Z3460⟩,⟨Z722,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2598,Z3684⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3897,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1039 23),(R u34 Z1906 34),(R Z2883 u55 55)⟩,⟨⟨Z488,Z4064,Z488,Z488⟩,Z1267,Z2102,Z3194⟩,⟨Z617,(R Z1441 u96 96),(R Z2297 u61 61),Z3512⟩,⟨Z782,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2653,Z3745⟩⟩,⟨⟨⟨(R u23 (R u7 Z308 7) 23),Z3929,(R u23 (R u7 Z308 7) 23),(R u23 (R u7 Z308 7) 23)⟩,(R u18 Z1089 18),(R u98 Z1950 98),Z2946⟩,⟨⟨Z524,(R (R Z4124 u48 48) u112 112),Z524,Z524⟩,(R u18 Z1306 18),(R u34 Z2137 34),(R u63 Z3235 63)⟩,⟨Z648,Z1478,Z2337,Z3578⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1789,Z2692,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z966 u81 81) u87 87),(R u98 Z1838 98),Z2753⟩,⟨⟨(R Z404 u71 71),Z3964,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u23 Z1186 23),(R Z2033 u48 48),Z2995⟩,⟨⟨Z557,Z4164,Z557,Z557⟩,(R u95 Z1368 95),(R Z2196 u59 59),Z3339⟩,⟨Z695,Z1532,(R u63 Z2401 63),Z3639⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3874,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1008 82),Z1886,Z2793⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,Z2077,(R Z3096 u59 59)⟩,⟨Z594,(R u32 Z1407 32),Z2253,Z3467⟩,⟨(R u7 Z726 7),(R u32 Z1623 32),(R (R Z2619 u55 55) u59 59),Z3706⟩⟩,⟨⟨⟨Z262,Z3907,Z262,Z262⟩,Z1058,(R u34 Z1917 34),Z2904⟩,⟨⟨Z498,Z4109,Z498,Z498⟩,Z1280,(R Z2111 u97 97),(R Z3199 u61 61)⟩,⟨Z622,Z1447,Z2307,Z3536⟩,⟨(R u32 Z791 32),Z1754,Z2664,Z3765⟩⟩,⟨⟨⟨(R u23 (R u7 Z316 7) 23),Z3935,(R u23 (R u7 Z316 7) 23),(R u23 (R u7 Z316 7) 23)⟩,(R u82 Z1107 82),(R u7 Z1962 7),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,(R u82 Z1323 82),(R u98 Z2152 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z653,(R u95 Z1485 95),Z2361,Z3591⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1794 u97 97),(R Z2699 u114 114),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3810,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u23 Z934 23),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u7 Z322 7),Z3944,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u82 Z1119 82),Z1985,Z2965⟩,⟨⟨Z539,(R (R Z4138 u48 48) u112 112),Z539,Z539⟩,(R u82 Z1332 82),(R u98 Z2161 98),Z3318⟩,⟨Z663,(R u32 Z1502 32),Z2374,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z974 18),Z1852,Z2767⟩,⟨⟨(R u1 Z415 1),(R (R Z3972 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1197 32),Z2047,Z3007⟩,⟨Z562,Z1381,(R (R Z2217 u111 111) u123 123),Z3424⟩,⟨Z710,Z1545,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1021,Z1894,(R Z2804 u114 114)⟩,⟨⟨(R u65 Z452 65),Z4053,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,(R Z2089 u33 33),(R (R Z3118 u123 123) u128 128)⟩,⟨Z606,Z1423,Z2269,Z3489⟩,⟨(R u95 Z756 95),(R u32 (R Z1631 u31 31) 32),(R (R Z2641 u119 119) u123 123),Z3724⟩⟩,⟨⟨⟨Z282,Z3914,Z282,Z282⟩,(R (R Z1072 u81 81) u87 87),(R u98 Z1937 98),(R Z2911 u128 128)⟩,⟨⟨Z513,(R (R Z4115 u48 48) u112 112),Z513,Z513⟩,(R u18 Z1290 18),Z2117,Z3223⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3553⟩,⟨Z808,(R Z1769 u33 33),Z2678,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3823,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z941 u17 17),Z1824,Z2745⟩,⟨⟨Z395,Z3951,Z395,Z395⟩,(R u23 Z1130 23),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2977⟩,⟨⟨Z545,Z4154,Z545,Z545⟩,Z1343,Z2172,Z3324⟩,⟨Z667,Z1509,(R Z2378 u112 112),Z3616⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,(R u18 Z985 18),Z1867,(R Z2779 u50 50)⟩,⟨⟨(R u1 Z423 1),Z3979,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1224,(R Z2059 u112 112),(R Z3016 u114 114)⟩,⟨Z575,Z1398,(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨Z719,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3670⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1032,(R Z1901 u97 97),(R Z2880 u55 55)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,(R Z1259 u17 17),Z2096,(R (R Z3122 u123 123) u128 128)⟩,⟨Z614,Z1430,Z2276,Z3496⟩,⟨Z778,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3737⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3923,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1081 18),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,(R u18 Z1302 18),(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z643,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨(R (R Z828 u96 96) u112 112),Z1780,Z2682,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z963,(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z401 u71 71),Z3957,(R Z401 u71 71),(R Z401 u71 71)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2014,(R Z2991 u50 50)⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,(R (R Z1364 u31 31) u59 59),(R Z2191 u59 59),Z3333⟩,⟨Z671,(R u32 Z1515 32),(R u63 Z2396 63),Z3632⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,(R u82 Z999 82),Z1880,Z2787⟩,⟨⟨(R u65 Z437 65),Z4039,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1232 u87 87) u96 96),Z2070,(R Z3092 u59 59)⟩,⟨Z590,Z1403,Z2233,Z3462⟩,⟨Z723,(R u32 Z1617 32),Z2604,Z3686⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3901,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1043,(R u34 Z1910 34),(R Z2884 u55 55)⟩,⟨⟨Z489,Z4104,Z489,Z489⟩,Z1268,Z2103,Z3195⟩,⟨Z618,(R Z1442 u96 96),(R Z2299 u61 61),Z3517⟩,⟨(R u32 Z783 32),Z1746,Z2654,Z3747⟩⟩,⟨⟨⟨(R u23 (R u7 Z310 7) 23),Z3930,(R u23 (R u7 Z310 7) 23),(R u23 (R u7 Z310 7) 23)⟩,(R u18 Z1094 18),Z1955,Z2947⟩,⟨⟨Z525,Z4127,Z525,Z525⟩,(R u82 Z1316 82),(R u98 Z2145 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z650,Z1479,Z2339,Z3579⟩,⟨(R u82 Z906 82),Z1790,Z2693,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3837,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z969 u81 81) u87 87),(R u98 Z1839 98),Z2755⟩,⟨⟨Z405,Z3965,Z405,Z405⟩,(R u32 (R u23 Z1187 23) 32),Z2040,Z2997⟩,⟨⟨Z558,Z4166,Z558,Z558⟩,Z1370,Z2198,Z3341⟩,⟨Z701,Z1533,(R u63 Z2402 63),Z3641⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3875,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1009 82),Z1887,Z2794⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1239,Z2080,Z3111⟩,⟨Z597,(R u32 Z1411 32),Z2257,Z3469⟩,⟨(R u7 Z729 7),(R u32 (R Z1627 u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3716⟩⟩,⟨⟨⟨Z275,Z3908,Z275,Z275⟩,Z1059,(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z506 u66 66),Z4110,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1282 u81 81),(R Z2112 u97 97),(R Z3200 u61 61)⟩,⟨Z628,Z1452,Z2309,Z3538⟩,⟨(R u32 Z794 32),Z1763,Z2665,Z3771⟩⟩,⟨⟨⟨(R u23 (R u7 Z317 7) 23),Z3936,(R u23 (R u7 Z317 7) 23),(R u23 (R u7 Z317 7) 23)⟩,(R u82 Z1109 82),(R u7 Z1965 7),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z531,Z4132,Z531,Z531⟩,(R u82 Z1325 82),(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨Z654,(R u95 Z1487 95),Z2362,Z3593⟩,⟨Z917,(R Z1795 u97 97),Z2700,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z935 23),(R u34 Z1811 34),Z2732⟩,⟨⟨Z353,Z3945,Z353,Z353⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),Z2966⟩,⟨⟨Z541,(R (R Z4139 u48 48) u112 112),Z541,Z541⟩,(R u82 Z1334 82),(R u98 Z2163 98),Z3319⟩,⟨Z664,(R u32 Z1503 32),Z2375,Z3613⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3847,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z981 18),Z1854,Z2768⟩,⟨⟨(R u1 Z417 1),Z3975,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1199 32),Z2053,Z3010⟩,⟨Z563,(R Z1391 u123 123),(R Z2218 u111 111),Z3427⟩,⟨Z715,Z1546,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3652⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3883,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,Z1898,(R Z2805 u114 114)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,Z1251,Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨Z609,Z1424,(R Z2270 u112 112),Z3491⟩,⟨(R u95 Z762 95),(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),Z3726⟩⟩,⟨⟨⟨Z287,Z3916,Z287,Z287⟩,(R Z1074 u81 81),(R u98 Z1938 98),Z2912⟩,⟨⟨Z515,Z4118,Z515,Z515⟩,(R u18 Z1293 18),(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨Z814,Z1777,Z2679,Z3787⟩⟩⟩,⟨⟨⟨⟨Z88,Z3826,Z88,Z88⟩,Z951,(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z398,(R (R Z3952 u48 48) u112 112),Z398,Z398⟩,(R u23 (R u7 Z1132 7) 23),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2978⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1344,Z2174,Z3325⟩,⟨Z668,Z1510,(R Z2379 u112 112),Z3617⟩⟩,⟨⟨⟨Z173,Z3858,Z173,Z173⟩,Z995,Z1872,Z2781⟩,⟨⟨(R u1 Z424 1),Z3980,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,Z2064,(R Z3017 u114 114)⟩,⟨Z579,(R u32 Z1399 32),Z2223,Z3451⟩,⟨Z720,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3671⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3895,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1037 23),(R Z1903 u97 97),(R Z2881 u55 55)⟩,⟨⟨(R Z484 u2 2),Z4061,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1260 u17 17),Z2097,(R Z3123 u128 128)⟩,⟨Z615,Z1436,Z2281,Z3498⟩,⟨Z779,(R u98 Z1736 98),Z2647,Z3738⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3924,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z520,Z4122,Z520,Z520⟩,(R u18 Z1303 18),(R u34 Z2131 34),(R Z3228 u125 125)⟩,⟨Z645,(R u95 Z1475 95),Z2329,Z3575⟩,⟨(R (R Z829 u96 96) u112 112),Z1781,Z2690,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3831,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z964 u81 81) u87 87),(R u98 Z1836 98),(R Z2751 u125 125)⟩,⟨⟨(R Z402 u71 71),Z3959,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1182,Z2017,Z2992⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,(R (R Z1366 u31 31) u59 59),(R Z2193 u59 59),Z3335⟩,⟨Z690,(R u32 Z1516 32),(R u63 Z2398 63),Z3633⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,(R u82 Z1000 82),Z1881,Z2788⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1233 u87 87) u96 96),Z2074,(R Z3093 u59 59)⟩,⟨Z592,Z1404,(R Z2245 u48 48),Z3463⟩,⟨Z724,(R u32 Z1618 32),(R (R Z2615 u55 55) u59 59),Z3691⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3902,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1048 u17 17),(R u34 Z1911 34),Z2897⟩,⟨⟨Z492,(R (R Z4105 u48 48) u112 112),Z492,Z492⟩,Z1271,Z2106,Z3196⟩,⟨Z619,(R Z1443 u96 96),(R Z2300 u61 61),Z3521⟩,⟨(R u32 Z785 32),Z1751,Z2655,Z3756⟩⟩,⟨⟨⟨(R u23 (R u7 Z314 7) 23),(R (R Z3931 u48 48) u112 112),(R u23 (R u7 Z314 7) 23),(R u23 (R u7 Z314 7) 23)⟩,(R u18 Z1095 18),Z1958,Z2948⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,(R u82 Z1319 82),(R u98 Z2148 98),(R u63 Z3265 63)⟩,⟨Z651,Z1481,(R Z2351 u48 48),Z3582⟩,⟨(R u82 Z907 82),Z1791,(R Z2696 u114 114),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3839,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R u98 Z1840 98),Z2756⟩,⟨⟨Z406,Z3969,Z406,Z406⟩,(R u23 Z1189 23),Z2041,Z2998⟩,⟨⟨Z559,Z4167,Z559,Z559⟩,(R u95 Z1372 95),Z2200,Z3352⟩,⟨Z702,Z1534,Z2488,Z3642⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,(R u82 Z1010 82),Z1888,Z2795⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1242,Z2083,Z3112⟩,⟨Z599,(R u32 Z1412 32),Z2258,Z3471⟩,⟨(R u7 Z735 7),(R u32 (R Z1628 u31 31) 32),Z2623,Z3719⟩⟩,⟨⟨⟨Z276,(R (R Z3909 u48 48) u112 112),Z276,Z276⟩,Z1069,Z1929,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4112,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1285 u81 81),(R Z2114 u97 97),(R Z3201 u61 61)⟩,⟨Z630,Z1453,Z2311,Z3539⟩,⟨(R Z799 u48 48),Z1765,(R Z2670 u50 50),Z3773⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3938,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1113 82),(R u7 Z1967 7),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z532,(R (R Z4135 u48 48) u112 112),Z532,Z532⟩,(R u82 Z1328 82),(R u98 Z2157 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z657,(R Z1498 u125 125),Z2363,Z3594⟩,⟨(R u23 Z922 23),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z936 23),(R u34 Z1813 34),Z2733⟩,⟨⟨Z372,Z3949,Z372,Z372⟩,(R u82 Z1121 82),(R (R Z2006 u71 71) u111 111),Z2968⟩,⟨⟨Z542,(R (R Z4140 u48 48) u112 112),Z542,Z542⟩,Z1337,Z2166,Z3321⟩,⟨Z665,(R u32 Z1504 32),(R Z2376 u112 112),Z3614⟩⟩,⟨⟨⟨Z158,Z3848,Z158,Z158⟩,(R u18 Z982 18),Z1860,(R Z2776 u50 50)⟩,⟨⟨(R u1 Z420 1),Z3976,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1200 32),Z2056,(R Z3013 u114 114)⟩,⟨Z564,Z1394,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨Z716,(R Z1547 u96 96),Z2525,Z3661⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3884,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1025 23),(R Z1899 u97 97),Z2859⟩,⟨⟨Z459,(R (R Z4056 u48 48) u112 112),Z459,Z459⟩,Z1254,Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨Z612,Z1428,(R Z2271 u112 112),Z3493⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1720 34),(R Z2644 u123 123),Z3733⟩⟩,⟨⟨⟨Z288,Z3917,Z288,Z288⟩,Z1076,(R u98 Z1942 98),Z2932⟩,⟨⟨Z516,Z4119,Z516,Z516⟩,(R u18 Z1297 18),(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨(R (R Z826 u96 96) u112 112),Z1778,Z2680,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z399,Z3955,Z399,Z399⟩,(R u23 (R u7 Z1135 7) 23),(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z2989 u50 50)⟩,⟨⟨Z547,Z4157,Z547,Z547⟩,Z1349,Z2179,Z3327⟩,⟨Z669,(R u32 Z1512 32),(R Z2381 u112 112),Z3619⟩⟩,⟨⟨⟨Z175,Z3860,Z175,Z175⟩,(R u82 Z997 82),(R Z1874 u33 33),Z2782⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1229 u87 87) u96 96),Z2065,Z3071⟩,⟨Z584,(R u32 Z1400 32),Z2226,Z3452⟩,⟨Z721,(R u127 (R u95 Z1598 95) 127),Z2594,Z3683⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3896,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1038 23),Z1905,(R Z2882 u55 55)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,Z1265,Z2100,Z3177⟩,⟨Z616,Z1440,Z2283,Z3500⟩,⟨(R u32 Z780 32),(R u98 Z1739 98),Z2652,Z3739⟩⟩,⟨⟨⟨(R u23 (R u7 Z306 7) 23),Z3928,(R u23 (R u7 Z306 7) 23),(R u23 (R u7 Z306 7) 23)⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,(R u18 Z1305 18),(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨Z646,(R u95 Z1476 95),Z2335,Z3577⟩,⟨(R u18 Z890 18),Z1782,Z2691,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z965 u81 81) u87 87),(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z403 u71 71),Z3960,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u32 (R u23 Z1184 23) 32),Z2021,Z2994⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,(R (R Z1367 u31 31) u59 59),(R Z2195 u59 59),Z3337⟩,⟨Z694,Z1525,(R u63 Z2399 63),Z3635⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,(R u82 Z1007 82),Z1882,Z2789⟩,⟨⟨(R u65 Z441 65),(R (R Z4041 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2076,(R Z3094 u59 59)⟩,⟨Z593,(R u32 Z1406 32),Z2252,Z3465⟩,⟨Z725,(R u32 Z1620 32),(R (R Z2616 u55 55) u59 59),Z3697⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3906,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1057,(R u34 Z1916 34),Z2898⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,Z1277,Z2109,(R Z3198 u61 61)⟩,⟨Z621,(R Z1445 u96 96),(R Z2302 u61 61),Z3524⟩,⟨(R u32 Z789 32),Z1752,Z2656,Z3763⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3934,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1103 82),Z1959,Z2958⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,(R u82 Z1322 82),(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨Z652,(R u95 Z1484 95),(R Z2355 u48 48),Z3589⟩,⟨(R u82 Z910 82),Z1792,(R Z2697 u114 114),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3840,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),(R u98 Z1841 98),Z2757⟩,⟨⟨(R u1 Z411 1),Z3970,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 (R u23 Z1190 23) 32),Z2043,Z3003⟩,⟨Z560,(R u95 Z1373 95),Z2205,Z3384⟩,⟨Z706,Z1535,Z2499,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1011 82),Z1892,Z2799⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1245,(R Z2086 u33 33),Z3113⟩,⟨Z600,(R u32 Z1413 32),Z2259,Z3473⟩,⟨(R Z747 u31 31),(R u32 (R Z1629 u31 31) 32),Z2630,Z3721⟩⟩,⟨⟨⟨Z277,Z3912,Z277,Z277⟩,(R (R Z1070 u81 81) u87 87),(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4113,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1286 u81 81),(R Z2115 u97 97),Z3220⟩,⟨Z631,Z1455,Z2320,Z3540⟩,⟨Z804,Z1766,(R Z2671 u50 50),Z3774⟩⟩,⟨⟨⟨(R u23 (R u7 Z319 7) 23),Z3939,(R u23 (R u7 Z319 7) 23),(R u23 (R u7 Z319 7) 23)⟩,(R u82 Z1114 82),(R u7 Z1971 7),(R Z2963 u125 125)⟩,⟨⟨Z534,(R (R Z4136 u48 48) u112 112),Z534,Z534⟩,(R u82 Z1329 82),(R u98 Z2158 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z659,Z1500,Z2364,Z3595⟩,⟨(R u23 Z924 23),Z1799,(R (R Z2722 u55 55) u61 61),Z3808⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
