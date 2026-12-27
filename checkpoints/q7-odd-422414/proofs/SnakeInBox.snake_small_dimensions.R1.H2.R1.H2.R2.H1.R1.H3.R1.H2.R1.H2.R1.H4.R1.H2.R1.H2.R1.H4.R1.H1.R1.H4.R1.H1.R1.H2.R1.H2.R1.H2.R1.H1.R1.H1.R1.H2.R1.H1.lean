import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136349911810076) (lf 155655) (lf 155655)) (lf 160532187676712) (lf 129207314784459) (lf 1666395641519685682)) (node (lf 2080497675) (lf 12684992653) (lf 63228026216531) (lf 3449251)) (node (lf 30238650343447) (lf 16443220149) (lf 136903762043033) (lf 3178821)) (node (lf 102814874558603) (lf 4094124061) (lf 62129454243881) (lf 3482023))) (node (node (node (lf 10134610055) (lf 1490998) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 7315628109) (lf 16712114419)) (node (lf 927820697673220230) (lf 7583703081) (lf 981902380739747986) (lf 3490079)) (node (lf 87421443301511) (lf 12282290327) (lf 990912328639266970) (lf 3457359)) (node (lf 85837127663781805736280084) (lf 4094107697) (lf 1630362445917470794) (lf 3449251))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 12322848423588720623630) (lf 136905641238713)) (node (lf 3422740499) (lf 32439284424723) (lf 14832836821) (lf 3244331)) (node (lf 48932092846103) (lf 94300641405253634983526424) (lf 6376087631) (lf 3178845)) (node (lf 17044242358287) (lf 56630687899719) (lf 1639370194860736556) (lf 102264245534736))) (node (node (node (lf 7453250302387237781643) (lf 1966192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167022219) (lf 62127843418129) (lf 134156258083004)) (node (lf 29139004497941) (lf 1089973376486105234) (lf 119311441748167) (lf 3522871)) (node (lf 17044376608779) (lf 32439015923739) (lf 57731273252903) (lf 3309929)) (node (lf 18144022437905) (lf 7047028807) (lf 13577380161132188991536) (lf 1245208)))) (node (node (node (node (lf 1204363) (lf 117658348077086) (lf 1204363) (lf 1204363)) (lf 12081004712) (lf 120410416439435) (lf 134706483585203)) (node (lf 43432789794823) (lf 3288686631) (lf 12470512453668838203410) (lf 3383707)) (node (lf 30238650327059) (lf 31339772796967) (lf 136354006204568) (lf 3293509)) (node (lf 120407194820747) (lf 103916399665309) (lf 13282160193960348811304) (lf 3391859))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 15906480331) (lf 16443662517)) (node (lf 79724190736521) (lf 7583703085) (lf 1744981) (lf 3293473)) (node (lf 118209782161559) (lf 66524279136309) (lf 120410617757850) (lf 3162451)) (node (lf 103914386186381) (lf 1441184869865881632) (lf 130307900334283) (lf 3416479))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 8560118009301034123400) (lf 114912858300559) (lf 136905574121656)) (node (lf 10134659219) (lf 11289668611578937106450) (lf 14832803989) (lf 3440943)) (node (lf 84122774184073) (lf 136901614297257) (lf 6375989279) (lf 3514795)) (node (lf 10551960965571011592206) (lf 56630687883271) (lf 132507057873069) (lf 1179664))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 1417261) (lf 114912858316945) (lf 8658034801)) (node (lf 117108257235091) (lf 7852171315) (lf 118761685926086) (lf 3440955)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 1612345298024710182) (lf 3441003)) (node (lf 2214830097) (lf 1663051) (lf 132507057856689) (lf 133051108442136)))) (node (node (node (node (lf 2617368583) (lf 128653464518686) (lf 2617368583) (lf 2617368583)) (lf 56628540153895) (lf 981897982156300426) (lf 134156727763122)) (node (lf 87420906365067) (lf 166029477363750) (lf 133605361361107) (lf 3211543)) (node (lf 47830836371463) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3293511)) (node (lf 6862900449933387776138) (lf 12685107357) (lf 132506789404841) (lf 3539315))) (node (node (node (lf 9740205152083120300038) (lf 1523770) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046897705) (lf 14027432077) (lf 1117027414004367540)) (node (lf 7674566190327676371080) (lf 132503030800529) (lf 6241853525) (lf 3260709)) (node (lf 118209782145159) (lf 66524279136297) (lf 121510733455517) (lf 3490135)) (node (lf 8117414157133615939732) (lf 1441222253261226016) (lf 129758144512202) (lf 3441023))) (node (node (node (lf 11476770955) (lf 136353804124246) (lf 11476770955) (lf 11476770955)) (lf 58827831877675) (lf 936862535504150670) (lf 1121530463204868280)) (node (lf 10403111059) (lf 133602945179827) (lf 48934106587207) (lf 3162419)) (node (lf 6789122479188201341064) (lf 833265998702641304) (lf 194621209362531) (lf 3342691)) (node (lf 87421577519247) (lf 127008023109831) (lf 16175177933) (lf 136349106503696))) (node (node (node (lf 112711552966797) (lf 136355548954736) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 114912791199888) (lf 3187075)) (node (lf 117108525703317) (lf 12416622771) (lf 118211594469526) (lf 3277117)) (node (lf 50031738740763) (lf 103916399648939) (lf 127558852821190) (lf 3178861)) (node (lf 88521357631633) (lf 50033081278475) (lf 132506990739632) (lf 102265050841116)))) (node (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 10847144912192706764806) (lf 6241755211) (lf 66528306159701)) (node (lf 113810124972175) (lf 1450033) (lf 120410953375891) (lf 3359007)) (node (lf 84023517546404981246148614) (lf 101717107957911) (lf 121510733439179) (lf 3342667)) (node (lf 8043618171440365453450) (lf 1532087) (lf 136355080093864) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 136351925076026) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 8707854109071898132620) (lf 13872528070710125199416)) (node (lf 7674638256168252833928) (lf 32439284441139) (lf 14564368595) (lf 3211559)) (node (lf 7896026202252887867526) (lf 3825541145) (lf 14832803997) (lf 3391835)) (node (lf 1302559) (lf 1736908) (lf 129207784521898) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 131956025983066) (lf 13624270987) (lf 13624270987)) (lf 58827831861259) (lf 1712209) (lf 16376496348)) (node (lf 14161240211) (lf 133603213598867) (lf 12617996333166656897094) (lf 3408183)) (node (lf 7969822190145161576584) (lf 1531963) (lf 16242229475) (lf 3457383)) (node (lf 720663361889681550) (lf 117661570228358) (lf 1080994218401956012) (lf 102264782405656))) (node (node (lf 1140973575) (lf 15906218155) (lf 50033618231379) (lf 3285391)) (node (lf 17044108140563) (lf 12685090997) (lf 66526426882073) (lf 3473729)) (node (lf 87421711769739) (lf 846779546229620890) (lf 127008761233574) (lf 3285391)) (node (lf 88521290514576) (lf 12175328513094859710474) (lf 1990771) (lf 1277980))))) (node (node (node (node (node (lf 141838208024582) (lf 100066161770526) (lf 141838208024582) (lf 141838208024582)) (lf 1417385) (lf 120410282221707) (lf 1666395090623021106)) (node (lf 43432789794827) (lf 15906349229) (lf 50033618214931) (lf 3482023)) (node (lf 47830836387863) (lf 16443154581) (lf 136903762026649) (lf 3195205)) (node (lf 120407060603019) (lf 33539064504349) (lf 66527500754985) (lf 3506545))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 100066833784966) (lf 100344827939109294114947084) (lf 136905641320661)) (node (lf 927828394254614662) (lf 401425) (lf 1089988771796639890) (lf 3522847)) (node (lf 118208171548823) (lf 828762948696850582) (lf 120960977617050) (lf 3490127)) (node (lf 86322065875085) (lf 4094107681) (lf 1630362445917470762) (lf 3539321))) (node (node (node (lf 2885804043) (lf 131955220676686) (lf 2885804043) (lf 2885804043)) (lf 12416524425) (lf 12322848423588720590862) (lf 136905641107641)) (node (lf 5570224147) (lf 63225878470707) (lf 16443449557) (lf 3309867)) (node (lf 31337759285257) (lf 101717107974297) (lf 6376087583) (lf 3244381)) (node (lf 10551960966121102983190) (lf 56630687948871) (lf 1639371844329504812) (lf 113259361976336))) (node (node (node (lf 42333143965709) (lf 1982578) (lf 42333143965709) (lf 42333143965709)) (lf 102266125508746) (lf 62127843385361) (lf 134156258083004)) (node (lf 46731190542357) (lf 1482805) (lf 119311441748119) (lf 3211577)) (node (lf 32437673631771) (lf 1414163272303001642) (lf 1612345848116297798) (lf 3342697)) (node (lf 2214846489) (lf 7047094345) (lf 13577380161132188794928) (lf 126454038577176)))) (node (node (node (node (lf 9799024774) (lf 119857371365406) (lf 9799024774) (lf 9799024774)) (lf 1368103) (lf 129206509461643) (lf 133605898215603)) (node (lf 5301723143) (lf 3288686607) (lf 120410953392339) (lf 3211529)) (node (lf 47830836371475) (lf 31339772796951) (lf 1794139) (lf 3342661)) (node (lf 120409073901723) (lf 12685107381) (lf 13282196222757367775272) (lf 3424627))) (node (node (node (lf 13356032135) (lf 113262180548666) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 13758980237) (lf 16712114389)) (node (lf 114910844559501) (lf 7583703081) (lf 5973385299) (lf 3178789)) (node (lf 118208171532435) (lf 3825655849) (lf 1810525) (lf 3359063)) (node (lf 121506840682637) (lf 1441222253529727024) (lf 130307900334251) (lf 3359103))) (node (node (node (lf 5033517067) (lf 128657222615126) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 114912858267791) (lf 136905573990584)) (node (lf 10403094675) (lf 11289920813158069854226) (lf 16443416725) (lf 3457327)) (node (lf 119307280507029) (lf 136901614297241) (lf 1859683) (lf 3162467)) (node (lf 10805829787) (lf 12027664488512367419398) (lf 15906726093) (lf 126453501706256))) (node (node (node (lf 112710479093899) (lf 136354877866086) (lf 112710479093899) (lf 112710479093899)) (lf 3288703019) (lf 132505178595473) (lf 1056889)) (node (lf 99516339626131) (lf 4094107701) (lf 972895731106496662) (lf 3473723)) (node (lf 50029859659795) (lf 12685107379) (lf 128108608643271) (lf 3457387)) (node (lf 2214797329) (lf 50033081294923) (lf 132507057660081) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 131951999451166) (lf 4764852231) (lf 4764852231)) (lf 3691307015) (lf 1053955576194228362) (lf 1099011914909499570)) (node (lf 113809185431691) (lf 166029477363726) (lf 120410819158163) (lf 3277079)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3342663)) (node (lf 8043492070650799079562) (lf 12685058205) (lf 136904835915945) (lf 3228021))) (node (node (node (lf 84122371432583) (lf 126456320278586) (lf 84122371432583) (lf 84122371432583)) (lf 89464347826477860678582280) (lf 15906611405) (lf 2039929)) (node (lf 7674638247921714299016) (lf 97318323159184) (lf 7852466261) (lf 3309861)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 14832853197) (lf 3539287)) (node (lf 8117414157133615939724) (lf 630857) (lf 129758144512170) (lf 3473791))) (node (node (node (lf 13624254603) (lf 1785946) (lf 13624254603) (lf 13624254603)) (lf 3959775243) (lf 114363102478478) (lf 16443613405)) (node (lf 12013723795) (lf 102816485367955) (lf 48934106587159) (lf 3277107)) (node (lf 7969714099905612644488) (lf 1116994424628740264) (lf 194621209395299) (lf 3359079)) (node (lf 10671579287) (lf 118211393151111) (lf 16175177901) (lf 85772107743256))) (node (node (lf 918828891648401546) (lf 7315365933) (lf 131955422773392) (lf 3195139)) (node (lf 954862087250813074) (lf 12685058227) (lf 1777753) (lf 3350935)) (node (lf 50031738707987) (lf 103916399648923) (lf 127558852821158) (lf 3244397)) (node (lf 88521357598865) (lf 58829174300683) (lf 132506990543024) (lf 113260167282716)))) (node (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 100616656707719) (lf 7315497035) (lf 66528306159669)) (node (lf 113810124955787) (lf 401453) (lf 133605092909203) (lf 3408159)) (node (lf 87421443301523) (lf 12416639143) (lf 121510733439131) (lf 3375437)) (node (lf 8043618172539877081226) (lf 1532063) (lf 136355549880488) (lf 3252619))) (node (node (node (lf 92368641532038) (lf 119860592590926) (lf 92368641532038) (lf 92368641532038)) (lf 15637749927) (lf 1695823) (lf 13872528070710125068344)) (node (lf 1204243) (lf 63225610018867) (lf 14832804051) (lf 3309863)) (node (lf 7896026205551489900678) (lf 8120639529) (lf 14832738461) (lf 3440987)) (node (lf 18144022454295) (lf 1630279) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 136354072559706) (lf 11476885643) (lf 11476885643)) (lf 10994736881380184383498) (lf 62127843434573) (lf 16376496316)) (node (lf 14161436819) (lf 837769598330101906) (lf 12617996333166656897046) (lf 3424567)) (node (lf 7969822190145161560200) (lf 33539064487979) (lf 16242262243) (lf 3506535)) (node (lf 1318945) (lf 126457663250566) (lf 1974385) (lf 113259898847256))) (node (node (lf 2080514063) (lf 12685025453) (lf 63227757764691) (lf 3293443)) (node (lf 30238247673875) (lf 12416622741) (lf 12691760790363645214744) (lf 3506497)) (node (lf 120407194837147) (lf 1548349) (lf 1908841) (lf 3375473)) (node (lf 88521290481808) (lf 120410416455883) (lf 64329148555347) (lf 126454307012636))))) (node (node (node (node (node (lf 1138823) (lf 102265185058846) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 129206375243915) (lf 134706483716307)) (node (lf 5301723147) (lf 15906218125) (lf 63227757748243) (lf 3514795)) (node (lf 30238247673863) (lf 9002857885867424759956) (lf 136354006221012) (lf 3227973)) (node (lf 120409073885339) (lf 4094074909) (lf 66528037642313) (lf 3539313))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 126455112851590) (lf 14027432139) (lf 136905641320629)) (node (lf 1187857) (lf 925745) (lf 1089990970819895442) (lf 3178785)) (node (lf 100615582834823) (lf 1515577) (lf 120960977551514) (lf 3539279)) (node (lf 103914386186389) (lf 4094042145) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 5033287691) (lf 136353267253326) (lf 5033287691) (lf 5033287691)) (lf 15637881001) (lf 12322848423038629232654) (lf 136904835801273)) (node (lf 3422773267) (lf 63225610002451) (lf 14564368533) (lf 3359023)) (node (lf 84628054252200188107210772) (lf 136901614297269) (lf 6376054863) (lf 3277149)) (node (lf 10551960966121102983182) (lf 47834057990151) (lf 16175177963) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 2031736) (lf 86321394720907) (lf 86321394720907)) (lf 128655344107691) (lf 12396576851988690042896) (lf 1056863)) (node (lf 10182981059645553156114) (lf 3825639475) (lf 119311441649815) (lf 3359035)) (node (lf 50029859676187) (lf 1414163272303001626) (lf 1612345848116297766) (lf 3359083)) (node (lf 2214846481) (lf 7047028745) (lf 13577380161131920359472) (lf 128653061865496)))) (node (node (node (node (lf 1105927) (lf 1294366) (lf 1105927) (lf 1105927)) (lf 3691323431) (lf 129207314768011) (lf 134156727894226)) (node (lf 5301854223) (lf 3288653839) (lf 133605092925651) (lf 3211535)) (node (lf 47832446984211) (lf 31339772698647) (lf 51133398278219) (lf 3162439)) (node (lf 120409073868947) (lf 103916399599773) (lf 13282196226605859799080) (lf 3473779))) (node (node (node (lf 7305658333200028598407) (lf 117660227125306) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825606697) (lf 14832771277) (lf 16712114357)) (node (lf 114910844690577) (lf 7583703057) (lf 6241820755) (lf 3195173)) (node (lf 118209782145171) (lf 3825655833) (lf 1567303803253391388) (lf 3424599)) (node (lf 6936696433977169445004) (lf 1441222253529727008) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 9597722763) (lf 131955757547606) (lf 9597722763) (lf 9597722763)) (lf 3959791659) (lf 113813078204559) (lf 1121530463204868280)) (node (lf 12013707411) (lf 11289920815357093109778) (lf 9003002018649834406036) (lf 3506479)) (node (lf 119307280507017) (lf 136901614280857) (lf 63229100089443) (lf 3260771)) (node (lf 10805829783) (lf 12027736546106405347334) (lf 15906726061) (lf 128652524994576))) (node (node (node (lf 95118293082253) (lf 131957099724906) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 132505178579089) (lf 1056881)) (node (lf 117108525670547) (lf 7852204085) (lf 118761685926038) (lf 3506491)) (node (lf 32437673615371) (lf 12685107371) (lf 128108608413863) (lf 3506539)) (node (lf 10625473221738958618640) (lf 58829979623499) (lf 132506789224625) (lf 86871887822876)))) (node (node (node (node (lf 2617434119) (lf 133051511095326) (lf 2617434119) (lf 2617434119)) (lf 6912663591) (lf 1053962173263995018) (lf 133605831098546)) (node (lf 87420906365063) (lf 166029477330958) (lf 133604958691475) (lf 3522841)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3375433)) (node (lf 8043618172539944263826) (lf 12684992669) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 92918464454791) (lf 128655343566906) (lf 92918464454791) (lf 92918464454791)) (lf 11879653543) (lf 14832738445) (lf 66527500640313)) (node (lf 7674638256168252850316) (lf 131953275011240) (lf 7852499029) (lf 3326245)) (node (lf 7895918115861830975622) (lf 3825639449) (lf 121510733389981) (lf 3211609)) (node (lf 8117414155484147122316) (lf 178126521466952) (lf 129758144315562) (lf 3506559))) (node (node (node (lf 10403045515) (lf 126458467762266) (lf 10403045515) (lf 10403045515)) (lf 7181131819) (lf 114363102445710) (lf 16443482301)) (node (lf 14161207443) (lf 133603213615283) (lf 48934106488855) (lf 3309875)) (node (lf 7969822190145161576596) (lf 1116994424628740248) (lf 133606435250403) (lf 3408231)) (node (lf 10671579279) (lf 127007486173319) (lf 132507057627309) (lf 86871619387416))) (node (node (lf 918828892453707914) (lf 11879686315) (lf 131955422757008) (lf 3227907)) (node (lf 954862087519248530) (lf 12148170901) (lf 66526426882133) (lf 3375425)) (node (lf 50031738707979) (lf 12550824091) (lf 1044962122311188646) (lf 3309933)) (node (lf 88521223381137) (lf 58829979607051) (lf 132506722107568) (lf 117658213859356)))) (node (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 6241787981) (lf 1675403390463148084)) (node (lf 113810124955783) (lf 7583703085) (lf 133605361344659) (lf 3440927)) (node (lf 100615582834835) (lf 12416639127) (lf 120410684874907) (lf 3408207)) (node (lf 1286173) (lf 1499295) (lf 1925227) (lf 3375481))) (node (node (node (lf 92369178402950) (lf 1687630) (lf 92369178402950) (lf 92369178402950)) (lf 12416589993) (lf 43435743043599) (lf 13872528070709319761976)) (node (lf 3422724115) (lf 63225878454323) (lf 16443416787) (lf 3457321)) (node (lf 7896026205551422750854) (lf 8120639513) (lf 995415378645057692) (lf 3473755)) (node (lf 18144022454287) (lf 47834058006599) (lf 62129722712141) (lf 86871082516496))) (node (node (node (lf 13624369291) (lf 1884262) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 62127843434569) (lf 16376365244)) (node (lf 7748434236364146507923) (lf 1089973376620331187) (lf 12617996333166656798742) (lf 3473719)) (node (lf 1269787) (lf 33539064487963) (lf 1892455) (lf 3539303)) (node (lf 18144022470673) (lf 126458200121478) (lf 62129722695729) (lf 117657945423896))) (node (node (lf 43432789811215) (lf 11879686285) (lf 63228026200147) (lf 3326211)) (node (lf 47830433718291) (lf 16443187381) (lf 136903762043093) (lf 3522881)) (node (lf 102814874558611) (lf 4094124085) (lf 66528037642343) (lf 3408241)) (node (lf 88521156264080) (lf 129206509478091) (lf 1666395641519816786) (lf 128653330300956))))) (node (node (node (node (node (lf 1204359) (lf 113260301500446) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 129207314800843) (lf 134706483716275)) (node (lf 2080497671) (lf 8707709976289488486540) (lf 63228026183699) (lf 3547567)) (node (lf 47832447000599) (lf 1499191) (lf 119311374647448) (lf 3260741)) (node (lf 120407194820755) (lf 11658617006051033448476) (lf 66528037642281) (lf 3359091))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 14832738507) (lf 16443662549)) (node (lf 44533509398537) (lf 7583703057) (lf 1089990970954113170) (lf 3244321)) (node (lf 118207768879239) (lf 3825655861) (lf 990912328639266970) (lf 3244369)) (node (lf 121506572230805) (lf 3825606689) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 2885902347) (lf 1753174) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 114912858300615) (lf 136905574121688)) (node (lf 5570256915) (lf 63225878437907) (lf 16443482325) (lf 3408175)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 6376054815) (lf 3318163)) (node (lf 10551960966121102950414) (lf 56630151012359) (lf 132507057873101) (lf 119856431841296))) (node (node (node (lf 95117487743115) (lf 128658296356966) (lf 95117487743115) (lf 95117487743115)) (lf 128654404575370) (lf 132505178595533) (lf 25636634718)) (node (lf 86321931657363) (lf 4094074931) (lf 118211661586583) (lf 3391803)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 1612345848116068390) (lf 3391851)) (node (lf 2214830105) (lf 99135754527527676485877768) (lf 132507057856721) (lf 131951596797976)))) (node (node (node (node (lf 1543626759) (lf 126454441230366) (lf 1543626759) (lf 1543626759)) (lf 6912548903) (lf 1053962173398221003) (lf 134156727894194)) (node (lf 81605370651179753903570950) (lf 2886000655) (lf 118211795902611) (lf 3277077)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 51133398278171) (lf 3211591)) (node (lf 120409073868939) (lf 12685107373) (lf 136905372803303) (lf 3506547))) (node (node (node (lf 22541666230281) (lf 119859250413626) (lf 22541666230281) (lf 22541666230281)) (lf 7046832169) (lf 15906513101) (lf 16443416757)) (node (lf 6493974569610265067656) (lf 132503030833297) (lf 7852433491) (lf 3227941)) (node (lf 118208171532423) (lf 8120639543) (lf 14832853205) (lf 3473751)) (node (lf 8117288054694580748428) (lf 1441222253529661472) (lf 129207851638955) (lf 3408255))) (node (node (node (lf 10403029131) (lf 133055269191766) (lf 10403029131) (lf 10403029131)) (lf 7181017131) (lf 114363102478534) (lf 136904768684216)) (node (lf 14161191059) (lf 100617462112403) (lf 1761367) (lf 3522863)) (node (lf 119307280490633) (lf 136901614182553) (lf 194620672491619) (lf 3309923)) (node (lf 10805829775) (lf 12027736550504451858438) (lf 130307900154029) (lf 131951059927056))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 131955422773452) (lf 3162371)) (node (lf 99516339658901) (lf 7852236853) (lf 118761685827734) (lf 3522875)) (node (lf 50029859659787) (lf 12685107355) (lf 127008828350631) (lf 3539307)) (node (lf 88521357631641) (lf 58829979639883) (lf 132506990739664) (lf 100066027552796)))) (node (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 6912532487) (lf 1679437) (lf 2007157)) (node (lf 113809185431687) (lf 166029074677774) (lf 133605361377491) (lf 3375389)) (node (lf 84023517438318590189256710) (lf 12416639155) (lf 12765570287405265141786) (lf 3244363)) (node (lf 8043618172539944263818) (lf 851282596235411612) (lf 131957033582760) (lf 3309941))) (node (node (node (lf 92919001325703) (lf 131953878499386) (lf 92919001325703) (lf 92919001325703)) (lf 12416524455) (lf 15906480269) (lf 13872528070710125199448)) (node (lf 7674638256168252850312) (lf 1466419) (lf 7852433429) (lf 3162407)) (node (lf 7896026205551489900690) (lf 8120639541) (lf 14832853149) (lf 3359067)) (node (lf 8117414157133615890572) (lf 1745101) (lf 1062978719843958954) (lf 3539327))) (node (node (node (lf 11476787339) (lf 128657491050586) (lf 11476787339) (lf 11476787339)) (lf 7181000715) (lf 113813011087502) (lf 15906611389)) (node (lf 12013756563) (lf 133602945163411) (lf 47834326425623) (lf 3359031)) (node (lf 7969822186296669536392) (lf 1116994424628641944) (lf 15705358563) (lf 3424615)) (node (lf 10671546511) (lf 127008023044231) (lf 15906480301) (lf 100065759117336))) (node (node (lf 1171471) (lf 12684992683) (lf 1728595) (lf 3260675)) (node (lf 1237015) (lf 16443154611) (lf 66526426882121) (lf 3440961)) (node (lf 87421711769747) (lf 12550758555) (lf 127558852591782) (lf 3342701)) (node (lf 88521290514584) (lf 12175256455500821782538) (lf 1085497268139327664) (lf 119857237147676)))) (node (node (node (node (lf 13355786375) (lf 119858981978166) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 7315529805) (lf 1675405039931916340)) (node (lf 711647915559436422) (lf 401449) (lf 1089990970954121427) (lf 3473695)) (node (lf 118207768879251) (lf 12282388631) (lf 120960977617098) (lf 3440975)) (node (lf 51131384569877) (lf 12483739806) (lf 59930564976683) (lf 3424633))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 11879653513) (lf 12322848423588720623686) (lf 136905641238745)) (node (lf 1812127763) (lf 63225475784723) (lf 14295916693) (lf 3162411)) (node (lf 1253401) (lf 66524279021593) (lf 6376087639) (lf 3490139)) (node (lf 18144022421519) (lf 56630151028807) (lf 62129722712109) (lf 100065222246416))) (node (node (node (lf 13624500363) (lf 1917034) (lf 13624500363) (lf 13624500363)) (lf 129205167038635) (lf 62127843434513) (lf 15839494332)) (node (lf 1220629) (lf 1089971177462849682) (lf 12617996332616565440534) (lf 3506487)) (node (lf 17044376608787) (lf 33539064422427) (lf 57731273482279) (lf 3211625)) (node (lf 2214846493) (lf 5973286983) (lf 13577380161132188991568) (lf 119856968712216))) (node (node (lf 5301739535) (lf 15906250925) (lf 63227623530515) (lf 3350935)) (node (lf 17044108140551) (lf 12685058197) (lf 119311441764505) (lf 3547567)) (node (lf 120407060603027) (lf 4094124077) (lf 62129454243913) (lf 3457393)) (node (lf 368681) (lf 113813212455051) (lf 1666395641519816754) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4a439c2a70f91 0x1eb434c48758f5a 0x1b2243bc6f50d33 0x21ee3ab88798f42) (w 0x21f642e857d10c9 0x70a43fc7ad0de9 0x15c04f488182e2 0x221623484529107)) (q (w 0x1bea37ec6870df9 0x1bee35083b10d0a 0x1bdc3cfc7a10f3d 0x22261d88639110f) (w 0x20c2445c2ad0761 0x1eb4362488d82e2 0x22462be8636911f 0x1a2634487ab0ccd))) (q (q (w 0x1eaa449c7ad0f39 0x1eb437248958f5a 0x225e34187588dcb 0x22543ce48998ad2) (w 0x226e4488667112b 0xec4362c87f0d89 0x224e44986d6913b 0x166a44fc4070a3d)) (q (w 0x8422a48a18476 0x229621283b89147 0x1eb43bd48a788aa 0xee2455c7ab1153) (w 0xffc1dc48ad88d2 0x22c634386a2915f 0x1abc459c79b0ee5 0x1c1245ac2010b82)))) (q (q (q (w 0x22ce1da85c11166 0xec245bc2150521 0x1ed433348b9854a 0x199c34387b69177) (w 0x1e0434f46a38d46 0x227414848bd8d96 0x1ffe1c087fe913b 0x214a45fc12709dd)) (q (w 0x712460c8470a7e 0x229c22b48c382e2 0x231602a8524914f 0x231e42985431019) (w 0x2014464c2550525 0x23360f287c89197 0x2a31ac6350bc9 0x1e9436848cf85b2))) (q (q (w 0x1b4610082cb0d56 0x17c2468c32f061d 0x1782469c5f5085e 0x1d4a46ac2a10b0e) (w 0x119c1dc47539152 0x71246cc3db11af 0xbc416d48db917a 0x9dc13c865a91bb)) (q (w 0x238637286f491bf 0x2292471c5c50bdd 0x1e6c38248e58972 0x23a6280864e91cf) (w 0x71a475c6210c21 0x542476c3af10ee 0x1e0439048ef868e 0x1c8e3a487228e43))))) (q (q (q (q (w 0x1a0436d46cd8d9a 0x1cde3d6873691e3 0x1b9a479c6850dd9 0x23cc39f48f58f52) (w 0x23de1e8844e91e7 0x14923d8c7b10ccd 0xee247cc53307f6 0x1a0c36548fb89fe)) (q (w 0x23fe37c829511fb 0x2406005809b1079 0xc4a481c545108d 0x240ca4905864a) (w 0x6240054195832e 0x1eb436b4197830e 0x241e44983128daf 0x1bd2484c8870c75))) (q (q (w 0x2436189890b8dae 0x1a8418986850dbd 0x1cb63d0872c921f 0x1eb439549118d3a) (w 0x1a72489c79d0e57 0x1a1c3c2491591e2 0x34409e49178bca 0x1b2c3c087b29233)) (q (w 0x246e14a86cb8cce 0xa5448ec6870d9d 0x2486396871e923f 0xee2428c32f10a1) (w 0x1a1435049238a66 0x1a86280864a8d0b 0x2084492c32f10c9 0x1b8c3d386ac924f)))) (q (q (q (w 0x19e436946e38402 0xed233cc6b1059a 0x19fc35a49298e02 0x1024292467f8402) (w 0x24ae310864a8d6b 0x13b2496c5471019 0x23d436c492f8932 0x24ce310860e9263)) (q (w 0xeba49ac5550b65 0x1ea439c493791fe 0x24ee3ab85669273 0x1a7a49ec6210c8d) (w 0x1a0449d493f8e42 0x21342c788488d03 0x213633488649093 0x219249dc5d10be5))) (q (q (w 0x47c0ab49418cd6 0x1b6e43c86da9287 0x11542278059013d 0x25163d0871e90f3) (w 0x21524a3c4090a3d 0x21fc3d549498902 0x1fea3d5c667075e 0x159a43fc8330702)) (q (w 0x1bec0e3494b8afa 0x25363a985e48df7 0x3d21a0c6e30681 0x69e06584c9034e) (w 0x2042371c92d108d 0x153442f492d8a9a 0x214a4a8c863129f 0x71a4a9c7f902ca)))))) (q (q (q (q (q (w 0x6d24aac295117a 0x13b24abc53b072a 0x17c24acc4ff091e 0x1d243da495b8b32) (w 0x257635181c68f6b 0x11d2426c84d10c1 0x257e22a8457084a 0x17944b0c6830efd)) (q (w 0x1742da855a92c7 0x9dc14185b492cb 0x25a61db847492cf 0x11524b5c7ad0ec9) (w 0x8141aa496d87aa 0xa8c1d8435586ae 0xa8c47f83b086af 0x1e843c5496f8cca))) (q (q (w 0x14402b80ae92e3 0x1d96454876480a3 0xd4a3c3c7ad0f0d 0xaca3d6c203040e) (w 0x85442a48a9847a 0x1e7431e4973903e 0x25de37a83ac92eb 0x25e641e854110a5)) (q (w 0x1aac4bdc7a50cdd 0x95c4bec2010006 0x1ea43c4497f849e 0x260e3c3879c9303) (w 0x1d524c2c255052d 0x21ba3c4c7890f52 0x1b141d74987865e 0x19bc00149898526)))) (q (q (q (w 0xa422a466f8ce2 0xc4c449863c8ce3 0x26361ee84569317 0x1b9c4c7c7a90d8d) (w 0xcb419787ea8dcf 0x238647083669323 0x148a4c9c2551071 0x1a1c37749958316)) (q (w 0x1bbe19687dc8d0f 0x1b724cbc2150ad1 0x1742dc49998d06 0x101c22b499b80b6) (w 0x15c02c85b8933b 0x2304203883c933f 0xcbc1d849a19206 0x26962be863c9347))) (q (q (w 0x1be24d3c5c50b65 0x152440646838d06 0x231c20389a9907a 0x26b630b86589357) (w 0x1972341c6830efd 0x26be30b877f86f6 0x1962498c931061d 0xb0c30149b18b8a)) (q (w 0x248e29789229367 0x240c41e49b58a3e 0x26de26186309207 0x19724dcc2f70cb9) (w 0x63429149bb8c2e 0x26fe3c0876a937b 0xc0432c49c18dd6 0x26643ac49c38cbe))))) (q (q (q (q (w 0x26662b4830f0eb3 0x16924e2c2c306c9 0x27041b349c784aa 0x1d9a4e5c5a51393) (w 0x12f425149cd8f52 0x27462dd865e939f 0x1da23e2c1f30f89 0x17f42d0878b0f42)) (q (w 0x274e34383628f17 0x169c149898f0ecd 0x10ec04e89008ecf 0x854187498f92f2) (w 0x275e263865e93ab 0x18f2394c7a50e51 0x199444549d98af6 0x276e315865c9117))) (q (q (w 0x277615282a30f9d 0x14a24d2c6651349 0x1e843ab49df892e 0xa4443d85668f43) (w 0x27861e8845690f7 0x13c24f1c9070c71 0xee24f2c0270056 0x27a627689e78982)) (q (w 0x239427749eb885a 0x17cc120859891cb 0x130c1dc45998bde 0x27be1e984f093db) (w 0x27c61dc84c10a45 0xc4c4f9c6db0521 0x27de25d83b893eb 0x27aa4fcc1cf08a5)))) (q (q (q (w 0x27ee292842d13ee 0x27f62b387590625 0x165a4ffc6170c8d 0x2806323864b048a) (w 0x19942f287530acd 0x280e20685288ea7 0x1b3a502c8fd0525 0x25ec38046cf922e)) (q (w 0x25f2380c3b50006 0x159248bc2b90582 0x19942be8215129a 0x25ee2a5860e929b) (w 0x1962503c37b0cbd 0x27cc18a4a098986 0x218441082a5042a 0x282e02e845693e7))) (q (q (w 0x13b2506c09b03b2 0x10042924a0f892e 0x23ec45f4a118a66 0x284e263860c917f) (w 0x113a50ac4910a46 0x9143254a17880e 0x242c1d84a198c8e 0x1ec3df4a1b8622)) (q (w 0x19e633c8200943b 0x287e29484270a45 0x28862a381030385 0x18ea3d4c7a90d35) (w 0x1eba44ac667112a 0x199c2888a239272 0xfac1f88700944b 0x147c02e8412944f))))))) (q (q (q (q (q (q (w 0x24540e34a298a46 0x24241d649158622 0xd8430149098cd6 0x7c01e4a2b8b4e) (w 0x17d2517c243145b 0x1ea439c4a318b1e 0xed447387268e73 0x11e4380446588ca)) (q (w 0x59428a47278906 0x1e0439e47a987de 0xfbc2d385110ed6 0x1dae0b181c28e7b) (w 0x239e1dc848b0821 0x2e405a801b0079 0x28ce1e884f08037 0x28d602e805508a5))) (q (q (w 0x1cfc2fe87490f1d 0x28de121803a8f1f 0xfe433e86f30e31 0x172c2d843f98006) (w 0x184251dc3fd1473 0x71a51ec617056e 0x15ca51fc4db1222 0x892520c21d0b22)) (q (w 0x1ed43984a43846a 0x1a8c44047b58cce 0x1ebe3d786668d47 0x542385c70b0769) (w 0xc7c2764a458066 0x29262f38646948f 0x1eda398c7490e61 0x199c1b48a4b8d0e)))) (q (q (q (w 0x1b8637f86e0949b 0x293e33383110f6e 0x13b2528c1070666 0x113a529c4e90052) (w 0x115a52ac453004a 0x27bc1e98a578042 0x296e370831494b3 0x297652983db09d1)) (q (w 0x297e2278a5507b9 0x70a530c5cb0771 0x22ac3334a638226 0x29962be85629157) (w 0x164c2b982370c9d 0x29a618b860e94cf 0x29ae2c9821d0ae5 0x29b631282d10c1d))) (q (q (w 0xf62382c7050769 0x29be2b885730056 0x15e2538c3d50af1 0x191a450c5711142) (w 0x18843064a738b1e 0x29de310865894eb 0x18421b4c17106d1 0x141a53cc62505a2)) (q (w 0x5c428a4a7b8696 0x13c4094850894fb 0x1c241da4a7f89d2 0x1ece3d986668e13) (w 0x192a459c2711165 0x1d2439f4a818a06 0x1d260c785288e7f 0x158a525ca4b0ccd))))) (q (q (q (q (w 0x44c1884a838af6 0x1ce03981b4950b 0xd92266c0f10999 0x14bc32c4a4b9496) (w 0x16c402f8410950f 0x25143ab4a898b66 0x199c51185128eaf 0x288e2bd85f0928b)) (q (w 0x98a545c3c3087d 0x2a3e1b88a8d84ee 0x17ba548c3d109d1 0xcb41d84a938b1e) (w 0x263e4c788c6952b 0x224254bc66d10c1 0x47c4ac48918cd2 0x255e038895692b3))) (q (q (w 0x2352440c5431101 0x19ec00148d58cd2 0x19f633e80028cf7 0xa339c6730005) (w 0x19dc00146758cea 0x19de35582008007 0x802355c6ad0401 0x1ac410046ad8d5e)) (q (w 0x80635982008d5f 0xed2119c6bd0465 0x1c1c1da46b18e06 0xf9e38a83e6876b) (w 0x199a211c71b0845 0x1e0411946678f6e 0x1a5637f86948467 0x1c32359c7a50e95)))) (q (q (q (w 0x1e9435b46bd8f4a 0x1afe3d286be8d6f 0x1aaa339c7a70ce5 0x1e9c35846ab8f4e) (w 0x1bfe3cd87928d63 0x1ab233ac79b0ce9 0x1e6c38246ad8f36 0x1c163bc874c8e07)) (q (w 0x1aba001c7790005 0x1de41da46af8ef2 0x1aa63a386a8876b 0x19ea383c7470e21) (w 0x1d1c384467b8e8e 0x19f6379867c8e13 0x2592379c54714c5 0x13d4384470d80b6))) (q (q (w 0xfbc545471189ee 0xc6618c88dc8e2b 0xeb238dc01d0449 0x10cc2f947478702) (w 0x1d3634486f48e97 0x136a3bcc67b0da9 0x297a3c0c63b1226 0x594379479387f6)) (q (w 0x1e962e885988f37 0x18523d3c4bb1425 0x7123dbc60f097a 0x284e2228965927e) (w 0x113c531c0590829 0xa0c2ec4a8b88aa 0xef43804a998cba 0x12345484a9b878a)))))) (q (q (q (q (q (w 0x2a7e49c87ae953b 0x1d42550c0db0941 0x15c1334aa38cfa 0x2a9e3a683b0954b) (w 0x2aa61d888870c79 0x17cc2f782990af6 0xadc23b86109557 0x2abe07b81d8955b)) (q (w 0x1f422f89650881 0x259615b897a80fb 0xaca4bdc9cd0b41 0x17cc32f859104f6) (w 0x70a558c5d10bde 0x1c7a559c8bb0d0a 0x1e0238fc5fd12e2 0x1cfc3ad4781820e))) (q (q (w 0xfbc1e185630a22 0x2ad63a683ac8eb7 0x16400283dd08a9 0x297c55cc415156f) (w 0x2af625e865c9577 0x1e0255fc3910cb9 0xef451347818666 0x17f2561c3c51583)) (q (w 0x2a22562c54b0c2e 0x1d7c2c44ac78b8a 0x26fc39745898d56 0xf0c2a684d90b42) (w 0x14923afc48107de 0x2a6432c4ac98316 0x1492565c62b1533 0x18ac32c4acd82ba)))) (q (q (q (w 0x11dc1f4851e959f 0x2b4e23b84ec95a3 0x1a0e1d886830bc9 0x18c256ac3010cbd) (w 0x25c439d4ad78602 0x1e3e3c785108e77 0x6dc0d980cb01e5 0x2b6e01284f095b3)) (q (w 0x197a56ec57b0bdd 0x16c256bc65915ae 0x11642f74adf884e 0x28961f78a2495c3) (w 0xee2571c12309d9 0x197c572c5390a76 0x189c24684cc95cf 0x2bae33f877695d3))) (q (q (w 0x2b5c504c4c11411 0x13a406a84a495db 0x152c2ff4aef89de 0x2bce0e684ec95e3) (w 0xee257ac12909dd 0x15542d84af78ba2 0x18f4176861c95f3 0x189c246860c95f7)) (q (w 0x2bee57d863695fb 0xb4457fc6290c1d 0x17142e88a2885a3 0x107420c843e9603) (w 0x2c1621484129607 0x16c2583c27b0be1 0x2c2584c5c70802 0x10844594b0b8856))))) (q (q (q (q (w 0x22ce2be85df0bca 0x1682586c3bb09dd 0x1d8a587c4210832 0x10342924b118cfe) (w 0x92258ac18f1627 0xdbc32f4b178072 0x2b7656e85629633 0x155457c84271511)) (q (w 0x2c761eb84ee9637 0x2c7e31482d50c1d 0x372590c6f50761 0x3642514b2381ce) (w 0xf0c26c4b258a4a 0x2b4e07b8ad2964f 0x1492594c4770c01 0x104c2924b2b87d2))) (q (q (w 0x28a4251800901b2 0x56c06480f4965b 0x26bc1d64b2f82b2 0x14c41dc4b31912a) (w 0x4bc58e45318a6a 0x2cd601582229667 0x15c259bc5d10cb1 0x192a59ac573166a)) (q (w 0x2cd259cc32509e6 0x15cc533864f0636 0x121408584de8637 0x2cf62e385b09677) (w 0x2c7259fc4fd0771 0x140c1dc4b418262 0x2d1621683b89687 0x2c9428f4b478982)))) (q (q (q (w 0x17344b3865e964b 0x2d2e0bf85229693 0xc8a5a6c58f0635 0xd143244b4f856e) (w 0x100451c4b518c5a 0x2d4e1c5865c9473 0x172c58c4b558c5a 0x25c42fe4b579422)) (q (w 0xe5432f4b598f62 0x191a5aec5cd16b7 0xd243274b5f8c56 0x17c411e864e96c3) (w 0x5625b1c5c50b2a 0x12045934b658072 0x18523dac7b5164f 0x248c53b4b67893a))) (q (q (w 0x2dae141865c96d3 0x147a5b6c5bb0cb5 0x29da5b7c4330852 0x125c59f8b6f0a66) (w 0x189416a861096e3 0x2dd603680ae96e7 0x29da5bbc5d30cb5 0x248c5bcc3b90ba2)) (q (w 0x2a843074b7b8922 0x155418d4aa18c1a 0x2df612085968637 0x227a5bfc3d10ae1) (w 0xfec5924b818972 0x2e161fe83b89707 0x13ba5c3c27904c5 0x2802451c3d31146)))))))) (q (q (q (q (q (q (q (w 0x2e2e1dc8b898c56 0x187a5c6c09308ad 0x2e3e2fe860305d2 0x2e4626384bd113d) (w 0x2e0a565cacb0771 0x2b3c1dc4b83876e 0x14c42924acf9246 0x2e5602b84529727)) (q (w 0x14125cbc40b0b72 0x2e025ccc5c51412 0x248c4d84b818982 0x119c1dc8b911737) (w 0x2cf61fe8b3c973b 0x19fa074c0e901b9 0x15925cfc2a90556 0x71a108c5830422))) (q (q (w 0xfa42294ba18226 0x2e9601182229747 0x114a5d3c42713cd 0x102c2294ba980ee) (w 0x2eb6311860c9757 0x63624e818d0a51 0x17ba442c3fd1109 0x119c2c788f70852)) (q (w 0x2ec61fe844e975f 0xc6a5d9c49b09d9 0xff452f431b8b1e 0x171450483b8976b) (w 0x2ee611e85f4976f 0x2eee2f9827b0cb5 0xf4447b8a6308a9 0x2ef61db850494c7)))) (q (q (q (w 0x115a5dfc2f305b5 0x109c4fb4bc187d2 0x2f0e36982c893ef 0x115a5e2c2b70c05) (w 0x124c2914bc787aa 0x29c61108a709793 0x15da5a5c49d1695 0x12925e5c22107aa)) (q (w 0x3545484bcd8972 0x15da5e7c3d109de 0x3445194bd1846a 0x174456b4bd381b2) (w 0xd3c3274bd5876e 0xe041b34bd78b26 0x2f6e21783b897b3 0x2f762c983490c91))) (q (q (w 0x136a5efc3b70bb1 0x5dc0ec4be18902 0x2f9624084d897c7 0x28fe0818481147d) (w 0x192a479c8f306cd 0x10cc32d4be78c5a 0x2fae261864897d3 0x2fb632c8b470c8d)) (q (w 0xd9a5f7c1011229 0x10cc2f74bf18d0e 0x1d642b14bf38772 0xee425c8a288eb3) (w 0x2fde33d879697eb 0x174432c863f0bdd 0x2fee120859a97f3 0x22825fec1670a25))))) (q (q (q (q (w 0x3540054bff8aaa 0x13ba601c0271803 0x1afc12d4c0587a6 0xcf44144c078cee) (w 0x302e2aa85b89813 0x13bc606c4b9114d 0xa4a607c9ef07a6 0xa7c33b46c58d8a)) (q (w 0x5bc33d4c118536 0xcd41d64c1382d6 0x14e44ed4c1586fa 0x24ee236893a93b7) (w 0x305e14d829f0401 0x28b451782470c9d 0x130c25c860c945f 0x306e1bd86629833))) (q (q (w 0x2f0260ec5551831 0x12e42504bc180ee 0x308602283f8983f 0x308e29280d90a3d) (w 0x1052612c3930cb9 0x5f40d84c27884a 0x2d411f8a2c9853 0x3ac6144c2b8162)) (q (w 0xa942be8aa881d7 0x6cc06581b69553 0x2e4123801a8197 0x9ec13f865e8037) (w 0xb54312860e9853 0x30be13d85f2985b 0x30c60b285430389 0x1f82619c8f90771)))) (q (q (q (w 0x30d619689270a02 0x16c261bc5bb1411 0x208261cca1717b6 0x26b42fe4c3b8732) (w 0x30f604f8452935b 0x148461fc0d10015 0xf4c04b84509883 0x2b7644b8adc9887)) (q (w 0x31161e9809708a9 0x2a623c9230a45 0x1b8c624c12d0262 0x31363d085649897) (w 0x26a43718a591881 0x1542904a59918e 0x10242278457168e 0x29665a38a588a43))) (q (q (w 0x1932620c7890bf9 0x10bc5cb464d8c2e 0x1b8c1e9800b0772 0x2e5e4d589a90b62) (w 0x227c50b8b4709d1 0x15645cb8c38989f 0x26d424c84970916 0x231c4d486e31356)) (q (w 0x1c5e356871698a3 0x1d962d387650bc9 0x15e42bd820b1315 0x1e744ec4c538ae2) (w 0xc444f286d70aee 0x184415b80d30016 0x21941998c530ab6 0x13fc26184fd0fc2)))))) (q (q (q (q (q (w 0x13cc07b8c4f0cca 0x2a442908c4b1042 0x1b8c51988c707a2 0xfec1dc49d99352) (w 0xfec52c88f693cb 0x2a4429089d90772 0x26a437183d11466 0x296422749d9918e)) (q (w 0x1b8c274852109e2 0xc4a52cc9a9118e 0x1e8c3708c53842a 0x2174332857b0c7a) (w 0x21723d1c86509e6 0xccc07b89d918a6 0x312c4108b3f10ca 0x23ec3f084f10a42))) (q (q (w 0x231c4d48a5907f6 0x168262ac6e309d2 0x1b744df8c37986e 0x29641f4885f18aa) (w 0x231c627895109d2 0x276442e86e31352 0x16ec2f7886098ab 0x26fc3ce85a1134a)) (q (w 0x229462986dd0dae 0x21744a887a318aa 0x13cc627885f13b2 0x219419983e901ee) (w 0x14846258821167e 0xfec47d87e109e2 0x13a446389a914b2 0x8400547a38dc6)))) (q (q (q (w 0x185445380d3134b 0x155c29087a31832 0x1b8c62784e909e2 0x14864ec88c71352) (w 0x26a43d1c3fb1369 0x27646284a59918e 0x34c4a3800a9897 0x30643db87a709da)) (q (w 0x29641dc8c4b0aae 0x14841e989d9118e 0x231a52cc6e31352 0x27242d34c4b9246) (w 0x5fc3fc82550702 0x148c1f4883102ba 0x231c625851f137a 0x217452c895110be))) (q (q (w 0x14841e9800b13b2 0x26d24e4c9a90dc6 0x26a446389c90812 0x13b402d8c3e9393) (w 0x26ac5c085b90a52 0x14841e988c71392 0x29642ac89a90dc6 0x1e8c1dc452193b2)) (q (w 0x148646389a90a42 0x1e8e44889830bf9 0x11dc36389811359 0x231c290849710c6) (w 0xe6441849838dc6 0x85412a8821135b 0x21cc4c182950526 0x156461c885f12a2))))) (q (q (q (q (w 0x10bc03b84970aba 0x25c28e844f0772 0x229c24c80550016 0x1b8c27088c70916) (w 0xa4a4c1c9a90a42 0x1e1412589c9923a 0x15ec2ad85e50b6a 0x260c42e85770af2)) (q (w 0x8c04b842f10e6 0x15422c800b0772 0x1474453844f00ee 0x125c24c89a90cca) (w 0x1b8c27088c70916 0x26ac29249838a42 0x1b3c14a49ab918e 0x11a422c88730cca))) (q (q (w 0x82c59f83fb089e 0x15c42bc88a10af6 0x122c4d488a700ee 0x148437184e1118e) (w 0x1ad44d446cf8bb6 0x11d235ac983118e 0x231c2ed89a911f2 0x253461d49d99306)) (q (w 0x2cfc12a88651062 0x113c1f483fb0ece 0x217c27089a913b2 0x156c367885d12a2) (w 0x1b8c4638521092e 0x276643989831356 0x1c2c33f833f1551 0x7843d186190c36)))) (q (q (q (w 0x2cfc12787e110ca 0xfa41fd876711f6 0x11642308463089e 0x25c3e4887313b2) (w 0x26a433286b50016 0x13cc431849908ee 0x21744a8885f09c2 0x125c406855b0d9e)) (q (w 0x26ac37188c70a42 0x26a445380771306 0x1b8c27088c70916 0x122c4f241e18a42) (w 0x148437189a9118e 0x118646b844e867f 0x13840f08861067e 0x1b8c290848b1352))) (q (q (w 0x15447c41e1918e 0x13bc22b80210016 0x1b8c46385210932 0xd9a231c9a903c2) (w 0x1e4434386b584aa 0x197c30b837b0bfa 0x125c43184770cb2 0x20c437188c70a42)) (q (w 0x2544292815d031e 0x15640058b9710be 0x118c1e883d310ba 0x125c24c89a9085e) (w 0x1b8c290848b0772 0x23140054463918e 0x26a423188a308a6 0x1b8c46385210932))))))) (q (q (q (q (q (q (w 0x231c491833f03c2 0xcfe212847083c3 0x25e2231c8e1075d 0xcb450d45219246) (w 0x1b8e48683b08d9f 0x2a3b3cbcd09dd 0x12ec5a247a381a6 0xb6a439c5290a4a)) (q (w 0x185430688c585ee 0x24366138454918f 0x13c24a8c8e508a9 0x125c30a498387b6) (w 0xadc16189a990c6 0x183417b86149357 0x9b44be49d9892e 0x276416d86149437))) (q (q (w 0x199436749d9892e 0x25e40cb81e08d9f 0x27c650f89f094b3 0x88a371c32d0dc5) (w 0x88e2b885790476 0x23642cc842908a5 0xb0c5518552943f 0x954129800f0182)) (q (w 0xa54189830f0ad2 0x223c36b88750522 0x85433283b10dea 0xa4437383669547) (w 0x15ec2fa88608dcf 0x2e5e12a885e9553 0x309e1c081e9075d 0x1f8428080e702a9)))) (q (q (q (w 0x20841928927065a 0x1f8424d8b229873 0xadc16181eb10c6 0x1fe461c830f12de) (w 0x223c47886f5184e 0x208433282950d92 0x4ac1cd8831073a 0xa8c0ea80771182)) (q (w 0x7844bc80990f92 0x21844b1878c8d93 0x2ec4233860308b2 0x218c2ad83b90586) (w 0x152c23b849b0af6 0x88c51985770972 0x85442e83d1179e 0x1f2415186c90416))) (q (q (w 0x20844bc86650132 0x1c1cd8831073a 0x1b2646081e10256 0x21824b1cc351041) (w 0x23ec2b38a1f10fa 0x1f8443a89590a02 0x2a8c1d581e70dea 0xe0410a80070cca)) (q (w 0xa1403a496f8776 0x17cc22980b50852 0xa8c43087c908d6 0x258c4b78299054a) (w 0x21743fc84f109da 0x7645e9817701b2 0x25e4004812b0d92 0x20c41ce88211182))))) (q (q (q (q (w 0x2a364c1e10736 0x11ac622896f946a 0xa8c43087c9186b 0xf4c0054c39854a) (w 0x13ba61dc455146a 0x30fe1e989ef0972 0x312e57184bf02a9 0xc9419689630fc2)) (q (w 0xeec3fc81e91546 0x30fc0058a0d02f2 0x30d43e484670772 0xe6c418839d1042) (w 0x7840ec8c3b1872 0x23044bc86c9131e 0x7a423487c8986b 0xc9425e8aa30772))) (q (q (w 0x15ec270864f1402 0x11641dd875310fa 0x313e2ae8861042a 0x140455181e70fc1) (w 0x21f462784ed12c6 0x5e41dd87f90ea6 0x30e41cd8831141a 0x263c0ec8c3b08b2)) (q (w 0x157446089790d92 0x7841ce8821042a 0x21723a9cc3510c2 0x2c506875307a2) (w 0x23044bc81e1181e 0x222a3a9c6c9131e 0x11a443087c903d6 0xee41ff845311b2)))) (q (q (q (w 0x21845c4887c9117 0xa8c0f58aa2941b 0x14c6154c35865a 0x30d43e4846b08a6) (w 0x1bd42b3888b141a 0xc4c36e86d7112e 0xf44272885d042a 0xe6c41889790776)) (q (w 0x4bc00580f7131e 0x48c3f0832d0d92 0xe7441088c10ea6 0x11ac3e4488b83c2) (w 0xa941518861141b 0x21840f58a0c986b 0x1df437e85e50762 0x15ec2d3876f139a))) (q (q (w 0x217411185770a96 0x30d44fa820b042a 0xfa4205885f04aa 0x222c22a845708b2) (w 0x48c00587e1065a 0x263c3a980f7025e 0xe6c41088310d92 0x19944bc88c1073a)) (q (w 0xfa43b246c983c2 0x264235845710c2 0x1d4e22c81e10cca 0x25ac1498bc10b4d) (w 0x7ac1d886f5111e 0x152c2bd87530f92 0x30d433285790aee 0x4e406888728ecb)))))) (q (q (q (q (q (w 0x1df61ea83d1088e 0x101c43981d108ad 0x7843be876510be 0x2f1a0e8c13f0d92) (w 0x6240c3800b013a 0x1df60f0840710e6 0xf54225819703b1 0x217c0f081d10eca)) (q (w 0x21ca0e8c6c90efa 0x7841ea8447032e 0x46c005444b8d92 0x102422481d90242) (w 0x1d9636481e110e6 0x1fe41c088e1184d 0x5740c5817b1062 0x742445c1e10cca))) (q (q (w 0x222c3b287e1065a 0x152c2bd87530f92 0x217c22585790aee 0xc1c10a885d0efa) (w 0x74661a820b0d92 0x20c2225c39d03c1 0x217c12a87538736 0x1b240f081d10efa)) (q (w 0x112c410821510ba 0x222e24983b883a3 0x16d429285290866 0x92c12a885f080e) (w 0xdec49181b091c3 0x33c43182c306c6 0x169a4c7c6c9093a 0x217c2bc89f58a96)))) (q (q (q (w 0x14a41f48407089a 0x1bd461387f9131e 0x1b1c44788f5139a 0xe6c41888e10526) (w 0x2743e489010546 0x78433280770132 0x2174105843b0d92 0x11362258821042a)) (q (w 0x102400580d5188d 0x76422a845307aa 0x217436481e1089a 0x7442258821042a) (w 0x238604e896c889b 0x21740e8844d032e 0x208436481e1042a 0xa9455441d18896))) (q (q (w 0x225c14885670532 0x9541b386eb11fa 0x115420383bb10be 0xe040ae81d114aa) (w 0x62c418817b0ff2 0x65c04e896d10ba 0x2172226c1e10d92 0x155419583bb1546)) (q (w 0x101c2dc820108ae 0xb0c42f867b10c6 0x93412982c10572 0xa441b2824b04aa) (w 0xebc37a888f0dca 0x2534432498f8cca 0x2e442a5885d1402 0x101c2dc877d1702))))) (q (q (q (q (w 0x1164125825510be 0x11a41dc86e710c2 0x263c0f487c908d6 0x2741c0844d186a) (w 0x65c41887f9001a 0x7840ae818b02f6 0x74422588210d92 0xcb43b287e08317)) (q (w 0x11360c5844b1042 0xa541898077155d 0x3ca373c88f0dae 0xc0c0ec800b0242) (w 0x102422480cf097e 0x148c29281b10cba 0xdec1c087f90a6e 0x113437386f50756))) (q (q (w 0x1b240f08665186a 0x62c0e8844b1042 0x6c425f83b8889b 0x1fe447c85370a46) (w 0x19941d5837b0702 0x2a3b2c18b0d92 0x48408d877d8812 0x1b240f081d908a6)) (q (w 0xfec29a8524929b 0x1fe407381551686 0x75c3e48901184e 0x1f844a68099013a) (w 0x1d941928927065a 0x10ec36481e10cca 0x11340c5844b1042 0x1dc4a687e08ecb)))) (q (q (q (w 0x223c3738295065a 0x20840f087650dea 0x11340c581d10896 0x11544a68a2c83a3) (w 0x17d404c80b7048e 0xa9415188610f92 0x78422681d10532 0x7841cd88310316)) (q (w 0x7464f884ec8317 0x244005844b8932 0x7840eb8903012a 0x11dc2a589b2889b) (w 0x277c29485b910c6 0x239c27847659206 0x16420080a1004a 0x92c12a885f0eca))) (q (q (w 0x1bd444787870526 0x199419681eb0762 0x20c41ce88211206 0x7840eb80770736) (w 0x239e22687c90546 0x8542a5857910b9 0x7843c386e70c06 0xdec29089ba8dcf)) (q (w 0x1bd43ce83ab0c76 0x218c43282c30dce 0x125c27989630a02 0x9427884ef08ee) (w 0x208448186650046 0x75c1cd8831073a 0x11343e482a303c2 0x1b240c588e70fc2))))))))) (q (q (q (q (q (q (q (q (w 0x1b9e29b87f88c77 0xe6c4188665184e 0x2e5a473c2a303c2 0x223c3c382930eca) (w 0x15c29288e70dea 0xa8c31d80a100b2 0x1b2403b844d0f92 0x20c40c5839d1042)) (q (w 0x27ca226c1e10736 0x16c43b2824b0b8a 0x21742a6885f081a 0x2604301854b0446) (w 0x218c16183110db2 0x20c423b849709ce 0x4ac00580f70736 0x48c3f0832d025e))) (q (q (w 0x7841ce88211206 0x18ec29085228c77 0x62c364844d03b2 0x94c33d444d83c2) (w 0x1a1c1d58367182e 0x1d7416082b90dfa 0x85433285691332 0x26ac49883648c77)) (q (w 0x217410a863b0a96 0x13b41dd83d712c6 0x34410890309e2 0x21741eb85788c77) (w 0x192a36cc20b042a 0xc3c192892712c6 0x18042a586170db2 0x1ba447889710c06)))) (q (q (q (w 0x125c43182c306ca 0x1fe41c0863b08ee 0x5740bd8a5903a6 0xe6c4108831089a) (w 0x240c36481e1073a 0x2e1c2d8418b8316 0xa8c367444d8b72 0x1b261e885788c77)) (q (w 0x88a367c87308a5 0x101c2dc46e987a2 0x1e1e23b86028ecb 0x239e10b820f12f9) (w 0x24c60c581cb03c1 0x197432d84330a79 0x26662a685fc929b 0x2c20489fb08a5))) (q (q (w 0x26ae0e88499181e 0x1b8a35fc6bf0ced 0xe7441049b3854a 0x18024f8c1e11377) (w 0x247414849f39302 0x28b60e6818a93f7 0xb0c1874a5983c2 0x160401782329547)) (q (w 0xae43468677011e 0x20c4339866f049a 0xa4414a830f0086 0x1bd437c888f0dae) (w 0x26cc1d880fb020a 0x76c0dc8665065a 0x8541cd843b0316 0xc4a017c1e1054a))))) (q (q (q (q (w 0x804348832b022e 0xb0415c86730cf6 0xd94126825300f2 0x1b5c3728291052a) (w 0x309c0b386f5111e 0x199441887f90702 0x1f2442981e10372 0xbc3f081ef03e6)) (q (w 0x62c10a82a51356 0x29641cd89f1099e 0x2a52017c1e11262 0x23945194079854a) (w 0xf444f0845514b2 0x28ca017c02f10ba 0x23e1e889e112a2 0x41625c84e1114d))) (q (q (w 0xcb412a82991139 0x10a43f0885f0be6 0x287c229850107fa 0x76c33283b911b2) (w 0x303c01788610316 0x217410a839b1062 0x13c41ce8821011e 0x218a119c1e1020a)) (q (w 0xadc161854b0c26 0x1b5c43a830f0ad2 0x1dfc1d64613842a 0x130c4c886130dea) (w 0x8cc26084ff09fa 0x199408284f10776 0xe74410818b03b6 0x23c42e839b1062)))) (q (q (q (w 0x7cc3f0423383c2 0xeb4151832d0f92 0x62c0ed8665075e 0xb0c431461383c2) (w 0x15ec3238925061e 0x1bd436b88750ace 0x12f425d877f0c26 0x7841cd8831091a)) (q (w 0x15ec43d4613842a 0x17cc2f782550532 0x114c1fe842910be 0xeec30983b911b2) (w 0x85411984ed09de 0x303c418808f10ba 0x7841ce88210736 0x784516802f10c2))) (q (q (w 0x1bd436b830e805f 0x25e429085248467 0x784017818b0396 0xd8c4d786008a43) (w 0xa4436388f51302 0x156c42f86d904aa 0xee420184010016 0xb0c28c848b08ee)) (q (w 0x125c431839b1062 0x25e40c581cb03a2 0x184e0f0839d1042 0xc3c346c28906c5) (w 0xeb437a86d70dca 0x1f843fc832d0702 0xa8c3e481f303e2 0x199441882c30c26)))))) (q (q (q (q (q (w 0xe74410839b03b6 0x72c0e8849710c6 0x14844bc81e10316 0xbcc4dc4521805e) (w 0x112e0c3844a8c27 0xbc4bc81e10a42 0xf6a017c1e1145a 0x2c32290c4f1004a)) (q (w 0x73c01746c789e6 0x15e2017c18b03c2 0x13b236cc023004a 0x2e4a3bfc48f0982) (w 0x2409c487582f6 0x2684367487b800a 0x227601788c11206 0x31415c85bf12f9))) (q (q (w 0x1e44dd48d98082 0x62c0ed81e10cca 0x25ac4e885a491cb 0x217c12a88e50dea) (w 0x21d43f083e9080e 0xe043fc81ef0a6e 0x2304481818b03c2 0x263a472c37b005e)) (q (w 0x22740ae8197001a 0xa5412a807710be 0x230448181e10522 0xebc37a888f005e) (w 0x23940c581db054a 0x23642d249318cca 0x25ac149836306ce 0x83412a888f0dca)))) (q (q (q (w 0xfa442f86f50426 0x1b3c44e83af1262 0x199441081cf0396 0x240c0c581db03c2) (w 0x2394152802f1182 0x128a46cc1e1073a 0x23643a948e58976 0x2366430875383c2)) (q (w 0x17c2498c21510b9 0x16ec14c88511092 0x16941d783ad0a9a 0x1b944df86f50b4e) (w 0xb0c0ed83630dd6 0x174c06780729093 0x1974291865f139e 0xe043fa81f10a6e))) (q (q (w 0x2126427884906f6 0x18a42e980f300e5 0x148c32f8b4b097a 0x7bc0f885370cba) (w 0x1ce1bd83810fea 0xeb415187c50ddd 0x62c0ed8665075e 0xbc0f0839d103a)) (q (w 0x152c50a83b88ddf 0x1bbc37a896b0b4e 0x227442582551092 0x1b3c1f483fb0812) (w 0x20c41ce881d039e 0x236448181cb0736 0x62c01788c10ea6 0x2124039866503c2))))) (q (q (q (q (w 0xfec204884b04aa 0x2074367889d07d2 0x240c46c87530cca 0xe6c41881cf073a) (w 0x23040f0818b0396 0x12446234073805e 0x1b3c1fd86ef8772 0x7840c581cb039e)) (q (w 0x1d4e01789031182 0x16ec14c8c350be5 0x26fc37a85a5075e 0x19941b186eb0dca) (w 0x236436783e903b6 0x227442f82551206 0x23040c581cb039e 0x20c43a988630586))) (q (q (w 0xe74410802f0736 0x2af4623402f83c2 0x41c31d41cf8a5e 0x7bc0f887e10f92) (w 0xb0c01783810ff2 0x1cc410875310c6 0x7841ce839b1062 0x15ca017c18b03b6)) (q (w 0x109c22940738b1e 0x78654186468317 0x17fa31dc54d10ad 0xdc416d46658a9a) (w 0x196c21382f30b6e 0x196a1b8c5cb0cb2 0xbc410485cd071e 0x16de3258a1911ba)))) (q (q (q (w 0xdc42db8c190771 0x1884307860d01b6 0x16cc21485b886e3 0x1fc04687bc8b6f) (w 0x201c03d87c28dd7 0x2344ae46eb8dd6 0x1f0e49888208ea7 0x1fca3e2c11309b5)) (q (w 0x1fd6415880702c6 0x2332424c1630ff1 0x199a425c1db0172 0x19ec361485193a6) (w 0x146c25d84a4913b 0x23662aa85789183 0x1282481c5550ae5 0x275c31849518976))) (q (q (w 0x25e65b5865892d7 0x17c24c7c5cd0b65 0xfbc21f49a18b8a 0x26ce24d89829357) (w 0x208a4dcc6210cb5 0x10cc2ec49d18a9a 0x4ca2ecc65b0cba 0x2d124e9c4ed14a6)) (q (w 0x60c29249d7898e 0xedc23849f1881a 0x287e11e85f0942b 0x28b617e82f10c1d) (w 0xa9452cc57d0bc1 0xabc1588208952b 0x2abe35e86769553 0x2af62e28ad51361))))))) (q (q (q (q (q (q (w 0x275e32d89d70cbd 0x30ba56ac58f0be1 0x1740c84b0d8ba6 0x18b41c5865a968b) (w 0x2e1e11e85f696d7 0x196a5c8c5951771 0x18b432c4bb98b8a 0x30e61f78514978f)) (q (w 0x158a3abc7570ac5 0x1c1ed4c3b9882 0x307a620c4a515de 0x29a41b84c4f967e) (w 0x14cc32c4a698aaa 0x1914122859a98a3 0x315612a85a298a7 0x315e101859b1669))) (q (q (w 0x128262cc27b0411 0x1e0262dc3d9000e 0x1740cd478189f2 0x317e203845298bb) (w 0x318657283950cc5 0x22662a688990f65 0x318e43284f90fc1 0xbdc30480db05c1)) (q (w 0x158c3c486028c13 0x319663188468f13 0x319e23b873f17f9 0x2312634c62d0411) (w 0x13b430680d3063e 0x23163db8c19091a 0x3092466c8cd1019 0x172c32f4c6b8c52)))) (q (q (q (w 0x31be029807498db 0x562638c42f0cbd 0x3bc0ad4c7381ee 0x31de046881a98eb) (w 0x27b2317c62f0771 0x2d1c4eb865d085e 0x31e61db850693db 0x2a1a460c0d91181)) (q (w 0x150c53e4a878c4e 0x3ae1c480ea94fb 0x2f823e2c5470f89 0x15043d44be18a7e) (w 0x2ba627f8ae88f53 0x230a38ac5410e29 0x150459348c38a86 0x2cee2a38b3a964f))) (q (q (w 0x2a522a3c5471741 0x15043da4a958cd2 0x226e334889a8f6b 0x1f239ec5410e79) (w 0x150c51f407d8a92 0x1d6e2a2875a947f 0x4ea555c66b1555 0x2ba209bc137000e)) (q (w 0x14fc5f2413b8a72 0x1e633680788a7f 0x1d7a512c5411449 0x14cc5ab475f8a8a) (w 0x22ce33488b295d3 0x64256dc02115b5 0x15920c8c005000e 0x101c3674b578a9a))))) (q (q (q (q (w 0x2f9621284109743 0x192263dc3db09dd 0x166c2b94c7d8c42 0x16c402f826298ff) (w 0x2c442c54c818b66 0x321618086489907 0x321e3e4845f1079 0x3226433857d10dd)) (q (w 0x2632645c3d90af1 0x169a646c0050816 0x12f42764c8f87de 0x64e06881929923) (w 0x1d2649c0d10265 0x25ac5bb4075886e 0x1abc3784c958ba6 0x325e24b860c8de3))) (q (q (w 0x149264cc49714a5 0x10343a44c9b830a 0x32764b5865a8e93 0x176464e8bdf0c61) (w 0x327e1eb857697bf 0x328631584c10c95 0x262a651c3e90a51 0x262e19984f9020e)) (q (w 0x822652c2c30621 0x1112653c3450692 0x247a654c8bb0e46 0xd44325491f842a) (w 0x20fc10a881a9957 0x32be4eb85f2995b 0x32841dc4cb18ba2 0x32d60b187f69967)))) (q (q (q (w 0x2cd265bc1c51186 0x2d0c3284cb98b1e 0x272e12a89ca9977 0x32f641e83ef10a5) (w 0x82265ac1711969 0x19045bb4cbf8ba6 0x44c08087dc9983 0x27f610a89fc8fbb)) (q (w 0x330e40c82551049 0x33160b381710fd9 0x20b2663c1650fe1 0x20b63ec88050206) (w 0x1f743eb81031039 0x85408087e28207 0xa4c45e88c28fbb 0xa4436d8aa2903b))) (q (q (w 0x217c42e8255042a 0x1b6e43188211062 0x1b3614986cd0881 0x199a40ec07b1039) (w 0x85443549fb93f6 0x11ac2fa4cc99052 0x74624b81d09997 0x1112509c5491425)) (q (w 0xc4a666c3c3011a 0x10c50d4ccf8226 0x2592668c2950522 0x18e446885650c2e) (w 0x1e7e3cf88f10f42 0xeba12fc25f131d 0xb0418a4965854a 0x8ac1768200931f)))))) (q (q (q (q (q (w 0x334e093800a85db 0xd140994cd5823e 0x335e0048005069a 0x20f266cc62d1281) (w 0x1ec37d4cdb811a 0x8544334cdd8546 0x337e14a88c9104a 0xad2670c23d0569)) (q (w 0x338e05a80b1047e 0x822553c32f154d 0x34c2764ce5869e 0x33a61e1844299cf) (w 0x2d2675c8f30a29 0x6ca676c28504fe 0x1ec0e24cef8a56 0x95440e4cf182e2))) (q (q (w 0x33ce0178688903b 0x10c12d4cf58dea 0x86267bc291052a 0x33e614882930022) (w 0xca619883290cfd 0x1ade33b86b719f1 0x33e61c7838b0411 0x26f267dc07708a9)) (q (w 0x25c4b64cfd893a 0x2e8e03b8ba299ff 0x308a680c9bf0b45 0x1b646454d03880e) (w 0x341e2038a549a0b 0x3426049840908a5 0x1922685c16d0cdd 0x2fc43334d0d8b1e)))) (q (q (q (w 0x343e1fe85b497e3 0x10042da4d118b8e 0x43c3374d138b8e 0x345e2c889a09a2b) (w 0x4f268cc5d315cd 0x12bc30f4d1b81ce 0x34763a8854e895f 0x23d468fc02f0f5d)) (q (w 0x185c5944d2186ca 0x199e01786669653 0xeb2691c6171361 0x188432e4cf599ea) (w 0x349e37289c49a4b 0x15942b483e10b19 0x17cc21983b89a53 0xcc4106830e9a57))) (q (q (w 0xa5c0e083148663 0x342e0b48d0a9a5b 0x42468a4d2f8cee 0x214612a88509a2b) (w 0x180a698c62b11ad 0x153c257c5ff095e 0x19dc33f86b30f32 0x34d62aa83709a67)) (q (w 0x17fa69bc5bf18a9 0x1d3c100854f0c36 0x34ee491865c9a73 0x34f604380810cf5) (w 0xb6a69fc24d0521 0x189c32e4d4181b6 0x17841f1858a9a87 0x162e13782730bc6))))) (q (q (q (q (w 0xee26a2c5c50be5 0x40c4044d478c4e 0x34ae2608d2a9a93 0xa4a6a5cd3d0401) (w 0x155464548bd917a 0x267c02d86ce9a9b 0x9fc2da4d4f8b72 0x17541dc4d5184ea)) (q (w 0x11b41dc45d58be6 0xd8a2eac5d51aa7 0xbe432d4d5584aa 0x15343014d5785fa) (w 0x356e5848ace9ab3 0x2a60dc52b1835 0x2df463e4d5d823a 0x357e5728d2496fb))) (q (q (w 0x3dc14a820b0645 0xb462aa82d09ac3 0x351a6b1c02f0f55 0x12cc30e4d478b96) (w 0x170a30ec6390c7a 0x106c2e14aeb95d6 0x359e1f484509acb 0x35a61638799095d)) (q (w 0x169a2ecc62d0bb1 0x35ae2a687af139a 0x230a6b6c7631a51 0x34f460b4d6f811a) (w 0x2d9e16b8b669ae3 0x16924e3c3ef138d 0xcbc3f74d739746 0x1de63bc82cc8fdf)))) (q (q (q (w 0x1de26bac5911995 0x1bc41c34779818a 0x1bc603d88ec870f 0x265a2e7c5cf0b69) (w 0xc9c33b48ed8786 0xa0c13d8ad49aef 0x1bc615186f09af3 0x141a6bdc0871825)) (q (w 0x35fe3258d7d8982 0x11ac2ca82b10be9 0x31de63b88029b03 0x1f5e4c88c090fad) (w 0x133c08181070fa9 0x360e04681c69813 0x192a3d5c2a50f55 0x361e3168d85869a))) (q (q (w 0x343a6c4c6211541 0x2e142d84d0f8b96 0x22ae45585e4970b 0xfe2530ca611709) (w 0x85448d4b858832 0x362e38783cc9237 0x36363e8832f0f7d 0x363e1d783ad0546)) (q (w 0x16b602f85ad1609 0x193a582c66f0ee1 0xd7c1494d919152 0x200c1978ab49b27) (w 0x163c3274ab5902e 0x242e4858cce9b2b 0x6ca6cbc3df0799 0xdec1434d9980da)))))))) (q (q (q (q (q (q (q (w 0x366e03781ae850f 0x31726ccc3951b31 0x54262ec4390196 0xa8c40e4d9d81de) (w 0x3bc1c981b09b3f 0x264e4c9886e9b43 0x2d922fac5910be9 0x1a4408c4b65868e)) (q (w 0x1a461c087ba8233 0x368e2e683951371 0x2a9a6d2c0ef02a9 0x35d26d3c66b054a) (w 0x1940584d758562 0x1eae33687aa9b53 0x292a62ecc5d0365 0x18943254dab8586))) (q (q (w 0x17144eb4dad869a 0x20026d8cd451b5f 0xcbc42247ef8fde 0x164c3244db39036) (w 0xe4c1044db5869e 0x5526dcc3951b6f 0x197a6ddc50301e2 0x12043014dbd8a6e)) (q (w 0x1dc05a4dbf8586 0x8e438d4dc18532 0x183c06d88dc8e37 0x5d433d4dc38c1a) (w 0x371e1a981589b8b 0x8226e2c1731b89 0x11dc2934dc9871e 0x372e23d87008a4f)))) (q (q (q (w 0x145a1b4c25506d1 0x8226e6c16f07ea 0x37461208dcf84ea 0x1f26e9c21516ad) (w 0x1f3203ec3ef02ca 0x33c641a881119e2 0x375641b825510d9 0x215a6ebc1dd0ff1)) (q (w 0x35fc32e4cf199e2 0x376e1e188689bb3 0x20ca6eec34517cd 0x101c2264ddf8aee) (w 0x378e60c8aa09bc3 0x37964958c190a0d 0x379e3a987f51565 0x320251fc07b147d))) (q (q (w 0x267c6464de98b8a 0x37b621380609bd7 0x298c47b84290be5 0x1f1c0b887c09bdf) (w 0x37c60e381c300f6 0x2282284c3b70a11 0x102c5c64df387a2 0x37de1e884ee9beb)) (q (w 0x25d26fcc2610b71 0x37ee2be89758d12 0x18c26fec3d1114d 0x29fa4dbc9b71922) (w 0xa741004c918776 0x89601582249bff 0x1fda455c57d1155 0xa4a3b5c76b1102))))) (q (q (q (q (w 0x6240e848db91b6 0x380e01e80ae9c03 0x1d201ec2470079 0xc1c6044075850a) (w 0x30262a28ce8850b 0x37324d5c5411355 0x151466645438a86 0x22e633688b88a8b)) (q (w 0x325252cc66914b1 0x7943784c95840e 0x33360f28cdc8de3 0x162a03ec1dd00f9) (w 0x15243a941dd83fe 0x15262a08ca883ff 0x2a9a2a0c5411871 0xabc2ea458b8cd6))) (q (q (w 0x1d4e1ca8d188bab 0x1d9e56d80250ecd 0x822553ca5910b1 0x59c3fe4c3984f2) (w 0x17de2bd85f69953 0x28fe3f08a3f0f91 0x33763fd816710a9 0x20325e1c0031785)) (q (w 0xf2a674c7c91bae 0x2ab45fe4d198e26 0x1b96372873706ca 0x30c239bc4970a3d) (w 0x20bc3f887c100f6 0x1ae40008218955b 0x216a000c6ab0da2 0x204235cc855154e)))) (q (q (q (w 0x2db452c48cb9196 0x2db60b38540954f 0x24ba556caad1009 0x1940fb492f825a) (w 0xa426e6c0b70166 0x24c6464dd7854a 0x2eae0498baa9c0b 0x381e07381f502a1)) (q (w 0x2b946cc8db70361 0x1842704c0e70072 0x14dc2914e0b891a 0xb2e1be82ca9c1b) (w 0x31ea3a6c74d06ad 0x2e52707c4a50972 0x12046ac4b9580be 0x383e70789829ab3))) (q (q (w 0x3252708c7a50771 0x384e6f489a704ee 0x2a2c22784290b31 0x1a2437a8b309c2b) (w 0x269c13b8de88d13 0x17402a898c9663 0x35c06c86149c2f 0x112622484109c33)) (q (w 0x372a70dc46b08a9 0x11ac6844dcb890a 0x387615e88e69a13 0x387e2038873142d) (w 0x267422683d50ab1 0x27ba710c005080e 0x388e0038c3f094a 0xc8a3b3c0070ecd)))))) (q (q (q (q (q (w 0x1b24305857718a6 0x382e3138e0a9c4b 0x389e16b849b0c29 0x147a348c6910f81) (w 0x12fc0a94e298806 0x2f260c38bc89c57 0x23fa348c6910759 0x2a47fc8b9054a)) (q (w 0x38a45144bcf979e 0x27264e487909c53 0x2342142c2851a91 0x12445144d498576) (w 0x26c0ec4e2d876e 0x2ece0958bb29c5f 0x2c4a718c0050829 0x163c5374b138312))) (q (q (w 0x56417d80f49c67 0x79c3f84e3582a6 0x8427747d98fb2 0x5c42894e37804a) (w 0x3043684e39805e 0x1f4e0f187d28da3 0x7ae3f081eb0f91 0xa5a71dc7390a81)) (q (w 0x1b2e01782150d96 0x16623a5c42d0e95 0x1d2a71ec42d0866 0x2d8271fc4271aa2) (w 0x2440054b618b2a 0xc6606983189c83 0x13a4323856b0c19 0x1f4e0ef87d29c87)))) (q (q (q (w 0x1fe2722c2630b69 0x2db43fc4e478702 0x1ebc49c885f16db 0x33aa724c941005e) (w 0x32f412a81670702 0x392e017885f0ff2 0x39264298e491079 0x3922726c1670ff1)) (q (w 0x2032724cae50a56 0x24e442f87f90f52 0x20f44a0802f0f5e 0x1fe40ef880c9c9f) (w 0x393e72788529ca3 0x394e017890f0385 0x3956073811f02a5 0x15542198afd0a79))) (q (q (w 0x2a7c5fe4b1b9636 0x11dc54fc02f0ff2 0x392458d852b14ba 0x39264a0885315ca) (w 0x214a72bc2a50755 0x39662958e4b9c96 0x18845344e5b95ca 0xbe44b3839694d3)) (q (w 0x18841ac894d13ee 0x1a0a72ec4bb1256 0x397e430866d190e 0x29a452e8ae51cb9) (w 0x29a6724892b1cb6 0x31d616d88dd18e9 0x38f2724c9d70b31 0x14f472c8e3d9636))))) (q (q (q (q (w 0x27d272dca690982 0x11dc30b860d04aa 0x1ebc5128895139a 0xbc42f8cbd107a) (w 0x219447d87e1067a 0x14ec53484f30a56 0x2edc4298e5b1282 0x27d65348e5b0a76)) (q (w 0x24e442f8b6d1079 0x2134017852b0f5e 0x28f452547af93ea 0x59c1c084771136) (w 0x1fe44308a9f10ba 0x2c6c017884d10ca 0x27d4279852b0f5e 0x1ebe572885314d2))) (q (q (w 0x33aa4fac7d70761 0x1fe465e816704aa 0x1b9251ec02f10be 0x14ac51e4a4b82ce) (w 0x1884260894d06f6 0x2b944298a690f5e 0x184463386ec947b 0x82412582f306ce)) (q (w 0x238c2ca85b512ce 0xbc0b3837b0c42 0xefc2bf83e68ddb 0x2e7c0a1870b08ba) (w 0x218454b83af075a 0x68407080e30dda 0x79c37286f50d2e 0x1f843fc885d02ce)))) (q (q (q (w 0x140431084f3107a 0x292a070c02f06f6 0x38442940e3805e 0x105c2168433084e) (w 0x14ac58d853d129a 0x29a43d786210982 0x1fb20a1cae5147a 0x6863e987d503ce)) (q (w 0xf9e3e582150f7d 0x71234bcce713a5 0x397a372c02f1c76 0x99c1bc46ed92c6) (w 0x1f4e11b85768f5f 0x1e7a51ec54b0899 0x130452e479f865e 0x1f744074a4b8976))) (q (q (w 0x8544134a69842a 0x28646554a9f90d2 0x2db625d84c716e6 0x18525cfc1431061) (w 0x243c6c14c67856e 0xe6c5cf490f805e 0x339e2958e4f1957 0x1e7a675c39b1ca1)) (q (w 0x217443e86f7042a 0x2184432832f1172 0x14f471e88211282 0x33ac6738b1b1496) (w 0x369c4304ce7973e 0x339a675c02f10ca 0xbc4a24ce795ca 0x38ee2e28e48928b))))))) (q (q (q (q (q (q (w 0x20325bec23d16f9 0x217c43087c900fa 0x2db203ec8530ff2 0x2e1c63e4b6d8982) (w 0x1f25c3c2090b2a 0x3384121883d0172 0x1f60fb859318fa 0x1f42ab836b1265)) (q (w 0x10d46558b8719f2 0x195c1c5838f085a 0x2e7c5b6894d0a7a 0x253203ecce70c42) (w 0x2e7c5258b6d9b92 0x2db25c3cce70c42 0xd345c38e430976 0x1f4280892b1432))) (q (q (w 0x1f66738621173e 0x1bb64ee81eb0dd9 0x85454b81eb126d 0x24de4ee882110ba) (w 0x1bb25b6c5950bdd 0x24da00dc57b0036 0x31f412180b90dd6 0x7dc5b68b7d0036)) (q (w 0x82450c85011956 0xe2c1c7842d086a 0x253429e837b0cae 0x2c6c3108b9f1496) (w 0xe645728ce700fa 0xbc0e1401b973e 0x70e01781c680fb 0x7120e3c02f09b1)))) (q (q (q (w 0xbc0e441c5805e 0x10d601785148393 0x144226cc02f0a25 0xbc26e4511805e) (w 0x137e01784de89bb 0x145a26dc02f09b5 0xbc2204513805e 0x110e01784428883)) (q (w 0x111221fc02f087d 0xbc4ae4445805e 0x145e01789548a2b 0x2452376c02f0df5) (w 0xbc52746fb805e 0x24de0178a50922b 0x1ec244ac02f1129 0xbc45d47b1805e))) (q (q (w 0x1ece01787b29177 0x1e023c7c02f0f1d 0xbc5264781805e 0x25760178ab292ab) (w 0x2ff2525c02f1605 0xbc44c4a4d805e 0x293e0178b589133 0x1b3244dc02f1135)) (q (w 0xbc65b46cd805e 0x162e017858a94a3 0x35aa428c02f10a1 0xbc4fd4ab3805e) (w 0x2ad60178ab493f7 0x2fc248dc02f1235 0xbc3784b03805e 0x2c6e0178ccc8de3))))) (q (q (q (q (w 0x2fba5acc02f1b4d 0xbc3d54b87805e 0x2e7e0178daa8f57 0x236a5f7c02f19e1) (w 0xbc6fd48db805e 0x1dae017876a97e3 0x25d25fec02f1be1 0xbc6f34975805e)) (q (w 0x1d36017874c9957 0x1a8a455c02f1155 0xbc6c146a3805e 0xbe0178688996f) (w 0x1372344c73f1175 0xa144014ccd8e62 0xc5c46e41038206 0xf0c3ab8444850b))) (q (q (w 0x17246a885f28eaf 0x244648884de8b93 0xf7420a800913a5 0x331a673c45508a6) (w 0x2f3a440c07d1102 0x23dc2348093167e 0x843b34cc793c2 0x33c603281ae8ecf)) (q (w 0x1b326a8c62b14e5 0x712366c3ef04aa 0x58c6138d6b90ee 0x360e0498454984f) (w 0x1822602c1311809 0x182632583230732 0x70a6d3c1630389 0x2409a48bd917a)))) (q (q (q (w 0x8ac1484dab800a 0x541158a1a9bcf 0xa5414980bf008e 0x22c448e81c3038a) (w 0x12645194a1b85d6 0x16441a38b169be3 0x9fc5184b17843a 0x8c46414dfb9526)) (q (w 0x1ade6f386b69907 0x165a71ec3390d59 0x13b432786090476 0xec450d83ae8477) (w 0xd2c11d4a1b8dfa 0xdf41d5423b8a02 0x94c33d8201064e 0xa4c1068213049a))) (q (q (w 0x390e37e891d052a 0x39260d78b4702b5 0x393e0a98b470171 0x199a055c0ab036d) (w 0x39760e48e5b9162 0x36a272fc42f0b69 0x5e40d74da98126 0x172c21c4e6180ca)) (q (w 0x399612a89549cc7 0xee2224c4250891 0x164c2b9823717d6 0x1a744788cce97d7) (w 0x39a649c85129ccf 0x144a486c90d08ad 0x2c9a39dc6030e76 0x2a490cc091242)))))) (q (q (q (q (q (w 0x2512735c12f0256 0x11b45674e6d8902 0x39c624085129cdf 0x192a739c2f90cb9) (w 0x15344374e759aae 0x1ce639c85129cef 0x170a3adc54d0eb5 0x109c2084b05960a)) (q (w 0x1c9445881c49cf3 0x2cc02980749cf7 0x27e40fc407588a6 0x3d2059c53b084e) (w 0x2b8c0918157019e 0x33c27640f583fa 0x5dc104812b12ae 0x7f61fd8874819f))) (q (q (w 0x33c0fe84a515e5 0x39c4a140cf81ea 0x1c421c83ff0016 0x2cc06781f903f6) (w 0x1c666c82091146 0x14ec0d980cb12dd 0x217c40e880c8167 0xe6441880cf8f92)) (q (w 0x23e442984a513a6 0x2334451800b146a 0x114c2138c2881eb 0xa6407a8009013e) (w 0xcb436d40f59146 0x1f841ce839b1042 0x269c0598b2f01ea 0x9d40388b0d04fa)))) (q (q (q (w 0x228c1dc803b0412 0x16542f4855919b2 0x193c6ca864b11ae 0x822038c2991256) (w 0x2ce2e9864719b2 0x82207ace470751 0x8f41dc85d11aae 0x33a0fcc94100e2)) (q (w 0x2eec0fc40cf919a 0xee42e885ef0c82 0x1c64a0807111ae 0x235c0388af70be5) (w 0x111c4b34071952e 0x196c10484e9161a 0x17144d88d570976 0x2504315864b1432))) (q (q (w 0x2b8c1cf41f9952e 0x12ec276831d06a2 0x192c17c8209071e 0x19644a0862b1432) (w 0x286417c82090ba6 0x2a5c4a0862b0c96 0x12ec32e41fd80e2 0x32921d4c9410c56)) (q (w 0x218c410854d0eb2 0x339a223c85d10be 0x82466b8d87013e 0x2ddc2f3839b1246) (w 0x111c418865b0cba 0xc94323857b1432 0xeec18e80f70c96 0xea427684e914a6))))) (q (q (q (q (w 0x7e42ab8afd03fa 0x25043158d510c96 0x1c603883b7152e 0xaca0fccb0d0411) (w 0x18fc2ca865b161a 0x13f446b85f30bde 0x2cfc2e88071152e 0x196a038c071152e)) (q (w 0x25020fecb6b1b92 0x2d7c46b407180e2 0x2e54133431d8bda 0xc7454b43a984ea) (w 0x293218ec9410752 0x12041c0816711e6 0x237a1d4c8630ff2 0x16540fe44478c56))) (q (q (w 0x29243acc5f10db7 0x235c315844704ca 0x111e4a08a97063a 0x2e542e8841514bd) (w 0x82240eca310be6 0x250e32588f385f2 0xc74223881d152d 0x82218ec94100e2)) (q (w 0x28644a14447869a 0x25be46f865b103b 0x235c1dc8a931769 0x27e4315896e93f3) (w 0x2a5c2e280711282 0x17b4323431d863a 0x217c12a83a892df 0x19642958ae50f4e)))) (q (q (q (w 0x155c4298071108e 0x354431587591062 0x119c1dc862b12de 0xee43158a491282) (w 0x1bd21d4c94108ce 0x30d407a87f901c6 0x1c01d815303b6 0xa1406983511062)) (q (w 0xc9417c81fd062e 0x32845b1861106f6 0x14ac57284bb0992 0x17144d8855913ae) (w 0x18ac6a883a9134e 0x250423388530772 0x174455d403b863a 0x3d66a285f31462))) (q (q (w 0x196a1d4cb0d11e5 0x190607a85e90c82 0x17ba3acccd90c8d 0x1c41d486410166) (w 0x2ce4a0803b1722 0x21742d1854d10c5 0x25be418885f04aa 0x7e2579c5e90c9d)) (q (w 0x109c0fcc65f1386 0x165455b89a7082a 0x2a4c2f78a5f0ab2 0x3d4059892b15e6) (w 0xc744a080710076 0x2ce16188368077 0x23ca01dc03b152d 0x197450c864b12f2)))))))))) (q (q (q (q (q (w 0x2bce315852f063b 0x248c5bc89e51649 0x1942579ca9715e6 0xea597ccd9069a) (w 0xee038894115e6 0x2bce4a08b910751 0xfa41b789cb1061 0x19741bd8a090b76)) (q (w 0x248c25c8c4702ba 0xee401d885f0986 0x20325ddc40707f6 0x218a650c8cd038a) (w 0x2dec2514dc99832 0x248c4da8c230972 0x2a5c5dd803b00e2 0x22a46864bbb9282))) (q (q (w 0x37ec2e883b90986 0x2eec52f80f51526 0x391e038803b1282 0x18446bc82f30411) (w 0x15dc2ad82371a4a 0x39f6686858f0ae2 0x20c462a89c11aa9 0x16ec15b836b0a96)) (q (w 0x29dc308860d06f6 0x20824e0c85f1a4a 0x2d541a288311546 0x35e43314e7f864a) (w 0x1b8473f82090ba6 0x15cc29f820b0e66 0x27042ad886317d6 0x163c6868e7d0776)))) (q (q (q (w 0x214c038884709e6 0x119c5db8b471776 0xec46b84b90986 0xec2e98a0897d7) (w 0x2fde00b8bf69cfb 0x14fc5c7817302ea 0x1cb44b8836717c2 0x9543b787690d0e)) (q (w 0x211c240883112de 0x217442f88630a9a 0x39fe4e1820892df 0x3a0632485950bce) (w 0xe6c4668a3f1019 0xdec431884712de 0x82411e85f10b76 0x191432e863305f2))) (q (q (w 0x214c2798e7d1d02 0x2d0c5db8b471776 0x235c26184a908ce 0x1c401d8e4717d6) (w 0x2fac2ab860d1282 0x235c5db84c30972 0xec4a08e4708ce 0x2edc54b4645952e)) (q (w 0x25be322803b07fa 0x28fe55b8bf90829 0x14fc5c780fd17ed 0x1204396897117c2) (w 0x3f43b48c3681fb 0xfc30688630a9a 0x12e428184150fc2 0x229423384a90986))))) (q (q (q (w 0x250433583e909e6 0x214c0388847152e 0xec322885d1776 0x28fc4b7885f0aae) (w 0x250454b8ba712de 0x19145dd803b00e2 0x3434579865c80e3 0x2e9c2e883b90986)) (q (w 0x250454b8beb1526 0xee03886450076 0x1c642b8d551951 0x16ec291815d1395) (w 0x140e25c850681fb 0xfa428180fd1571 0x17445a18b3f14be 0x217c1bd8b551062))) (q (q (w 0x19745798d0d0b8a 0x7e42e9820919b2 0x250401d8a971b02 0x336432e8af30c96) (w 0x36040fc85d30412 0x3f601d8941152e 0x14fe01d846b152d 0x82466c85e90c8d)) (w 0x14fc49180f5055e 0x250454b803b1b02 0xc8b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(13,1094496220117393614),(23,8117143919710865653792),(29,13892714625),(30,128103306305670),(40,6494024117452704669832),(56,6369256037377223101650926905475099),(57,1121528813870399654),(58,586846450401634976841080094856),(60,1441214006856777753),(62,1288047087694594070),(71,1040449725315334286),(85,544756790596415182150296567953),(89,8855274888140710928435),(101,8117414157133615882380),(103,8633787874408139284528),(112,12505476419173623937678274546069497801578154988608097534705723),(113,1022612225890252600466699935773),(116,64383048328715367900954771),(117,8117409665079062012051),(122,75264524583556574600618160),(126,120960239394945),(129,963870386419859479),(130,977399330801049742),(140,118477903405421912725274630),(155,963870386419859607),(157,1094492921246490777),(161,8966113035201688485947),(197,995409880751382670),(198,1094495119531794579),(200,837756402579759239),(201,8043492070650799120522),(202,981886983952629915),(203,120407194820742),(208,86871888822305),(211,121508115734677),(225,1288047087694561294),(226,1288047087694594062),(227,1540279456911474758),(228,1288046537603203086),(231,120410818969754),(232,1094495120403939478),(238,911232676960712175905661231149),(240,108208048433055081740124230),(245,10201727009),(252,1085497267334021288),(254,1121530463473066152),(255,576504185160458262),(256,222104838832168),(264,13208413748962376736809),(273,1040455772025569414),(274,126457193234599),(281,1445686270402904102),(285,75264487744112170787610774),(303,129207784399021),(322,102266997989522),(323,8707655931444491026493),(357,92487031332919954129707026),(360,1094503917570941109),(374,1819518574713471015),(396,102266997989527),(397,9187573055923731357912),(398,136905574023384),(404,1842038771873669164),(408,1396182408629731369),(415,114912791191696),(416,36269877760486248263516184),(426,136351858475160),(427,1441222253261094929),(436,11585037213481465954335),(440,1121529913650462902),(451,2250764014361208225820),(468,1085481872090669224),(474,220457719136328),(499,1035927979517337616),(508,32039412254177976394006534),(529,124523344331401877609070604),(538,1558296054712582170),(543,1504246261309063238),(544,1504246261309063182),(545,1504246261309030414),(546,1504245711217672206),(547,1121498023584923801),(548,981899631356141706),(549,986406526565662867),(550,1058470170803519626),(560,1085484072322023622),(561,38687840102695747849551898),(562,3099417838839076028432),(599,112443752355270242096021554),(614,73752592536779443454320793),(620,1558296054712647706),(621,1540279456911474710),(622,1540279456911376406),(623,1540278906820018198),(641,119311374639256),(644,136354006147224),(648,1558296054712647754),(649,1558295504352788506),(650,576478346570022926),(651,1771058585456223633422),(656,8486470663288824971407),(659,990912328102002771),(664,14832853149),(671,14027448449),(672,12765628834750780792858),(673,12765628834200420605963),(674,12322888959833657655327),(675,10551929453568162258958),(676,4722776353871411855374),(708,33853797224871843798024232),(709,66524144861216),(716,1117025214578606288),(726,130305953980587),(731,129207784546474),(740,1085496716772851885),(743,1058458625931321514),(746,132505379643537),(748,9187559541273404022956),(762,1085494517749383337),(763,1085497266528452713),(772,75263602214811197378969750),(777,14765433011),(782,931043344366741608341088698420),(791,16443343029),(794,911162559004888571988586995760),(797,8634058074443668545626),(800,5050916748836174225708337098883257),(802,8744752105217595138177),(806,1121523865061097589),(818,13651113095330943262770),(819,3539072),(823,213856219643910),(824,936862532081139847),(825,216055242899462),(826,218254266155014),(827,213308745809960),(828,34456525915544702910005266),(829,222652312666118),(830,224851335921670),(831,224853617901608),(832,1896072624640409638),(833,38689795660247137419395104),(834,3514655),(835,3547451),(836,2842752),(838,11584825526706189508647),(840,792337845949288195908287332368),(842,3547417),(843,65289927304997659861041304),(844,3383583),(848,1121530462063755417),(849,4722776342873476685846),(852,3318049),(853,216057524879400),(854,218256548134952),(855,220455571390504),(856,216059672625224),(857,3187043),(858,1414189110893436954),(859,747746613439941906456316837930),(860,911198831170329092483483123760),(862,3187015),(863,164380478373928),(866,176474837827598),(867,118207567044679),(868,1040455773166624934),(869,576517380843585550),(870,32342123342444150420537358),(871,986402131404865678),(872,34456378341592113233592343),(875,3383607),(876,127008760782983),(877,9187577559523425853627),(880,3547447),(881,38687655585709916623675414),(882,264946977058585738679398121486),(883,14832853020),(884,8523413693780991590534),(885,113260302041103),(886,38687692479194765440761870),(887,133605361287322),(888,576493739732811793),(889,10551929453568162258970),(893,16926990841650492131688462),(894,3547457),(895,3252597),(896,3099395317538511470598),(897,218258695880776),(898,3285347),(899,3318087),(900,222656742391880),(901,224306009833544),(902,1090000867430719627),(904,1824024375511933004),(906,100949254004974105169363023),(907,181972664418344),(909,15436406921),(911,1508769654561849426),(912,3481935),(913,3514703),(915,27506272503542194532073478),(916,3187027),(917,3383639),(918,3449175),(920,3514711),(923,1094495670428688586),(924,1292583126337929242),(925,34760233285631686878838810),(926,32342381650910976496230442),(927,3514715),(931,11806492700365767835677),(932,1058466323049701515),(933,132505983885488),(934,70372502536209),(937,16174653597),(939,31435871780660140250316814),(940,1121523865061073025),(941,2332742055024220923773504356761679),(943,284758853980834210783664201807),(946,1058470171944542378),(947,1089990971020664967),(949,86446239585456102966550550),(956,34456525915544701768908806),(958,986402131471908998),(959,995413729444282515),(960,38690090862199362336251929),(963,1666447868322136114),(964,34760454700612563551961138),(965,35063092006408789468790858),(967,35063091961364546388115530),(969,8486488679886492393677),(973,86441553801710807428620317),(975,1042418960044743255793500348454),(976,3449191),(977,98416425255046),(978,1117025214175772877),(979,133605831188693),(980,104576031414278396255133725),(981,7583793184),(982,136351858475181),(983,70729097265498519908860042),(984,3440768),(985,3473536),(986,38689869442725882091987023),(987,133605831123122),(993,15436529703),(994,12617969311018801094687),(1001,1044962120432033961),(1003,136351656902713),(1004,837755302798901281),(1006,8486186851288941322263),(1015,1116992773615460380),(1018,7600896314770914394139),(1023,1080949679992578107),(1038,1121530462130905260),(1046,7896044219949998620695),(1060,85765866643483),(1061,7674638245172531699743),(1062,16644964481),(1064,576519580202524722),(1081,120410550648986),(1082,120410080534685),(1083,2629919),(1084,7674777888648294695046),(1085,963870386017198219),(1086,136354877808745),(1087,1035930179346415677),(1088,86445058993852977741291542),(1089,770202407363797126),(1090,1058459725644046478),(1091,3088705),(1092,38690090862208706440200224),(1093,120410684883091),(1094,102260688543771),(1095,3383599),(1096,13872496542763753201752),(1097,3088695),(1098,576527280542253112),(1099,3481959),(1100,4722884455657577693222),(1101,544999334170386520),(1102,164378196393990),(1103,1058466873409683663),(1104,1117024664487215302),(1105,972895730972352647),(1106,14228791499),(1107,116562125701262),(1108,101716705247376),(1109,4722911480553876881456),(1110,116562259992721),(1111,116562125742219),(1112,3547423),(1113,7464226349789387355817909219360840),(1114,4021867631414115401768),(1115,1360143716006101034),(1116,175929444204576),(1117,3506304),(1118,1771076599854733115406),(1119,968386083359498375),(1120,133055739748507),(1121,10551947470165694996494),(1122,1094498968695120058),(1123,8966135548799832473746),(1124,1360145915297792014),(1125,91282533294887394091450382),(1126,10604380193),(1127,1094477525801844870),(1128,1396182408629731366),(1129,132506722082992),(1130,1657391190910009385),(1131,132505379938511),(1132,1094503917571063974),(1133,1771076599854733148174),(1134,837771247731761298),(1135,16375980203),(1136,1040445877024710791),(1137,132506923630800),(1138,1089992620221554834),(1139,3800263490556664102922),(1140,1121523864993988761),(1141,136905506832562),(1142,13208332681419566997559),(1143,55314591967526261657600136),(1144,3449143),(1145,103916265373864),(1146,3416379),(1147,1040449725382910154),(1148,120410416455834),(1149,119311441690777),(1150,3481903),(1151,508937546768842766),(1152,716152614698401870),(1153,1094503917638443174),(1154,1396217593001721878),(1155,1697887849535553558),(1156,4464634531777025081376),(1157,11843201539279130247199),(1158,8634058125027579117706),(1159,23878351220444054044270614),(1160,1292580927314640918),(1161,3088727),(1162,576491542320398358),(1163,17833685210871661313736710),(1164,7896026205551691227270),(1165,576517380843634702),(1166,3547439),(1167,1950115267191635982),(1168,284757342233196325944519417870),(1169,1810651),(1170,16643465271),(1171,16644489273),(1172,213310893555784),(1173,136905506881720),(1174,8633787858466026315806),(1175,986407080079843475),(1176,15435489319),(1177,136905506963634),(1178,1094504467595583658),(1179,4722911466257004249113),(1180,3416411),(1181,132504909906065),(1182,136905507012824),(1183,2744607),(1184,2031745),(1185,9187577545776375890088),(1186,576511335945879578),(1187,990912328639307915),(1188,8486484121853924925523),(1189,13208413754460270542886),(1190,1098998170074448028),(1191,128650578813027),(1192,995415378779332754),(1193,119857236664347),(1194,576493191252230170),(1195,923333041904107668),(1196,118211795427475),(1197,9150670557827942449320),(1198,576478346570055702),(1199,1080977723311128718),(1200,3481969),(1201,119311441510457),(1202,1441222257086529568),(1203,129206173802669),(1204,131955691233424),(1205,9150688575525389566132),(1206,1040445877024571527),(1208,3449203),(1209,1035947773277192231),(1210,576527279736946744),(1211,1855553419247812640),(1212,16376365229),(1213,1878060425422848074),(1214,1918659564040838266886),(1215,3947837442596651810822),(1216,3416435),(1217,8486470663288824971398),(1218,1360145915297710094),(1219,1117021357562339383),(1220,4722636725238385344526),(1221,38690090808156164995727385),(1222,8486466158039661658246),(1223,11437247068317056942099),(1224,136349642858551),(1225,1117021362931564587),(1226,990912328639144095),(1227,1612345298024710199),(1228,13651113095330943262802),(1229,129207784136843),(1230,1058466322848465038),(1231,129207784038539),(1232,132506923630768),(1233,11806492734450561318944),(1234,83022926962826),(1235,132506923581610),(1236,1017933926738837618),(1237,12322906976431257542726),(1238,1499194),(1239,14764908605),(1240,134156593750236),(1241,73450730012249808406995078),(1242,14698561738),(1243,9150688575523980214422),(1244,136905507045564),(1245,1302582),(1246,990912328639144083),(1247,3481963),(1248,9187577560622803157202),(1249,15839494325),(1250,11585073225236054728730),(1251,13355929156955451023419),(1252,203962628521998),(1254,3416427),(1255,1103514963975757970),(1256,8486321992267675230262),(1257,65289927304997658451706002),(1258,1396172513092231218),(1259,15839404220),(1260,73450582456316567458594962),(1261,136903493386397),(1262,16107307057),(1263,1094495120404332698),(1264,1040449725315760270),(1265,316949224343213723158590046230),(1266,120410752016587),(1267,14832836812),(1268,995413729243398294),(1269,995413729243439254),(1270,14564335804),(1271,968389382498336903),(1272,1058466873409249419),(1273,1878064824006098994),(1274,96723215973969597569564704),(1275,14832787659),(1276,75264524664632913168072911),(1277,70371965747238),(1278,3837386676579871416342),(1279,136904768684149),(1280,1121530463741853912),(1281,1058466323049431179),(1282,233649442471950),(1283,15839494205),(1284,15839469781),(1285,932353984919879819),(1286,132505178595344),(1287,1094495120471548054),(1288,129207314784410),(1289,23879015370781403396653070),(1290,117112015798416),(1291,1058466322915647686),(1292,136905573990569),(1293,15975456854975201927182),(1294,819734300642762767),(1295,1085497268139139241),(1296,10551929440923711389721),(1297,132506990280809),(1298,4722848418613416312911),(1299,27506161805062804009533446),(1300,8634067138824709456076),(1301,7505387856700126030729720984199195),(1302,133605830893749),(1303,1121515067826962569),(1304,1121528813870252208),(1305,1040449725517127830),(1306,114363102093451),(1307,101714490368134),(1308,129207784661197),(1309,129207784562893),(1310,1058456975589851235),(1312,1085494518957400233),(1313,126455716831366),(1314,55616491349509745386070151),(1315,972895731106373811),(1316,9187577559523492823249),(1317,1504253408134668358),(1318,12765561280206010277917),(1319,576524531696156754),(1320,86446239585456102966550542),(1321,118761685926023),(1322,114363102478471),(1323,932356186828890247),(1324,13577348635934797389872),(1325,1950088878576943126),(1326,1035946675981140174),(1327,1035945575999725770),(1328,129207784603855),(1329,70730683825120790760251596),(1330,13208413754460270772294),(1331,1121523315976634537),(1332,8486213926214093299735),(1333,1121523315976364201),(1334,1121529913046130869),(1335,1044962122311319758),(1336,1040455772629557383),(1337,1121530463808970968),(1338,136905506963666),(1339,136905507045596),(1340,1121529911972389045),(1341,9187455947488468869303),(1342,12765561280205473407007),(1343,9150553451042149286071),(1344,1121530461929537689),(1345,1612416766616289350),(1346,11437373169657520209951),(1347,133606502260949),(1348,8707921672962785788108),(1349,8634058125577939419334),(1350,103916332474506),(1351,103915862712458),(1352,1040450275608510671),(1353,1121528814205984976),(1354,1657391190910009447),(1355,1966209),(1356,1099010266179010764),(1357,26297235985448724523532298),(1358,8966158070098450620623),(1359,1080990366620844071),(1360,9003105606939157643476),(1361,11437499272096421175334),(1362,128654404575375),(1363,111230178262397112317435952),(1364,132503232192657),(1365,72846488431799447536992288),(1366,708167595791306964464969400352),(1367,179773641162792),(1368,8892371096002165842064),(1369,4722884455657577725994),(1370,74960116142588953004081182),(1371,8486466158589753516171),(1373,70730646931632093585334476),(1374,132506923532469),(1375,134155184070813),(1376,225331384385924658206408327174),(1377,27506272508047443628711954),(1378,1666466567536140370),(1379,8892389113699881304268),(1380,990912328102273183),(1381,1121528264315863244),(1382,120960977551387),(1383,136905037144268),(1384,120960976576587),(1385,118761684885527),(1386,1121528814205984944),(1387,1117025764334338260),(1388,544757697290793403921059741836),(1389,118211594018951),(1390,128457260727661745998151750),(1391,1062978719844114637),(1392,132506990739537),(1393,972895731106177177),(1394,1810589),(1395,15839232157),(1396,129207314784443),(1397,4132561606655254822952),(1398,1117025764334338265),(1399,8929206035155875692742),(1400,1666456664482406450),(1402,972895730301067417),(1403,16175177940),(1404,1094504467595583690),(1405,931043344366741608341088960596),(1406,133605831139541),(1407,133605830860978),(1408,8892398117600668303566),(1409,576493741612023834),(1410,33853944681715447718035462),(1411,1085497268139172013),(1412,1085496717980950733),(1413,62871706699349633019265160),(1414,132505111339181),(1415,1630361895557636173),(1416,198465338834984),(1417,1058466873409265803),(1418,1058466873409495179),(1419,72846303851798961763590289),(1420,129757137559707),(1421,576491540709556241),(1422,1040450275608019079),(1423,133605830910133),(1424,1855553418979311648),(1425,63475173277808086433841299),(1426,8929215044004330766538),(1427,103367400792108542938767439),(1428,1666466566462398514),(1429,120960977158219),(1430,599233709292125307270466224332),(1431,9187523502580310417537),(1432,1085496717980704954),(1433,1040450275608092807),(1434,1044962122311057576),(1435,134156593627341),(1436,136905572950073),(1437,12618090908207934595091),(1438,1085496717980852429),(1439,136903762043084),(1440,1040450275608289415),(1441,136903761952921),(1442,7490215850328657715346),(1443,14832836817),(1444,129207381868717),(1445,1094495670428213395),(1446,1121528813870399704),(1447,828762947891413043),(1448,136904768413877),(1449,134155184070837),(1450,136903963140277),(1451,13208386729564038815782),(1452,66528037232672),(1453,129757137445021),(1454,129207381631133),(1455,136904768684245),(1456,1121528812863414441),(1457,1121528814138753193),(1458,65288746528717261354746001),(1459,1094498968963309715),(1460,136905507045595),(1461,136905036882101),(1462,1121528814205796521),(1463,130306826453197),(1464,1121529912576647383),(1465,1121529911972421813),(1466,53199119357155448965939336),(1467,134156593365165),(1468,1121529914053066964),(1469,1121529914053058771),(1470,9187573055373639557289),(1471,1044962122311327951),(1472,1058466323519676623),(1473,8929215044004330725581),(1474,32039965665507386935296006),(1475,16926990841650492131713038),(1476,1121528264047395029),(1477,1121528264047395020),(1478,932356186828841099),(1479,112443752355270242096283730),(1480,1121528812326559913),(1481,120410080518298),(1482,114363102224523),(1483,15703957547),(1484,1117025214511390934),(1485,134156593750235),(1486,1085496717511106767),(1487,4722884429816101527578),(1488,1058466322848104590),(1489,114363101437967),(1490,100066833784975),(1491,14832836811),(1492,114363102478351),(1493,1058460275534078091),(1494,1121529913046376658),(1495,9187564043225576104141),(1496,1058460275534569670),(1497,1094493471136538771),(1498,8671005660219488985293),(1499,132506923507916),(1500,134156593750204),(1502,136354006221005),(1503,851282596369686674),(1504,113812741644303),(1505,17531416866987303042629638),(1506,1666430276136091730),(1507,136905037152437),(1508,990912328840241299),(1509,1044962121035997319),(1510,1089990971155439762),(1511,8523368657784717525126),(1512,1044962120431968425),(1513,1040449725315375251),(1514,1117025764669882573),(1515,1121523315305160857),(1516,1414162721406165018),(1517,15906537681),(1518,1121530463137489065),(1519,74962330121231250302075052),(1520,12618090910408166268950),(1521,5903674262249538740366),(1522,981899631557959818),(1523,136903694680245),(1524,134155251327164),(1526,1121530463473434833),(1527,708172432675303145588157923360),(1528,4722911480553876947000),(1529,1085495068377907408),(1530,8634067138825179218124),(1532,9187564037178396377293),(1533,136355549880497),(1534,86446239720610821031845910),(1535,9150679567226556440774),(1536,116008611299462),(1537,116009685147786),(1538,972895730905047175),(1539,32038674276311596202786826),(1540,12322888959833724805134),(1541,1094503917571096746),(1542,977397131509285006),(1543,968387729405624455),(1544,26038665265),(1545,1824007878944710662),(1546,11806492700365566509081),(1547,27112407089),(1548,133605831155925),(1549,134156257042493),(1550,1094503917571219669),(1551,981904030141407378),(1552,32039412254177976394047494),(1553,120960977551507),(1554,134155184021661),(1555,316930483483928229463072055310),(1556,14765400237),(1557,62871485144761566481203340),(1558,1121529913046163637),(1559,1085497266528559277),(1560,10551947455322220896270),(1561,120410752016538),(1562,14027448369),(1564,130304208887976),(1565,35063091988392191936053318),(1566,62871780481821228651331718),(1567,968391031765778567),(1568,599232500292505206097327055054),(1569,7933036814230610911367),(1570,968388282986668167),(1571,14698561690),(1572,118209782145162),(1573,534855084593230290777869066390),(1574,1896072624640639014),(1575,9187460452737296728210),(1576,134156258074829),(1577,131957033476281),(1578,1630362445917470779),(1579,9150666051479267623085),(1580,103915929870504),(1581,8043744303020015993031),(1582,321263112565330333312722423503567937839244),(1583,1058466322915647630),(1584,134156257697949),(1585,136349643120727),(1586,136353804386393),(1587,133605831098419),(1588,136905640738984),(1589,133605428207773),(1590,129207381893308),(1591,918845935957803149),(1592,120960306487484),(1593,7969822190145161461783),(1594,4381461043096104420541146531512456),(1595,927841589400092687),(1596,119311374590104),(1597,8486475169637231411334),(1598,136905507012792),(1599,9150666051479267508390),(1600,1062978719843827884),(1601,36271648864101102483046444),(1602,1121523863249158325),(1603,113259362263121),(1604,9150639029324163661929),(1605,8523413693231168536710),(1606,8671005660219421343883),(1607,13355924648408021327914),(1608,9150553451042149163079),(1609,6715326496793754263686),(1610,1117025764669620397),(1611,1099011914909573335),(1612,1094495120471548039),(1613,990912328102273181),(1614,1117025764334076084),(1615,1044962121572728967),(1616,1288116364510445582),(1617,120410617364555),(1618,11437499272096421175318),(1619,136901614297260),(1621,510087517066062512720043040790),(1622,1035941176207327271),(1623,132506990379184),(1624,132504910004400),(1625,136904030388408),(1626,981870484633411611),(1627,1288072926284996630),(1628,9187564043226314096808),(1629,9187577554573475643545),(1630,119860592730187),(1631,132507057422504),(1632,9187564044323275612333),(1633,1053944579600334891),(1634,711654509138894875),(1635,75264155635160452833616006),(1636,1117019163639873575),(1637,1085495067438088337),(1638,1932092624492609558),(1639,11437373169657520111647),(1640,747734221765796387574675292166),(1641,968358042658816138),(1642,118207768879242),(1643,9187311814154826997899),(1644,16443154561),(1645,13824679951),(1646,8486484144393913065499),(1647,91282533493058972573630478),(1648,131953811923116),(1649,72543223797119520225738892),(1650,1121498024121827481),(1651,21377026328424403571155762547339817799588546461830),(1652,86871888756769),(1653,136355548422176),(1654,8744693534779314937998),(1655,6936696433977169379421),(1656,66496823744058005491163275),(1657,3383424),(1658,70372771168288),(1659,91284894117785883143143462),(1660,12685107368),(1661,114363102445583),(1662,1094495670428459155),(1663,1040445877024596103),(1664,1914089222441812010),(1665,1058466873409659027),(1666,8523413693231168536719),(1667,1058466322915647623),(1668,1085487920612253835),(1669,1751932692720738310),(1670,1121530463808970936),(1671,129206509478058),(1672,1085496716705767594),(1673,1085496717511073962),(1674,1751930493697449994),(1675,1085496718316142761),(1676,15052930516600733884422),(1677,529893348768813499840763961478),(1678,224307486441571),(1679,3408000),(1680,576493741612089370),(1681,132506923532405),(1682,136905506914492),(1683,15237528551830545948698),(1684,891425031574052344718489354278),(1685,1085489020795486384),(1686,767614100285683726121861111835),(1687,17833574498879822037737478),(1688,1121531013564604623),(1689,7504788693721075031186426613301288),(1690,1121529913650503862),(1691,13355951674954057474093),(1692,8195009592078595304595239553302568),(1693,16376357052),(1694,222653185146895),(1695,1360119526280503334),(1696,950361788171845811),(1697,133605428469948),(1698,132506923434160),(1699,134706483798251),(1700,11437526324480443850790),(1701,1918659564041710747663),(1702,73450914551752541345202310),(1703,8670987648569691422859),(1704,1121528813870317781),(1705,132505379938449),(1706,1414189110893436978),(1707,15839207605),(1708,111829881547431942942285874),(1709,9187564045975697506523),(1710,824242854582894726),(1711,136905506652317),(1712,91280688606980219370397710),(1713,70372771102752),(1714,1639371844329496620),(1715,936862535235256395),(1716,1010270902122921203043815292947),(1717,1445673074652561422),(1718,1010267275345448851108805279782),(1719,10551947481162623221791),(1720,234214120738668559),(1721,109415461452963107158966287),(1722,1085494517682217105),(1723,1747427995192492072),(1724,1121528813870096557),(1725,1824007878944710671),(1726,121510599245976),(1727,9187577548526832779416),(1728,1121528812259319953),(1729,936862535235281035),(1730,1121530462130839705),(1731,136903694655641),(1732,9187573047676253159636),(1733,14462706763836066160646),(1734,1116992772810154000),(1735,96723215973965199523151904),(1736,9187523502580042137744),(1737,11142108172536653242382),(1738,1121528813870317752),(1739,12027736552154121953286),(1740,8117346603139205382289),(1741,66498483964537087903039633),(1742,55617266144289887205113992),(1743,3948013091777675517969),(1744,8117382631936224346265),(1745,1121529913650028701),(1746,65288783476248604570755222),(1747,10551803340134145040398),(1748,62871780292669494613074056),(1749,963857191877664907),(1750,1121529912375025817),(1751,132506923442364),(1752,132506923270320),(1753,1117005969499996217),(1754,1121530463137374361),(1755,103915392925853),(1756,12684951709),(1757,75263491412736369298186390),(1758,129757070459037),(1759,111829881506892948957519927),(1760,7674566190327541407759),(1761,9003105606937009922230),(1762,1824007880823758854),(1763,5030572426815351926442546225660040),(1764,124259378307186),(1765,34759827421229969580310534),(1766,515036254908636992201424986248),(1767,98967926169768),(1768,128105185681579),(1769,13208386729564038815799),(1770,1080992565912535083),(1771,166033839439910),(1772,9187577544676797251736),(1773,8855473044873370263623),(1774,136903694672053),(1775,8560181065193173598266),(1776,8670987648569691291786),(1777,9003105606939157668054),(1778,9187573047675984478360),(1779,1360118426768850985),(1780,1085496717980680364),(1781,8671005666816961405067),(1782,66800715464475091397607563),(1783,596757829619378413292138127536),(1784,8523382168583599734931),(1785,9150666051479267893455),(1786,1058459725174284427),(1787,1040450275608486038),(1788,1058470170803527819),(1789,1121528813870252205),(1790,1040449725651345550),(1791,1819516375354712104),(1792,8966104026349407748235),(1793,435805674616520401644369838214),(1794,8671005660219421368459),(1795,55616380669045303061651592),(1796,48362825755862776908226697),(1797,133605092925618),(1798,120410617389210),(1799,599232500292500697545736077446),(1800,1117025214175805648),(1801,9150675064176684843194),(1802,614091105900292572028834799814),(1803,8486466158036507517062),(1804,133605830647955),(1805,1085481322938507406),(1806,284757341052438048398643445770),(1807,1058466322848465050),(1808,73148683042801838890008711),(1809,8929206034605582499975),(1810,330794342172799683370721218246018749218966),(1811,1094498968694874259),(1812,8634067138824709456011),(1813,65289853522512868277403784),(1814,8966171583096624423118),(1815,7637672709877644050571),(1816,1053962173263995015),(1817,9187564043226314358990),(1818,534854175943384603354314457224),(1819,118761685377159),(1820,12765561280206010277919),(1821,1117025214511497404),(1822,1787960391637499929),(1823,1085496717645291693),(1824,716152614832693382),(1825,130870942605509095613153294),(1826,8707921659766498492554),(1828,4239479217460481894408915371786376),(1829,8634058124475004321851),(1830,85768014356507),(1831,4482848325663525781442146834940040),(1832,10604478497),(1833,16926990787607296603275286),(1834,65289927079803932852248712),(1835,1441222257086529592),(1836,8634071641874312167483),(1837,2351232),(1838,576477796478664718),(1839,1058460825156141226),(1840,66496823753066854013345931),(1841,8670960620924479029388),(1842,576519580135342106),(1843,10588822942266880737311),(1844,1878051077896093722),(1845,118208171532426),(1846,4722884447410435317786),(1847,9187564045974623625361),(1848,12765664862997775466522),(1849,134155184054453),(1850,1121530463473303733),(1851,9150638968851158327395),(1852,995415378242396298),(1853,1508723469435748366),(1855,129757137436840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156420a8263134d 0x297c4958ab7084e 0x29cc3228d5716d6 0x3d4157820919b2) (w 0x360429f80fd1246 0x19164a0803b152e 0xabc1048cd91ce9 0x2a5c6c0853f0be6)) (q (w 0xe7a4b7c9410076 0x264552819306f2 0xbc403a84ed0126 0x28bc25d85e9068a) (w 0xee4323864b1b0e 0x195c32982091516 0x25bc2e985d10b8a 0x3f4322892315ca))) (q (q (w 0xec54b8d810a7e 0x130457b46459282 0x2a5c29f80fd0c8a 0x264191839e92df) (w 0x113c22984e5044a 0x196c5d382f314be 0x25bc5498d5716d6 0x13042ea820919b2)) (q (w 0x250454b8d810c8a 0xee29f80fd0076 0x2cfc1ee8e3114bd 0xec41e40fd9516) (w 0x16ec56e872e844b 0x15341e1875f164e 0x273412a8c8e8a7f 0x153411285630eaa)))) (q (q (q (w 0x121c163873a8c8b 0x9641288b048e5f 0xd9c60d85408e77 0x1db4343873f0eab) (w 0x1cbc39d8c8f0ede 0x12d42fe496f87de 0x11f43b4873d12e2 0x19bc39d8929191e)) (q (w 0xf1c4b7817502e6 0x2a5c2ed8645077e 0x1e2a322c54d044a 0x25c42878b8f096a) (w 0x1d52287c5a10ed2 0x1cba0bac17504b2 0x143c288425982e6 0x1e64385847d0a26))) (q (q (w 0xefc0ba82590cfa 0x1cfc2b285630032 0x1da43b686870f42 0x18fc32285a10ede) (w 0x105c2e885ef0af6 0x153429f8847167e 0x25043198a9709e6 0x2cda00cc22507de)) (q (w 0x30645508b3f0286 0x214c00c88630c42 0x6654b89410076 0x50e4918bf917e9) (w 0xec42f85570032 0x6642e8a971282 0x184400480e1183d 0x214c17982630ab2))))) (q (q (q (q (w 0x196c1cb85b50b62 0x14ec21389231c7e 0x105c5fc863f0a56 0x645db85c511c6) (w 0x2a5c4a0803b06b2 0x2db431f81fc8033 0x2a5c4a085c511c6 0x17bc31f86da81c3)) (q (w 0x378a0baca971282 0x214c3af88630c42 0x211c112894109e6 0x18843298b2c83fb) (w 0x2cfc0a181fc88fb 0x155c0ba85bb0ba2 0x6441880e110be 0x2a5c4a0803b10ba))) (q (q (w 0xea44f3865c8033 0x156c3108c7d047a 0x238c2e88b3f14de 0x642c78a311526) (w 0x6654b89410076 0x36c104834911b9 0x2504499860d05e2 0x89403f87c881c3)) (q (w 0x5d61b589d68287 0xe7454785b5019d 0x214c01d833f13ae 0x2406b80db188e) (w 0x5d441882e105ba 0x17ac5e38a770532 0x644a08a97168e 0x9542da885e819f)))) (q (q (q (w 0xc8c07b88bd0496 0x20344668209046a 0x19641ce827b0c86 0x17ac5e3829913ae) (w 0x6419f8a97168e 0x26b44a080cf0076 0x217448f8724819f 0x156c1f785730882)) (q (w 0xdb442985b510be 0x82458c82350a4a 0x116411289d704f6 0x17ac5e38a770532) (w 0x250454b85ed168e 0x208401d8019067e 0x27242ff40db819e 0x37a42da854b0496))) (q (q (w 0x21d442986cd10be 0x9ec30b8397073e 0x20c416189d70cb2 0xcfc067882101b6) (w 0xa6422c82250076 0x17ac53b8863178e 0x645a38941152e 0x25042f58bc71552)) (q (w 0x33e00c8b47152e 0x2174431892110a5 0x250456a8a771cde 0x36e22c8225152e) (w 0x7f40bace3310b9 0x1c744e685a10a96 0xec42983ef0882 0x2edc42f8459044a)))))) (q (q (q (q (q (w 0x211c06d85bb08da 0x33c4a08d5309fa 0x6454b84f3168e 0x11b425c8bb71452) (w 0x2d1c54b803b1aa6 0x1ad441840db8032 0x22c43438ca11592 0x185c2a685fd0f22)) (q (w 0x217c23b815d06f6 0x147c43989d70cb2 0x11c4217833f1612 0xec50a8b7910c6) (w 0xd9a0fec941152e 0x2a5c1bd8b31172e 0x18fc2f8450f9062 0x36c238842f0cb2))) (q (q (w 0x2a5c4a0803b019e 0x5d2067c019168e 0x89427985bb0ebe 0x214c42f84fd108e) (w 0x2d1c2368bb71452 0x130c30688630076 0x2a5c00c8d530972 0x646a98a091282)) (q (w 0x27042ad40db952e 0x130c25c8bb701b6 0x33c0a18d5308da 0x645a38a971282) (w 0x33e16183148033 0x120438a854d0e3d 0x28605081d881b7 0x2a4a0baca7314b9)))) (q (q (q (w 0x5d432a8a5d13ae 0x22a229fc0190076 0x365456a8d791aa6 0x18ac32f8a5d1526) (w 0x14fc00c803b02ea 0x5d43158af70bd7 0xec2408941108e 0x17b623b8a970032)) (q (w 0x16d4322c0090821 0x237c1cd82851c7e 0xbc410485c51362 0x16542c786110aae) (w 0x24ac49e86210c1a 0x194e00c803b10c6 0x2a5c28585ed1282 0x175419f45ed88ee))) (q (q (w 0x197c3158397161a 0x2c0401d86591386 0x147c291899502f6 0x355c32846b58076) (w 0x1ad2366c01919b2 0x250442986b59246 0x17b654b84770bda 0x1ad64a086b5152d)) (q (w 0x642e88b5f0771 0xb0c3c446db9282 0x208442388310786 0x122c4318b550a9a) (w 0x2dec104885d073a 0x16542c783b91246 0x171442f86db0af6 0x17b454b85d30ba2))))) (q (q (q (q (w 0x387236dc6b51282 0x15942d380c50092 0x225c4df850f06c6 0x9543c8878d0d0e) (w 0x153413488310bfa 0x217c104837b071e 0x270c32f88630c2e 0x156442e8b371612)) (q (w 0x163c567892316f6 0x143e4a0857b0b2a 0x1c7e2998b070cbd 0x1102392c941159e) (w 0x17bc22c8d530286 0x21d43c683e90e42 0x185c31583970c02 0xb0c49186590cbe))) (q (q (w 0x1c941048b611042 0x24f443186cd1062 0x17b435a86db0a1e 0xe6c4a08019152e) (w 0x19544eb85ee8287 0x143e4a080190c8e 0x18ac13d8d531b21 0x17c400c86590cbe)) (q (w 0x250454b850f0bde 0x127e620849e8a1f 0x29dc35ac6590c56 0x163c0a180190076) (w 0x1b364a08a970a1e 0x127c49583a91371 0x1b3425d83b9085a 0xec28785950b1e)))) (q (q (q (w 0x50c4a08a970032 0x64070892a8753 0xf1c6e240e19282 0x1cfc3cb85630a26) (w 0x1da43b6861f0f42 0x218c2a685a10f16 0xb8c5aa883101c2 0x155c254862b0976)) (q (w 0x163c1dc820910ba 0x18cc54b857b0b2a 0x143e42f83ef1282 0xfbc2a689ff0f15) (w 0x250400c893d10c6 0x21746a883b88c3f 0x171442f850f0c3e 0xea42dd85d30ba2))) (q (q (w 0x25042f68a970032 0x2d321d4c14310a6 0x275a287c5c50ab6 0x2b5411e820904f6) (w 0x18b4327850f1526 0x17e400c8a730b1e 0x50c4a083a90ca6 0x2db40fc450f952e)) (q (w 0x16c45638425084e 0x30ea366c9410076 0x8241e1827b0bee 0x19644e188470c2e) (w 0x15342f685eb0cbe 0x17e42ac86cd10be 0xea4329850f10ba 0x1b6e54b81431282))))))) (q (q (q (q (q (q (w 0x1964423861701b5 0x1b6c22c80db8bd6 0x1b3442f885d10a6 0x194c2fc850f0ab2) (w 0x2a5c0a189410752 0x217406d88528bd7 0x143c2ac86cd10be 0x25041d486530bf2)) (q (w 0x16545708a970286 0x36e54b89410bd6 0x185c3ad857b0c8d 0x14ac29f878f108e) (w 0x217c1f7854d01b6 0x214c2f680190d9a 0x17e4287855910ba 0x50c4a083a90ca6))) (q (q (w 0x5d442340db952e 0x1da43d085630786 0x1e2c2d0857b0c2e 0x217c1f7854d0c3e) (w 0x217406d85bb0b8a 0x214c1d486530a1e 0x6401d89410286 0x200206dc5ed152e)) (q (w 0x39ec220414382ca 0x147c62383e902ba 0x143e30688628753 0x14fe06d808d1019) (w 0x29222f5ca490cb1 0x1c7c1dc45ed8c56 0x191c104862b0ba6 0x644a08b6116a2)))) (q (q (q (w 0x39bc0fe460d952e 0x163c2f3885d0ab2 0x2a5c1d48b7b0c1a 0x2034491853f1282) (w 0x273a1d4c45901b6 0x308c28f8a730c42 0x110460483e910ba 0x20842a3869f0e42)) (q (w 0x2a5c00c84590752 0x2034491853f1282 0x11f21d4c4cf01b6 0x163c54988e30ba2) (w 0x111223eca731aa2 0x1cb439084df15a2 0x151c089869d0d3e 0xfa40ae8a128c3f))) (q (q (w 0x356a329c51f188e 0x5740e2469d8b8a 0xfa43ae85251162 0x217c2a687570ac6) (w 0x2dec43185590d3a 0x2084306857b0ca6 0x11f442e83c30c3e 0x6401d84cf0752)) (q (w 0x248c29f8941152e 0x7e21d4c0db101a 0x82413d893b03fa 0x15642e8865f1386) (w 0x21742458b7b0772 0xec306858f14ba 0x645b089230a7e 0xea44238941152e))))) (q (q (q (q (w 0xeec1f4844483f3 0x3dc0ae84ef0a4a 0x22c439081c3038a 0xc720fec7910f1a) (w 0x2d8c4a7431d8032 0xe3c5a6820910ba 0x152c4a08a970032 0x1bec569860088fb)) (q (w 0x11dc4de89d28c1b 0x11f410485fd069e 0x18341618831071e 0x7f40fc8821064a) (w 0x6429f80db101a 0x1884431862d0c2e 0x248c1d48847063a 0x266442f41f99282))) (q (q (w 0x21742ac869d08ee 0x2a5c01d8d9514ba 0x14fc06d880d03fa 0x188443186170032) (w 0x248c1d48847063a 0x2bdc32f41fd9282 0x18ac0fe81f90753 0x248c4a08a97063a)) (q (w 0x7f62e98b5a83f3 0xc7640681e30fc1 0x56c0ac80271a35 0xd3c01c88e90492) (w 0x9262ca8b610562 0x9241048cd91849 0x233472881fd063a 0x2a5c00c81f903b6)))) (q (q (q (w 0x7e6491894101b6 0x2d8429f85471041 0x2a5c06d880d0032 0xfbc42f447d9282) (w 0x111422c88e310a6 0x11f434f87211812 0x16540fc853f0786 0x156a23ec941152e)) (q (w 0x165449e8a6716c6 0x211c23e885c8bfb 0x6454b89410bfa 0x70c49f844488fb) (w 0x208442f810107de 0x2bbc3f083bb10a6 0x2864327862b069e 0x7e429f847d16c6))) (q (q (w 0x24f406d880d16c2 0x250400c8a970b2a 0x3944124831c88fb 0x36c54b8019119a) (w 0x92623e81db1282 0x36c23ecae51ca1 0x187e0fe82088c1b 0x18340fe8d870411)) (q (w 0x2a5c00c8e51063a 0x1836124894101b6 0x16ec34d854d12f5 0x198c1f788c310c6) (w 0xe4c42f88311a4a 0x82466c8abd16aa 0x2a5c2c781fd10ba 0x1834124853f1282)))))) (q (q (q (q (q (w 0x7e442980db101a 0x187c00c87588d3b 0x9244a08a970d3a 0x169c587873a8c3f) (w 0x27341e382590b42 0x1a6c3728a130a9a 0x384528817110c6 0x217c2ab883107de)) (q (w 0x81c66c8abd16aa 0x2034306853f0bb6 0x187c0fc885301b6 0x250454b858f10ba) (w 0x211c35a8a5c81c3 0x217c1f7854d0eae 0x29dc43185590d9a 0x217407082090ba6))) (q (q (w 0x6401d857b0b1e 0x92429f8941152e 0x211a01dc1f910a6 0xeec289848115de) (w 0x24f443188531426 0x24e44a080190076 0x187c4a981c50d36 0x2034306853f03f2)) (q (w 0x2d2442f40e181b6 0x18ac07083e907de 0x214c4a080190c8e 0x2e1a070c03b03f2) (w 0x208441883250586 0x2d445aa86510fc2 0x3841048cd9165e 0x6401d893d10c6)))) (q (q (q (w 0x1834124853f1282 0x207201dc0db101a 0x10d432d83e912ce 0x1a6c42f89390b8a) (w 0x2b944a981c50dca 0x14fc4a08a970032 0x214c06d880d0c1a 0x6601d852b03f2)) (q (w 0x254c71f86e510bd 0x14fc54b8ae50772 0x214c06d880d0c1a 0xec315852b03f2) (w 0x250400c862d0412 0x82200cc2250492 0x18b441e88d71bf6 0xee5398d510bfa))) (q (q (w 0x31a206dccf31641 0x193c32385d31722 0x165465f40e18bde 0x165410441f981c2) (w 0x2b8a124c0e1044b 0x192c33183510976 0xffc1ce83b90c56 0x96604d8453156e)) (q (w 0x23f455688c917dd 0x22ec3d983790d0a 0xffc47c806100ee 0x2b944668a35078f) (w 0x18ac1dc83ff0872 0x6416f8cc10c96 0x269c13e82af0532 0x17cc13a89b90ab2))))) (q (q (q (q (w 0x7e41248b0d04b2 0xf1a29fc0e10b2a 0x233451a839905c2 0xee41ff843915ca) (w 0xf1e4dc80190c56 0x192a306c07b0389 0xa6429f83c71982 0x15644d3827d055e)) (q (w 0x9642f982751372 0x7e41248b0d0016 0x30f212cc0e10b2a 0xee41ce83c7884e) (w 0x2432d865f0c56 0x20cc48d88188a7f 0x62c1dc461f99be 0x1dc32d865f0c56))) (q (q (w 0x643d988fd0c3e 0xabc12c853f0532 0x2c344dc8559134e 0x7e42f9824904ea) (w 0xe6c1e383b88317 0x62c32d865f0c56 0x17cc15782590012 0x62e0fc8249161a)) (q (w 0xee412cc42714a9 0x62c32d865f0c56 0x62e0fc8249161a 0x1eba0fcc48109b1) (w 0x27a41cd8cd70326 0x17a44a684bb01ea 0x248c57285d10b8a 0x81c0708b5516d6)))) (q (q (q (w 0x18b432582f905e2 0x1dc28a41938316 0x6440681a119ce 0x7ac1ab86908493) (w 0x75c03a8cf30dea 0x3d44f480f70492 0x19744918ae50976 0xd1417c83250032)) (q (w 0xee42f4862d0c96 0xf40c985c50ba2 0x355c070818b1b0e 0xbe469d86411146) (w 0x3840c5862d0c96 0x1d624084de807b 0x3861dc89231791 0x33d201dc03b0079))) (q (q (w 0xdec466803d8032 0x192a07ac03b08d6 0x3d419288d70c56 0x1d1c3fc40f58076) (w 0x235a0c5c0191062 0x3d40c9c9d70bda 0x220441740f58076 0x34c42f542498ed6)) (q (w 0x19421e3c52b06af 0x19544a18595143e 0x2e7c43144d98cae 0xc9407189768a7f) (w 0x214c0b3853f1256 0x1fe4418892303d2 0xe3c00c87c91042 0xdec32a84d9072a)))))))) (q (q (q (q (q (q (q (w 0xd5c0c9846b073a 0xee01d80f5078e 0x64e2d884251511 0x269c71f82770cbd) (w 0xec41e43578ba6 0x4040f186e2878f 0x14fe4b087b289b3 0x178a2f5c6570b69)) (q (w 0x258431a45ed855a 0x288231ac7b301b6 0x1cc426f464183c6 0x72426b84448ca3) (w 0x27cc68f46578e46 0x1a7604681c88d23 0x144c0e4843d09bd 0x1a7e23585f2887b))) (q (q (w 0xde01b812511dd 0x2e235aca1b0ccd 0x6ba366c06f08da 0xbe464246db81ce) (w 0x1b962b586468dc7 0x1c7e10282070569 0xc4a392c9bf0f65 0x2d0c6bf472f851a)) (q (w 0x234362473d9256 0x24aa362c2a51172 0xa9406d47559686 0x22b44f284528eaf) (w 0x2b2c5c0864a8eb3 0x1d6e29783b70c56 0x19e23abc66d0ead 0x81c2ec467985ce)))) (q (q (q (w 0x162611785888bb3 0x22ea3aec3091a51 0x15ec444475f8e46 0x1da62f985ef0532) (w 0x197c64e8b470bf9 0x164447182050b8a 0x12823b5c55b0ab2 0x1db625d851b01b2)) (q (w 0x113a3b7c3ef0a25 0x1d7c38a4789884e 0x117422d870a8e2b 0x1e3600c8d628f17) (w 0x1e460f4878f8702 0x1ebe1e18ccd1175 0x114a40ec727038d 0x2d142914881974e))) (q (q (w 0x77c3a348898a3e 0x23be00c8d1e91bf 0x20e2392c7250b4d 0x5c441b491f865e) (w 0x1954291492190b2 0x250652d8666927f 0x256a4a1c5f91929 0x25524a9c2030ba6)) (q (w 0x2edc1e3495b8586 0x137c255848892df 0x171c4fc448989ba 0x197c13b85b28957) (w 0x1ad600c86b492ef 0x19da461ce5b1185 0x70468a836506fa 0x24546858d7692f7))))) (q (q (q (q (w 0x1a1c48b897b12ba 0x7124bdc0190cce 0x35ac1d749959cb6 0x26f62038d4e9333) (w 0x11ba4e0c4251615 0x90447149c99362 0x40437649cb9a8a 0x4946ae49d3865a)) (q (w 0x279e4f3815493d3 0x345a224c0590891 0x5f40d649f38532 0x2ae05680aa93f3) (w 0x1924056c62b0771 0x282603d851693ff 0x2dac31685cb1975 0xcb41894a13869a))) (q (q (w 0x287e5a38d2a942b 0x2172517cc4d0f61 0x12e4325494f929e 0x1d61e180749463) (w 0x397a51fc42b18dd 0x19943fe4a49884a 0x294600c88ba8ccb 0x210a52dc4bd0949)) (q (w 0x296c3254a67854a 0x10142da4a8f979a 0x23340c08cf0952f 0x2182550c1db1ca2) (w 0x2bc4664aa5990e 0xe447284aad83b6 0x140338e02956f 0xf8e1f18c8280cf)))) (q (q (q (w 0x2ae61a286251a19 0x34346ca84c30a0d 0x2b4608384dc9593 0x115256ec0051c2d) (w 0x13c2570c457084a 0x2bce1e8849b025a 0x2f52580c5331705 0x8cc45c4b058a66)) (q (w 0x2c1e3158d3a8467 0xee21d8b3f0075 0x2c2e31384910c21 0x3942590cd8310f1) (w 0xa946ea4b278a6e 0x3942597c297052a 0x19b44b24b459c1a 0x2c5e1588b1692cb))) (q (q (w 0x38a25adc1f11cc1 0x78c4e94947928e 0x19e101806683c7 0x2c824e9c1df184d) (w 0x19b43414b21800a 0x1a0e33488aa8cdb 0x1e7a455ce251465 0x19ac3b4479f8cd6)) (q (w 0xbe335802e8ed3 0x1bd41d7c019075d 0x2fc2335c1c30d32 0xf4445546698cd2) (w 0x8ee094823a9157 0x266603d82a31331 0x4f25afc6f3108d 0x164c2ab40c98192)))))) (q (q (q (q (q (w 0x21d402c81d896c3 0x197421989b896c7 0x2e1e197880296db 0xf32595cb2b0881) (w 0xf5c0054b8f8ac2 0x38040e884f1030e 0x22b46224187892e 0xdbe1b7893e972f)) (q (w 0x24fe37486d91bf9 0x33ba5ddcbdb08a5 0x2f1e289851102ba 0x28ba5e4c425081d) (w 0x28be42e8863129e 0x21ce02a805910e5 0x17ba18cc3190c21 0x171c0c985f31ba2))) (q (q (w 0x2fae56381938b6e 0x66c0ca804f036d 0x20ec0b8882a832b 0x5c43b74807900e) (w 0x126c16c86148edf 0x2fd602a819a97e3 0xc4c5fbc2e50ef1 0xa0c1044bf9862a)) (q (w 0x394260ccd2514ee 0x18d260dc1db0366 0x2e1c40b42ad855a 0x247e48f88188c6b) (w 0x309e413832f10e1 0x203441e86c510c1 0x34941418a768d8b 0x30ee08f8e06986f)))) (q (q (q (w 0x203261ec8fb1ca9 0x2344214c4199b6 0x47c06e4c4d9026 0x6560ca81b098d3) (w 0x184217ec2fd1ce5 0x71a637c49d05b2 0x23942944c838786 0x30e42dc48e58a4a)) (q (w 0xe744664c398b62 0x321e63284da990b 0x203a64acddb1085 0x16d2650c8230226) (w 0x2d1c5f94a8d951a 0xe744064bf38982 0x1fe40f487c89953 0x17344b389b883d3))) (q (q (w 0xcc0f981529977 0x36406b88ea997f 0xea657283a89983 0x18524fcc0e713f1) (w 0xb5c24d8af30aae 0x13b42b6860895e7 0x15b6094834b09de 0x18261e1811313f9)) (q (w 0x268e41289a310dd 0x54a344c6890a81 0x1fc217dc15905f6 0x32d44178165198a) (w 0x1fc63108a1882cb 0x195a50cc3810fe5 0x95458146578d0a 0x35c06681ae998b))))) (q (q (q (q (w 0x1fc41044ccd85c2 0x294432b8e6899af 0x195e04683ef11de 0x178a2f6c45f0bd9) (w 0x13e43ea4cd9854a 0x319c6904cdb902e 0x59c526838108ee 0x2f3a526c8bb0e7e)) (q (w 0x228c47b845500b2 0x26ce00389b2979f 0xcac6088d3f0ced 0x2143654c67864e) (w 0x4344c74cdf84a6 0x8c41158564931f 0x25de2e689768457 0x20c2255c3b70955))) (q (q (w 0x274e3fc880d13a6 0x349449587f111e5 0x123427f84ec91e7 0x33be29c8d4299cf) (w 0x14cc21388f70035 0x27b41dc85d10cbe 0x64e58481929a37 0x1fe2695cdc30c95)) (q (w 0x20ca0f3c7e103ce 0x209269fc8350a9a 0x95445b49d193a2 0x353e5828bb69a87) (w 0x199a5c0cb810771 0x1c8c2224d578032 0x3576361825a9ab7 0x2a6b5c49715b5)))) (q (q (q (w 0xc7428a4d7782fe 0x23ca6c8c01900ee 0x2b7c56348f3986e 0x8d465c4adf8b8a) (w 0xc4a039c07315aa 0x1d44194897509aa 0x1ecc44b85650aa6 0x1cf211ac6670dc2)) (q (w 0x30741dc43298c42 0x1cf66d788e289ab 0x11c419f842d0a3d 0xbfc0d94dc3892e) (w 0x3ce004806501e6 0x144a6e8c4bd1531 0x17926edc48102e2 0x1c5c1fb453f8a7e))) (q (q (w 0x286a38bc41b04e6 0x54a6f1c2a300f6 0x19043f44e018972 0x36a3f4c815109e) (w 0x21f429f48158532 0x213e4308019054a 0xbcc3098be91685 0x2db25f4cd8705ee)) (q (w 0x2d1c12c4b6d8c42 0x10bc2148a549c07 0x24ac3108e030cb2 0x1c5f482e10eaa) (w 0x380e1fe844c97d3 0x96270bcde30ccd 0x2fa41914259885a 0x2fa61a581250732))))))) (q (q (q (q (q (q (w 0x55c32584cb0771 0xd2c0928ae11686 0x2fa400e802b0046 0x204c6858640803b) (w 0x20dc60a839d1822 0x1a1437e82a50fce 0x64528866701b6 0x342c510402b801a)) (q (w 0x1eac1bf86771952 0x1f844308c150672 0x28820abc00d0032 0xaa320cc151a5e) (w 0x7442389ad02ae 0x199c37e8a510d0a 0x204a015c3990032 0x55e3f388370c82))) (q (q (w 0x198a320c58f1795 0x3d42e98643143e 0xa7c14d81570412 0x36c45c837b0532) (w 0xc941a2834919ea 0x1a1400e8847001a 0x6433386fd14a2 0x18420abc3990876)) (q (w 0x2b841dc84910c46 0xc7e1ea8021063e 0x188c30883170eb5 0x2b841a2c3b90922) (w 0x21821a4c64107aa 0xc7419183250cda 0x147c22c860b003a 0xd1412c83fb14aa)))) (q (q (q (w 0xc7c1a4809713ba 0x8842bd864114e2 0x11d212ccbcb073a 0x25c3208a171706) (w 0x27470f81910a62 0x156c1cc83d5133a 0x333218fca7104b2 0x10c41918263040e)) (q (w 0x314c28081fb1492 0xc7c2458b1d0772 0x840c88531113e 0xe6450b8097013a) (w 0x9642ad899d1c3e 0x29c41ea8221000a 0x388a0c8cbcb0c82 0x146248b1d1156))) (q (q (w 0x25c22b41fb8442 0xedc20a8a8b08ea 0xf54002801d0a0e 0x2364320819103f6) (w 0x24ac12cc3d50442 0xd161ce831c863f 0x15ec18f83250cd9 0xa9400e83451796)) (q (w 0x843038322863f 0x29c4110896d0c96 0x109c61b425984b2 0x88446c8451082a) (w 0x116412c8ca707aa 0xd260c88005063e 0x70c5f782551059 0x1dc04b82931196))))) (q (q (q (q (w 0x1bd434c888f0692 0x238412c83251172 0xe64152831f08b2 0xd141ea822111b2) (w 0x19040c881fb003a 0x14fa12cc64110c2 0x2d3a18fc861054a 0x1fa403e84af01ee)) (q (w 0x2b9c65a43498c66 0x38f43ea43498692 0x17043b986ff0692 0x17841bf85bb083e) (w 0x1a143bd8981135a 0x36c0ab837b05d6 0x1eac5288cf31a3e 0x156c2ce854b054a))) (q (q (w 0x7418e831f14e2 0x7ec1108259073a 0x19045e5857b0322 0x64632088610032) (w 0x7ee0c887930771 0x222432483930449 0x18ac58684b902ae 0x1c58380f51246)) (q (w 0x10ec00e83450732 0x84338415783f6 0x55e1ce815683f7 0x141c1db896f01f9) (w 0x55c1ce843b01ea 0x2f3207ec191003a 0x27dc1fd842914ee 0x27bc52a8b3f02af)))) (q (q (q (w 0x1c07e8c050262 0x643a687c881fb 0xd1407e819188d6 0x179c3244225803a) (w 0xdec5728d310cc6 0x30d43c88d630ff2 0xc9423588310f92 0xe6400e8345044a)) (q (w 0xa1a07ec01901fa 0x8961d883ad0532 0x1c45681571885 0x2cfc0988c3f13de) (w 0x3f44af4157980a 0x203212cc15707a6 0x1f2412c809d1c2e 0x3f4015801902ae))) (q (q (w 0xac00e83448057 0x22b44e08c42803b 0xcc04b83d3117e 0xae0928c3f03b6) (w 0x2aa07ec3431b39 0x22b407881530982 0x2dd4036827b0162 0x2d9407885048157)) (q (w 0x3f40558209006e 0xcc015839d1ca2 0x740ed8c85012e 0x12fc700402b824a) (w 0x2ae09889ee806f 0xe5a015c02b0689 0x16d2098c65d12f2 0x1820abc40b172a)))))) (q (q (q (q (q (w 0x28d41ff8069172a 0x91463f40698126 0x91c2cd42598ae6 0xa1e23581fa848f) (w 0xc7e5df86550c21 0xd0e0bc809103b1 0x1ba45d28027181d 0x2e9c5e743458d92)) (q (w 0xd2600d83d1089e 0xd2446b8b471539 0x140457143498036 0x13b418c864a872f) (w 0x98a18cc48d0c46 0x119c68883fd0b92 0xd0e0f8834287a3 0xf4e548848d1bf9))) (q (q (w 0x2192260c6e509d1 0x141641087e11316 0x179e42f86891079 0x3782303c77b1165) (w 0x26fc6b94641937a 0x326a321c7b30a2a 0x174c32f466d8a6e 0xce406d4671871e)) (q (w 0x30c2894689853e 0x22ec39f816b12ba 0x1d6e20f88b48dcb 0xc4a2d6c5ad0cbd) (w 0x13e456847918666 0x120c085843c8f27 0x120e1208bd0887b 0x257467a835d1229)))) (q (q (q (w 0x13e401747e98032 0x5c40e4433d867a 0x14941f48a2a905b 0x223e706853708ee) (w 0x1c0c15f847f0c05 0x2bac3b887730cde 0x9c411785dd0b86 0x27ec1f080450026)) (q (w 0x199c48e8b57052e 0x347c4c087b3112e 0xafe2a687250836 0x11fe26384bb0c21) (w 0x2a9a2eec75f1355 0x1792333c37b0742 0x218a3afc639074e 0xe944fd477191b2))) (q (q (w 0x3cc5ad47739606 0x2d6c26280f29157 0x2db443140f382f2 0x22d60378c2a898b) (w 0x218a45dc46915c2 0x1a34551437186e2 0x15f4282468d8586 0x21943e1885d10c2)) (q (w 0x41c4134505909a 0x1854431484d8fce 0x18a631488628c2b 0xd92465c9711a65) (w 0x218a1c1c383057a 0x23441648d991d6 0x238600d8a76905b 0x2f9a475cb3f1715))))) (q (q (q (q (w 0x26cc431495f967e 0x166c122815a92db 0xe9c4ba4245848e 0x1dec2c2845d0bca) (w 0x26522cdc01919e6 0x395a4c5c019011a 0x6429f49958032 0x9f413d8ad88a7f)) (q (w 0x26b6644886c84fb 0xfc60b783f10a25 0x110221ec16b0879 0xa3c4a049b39586) (w 0x250600c895b0586 0x218a49ac93510c5 0x17e41704497892e 0xb5616a886285c3))) (q (q (w 0x218a312c62510c5 0x1844431460f8c1e 0x15562aa88628c23 0x218a318c5f90c61) (w 0x17e42ad48cf919e 0x182e30588628ab7 0xec2302c60510c5 0x641d543b18032)) (q (w 0xb7e2fc82de8757 0x218a252c5f90949 0x189c43146218c42 0x18f600c863c8c4f) (w 0x18e231bc0190c6d 0x123443146398032 0x12462488862891b 0x128a24ac49510c5)))) (q (q (q (w 0x17e425344a38bf2 0x127624e8862894f 0x178a24dc49b10c5 0x642ef45e38032) (w 0x178600c85e08bbf 0x218a16ec5f905b9 0xb6443146238c46 0xb5e16b886285b3)) (q (w 0x17921d6c0190759 0x6428a45e58032 0x1bb600c86ec8a2b 0x218a386c5f90e19) (w 0x17e44e749df93be 0x15662fc8558939f 0x218a48ac0191229 0x6449b49ef94ee))) (q (q (w 0x288653c8862926f 0x2bba515c5f915ad 0x2bf44314a558bf2 0x29e600c8cf294ef) (w 0x218a44ac0191129 0x643d8413b8276 0x1ece00c87b28f63 0x2bea512c0191449)) (q (w 0x643c04a9d8032 0x255600c89548f03 0x218a3d3c7a710c5 0x2a1c43147b78f6e) (w 0x257600c895c950f 0x218a18dc31b10c5 0x17e45964aa795f2 0x2b465b888629587))))))))) (q (q (q (q (q (q (q (q (w 0x218a56bc5f91649 0x6344314aef96f6 0x1ed600c87b4831b 0x2f52576c5f915d9) (w 0x2ffc4314af98bf2 0x2bf660e886295f7 0x2622592cb4b10c5 0x276443149898032)) (q (w 0x2cb6616886293b3 0x25aa377c6ef10c5 0x17e4460496b8bf2 0x226600c88989183) (w 0x218a527c019149d 0x24cc4314a2d945a 0x2d2e64c88629267 0x218a5a7cc9710c5))) (q (q (w 0x231443149b99372 0x2bfe57f8862918b 0x2f7a5adc5f91939 0x31f44314b6d8bf2) (w 0x2dce5b9886296e3 0x218a463c8c710c5 0x646904b6996d2 0x7460e8886296eb)) (q (w 0x152258fcb1f10c5 0x6442845498032 0x2dee692886290a3 0x218a495c92b10c5) (w 0xb444314b839abe 0x29b6536886285a3 0x18725c5cd3510c5 0x640ee461d8032)))) (q (q (q (w 0x2e56605886283bb 0x2aca5d2ccfd10c5 0x351c4314ab38032 0x27ee00c89fa977f) (w 0x246a55ac0191569 0x640ff491b8032 0x2c0e00c8b0283ff 0x2c6a378c0190de1)) (q (w 0x645cf4b1b8032 0x26de2fc89b6973f 0x25d25e5cde510c5 0x6465549758032) (w 0x1d3600c874c979f 0x218a5e8ce2710c5 0x382c4314b6796ce 0x2f7e2fc8e1297ab))) (q (q (w 0x2c12351c0190d45 0x17e43b34b058bf2 0x2f9e2fc8e0e8ecf 0x218a5f4c5f91c41) (w 0x6c4314bef9c32 0x1b2e00c86ca8037 0x218a4fac01913e9 0x1cdc4314bff9c5a)) (q (w 0x38e07188628e6f 0x218a605cda310c5 0x644a2479f8f3e 0x2ece5d98862928b) (w 0x286a5becb7d10c5 0x647364a1b8032 0x36e00c80da982b 0x390a26cc01909b1))))) (q (q (q (q (w 0x6430f4c1d8032 0x127e2fc849e8c3f 0x218a616cd8910c5 0x24f44314a7594ea) (w 0x2de65bc8862927b 0x218a46fc01911bd 0x644ad47558eaa 0x78e00c81e292b7)) (q (w 0x363a3a3c0190e8d 0x240c4314c3f8032 0x1ebe00c87ae9207 0x1c924f1c01913c5) (w 0x17e43b547258032 0x1c5600c87148ed7 0x218a621c0191cb9 0x17e45474ab99572))) (q (q (w 0x2c062fc8b00951f 0x28ba5e6c5f91799 0x1a42517c0190bf2 0x2c2c43146918032) (w 0x266600c89989617 0x218a52dc5f914b5 0x17e44724bad975a 0x30de61b886291cb)) (q (w 0x218a629ccc110c5 0x335c4314c7d9976 0x31ae6358862990b 0xab260ccc1910c5) (w 0x642f642ad8032 0x322600c8e648bdb 0x218a461c0191185 0x644e947f18fe2)))) (q (q (q (w 0x2bce579886293a7 0x218a5f8cbf110c5 0x29344314c6f98de 0x644d14a4d8032) (w 0x325e00c8cde9347 0x218a1a4c34910c5 0x6440a4c999a36 0x326e6778862902b)) (q (w 0x385a344c0190d11 0xca44314c9d8032 0x329e00c8cc48653 0x218a0c3c18710c5) (w 0xc7c43144d589aa 0x179e00c85e6863f 0x218a1e9c3d310c5 0xc6443148f391e6))) (q (q (w 0x283e50788628633 0x378a654cce710c5 0x370c4314cab8032 0x32ee00c8cd8996b) (w 0x218a112c0190449 0x17e46a74cc19a56 0x190e00c86428bf3 0x1b92662cd6b10c5)) (q (w 0x6411a46e58032 0x118e00c8462846b 0xafa666cd4d10c5 0x11fc43142bf8032) (w 0x177600c85dc88ff 0x1dca3afc0190ebd 0x238443140198032 0x218e6d688628ee7)))))) (q (q (q (q (q (w 0x23a23ffc7ff106d 0x8ec280856d8ada 0x153464748e18696 0x33663eb80da99af) (w 0x197c32e85d10c5d 0x1ecc2a68d008c5f 0x2ae42ab8a6c99bf 0x20d444c883299cf)) (q (w 0x20444968c5499df 0xbbc3484cf3901e 0x355c34382bd1aaa 0x32c0cd81b299eb) (w 0x33f62be8b568197 0xf8e2f183e30bc1 0x20d44198dd31031 0x175e2eb8c609a03))) (q (q (w 0x245268dc795095d 0xb0c6444d1f8586 0x349630b88949a43 0x2240e44d2b8c22) (w 0x197c1bd878c9a5f 0xedc2008ad69a6b 0x10042998ad69a8f 0x1cb43d84d4d876e)) (q (w 0x2c26afcbe11a9f 0x13244f3414f829e 0x354c67044c9876e 0x18424f3c0af0162) (w 0xbe41a94ce181ae 0x35ae15b86109ac7 0x355a6b9c4770a1d 0x249c06d4d899162)))) (q (q (q (w 0xa641578ae503d2 0x363e3108655195e 0x1bd26d1c923186d 0x9ec4a94dad94f2) (w 0x7a41bd8c3e92a7 0xc1c5868d5303fa 0x174c54389230cbe 0x370e6d18d570dfa)) (q (w 0x378614c807f1235 0x17fa6f1c15d173d 0x34fc5ab803d0612 0x25c43d08833106a) (w 0x5742934de58f62 0x149e1618b9f0c02 0x109429381e91bc9 0x185c0fe8b0d0baa))) (q (q (w 0x2b3c2bd87b112e2 0x35e413b8559134e 0x19c42e9865f06f6 0x248c4bc862b1b86) (w 0x248c32f827b0be2 0x254c4a144258ba6 0xeaa293cdc3084a 0x1bf44c9832f0d1a)) (q (w 0xb0c34383630dc2 0x250c1c7837b1aae 0xe3c4188dc3084a 0x18066e184251286) (w 0x10944a1838f073d 0x20e24a9cdc3060e 0x89448486f51a4e 0x72c0e9815518ca))))) (q (q (q (q (w 0xd4c4a98c4702ba 0xdec1018307040e 0x9dc2fc8281071e 0xee425e84cb0c2e) (w 0x18042e98b9b160a 0x72e6e184251286 0xc1c48f8de3188d 0x2e7c65f87d8844b)) (q (w 0x311c005815d03a6 0x72c0f48e5101c2 0x132c25e84e9044a 0x10342b58b9b0772) (w 0x18042da85b30bf2 0x9ec13b85270be2 0x250c1bd838f072a 0x174c6e18425160a))) (q (q (w 0x2454161883081c3 0x1a42112c0f70397 0x72c41884d30586 0x72e4238865112a) (w 0x25e42958e4b1061 0x31840f482af0d3e 0x72c30b80e10ba6 0x81c1c78b5a8397)) (q (w 0x1c3411281d88503 0xe7c0f4869f17ca 0x259c58685b30892 0x250c1ca827b04ee) (w 0x76c07083070396 0x246a0e5c5d30502 0x189c1dc422580ee 0x72c2e9865b084b)))) (q (q (q (w 0x11262e9865f0a76 0x7a2265c5d3195d 0xabc26544498892 0x13240f344498892) (w 0x12ec18f861101a6 0x30bc6a986270cb2 0xe3c1ca835303d2 0x81c18381cb0892)) (q (w 0x72e0ed85d30406 0x48c0ed88fb1895 0x30bc23681e71aa6 0xe542e981e91ca2) (w 0xc1c101820706a6 0x189c46b8598863f 0x197c32d801b0692 0x72c18f85d31286))) (q (q (w 0x72e183892701c2 0x2174526854b11d9 0x14ac42388530ff2 0x1ec43d08c370ee6) (w 0x2144038431f907a 0x15641618b9f1662 0x355c3438831063e 0x3842e981e90d3e)) (q (w 0x9ec1ca8d7906f6 0x197a038c1cb071e 0x39441cd88311cb2 0x7a41578db10d3e) (w 0x1d4c2e980e100e2 0x72e1018cb880e3 0xc7e41c8d4310d5 0xea21a9c07b1235))))))) (q (q (q (q (q (q (w 0x225c3d944499936 0xa4a265c56508db 0x12ba274c2550546 0x19fc3ca87630eba) (w 0x149e193832b0d5e 0x205401e837b195d 0x174c13485db0a4e 0x1ec44b887a100e2)) (q (w 0x2b1c21d896e8c03 0x18fc5f9475d86ae 0x37843e647d9878e 0x1f642e98caf0baa) (w 0xe3c32f865b0c56 0x174c300854d1a7e 0x3842ac875d0c66 0x247c1bd803c8c03))) (q (q (w 0x24262e989430502 0xe3c2e98815195d 0x203c1cb884692a7 0x28943d484771292) (w 0xcb43f187d910aa 0x197c32d852b12a6 0x20cc43387fb071e 0x24e4484875d0c02)) (q (w 0x1c42e9830711de 0x18062ac80e10ea6 0x1fec3d4c381173d 0x18ec29347d999ba) (w 0xcbc0b3824b134e 0xe043a389c506c6 0x156403882690bb6 0x355c34386fd0586)))) (q (q (q (w 0x1f643d889710f42 0x18ee07087530c02 0x19923a3c54d0ff9 0x196c4a186170eba) (w 0x1d1c29346658ba6 0x9dc01e89a7065e 0x1f6431d866506f6 0xb0c3d887a112e2)) (q (w 0x9a42ed85590c02 0x1806070875300e2 0x250c30b8af10395 0x62a31dc5d30cb6) (w 0x19966ab86fd124e 0x18ec6bc8747860e 0x1c418383590586 0x1ec44b886010ea6))) (q (q (w 0x35e439e855a8c77 0x214a0e5c1cb0b1e 0x221c1d6475d9c9a 0x18ec41847d98c72) (w 0xc1c30081cb0502 0xcbc3ec41cb8ba6 0x17c42bd88650503 0x26e22f8c0710ba6)) (q (w 0xb6a300c5d3161a 0x155c23f8c7d0c8a 0xf1c660853d0876 0x18843008b47085a) (w 0xc1c2f88ad5186e 0x1d4c07085d3040e 0x363a23fc3590396 0x9ec32f865b0396))))) (q (q (q (q (w 0x11fe18385d308fe 0x20e413d8a230501 0x1c42e986710cbe 0xa0440a8a228be3) (w 0xa061838839123e 0x14f43a582990f19 0xa041c7865b098e 0x1d4c03880e10ba6)) (q (w 0x20c2140c47f0be2 0xa044dc85f1871e 0xa060e585d308fe 0x2ddc3a9838f0e8d) (w 0x11fe03882810c2e 0x2d1c0c583251255 0x1fe407186010dea 0x196429585f110a6))) (q (q (w 0x11fc5bb838f0ba6 0x1c407082810c2e 0x2492071c1cb0ea6 0x174c071837b1372) (w 0x17cc14c80db0396 0x196c263853d085a 0x1d4c071837b0cbe 0x1c62e980e100e2)) (q (w 0x386157806d0171 0x355a071c9411885 0xe9434641cb8dc2 0xabe57281e68503) (w 0x19dc10682a10529 0xc5223fc1bf1a2a 0x25842f045f18426 0x34c0e846018df2)))) (q (q (q (w 0x18ee4ec89a917de 0xee2322c6171ad5 0x155458485c5150e 0x11ec25a8a4e8d1b) (w 0xb7617982dc88f7 0x34ca37cc9710f61 0x24e4477474786fe 0x1f24196874c8e97)) (q (w 0x1d360f587e11042 0xeaa3ecc32f0759 0xd4a40acd570dfa 0x24c00542a7854e) (w 0x353c26d4353919a 0x136c489863c910f 0x244e4568d829213 0x1142457c8af08c1))) (q (q (w 0x178a228c093115a 0x3dc6c8492588b2 0x250e22b880d0252 0x1f045fe81710e71) (w 0x10241cc87398f8e 0x14523e3c3e90016 0x233423b87c700f6 0x20342718c051286)) (q (w 0x20da3e3c0f701aa 0x12ec54c49498eae 0x1154456846b097a 0x102c1ff87c70126) (w 0x33ec28a43ff9286 0x30141ff800a8f8f 0x321a1ffc0d509c6 0x211c4a1c7b10e5a)))))) (q (q (q (q (q (w 0x11dc07b8135003a 0x4d64f483ff01aa 0x2b842ad84910771 0x254e0108579133a) (w 0x14204835308ad 0x19450581ae92cf 0x76c0028353119a 0x1740d749799ca2)) (q (w 0x12fc4bc49c580a6 0x259e4b389510942 0x20bc3fb825517b1 0x23d449c851310ae) (w 0x1a6e12481650d36 0x7d41bd86f10e71 0x17434d89c5036a 0x3dc1f4840b00a6))) (q (q (w 0x20346d5896708ee 0xe6425084bf12a2 0x14e06a83ff026a 0x2e340dacd8917f9) (w 0x259c07b839900a6 0x35440683ff026a 0x1dc4e987c880a7 0x114423089dd08ae)) (q (w 0x60c5c9469b8812 0xe64248869b0de3 0x1a6e09a80530812 0x128c25d8acd12b9) (w 0x20344b380f70d36 0x35409a80530812 0x1944528405387fe 0xffe0fa8cf0826b)))) (q (q (q (w 0xeec23b8135108d 0x14c328c4e701ee 0x1f2c6e987cc80a7 0xf1c23a469b8f7e) (w 0x4dc5a181fb0876 0x4f4014802115c2 0x2b2a09bc0d500a6 0x7ec4ce813708d6)) (q (w 0x8457084570a32 0x14c06a813d0052 0xab615687c8826f 0x1cc426d886110ca) (w 0x235c466884714a2 0x116423b80f70922 0x14c06a813d03f6 0x1bd461f4739826e))) (q (q (w 0x128c0e7837b14f2 0xa422b851d0e72 0x14c06a813d0042 0x22b209bc8cd026e) (w 0x267409b846b1ba2 0x115c28c81fb15c2 0x35409e80210052 0x11ac54c413780a6)) (q (w 0x4f423a81fa8e73 0x4dc25083b700a6 0x105422b447581aa 0x26c40108029000a) (w 0x2544029813d08ea 0x4dc25084bd076e 0x16ec32c447581aa 0x14423c1c7830bbe))))) (q (q (q (q (w 0x1e0c39f8a790c0e 0x218443e890909ee 0x214c493886510ba 0x12f425480f711e6) (w 0x105401387710b3a 0xfa400284a1076e 0x1164010802908ae 0x129c23a828703f6)) (q (w 0x211c09b8c1f12a2 0x11dc02980d5027a 0x2e5c6c1800a826f 0x123427380d5115a) (w 0x2f6c2da4287826e 0x27c43c88830816 0x49c14384e7091a 0x102c005409f826e))) (q (q (w 0x49c04f8457050f 0x27e09b84e701aa 0x12342738021114d 0x354029809f0266) (w 0x26c44b4409f826e 0x296c02981331146 0x27c52a84bb01aa 0x11d609b84e309ce)) (q (w 0x49c4d8896910f1 0x12ec06a8a5b08ea 0x138c273809f14aa 0x3546694475826e) (w 0x16a432c4607826e 0x1d5a3c1cb890d92 0x21843f088650666 0x115c3c188210fef)))) (q (q (q (w 0x4cc622802108d6 0x35452d80530c0e 0x139c04f8a550976 0x300c23a813709c6) (w 0x27c669831c813f 0x11d46fa80d5026e 0x267204fc13709ce 0x840058a1710e6)) (q (w 0x139c06a809f133a 0x3544d2409f826e 0x11d609b84e708ae 0x15ec527864d0fa1) (w 0x1f3434d854d19fa 0x8543d887a1054e 0x355c3708215120a 0x2034430885d1042))) (q (q (w 0x11d400284510dd2 0x14c23b80f708c2 0x156c24584e709c6 0x279404f8137092e) (w 0x2432153c1370916 0x139c06a800b0042 0x8604f8137054e 0xde2228c8fd0f65)) (q (w 0xcbc3f4446186f6 0x76c4e28e5088eb 0x2ff41ff82488c0f 0x271402684568493) (w 0x250441843ff835e 0x20841ff81650392 0x282a0b2c24903b6 0x1a140b2824980aa)))))))) (q (q (q (q (q (q (q (w 0x3dc002813314a2 0x12ec25f80d5101a 0xa9c27184e714aa 0x2a0b2c053026e) (w 0x5941ffc41514ae 0x139c52a83b701aa 0x27c09b82a709c6 0xedc06a83fe82cb)) (q (w 0xa9c27184e714aa 0x30fa1ffc09f026e 0x2a2c1e3837b08d6 0x29e437a8a990cba) (w 0x5941ff8aa10876 0x296c1db84bf0976 0x138c02980d514aa 0x27c09b82a709ce))) (q (q (w 0x21c1f38bf8813f 0xd6401f8a1d00f6 0x355c4ae85150dc2 0x19ac305846082cb) (w 0x1dc02b86e913ba 0x1234457800507a6 0x3dc48981650492 0x27c246880d09c6)) (q (w 0x14e029813709ce 0x6d20b2c0f70f8d 0x14c0b2848d115a 0x27c40682a701ee) (w 0x2332029c13709ce 0x4dc04f848d115a 0x4dc2738b2100a6 0x27e46b81fa80a7)))) (q (q (q (w 0x1d5a010c0530041 0x137a029c8130c6a 0x27ec29f87310ac2 0x2174152825514a2) (w 0x4de430885f1062 0x2d6a0b2c39d0041 0x29c21182cd0b76 0xc40318381033e)) (q (w 0x1b4c345870b01ca 0x1aac33f83050d1e 0x12dc15b80bd0d5e 0x9bc17783e501be) (w 0x514188822f06f6 0x1b844fa87d9028e 0x1cac30b86fd0d2a 0x136c3c089090e66))) (q (q (w 0x3dc631835510ca 0x20843f0832d08ee 0x3542678139001a 0x12e41e38a988063) (w 0x128c5808519080e 0xf1a031c43b094e 0x27e21d809f0972 0x18a053c51912a1)) (q (w 0x101c54c4063939e 0x23cc32c8c1f0852 0x29c04f80630c42 0x133c09c803101aa) (w 0xc60b283e901aa 0x1d5c430819108a9 0x211c09784e71202 0x20843f0832d0062))))) (q (q (q (q (w 0x59401080d50876 0xedc1fd84a08063 0x20c40b3851280c7 0xa1a04fc8530ff2) (w 0x84018812101aa 0x294439f809e817b 0x12fc1cd81cd138a 0xfa423b84a1082a)) (q (w 0xc40918063014e 0x1df405e80d50042 0x8406a80310242 0x74c0eb86ce8063) (w 0x137c42340638042 0x11dc07b83bb09ce 0x19440eb8456813f 0x27a018c0210062))) (q (q (w 0xeec09a409f8e62 0x129c2aa8414814f 0x300c06a89530af2 0xa45708457025e) (w 0x2f60108c01013a 0x7ac2358a011285 0x303423b85590c0a 0x5941b88c6481bf)) (q (w 0x221c0108121025e 0x129c423847701ee 0x105406a8021025e 0x7ac235813681cb) (w 0x39428e8ba10736 0x211c22c80bd01be 0x4840fd845715c2 0x300404e8029025e)))) (q (q (q (w 0xc4010847701ee 0x27dc25f89c48053 0x115c57081e70772 0x76c0b2887b09ce) (w 0x84014809b0062 0x271439c81e8817b 0x26c0ed84570816 0xedc25f84bd014e)) (q (w 0x11dc07b84a112a2 0x48c423802901aa 0xc60188021017a 0x1152031c40900c5) (w 0x211c0318031014e 0xa404d80bd0246 0x86010847701ee 0xa627284ff114d))) (q (q (w 0x3832018c4a50035 0x37b40d94063892e 0x1654474406b80d6 0x29e0e583128137) (w 0x2f61db85350061 0x1e4206fcb3d0325 0x249c54240e5820e 0x4e62998328826f)) (q (w 0xadc26d847711b1 0x41c52889150e62 0x5164d98442820f 0x15842bd8577101d) (w 0x1e4c4ba820b0776 0x1b843ea833301ca 0x336c52887311aae 0xf72072c6331012)))))) (q (q (q (q (q (w 0xc3406d414789c2 0x64612a872482cb 0x64e54880211bed 0x6d65d7819f967e) (w 0x36c20e5c6550c21 0x1f640e6c29906f6 0x13520e9c32f0762 0x4d20fdc555167a)) (q (w 0x2ebc57642498226 0xa9e0c985c5176e 0x164c27087d316e1 0xdac1048c8511b2) (w 0x301a166c38f0716 0x87c3b8430584da 0xcce2aa86408623 0x15540c98dc9127d))) (q (q (w 0x125c20389b486ab 0xf962978aca87a7 0xb444d38dcf1a89 0x2cfa1f3c5551482) (w 0xffe31088f3166e 0x23da211c15d12b9 0x316a214c193168e 0x185c59c446189c2)) (q (w 0x128634889151abe 0x17ca253c01b07fd 0x14e433044b79aa6 0x21dc1d844e38986) (w 0x122c1dc44e5838a 0x146624589b489cf 0x123c07445358772 0x333c0208bf681d3)))) (q (q (q (w 0x1b843798547062a 0x2d845b845399162 0x4b46f845959796 0xa9414f8aea825b) (w 0x28e426a427184e2 0x2cc2328c555141e 0x2bec2e2865f06da 0x88424b803106e2)) (q (w 0x37f43b884f10b6e 0xf5c36c8afd09aa 0xc62aa8007163a 0x2f44640835718ad) (w 0x10143b9800b17e2 0xee42e58aa707fa 0xc42aa8a770ca2 0x2594613803c86af))) (q (q (w 0x1d5a328ca790dea 0x286a32ac8431b66 0x1d5a330cd57011a 0x214337468b924e) (w 0x11c68a408b8116 0xe6c409468f9316 0xa5c1ad88370d1e 0x3041738c110116)) (q (w 0x309c189830f0b16 0x1a2c4138a9f10e2 0x23f43d888f10caa 0x23a347c6510f66) (w 0x1a6e423869581ee 0x14e20f8c1f117c5 0x355c06d8087051a 0x1f2355c1130a2a))))) (q (q (q (q (w 0x2af236cc1c31af6 0x185c30746e995be 0x292c3804739856e 0x152428885130082) (w 0x120427b84f5144e 0x1ba63748bea8e03 0x6c29e842d00d1 0x1dce4568baa8a7b)) (q (w 0xc401383d70ee1 0xc61a5856c804f 0x317a2b6c4011369 0x155c5c0889f085a) (w 0x3444d48a0f12da 0x2362068c0d901ae 0x44c28a477d893a 0x114622888c88f03))) (q (q (w 0x23f44c28d7113f5 0x153443647838f66 0x148c6a3888a8f23 0xe9c14047938a62) (w 0x76c0ec8077183a 0x7cc04c81d88503 0x1f1e095835683e7 0x31a23e9c37b1705)) (q (w 0x2a7c05347e98936 0x191448a40a7904e 0x6e47284645912a 0x9f6103827c9013) (w 0x28d2439c1b9179d 0x1ffc4cc87cf115a 0xd023ffc15d1026 0xbac0a0823104e6)))) (q (q (q (w 0x178c3ab87ab055a 0x277426f81c70a7e 0x114c3ac83bb08b2 0x11dc183840908ae) (w 0x29e43bd8055108e 0x39443ff87b10e5a 0xe641ce84910306 0x235c2294141892e)) (q (w 0x124420480550282 0xab66c48da68283 0x1f021a0cc9d0f75 0xab61a082ad193a) (w 0x20143f682a30f1d 0xab672882ad0f7a 0x7141a0cd93075d 0x355c34286fd123a))) (q (q (w 0x10245c945e394a2 0xe6403b82ac8e5b 0x1e3e20486ce855b 0x1cb43c780930559) (w 0x26643e64093873a 0x5044da42ad9022 0x20320a0c4090126 0x204a396c7c91332)) (q (w 0x1f3a3c7c1890f56 0x1e3c0ae89990f56 0x1eee0b18b028f1f 0x22b44eb837b0f1d) (w 0x394451a8bbb11ae 0x1024491851f0916 0x24c02a8183073a 0x3424728872c8f1f))))))) (q (q (q (q (w 0xc8c2b786411532 0x4c41bd82f305f2 0x60c0ae839d0cba 0x115c56b84bd1602) (w 0x1e3c28f802115ba 0x15420481410732 0x1bca049c9230126 0x5520a0c1131222)) (q (w 0x12e425f8037146e 0x149425d8c3285f3 0x1cda294c4090a52 0x32342ac8bbb0a5e) (w 0x16c20489bd0b6a 0x235a297c52900aa 0x14229898d0a32 0x146629480550812))) (q (q (w 0x14bc2ab863b15b9 0x15be0498529031e 0x1c9438c85bd07ed 0x330c40c867d18aa) (w 0x42c4e88825104e 0xfde47789cd0226 0x16ec1bd89230cbd 0x330c40c8c5506ce)) (q (w 0x1a1c0ae89d1104a 0x63c47789cd1aae 0x1c6629780930a52 0x19f42bf8d191131) (w 0x20dc4198d01042a 0x1ea43fe472d9a42 0x1c64084872d106a 0x1e840e2800f07ee)))) (q (q (q (w 0x29443d8895d0d0a 0xfc285843b0ade 0x14bc28c818302ba 0xfde0498529031e) (w 0x1ca41e4800f0911 0xa844238677122e 0xb9c160826f0e62 0x294436589fb0c76)) (q (w 0x8546908955194e 0x203c402881304aa 0x155c28588031022 0xb0607188308543) (w 0xa8441088470226 0x62401f809302ba 0x63c297856f0a32 0xb1418a44898a52))) (w 0x21c10a872d0e33 0x38c6218833106a 0x1ec43d08d570dc2 0x1c7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,265735470309449754),(13,995415378846400626),(14,136903090692231),(16,14161666199),(19,1058472920454586482),(20,8006855315719552426126),(21,113811735502881),(23,990858444381028384),(24,9187518998982964994201),(27,7859263322892843270280),(29,1121528812796502220),(30,4026990624),(40,6494024117452704669832),(41,9150666024536668110878),(49,986406526431477874),(51,53199119357152700186869899),(52,936862535705043083),(53,507612241893141447603477659787),(56,16174653495),(57,9187564045975429071030),(58,103367400792108542871592982),(60,1441214006856777753),(62,1288047087694594070),(69,213860313350159),(71,1040449725315334286),(73,120410416275595),(77,9187564034427402395801),(79,235859405758615),(80,510079659085119510680716787846),(83,8855473083357954768918),(85,968389382498607239),(86,16712114380),(89,8855274888140710928435),(94,66801084584032741841150098),(100,7896026205551422775430),(101,4462669911486872350414054800588938),(103,11437499272096353927190),(104,69521315270104604231188594),(109,3758489632),(111,1085496717980836020),(112,72845455256526777952116872),(113,21925134060242457665811517918554513631189619884042),(114,7895918115859816964126),(116,64987621918987124745617555),(117,8117409665079062012051),(121,544759207414955676838015410315),(122,9187564034978701623374),(126,55315034689386229911437448),(129,963870386419859479),(130,977399330801049742),(131,75259838525024071626186777),(140,118477903405421912725274630),(150,8523382168583600005267),(152,1098999267841179804),(154,47834259308566),(155,93700901424897285605965855),(156,9187473964635891630194),(157,968391028410359922),(160,26297162157928485549760538),(161,9150287688078612226075),(162,826971452515142071626267508750),(163,1035947225468428422),(167,537328847096122236276697055372),(171,1062978718636040331),(178,247724370401951767),(186,75264635367604908268863694),(195,8523382168580378509426),(197,1441254145809383456),(198,986399381619105906),(200,58830449360955),(201,127008090284239),(202,4462669911486872350414054800654482),(203,120407194820742),(207,1121523315238363340),(208,86871888822305),(211,121508115734677),(218,1121528813870309583),(225,1288047087694561294),(226,1288047087694594062),(227,1540279456911474758),(228,1288046537603203086),(229,995410979054829682),(230,132506922229809),(231,120410818969754),(232,986406526230118514),(233,11807001703885046210592),(238,111234457600773039487164461),(240,108208048433055081740124230),(241,247724369865023502),(243,10470228001),(244,10470162465),(245,10201727009),(248,5866771763054372855950),(249,7637668203529170501777),(252,12765664863547799822362),(253,8892389116448593272946),(254,132505916514461),(255,43432857034774),(256,222104838832168),(264,13208413748962376736809),(273,1040455772025569414),(274,78621994049584),(277,1612345298024603689),(281,4169216392477416931360),(282,20106885893416393068330141798646513702),(285,9187559539076192723097),(290,74962256302719860588355732),(291,136355549880457),(292,391858252256043039),(300,9150666051479267647654),(303,129207784399021),(312,59928484413489),(318,66498742295524109997809816),(320,589421237993840665280265473181736889491474),(322,102266997989522),(323,1058459725509836934),(336,39881586526913344300900780281690275850),(339,72846451641948525897048179),(342,70727990267159723423039514),(343,14832304161),(351,34760639186070447197601830),(352,6862706739615751159830),(357,92487031332919954129707026),(358,9187518998431464382578),(360,1058472918307479666),(362,102816485367922),(363,100617327632498),(364,102816350888050),(366,851282596369686643),(367,819754100241612915),(368,837768498751094899),(374,1819518574713471015),(380,64383085141138172070199430),(381,7969808679346279465096),(382,14765465781),(386,32038784983802034270830602),(392,8671010155020405497970),(396,9187451444438664429682),(397,9187564045425673175154),(398,10604445729),(399,747790745615525802462866235440),(404,9187473961886441472114),(408,1396182408629731369),(409,8671010166567828144242),(414,990858444313722905),(415,114912791191696),(416,96725207668329622987300878),(417,716158662482206859),(418,8523413693780991590568),(420,8892371096552592826482),(425,7637663695530825400353),(426,8671010164368804855922),(427,1058472920454709362),(436,11585037213481465954335),(439,1103502319323422907),(440,1121525514999611506),(449,11585073224685896048666),(451,2250764014361208225820),(459,1121514518809403545),(468,132505379766429),(469,175925887434800),(470,175925887434784),(471,175925887369248),(472,175925618933792),(474,220457719136328),(483,136905372663886),(488,8892389103253648261258),(489,1058466323385409650),(497,7464223873909382567510261274902572),(498,9187559541275484659916),(499,8892389116447989096562),(504,12765556771658379026443),(507,8486488676033569751071),(508,32039412254177976394006534),(511,1121528813132111986),(529,85214298890262),(530,16443342962),(532,1040453024387555530),(538,1558296054712582170),(542,856757880895007686586643243027),(543,1504246261309063238),(544,1504246261309063182),(545,1504246261309030414),(546,1504245711217672206),(547,1121498023584923801),(548,132503768899698),(549,986406526565662867),(550,1058470170803519626),(552,58827831902222),(560,8043757813818898104519),(561,2213875027614258954266),(562,3099417838839076028432),(566,359),(570,4464377808454443851798),(573,517967839459205205),(574,14832353313),(575,6125567491376331643235541662752778),(577,127006882013353),(580,1035948325181448331),(582,118211795902578),(584,120410819158130),(586,117112149532786),(587,120410953375858),(589,118211661160562),(590,120410684416114),(591,69521278381151396816339059),(592,616528899539132577154924429334),(593,963886882650996851),(594,981901281160478835),(595,9187564036078750515314),(597,9187564045424532250829),(599,112443752355270242096021554),(603,1085497266796888209),(608,75264635322574959376261330),(610,136902956515442),(612,8154420248466060157078),(613,57181517660198),(614,73752592536779443454320793),(618,1058472920589369458),(620,247724370334834713),(621,1540279456911474710),(622,1540279456911376406),(623,1540278906820018198),(625,1062968823366779037),(626,2066251526631850197006),(627,120410953375948),(628,1360145915297538062),(641,119311374639256),(642,9150666050926558773335),(644,136354006147224),(647,134155586912370),(648,1558296054712647754),(649,1558295504352788506),(650,17594266599438),(651,1771058585456223633422),(652,1085493968732020875),(656,8486470663288824971407),(659,61484056204830836598152633370943086636),(660,120410416038027),(663,1058472370967797899),(664,14832853149),(666,120410953318602),(668,71946777681972486200700469567958466566),(670,547235391754361879383183024242),(671,62129386946608),(672,12765628834750780792858),(673,12765628834200420605963),(674,12322888959833657655327),(675,10551929453568162258958),(676,409871001766641678),(682,129208120270962),(684,15436898419),(685,15705333875),(694,129207314825421),(695,1035948324711129202),(708,33853797224871843798065196),(709,66524144861216),(714,75264266311108648865300594),(716,1117025214578606288),(717,4464621020979418177569),(726,990905181343809707),(731,129207784546474),(740,1085496716772851885),(743,1058458625931321514),(746,132505379643537),(747,134154177323165),(748,1121528264315601077),(750,481935193277063238),(751,1657386792527921232),(752,1657386792527921200),(753,265738768441663502),(754,1657386792259289136),(755,1053955568677117978),(757,1058467422024474794),(758,1657386792527716369),(760,1396146124410241031),(762,1085494517749383337),(763,1085497266528452713),(764,9150670557277448773747),(766,1121528813870317737),(768,1445717610041507888),(770,134705409843314),(771,8117481710027910766625),(772,31435871731116144759070751),(773,124808731189362),(774,1288047087694594065),(775,134155586650226),(776,134154512908402),(777,14765433011),(778,124258908258418),(782,113652751966364216383176756),(783,91282533493061179851276302),(784,16712114290),(785,136905641074802),(786,136905640812658),(787,16443416690),(788,16443154546),(791,132505916637365),(792,1117027411990839411),(794,1116992773749678110),(795,1693419988130267224),(796,1693419988130267192),(797,8338914727845095194738),(798,1693419987324829752),(800,1058470171944542394),(801,515045622238861879591110434838),(802,63473070155292609173970966),(806,1121523865061097589),(808,1117024661197520928),(809,544759813722179555716558479374),(810,9150666037732418633760),(811,3948013107173992423450),(816,43433930784799),(818,1116994974384357408),(819,111230177960651538565668921),(820,544997684231733304),(821,2213825479221526577166),(822,120410080764061),(823,213856219643910),(824,132505916629165),(825,216055242899462),(826,218254266155014),(827,213308745809960),(828,34456636623030742931537938),(829,222652312666118),(830,224851335921670),(831,224853617901608),(832,1896072624640409638),(833,544997684231667760),(834,3514655),(835,3547451),(836,2751725593),(837,136351656583200),(838,1085496718316494962),(839,9150666050928169631776),(840,63779392602162),(842,1040449725315268631),(843,65289927304997659861041304),(844,3383583),(845,1040445322906222615),(846,1288072926217846806),(847,1085497266461343889),(848,1121530462063755417),(849,409860003831472150),(852,3318049),(853,34457595853725325345423391),(854,218256548134952),(855,220455571390504),(856,216059672625224),(857,3187043),(858,26390426804238),(859,747746613439941906456316837930),(860,911198831170329092483483123760),(862,3187015),(863,164380478373928),(866,8855364983769000132640),(867,118207567044679),(868,1040455773166624934),(869,56628540162062),(870,72845344589573134576918664),(871,986402131404865678),(872,34456378341592113233592343),(875,3383607),(876,14943150779228091572246),(877,66496823744058005826723980),(880,3547447),(881,136904768463029),(882,409868250168680467),(883,14832853020),(884,1085496717980942542),(885,113260302041103),(886,2066251526631850164238),(887,120410214711410),(888,120410080518283),(889,10551929453568162258970),(892,371),(893,16926990841650492131688462),(894,3547457),(895,3252597),(896,471006293541859169428238257925715126272006),(897,218258695880776),(898,3285347),(899,3318087),(900,222656742391880),(901,224306009833544),(902,1062974317032202355),(904,1824024375511933004),(906,3948067152569081397327),(907,269898132273184108093777444874),(908,11437499269896189689875),(909,15436406921),(911,16107610289),(912,3481935),(913,3514703),(914,58830449360938),(915,27506272503542194532073478),(917,3383639),(918,2194713225218174351382351270886027449867984642918548848646),(919,11437233557518913028111),(920,3514711),(923,990912328974811250),(924,124252666609715),(925,277331515976455218006417620998),(926,132506923630780),(927,3514715),(931,61479228978963046655519744161149763624),(932,1058466323049701515),(933,347),(934,12215058576),(937,16174653597),(938,1121508469750571122),(939,7583760416),(940,986404880519405710),(941,4021867634162894471208),(942,119857236893723),(943,931042135182645058132087799841),(946,1058470171944542378),(947,981902925864427635),(948,72846488431799449416040480),(949,1085492317383893107),(950,121510397894811),(951,104576031409769848825667615),(952,1058472919313989746),(953,1058462474557333643),(956,34456525915544701768908806),(958,1121516715685077106),(959,995413729444282515),(960,391843406298734606),(961,32340942624702301068320786),(963,1666447868322136114),(964,995409880751382726),(965,1837530776011939919),(966,4026925088),(968,8855491060922825105507),(969,71032472540120391053631603),(973,86441553801710807428620317),(975,127243907139973097386860582),(976,3449191),(977,98416425255046),(978,1117025214175772877),(979,124259646742642),(981,7583793184),(982,136351858475181),(983,463919145969901590),(984,420),(985,424),(986,4243215057748501389391),(987,124259109585010),(989,270248416054075421),(993,15436529703),(994,12617969311018801094687),(995,8671010164365583343730),(1001,136899734683709),(1003,136351656902713),(1004,1441218405239021600),(1006,8486186851288941322263),(1012,64986330538815023928729714),(1015,1116992773615460380),(1016,136903694557298),(1018,7600896314770914394139),(1019,1117024659184214048),(1027,8043708259925788049435),(1028,10469253151),(1034,4026990640),(1038,6936809416135599331503817682403334),(1046,10551947481162623213590),(1060,85765866643483),(1061,7674638245172531699743),(1062,8855256894083166822423),(1063,136355549855824),(1064,58827899101234),(1073,1121515066619011186),(1081,7600896313663080882198),(1082,120410080534685),(1086,136354877808745),(1087,1035930179346415677),(1088,995414828620832910),(1089,770202407363797126),(1090,1058459725644046478),(1092,66499000698567076326113426),(1093,120410684883091),(1094,102260688543771),(1095,61484137579594074254026127533993844763),(1096,13872496542763753201752),(1097,3088695),(1098,66528238829624),(1099,3481959),(1100,517972787932479526),(1101,544999334170386520),(1102,164378196393990),(1103,1058466873409683663),(1104,1117024664487215302),(1106,14228791499),(1108,101716705247376),(1109,4462655047742924050855373231497355),(1110,116562259992721),(1112,3547423),(1113,7464226349789387355817909219360840),(1114,515045021133498247701884706958),(1115,1360143716006101034),(1116,175929444204576),(1117,62569475050789542951002254),(1118,1771076599854733115406),(1119,968386083359498375),(1120,121510196109427),(1121,409860003831472142),(1122,1017931727581429874),(1123,8338874179505261527154),(1124,1360145915297792014),(1125,8539191583507310222807736428888104),(1126,10604380193),(1127,842271545871089778),(1128,1396182408629731366),(1129,132506722082992),(1130,1657391190910009385),(1131,132505379938511),(1132,136903291977842),(1133,1771076599854733148174),(1134,837771247731761298),(1135,1441184320109928477),(1136,1121528263040491673),(1137,132506923630800),(1138,8080637785666051260531),(1139,3800263490556664102922),(1140,1121523864993988761),(1141,1121528264047386828),(1142,13208332681419566997559),(1143,416),(1144,3449143),(1145,136903963377778),(1146,3416379),(1147,1040449725382910154),(1148,120410416455834),(1149,119311441690777),(1150,3481903),(1151,508937546768842766),(1153,1058473471284396146),(1155,1697887849535553558),(1157,11843201539279130247199),(1159,23878351220444054044270614),(1161,954876933744763019),(1162,30790016974870),(1163,17833685210871661313736710),(1164,7896026205551691227270),(1165,56628540211214),(1166,3547439),(1167,1116994974383554617),(1168,8855419042361449373723),(1169,1810651),(1170,1657439569421631536),(1171,16644489273),(1172,213310893555784),(1173,136903694680178),(1174,8633787858466026315806),(1175,986407080079843475),(1176,15435489319),(1177,136904365719666),(1178,1062978720179241074),(1179,544983387359035417),(1180,3416411),(1181,132504909906065),(1182,136904768684146),(1186,50583642456090),(1187,1053963273782313099),(1188,1080966169043075104),(1189,13208413754460270542886),(1190,1098998170074448028),(1191,128658296430691),(1192,995415378779332754),(1194,32438948806682),(1195,923333041904107668),(1196,118211795427475),(1197,517946396431958042),(1198,17594266632214),(1199,1121514518406955189),(1200,3481969),(1201,119311441510457),(1202,175929444237344),(1205,9150688572223633391731),(1206,8486470661086043594866),(1207,1121528814138654798),(1208,3449203),(1209,1035947773277192231),(1210,66527433523256),(1211,129207784669357),(1213,1196798353319429846262175928238086),(1214,1918659564040838266886),(1215,3947837442596651810822),(1216,3416435),(1217,8486470663288824971398),(1218,1360145915297710094),(1219,1117021357562339383),(1220,270242368740130830),(1221,43432857034778),(1223,11437373171306787553299),(1224,136349642858551),(1225,1117021362931564587),(1226,175929444237368),(1227,1612345298024710199),(1229,129207784136843),(1231,129207784038539),(1232,132506923630768),(1233,96723216208173269390852128),(1235,132506923581610),(1236,1017933926738837618),(1237,12322906976431257542726),(1238,9150666053128802877545),(1239,14764908605),(1240,134156593750236),(1242,14698561738),(1243,9150688560678224183411),(1244,136905036890226),(1245,1302582),(1246,1058470171944542347),(1247,3481963),(1248,7564079388915934544008),(1249,15839494325),(1251,13355929156955451023419),(1252,9003069574842999750860),(1253,132506923434153),(1254,3416427),(1256,8634112154473641828406),(1257,6862900449926206070798),(1258,1396172513092231218),(1261,136903493386397),(1262,16107307057),(1263,986406529451376754),(1264,1040449725315760270),(1265,36574286156372784414244886),(1267,524942495822559030177147486344),(1269,995413729243439254),(1270,14564335804),(1271,136905037152370),(1272,1058466873409249419),(1273,1085496718316085297),(1274,11807033199947459985440),(1276,56826413324833400894414988),(1277,3221569574),(1278,3837386676579871416342),(1279,136904768585912),(1281,1058466323049431179),(1282,233649442471950),(1283,15839494205),(1284,1771058585456223633425),(1286,132505178595344),(1287,986407080079573106),(1288,129207314784410),(1289,9187537022175688433817),(1290,1396146123604959254),(1292,927827290380279867),(1293,1950085029078229006),(1294,819734300642762767),(1295,132505983983792),(1296,1121511768218574962),(1300,8634067138824709456076),(1301,1117022464725647475),(1302,124257230561394),(1303,1053968764360261670),(1304,1121530461929758904),(1305,1040449725517127830),(1308,129207784661197),(1309,129207784562893),(1310,1058456975589851235),(1311,111611974221965),(1312,1085494518957400233),(1313,126455716831366),(1314,55616491349509745386070151),(1315,972895731106373811),(1316,129206643695786),(1317,1504253408134668358),(1319,63779392733266),(1320,428),(1321,118761685926023),(1322,8043753311868605218931),(1324,13577348635934797389872),(1325,1103501769634365555),(1326,1035946675981140174),(1327,1035945575999725770),(1328,129207784603855),(1329,70730683825120790760251596),(1330,13208413754460270772294),(1331,131955220398129),(1332,8486213926214093299735),(1333,1121523315976364201),(1334,1121520564311597170),(1335,1044962122311319758),(1336,1040455772629557383),(1337,1121530463808970968),(1338,136904365981810),(1339,124259244089458),(1340,413),(1341,9187455947488468869303),(1342,12765561280205473407007),(1343,9150553451042149286071),(1344,1121530461929537689),(1345,1612416766616289350),(1346,11437373169657520209951),(1347,129757070663794),(1348,8707921672962785788108),(1349,8634058125577939419334),(1350,8707921659766699933834),(1351,9187460449436949430387),(1353,1121528814205984976),(1354,1657391190910009447),(1355,1062978718434410635),(1357,26297235985448724523532298),(1358,113652751966364216383438932),(1359,1080990366620844071),(1360,8117409652433872838689),(1361,11437499272096421175334),(1362,131955220938833),(1364,132503232192657),(1365,72846488431799447536992288),(1366,6493965560761608634401),(1367,179773641162792),(1368,8892371096002165842064),(1369,517972787932512298),(1370,9150404802557564420126),(1371,103916399476769),(1372,9187564043223428407410),(1373,70730646931632093585334476),(1374,132506923532469),(1375,134155184070813),(1376,225331384385924658206408327174),(1377,579422437386274564424498511987),(1378,1666466567536140370),(1379,8892389113699881304268),(1380,9187564043225508806808),(1381,1121528264315863244),(1383,136905037144268),(1384,1121516718302879858),(1385,118761684885527),(1386,1121528814205984944),(1387,8117553798412569755763),(1388,544757697290793403921059741836),(1389,118211594018951),(1393,972895731106177177),(1394,1810589),(1395,15839232157),(1396,129207314784443),(1397,4132561606655254822952),(1398,1117022464725688435),(1399,1121528813064970354),(1401,8634044614227690414194),(1402,972895730301067417),(1403,16175177940),(1404,1117025213504659571),(1407,124256962101362),(1408,986405980031524979),(1409,32989308600346),(1410,1117025213437550707),(1411,136903896244412),(1413,120410818887794),(1415,1630361895557636173),(1416,198465338834984),(1417,1058466873409265803),(1418,1058466873409495179),(1419,8892371075658583056529),(1420,129757137559707),(1421,30788406132753),(1423,124257364779122),(1425,63475173277808086433841299),(1426,990912325082046578),(1427,121510733004833),(1428,1666466566462398514),(1429,100953423491586954449510414),(1430,1121520564580032626),(1431,11142914413086481104910),(1432,1085496717980704954),(1433,1040450275608092807),(1434,1044962122311057576),(1435,134156593627341),(1437,12618090908207934595091),(1439,136903762043084),(1440,1040450275608289415),(1441,136903761952921),(1442,986403777719517217),(1443,14832836817),(1444,129207381868717),(1445,986407080079450226),(1446,1121528813870399704),(1447,1099002568590942322),(1448,136904768413877),(1449,134155184070837),(1450,136903963140277),(1451,13208386729564038815782),(1452,66528037232672),(1453,1117022462577901683),(1454,129207381631133),(1455,10552501410720838311962),(1457,66194592298163197122363531),(1458,65288746528717261354746001),(1459,1017933924591100018),(1460,136905037144178),(1461,136905036882101),(1462,74962256307208068395270259),(1463,130306826453197),(1464,136904768422002),(1465,1121511768487010418),(1466,32989308665882),(1468,1121528813132087410),(1469,136903963148402),(1470,9187559539073642471538),(1471,1044962122311327951),(1473,136901815410802),(1474,32039965665507386935296006),(1475,819742001720664094),(1476,1121528264047395029),(1477,1121525515335155826),(1479,98531328466168114862940166),(1480,1121528812326559913),(1481,120410080518298),(1482,1058472919582457970),(1484,1117025214511390934),(1485,134156593750235),(1486,1085496717511106767),(1487,517946946456313882),(1488,1058466322848104590),(1489,114363101437967),(1490,990912327095312498),(1491,14832836811),(1492,114363102478351),(1493,1058460275534078091),(1494,1121520566325100658),(1496,1058460275534569670),(1497,972895727683526770),(1498,8671005660219488985293),(1499,132506923507916),(1500,134156593750204),(1502,136354006221005),(1503,134706081128562),(1504,113812741644303),(1505,17531416866987303042629638),(1506,1666430276136091730),(1507,856711332602670283501880361034),(1508,1053962173599563979),(1510,981904029939548275),(1513,1040449725315375251),(1514,118211795632242),(1515,1121523315305160857),(1516,1414162721406165018),(1518,1121530463137489065),(1519,9150670557277918281843),(1520,12618090910408166268950),(1522,981899631557959818),(1523,569518312461471699435135221875),(1524,71032472508611135775236211),(1526,1121530463473434833),(1528,1017931725836279922),(1529,132506722214105),(1530,8043618172539877081231),(1532,6287829244992428595538186706436102),(1533,136355549880497),(1535,8634067138824910782578),(1537,116009685147786),(1540,12322888959833724805134),(1541,1121525511442636914),(1543,968387729405624455),(1544,26038665265),(1545,1824007878944710662),(1546,517964540790104090),(1547,27112407089),(1548,1121517265575280754),(1549,8117414156033902870561),(1550,15975146110450277695502),(1551,981904030141407378),(1552,32039412254177976394047494),(1553,120960977551507),(1554,134155184021661),(1555,1117024661197946937),(1556,14765400237),(1557,62871485144761566481203340),(1558,9187496482084272898162),(1560,10551947455322220896270),(1562,14027448369),(1563,136903963025522),(1564,1058470170803470504),(1565,64986551913254707258335368),(1566,64987289796530653948436616),(1568,13825720335),(1569,17044175241230),(1571,14698561690),(1572,118209782145162),(1574,1080977170870697999),(1575,9187460452737296728210),(1576,134156258074829),(1577,136899600736370),(1578,1630362445917470779),(1580,103915929870504),(1582,321263112565330333312722423503567937839244),(1586,136353804386393),(1587,14316033520725496619046),(1589,120958427046002),(1590,129207381893308),(1591,1098998718152204402),(1592,120960306487484),(1593,7969822190145161461783),(1594,4381461043096104420541146531512456),(1595,927841589400092687),(1596,119311374590104),(1597,8486475169637231411334),(1599,9150666051479267508390),(1600,1062978719843827884),(1601,12618036865563303231567),(1602,1121515066552057970),(1604,58827831918618),(1605,8523413693231168536710),(1607,13355924648408021327914),(1608,9150553451042149163079),(1609,6715326496793754263686),(1610,8855473096552094556231),(1611,463914196288331787),(1612,72846304004942792456896626),(1613,117110606110834),(1614,2147737617),(1615,1044962121572728967),(1616,8486322015906839584791),(1617,120410617364555),(1618,11437499272096421175318),(1619,58827899101210),(1620,968391028141899890),(1621,238046415151121),(1622,1035941176207327271),(1623,132506990379184),(1624,132504910004400),(1625,136904030388408),(1626,8080642293117458972786),(1627,1288072926284996630),(1628,9187564043226314096808),(1629,202317723697232),(1630,119860592730187),(1631,65287861012938631364616327),(1632,75264635300050911911919730),(1634,986406525491798130),(1635,75264155635160452833616006),(1636,1117019163639873575),(1637,1085495067438088337),(1638,71032915262005098922950770),(1639,11437373169657520111647),(1640,747734221765796387574675292166),(1642,118207768879242),(1643,109412029908202684592807978),(1644,1116992773346951200),(1647,517973337956999210),(1648,1098993768202395762),(1649,72543223797119520225738892),(1650,1121498024121827481),(1651,9187564044872695849074),(1652,86871888756769),(1653,136355548422176),(1654,8744693534779314937998),(1655,70730646787462470421659686),(1657,896339319089276680710371368990),(1658,517972786523103285),(1659,91284894117785883143143462),(1660,12685107368),(1662,108203325485551235583762470),(1663,1040445877024596103),(1664,886435798775119776134854410298),(1665,1058466873409659027),(1666,8523413693231168536719),(1667,1058466322915647623),(1669,1751932692720738310),(1670,1121530463808970936),(1671,129206509478058),(1672,1085496716705767594),(1673,1085496717511073962),(1674,1751930493697449994),(1675,1085496718316142761),(1677,120906233092572646318964786),(1678,224307486441571),(1679,517946396499173398),(1680,517972784979566618),(1681,132506923532405),(1682,134698295296056),(1684,891425031574052344718489354278),(1685,7748434218219788238904),(1686,767614100285683726121861111835),(1687,10551893411576601034759),(1688,1121531013564604623),(1689,7504788693721075031186426613301288),(1690,129757136420896),(1691,13355951674954057474093),(1692,8195009592078595304595239553302568),(1693,16376357052),(1694,222653185146895),(1695,8634112156672665083962),(1696,950361788171845811),(1697,11142315362309506523184),(1698,132506923434160),(1700,11437526324480443850790),(1701,1918659564041710747663),(1702,1058466323318284403),(1704,1121528813870317781),(1705,132505379938449),(1706,1414189110893436978),(1707,432),(1708,111829881547431942942285874),(1709,1932087675817869326),(1710,14905446625006609326090),(1711,517963990832963606),(1712,91280688606980219370397710),(1713,1116996623853338792),(1714,1639371844329496620),(1715,936862535235256395),(1716,1010270902122921203043815292947),(1718,1010267275345448851108805279782),(1719,10551947481162623221791),(1721,134155586125907),(1722,1085494517682217105),(1723,986374640459923590),(1724,1121528813870096557),(1726,121510599245976),(1727,9187577548526832779416),(1728,1121528812259319953),(1730,1121530462130839705),(1731,136903694655641),(1733,14462706763836066160646),(1734,1116992772810154000),(1737,11142108172536653242382),(1738,1121528813870317752),(1739,12027736552154121953286),(1740,8117346603139205382289),(1741,66498483964537087903039633),(1742,55617266144289887205113992),(1743,3948013091777675517969),(1744,8117382631936224346265),(1745,136903895916658),(1746,65288783476248604570755222),(1748,62871780292669494613074056),(1750,321),(1751,132506923442364),(1752,132506923270320),(1753,1117005969499996217),(1754,1121530463137374361),(1755,103915392925853),(1756,12684951709),(1757,75263491412736369298186390),(1758,129757070459037),(1759,111829881506892948957519927),(1760,7674566190327541407759),(1762,1824007880823758854),(1763,5030572426815351926442546225660040),(1764,124259378307186),(1765,34759827421229969580310534),(1766,515036254908636992201424986248),(1769,13208386729564038815799),(1770,1080992565912535083),(1771,166033839439910),(1772,9187577544676797251736),(1773,104576326557677776622018591),(1774,136903694672053),(1775,8560181065193173598266),(1779,1360118426768850985),(1780,1085496717980680364),(1781,8671005666816961405067),(1783,596757829619378413292138127536),(1785,9150666051479267893455),(1788,1058470170803527819),(1789,1121528813870252205),(1790,1040449725651345550),(1791,1819516375354712104),(1793,8670987641972487307402),(1794,8671005660219421368459),(1795,55616380669045303061651592),(1796,48362825755862776908226697),(1798,120410617389210),(1800,1117025214175805648),(1802,614091105900292572028834799814),(1805,1085481322938507406),(1813,65289853522512868277403784),(1815,7637672709877644050571),(1817,9187564043226314358990),(1818,534854175943384603354314457224),(1819,118761685377159),(1820,12765561280206010277919),(1821,1117025214511497404),(1824,716152614832693382),(1826,8707921659766498492554),(1828,4239479217460481894408915371786376),(1831,4482848325663525781442146834940040),(1832,10604478497),(1833,16926990787607296603275286),(1834,65289927079803932852248712),(1841,8670960620924479029388),(1843,10588822942266880737311),(1845,118208171532426),(1848,12765664862997775466522),(1851,9150638968851158327395),(1852,995415378242396298),(1855,129757137436840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff414e838308fd 0x6fc396861f106a 0x133c0718109021e 0x247434387a10912) (w 0x21842b78d570f62 0x146415083f71042 0x24c01f843b0a5e 0x6240c7818302ba)) (q (w 0x57416040e38a52 0x211c4108113031e 0x15420480e313c2 0x1842150c0930a52) (w 0x251c26384c911ba 0x33a40d087590922 0x24640c781830012 0x624049805513c2))) (q (q (w 0x10245ca81db000a 0x686071852900b6 0x26f42a587871369 0xb0c3d8881112e2) (w 0x68415088051a42 0x6240c7815d1042 0x68604985290812 0x2032150c4771369)) (q (w 0x5020c4c5290312 0x115c1dd815d0542 0x278442381890342 0x38c29480550812) (w 0x2a02ac0931042 0x2702049c0551a06 0xadc06e40e38066 0xa8c03f82928283)))) (q (q (q (w 0x6862368b568313 0x119c2e3815707a1 0x1dec2af85e082af 0x35ca150ca7913f6) (w 0xb064488c830c2e 0xe0e1b1804706c9 0xf465ba830b12b9 0xfde49e87f10b2d)) (q (w 0x231a204cd070125 0xe540db44578aaa 0xe8c1b1446780da 0x355c4788687194a) (w 0x337a236c2c30f62 0x356c52842bf857e 0x2cc413447f8786 0xe4c572862e8167))) (q (q (w 0x131e15885f48913 0xeb2264c4fd1aa1 0xb26164833505ce 0x46228cc9af0d21) (w 0x4040ff41198ce6 0x49c01982fa8a53 0x157e07883b88a5f 0x245a18cc4fd0631)) (q (w 0xd94581824d04a6 0x1c3a1b2cd570d0e 0x1bc1dc456f8ce6 0x39c23382088c5f) (w 0x1c3e0938a4488cf 0x1ca671a8e2b09d9 0x20c2396cca710bd 0x27ea3c3c85f1a42))))) (q (q (q (q (w 0xa40c9478f8f86 0x100c5c94029811e 0x217c22888308f53 0x1ef624d8ce088a3) (w 0x38da3e7c0370949 0x2abc1e747fd8a02 0x20541f082ef04da 0xcbc1068975112a)) (q (w 0x247422182950526 0x246c5288d570e46 0x1f021e7c077001a 0xa8c14f83a506ca) (w 0x17bc2e3861e8f83 0x15ec22c8aa50aee 0xcbc3e08975079e 0x940118077001a))) (q (q (w 0x208441e8d57123a 0x15ec6ef43cf90ca 0xcbc40a897506be 0x8c03b891b0526) (w 0x1ffe6ab891d004a 0xcbc4ba857b11a5 0xf3c3ff829913ba 0x219471b84f3099e)) (q (w 0xe741cd88bf1042 0x254012809d0ffa 0x13bc5e684f0813b 0x27741bd8814879f) (w 0x185c5728af90cba 0x23ec4328927112a 0x1f3c52984f30a02 0xe7400383cf003e)))) (q (q (q (w 0x2740ec81e902f6 0xb6a3e7c1db025e 0x2252142c2851b3a 0x140430b8865124e) (w 0x1ff6529861109e6 0x2a944d689ab0d71 0xea463685bb13ba 0x20f443286390cbe)) (q (w 0x185c26283b903d2 0x1dec52887230772 0x19741928a790f3a 0x11840ac8153034a) (w 0xf5c00f82850ffa 0x7a400381db0776 0x20520d2cca90036 0xcbc3e08895135e))) (q (q (w 0x13cc28088650036 0x5ec3e781a509de 0xe74410800d03d2 0x303c0ec815d0736) (w 0x6960ed812f013a 0x68c4f38c29015d 0x5643948037034e 0x1c571852f197e)) (q (w 0x2740d2803303b2 0x45a0d3c1db025e 0x30408bc0030d26 0x85426789d50626) (w 0x246c45b8043124e 0x20846ab86e1123a 0x2dc21880ae850b 0x34142885c88c3)))))) (q (q (q (q (q (w 0x23ec0ed84610532 0x4fc0dc81a70a02 0x2740d28033073a 0x3042c38cd0834f) (w 0x3754189881505ce 0x354c19788d112ea 0x2c448e86e11326 0x6640378d5713f6)) (q (w 0x1c002818706ae 0x13fc27981d9001a 0x82c1ce88210a02 0x118414c83d7005a) (w 0x2ccc47d81a50066 0x76c04e839b034e 0x14645cf402d825e 0xb446088310586))) (q (q (w 0x69c1eb84f108ee 0x764410839b02ba 0x4bc0ed809d073a 0x7640bd81e6805b) (w 0x2540f5409d83b6 0xf3c016809d030f 0x276003812f07ae 0x214c65e874b0a25)) (q (w 0x69e2628b3e834b 0x303c0d2c1a510bd 0xd5c23b815d03aa 0x4bc1eb84f1092e) (w 0x61c0ec409d813a 0xb409781db013a 0x61e0168186813b 0xe6c1ce87871041)))) (q (q (q (w 0x4bc0c381d902ba 0xb40f541d583b6 0x2f9445a8410850b 0xa140f3817b079e) (w 0xe6c60781d5089a 0x76c2ac818703b2 0xb40978007000a 0x144c4294187813a)) (q (w 0x1bc61584f108ee 0x141f48be50822 0x5ec528873f02ba 0x303c0ec802d03ce) (w 0x7560ed812f012a 0x17a42ab8a2d0c91 0x82415a86250b8e 0x2d421c803504fa))) (q (q (w 0xee403785090162 0x79c0bd801b013a 0x76c60781d9005a 0x13c425c81d5012a) (w 0xd6097818709de 0x98c13b820715b1 0x1bc21781a50b6a 0x12e401a8d5308de)) (q (w 0x1427784f108ee 0x79c0bd801b02ba 0x303c0ec802d0736 0x61c097809503b6) (w 0xdec396403583aa 0x1c7c1318ad90b6a 0x1bc217846104fa 0x79c0ed846f076e))))) (q (q (q (q (w 0x3ec60e409d9062 0xc3c48a828f0512 0x130c30882b712aa 0x123418c8a530fae) (w 0x27207dcd570dc2 0xee403780b11aa6 0x75401a801f01f6 0x79c418817b0036)) (q (w 0x2084607815d0fc2 0x2541ce839b03b2 0xb4097800503b6 0x7e01681eb030e) (w 0xc7446680e311f5 0x2d2c00f81db0e6e 0x7c7288531198a 0xd600f8b26805b))) (q (q (w 0x10e42dd8a5910b9 0x8c56d85770a3a 0x3f41044095804a 0x218422682b10c3e) (w 0x142bb80950ab2 0x1dec0128023024e 0x147421c827f14f2 0x21946ab891d15b6)) (q (w 0xa640c2802d0a02 0x2e401a80b100ee 0x76c72888fb00de 0x7c466831d0066) (w 0xb42f48bfa805b 0xd456d851d0872 0x1bc05880b90a02 0xcc0ed8e5111f6)))) (q (q (q (w 0xb600f88cd063a 0x114204ac01f156d 0xb40d980951422 0x2c405c80770532) (w 0xd40ed88fb00de 0xc7446680331ca2 0x8f462c402d803e 0x2c201ac0b90366)) (q (w 0x3c431780959c6e 0x49c019802d02a6 0x76c18e8e51119a 0xcc04a402d803e) (w 0xc7400f88cd03b6 0x7c18e4095803e 0x54c078862e813b 0x27409388cd0066))) (q (q (w 0x394400f81db012a 0x358c0db4095803e 0x82407780fd0e1e 0x140409380e10562) (w 0x1bc0ed80330172 0x2544668e5111f6 0x16dc228409d803e 0x9ec19182630c16)) (q (w 0xe640cd80cb006a 0x8c03b8007000a 0x2c405c871f0532 0x2334728806f03b6) (w 0x232455f8830806b 0x217c6ab8605123a 0x89442e83570aea 0x2745fd80351042))))))) (q (q (q (q (q (q (w 0x1c56d8767017a 0x1dc2808127005a 0x2e414c80250046 0x76c01980b1012e) (w 0x233472888fb00de 0x7c18e801f012a 0xb600f88cc804b 0x7c01680330639)) (q (w 0x82413d8c70805b 0x11842978159047a 0x54c0788e370772 0x394418e802d024e) (w 0x7c0ed88cd004a 0x1c52983b9017a 0x49c0a980f1115a 0x394418e802d03b6))) (q (q (w 0xb6012801f119a 0x23ec2178b470cb1 0x7c012831d005a 0x29e43ce8636806b) (w 0x13cc10f85750af6 0xc74016850110ca 0xf5c2788605003e 0xe54104889b10ba)) (q (w 0xd430b83010c62 0x219427981271ca2 0x13fc6a988610a02 0x94466831d005a) (w 0x23ec5a38c71003e 0x7c18e802d004a 0x12640bf8b44803f 0x1bc400540259ca2)))) (q (q (q (w 0xb6728801f004a 0x14dc30384030abd 0xc7400f80250016 0x112a012c02d1ca2) (w 0x7c005402d8256 0x2d8a01ac025005a 0x347a04ac1db0246 0x7ac1a180f7065a)) (q (w 0xe7441080630fc2 0x9401a80951062 0x48c72081d8806b 0x7c01a81e703d2) (w 0x65c01281db005a 0x1ef2012c01f004a 0x258c4328b9f1a4a 0x208457184f30a02))) (q (q (w 0xe0406c815d073a 0x20c401281990ff2 0xd5c4b6402d83ce 0xe046538b9f10be) (w 0x7c00587f90eba 0x7cc41081e70246 0x20c4012802d073a 0xb60f3812303d2)) (q (w 0x33b401ac5d119c5 0x1cb204ac3b90872 0x2541dc842f0b6a 0x20840128b9f0a7a) (w 0x13c02e815d073a 0xb404881d900b6 0x76c0f3812303d2 0x13e41887f90702))))) (q (q (q (q (w 0xe040278b9f1951 0x764410815d0ff2 0x48c0168091073a 0x76c0f3883103d2) (w 0x13e0f8800a805b 0x1f0c00c405b9cd6 0x102c03089e10496 0x26402d817900ca)) (q (w 0xb4418839d003e 0x3cc2aa8a5c812b 0x347c00d88c5091a 0x3dc09187e1065a) (w 0x20c41ce88210686 0xb743e3409783b6 0x1dfc29081b101ba 0x16c0bb848f01da))) (q (q (w 0x7c04b8e6b0016 0x1e3a04bc1db073a 0x1844f08c350496 0x574032840b1756) (w 0x25c04c809500b6 0xb41ce8025003e 0x19142798192812b 0xc6446288650aae)) (q (w 0x843f0832d1a3e 0x16c1a180f70246 0xe74410801f0132 0x16e01680951062) (w 0x184132827500cd 0xd0c04880650246 0xadc428406782f2 0x1dfc0d880dd06f6)))) (q (q (q (w 0x2c0bb848f01da 0x16c20780671cd6 0x76c418809510be 0xedc0168025003e) (w 0x7c1a1804e80b7 0x5e4455404f8132 0x2460bb86da80cf 0x355c37086870501)) (q (w 0x142406688d8812b 0x2445d9849b035e 0x27602d83b8812f 0x1bc04a801b012d) (w 0x2c05d8177013a 0x9400f8343009e 0xb4418839d1042 0x347c00d404f83b6))) (q (q (w 0x25445d83b8812b 0x75c3f08067065a 0x13c07b81231cd6 0xe74410805b1062) (w 0x13e016802503b6 0x28202dc1791c5d 0x2c00f81db02ee 0x19e0f58123003e)) (q (w 0x172c2e889dd08a1 0x7ac09181d900ee 0x76c027806702f2 0x13a44c34095805a) (w 0x13cc44a8d8d123e 0x247422183bb09de 0x185c5288d570e46 0x20f41ff8b3710ca)))))) (q (q (q (q (q (w 0x16d403b839d1042 0x10e4239845900ae 0x7640268059012a 0x7ac09181db02f2) (w 0x13c0168ae500ce 0x296c1cb89b6812f 0x10e42398b37012e 0xbfc02c8009012a)) (q (w 0x76402681af0366 0x9457281eb0246 0x76c027806702f2 0x6bc07883b9005a) (w 0x19c0bc81d9009a 0x2b940f5812303b6 0xee2033c02d009e 0x7c0ed84ed05f2))) (q (q (w 0x277204ac8fb0246 0x114a04bc2990be6 0x23dc42e8097044a 0x24421584370862) (w 0xe7441080950016 0x48c572806700b6 0x76c016804f03d6 0xe8c68f402d803e)) (q (w 0x1b6c252404f973e 0x16e1db842d0862 0x129452d83b71391 0x395406c8e0880cf) (w 0x19e03383568123 0x1c7449c8db9178d 0x19c42f89ab07de 0x2b94048800b00ca)))) (q (q (q (w 0x76c23b84e116ca 0x214c4668e5108b2 0xf6c1dd883d004a 0xb418e8129003e) (w 0x214c22c85dc80cf 0x2561dd883d004a 0x25442f8aed06ad 0x27ac47d8501085e)) (q (w 0xc74094806709da 0x19e00f83db005a 0x16e02d80d90949 0xe7a04ac50111e5) (w 0x14fa033c067005a 0x2184334887d074e 0x140443284f310ba 0x18144504097863a))) (q (q (w 0x13c402d80970cb2 0x1404728845903b6 0x13fc4668d53168e 0x16e18e88fb085e) (w 0x2fd440a82991559 0x6540d7832f06f6 0x4a408f814b1042 0x940ed805b029a)) (q (w 0x140443280671ca2 0xc7447d8431168e 0x2bd41cf405b805a 0x19c016805b063a) (w 0x19e311861080b7 0x64c42781931711 0x11a423588ad11f6 0x1164016831d119a))))) (q (q (q (q (w 0x16ec2fb405b80b6 0x36405481ae812f 0x114c1a980e71caa 0x38e4289852b07d2) (w 0x13b4406847702e2 0x7c0ed839f0252 0x20c4728805b119a 0x1cfc016802510a6)) (q (w 0x2994575409d94a2 0x337c173820f06fe 0xda444c8ca70a9a 0x23d442f8af304aa) (w 0x5c43d887a111de 0x29940ab88608143 0x2841fe844d0a96 0x20c453f880d0776))) (q (q (w 0x2c20b802510a6 0xee402d88cd00d2 0x1ec43d0801f09fe 0xb404e885d10ca) (w 0x92c2a585b68143 0x1dc1dd86cb0ad2 0x1ec43d088851762 0x37044c240a9842a)) (q (w 0x854054885f1a86 0x355c48e80a11042 0x1bc42e883103b6 0x16c46684ff0772) (w 0x286016809d1ca2 0x39c06c8ae5035d 0x2840a389130016 0x13fc72883b900de)))) (q (q (q (w 0x233400f81db013a 0x276016831d005a 0x1c2a050c02d0639 0x17fc30d86190cfe) (w 0x2bd441082c30422 0x16fc53283bb077e 0x1ec43d0854d0b7a 0xf6c04884ea8153)) (q (w 0x2a24202800b19aa 0x394400f81db0b62 0x2a42d04091919a 0x1cd2054c54d07de) (w 0x18e425984fb0d62 0xe9c22d845d0cd2 0x2442dd8a590bbe 0x133c2be80a910be))) (q (q (w 0x21944298559027e 0x273453c879d0ef6 0x20f442e88ef1302 0xb404e80a11062) (w 0x1662048c861004a 0x15341f785a10b76 0x11f457c8ac710be 0x23bc4e688530ab2)) (q (w 0x335a054c83d10ba 0x214c418885f04aa 0x172c51540bd907a 0x13fc47d8ae5017a) (w 0x23bc4e680a90122 0xb40128e5110ba 0x246050809d00b6 0x398a054c11f12d9)))))))) (q (q (q (q (q (q (q (w 0x1dbc40640bd880a 0x1cfc47d80bd10be 0x31ec466806514a2 0x6c02d898308ee) (w 0x20f401288531062 0x27405080a90016 0xb40488e51003e 0x2c414c8224817b)) (q (w 0x37603281490172 0x38605880391b71 0x38e0d781b717ea 0x2f4094882101ba) (w 0x233442e800b00ca 0x394402d801f03b6 0x2a4012801b005a 0x24604e80a10122))) (q (q (w 0x347c1928a8f14b9 0x2f9c07b81291042 0x260a04ec501003e 0x27408f8959093e) (w 0x27618e8501003e 0x13b41dc80d91b35 0x28608f80e712b2 0x13bc52d83bb03c1)) (q (w 0x36e40ca40bd89da 0x1e8405e814901bb 0x217c01c854d0f62 0x2840058bab1b52) (w 0x2334728801f013a 0x11f418e850110ba 0x16c04881db1062 0x11f44798025005a)))) (q (q (q (w 0x244016831d0a02 0xa0c05180348123 0x152201ac01f03b6 0xd421c83e91882) (w 0x214c278883d0776 0x6bc0db80d917a6 0x76c1dc8ae500de 0x2402d802d004a)) (q (w 0x39c0488959023e 0xb4728802d119a 0x276016847c806b 0x6dc27680f10949) (w 0x2e7c027837b01ee 0x36e40d940a183b6 0xc441080a102ba 0x20c401281db17ae))) (q (q (w 0x7c01a800b00ca 0x24404e88cd1ca2 0x5408b4031805a 0x2344652817102e6) (w 0x2084161832f0142 0xfc418813f099e 0x7c01a800b00ca 0x1b8404e88cd1ca2)) (q (w 0xb401288531aae 0x129407880dc802b 0x76c0948b6509da 0xd44668e51004a) (w 0x2192050c09d005a 0x560508031002a 0x9402d81db01c5 0x7c01a800b00ca))))) (q (q (q (q (w 0x27401688cd1ca2 0x15c5ca84508063 0x2c414c807700b2 0x16c0ed81490172) (w 0xd400580650122 0xc400a88cd003e 0x56200ac02d1ca2 0x36e401c80b9047a)) (q (w 0x19402d81db002a 0x233400f80350016 0x317200ac02d1ca2 0xe410483b904fe) (w 0x306c5fa80b1016a 0xc407780f1002a 0x23340058065013a 0x9400f81db1ca2))) (q (q (w 0x5601a805b005a 0x306c0db8bf5029d 0x2b944668e5103b6 0x2c032802500b6) (w 0x2334728801f006a 0x217a018c02d002a 0x10e42dd85cb138e 0x20c447789cd08fa)) (q (w 0x20f44668e5100ca 0x214c02d835300b2 0x2c27f83b9004a 0xb400a801f006a) (w 0x2c032803101c2 0x76c01a8e51119a 0xc7402d802d003e 0x6140314015805a)))) (q (q (q (w 0x6ca012c0151ca2 0x6043b980650036 0x1fa2016c01503b6 0x2c467817d01ce) (w 0x394418e8015003e 0x941c8802c8063 0x547288031119a 0xb6728831d0276)) (q (w 0x6c01ac3911835 0x7c030835300b7 0x1940c080250012 0x394400a88cd0062) (w 0x3bc1c481ac80c7 0x3c4456805a8123 0x144058823d1c92 0x97402b82090072))) (q (q (w 0x23340328091004a 0xc7472880310302 0x392202dc1db002a 0x2f2411e88ad01e2) (w 0x27601c80b1015e 0xe340d6806b0abd 0x18c02c809d0412 0x194016809100b6)) (q (w 0x76c01280310302 0x2334728831d002a 0xb616f8378804b 0x60412e80318732) (w 0x1b41c689f90016 0x5400f81db040e 0x944668e51063a 0x54048803080b3)))))) (q (q (q (q (q (w 0x24012839103b6 0x5418e8e510302 0xee42168034804b 0x2c411e8e4901e2) (w 0xe4012805700a2 0x76c0c080910412 0x2334728831d002a 0x8f4727402580b2)) (q (w 0x6bc10480391876 0x5f408f80e70122 0x7c0ed80250016 0x2334728831d002a) (w 0xb4c074402580b2 0x47c01c83b90412 0x1bc0058c3d02fa 0x233402c802500ca))) (q (q (w 0x7c0ed831d1ca2 0x5600a839b002a 0x7e19289630c9d 0x27ba012c24108c1) (w 0xbcc0d640318b96 0x82406b8956806b 0x14600580cd059e 0x27ec1a0804111cd)) (q (w 0x355c48e8a790dea 0x16615286b480af 0x16e277810509e1 0x18e11a86810f61) (w 0x319c126830906c5 0xe8c60e808b0cee 0x24741d3832b064e 0x2574569894480d7)))) (q (q (q (w 0x24a435e83cc80db 0x2760b5895c8123 0x28600880131131 0x2c602380490e49) (w 0x23ca05ec22d1bcd 0x152c54140cd9246 0x3761bf86b681b3 0x214a070c5550dd1)) (q (w 0xd346d240e3911a 0x18f44498aa281d3 0x44c06740ed8af6 0x3be38482ec819f) (w 0x1bca078c6731b15 0x2944342882101c6 0x44c41040f3908e 0x18a41c98bb881f7))) (q (q (w 0x45e3cd8800820b 0xb5c08e817f1645 0x172c5b4411f893a 0x399c2a341299686) (w 0x4be2e28ae68257 0xe541d789f30411 0x4fe097837b0726 0x262a0a4c1fd1cfd)) (q (w 0x348c527414b81c6 0x217c33e87510a9e 0x1dbc1f881110a56 0x120421e882d1c72) (w 0x52c00a88471062 0x1a1447789390aba 0x5364298a510e62 0x3840a7c65710bd))))) (q (q (q (q (w 0x5c400a88470876 0x214c0a6814b1062 0xcc06a813c8297 0x1a5206ac15b02aa) (w 0x2e14738413d80ee 0x23c4238c150216 0x3dc03b8081010e 0x294435188c30e7e)) (q (w 0x1674418814d82e2 0x36a0a9c14b107a 0x34f41008c170676 0x329c16382bd06fe) (w 0x355c461868706d2 0x20ac40388451082 0x114a0b9c14b0372 0x211c73883e9141a))) (q (q (w 0x3dc03b807b011e 0x23bc35188c31272 0x54c0b9883102e2 0x21140e9881a82a7) (w 0xa9c5d3842882e7 0x4f446141778326 0x291c5ea413d8d46 0x31ac1044179891a)) (q (w 0x20f20c0c1fd02f7 0x2cc46d741878296 0x2a2a0cac3e70aaa 0xe0465341978f12) (w 0x6660b8885f0ff2 0xcec4be419b95ca 0x20c40ca8198834b 0x954156419982a6)))) (q (q (q (w 0xee464d837b08c6 0x35d42fa8ab10532 0x66424481fd0412 0x6e441881710336) (w 0x6660a98187032a 0x19741bd8ca70559 0x11ac46b86270336 0x6e441881710332)) (q (w 0x54e0a98187032a 0x54c0c3c1b9073d 0x82c076415390a6 0x64c3648b7f09e6) (w 0x5262e2814881db 0xe942898ba31191 0x355c653873f123a 0x38c0a4885f14a2))) (q (q (w 0x11ac6ba883108fa 0x23340a5883d1012 0x211c42984810372 0x6020cac153002a) (w 0x23344048d7508fa 0x54c41e81950372 0x262c41e414b8296 0x606429817102a7)) (q (w 0x345433b41959062 0x66e12a86b68333 0xa940a6833706fe 0x1bf448e88b912ca) (w 0xc1c21d855d1aae 0x6540a5886510c2 0x20c20a6c8531062 0x5340ca80f3027a))))))) (q (q (q (q (q (q (w 0x52c43040f390a6 0x31046b0869c827b 0xe8c1d38b75056e 0x22c448e81b9064a) (w 0x3474301414d9aae 0xa4c088835b0cfa 0x3104152869d132a 0x211c2ae81b9029a)) (q (w 0x355c458891d0dfa 0x44c02741ad802a 0x1dbc1f881ad1042 0x1cc439f8981087a) (w 0x355c52888ef1162 0x20c442980e30902 0x3cc00a8847107a 0x13d4048404f827a))) (q (q (w 0x357c0e483df0026 0x355c458869d026a 0x294439f85130832 0xfe2009cc150902) (w 0x42c46482930096 0xa9400981bf0222 0x247439f85130832 0x15746ab8a51182a)) (q (w 0x10ec00a88470902 0x38c43088651062 0x13c079814b10a6 0x230c03b80288027) (w 0x42c0d288648097 0x20407b8357108e 0x1a8c175837f010e 0x20c43ab87ab1186)))) (q (q (q (w 0xdfc1be8000809f 0xda415289fb017a 0x1a1c4c989651172 0x21bc6ab86fd123a) (w 0x25f2048c3070aba 0x3dc04788470216 0xcdc19d837f00ee 0x178c04380810d46)) (q (w 0x2443ab87ab054a 0x52c430804f1062 0x66a027c1950026 0xdfc1be8757054a) (w 0x355c37e891d12ca 0x13e02788528123 0x12e3ab804b0fad 0x211c41081130d45))) (q (q (w 0x13c0ca813d0096 0x2d6440f404b9062 0x13c025885b10b2 0x14208404b8296) (w 0x92c6668b950b6e 0x247414a82930416 0x2184152808d1aae 0x13e00a8555107a)) (q (w 0x54423814f1079 0x52c418804f02e2 0x13e429804b0026 0x1354481855f0489) (w 0x92c2e6893481e7 0x82c10e8dd70412 0x1a4701413d85a2 0x4f4079414f88d2))))) (q (q (q (q (w 0x21846ab891d029e 0x52c2aa831d119a 0x4c0dc8e5103b6 0x119209ec04f0096) (w 0x14fc2de84f709ea 0x42c388d512ea 0x641d1837f06fa 0xa9412a8c89194e)) (q (w 0x38c42f8a790ef6 0x1574418886510c2 0x4c00a88470296 0xc1c21d804b03ca) (w 0x245a009c13d009e 0x2654040820d06fe 0x1bf43708ccf0022 0x249c6218d57122a))) (q (q (w 0x44c418886101c6 0x4c00a88471042 0x311a009c04b0296 0x2c141dc8b9b097a) (w 0x66415898b02ba 0x5740e2828b1605 0x12f41bd85230f1a 0x248c1dc89b10cbe)) (q (w 0x355c4588b050b8a 0x82200cc0130032 0x162025caa91a2e 0x4f6430804f811a) (w 0x20f20a5cb591041 0x6600c814f827a 0x4f400c868d0025 0x17247224019907a)))) (q (q (q (w 0x15420385c5173a 0x6b600c8013034b 0x1b3c5f48d770ff1 0x1643d580770702) (w 0x101c0d6883110c2 0x6b6009801900aa 0x6ce5ce89230811 0xcca0eac14b10c1)) (q (w 0x660098019035a 0x2a6a0d6c20b1bad 0x11dc09a84db09ea 0x5740b681690a46) (w 0x294439886850d3a 0x2c5c23e814883af 0x6e44668e51063a 0x116c59541498032))) (q (q (w 0x1a1434e81d702ba 0x25d20ebca510e46 0x864301858709a6 0x1d3c35d835b0a9e) (w 0x4440a6867b0756 0x94c0eb81bb0216 0x31041528293052a 0x1bd44b8891d164e)) (q (w 0x218453c87b11aae 0x16742ae83070292 0x219441888470026 0x640dc883d002a) (w 0x249c0898d1e8293 0x211c0a4814d9042 0x52600c80151062 0x840ddc033006d)))))) (q (q (q (q (q (w 0x14c444f809315ae 0x76c0098149080e 0x2334728831d002a 0x3ca0a4c1b90032) (w 0x75e2aa82211472 0x300c10f8aff1b8d 0x28e426a80f318ea 0x1a340eb84570aaa)) (q (w 0x27c4592800b0066 0xc740ed8013164e 0x640dc88cd1ca2 0x21244c540198292) (w 0x14dc418883d0293 0x4c0dc8b270026 0xa6c01f897c83af 0x1e34110800b053e))) (q (q (w 0x3dc08581110646 0xb8c17e861306f6 0x211c098865d10e6 0x4c2458493097a) (w 0x4c5828a290772 0x822098c1d70032 0x4c40f0c1fd0912 0x75c00c855b1482)) (q (w 0x2c142738a288263 0x7c6098866483cb 0x640eb81e50025 0x11c40fa80d483cb) (w 0x1f5c10482990bea 0xdec01e878d064a 0x12e425e84890cba 0x7f45148ac3097e)))) (q (q (q (w 0x4c40f881e5160a 0x75c00c80130372 0x4c6620805881ab 0x78206ac0d5029d) (w 0x211a0f0c55b1482 0x54418814d829a 0x7c6152845083cb 0x7940f08861011a)) (q (w 0x75c06a8e51107a 0x329a06ac0190372 0x16940ae85bb140e 0x308c24983e9188e) (w 0x264c0ebc9230772 0x4b443788391602 0x1542ad8a710016 0x6400988ef139a))) (q (q (w 0x2dfc2c8834483c3 0x846128836283e7 0x44195897b06fe 0x1bcc2a38a8502da) (w 0x1a1c0f98847019e 0x355c161868511e2 0x7844148a510f62 0x642ad883910de)) (q (w 0x154096800a83c3 0x9540eb412d94e2 0x29c4005812d1602 0x156c418885f00aa) (w 0x35447789cd0026 0xcbc076412d8032 0x20c40a680ed9042 0x642ad81e1025a))))) (q (q (q (q (w 0x66c42f412d81aa 0x1eac175883106fe 0xc1c4308757054a 0x4b46ab891d0aba) (w 0xb0c542414d8032 0x5344188821124e 0x37cc42387b111e2 0x35400c855b025a)) (q (w 0x5fc4458e0c825b 0x21442498140829b 0x6bc1bd806f0772 0x76c08e847d0362) (w 0xc74073885f1062 0x11ac67f800b02fe 0x7947288055119a 0x640dc80d50026))) (q (q (w 0x6f46534141825a 0xa940d888c906f6 0xac00580e702fe 0x355c0f28b27123a) (w 0x394442f814110c2 0x4b40ed831d1062 0x35402a80190372 0x2c140a640d58026)) (q (w 0x5061bd8ca6825b 0x2345ff8c910ca5 0x28ca0a6c4971246 0x6be02a84971892) (w 0x58c1c083d111bd 0x20f20ebca790dea 0x3540098019029a 0x1f8458b87c8829b)))) (q (q (q (w 0x7f419e8c9d0412 0x1fe40f0c53718d6 0x211c41e898b02c6 0x219406a8013029a) (w 0x6e4098414d9062 0x5360a6814e8263 0x417187530411 0xe9414f829b10a2)) (q (w 0x2c5c6208451130a 0x355c48e83070aba 0x218462081f08003 0x3944466885f0002) (w 0x6e40a6831d1062 0x70a000c0d50032 0x44c23a414d821e 0x7c60e8884683cb))) (q (q (w 0x183a000c001030d 0x58c5ec41f38a96 0x1a1c0f087f904aa 0x4c0d788471aae) (w 0x4418801910be 0x21820d7c0d510ca 0x217c41880918122 0xc1c00c855d035e)) (q (w 0xac08f800a835f 0x6e40d7831d1ca2 0x4c000805501aa 0x28cc07b8644823f) (w 0x208424b84f3065e 0x79442341af8326 0x44188821035e 0x4c06a8865023e))))))))) (q (q (q (q (q (q (q (q (w 0x33fc58588ac83c3 0x245459282b70016 0x20840898927164e 0x544238e51119a) (w 0x402a811f03c2 0x60dc801301aa 0x4e422804f10e1 0x7141a08d0b1821)) (q (w 0x3562f38852809f 0x47e4c58a19194d 0x1a1442b8d6f1081 0x22439d41e194a2) (w 0x230c64786e50b42 0x32f441e80d5161e 0x7844a7885301c6 0x27342ac86e90bb6))) (q (q (w 0x356418800111de 0x2f7a0f0c3810f75 0x47a0f2c0010ab2 0x5240dc88410fea) (w 0x13a08fc1e51062 0x310467a8985042e 0x28a423b885f10ba 0x1bd40dc811f0a6e)) (q (w 0x2474528868514f2 0x2c140f288311aae 0x74a027c00101aa 0x1b9439d40d59b5a) (w 0x230c00787250b42 0x168453e84210d46 0x11ac6cf87c8823f 0x273408f83e908a6)))) (q (q (q (w 0x230c477873f00ee 0x253c429885f14a2 0x79402780010bb6 0xfa40c8404f9062) (w 0x223c3fc411f8a6a 0x170a0a4c15d02c6 0x1c941bf841b0eea 0x9546538c551a7a)) (q (w 0x176c08f88470216 0x257447789cd10be 0x5245288685038a 0x1ec44778971139a) (w 0x13c582894f10be 0x13e00081e51062 0x376c08584191841 0xc8a08fc00f182a))) (q (q (w 0xc942dd896b05ee 0x2a54105837b0cce 0xeec4a587ab0eae 0x1e8453c877b00b6) (w 0x211c0a580770f62 0x230c35180f7023e 0x38c432885d10c2 0x1cfc0c0843b10a6)) (q (w 0x1674027800114a2 0x1904009405b9062 0x70423f411f8ab2 0x149423b83e9026a) (w 0x58c3fc85371c1a 0x53a0a5c3c302ba 0x14dc204414f809e 0x177c0f084590ff2))))) (q (q (q (q (w 0x16c42dc85bb0496 0x15f43bd814f080e 0x20c442e886114f2 0x13c0008559023e) (w 0xb1c473405b80b6 0xda404085bf06fa 0x230c67e8a950f56 0x20c4432885d10c2)) (q (w 0x29e43bd885310be 0x355c34387b10f42 0x47e000804f00b6 0x208a0a7c19b10cd) (w 0x1c5a0c0c86916b2 0x83c392837d0102 0x1dec54a82550f56 0x2d7c410419194f2))) (q (q (w 0x4c421d81908337 0x21840a48cfd038a 0x217c418886510ba 0x273408f850b129e) (w 0x23bc34287a112e2 0x13c02d8a510f62 0x239c3c1404f8002 0x168c6b2872480b7)) (q (w 0x1ddc3cc84af06b6 0x25c41be837f0cfe 0x8a40d0411f8f62 0xf406d811f045e) (w 0x11433d41318a9a 0x25740e28725001e 0x12bc163835d06b6 0xdfc33f82010f32)))) (q (q (q (w 0x25c4528868506fa 0x9cc3ad41918f62 0xe8452c85e503c3 0x7962be83370676) (w 0x1dec2ce87ab0eae 0xdfc02b421794f2 0x74c2ab421986fa 0x1fe210ec8210c76)) (q (w 0x235c70842259c1a 0x1c8c2a2883d0453 0x14941f4885d14a2 0x125c24888470dce) (w 0x5740278001044a 0x8b6071883102c6 0x1eac15282550431 0x52c41e840710be))) (q (q (w 0x14940b4886110ba 0x40ae81630dce 0x8940278497108e 0x38c418815d02c6) (w 0x44c0f84219845a 0x1e6430e41f181ee 0x29dc114422d8cfe 0x154c11542298aae)) (q (w 0xdfc3a788e719a2 0x1d5c0408d3d06fa 0x1e842ce82a50f56 0x8d66ab891d0f62) (w 0x55c5db81790771 0x11ac2cc41798452 0xf72120c5c50f92 0x1e942298415000a)))))) (q (q (q (q (q (w 0x9043e4846b1c2a 0x1a140e2860d00ee 0x61c0a9817914a2 0x16620bcc001009e) (w 0x79441f41878b8a 0x31344c589651172 0x29e43bd86f50372 0x218410b885c8483)) (q (w 0xdfc19d86d0842f 0x1eac3ab8c8906fa 0x85c430830710be 0xdfc19d8d4a842f) (w 0x9163d5875706fa 0x13c000821712b9 0x864418886502f2 0x219410c817903aa))) (q (q (w 0x1ba406c88e282f3 0x143c3138e1083ab 0x2ae055800a842f 0x322465386d50595) (w 0x94e43782519a7a 0x11ac10b84911c21 0x2944342860d0f92 0x54e0a981a50aae)) (q (w 0x7142ce82410025 0x2dd2009ca510d0a 0x26a45b782b7140e 0x248c00985570826) (w 0x74424b89b500ba 0x174055895d01ee 0x125c0e880d1136a 0x71403b895d01ee)))) (q (q (q (w 0x2182009ca510d0a 0x94a02ec85d046a 0x94443640ab860e 0x42c02e80ab048a) (w 0x7140078013108e 0x54c528895d0d0a 0x13c0008831060e 0x19a2009c1790432)) (q (w 0x283c41b805d89e6 0x247c0898847043a 0x441c88331032 0x155a055c0f7009e) (w 0x18ec39b83b90802 0x211c3f585370276 0x75c08981011002 0x138c1dc413b9052))) (q (q (w 0xdec44484010b52 0x1f642ab8923136a 0x18ec0e88a0f01a2 0x4ec0cd84971042) (w 0x13c0bc81b90156 0x1dc07b8a790dea 0x25745288685038a 0x4e10c80010026)) (q (w 0x1c02027ccb5030d 0xf0c21e80750222 0x1cc439186850f6a 0x1132055ca510e7e) (w 0x34646680151c0a 0x19bc05081110391 0x11ec163852d0e82 0x217c4a78d590a86))))) (q (q (q (q (w 0x1064055883d01a2 0x1cfc4b88e7107d2 0x29443d88c150d0a 0x442e855903be) (w 0x12040dc88651062 0x38c0098015108e 0xfbc23f40ab90a6 0x75405b885f00ee)) (q (w 0x20f41e187b10f42 0x189c4d8885e81a3 0x34422c8d530e2a 0x31ac10482b10072) (w 0x211c0ed847d03fa 0xc744298e51002a 0x1c9a068c83d119a 0x22404187af09ee))) (q (q (w 0x211c289847f037e 0x6e4068413b802a 0xfac3888a9c81a3 0x1e744a2843508f2) (w 0x1d3c528873f14f2 0x320a0a9c7050f2a 0x292c09d87110a1a 0x1cc4391874f02a6)) (q (w 0x211c1e18a510e7e 0x292c09d4153802a 0x211c1e1854107de 0x54c2a9413b802a) (w 0x21842be8a650276 0x211c41e83c301a2 0x1cfc3918853002a 0x3463d887a114a2)))) (q (q (q (w 0x31ac10489cb1575 0x5423e81fd0f4a 0x1dc0e4413b88d6 0x54e1dd84d708aa) (w 0x344466813b1ca1 0x4ee0dc885d10ca 0x5e61d9841d1165 0x1bfc38184f71539)) (q (w 0x5e40cdc52d0e86 0x15f42898435095a 0x69651e8a6482f3 0x174266415382a6) (w 0x17945728627074e 0x11dc0a98459115a 0x1762be8015108e 0x54e22783bb0349))) (q (q (w 0xe9c45984f70cd1 0x116445685e50952 0xfa402e894502a6 0x211c2ce8e0502f2) (w 0x1e743bd81df002a 0x294439f868514f2 0x1762be87b10f42 0x54e29683b50e89)) (q (w 0x66c2de841d0bbd 0x1dec2898435095a 0x294439f8a790f3a 0x1c9c008894a82f3) (w 0x134c27b84d10392 0x224430b850e8337 0x54a0cdc4770336 0x54a0d2c4f709ea))))))) (q (q (q (q (q (q (w 0x22440e384b50782 0xfd40cd8945034a 0x155c42f817907da 0x39440ef884700ba) (w 0x29e43ce88cd063a 0x1e8452887310d0a 0x21942be80150f62 0x6e4009800110ba)) (q (w 0x2ac068813b10c2 0x2194000885d10a6 0x166a02ec01301c6 0x2ae00a884709ee) (w 0xe401080370771 0x1494104883d07f6 0x2d146d08d990296 0x5442381db0dce))) (q (q (w 0x6e44668e51063a 0x8642e81df02ba 0x2a068c6850d39 0x147c01b81830066) (w 0xfa456b85251846 0x34407b81bf08fe 0x394418e8a5103b6 0x1b9c4188021119a)) (q (w 0x217441e805d03be 0x5442381b90002 0x6a46d740378026 0x2dc0578a29168a) (w 0x72426f807708ee 0x1a1400a88470372 0x2be0ed86cd0e62 0x212c29281a302a1)))) (q (q (q (w 0x208422c83e9068e 0x6fc0898c0908fe 0xe415880af01ee 0x7f401b8c6b0412) (w 0xc74528872303b6 0x20c401088cd1ca2 0xf0c02e81df0dce 0x6e4000885d107a)) (q (w 0xde0098015108e 0x372c2fd845b0ebd 0x72469784df0106 0x1e743bd8015108e) (w 0x2944398868514f2 0x6ec00540838156 0xfa456b8c230a3e 0x20c07b81bf08fe))) (q (q (w 0xc740ed894f13e2 0x77c37388cd1ca2 0x1ec43d08a650afa 0x211c0dc885d0786) (w 0x16742a94083802a 0x27043888a290e9e 0x2c21f803308b6 0x2d1428f818307d2)) (q (w 0x1ebc26f807708ee 0x1c8c34281db0392 0x233418e8a510e62 0xf0c3d887a114ca) (w 0x39445928015108e 0xfcc2a940ab8372 0x1c443c5874f0cfa 0x11fc22d82c109ea))))) (q (q (q (q (w 0x6fc088810b1812 0x29942a580830156 0x20f41e1803710c2 0x1c8c53c879d108e) (w 0x1ec43d08a510e62 0x84432885d002a 0x77c37380011062 0x119a010c05d0026)) (q (w 0x4746d08151068e 0x2c0bf80e71c12 0x394418e81db0056 0x333a015c055119a) (w 0x208449380378f86 0x211c37380210056 0x543d888f103be 0x4009805d0372))) (q (q (w 0x1e341bd873c8003 0x354a009c9a10532 0x17144718bed0c56 0x8245a88cb88043) (w 0xae2c78dfb098e 0xac6a984c914dd 0xd34324402b8b1e 0x2b94614405d8c4a)) (q (w 0x2ae15583b08107 0x2aa04ac01b0129 0x2240a640ab8656 0xc459f88f28113) (w 0x2de0388208815f 0x327a068c401167d 0x13845a641118442 0x4ee1dd89230ca6)))) (q (q (q (w 0x18846d18bdd0411 0x4ec2b8414d9572 0x156c719413b8ab6 0x2d220a8c58f0026) (w 0x172c6284179881a 0x8220bfcb3f0c7e 0x24bc6ee800b02f2 0x164c491817f1682)) (q (w 0x24bc0688c2282f3 0x100426a80cc81a3 0x15545358a6d1872 0x66e0c187a882ff) (w 0x269c6f482751b61 0x2c1c1d441a39662 0x5d20d2c37b10fe 0x5d624b862115a2))) (q (q (w 0x6a624b8ad114b9 0x3440ddc9f10015 0xa643e489d30a6e 0x163c4d080210222) (w 0x20f40dc8c410276 0x3460ca80010b1e 0x1fe437384990375 0x4ee0ae8163044a)) (q (w 0x2cfc3bb84170b81 0xce4327867f07c6 0x13941268325066a 0x18cc088813b11b6) (w 0xa9450d87850aba 0x25f2088c1790b3a 0xdfc0b6816901fe 0x236c45e83350672)))))) (q (q (q (q (q (w 0x217c12a86c51312 0x310415287e10222 0x34443081b911c2 0x34641881950002) (w 0x406881510279 0x253c0a440d1907a 0x20c40d1898b10be 0x20f43d889710ab2)) (q (w 0x65447789cd027a 0x34ea068c83d01a2 0xa9412a898906f6 0x5fc42f86211882) (w 0x20c40dc814d10c2 0x211c0a5898a81ff 0x217441e883102ea 0x40ca80d101fe))) (q (q (w 0xaa068c83d027a 0xae2c780210ab6 0x37f207fc4e709d9 0x2a02088c19309fa) (w 0x2ef426a413b8c46 0x52e30b8690827b 0x310a0a6c1bd1b25 0x15bc1e541519882)) (q (w 0x58e089810f0212 0x21c16282bb12fd 0x1ec44788515062a 0xafc1e4897e82f3) (w 0x5fe2c082c50576 0x854680831519de 0x23c441a88191066 0x2fe20cac7b10f42)))) (q (q (q (w 0x6e60208215010e 0x11c135867b1ab9 0x43c0e086cb1236 0x6e40e140478212) (w 0x6e645886e100fa 0x6ee4998d4114e9 0x180c23b8ca30e49 0x183a0dfc7b112e2)) (q (w 0x32544cb41c985b6 0x75e00a884683ab 0x192a0fec4810941 0x36fc2aa40ad815a) (w 0x440642178a96 0x1b8449888d08433 0x219441882c31aae 0x93414e8290843b))) (q (q (w 0x15f46ab8063123a 0xdf41164063842a 0xf43ce82ab0552 0x8961978a790b16) (w 0x2182116cb5910c1 0x8b40eb885d00c6 0x2194418821d0b3a 0x13c6a9818680c7)) (q (w 0x18a027c5c5150e 0x23b441e423581aa 0x38ea122c85d0483 0x268414c878d06f6) (w 0x1ec43d085650af6 0xa6469a425190d6 0x211c4d0804f0036 0x1e842b288ed0af6))))) (q (q (q (q (w 0x94e42285c50f62 0xc1c11a8cc904a1 0x8d603181a30a96 0xc4a128c46b030d) (w 0x268411e823f18e6 0x132c6ab857b0dc2 0x7a410a81050412 0x874128885d03d6)) (q (w 0x76c0d1854b00e2 0x18c11a80151732 0x1ec43d08244820b 0x68c2a5832f020a) (w 0x219411a81d700c6 0x1ae4c7806a80c7 0xd840ec80770d95 0x3dc08a836502ba))) (q (q (w 0x1b8410a88d10626 0xcbc40a829f1aae 0x7ae39c830e820b 0x8763258b2914b9) (w 0x8d660588631909 0x6a605781a90035 0x8f65da842d0061 0x2d0c018c53b0061)) (q (w 0x21c6684235846a 0x263c08a8cd0847f 0xd6c122c215062a 0x996183839e84bb) (w 0x246c45b80430609 0x914699426b9066 0xbac13582c306fe 0xa943d580ab0eae)))) (q (q (q (w 0x1b8448e8a790dea 0x9163d889711aae 0x28ec475884710c2 0x18c319859d0ab2) (w 0xdec5c1894c84d7 0x218413ac6210f56 0x2dea13bc3d30632 0x1d5c1bd83250652)) (q (w 0x8f4430827d8f56 0x9ae031826b04ee 0x15ec29f81e10bc1 0x29e43bd8307003e) (w 0x211a00fc2eb054a 0x2ac3ab801f048a 0x29e437a86330f56 0x786280821c803f))) (q (q (w 0x263c10ec1150cdd 0xcb43f381e1108e 0xc546338c97064a 0x2a7c42180b31546) (w 0xc1c00f8869106e 0x25c46ab86e1123a 0x172c4dc401f8f62 0x2ce3d5827d06f6)) (q (w 0x211c05981d510d1 0x7c1b8854b0352 0x1e842ce830704d6 0x227200fc0630f62) (w 0x3c136825b0182 0x2a8c18783130086 0x75610a891b116e 0x2a8c1be820d1a65)))))))) (q (q (q (q (w 0x75441982c306fe 0x27fa0f0c2a5132a 0x16cc2dd85e10af6 0x28ec15288b70496) (w 0xd8c1268d3284d7 0x9ac41982c304ef 0xc941d1832b064e 0x1dec37a859d03c2)) (q (w 0x1a1c370891d14f2 0x7c3d889711aae 0x218403186330ab2 0xc9408387e084d7) (w 0x24f45b884f31686 0x854265410783ae 0x41c13ec57b10ba 0x9ac1b8823d0a96))) (q (q (w 0x7c00a8063060e 0xa940ea899484d7 0xc5410e867683ab 0x20c4161898f049a) (w 0x10c0ea832b064e 0x167410a891b116e 0xc9c13b421d854a 0xb0c0f083a30656)) (q (w 0x18cc2ce821d1066 0x2a8a10ec1d700c6 0x20dc54f884300d6 0x29e437a8307043a) (w 0x355c34386e1123a 0x7c0eb87b112e2 0x1e84120406b84d6 0x152c42e81d70f62)))) (q (q (w 0x18c1838371043b 0x7e00f826b00d6 0x263c18a800f0cdd 0x34cc33b82151236) (w 0xc9c1c18363049a 0xa940f083a30656 0x1932035c2c303ae 0x11dc2b386910af6)) (w 0x3dc27784ed0776 0x1e846ab86e1062a 0x211c120c5010f62 0x4d7)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,220453289410566),(9,132506923630624),(10,1761313),(12,1117021915707818015),(13,995415378846400626),(14,136903090692231),(15,1080993118621745207),(16,1121528814138884241),(18,70427492918818678030581896),(19,1058472920454586482),(20,1040449725315358862),(21,9187564043224971616371),(22,465521978768795551508016021619),(23,990858444381028384),(24,1121525513590120562),(26,54710497992602620552970380),(27,93700237342110632129257503),(29,1121528812796502220),(30,4026990624),(35,32040334510305874335195159),(37,8892389116446109958289),(39,614091105937186060726479470706),(40,61964200569817425712857222),(41,9150666024536668110878),(42,14698537099),(43,2089234281818564469141735863443474),(44,62124554706958),(45,2170472861072396022579906656485386),(46,1121523862712033394),(49,1117021915640709175),(51,1121513419297931378),(52,936862535705043083),(53,276896103710351863370182180961610052549248648873435169),(54,65289926773522866186215450),(56,16174653495),(57,9187564045975429071030),(58,103367400792108542871592982),(60,1441214006856777753),(62,1288047087694594070),(65,11879686301),(68,10551893424771143294983),(69,213860313350159),(71,1040449725315334286),(72,8854919096619766300704),(73,1058466873409659014),(74,9187460451637449138290),(75,1085481871217631337),(77,9187564034427402395801),(78,409845160357314579),(79,235859405758615),(80,517972787932028935),(83,8855473083357954768918),(84,8486470661086244921458),(85,1441214006856851488),(86,136903694844088),(87,1121525514597228658),(88,58830448975883),(89,9187537012275184279584),(91,132503232118839),(94,166030081343529),(100,7896026205551422775430),(101,4462669911486872350414054800588938),(102,136903896268914),(103,93695994163116321102151711),(104,927843790100889631),(106,1085496710933176352),(108,1612416774937829446),(109,3758489632),(110,6125540258509114407266811015200810),(111,1085496717980836020),(112,8892389116448660373618),(113,119859249930267),(114,7895918115859816964126),(116,75263602079690012673384598),(117,8117409665079062012051),(118,571996610391686210433418420283),(119,35364179619045444489150503),(120,30830486416546749686562822),(121,41210936229538909918150507829535121522),(122,9187564034978701623374),(125,100061396852759),(126,55315034689386229911437448),(127,986407080080015510),(129,963870386419859479),(130,396188871837227353909527797815),(131,9187523495978743554081),(136,1121523315238363278),(139,5801383212056397883288890477117471),(140,25993897478173524536410118),(143,7342529416892083051267020760244264),(148,9187537015030875889778),(149,26296202859673312393682958),(150,9150670548477194428531),(151,132506923270301),(152,7342529416892083051269769405071392),(154,47834259308566),(155,93700901424897285605965855),(156,9187473964635891630194),(157,1121513417552896114),(158,9150643533480527052914),(159,11807001703892429021216),(160,103911029956634),(161,9150287688078612226075),(162,826971452515142071626267508750),(163,1035947225468428422),(164,7505387888132492529156450611879963),(165,134697892593714),(166,91276150149420263764385819),(167,50183103494211076549645555246727299116),(168,927828386737504278),(169,418880949934686236),(171,1085496716705767610),(177,23576710133417695275835402),(178,247724370401951767),(185,792356587435848585646619344928),(186,9187564036628506329202),(187,8892389116448459055219),(188,2332742040212665789989130447609878),(189,990886487297073266),(191,19109944616644284822007526763276951590),(192,8855473083358559125536),(195,1117025214511497424),(196,166031557738513),(197,1441254145809383456),(198,986399381619105906),(200,2434173910989617599618689995636767),(201,127008090284239),(202,4746653355894327899029282692218902),(203,8634071641874446803142),(204,16624648679265192862998538),(205,120410281844875),(207,1121523315238363340),(208,517972787999858726),(209,132506923581626),(210,75264524637602517430878269),(211,1121515618656813170),(212,9187537021078056058994),(214,166037463900202),(215,69823546725036851175825522),(217,132506923524303),(218,1121528813870309583),(220,1072090532207288853195393327126),(221,9187496464489939107954),(223,66194370739048437453832234),(225,1288047087694561294),(226,1288047087694594062),(227,1540279456911474758),(228,73752813762583294704238706),(229,995410979054829682),(230,132506922229809),(231,120410818969754),(232,986406526230118514),(233,11807001703885046210592),(234,6491138687271034112440052677541943),(235,704545),(238,111234457600773039487164461),(240,4126073474671534776291771429051575684850712631),(241,247724369865023502),(242,111225640025576760706310201),(243,10470228001),(244,10470162465),(245,93700089475438910080737318),(248,8080367521303252688919),(249,134152364900451),(252,12765664863547799822362),(253,8892389116448593272946),(254,75259875432023017860251670),(255,43432857034774),(256,222104838832168),(264,11585037196439035723821),(267,916146661986501892092209881143),(268,16644522142),(270,1035952722689843233),(273,1040455772025569414),(274,36574212409955274770014240),(276,74962293200719307907653746),(277,1612345298024603689),(278,131949515956256),(281,4169216392477416931360),(282,1121525510368862322),(285,9187559539076192723097),(286,75264303276670885547319410),(287,6125438744705404007011740865937423),(288,5050852361142391573011155040747558),(290,4665414758806516207510996556111904),(291,136355549880457),(292,391858252256043039),(296,9150670557278186889361),(297,2765620475870246894687519576163486895666675744),(300,9150666051479267647654),(302,422000315428108184450040054416680165924904),(303,129207784399021),(306,12483543095),(309,5050775599489378770818591887867942),(312,59928484413489),(314,9187460449982007353376),(318,128108540477495),(320,589421237993840665280265473181736889491474),(323,1058459725509836934),(336,4169450606049607680042),(343,14832304161),(351,4243233078742939418662),(356,792374110107909430037184716818),(358,9187518998431464382578),(362,102816485367922),(363,100617327632498),(364,102816350888050),(368,837768498751094899),(381,7969808679346279465096),(392,8671010155020405497970),(396,1121514519010951282),(397,9187564045425673175154),(398,10604445729),(399,747790745615525802462866235440),(404,9187473961886441472114),(408,1396182408629731369),(415,114912791191696),(420,8892371096552592826482),(426,8671010164368804855922),(427,1058472920454709362),(439,1103502319323422907),(440,1121525514999611506),(449,1414163272303001611),(451,2250764014361208225820),(469,175925887434800),(470,175925887434784),(471,175925887369248),(483,136905372663886),(489,1058466323385409650),(497,7464223873909382567510261274902572),(498,9187559541275484659916),(507,1121528264047394930),(511,1121528813132111986),(529,85214298890262),(530,16443342962),(544,1504246261309063182),(546,1504245711217672206),(547,1121498023584923801),(548,132503768899698),(550,1058470170803519626),(552,128655343091726),(555,71032915243979706371031154),(562,3099417838839076028432),(566,4243016879570600337430),(574,14832353313),(577,127006882013353),(586,117112149532786),(587,120410953375858),(589,118211661160562),(590,120410684416114),(593,963886882650996851),(595,9187564036078750515314),(597,9187564045424532250829),(599,112443752355270242096021554),(603,1085497266796888209),(608,75264635322574959376261330),(610,136902956515442),(611,1085494517749325969),(620,247724370334834713),(621,1540279456911474710),(622,1540279456911376406),(641,119311374639256),(642,9150666050926558773335),(644,136354006147224),(648,1558296054712647754),(649,1558295504352788506),(650,17594266599438),(651,1771058585456223633422),(659,61484056204830836598152633370943086636),(660,355814609279770649),(668,71946777681972486200700469567958466566),(675,10551929453568162258958),(682,129208120270962),(684,15436898419),(685,15705333875),(694,129207314825421),(708,33853797224871843798065196),(709,66524144861216),(714,75264266311108648865300594),(726,990905181343809707),(731,129207784546474),(743,1058458625931321514),(746,132505379643537),(747,134154177323165),(748,1121528264315601077),(752,1657386792527921200),(753,265738768441663502),(754,1657386792259289136),(757,1058467422024474794),(758,1657386792527716369),(760,1396146124410241031),(764,9150670557277448773747),(766,1121528813870317737),(768,1445717610041507888),(772,31435871731116144759070751),(773,124808731189362),(774,1288047087694594065),(776,134154512908402),(777,14765433011),(778,124258908258418),(782,113652751966364216383176756),(784,16712114290),(787,16443416690),(794,1116992773749678110),(796,1693419988130267192),(798,1693419987324829752),(800,1058470171944542394),(801,515045622238861879591110434838),(808,1117024661197520928),(810,9150666037732418633760),(816,43433930784799),(821,2213825479221526577166),(822,120410080764061),(823,213856219643910),(824,132505916629165),(826,218254266155014),(827,213308745809960),(828,34456636623030742931537938),(829,222652312666118),(830,224851335921670),(831,224853617901608),(833,544997684231667760),(834,3514655),(835,3547451),(836,2751725593),(837,136351656583200),(838,1085496718316494962),(839,9150666050928169631776),(840,63779392602162),(843,65289927304997659861041304),(844,3383583),(845,1040445322906222615),(846,1288072926217846806),(847,1085497266461343889),(848,1121530462063755417),(852,3318049),(853,34457595853725325345423391),(854,218256548134952),(855,220455571390504),(857,3187043),(863,164380478373928),(867,118207567044679),(868,1040455773166624934),(869,56628540162062),(875,3383607),(876,14943150779228091572246),(880,3547447),(881,136904768463029),(884,1085496717980942542),(885,113260302041103),(886,2066251526631850164238),(887,120410214711410),(889,10551929453568162258970),(892,371),(893,16926990841650492131688462),(894,3547457),(898,3285347),(899,3318087),(902,1062974317032202355),(904,1824024375511933004),(907,269898132273184108093777444874),(908,11437499269896189689875),(909,15436406921),(912,3481935),(913,3514703),(914,58830449360938),(917,3383639),(919,11437233557518913028111),(920,3514711),(926,132506923630780),(927,3514715),(931,61479228978963046655519744161149763624),(932,1058466323049701515),(934,12215058576),(938,1121508469750571122),(939,7583760416),(940,986404880519405710),(946,1058470171944542378),(947,981902925864427635),(948,72846488431799449416040480),(949,1085492317383893107),(950,121510397894811),(952,1058472919313989746),(956,34456525915544701768908806),(958,1121516715685077106),(960,391843406298734606),(966,4026925088),(967,126456051400746),(968,8855491060922825105507),(969,71032472540120391053631603),(975,127243907139973097386860582),(976,3449191),(977,98416425255046),(979,124259646742642),(981,7583793184),(982,136351858475181),(983,463919145969901590),(984,420),(985,424),(987,124259109585010),(993,15436529703),(994,12617969311018801094687),(1001,136899734683709),(1003,136351656902713),(1004,1441218405239021600),(1006,8486186851288941322263),(1015,1116992773615460380),(1016,136903694557298),(1019,1117024659184214048),(1028,10469253151),(1034,4026990640),(1038,6936809416135599331503817682403334),(1046,10551947481162623213590),(1062,8855256894083166822423),(1064,58827899101234),(1073,1121515066619011186),(1082,120410080534685),(1086,136354877808745),(1087,1035930179346415677),(1088,995414828620832910),(1089,770202407363797126),(1098,66528238829624),(1099,3481959),(1100,517972787932479526),(1106,14228791499),(1108,101716705247376),(1110,116562259992721),(1112,3547423),(1115,1360143716006101034),(1116,175929444204576),(1124,1360145915297792014),(1125,8539191583507310222807736428888104),(1126,10604380193),(1127,842271545871089778),(1128,1396182408629731366),(1131,132505379938511),(1132,136903291977842),(1137,132506923630800),(1138,8080637785666051260531),(1139,3800263490556664102922),(1140,1121523864993988761),(1141,1121528264047386828),(1143,416),(1144,3449143),(1145,136903963377778),(1146,3416379),(1148,120410416455834),(1149,119311441690777),(1150,3481903),(1151,508937546768842766),(1153,1058473471284396146),(1155,1697887849535553558),(1157,11843201539279130247199),(1159,23878351220444054044270614),(1161,954876933744763019),(1162,30790016974870),(1163,17833685210871661313736710),(1165,56628540211214),(1166,3547439),(1168,8855419042361449373723),(1169,1810651),(1170,1657439569421631536),(1171,16644489273),(1173,136903694680178),(1174,8633787858466026315806),(1176,15435489319),(1177,136904365719666),(1179,544983387359035417),(1180,3416411),(1181,132504909906065),(1182,136904768684146),(1188,1080966169043075104),(1190,1098998170074448028),(1191,128658296430691),(1192,995415378779332754),(1194,32438948806682),(1197,517946396431958042),(1198,17594266632214),(1199,1121514518406955189),(1200,3481969),(1202,175929444237344),(1207,1121528814138654798),(1208,3449203),(1209,1035947773277192231),(1210,66527433523256),(1211,129207784669357),(1214,1918659564040838266886),(1215,3947837442596651810822),(1216,3416435),(1217,8486470663288824971398),(1219,1117021357562339383),(1221,43432857034778),(1223,11437373171306787553299),(1224,136349642858551),(1226,175929444237368),(1227,1612345298024710199),(1229,129207784136843),(1231,129207784038539),(1232,132506923630768),(1233,96723216208173269390852128),(1235,132506923581610),(1236,1017933926738837618),(1238,9150666053128802877545),(1240,134156593750236),(1244,136905036890226),(1245,1302582),(1247,3481963),(1249,15839494325),(1253,132506923434153),(1254,3416427),(1256,8634112154473641828406),(1261,136903493386397),(1262,16107307057),(1263,986406529451376754),(1265,36574286156372784414244886),(1270,14564335804),(1271,136905037152370),(1274,11807033199947459985440),(1277,3221569574),(1278,3837386676579871416342),(1279,136904768585912),(1281,1058466323049431179),(1282,233649442471950),(1284,1771058585456223633425),(1286,132505178595344),(1287,986407080079573106),(1288,129207314784410),(1289,9187537022175688433817),(1290,1396146123604959254),(1293,1950085029078229006),(1294,819734300642762767),(1295,132505983983792),(1296,1121511768218574962),(1303,1053968764360261670),(1304,1121530461929758904),(1308,129207784661197),(1309,129207784562893),(1311,111611974221965),(1313,126455716831366),(1316,129206643695786),(1319,63779392733266),(1320,428),(1322,8043753311868605218931),(1327,1035945575999725770),(1328,129207784603855),(1329,70730683825120790760251596),(1330,13208413754460270772294),(1331,131955220398129),(1332,8486213926214093299735),(1333,1121523315976364201),(1334,1121520564311597170),(1335,1044962122311319758),(1337,1121530463808970968),(1338,136904365981810),(1339,124259244089458),(1340,413),(1341,9187455947488468869303),(1346,11437373169657520209951),(1347,129757070663794),(1350,8707921659766699933834),(1353,1121528814205984976),(1354,1657391190910009447),(1355,1062978718434410635),(1357,26297235985448724523532298),(1359,1080990366620844071),(1360,8117409652433872838689),(1361,11437499272096421175334),(1365,72846488431799447536992288),(1366,6493965560761608634401),(1368,8892371096002165842064),(1369,517972787932512298),(1370,9150404802557564420126),(1374,132506923532469),(1375,134155184070813),(1376,225331384385924658206408327174),(1378,1666466567536140370),(1380,9187564043225508806808),(1381,1121528264315863244),(1383,136905037144268),(1384,1121516718302879858),(1386,1121528814205984944),(1394,1810589),(1396,129207314784443),(1399,1121528813064970354),(1403,16175177940),(1408,986405980031524979),(1409,32989308600346),(1410,1117025213437550707),(1411,136903896244412),(1413,120410818887794),(1416,198465338834984),(1417,1058466873409265803),(1418,1058466873409495179),(1420,129757137559707),(1421,30788406132753),(1423,124257364779122),(1427,121510733004833),(1430,1121520564580032626),(1431,11142914413086481104910),(1434,1044962122311057576),(1435,134156593627341),(1437,12618090908207934595091),(1439,136903762043084),(1441,136903761952921),(1443,14832836817),(1445,986407080079450226),(1446,1121528813870399704),(1447,1099002568590942322),(1448,136904768413877),(1449,134155184070837),(1450,136903963140277),(1452,66528037232672),(1453,1117022462577901683),(1454,129207381631133),(1459,1017933924591100018),(1461,136905036882101),(1462,74962256307208068395270259),(1464,136904768422002),(1465,1121511768487010418),(1466,32989308665882),(1468,1121528813132087410),(1469,136903963148402),(1470,9187559539073642471538),(1473,136901815410802),(1475,819742001720664094),(1476,1121528264047395029),(1477,1121525515335155826),(1479,98531328466168114862940166),(1480,1121528812326559913),(1481,120410080518298),(1488,1058466322848104590),(1490,990912327095312498),(1491,14832836811),(1492,114363102478351),(1494,1121520566325100658),(1496,1058460275534569670),(1499,132506923507916),(1500,134156593750204),(1503,134706081128562),(1504,113812741644303),(1505,17531416866987303042629638),(1506,1666430276136091730),(1514,118211795632242),(1515,1121523315305160857),(1518,1121530463137489065),(1520,12618090910408166268950),(1526,1121530463473434833),(1528,1017931725836279922),(1529,132506722214105),(1540,12322888959833724805134),(1544,26038665265),(1545,1824007878944710662),(1547,27112407089),(1548,1121517265575280754),(1549,8117414156033902870561),(1550,15975146110450277695502),(1551,981904030141407378),(1554,134155184021661),(1555,1117024661197946937),(1558,9187496482084272898162),(1560,10551947455322220896270),(1563,136903963025522),(1564,1058470170803470504),(1568,13825720335),(1569,17044175241230),(1571,14698561690),(1574,1080977170870697999),(1575,9187460452737296728210),(1577,136899600736370),(1578,1630362445917470779),(1586,136353804386393),(1587,14316033520725496619046),(1589,120958427046002),(1590,129207381893308),(1591,1098998718152204402),(1595,927841589400092687),(1596,119311374590104),(1599,9150666051479267508390),(1600,1062978719843827884),(1602,1121515066552057970),(1604,58827831918618),(1605,8523413693231168536710),(1609,6715326496793754263686),(1612,72846304004942792456896626),(1613,117110606110834),(1614,2147737617),(1616,8486322015906839584791),(1618,11437499272096421175318),(1619,58827899101210),(1621,238046415151121),(1622,1035941176207327271),(1623,132506990379184),(1624,132504910004400),(1625,136904030388408),(1627,1288072926284996630),(1628,9187564043226314096808),(1629,202317723697232),(1630,119860592730187),(1632,75264635300050911911919730),(1635,75264155635160452833616006),(1636,1117019163639873575),(1637,1085495067438088337),(1638,71032915262005098922950770),(1639,11437373169657520111647),(1640,747734221765796387574675292166),(1642,118207768879242),(1643,109412029908202684592807978),(1644,1116992773346951200),(1647,517973337956999210),(1649,72543223797119520225738892),(1650,1121498024121827481),(1651,9187564044872695849074),(1653,136355548422176),(1657,896339319089276680710371368990),(1659,91284894117785883143143462),(1660,12685107368),(1662,108203325485551235583762470),(1663,1040445877024596103),(1664,886435798775119776134854410298),(1666,8523413693231168536719),(1670,1121530463808970936),(1671,129206509478058),(1672,1085496716705767594),(1673,1085496717511073962),(1674,1751930493697449994),(1677,120906233092572646318964786),(1680,517972784979566618),(1684,891425031574052344718489354278),(1685,7748434218219788238904),(1686,767614100285683726121861111835),(1688,1121531013564604623),(1689,7504788693721075031186426613301288),(1691,13355951674954057474093),(1692,8195009592078595304595239553302568),(1694,222653185146895),(1695,8634112156672665083962),(1697,11142315362309506523184),(1698,132506923434160),(1700,11437526324480443850790),(1702,1058466323318284403),(1705,132505379938449),(1706,1414189110893436978),(1707,432),(1708,111829881547431942942285874),(1711,517963990832963606),(1715,936862535235256395),(1716,1010270902122921203043815292947),(1718,1010267275345448851108805279782),(1722,1085494517682217105),(1724,1121528813870096557),(1726,121510599245976),(1727,9187577548526832779416),(1728,1121528812259319953),(1730,1121530462130839705),(1731,136903694655641),(1734,1116992772810154000),(1738,1121528813870317752),(1739,12027736552154121953286),(1751,132506923442364),(1753,1117005969499996217),(1754,1121530463137374361),(1755,103915392925853),(1756,12684951709),(1757,75263491412736369298186390),(1758,129757070459037),(1762,1824007880823758854),(1764,124259378307186),(1766,515036254908636992201424986248),(1769,13208386729564038815799),(1770,1080992565912535083),(1771,166033839439910),(1772,9187577544676797251736),(1773,104576326557677776622018591),(1781,8671005666816961405067),(1783,596757829619378413292138127536),(1785,9150666051479267893455),(1788,1058470170803527819),(1789,1121528813870252205),(1791,1819516375354712104),(1793,8670987641972487307402),(1794,8671005660219421368459),(1795,55616380669045303061651592),(1798,120410617389210),(1805,1085481322938507406),(1821,1117025214511497404),(1832,10604478497),(1833,16926990787607296603275286),(1848,12765664862997775466522),(1851,9150638968851158327395),(1852,995415378242396298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c07b810d0501 0x25ba13bc6870dc2 0x25ba13fc43b1476 0x7c031815782ae) (w 0xcac12e40638876 0x1e3406d88b705d6 0x9766ab86e1123a 0x8220abc43b02ad)) (q (w 0x152c13e42838baa 0x4e00f81a30026 0x4c00f821d0345 0x1044ad401380c6) (w 0x3074100828f0cf6 0xdfc1be8aa30662 0x20543708115021a 0xb0c6ab891503ae))) (q (q (w 0x204c4028757054a 0x7e1838817170e 0x18e41c8b59106d 0xcac193837f1195) (w 0x8763ab87ab0f62 0x15742ce822d10e2 0x18e03182c30026 0x256c1d2828f1839)) (q (w 0x2a8c140815d16ea 0x1b8434380f7021a 0xb0c0eb8d57122a 0x7c140c83104fb) (w 0xcbc03180130032 0x19ec2428602850b 0xc5435982130a9e 0x93413b82010cee)))) (q (q (q (w 0x2dd41b1838302ba 0xc9c370868712e2 0x355c3d883a30656 0xa1441c82c304fa) (w 0x167400f806303ae 0x7e00980190aba 0x18e00f80d510c9 0x34e206ac1150be1)) (q (w 0x35433d88650662 0xdec1b18383049a 0x17fc24286171772 0x1b8434389710c06) (w 0x15742ce8d570f62 0x68c2a582c303ae 0x4c00f80631062 0x15540d1822c803f))) (q (q (w 0x18e4328013003e 0x355c44a86e103d5 0x82c2bd890283d7 0x7ae2aa81eb12ea) (w 0x91c48182391669 0x8dc104422d8aaa 0x8e60ac82fb0f5a 0x115c111809f0dbd)) (q (w 0x3dc08d81210626 0x64406820b0472 0x68c116806303b6 0xc1c009801f0aaa) (w 0x46c5df81c8813f 0x81410181591902 0x203404f8c7f04b2 0x8b403181db0032))))) (q (q (q (q (w 0x4c00f85550346 0x31940f54019860e 0x5409e832f0032 0x219400f801300c6) (w 0x18ac2b58a548033 0x7e28086a111d2 0x2b2031cb431b0d 0x172c32d409f9686)) (q (w 0x2b6316839300c6 0x100432f8b131519 0x29ba090c5cb0a66 0xa942f041c98b26) (w 0x15cc11b89fe83d7 0xb0c10e42038b26 0x15742ce883110c2 0x87600c80130c66))) (q (q (w 0x141ec801f0e99 0x2edc39e8a8d0242 0x34c46ca8483114a 0x2fb445482b30c56) (w 0x17144d088e30042 0x8742c781a300e2 0x4c00c830704ca 0x27c5ae8ce4800b)) (q (w 0x2b400a8d4d164e 0x79c1578c24803f 0x2b3a010c62d00c6 0x80c01082090b9a) (w 0x17c73c40639472 0x16dc51d85b11386 0x80a010c0210b96 0x27a02fc1c91476)))) (q (q (q (w 0xabc213827d064a 0x30e41048977073e 0xc1c031802100be 0x1400a80130032) (w 0x7c72840219062 0x27c3f0401f863a 0x7c13e8325065a 0x1400a80191a9a)) (q (w 0x1be410b401f9062 0x20c4010801f10a6 0x1600281d70026 0x1d1a00fcb431b09) (w 0x1d5c3d580ab064e 0x36545eb84468043 0x12545d6405f9686 0x18c70183b880c7))) (q (q (w 0x2e2c00c40638012 0x1600283070026 0x346a009c79110d1 0x664bf86af058a) (w 0x2cbc6eb826d0142 0x15f42c08965064e 0x20d441b8949042a 0xc1c4198d3f1a02)) (q (w 0x355c48e8a790dea 0x143d889710f42 0x854192826a815b 0x219c0f087e5048a) (w 0x1b8453c86f510da 0x1ec405689710586 0x18cc0028d57123a 0x21b45ac807910de)))))) (q (q (q (q (q (w 0x4860028a790dea 0x8546a183a11545 0x25ca0e4c2c310a2 0x84c2dd8dc51b7a) (w 0x2ac6eb83e30402 0x60443f82a50eae 0xdf41bf81c910d2 0x954690885106f6)) (q (w 0xc1c05682c30242 0x247453c877b0dea 0x293a056cd570dc2 0x135c4bf860305d2) (w 0x160408a810d1bae 0x20dc0ca8215132e 0x20cc69f8d01106a 0x1e846ab891d060e))) (q (q (w 0x48600287b112e2 0x219c035832f03a9 0x247453c86f510da 0x25c46ab86870dc2) (w 0x75c09080050f62 0x9dc650406b815a 0x34840e4846d02ba 0x75c090806b04aa)) (q (w 0x1b8448e8307015a 0x248c565406b9aae 0x23e456540ad9602 0xa944d141219246) (w 0x84436418190da 0x25c41618a790dea 0x52c32d40218f62 0x1042dd866f018e)))) (q (q (q (w 0x232433b83e30426 0xa9405588b91bae 0x247453c877b0dea 0xdec69082551aae) (w 0xb0c428837f06fa 0x6562518e0c8297 0x52c43041e1960e 0x157467586330042)) (q (w 0x86418800500d6 0x6c425f80e70945 0x25f2035c5371c1a 0xdf41bf810d041a) (w 0x2144020846d1bae 0x217c22882551a42 0x1b8416180d5123a 0xa940eb80051aae))) (q (q (w 0x53413b88128083 0x2144236815d074a 0x1044368dd51a42 0x355c48e88310586) (w 0x1762010c021000a 0xc1c49981bb05e6 0x2e0a020c021000a 0x3563108db51b72)) (q (w 0x1fc22f859f0881 0x21ba03fc1890bda 0xc7a0a5c9ad044a 0x845ac814b054a) (w 0x146ab891d1062 0xa943c7414b90c2 0x217c4188255060e 0xe946a1414d800a))))) (q (q (q (q (w 0x5344348871020a 0x76c0eb885f101a 0x20c46ab891d0296 0x34da0a5c0050002) (w 0x1a9c35986ad0aa2 0x434045414d8d4a 0x1c4440e87168117 0x16145c785bd008a)) (q (w 0x154430e8c550b4e 0x8043a887130f32 0x2944398879d0cfe 0xa9446488ef139a) (w 0x9546eb8213041a 0xdfc1be8d57123a 0x29e437a832f132a 0x245c49b81ec808b))) (q (q (w 0x11403f8085029a 0x84c1c0837d06fe 0x375c4ca88c9041a 0x75c2ae832f054a) (w 0x247453c877b0dea 0x273452887231aae 0x219442f825511de 0x840a580011062)) (q (w 0x71a022c00519d6 0x34ac2c48477077a 0xa6c6aa82b70572 0x1a1c4ba81d7074a) (w 0x22c48a407f9aae 0x2182045c9170cee 0xc244fd4045808a 0x355415c82710756)))) (q (q (q (w 0x16ec20d89b906f6 0x1bd434389cd18aa 0x29e46ab88ef0e4a 0x1042a5885f04aa) (w 0x20c40108005008a 0xe1c10a8d488043 0x1f0c55140419066 0xcbc01e83070082)) (q (w 0xa7c14d8d570dc2 0x652020c19d0b16 0x3b4429812d039e 0x104c43a4045860e) (w 0xfc0228853160a 0x57405f8dc50cde 0xa24608820112b6 0xdf46528aa30426))) (q (q (w 0x1b8413280411062 0x162c14f829b1aae 0xcbc010803d06f6 0xcbc0c580050ab6) (w 0x112201fca790dea 0x8401e804186f6 0x1bd40c5803f065e 0xfe432832f14f2)) (q (w 0x75c0ed810510b9 0x1141d2878e808b 0x9944188255060e 0x116002803f10be) (w 0x44042820d0115 0x315415b81f2810b 0x19641bd85bb10a2 0x2bdc2f7408b8cba))))))) (q (q (q (q (q (q (w 0x189c31c88d70af6 0x2fe572808b0c2e 0x1fc35484f903d9 0xa7c15c883d0402) (w 0x205442882a30536 0x1fe197885f03ae 0x176c0ce80bf0082 0x23bc4e68a790f3a)) (q (w 0x10642f855d065e 0x15ec3ca837d0c39 0xa642f78705102a 0x1c9405a85bb0aa2) (w 0x114c1f48a3f0b4a 0x29e43ce846b0132 0x214a04cc8ef139a 0x5740b3893b0dde))) (q (q (w 0x2054653807f0532 0x1574197885f0bb6 0x232404289fa80ff 0x1fc1d2837f06fa) (w 0x1040f48099107a 0x1574418825504fa 0x4038832f008a 0x217c0eb81db04ca)) (q (w 0x355c48e8a510e62 0x6002803f0042 0xfe5728d7502f5 0xe1a000c00110c9) (w 0x257c19440418576 0xbc41798613098a 0x1632022c9330376 0xa7c020407f9622)))) (q (q (q (w 0xf406d830f04de 0x22da020cd570dc2 0x2b22042c24f0536 0x17f411b809f167e) (w 0x15cc0398cb90ba2 0x5d425340738b1e 0x47c10885268133 0x1e846ab86870a9a)) (q (w 0x25c416188ef139a 0x215205fc32b0f62 0x305c4ad8dc5034a 0x854109837d0512) (w 0x1b84551803d01b6 0x441880211aae 0x33c13587e481db 0x1b8448e82150392))) (q (q (w 0x25f2067c2c31aae 0x5b4696837f0426 0x954644885102d2 0x1b8448e80cf10ce) (w 0xe0a067c2c31aae 0x263c12e866f0742 0x319c1208847022a 0x8540e483150fca)) (q (w 0x355c34386e1123a 0x41619683250586 0x48c08d81e110a9 0x1dc00881d91b8a) (w 0x80446489fb03de 0xdec1bf83a110fe 0x954644885102ba 0x203408288670fc6))))) (q (q (q (q (w 0xc9c196832b019e 0x1416180ed064a 0x44188d57123a 0x141838557008a) (w 0x2b9404540118002 0x2dc4192885f0316 0x163c039855b0c42 0x23bc37a89cd0022)) (q (w 0x14183883114f2 0x1ca008c0010042 0x400283070ab6 0x21429340458042) (w 0x2a14140880c8117 0x440eb8d570dc2 0x2172067c8310586 0x176c41880cf017e))) (q (q (w 0x217c00086330042 0x4e461640bf800a 0x330425c82f10c26 0x188453a89330376) (w 0x141838557017e 0x1600880150002 0x2fcc59b4045808a 0x188449e8107017f)) (q (w 0x44002858f008a 0xf92000c0210002 0x12ac4b74005876e 0x8600088208023) (w 0x792022c49500cd 0x29e432887570ef6 0xe7410c40679046 0xdf406e40cf8042)))) (q (q (q (w 0x355c3d58757123a 0x24442f40dd854a 0xe7401040918002 0xdfc1af805681db) (w 0x1eac73880bb06fa 0x203c405800b054a 0x376c42940579026 0x113449c83e900ae)) (q (w 0x23ac4238deb11de 0x33c1cf801d1476 0x15e41885590c82 0x2cc1e9831904e9) (w 0x16a452f40b3819e 0x15c0598860820b 0x24e491809280af 0xff46878cc71105))) (q (q (w 0x1f7a059c19f0222 0x1a241f487d51bb6 0x343c69985b5013e 0xf8c125835b0b76) (w 0x24e44c0877b01ba 0x29e41be837f064a 0x1eac3ab82a511de 0x15742ce86330002)) (q (w 0x7405988470126 0x27a049c0cf073e 0x24c43040dd8696 0x30e2049c0571062) (w 0x29ac5368063050e 0x7402b80930aaa 0xee202bc0cf073e 0x36ec1ee88ad1762)))))) (q (q (q (q (q (w 0x74702800b023a 0x2334728801503b6 0x98a031c31d0696 0x343c234806916ba) (w 0xc7406780dd0a76 0x15c1cf88cd1ca2 0x2f0c3cb84ae80af 0x24e04380811a7a)) (q (w 0x1eac02c898105d6 0x252400580bb11de 0x15c31980011a7e 0xe7c067801d10c2) (w 0x2ec02d410780aa 0x1d643e6800b04aa 0x1dc03d8081029e 0x178c48e837d06fe))) (q (q (w 0x46ab87ab0eae 0x15400e8861054a 0x33c02b8005073e 0x36f43f64005820e) (w 0x201467983810b76 0x1eac00289cd06f6 0x16430805711de 0x27424380c10c05)) (q (w 0x1644c082eb0126 0x252441788ef0f56 0x441b88051a7e 0x16e02b80cf0c66) (w 0x239c1008581145d 0x1f92083c0811a7a 0x42c07c88470476 0xb1c0b48c8912ba)))) (q (q (q (w 0x41c0a740f9819e 0x1d5c2f182eb06fe 0x247400082a50f56 0x6441b341079aae) (w 0x4c4908131017a 0x41c4348dd510da 0x23d44e6891d01f2 0x33c31988ef1aae)) (q (w 0x1402d8057073e 0x19fc6b488e681f3 0xdfc107898107ea 0x27ec477872505d6) (w 0xa9412a80db0f1a 0x203c496880b1022 0x18cc02d80f91026 0x160028057019e))) (q (q (w 0x7402a8b670015 0x9d202dc557019e 0x188453a83251462 0x155c06788370eae) (w 0x41e6e48b8881f3 0x9d46ea892112a9 0x155c49982b7020e 0xe7c067805b01f2)) (q (w 0x9d202dc00500ae 0x41c16b800b00aa 0x1402d88131266 0x33c1cf801d0aae) (w 0xb5c3be400580ae 0x1574048883080b7 0x23ca002c057000a 0x2a048cc1f12a2))))) (q (q (q (q (w 0x16e00e805500b6 0x30dc2b58b47032d 0xc5c104892b16e2 0x16c53a88d91442) (w 0x64207cc62117ba 0x247412a854d017a 0x50406540bd9aae 0x1bc429806902e2)) (q (w 0x3740568ae508d2 0x202400a81db019e 0x20c4466831d073e 0x32e002805710be) (w 0x155c02d81071859 0x175c6db40dd802a 0x18845c1875517ba 0x32c06e81078696))) (q (q (w 0x202402b80cf063a 0x16406839f000a 0x15e2ac80cf04fe 0x4c40a480bd1605) (w 0x217c12a885d129e 0x18cc47789cd1302 0x33c00280570bb6 0x15c42f40cb9062)) (q (w 0x4c405e8ca680af 0x273402b885d01c6 0x142ed863311de 0x15e0658831019e) (w 0x198a008c43b0021 0x174c6fd8d791a62 0x442ad8a6b0412 0x10ec07a8b5117e6)))) (q (q (q (w 0x33c02b81b50b1e 0x1202bc005073e 0x65a05ec0cf02ae 0x37240a38b7911ae) (w 0x16c05e855714ea 0xe7c00e843b01ea 0x7602b8005019e 0x29ea02dc1fb0635)) (q (w 0x3d407c8b710972 0x16c0da858f0876 0x141cf8057003a 0x297a00ec80d019e) (w 0xa0a02bcab307d2 0x95402b813b19ce 0x5442e806310be 0x3604235831d0696))) (q (q (w 0x1b8c0db4057919a 0x17c104830300de 0x37ec6ca8d0d17e6 0x11ac6c080570b1e) (w 0x394446688310696 0x33c002839f063a 0x16076801d03b6 0x1401080d11019)) (q (w 0x8600089bb003b 0x15e38d8a431559 0x4d442984771405 0x294439883c300ea) (w 0xbd401a405b83ae 0x16c07b832305c2 0x76c4cd899f00ae 0x21747288005107a)))))))) (q (q (q (q (q (q (q (w 0x4410831d0696 0x239201ac00b0ab2 0x2acc42983e90306 0xd442f825519ae) (w 0x20f400a800b00ca 0x26fc4188e51000a 0x2ab201ac85d0f66 0x8c10d82090106)) (q (w 0xb845a1832300de 0x49401980fd02b2 0xd2c72881db006a 0x40108821063a) (w 0x1441914023819e 0x381c38d80390772 0x1c004811d1b76 0xd2c72881db0046))) (q (q (w 0x40108821063a 0x310414a4023819e 0x1d5201ac2a5000a 0x36430a40318062) (w 0x4d427984770c9e 0xf0c19180f70f5e 0xc72028c7b3112e 0x2142018ce510062)) (q (w 0xadc018885f0fa6 0x8c01a820b00a2 0x21741a587b311fa 0x20f418e8e511062) (w 0x4010882103ae 0x82011c005019e 0x152c5e24031919a 0x2a5a01acc8b0646)))) (q (q (q (w 0x82c6eb824b0b96 0x66c4298481006a 0x540ed8dbb0772 0x25c43d988fd0696) (w 0x208400281d70f62 0x33c43080230002 0xc40108e51063a 0x214c2068b9280a3)) (q (w 0x16ec386880d105a 0x15dc152857b0bc2 0x14407b83211916 0x29e43bd8e510016) (w 0x20f452886851062 0x8c000882107b2 0x54002803110c2 0x1e4c42940518042))) (q (q (w 0xc8c01a80d70902 0xd2c7288015000a 0x4410811d03ae 0x2e9c6364035863a) (w 0x338c05a85cf04f6 0x82c6eb824b1492 0x5541dc806f006a 0x47407380a31b76)) (q (w 0x39440ed80510012 0x25c43d988fd0696 0x441080050f62 0xc406788610046) (w 0xb8201ac021063a 0x494019832301fa 0x20840ed80070442 0x6b42bc40338002))))) (q (q (q (q (w 0xd442f855b04aa 0x1ecc47e803307b2 0x39440188023002a 0xd2c43080051062) (w 0x40108821063a 0xc747288107019e 0x218401180011042 0x3b40188021019e)) (q (w 0xa6404b85628043 0x217c228854d18aa 0x11640d188310042 0x156442e83c31812) (w 0x23bc4e68a510e46 0x2340eb87b3112e 0x14010801d107a 0x140154023901a))) (q (q (w 0x1601080230432 0xd2c09d847d16f1 0x20844668005063a 0x840008219003a) (w 0x1619b82708003 0x29d2000c0ed0001 0xd64000401d8122 0x8e16a80008043)) (q (w 0x2018c38b0001 0x233c000403384c2 0x1460c78000806b 0x202bc1850001) (w 0x5f4000405b86e6 0x1961bc800080c7 0x96a03ac3910001 0xe6400040838042)))) (q (q (q (w 0x28e1cd8000812f 0x205ac3750001 0xdac00040bd86ee 0x33e1b680008197) (w 0x2068c2d90001 0x2c5400040d7871e 0x376574800081b3 0x2071c18d0001)) (q (w 0x2c6400040e796aa 0x3ae075800081db 0x207ccb2d0001 0x1d2400040fd96d6) (w 0x4360108cf6820f 0x208acb730001 0x2e94000411b963e 0x47e0108386823b))) (q (q (w 0x2091c0210ef1 0xdbc00041259bf2 0x4c65508000825b 0x209cccf90001) (w 0x284c000413b84be 0x51e5f880008283 0x20a4cc6f0001 0x19c4000414b957e)) (q (w 0x53e1668000829b 0x14e20aac66d0001 0x8435541578042 0x59e5a9800082b3) (w 0xb22000c02d0001 0x84023402d8042 0x5a60108678808f 0x1020b6c0210371)))))) (q (q (q (q (q (w 0x8404940418042 0x55429b85ac8043 0x2744301409380ea 0x30608480c10186) (w 0x55602d851b16f5 0x36ca0b8ce7710d5 0x1b8466781570112 0x55453a40898226)) (q (w 0x3c4ae41559266 0x3e5288685038a 0x214c41084810491 0x4dc4104157908e) (w 0x5d648583ac826f 0x47624e81cb0239 0x24520bdc0571ca1 0x1ec4478830f14d2))) (q (q (w 0x1d4728865082fb 0xcbc033418386f6 0x23f46eb87571992 0x167412580678f66) (w 0x22dc42e418590c2 0x23f41258189854a 0x636410818b8f66 0x204c54f8c27199d)) (q (w 0x75c410818d031f 0x6163d888f1030a 0x60c5ad827916d9 0x11c0e24183830a) (w 0x6163b2868e808f 0x1674033c06710c1 0x11e0238514831b 0x164175828f047d)))) (q (q (q (w 0x89c4308757054a 0x409d82090176 0x23f40c6865106f6 0x60c2ac87b300a6) (w 0x80411881ea831b 0x2db45ad82690b76 0x21c04080bb0cf6 0xdec17580590002)) (q (w 0x29e43bd86510eae 0x60c0c6805310c2 0x217449381d480a7 0x1bd447e88f11042) (w 0x60e53c87b30f62 0x60c42e887d1ba5 0x1ec444b88f1031e 0x14c0eb88210f66))) (q (q (w 0x63615b806480a7 0x64600080bb19a1 0x6240cac24b051e 0xbac1bd86f50156) (w 0x286c04387ab0eae 0xa943d988fd1aae 0x2cec010418994f2 0x1dec0f582a10ac2)) (q (w 0x23f46eb82a514f2 0x42c36c419b8f66 0x66c139820111ce 0xbac3d988fd1bae) (w 0x286c04087ab0eae 0x89c0ca82a51aae 0x23ac40f8209108e 0x206c51d8ba10276))))) (q (q (q (q (w 0x1dc04381891046 0x18cc2ac86611436 0x1cc43428d5700a6 0x23f4477898114a2) (w 0x1d5c175837b0f66 0x432085c2a50f56 0x2ac086c26d0d7e 0x203c4018215116e)) (q (w 0x23f437a859d0216 0x1eac3ab82eb0f66 0x772085ca79054a 0x33443b08201042a) (w 0x62c00080bb0cf6 0x1bd402986330156 0x1eac3ab82eb06f6 0x355c50d8081010e))) (q (q (w 0x1dec15287b311fa 0x3140df418994f2 0x44ae881f0496 0x8405d80c1013a) (w 0x286c0c489d1104a 0x26046ab80530c66 0x1d5c175837b11de 0x8608582a50f56)) (q (w 0x2ac12580a10321 0x204410a88b71236 0x42c010880f1006 0x1d5c152837b05d6) (w 0x1ecc37a88fd0f56 0x4ec104402194f2 0x305c668878c8217 0x333c36c809d064e)))) (q (q (q (w 0x82442382270226 0x2e8409d885911d6 0x1dc62680871476 0x1a1447e88f1008e) (w 0x156452887b30f62 0x21a4413881300a6 0x2762ce8021153e 0x304087838512fd)) (q (w 0x36c053803d053e 0xafc04285270082 0x22644c088fd112e 0x4c43688ef0f66) (w 0x209c4348a9f013a 0x14c31980211026 0xaec193830e8043 0xe40698e068083))) (q (q (w 0xc9408580650002 0x16746eb81d50496 0x29e437a88610ab2 0x1ec447887b311fa) (w 0x394403a831d119a 0xe6410885d042a 0x22640d0817f1ab1 0x854429803910be)) (q (w 0xc7442e807500d6 0x75c00a81db1ca2 0x23bc4c088611042 0x1d403540218042) (w 0x540ed8e51063a 0x17140678b5a8073 0x14e0108559134e 0x305c46882c51a79))))))) (q (q (q (q (q (q (w 0xafc44c409d90de 0x1b2c45b809d01a7 0x23c402087b311fa 0xa7c4bf409d8f62) (w 0x246c02380c1021e 0x25c452886850a2a 0x42e3d888f10082 0x162c13681710a4d)) (q (w 0x42c14580db0f1a 0x1ecc44b85db013a 0xa5a04ec7b112e2 0x305c087897f1a7a) (w 0x162c1138313058a 0x219c104832f11a2 0x24c4020809d10d6 0x23c43d988fd00e2))) (q (q (w 0x141d641718f62 0x106c5ad837b0f1a 0x1bd466f87250b76 0xa2450d400594f2) (w 0xb42ff417f851e 0xc08c861b0da6 0x30400b83c312fe 0xa2c66585151036)) (q (w 0x25c453c86f50532 0x95c65587bf0f62 0x160c2bd8569104a 0x27446ab817f0aca) (w 0xe41187b3112e 0x286c40d80771c35 0x15a41dd80030cc2 0x32ac3df800502fe)))) (q (q (q (w 0x208c4e88829104a 0x1ecc44b8d5702e2 0xb6125818c8007 0x854002830f06f6) (w 0x20445c38ab5125a 0xc4078803102e 0x8402987b111e2 0x171456786e88007)) (q (w 0x2102002c27f01be 0x14e3e682091b02 0x1b2c046807b01a6 0x153404540df842a) (w 0x1ec145805301b6 0x85406f810b011a 0x225c47e86330bb6 0x14e3d889710f66))) (q (q (w 0x1f8c423834f0135 0x20fc0ff85290226 0x82465587cb1b02 0x20846ab807100a6) (w 0xc002880d00a7 0x11a001c0210ab2 0xc4a002ca510d0a 0x1042c58c111a2a)) (q (w 0x2343d888f11b66 0x19f46b640478102 0x304087822f04ae 0x25c428a891b0d96) (w 0x225c10a85650f62 0x8c4667408b8f66 0x159469483e10796 0x22a04dc215132e))))) (q (q (q (q (w 0x1fa045c0050a9a 0x246c365822f049e 0x37e1d3891a80ff 0x2e8422a83bb02ad) (w 0x1dc046883d08d6 0xc4c00a88cd01be 0x75c08987b111e2 0x840018821042a)) (q (w 0x8ac694410b90ba 0x176c4c3854d065e 0x4646c080b68233 0x34f43b088cd107a) (w 0xc5416280df011a 0x208408982150626 0x23c43d9889703ae 0x84085885d0f62))) (q (q (w 0x19a001c80d0006 0x1b2010c59d0516 0x23ec29582011826 0x16dc13680ab10b6) (w 0x21842c58cd90c26 0x92c0c280650ca2 0xb8c2ac802113f6 0xc0188a790dea)) (q (w 0x16740028087042a 0x19441528cd08043 0x1bcc0558315018a 0x84423818f0226) (w 0xb8c0028215010e 0x1bd452886850006 0x23c43d988fd14f2 0x21aa002c59d0f62)))) (q (q (q (w 0x16002886916b2 0x81459f85970c8d 0xc9465940218c5a 0x8540108847199e) (w 0x8607387b111e2 0x7ac3f1857b0281 0x172c010886900f2 0xc00280fd0b76)) (q (w 0x1653c877b0dea 0x86106829f13f5 0x22e4195810d1bad 0x854033c2a50f56) (w 0xb8c002880f1026 0x23f453c86f50006 0x16410859d0f66 0x95c036c3e102c5))) (q (q (w 0x10ec0bc8dd31132 0x22e419581811bae 0xc42ec868f10c2 0x225c47e8a790dea) (w 0x21aa03cc2150f66 0x22e4197837b0bb2 0x1bd403c88690f56 0x30c301407994f2)) (q (w 0x2844bf82c5062a 0x16041528dd71236 0x204449682151ba6 0xb8c03c880f1026) (w 0x23c43d9889711fa 0x1c9203cc7b112e2 0xa3c1dd84591ace 0x225c67e8a650d06)))))) (q (q (q (q (q (w 0x20a205bc0770f66 0xdec63b80b70bb2 0x20943d58059054a 0x208c401882713a2) (w 0x16001800500f2 0x1eca03cc21513f5 0x171407e40b7940a 0x38ea061c0050006)) (q (w 0x1400180c30062 0x37e08487188187 0x93c12b820d0331 0x23f405b82950a2a) (w 0x7d407440fd8f66 0x1f8c0b085010ff6 0x3dc0808d15108e 0x1a1428a8547038a))) (q (q (w 0x37c69e40e994a2 0x22041e3410b851a 0x162c435410d81ce 0x20fc3e5846b021a) (w 0x3f403b808d00f6 0x47c3ec40fd85c6 0x3a468a886b02c2 0x1f2c0858515038a)) (q (w 0x305c608829f0536 0x203c43380fd193a 0x1a14002800305c6 0x23c453c86f514a2) (w 0xeba074c0c30f62 0x26c2a6808304da 0x19f436087130ec6 0x37c043808d0cea)))) (q (q (q (w 0x10c31982150bb6 0x27431a4043901a 0x19415b830f0086 0x1bd403c891b0496) (w 0x23c43d9889714f2 0x10e01882150f62 0x22c0468a1f078d 0x176c319880d01ce)) (q (w 0x274406408b8532 0x3a410a80430116 0x10e06180050006 0x95c12780c111cd) (w 0x23f405b82950a2a 0x22e3d889710f66 0xeec2d3817f1131 0x11ac229845507d2))) (q (q (w 0x22c03b8c77143a 0x1ecc4df8d5705c6 0x20944e888031046 0x239c00b85688117) (w 0x71406080b10cf6 0x225c52886850a2a 0x26e3d889710f66 0xa3414582bf0ad1)) (q (w 0x22c14d8c170136 0x208c40189d1104a 0x30c3d988970086 0x1600182e3000a) (w 0x194181813104cd 0x11f455e861302ce 0x1400182070062 0xabc00f81828087))))) (q (q (q (q (w 0xbdc30988610b6e 0x1674021855900ca 0x7e00280030062 0x1e4045c2a510c1) (w 0x10c410801f0496 0x37c33d401f90ba 0x160410083c9102e 0x21444c825719fa)) (q (w 0x63c0c18dd71ba6 0xc442e85d9042a 0x1ec447e889711e2 0x2084021801f0f66) (w 0xc171800503ae 0x156405e89a68007 0xc9c1868cd0800b 0x2594152801f8156))) (q (q (w 0x23aa03cc8691172 0x334204dc5591476 0x194402082a50156 0x1e410a809b10c2) (w 0x23f453c86f5001e 0x4243d888f10f66 0x144ae8113108e 0x20a007c00302ba)) (q (w 0x1b0c6eb896504da 0x3c6568c4d1a7a 0x23f408481c50102 0x1ecc4ae86850dea) (w 0x262c0028a5114f2 0x20342ce800302ba 0x15fc0b140059042 0x1592007cdd31132)))) (q (q (q (w 0x225c009899700da 0x2262009c2150f66 0x2104036cdd300da 0x274086805280f3) (w 0x1b410a87cd08d6 0x14e10a87b3112e 0x3a036c21500f1 0x104033400f842a)) (q (w 0x1b40298013001e 0x1dc040885d042a 0x2574306898b038a 0x247453c86f502ba) (w 0x1e846ab86e11162 0x8c400c400f8f62 0x284145858b01b6 0x1ec43d08dd312e2))) (q (q (w 0x85402080d3049e 0x19ea009cd570dc2 0x234418982c5002e 0xa9460b807f065e) (w 0x24740208013052a 0x34c12b8d570dc2 0x1ec43d08dd307c2 0x204449682151132)) (q (w 0x14001800f101e 0x7c3d540059042 0x23c4218a671172 0x1bcc07b8109108e) (w 0x234043807712ba 0x24744588a790dea 0x4446f9400f9aae 0x19411381388027))))))))) (q (q (q (q (q (q (q (q (w 0xc5415b824b02f2 0xa4200bcd570dc2 0xb9400b80211bfe 0x37c18a83131a7a) (w 0x5e6ab891d0dc2 0x29e43bd89250c85 0xaec19389148033 0x704043808112fa)) (q (w 0xf7c077401f841a 0x245426d86910966 0x7c06280c71676 0xa3c00c85bf0b7a) (w 0x29443988017051a 0x211c43081c102ba 0x3c03b855b0026 0x7741004017800a))) (q (q (w 0x24c3f940198ec2 0x2ec0af883b0002 0x176400c8d3d0db2 0x1eac055832706f6) (w 0x210c32a88b916b2 0x29e43bd86f5011a 0x7040ae8d571162 0x215c60980188003)) (q (w 0x1eac05580ad064e 0x21b40c088b916b2 0x3c0008013002e 0x1dc2ad80050aba) (w 0x29e43bd86f5010e 0x25fc60b82908003 0x4e18980410656 0x7c23582730c85)))) (q (q (q (w 0xa3c2c5878d0fa2 0x21c69e8013051a 0x355c370891d00f6 0x4e0e0855b00e6) (w 0x7d4364806b10b5 0xcbc4c88d8d00ea 0x37c48a87ef0416 0x4c062816b02be)) (q (w 0x1b8403d815d0382 0x4e2ad80731aae 0x22c44ae86f30d35 0x1dc00980179aae) (w 0x11c146858a8027 0x1cba00fc08d108a 0x4c0e089a3130e 0x4039801f002e))) (q (q (w 0x29e46ab86f50dc2 0x603b855b000a 0x95c33d8041182d 0x4243708297052a) (w 0x355c48e8515021e 0xc3445c88608027 0x145453c86f50026 0x4c02c886c8027)) (q (w 0x5e0b282948027 0x1244be82e30411 0xdec65785bb0b4a 0xa242b983ad0b22) (w 0xa64038820b061a 0x25fa010c29f0536 0xa7c01082970082 0x1bd42ad8013002e))))) (q (q (q (q (w 0x23bc4e686e114f2 0x71448e810f0212 0x217c28a8d571162 0x208440680050002) (w 0x1a6437a81728003 0x3fa009c1c303fe 0xf2010cb050bf2 0x4ba020c661039a)) (q (w 0x1a6461887f300ea 0x11e0b9883b0dea 0xcbc193830b1195 0x1043d8829b053e) (w 0x1574023859d0cc2 0x3dc08988470042 0x7341d640138026 0x4c00240218dda))) (q (q (w 0x1da2009c001101a 0x17145dc8daf0c2e 0x104018804a8083 0x23437588451b66) (w 0x1c440680050026 0x33c52440138002 0xacc315876b0772 0x2a4c2c7802b17da)) (q (w 0x1714009807315aa 0x4e002800100e2 0x145448e808b002d 0x4c40680179aae) (w 0x7e406801f0057 0x20ea020c781108d 0x1f6c36c809f01ba 0xcac19683270032)))) (q (q (q (w 0x1dec45881c1064a 0x355c00787570f56 0x234319855d14f2 0x4c00f802b189a) (w 0x3e40680050002 0x67c05980dd0ecd 0x365c3e240138222 0x1c1c69e84851676)) (q (w 0xc9c398877b0032 0x1eac5288a790656 0x218400cc0870eae 0x4c42380110082) (w 0x14000855d0c66 0x4e007843b101a 0x5c03b80290fed 0x2034002800102ee))) (q (q (w 0x10400bc013001e 0x2d6400c401f901a 0x142ae801f10c2 0x211c007843b101a) (w 0x4fc0a14019802e 0x257437e81d310b6 0x44c00c81b31aae 0x3c0098017108e)) (q (w 0x20840028001101a 0x162d580648003 0x13cc5a68ac514e5 0x1762007c48117c2) (w 0x25c00040138062 0x5e20581248003 0x66000817b0071 0x7f405b815d0059)))))) (q (q (q (q (q (w 0x214c03a8c410d3a 0x1a140898e51107a 0x47a00fc1d714a2 0xaec10680b704da) (w 0x333c15289950053 0x249c4308c41026e 0x1b8437e81df1042 0x7a015c1d71aae)) (q (w 0xac0008861054a 0x7e00088210032 0x2b040a2841d0a21 0x2192015c3c51536) (w 0x4d4007802b09ea 0x1cfc4b8816b02de 0x12046af87230e62 0x214c52887b11886))) (q (q (w 0x7c41e808d0032 0x40eb88210226 0x20840898150801f 0xc0ae800103ae) (w 0x192007c097001e 0x18c2ad801f8b5e 0x33fc227800b0446 0x276c15b8913115a)) (q (w 0x3944466807503fa 0x120409a83bb1042 0x144a015c00103ae 0x294439f8c431782) (w 0x2084089802a805b 0x40eb8853001e 0xa2015c0970032 0x4dc6678995037a)))) (q (q (q (w 0x2184152832f005a 0x55c37e86e10776 0x39440ce80151aae 0x44c43288530902) (w 0xac04b81d71042 0xa600780190002 0xae09a83bb0059 0xf7c258841902a5)) (q (w 0x57409a81f91ce2 0x208400181130f8a 0xa4528873f0e62 0x25c00081d70902) (w 0x39440ce801910a6 0x3ac00540038002 0x17c10480690866 0x33fc6c08a931bf6))) (q (q (w 0x84c078402988d6 0xb4667816f02d6 0x1b841dd83df065e 0x546ab81571abe) (w 0x44c24088650876 0xa42ae81d71042 0x3c4668e51063a 0xc00c885303b6)) (q (w 0xaa00cc0970002 0x57402b88530902 0x75c41080430226 0x400c8e51001e) (w 0x640680970006 0xe6568a150fb5 0x192000c0a30001 0x103406c860b0bd6))))) (q (q (q (q (w 0x5240058033020e 0x35c2838c84801f 0x66310894d0062 0x6403a80050cb5) (w 0x6a40058035008a 0x18841b8800f1716 0x13405c40058002 0x1fc412189ed1b9a)) (q (w 0x32c6ec835116fa 0x24048811511b2 0x3c5c581a9000a 0x16000862106e2) (w 0x1dc004c6fb1041 0x19415b803500c2 0x6ac19285a90b56 0x1d40a58dd90cb6))) (q (q (w 0xdc4406862103ee 0x2e2c0d4831d0206 0x3762002c0050002 0x1bb4335832506f6) (w 0x203431086eb13ba 0x3762007c001063a 0x236445c805b064a 0x14437a809110c2)) (q (w 0x314c03e800b0d32 0x2034310800502ba 0x6a4081831d001e 0x1bba002c0011716) (w 0x22007c0011422 0x3764192883d011a 0xc74081880d0c42 0x32c00088d9056e)))) (q (q (q (w 0x45c581a911b2 0x244211800e8013 0x40c00280070012 0xc744068b8b0352) (w 0x1db403240058002 0x196c01181150b56 0x1fc4479813906a2 0x1e1b886211256)) (q (w 0x1c0028c79176d 0x404b8b8b0352 0x51c08e801e800b 0x74408381330f46) (w 0x26000849713be 0x432e8bbf0cbd 0xd5c0a38132801f 0xdec32840198aaa))) (q (q (w 0x14000801b001e 0x26004800f863a 0x2400fc0270d1d 0x26000831d000a) (w 0x324c4c18497001d 0x7c00480010032 0x2618e80050002 0x22c40448c770385)) (q (w 0x82c1dd84dd0e66 0x15544068ccd0446 0x2112007c8470002 0x22c43ce8cb70c7a) (w 0xeec26e87330e56 0x87c48187710af6 0x3c08d813b0412 0x31942828555101a))))))) (q (q (q (q (q (q (w 0x400488470206 0x2618e80050fae 0x272c2da8d53067d 0x197c1048627019e) (w 0x6c55e814d1362 0x3e00085c5009e 0x400780270031 0x1a6437a80208033)) (q (w 0x6e41e8cb7011a 0x2400c8103101a 0x1600287d7063a 0x1b5c63b808d0005) (w 0x22e415286f50dda 0x1604b80048007 0x263ed832d1035 0x6640681ff0ca9))) (q (q (w 0x7441dc80bd1a25 0x1f840f18820803f 0x404c8861054a 0x1a2c4304021811a) (w 0xd24212865c8047 0x57407b8cb103a2 0x262c0ff829906f6 0x1f5c0118661007a)) (q (w 0x8e41e80010042 0x18842ca8d7f1831 0x206c00481588053 0x8c423810303fe) (w 0x23fa004c31d0002 0x25fa001c0030fba 0xf4365817d05ce 0x1f8c3f28209044e)))) (q (q (q (w 0x7fc0848101021e 0x46c001886100e2 0x400280090aae 0xc7401087d7011a) (w 0x5b46ab40039042 0x206c41f8101000b 0xc7400080030fb6 0x40c0ff40038012)) (q (w 0x203418e8003107a 0x1e7a001c0a3012e 0x1f0c42e886510fa 0x36a004c0011042) (w 0x29a010c2a5002a 0x313a011c757109a 0xfdc5a384e11762 0xf4c04b83550936))) (q (q (w 0x1a5a015c001015e 0xac46c80cb034e 0x1bda015c001012e 0xac4fa83550012) (w 0x443082a5012e 0x27b408240098006 0x140c46c80cb1372 0x25c5c58371000e)) (q (w 0x1e00480030002 0x42aa87b714c1 0x8e01188468057 0xd410483d50621) (w 0xac08d80170276 0x8a00bc0010aaa 0x5c04b80070fae 0x3442003c0090006))))) (q (q (q (q (w 0x171401d89b9019e 0x32c5ea40098002 0x61c46b8e3b0047 0x2600b80010012) (w 0xa644148cc909b1 0x28342e28d451556 0x1ee42358aaa8057 0x203458d802b0fd6)) (q (w 0x1f5c08185c518ca 0x5c00380090022 0x1312003c003012e 0x46000819f029e) (w 0x25c3eb802110c1 0x9d2008c0030022 0x29dc4308621169e 0x400380110aae))) (q (q (w 0x25c3eb87568023 0x2192008c8610022 0x40da8097035e 0x235c01189ec8043) (w 0x8453140238002 0x8c0da80070a12 0x8600180110326 0x29d456884e1032d)) (q (w 0x235c21d80f507fe 0x8a4015c00114ee 0x400880210aae 0x2b2a008c0070006) (w 0xd443f88c791afa 0x400980970052 0x204a010c0070022 0x211c41081590eae)))) (q (q (q (w 0x25c00880210fae 0x32c46c40218002 0x141c5f984b916f6 0x10ec00880f50b1e) (w 0xb600180210002 0xee437780b51615 0x3b447c40318002 0xc649180310ba2)) (q (w 0x25c410800102b1 0x200c07288168067 0x1f5c019c8470066 0xb604b8011005a) (w 0xa41a888d71721 0x25c07a80f91b92 0x4400080030876 0x1c01685570042))) (q (q (w 0x1f5c00880328007 0x28c18e80970006 0x7fc0b6883e8007 0x12003c0011aae) (w 0x25c5c540058002 0x41c01a40118002 0x155424b89a9004e 0x3ec00c40218002)) (q (w 0x84423880d002e 0x64000868c8033 0x26e2008c0970022 0x1fc464281390b9a) (w 0x66001800110c6 0x8600180010252 0x310443082a50a2d 0x283a013c80d0f86)))))) (q (q (q (q (q (w 0x125c083800319aa 0x15b447d40298002 0xc00084970052 0x211c08980268053) (w 0x44014880d004f 0x41e940299042 0xbbc0408122805b 0x8cc72989e3001a)) (q (w 0x21f400581750256 0x1f0c493886510c2 0x101c07180550226 0x208401688470002) (w 0x840088029101a 0x49c27f801e801b 0x2a4083800b1696 0x2e0018001092e))) (q (q (w 0x249c3e1890f1079 0x3400588470226 0x2e40680110042 0xa6415184b70f7d) (w 0x42e28a870cc2 0x3400588031036 0x2e04b800d0366 0x2082006c0011715)) (q (w 0x2d0c11e880d004e 0xc00080190a02 0x25c430868b001a 0x4e45a389ca801b) (w 0x44dc89ef0032 0x5c07040118b8a 0x332412940198002 0x152c000882910d6)))) (q (q (q (w 0x7e00c80110dd2 0x2084089832f0035 0x640078847003e 0x1a7c3e8400f8022) (w 0x1f4200dc2990546 0x44c00d8a0904a2 0x6e2e288291992 0x74c37a86d7006d)) (q (w 0x211c00d8821065e 0x2c00c800f0012 0x25c406800d0022 0xc00082348013) (w 0x36483863c8017 0x3e2e2847d0cbd 0x240c682802501e5 0x4600085550006))) (q (q (w 0x8dc11c80c902b5 0x46c1048011043e 0x5c09e822d0276 0x540ed80030aaa) (w 0x1d4007800b119a 0x4600080091ca2 0x2a542f2841f08c9 0xf0436e84f512c2)) (q (w 0x27f4189800d0c12 0x4442e87c310fa 0x294089832f054a 0x21940eb8821119a) (w 0x1d400788610016 0x25c40680091ca2 0x36d42998c188013 0x4c06686211686))))) (q (q (q (q (w 0x2d0a005c0030002 0x334310800d817e 0x3e2c780030002 0x460008aef14e9) (w 0x1a005c00f0015 0x40aa81f10242 0x155c008800b0aae 0x2dea005c0090016)) (q (w 0x2082007c0750a6e 0x44c48a400b8016 0x130446c8847056e 0xc941dc87a70976) (w 0x26e42198b43013e 0x36d41048c3701ae 0x400180130c42 0x36d410440118012))) (q (q (w 0x163c02e862100e2 0x4600880030002 0x34400e850107ed 0x5e00180011266) (w 0x2400580110aae 0x3442808c1e8033 0x1c44998a75190a 0x6400080f90006)) (q (w 0x2c00480110aae 0x15ec30088b88023 0x2d0c04f893d064a 0x35c4dc84c50b76) (w 0x4c3108db50412 0x209c15280010006 0x3449e40138012 0x163c00180010c42)))) (q (q (q (w 0xac04a400d8026 0x449980d1003a 0x155c00b80090006 0x240058011001a) (w 0x2084675800b901a 0x125c05a8c46801b 0x354c26340118002 0x1744299865e8027)) (q (w 0x2c2c308812d0772 0x4600084970022 0x44c0ff80311079 0x460068011108e) (w 0x21146d9872f0b15 0x1ec447881ff0a2a 0xbc3638444802f 0x249c41e8c41197a))) (q (q (w 0x5c07b885f10ca 0x2400587b30e42 0x400680110692 0x4e41588ab08033) (w 0x13fc64c80231bde 0xd24001819311f6 0x3400480190002 0xfc08b40198022)) (q (w 0x1a141978d8d10b6 0x1c40008a5102b2 0x44c28a801700f6 0x2c0088019108e) (w 0x21aa006c821001a 0x89c0b44011865e 0x82404288d10fb2 0x217c42e87c310ca)))))))) (q (q (q (w 0x1c347810900e2 0x1ec44788a790dea 0x408d87b311fa 0x2140cc40078aae) (w 0x21ac1938081000a 0x2d643ab80590156 0x1c11488610302 0x23f453c86f50002)) (q (w 0x5b400840058f66 0x14423811302b2 0x3400480011aae 0x25c40688210016) (w 0x3542ab8c2c800b 0x400780751936 0x2472880150006 0x1bc3774003800a))) (q (q (w 0x233403a85371836 0x40028e5100ae 0xfa45d48cbc800f 0x32ec2d280b708b2) (w 0xb9c08f8273049e 0x1dec37a82a5132a 0x326c009400b94f2 0x1c423e8c6b0412)) (q (w 0x8343e1800b10c2 0x1d41978137199e 0x39440ce88cd10be 0x273400188650002) (w 0x243d888f111de 0x1c00281d71042 0x518097101a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h96 h97 h100 h112 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3959,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1886,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u23 Z314 23),(R u82 Z1119 82),Z2076,Z3333⟩,⟨Z518,(R u82 Z1332 82),Z2259,Z3632⟩,⟨Z652,(R u32 Z1503 32),Z2654,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4041 u48 48) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,(R u34 Z1922 34),(R u126 Z2992 126)⟩,⟨(R Z349 u87 87),(R u23 Z1189 23),(R Z2112 u97 97),Z3465⟩,⟨Z543,(R u95 Z1384 95),(R Z2324 u111 111),Z3684⟩,⟨Z694,(R u32 Z1617 32),(R (R Z2721 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),(R Z1982 u55 55),Z3112⟩,⟨(R u1 Z420 1),Z1247,(R u98 Z2154 98),Z3521⟩,⟨Z575,Z1418,(R u63 Z2396 63),Z3742⟩,⟨Z735,Z1754,(R (R Z2778 u50 50) u62 62),Z3902⟩⟩,⟨⟨⟨Z244,(R (R Z4137 u48 48) u112 112),Z244,Z244⟩,Z1069,Z2027,(R u126 (R Z3228 u125 125) 126)⟩,⟨Z471,(R Z1286 u81 81),Z2198,Z3579⟩,⟨Z620,Z1464,Z2604,Z3799⟩,⟨Z782,(R u34 Z1802 34),(R Z2881 u55 55),(R (R Z3931 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3970,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1893,Z2948⟩,⟨Z318,(R u23 Z1130 23),(R Z2089 u33 33),Z3341⟩,⟨Z524,Z1343,(R (R Z2275 u100 100) u112 112),Z3639⟩,⟨Z659,Z1532,(R Z2670 u50 50),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u98 Z1937 98),(R u126 Z2998 126)⟩,⟨Z380,(R u32 Z1197 32),Z2117,Z3473⟩,⟨Z548,Z1398,(R (R Z2328 u111 111) u125 125),Z3697⟩,⟨Z705,(R u32 (R Z1627 u31 31) 32),Z2732,Z3875⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1021,Z1988,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z434 65),(R Z1256 u17 17),(R u98 Z2161 98),Z3539⟩,⟨Z593,Z1429,(R u63 Z2402 63),Z3763⟩,⟨(R Z750 u31 31),Z1766,Z2783,(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,Z1076,Z2041,(R u63 Z3269 63)⟩,⟨Z489,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3593⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨(R u32 Z791 32),Z1852,Z2898,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3976,(R u1 Z100 1),(R u1 Z100 1)⟩,Z926,(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨Z328,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2096,Z3424⟩,⟨Z530,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3649⟩,⟨Z665,(R u126 Z1536 126),Z2680,Z3841⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4056 u48 48) u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z985 18),(R u98 Z1944 98),(R Z3015 u114 114)⟩,⟨Z401,Z1227,(R u34 Z2128 34),Z3493⟩,⟨Z558,Z1403,Z2362,Z3722⟩,⟨Z720,(R u32 (R Z1631 u31 31) 32),(R (R Z2747 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1032,(R Z2006 u111 111),(R Z3123 u128 128)⟩,⟨(R u65 Z443 65),Z1265,Z2172,Z3553⟩,⟨Z612,(R Z1441 u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3774⟩,⟨Z761,Z1789,(R u126 Z2793 126),Z3916⟩⟩,⟨⟨⟨Z293,Z4163,Z293,Z293⟩,(R u18 Z1089 18),(R (R Z2059 u100 100) u112 112),Z3318⟩,⟨Z498,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3602⟩,⟨Z634,Z1478,(R (R Z2641 u119 119) u123 123),Z3810⟩,⟨Z805,Z1867,(R (R Z2907 u119 119) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z941 u17 17),(R u34 Z1910 34),Z2968⟩,⟨Z335,Z1182,Z2103,Z3460⟩,⟨Z536,Z1370,Z2307,Z3670⟩,⟨Z669,(R u127 (R u95 Z1592 95) 127),(R (R Z2697 u100 100) u114 114),Z3849⟩⟩,⟨⟨⟨Z184,Z4063,Z184,Z184⟩,(R u82 Z999 82),Z1955,(R Z3093 u59 59)⟩,⟨Z405,Z1236,(R u98 Z2145 98),Z3500⟩,⟨Z562,(R u32 Z1411 32),(R u126 Z2374 126),Z3735⟩,⟨Z724,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R (R Z2752 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4129,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1043,Z2011,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u65 Z450 65),Z1280,(R Z2191 u59 59),Z3574⟩,⟨Z616,Z1447,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨(R Z772 u111 111),(R (R Z1794 u97 97) u100 100),(R Z2802 u114 114),Z3924⟩⟩,⟨⟨(R u23 Z306 23),(R u82 Z1109 82),Z2065,Z3324⟩,⟨Z513,(R u82 Z1325 82),Z2233,Z3617⟩,⟨Z646,(R Z1498 u125 125),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1875 u33 33),Z2912,(R (R Z3952 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3964,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z906 82),Z1887,(R (R Z2938 u59 59) u61 61)⟩,⟨Z315,(R u82 Z1120 82),Z2077,Z3335⟩,⟨Z519,(R u82 Z1334 82),Z2265,Z3633⟩,⟨Z653,Z1506,Z2656,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z964 u81 81) u87 87),Z1929,Z2994⟩,⟨(R Z352 u87 87),(R u32 (R u23 Z1190 23) 32),(R Z2114 u97 97),Z3467⟩,⟨Z545,(R Z1391 u123 123),(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨Z702,(R u32 Z1618 32),(R (R Z2722 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4110,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1010 82),(R Z1983 u55 55),Z3113⟩,⟨(R u1 Z421 1),Z1248,(R u98 Z2157 98),Z3524⟩,⟨Z579,Z1423,(R u63 Z2398 63),Z3745⟩,⟨(R Z747 u31 31),Z1763,(R (R Z2779 u50 50) u62 62),Z3906⟩⟩,⟨⟨⟨Z262,(R (R Z4138 u48 48) u112 112),Z262,Z262⟩,(R (R Z1070 u81 81) u87 87),Z2030,(R (R u126 Z3229 126) u128 128)⟩,⟨Z472,Z1288,Z2200,Z3582⟩,⟨Z621,(R (R Z1469 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨(R u32 Z783 32),(R u34 Z1811 34),(R Z2883 u55 55),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3971,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z917,Z1894,Z2958⟩,⟨(R u23 Z319 23),(R u23 Z1132 23),Z2091,Z3352⟩,⟨Z525,Z1344,Z2276,Z3641⟩,⟨Z660,(R u126 Z1533 126),(R Z2671 u50 50),Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u98 Z1938 98),(R u126 Z3003 126)⟩,⟨Z395,(R u32 Z1200 32),(R u34 Z2119 34),Z3488⟩,⟨Z551,(R u32 Z1399 32),Z2329,Z3716⟩,⟨Z712,(R u32 (R Z1628 u31 31) 32),Z2733,Z3880⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4119,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,Z1991,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z437 65),(R Z1259 u17 17),(R u98 Z2163 98),Z3540⟩,⟨Z595,Z1430,Z2488,Z3765⟩,⟨(R u95 Z753 95),(R Z1768 u33 33),(R u126 Z2787 126),Z3912⟩⟩,⟨⟨⟨Z282,Z4156,Z282,Z282⟩,(R u18 Z1077 18),Z2047,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z491,(R u18 Z1299 18),(R Z2218 u111 111),Z3594⟩,⟨Z631,(R u95 Z1474 95),Z2623,Z3806⟩,⟨(R u32 Z794 32),Z1854,Z2901,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3977,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z934 23),(R Z1901 u97 97),(R Z2963 u125 125)⟩,⟨Z330,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2097,Z3427⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3651⟩,⟨Z666,(R u126 Z1545 126),Z2682,Z3845⟩⟩,⟨⟨⟨Z172,Z4059,Z172,Z172⟩,Z995,(R u98 Z1948 98),Z3071⟩,⟨Z402,(R (R Z1229 u87 87) u96 96),(R u34 Z2131 34),Z3495⟩,⟨Z559,Z1404,(R u126 Z2363 126),Z3724⟩,⟨Z721,(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4124 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1037 23),(R (R Z2008 u111 111) u119 119),(R u126 Z3220 126)⟩,⟨(R u65 Z446 65),Z1267,Z2174,Z3559⟩,⟨Z613,(R Z1442 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3784⟩,⟨(R u95 Z762 95),Z1790,(R u126 Z2794 126),Z3918⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1094 18),(R (R Z2062 u100 100) u112 112),Z3319⟩,⟨(R Z509 u66 66),(R u82 Z1319 82),Z2223,Z3613⟩,⟨Z637,Z1479,(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨Z808,Z1868,(R (R Z2909 u119 119) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,Z951,(R u34 Z1911 34),Z2969⟩,⟨Z341,(R u32 (R u23 Z1184 23) 32),Z2106,Z3462⟩,⟨Z539,(R u95 Z1372 95),Z2309,Z3671⟩,⟨Z670,(R u127 (R u95 Z1595 95) 127),(R (R Z2699 u100 100) u114 114),Z3854⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4104,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u82 Z1000 82),Z1958,(R Z3094 u59 59)⟩,⟨Z406,Z1239,(R u98 Z2148 98),Z3505⟩,⟨Z563,(R u32 Z1412 32),(R u126 Z2375 126),Z3737⟩,⟨Z725,Z1746,Z2753,Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4131,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1048 u17 17),Z2014,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u65 Z452 65),(R Z1282 u81 81),(R Z2193 u59 59),Z3575⟩,⟨Z617,Z1452,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3791⟩,⟨Z777,(R (R Z1795 u97 97) u100 100),Z2859,Z3928⟩⟩,⟨⟨(R u23 Z308 23),(R u82 Z1113 82),Z2067,Z3325⟩,⟨Z515,(R u82 Z1328 82),(R Z2245 u48 48),Z3618⟩,⟨Z648,Z1500,Z2647,Z3826⟩,⟨(R (R Z828 u96 96) u112 112),Z1880,Z2920,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3965,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),Z1888,Z2946⟩,⟨(R u23 Z316 23),(R u82 Z1121 82),Z2080,Z3337⟩,⟨Z520,Z1337,(R (R Z2270 u100 100) u112 112),Z3635⟩,⟨Z654,(R u32 Z1512 32),Z2664,Z3832⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z966 u81 81) u87 87),(R u98 Z1932 98),Z2995⟩,⟨Z353,(R u32 (R u23 Z1191 23) 32),(R Z2115 u97 97),Z3469⟩,⟨Z546,Z1394,(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨Z703,(R u32 Z1620 32),(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4112,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1011 82),(R Z1984 u55 55),Z3117⟩,⟨(R u1 Z423 1),Z1251,(R u98 Z2158 98),Z3536⟩,⟨Z588,Z1424,(R u63 Z2399 63),Z3746⟩,⟨(R Z748 u31 31),Z1764,(R u126 Z2781 126),Z3907⟩⟩,⟨⟨⟨Z275,(R (R Z4139 u48 48) u112 112),Z275,Z275⟩,(R (R Z1071 u81 81) u87 87),(R Z2033 u48 48),(R u63 Z3235 63)⟩,⟨(R Z484 u2 2),(R u18 Z1290 18),Z2205,Z3589⟩,⟨Z622,(R (R Z1470 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨(R u32 Z785 32),(R u34 Z1815 34),(R Z2884 u55 55),Z3935⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3972 u48 48) u112 112),Z88,Z88⟩,(R u23 Z922 23),Z1898,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u23 Z320 23),(R u23 Z1135 23),Z2093,Z3384⟩,⟨Z528,Z1349,Z2281,Z3642⟩,⟨Z663,Z1534,(R Z2673 u50 50),Z3839⟩⟩,⟨⟨⟨Z139,Z4054,Z139,Z139⟩,(R u18 Z981 18),(R u98 Z1942 98),(R u126 Z3004 126)⟩,⟨Z399,(R u32 Z1202 32),(R u34 Z2122 34),Z3489⟩,⟨Z554,(R u32 Z1400 32),(R (R Z2355 u48 48) u62 62),Z3719⟩,⟨Z718,(R u32 (R Z1629 u31 31) 32),Z2736,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4120,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1025 23),Z1997,(R Z3121 u123 123)⟩,⟨(R u65 Z440 65),(R Z1260 u17 17),Z2166,Z3542⟩,⟨Z600,Z1436,Z2499,Z3771⟩,⟨(R u95 Z756 95),(R Z1769 u33 33),(R u126 Z2788 126),Z3913⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,(R u18 Z1081 18),Z2053,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z492,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨Z632,(R u95 Z1475 95),Z2630,Z3808⟩,⟨(R Z799 u48 48),Z1860,Z2904,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3978,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z935 23),(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨Z331,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2100,Z3439⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3652⟩,⟨Z667,(R u126 Z1546 126),Z2691,Z3847⟩⟩,⟨⟨⟨Z173,Z4060,Z173,Z173⟩,(R u82 Z997 82),(R u98 Z1949 98),Z3091⟩,⟨Z403,(R (R Z1230 u87 87) u96 96),(R u34 Z2134 34),Z3496⟩,⟨Z560,(R u32 Z1406 32),Z2364,Z3726⟩,⟨Z722,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2750 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4127,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u23 Z1038 23),(R (R Z2009 u111 111) u119 119),(R u126 Z3222 126)⟩,⟨(R u65 Z447 65),Z1268,Z2179,Z3560⟩,⟨Z614,(R Z1443 u96 96),Z2525,Z3786⟩,⟨(R u95 Z764 95),Z1791,Z2795,Z3919⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1103 82),(R (R Z2063 u100 100) u112 112),Z3321⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),Z2226,Z3614⟩,⟨Z638,(R u95 Z1485 95),(R Z2644 u123 123),Z3816⟩,⟨Z814,Z1872,(R (R Z2910 u119 119) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z952,(R u34 Z1916 34),(R (R Z2990 u50 50) u62 62)⟩,⟨Z344,(R u23 Z1186 23),Z2109,Z3463⟩,⟨Z541,(R u95 Z1373 95),Z2320,Z3682⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),Z2700,Z3858⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R Z4105 u48 48) u112 112),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u82 Z1007 82),Z1971,(R Z3096 u59 59)⟩,⟨(R u1 Z414 1),Z1242,(R u98 Z2151 98),Z3512⟩,⟨Z564,(R u32 Z1413 32),(R Z2377 u112 112),Z3738⟩,⟨Z726,Z1751,Z2756,Z3897⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4135 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,Z2017,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z455,(R Z1283 u81 81),(R Z2195 u59 59),Z3577⟩,⟨Z618,Z1453,Z2594,Z3792⟩,⟨Z779,(R (R Z1796 u97 97) u100 100),Z2872,Z3929⟩⟩,⟨⟨Z309,(R u82 Z1114 82),Z2070,Z3327⟩,⟨Z516,(R u82 Z1329 82),Z2252,Z3619⟩,⟨Z650,(R u32 Z1501 32),Z2652,Z3827⟩,⟨(R (R Z829 u96 96) u112 112),Z1881,(R (R Z2933 u59 59) u61 61),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),Z1892,Z2947⟩,⟨(R u23 Z317 23),Z1126,Z2083,Z3339⟩,⟨Z522,Z1341,(R (R Z2271 u100 100) u112 112),Z3637⟩,⟨Z657,(R Z1525 u62 62),Z2665,Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u98 Z1936 98),(R u126 Z2997 126)⟩,⟨Z372,(R u23 Z1192 23),(R Z2116 u97 97),Z3471⟩,⟨Z547,(R u32 Z1395 32),(R Z2327 u125 125),Z3691⟩,⟨Z704,(R u32 Z1623 32),(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4115 u48 48) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),Z1985,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z424 1),Z1254,(R u98 Z2160 98),Z3538⟩,⟨Z590,Z1428,(R u63 Z2401 63),Z3756⟩,⟨(R Z749 u31 31),Z1765,Z2782,Z3908⟩⟩,⟨⟨⟨Z276,Z4153,Z276,Z276⟩,(R (R Z1072 u81 81) u87 87),Z2040,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z486,(R u18 Z1293 18),Z2211,Z3591⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨(R u32 Z789 32),Z1824,Z2897,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3975,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z924 23),(R Z1899 u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨Z322,(R u23 Z1141 23),Z2094,Z3417⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),Z2283,Z3644⟩,⟨Z664,(R u126 Z1535 126),Z2678,Z3840⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,(R u18 Z983 18),(R u98 Z1943 98),(R u126 Z3010 126)⟩,⟨Z400,Z1224,(R u34 Z2125 34),Z3491⟩,⟨Z556,(R u32 Z1401 32),(R u126 Z2361 126),Z3721⟩,⟨Z719,(R u32 (R Z1630 u31 31) 32),Z2745,Z3882⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4121,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u23 Z1027 23),(R (R Z2005 u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z441 65),Z1264,Z2170,Z3543⟩,⟨Z606,Z1440,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3773⟩,⟨(R u95 Z758 95),(R Z1770 u33 33),Z2789,Z3914⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,(R u18 Z1087 18),(R (R Z2058 u100 100) u112 112),Z3317⟩,⟨Z497,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨Z633,(R u95 Z1476 95),Z2636,Z3809⟩,⟨Z804,Z1866,(R (R Z2906 u119 119) u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z936 23),Z1905,Z2965⟩,⟨Z333,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2102,Z3451⟩,⟨Z534,(R u95 Z1368 95),(R Z2302 u61 61),Z3665⟩,⟨Z668,(R Z1547 u96 96),(R (R Z2696 u100 100) u114 114),Z3848⟩⟩,⟨⟨⟨Z175,Z4061,Z175,Z175⟩,(R u82 Z998 82),(R u98 Z1950 98),(R Z3092 u59 59)⟩,⟨Z404,Z1235,(R u34 Z2137 34),Z3498⟩,⟨Z561,(R u32 Z1407 32),(R u126 Z2365 126),Z3733⟩,⟨Z723,(R u98 Z1739 98),(R Z2751 u125 125),Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4128,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u23 Z1039 23),(R (R Z2010 u111 111) u119 119),(R u126 Z3223 126)⟩,⟨(R u65 Z449 65),Z1277,Z2185,Z3572⟩,⟨Z615,(R Z1445 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩,⟨(R u95 Z767 95),Z1792,(R u126 Z2799 126),Z3923⟩⟩,⟨⟨Z300,(R u82 Z1107 82),Z2064,Z3323⟩,⟨Z512,(R u82 Z1323 82),Z2231,Z3616⟩,⟨Z645,(R u95 Z1487 95),(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1874 u33 33),(R Z2911 u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,Z953,(R u34 Z1917 34),(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z347 u87 87),(R u32 (R u23 Z1187 23) 32),(R Z2111 u97 97),Z3464⟩,⟨Z542,(R u95 Z1379 95),(R (R Z2323 u111 111) u125 125),Z3683⟩,⟨Z690,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2710,Z3860⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,(R u82 Z1008 82),(R Z1979 u55 55),Z3111⟩,⟨(R u1 Z417 1),Z1245,(R u98 Z2152 98),Z3517⟩,⟨Z565,Z1414,(R u63 Z2394 63),Z3739⟩,⟨Z729,Z1752,Z2757,Z3901⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4136 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1058,Z2021,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z459,(R Z1285 u81 81),(R Z2196 u59 59),Z3578⟩,⟨Z619,Z1455,Z2598,Z3794⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),(R Z2880 u55 55),Z3930⟩⟩,⟨⟨(R u23 Z310 23),(R u82 Z1115 82),Z2074,Z3328⟩,⟨Z517,(R u82 Z1331 82),Z2253,Z3620⟩,⟨Z651,(R u32 Z1502 32),Z2653,Z3829⟩,⟨(R u18 Z890 18),Z1882,(R (R Z2934 u59 59) u61 61),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
