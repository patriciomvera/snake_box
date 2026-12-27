import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1106479 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772698647) (lf 6376087639) (lf 3506535)) (node (lf 1204243) (lf 811075) (lf 68727060930605) (lf 119856968712216)) (node (lf 10551960982613777399830) (lf 14832738445) (lf 136905573990584) (lf 117659958689846)) (node (lf 6862972516324592599178) (lf 52232775721031) (lf 3326251) (lf 6862972516324592599178))) (node (node (lf 13356032135) (lf 3825655849) (lf 63229100089443) (lf 3539313)) (node (lf 1237015) (lf 127008023109831) (lf 1657395039200706640) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 1712209) (lf 1711438235534524524) (lf 138550948364346)) (node (lf 97318524510375) (lf 1777753) (lf 3522871) (lf 97318524510375))) (node (node (lf 7453250302387237781643) (lf 32439015923739) (lf 127008828350631) (lf 3416479)) (node (lf 48929945346069) (lf 15638077641) (lf 16443662547) (lf 16643981342)) (node (lf 100616656707719) (lf 16174948497) (lf 8658067569) (lf 126458199326806)) (node (lf 1466419) (lf 16711884953) (lf 3227973) (lf 1466419))) (node (node (lf 113809185431691) (lf 516143) (lf 136905372803241) (lf 113259361976336)) (node (lf 50031738740763) (lf 1053962173398221003) (lf 139104933028021) (lf 16644333688)) (node (lf 15637881001) (lf 981902380739747986) (lf 3522833) (lf 131956831289446)) (node (lf 8929061900174174208146) (lf 1810525) (lf 3539287) (lf 8929061900174174208146)))) (node (node (node (lf 1204363) (lf 11437260579666835849238) (lf 6376054815) (lf 3441003)) (node (lf 12013707411) (lf 1745101) (lf 132507057873101) (lf 133051108442136)) (node (lf 10805813401) (lf 12322848423588720623686) (lf 2072811) (lf 131953610063926)) (node (lf 11879686315) (lf 12617996333166656897094) (lf 3457327) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 8120639529) (lf 133056343859362) (lf 3473779)) (node (lf 47832447000599) (lf 1035945575865450695) (lf 132506990739664) (lf 11677319198)) (node (lf 1482921) (lf 114912858316945) (lf 16980549853) (lf 16643981379)) (node (lf 792729753094504590) (lf 66526426767385) (lf 3473723) (lf 792729753094504590))) (node (node (lf 918820095555379338) (lf 11584834533905444192282) (lf 127558852591782) (lf 3359103)) (node (lf 119307817394327) (lf 1663051) (lf 1099011914909499570) (lf 13825761358)) (node (lf 127005875298439) (lf 63228026200147) (lf 1056881) (lf 136353804124246)) (node (lf 63225878470707) (lf 52233044189267) (lf 3408207) (lf 63225878470707))) (node (node (lf 113811198697607) (lf 4228309039) (lf 1925227) (lf 128652524994576)) (node (lf 120407060603019) (lf 1679437) (lf 1135043461982617780) (lf 102266258800686)) (node (lf 58827831877675) (lf 6241820755) (lf 3359007) (lf 131957099724906)) (node (lf 12416622771) (lf 14832853205) (lf 3473755) (lf 12416622771)))) (node (node (node (lf 1543626759) (lf 828762948696850582) (lf 14832771233) (lf 3178861)) (node (lf 14161207443) (lf 56630687948871) (lf 132507057627309) (lf 95667980976156)) (node (lf 319523) (lf 114912858300615) (lf 1990875) (lf 113262180548666)) (node (lf 11879686285) (lf 119311441748167) (lf 3277107) (lf 11879686285))) (node (node (lf 5033517067) (lf 101717107875993) (lf 893029) (lf 3408249)) (node (lf 100615582834835) (lf 1646665) (lf 1085497268139327664) (lf 13825064990)) (node (lf 30239724216359) (lf 14027448465) (lf 139104664527069) (lf 126457662455886)) (node (lf 96218677297294) (lf 14564384921) (lf 3375425) (lf 96218677297294))) (node (node (lf 43432789811215) (lf 103916399665309) (lf 66527500755017) (lf 3473791)) (node (lf 7969822190145161576584) (lf 50033081278475) (lf 66528306159669) (lf 15436374118)) (node (lf 3825541159) (lf 102157552558725185994768402) (lf 3326211) (lf 131956025983066)) (node (lf 102816619602099) (lf 12765570287955625000986) (lf 3539279) (lf 102816619602099))) (node (node (lf 1225023080250851336) (lf 175930450886712) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 1286173) (lf 7315496973) (lf 13872528070710125068344) (lf 126455514972206)) (node (lf 90067113590792198824411146) (lf 16443416787) (lf 3490079) (lf 133057014022256)) (node (lf 12685090997) (lf 16980353237) (lf 3318163) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 101167352037526) (lf 14765654176) (lf 3408241)) (node (lf 15944596496403) (lf 127007486189767) (lf 1135039063399170220) (lf 119857237147676)) (node (lf 1368227) (lf 936862535504150670) (lf 1794235) (lf 128655343566906)) (node (lf 1433647) (lf 118761685926086) (lf 3408183) (lf 1433647))) (node (node (lf 13624270987) (lf 136901614182553) (lf 1612345848116068390) (lf 3539321)) (node (lf 118209782145171) (lf 14564270279) (lf 1666395641519816754) (lf 15435874334)) (node (lf 56628540203047) (lf 132505178579089) (lf 1056831) (lf 136353267253326)) (node (lf 132503030849681) (lf 14564368537) (lf 3506497) (lf 132503030849681))) (node (node (lf 25840603750407) (lf 139100905906333) (lf 132506789404841) (lf 9663922192)) (node (lf 50029725442067) (lf 113813212455051) (lf 139104933028083) (lf 16107462768)) (node (lf 12416589993) (lf 133605361377491) (lf 3482023) (lf 15704342629)) (node (lf 102816619585683) (lf 14832853203) (lf 3408215) (lf 102816619585683))) (node (node (lf 114909770817679) (lf 21475885112) (lf 1941613) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 136905641107641) (lf 136351119769646)) (node (lf 129204227498123) (lf 9003002018649834406036) (lf 3309861) (lf 138554706460786)) (node (lf 16443154581) (lf 16980353181) (lf 3359079) (lf 16443154581))))) (node (node (node (node (lf 1138823) (lf 30239992635415) (lf 6376087631) (lf 3539303)) (node (lf 1812127763) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 10551960982613777399822) (lf 15906480269) (lf 136904768684216) (lf 119858981978166)) (node (lf 8633913990596238000266) (lf 52232775720983) (lf 3359023) (lf 8633913990596238000266))) (node (node (lf 110511187435657) (lf 3825655833) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 17044108140551) (lf 118211393151111) (lf 1657395039200673872) (lf 136349911810076)) (node (lf 1384611) (lf 62127843434513) (lf 1711438235534524508) (lf 14362001475)) (node (lf 97318524510351) (lf 48934106603545) (lf 3359035) (lf 97318524510351))) (node (node (lf 95117487743115) (lf 1414164371814629418) (lf 127558852821190) (lf 3441021)) (node (lf 48929945346057) (lf 15638143177) (lf 16443662515) (lf 16912449566)) (node (lf 127005875314855) (lf 8855378520966094717072) (lf 1056893) (lf 128657222615126)) (node (lf 32439284441139) (lf 136903761928345) (lf 3342661) (lf 32439284441139))) (node (node (lf 96216999387271) (lf 516127) (lf 1080992019110232232) (lf 117657408552976)) (node (lf 102814874558611) (lf 981897982156300426) (lf 136905641074869) (lf 16912449571)) (node (lf 15637749897) (lf 1089988771796639890) (lf 3522841) (lf 133056342933606)) (node (lf 1482805) (lf 68725718605853) (lf 3359067) (lf 1482805)))) (node (node (node (lf 1335435) (lf 101717107957927) (lf 6375989279) (lf 3457387)) (node (lf 14161191059) (lf 14228750536) (lf 132507057873069) (lf 136349643374616)) (node (lf 10805813393) (lf 12322848423588720623630) (lf 2072795) (lf 133053121708086)) (node (lf 12684992683) (lf 12617996333166656897046) (lf 3506479) (lf 12684992683))) (node (node (lf 1138699) (lf 8120639513) (lf 133056612294818) (lf 3539315)) (node (lf 30238650327059) (lf 963883583378350214) (lf 132506990739632) (lf 12214255646)) (node (lf 1482925) (lf 14027448521) (lf 16980549821) (lf 16912449603)) (node (lf 96768768688294) (lf 14564384981) (lf 3506491) (lf 96768768688294))) (node (node (lf 918828892453707914) (lf 12685107379) (lf 127008761233574) (lf 3383707)) (node (lf 101715631349909) (lf 50033081294923) (lf 2007157) (lf 14362001443)) (node (lf 6715398561535624495238) (lf 63228026216531) (lf 3162371) (lf 138552827412566)) (node (lf 92484965266054652776169490) (lf 52233044189211) (lf 3440975) (lf 92484965266054652776169490))) (node (node (lf 783705509597364358) (lf 4228309023) (lf 59930564976683) (lf 131951059927056)) (node (lf 120409073885339) (lf 6241755211) (lf 2039929) (lf 113261375242286)) (node (lf 32438747488267) (lf 5704933397) (lf 3408159) (lf 133056611369066)) (node (lf 12685058227) (lf 14832853197) (lf 3490139) (lf 12685058227)))) (node (node (node (lf 2617368583) (lf 101167352135846) (lf 14564335777) (lf 3260781)) (node (lf 12013756563) (lf 47834057990151) (lf 1135039063399415980) (lf 102265050841116)) (node (lf 352291) (lf 114912858267791) (lf 1990843) (lf 117660227125306)) (node (lf 15906250925) (lf 119311441748119) (lf 3309875) (lf 15906250925))) (node (node (lf 9597722763) (lf 136901614297257) (lf 1892455) (lf 3424633)) (node (lf 118207768879251) (lf 5973286983) (lf 1990771) (lf 14362001438)) (node (lf 56628003282983) (lf 132505178595473) (lf 139104664395965) (lf 128656685744206)) (node (lf 97318524526737) (lf 136903762043081) (lf 3408193) (lf 97318524526737))) (node (node (lf 43433863553039) (lf 103916399599773) (lf 66527500754985) (lf 3506559)) (node (lf 1269787) (lf 99739700883462732043010058) (lf 68727329415253) (lf 15704342563)) (node (lf 11879653543) (lf 120410953392339) (lf 3350935) (lf 133055537627226)) (node (lf 100617462112403) (lf 12765570287955624935450) (lf 3162451) (lf 100617462112403))) (node (node (lf 88520417992845) (lf 175930450886712) (lf 1630361895557480490) (lf 10200793112)) (node (lf 1279072873654468628) (lf 14027432139) (lf 13872528070709319761976) (lf 128654538260526)) (node (lf 102816082665643) (lf 14832836821) (lf 3522847) (lf 136355548954736)) (node (lf 12416622741) (lf 14832803997) (lf 3514795) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 100617260679318) (lf 14497218720) (lf 3441009)) (node (lf 99516071190675) (lf 113812943986823) (lf 1974385) (lf 126454307012636)) (node (lf 1400995) (lf 114363102478478) (lf 1135040162709586106) (lf 131953878499386)) (node (lf 1360121175480811558) (lf 118761685926038) (lf 3424567) (lf 1360121175480811558))) (node (node (lf 11476885643) (lf 833265998702641304) (lf 1612345298024710182) (lf 3187075)) (node (lf 118209782145159) (lf 15638012103) (lf 1666395641519685682) (lf 15704342558)) (node (lf 56628003266567) (lf 16174948553) (lf 778303) (lf 138552290541646)) (node (lf 132503030833297) (lf 136903762026649) (lf 3522881) (lf 132503030833297))) (node (node (lf 43432789794823) (lf 1135011022429913260) (lf 136904835915977) (lf 95667175669776)) (node (lf 50031738724379) (lf 129207314800843) (lf 136905641320661) (lf 16241279011)) (node (lf 11879653513) (lf 120410953375891) (lf 3514795) (lf 16107044965)) (node (lf 133603213631667) (lf 14832853195) (lf 3424599) (lf 133603213631667))) (node (node (lf 97317584773261) (lf 581699) (lf 68727060930667) (lf 102264782405656)) (node (lf 52228882915351) (lf 15906513101) (lf 136904835801273) (lf 138550143057966)) (node (lf 102816082649227) (lf 1761367) (lf 3326245) (lf 138555109113976)) (node (lf 1499191) (lf 139103053717661) (lf 3408231) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 11437260579666835947558) (lf 6376087583) (lf 3359083)) (node (lf 3422773267) (lf 1679561) (lf 110016824881924623227781164) (lf 128653061865496)) (node (lf 10551960982613777367054) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 126456051843126)) (node (lf 3020251149) (lf 52232641470535) (lf 3408175) (lf 3020251149))) (node (node (lf 756688309946753158) (lf 8120639543) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 30238650343447) (lf 127007486173319) (lf 132507057856721) (lf 138548935098396)) (node (lf 1482915) (lf 14027448525) (lf 1711438235534458972) (lf 16107044931)) (node (lf 97318524477583) (lf 48934106505241) (lf 3391803) (lf 97318524477583))) (node (node (lf 95118293049483) (lf 1414164371814629402) (lf 127558852821158) (lf 3473789)) (node (lf 10330573028832560988168) (lf 15638012041) (lf 16309313747) (lf 11678277678)) (node (lf 100617059360903) (lf 1728595) (lf 8658034801) (lf 131955757547606)) (node (lf 63225878454323) (lf 9150562459341049888920) (lf 3342667) (lf 63225878454323))) (node (node (lf 113811198713999) (lf 4228341807) (lf 1117020816129196200) (lf 119856431841296)) (node (lf 120407060603027) (lf 1053955576194228362) (lf 1117027414004367540) (lf 16912769148)) (node (lf 1400875) (lf 1089990970819895442) (lf 3391773) (lf 136354877866086)) (node (lf 7852171315) (lf 68725718556701) (lf 3391835) (lf 7852171315)))) (node (node (node (lf 1335443) (lf 101717107859607) (lf 14832836817) (lf 3506539)) (node (lf 10403111059) (lf 1630279) (lf 139104396091597) (lf 138548666662936)) (node (lf 10805780625) (lf 12322848423588720590862) (lf 2072763) (lf 136351656640566)) (node (lf 15906218155) (lf 12617996333166656798742) (lf 3522863) (lf 15906218155))) (node (node (lf 2885804043) (lf 101717107974297) (lf 827491) (lf 3252619)) (node (lf 30238650327047) (lf 1035941177416278150) (lf 132506990543024) (lf 12482723870)) (node (lf 98967590600866) (lf 132505178595529) (lf 16980484317) (lf 117661569302606)) (node (lf 96768768688270) (lf 14564384969) (lf 3522875) (lf 96768768688270))) (node (node (lf 1171471) (lf 12550824107) (lf 1908841) (lf 3408255)) (node (lf 119309428072601) (lf 58829979623499) (lf 68727597867123) (lf 14362632278)) (node (lf 8486285992611741450374) (lf 50033618214931) (lf 3187075) (lf 126458467762266)) (node (lf 92487031301390908245950482) (lf 51133398278219) (lf 3457359) (lf 92487031301390908245950482))) (node (node (lf 927820697673220230) (lf 4228243487) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 981886983818403986) (lf 5167996941) (lf 13872528070710125199448) (lf 117659421818926)) (node (lf 58827831894059) (lf 14564368595) (lf 3440927) (lf 136355146301546)) (node (lf 12148170901) (lf 16980353243) (lf 3539291) (lf 12148170901)))) (node (node (node (lf 13355786375) (lf 101167352135830) (lf 14765719760) (lf 3285391)) (node (lf 14161240211) (lf 56630151012359) (lf 1080994218401956012) (lf 113260167282716)) (node (lf 417827) (lf 113813078204559) (lf 1925339) (lf 119859250413626)) (node (lf 15906349229) (lf 119311441649815) (lf 3326259) (lf 15906349229))) (node (node (lf 10403045515) (lf 136901614297241) (lf 1612345848116297798) (lf 3449251)) (node (lf 100615582834823) (lf 7047028807) (lf 64329148424243) (lf 14630469662)) (node (lf 56628540153895) (lf 16174948557) (lf 1139544861982818492) (lf 131955220676686)) (node (lf 132503030849709) (lf 136903762043033) (lf 3440961) (lf 132503030849709))) (node (node (lf 25840603750411) (lf 139100906021021) (lf 136905372803303) (lf 3539327)) (node (lf 32437673631771) (lf 120410416455883) (lf 68727597867093) (lf 15704809578)) (node (lf 12416524455) (lf 133605092925651) (lf 3416479) (lf 136354072559706)) (node (lf 133602945179827) (lf 12765570287405265141786) (lf 3277139) (lf 133602945179827))) (node (node (lf 114908697059469) (lf 21475885118) (lf 15772442827) (lf 10939990040)) (node (lf 1279072873654468620) (lf 14832738507) (lf 136905641238745) (lf 131953073193006)) (node (lf 129204361732267) (lf 16443449557) (lf 3178789) (lf 138554572243056)) (node (lf 16443187381) (lf 16980353229) (lf 3309923) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 1515577) (lf 120960776274080) (lf 3457393)) (node (lf 954862087250813074) (lf 127008023060679) (lf 13577380161132188991568) (lf 128653330300956)) (node (lf 1466531) (lf 114363102445710) (lf 2072701) (lf 133053390143546)) (node (lf 1360121175480811534) (lf 118761685827734) (lf 3473719) (lf 1360121175480811534))) (node (node (lf 13624369291) (lf 1116994424494424216) (lf 128108608643271) (lf 3375485)) (node (lf 819738705199775878) (lf 13490512009) (lf 1666395090623021106) (lf 16107044894)) (node (lf 100617059377319) (lf 14027399313) (lf 210015311609918) (lf 119861129461846)) (node (lf 132503030800529) (lf 16711885001) (lf 3547567) (lf 132503030800529))) (node (node (lf 43433863667727) (lf 516155) (lf 136904835915945) (lf 100065222246416)) (node (lf 32437673615379) (lf 120410416439435) (lf 136905641320629) (lf 16241680498)) (node (lf 15637815465) (lf 133605092909203) (lf 3547567) (lf 16241279077)) (node (lf 133602945163411) (lf 14698569931) (lf 3473751) (lf 133602945163411))) (node (node (lf 114909770817677) (lf 614467) (lf 68726792478765) (lf 113259898847256)) (node (lf 52228882915343) (lf 14027432077) (lf 136905574121688) (lf 102266795671606)) (node (lf 129205167055019) (lf 52232775721043) (lf 3244331) (lf 129205167055019)) (node (lf 31339772796967) (lf 139103053652125) (lf 3424615) (lf 31339772796967))))) (node (node (node (node (lf 1335431) (lf 11437260579666835947542) (lf 6376054863) (lf 3391851)) (node (lf 5570453523) (lf 1745097) (lf 139104396091627) (lf 131951596797976)) (node (lf 86441664369572064459407374) (lf 1695823) (lf 2072819) (lf 128655075131446)) (node (lf 7315234859) (lf 52232641470487) (lf 3440943) (lf 7315234859))) (node (node (lf 900812294115631238) (lf 66524279136281) (lf 128658297348258) (lf 3424627)) (node (lf 47830836387863) (lf 127008023044231) (lf 132506789224625) (lf 1335326)) (node (lf 1417385) (lf 132505178595533) (lf 16980549869) (lf 16241279043)) (node (lf 96218744414351) (lf 66526426882073) (lf 3440955) (lf 96218744414351))) (node (node (lf 774704907479523466) (lf 1414164371814563866) (lf 1044962122311188646) (lf 3539325)) (node (lf 101715631349911) (lf 8560262142083443769480) (lf 16309182643) (lf 12483584058)) (node (lf 127005875364007) (lf 50033618231379) (lf 1056889) (lf 133055269191766)) (node (lf 32439284424723) (lf 1794139) (lf 3359055) (lf 32439284424723))) (node (node (lf 113811198697611) (lf 4228341791) (lf 1117024664621220008) (lf 126453501706256)) (node (lf 102814874558603) (lf 1053962173263995018) (lf 1135041812513849524) (lf 100067235512366)) (node (lf 32438747504683) (lf 1744981) (lf 3522845) (lf 138553901154406)) (node (lf 7852171285) (lf 12839492372788570325020) (lf 3440987) (lf 7852171285)))) (node (node (node (lf 89070240874630) (lf 100617327796375) (lf 14832836769) (lf 3539307)) (node (lf 12013723795) (lf 47834058006599) (lf 139104396091565) (lf 10469228572)) (node (lf 88521156264080) (lf 12322848423038629232654) (lf 1990891) (lf 138550679928886)) (node (lf 12685025453) (lf 12617996332616565440534) (lf 3162419) (lf 12685025453))) (node (node (lf 2885902347) (lf 136901614297269) (lf 860261) (lf 3375481)) (node (lf 47832447049751) (lf 1035945575462789254) (lf 132506722107568) (lf 548894)) (node (lf 1368103) (lf 16174948559) (lf 16980353213) (lf 119860592590926)) (node (lf 96768768655502) (lf 16711885015) (lf 3350935) (lf 96768768655502))) (node (node (lf 25840603766799) (lf 846779546229620890) (lf 66528037642343) (lf 3441023)) (node (lf 7969822186296669536392) (lf 58829979639883) (lf 66528306159701) (lf 14631067738)) (node (lf 8486322021408760414342) (lf 63227757748243) (lf 3293443) (lf 128657491050586)) (node (lf 92487031319405306755432466) (lf 12765570287955625001034) (lf 3490127) (lf 92487031319405306755432466))) (node (node (lf 44531361898505) (lf 21475344440) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 981886983818403978) (lf 7315628109) (lf 13872528070710125199416) (lf 119858445107246)) (node (lf 58827831861259) (lf 14832804051) (lf 3473695) (lf 138554169589866)) (node (lf 16443154611) (lf 14832853149) (lf 3244381) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 828762948696850582) (lf 14765719712) (lf 3375473)) (node (lf 14161436819) (lf 118211393167559) (lf 1135037413930401964) (lf 117658213859356)) (node (lf 811043) (lf 114363102478534) (lf 1925307) (lf 126456320278586)) (node (lf 8707709976289488486540) (lf 118211661586583) (lf 3359031) (lf 8707709976289488486540))) (node (node (lf 11476787339) (lf 136901614280857) (lf 1612345848116297766) (lf 3473785)) (node (lf 118209782161559) (lf 14027399367) (lf 1666395641519816786) (lf 827422)) (node (lf 30239724199943) (lf 14027432081) (lf 1056863) (lf 133054732320846)) (node (lf 132503030849705) (lf 16711885013) (lf 3473729) (lf 132503030849705))) (node (node (lf 43432789794827) (lf 139100905971869) (lf 132506789404873) (lf 85771570872336)) (node (lf 50029859676187) (lf 129206509478091) (lf 68727597867061) (lf 16107044899)) (node (lf 15637749927) (lf 118211795902611) (lf 3449251) (lf 138553095848026)) (node (lf 133602810945683) (lf 121510733439179) (lf 3359063) (lf 133602810945683))) (node (node (lf 97317584773263) (lf 175930450886712) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 88521223397517) (lf 15906480331) (lf 136905641238713) (lf 133052584837166)) (node (lf 102815948431499) (lf 16443482325) (lf 3260709) (lf 136355683172466)) (node (lf 16443220149) (lf 14832738461) (lf 3342691) (lf 16443220149)))) (node (node (node (lf 13355901063) (lf 3825655861) (lf 1859683) (lf 3482023)) (node (lf 954862087519248530) (lf 118210990497927) (lf 1657395039200706664) (lf 131951865233436)) (node (lf 1859747) (lf 113813011087502) (lf 14020102025498824900700) (lf 136351925076026)) (node (lf 1360121175480778766) (lf 118211594469526) (lf 3506487) (lf 1360121175480778766))) (node (node (lf 13624500363) (lf 1531963) (lf 128108608413863) (lf 3391869)) (node (lf 963853893275631750) (lf 14564335817) (lf 16443662563) (lf 16241279006)) (node (lf 96218610196615) (lf 132505178546321) (lf 8658067577) (lf 14362124374)) (node (lf 797232803100295312) (lf 14564270233) (lf 3178821) (lf 797232803100295312))) (node (node (lf 96216999387275) (lf 516151) (lf 136905372803273) (lf 102264245534736)) (node (lf 50029859659795) (lf 129206509461643) (lf 139104933028053) (lf 16643981347)) (node (lf 12416524425) (lf 1089990970954121427) (lf 3383707) (lf 128658296356966)) (node (lf 6863008549520194945170) (lf 990912328639266970) (lf 3490135) (lf 6863008549520194945170))) (node (node (lf 7674638247921714299016) (lf 680003) (lf 68727060930637) (lf 117657945423896)) (node (lf 10551816850382935736334) (lf 15906611405) (lf 136905574121656) (lf 113261912113206)) (node (lf 129204361715851) (lf 48934106587207) (lf 3309867) (lf 129204361715851)) (node (lf 31339772796951) (lf 9298154428528259072156) (lf 3457383) (lf 31339772796951))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10d23bec3590731 0x10da13dc27b0502 0xa2a3bfc111022e 0x192c2fc4781857e) (w 0x15a632585688f07 0x18d42c347858b62 0x1e1e32585b08b0f 0x1e16080878504e9)) (q (w 0x384080478981c2 0xdc035478b84c6 0x194194831a8f1b 0x13bc2ac86368653) (w 0x15742dd478f8bfe 0x16e23c9c2770f23 0x16e62b882770ab6 0x16d43cac6350c65))) (q (q (w 0x89413b84ef0f2f 0x18cc31a861a8f33 0x1e7627784a30f37 0x15cc278855d0c71) (w 0x1e8632585828f3f 0x14f23d1c44f09d9 0x1e9e2ad87a58ca6 0x1eae08287a98ae2)) (q (w 0x157c3d6c6490a79 0x1ec6325862e8f5f 0x18ce2ab863309e1 0x10d43d9c7830c5d) (w 0x168a3dac44f0f46 0x1e5c13b47b78c96 0x17fa3ddc4f10f73 0x18dc21d87bd8ab2)))) (q (q (q (w 0x9dc3c385828c6f 0x1ec63d885968f7f 0x19342aa85a50485 0x1f0e12e87c18a7a) (w 0x119a3c7c78f086d 0x5c18e47c582ae 0x1f2617987808f8f 0x192c30b47cb863a)) (q (w 0x1eb23e7c6490f9b 0x15ca3d6c55f04ba 0x16c413a45738aba 0x14f4324855f0fa3) (w 0x66a3eac25d0fa7 0x1e843e847d78272 0x15ba3ecc19d0fa3 0x66a3edc5890c3e))) (q (q (w 0x28410a47bf8f7e 0x97412f86fc8fbb 0x1f8607081028fbf 0x6723e5c7cb063d) (w 0x97437447e382da 0x163a3f3c2610fcb 0x4840e685750c76 0xaec21f84648b1f)) (q (w 0x1fae16c83168fd3 0xe723f6c1f509d1 0x17e23f7c2b7057e 0x1fc624e85f98f9a) (w 0x113c279879b093d 0x1fd629f87f388f6 0x9ca3fbc7db0205 0x1fee2af87f98b62))))) (q (q (q (q (w 0x16c20efc1e903bd 0x9cc12187fd8f6e 0x200624384a88fff 0xa0c2f7862d0b81) (w 0x20160a384449007 0xed622a83b50a05 0x13f2403c32f0835 0x1b34007480988be)) (q (w 0x20362af863c9017 0x9d22c1c583033d 0x15542d9880f84ba 0x187c2e648118c7e) (w 0x16c42af85828b9b 0x204e2a186c28b07 0x173a40ac33b0835 0x162e2c585cf8be6))) (q (q (w 0x16ca2abc5570b35 0x1ad240bc63f0c82 0x3a400748198802 0x192c2f1481b81ca) (w 0x207e2ad85aa903b 0x15ac410c6410b49 0x207e40f85ea9047 0x206e363881b0e29)) (q (w 0x39c367c6cf001d 0x3ae40d80eb01c6 0x3a40dc81d0c79 0x1b1c00748258dca) (w 0xa0c2a985c28d8f 0xcac14545538af6 0x106c1fa83f10af7 0xa8418b4827882e)))) (q (q (q (w 0x15ee1f5857a9053 0x1062327c64f0a79 0xee414583f5064a 0xa2a415c827077e) (w 0x148a416c3f507e2 0x15642c4482f8c7e 0x3bc00480ec9063 0x3be2d8880e81db)) (q (w 0x1d2a419c3250515 0x1cb241ac6c30812 0x1aca41bc6b10812 0x20de41b840b080e) (w 0x16c441cc64b0b2d 0x3fa41ec2091077 0x156c2cf479f8f3e 0x176e31a85da8b3f))) (q (q (w 0x21061c6883f8ada 0x15b22ebc64b0bad 0x157431045578aae 0x16c22ddc5bb0946) (w 0x211640788438f5e 0x14f42c4861f0ca1 0x15742c64589833e 0x172a423c19f0b1b)) (q (w 0x8943a448498bb6 0x51c10d484b8e02 0x18fe320863e909b 0x9122adc55b0ae1) (w 0x15c62d8855f0b46 0x1b3409645a3901e 0x1b96372812c8d9b 0x213e0bd80670361)))))) (q (q (q (q (q (w 0x1aaa428c0350361 0x1364280485384be 0x21561ad839a89b3 0x215e08c811d0435) (w 0x166241ec83d04f1 0x20b242cc2451042 0x19042f2485b8676 0xf4442fc5d910bb)) (q (w 0x218e2ab80fe90c3 0x216e361885b0d79 0x1052432c5470d81 0x117c416828b066a) (w 0x219e280850309be 0x21a63b384550ee9 0x1d22435c57301fd 0x17342b7486d8a8e))) (q (q (w 0x1d02438c30d10df 0x1ad2439c74508aa 0x177243ac6bf0696 0x21e621c88778f7a) (w 0x166a43dc0b3019d 0x102437645878b0e 0xe4035459b8d52 0xa2a43ec31d062e)) (q (w 0x21fe20c831705ea 0x21fa440c8410209 0x3b4020487f864a 0x172a441c2f507d6) (w 0x102c35448858c6a 0x206435948878dd6 0x1024202873c9033 0x51c22448199032)))) (q (q (q (w 0x222e0a381b09113 0xc7418d82af007e 0xd2c3a6488d80ce 0x213c007488f8ec6) (w 0x144c43a484f8d5a 0x98435448758a32 0x6340d5489184c6 0x224e19781b5095a)) (q (w 0x225636084050ea9 0x1ce244bc44f0871 0x1d2244cc6c10816 0x41244dc6c10812) (w 0x128a2dcc2630b72 0x1b14007489d8bf2 0x215e42b800e8d8b 0x1aea364c6c9001d))) (q (q (w 0x27a44fc6bf0842 0x5ec0d6409f83da 0xd5c1cd41ed80ce 0x53608c814c9143) (w 0x12b425582c108c9 0x194e2f986529147 0x229605881d90429 0x229e15f82c3095d)) (q (w 0x1262454c5590c39 0x192c30248ab85f6 0x22b60b682468c0b 0x13c43188555105d) (w 0x22be2c18276905f 0x9c2313c6350c4d 0x188a458c53b0a6e 0xbec24b464b8c96))))) (q (q (q (q (w 0x18aa459c4af0956 0x205c13948b58aba 0x185a45cc523116f 0x203431148bb8c96) (w 0x22f631784f2901b 0x13bc28f863f0c61 0x230631d854a917f 0x230e09080010aea)) (q (w 0x148a462c4cd0d81 0x190431248c78c7a 0x232e325862e9193 0x16642788383040d) (w 0x18942af85550c5e 0xe0e29d85370c46 0xdf410387b109e1 0x14dc1c184bb070e))) (q (q (w 0x19042fd43838a76 0x231436143878c4a 0x14ec29b87d88c47 0x23ecc16d0c4b) (w 0x190a2a5c54d0a96 0x20842fd454d8c66 0x231631f86188c67 0x66a466c4cd0975)) (q (w 0x1fec2cb48cf9062 0x23460c481828b2f 0x81a2c2c6410b09 0x89434545978b2e) (w 0x1ff412348d38446 0x1c7c0b686f891ab 0x14ec0e4824891af 0x15762ae85ac91b3)))) (q (q (q (w 0x14822d6c4cd0a45 0x89439c48db88f2 0x237e09c843a91bb 0x18f2214c11f0851) (w 0x15642ce48e18f6e 0x724266838291c7 0x239e112827691cb 0x12e2474c44f09e5)) (q (w 0x1f342e348eb8996 0x15662ac85b68b8f 0x18723e6c1650361 0x187613b85598ab2) (w 0x15562aa85a50489 0x13922d2c04d0339 0x20ec10344e586ea 0x29443182069077))) (q (q (w 0x187c30548ed844e 0x6b2478c5a911df 0x6b2479c18b031e 0x238c2ff48f582a6) (w 0x10ec31988d88bff 0x18ce210813902da 0x91a46cc1c90489 0x190430348e391e2)) (q (w 0x8122ccc59911ef 0x23c4237485990b2 0x238c23948f1848e 0x23e623c84a091c7) (w 0x11ca47dc32d0639 0x115c25448fd8842 0x16162c2860691ff 0x67a303c04d0c49))))))) (q (q (q (q (q (q (w 0x174a312c53b0272 0xa0c1a885bf0c76 0x18ee0e482428ba7 0x15ea480c4cd0e75) (w 0x105c20d857b87d2 0x241619784149207 0x1492474c53711d1 0xeac145490788f6)) (q (w 0x24261cf839b052e 0x242e1d682970739 0xdbc20a83110739 0x242c484828b06da) (w 0x243e23d84a0921b 0xc7a31ac6350bf9 0xfac14549118542 0x245608784169227))) (q (q (w 0xe6c48bc3730515 0x12f248cc2f90fde 0xc5a45ac5a1116a 0x574232491b852e) (w 0xa2a48ec4a9095a 0xe7a48fc3ab075a 0x161c0cd49218546 0xef414549238412)) (q (w 0x232e46584f0924b 0x249e47487b3086d 0x139a494c36f0515 0x24ae27e850303ea) (w 0x23c2496c3e91225 0x56411d48f18a76 0x10e42ff8208925f 0x24ce26584fc9263)))) (q (q (q (w 0x5842314935889a 0x10e249bc4fd0a02 0x24e629b84a30bf2 0x20ca49dc15d0a05) (w 0xcbc18b493d8656 0x8540aa814c927f 0x19d400749418436 0x157c31e85248ceb)) (q (w 0x161e2c382088abf 0xa0c00088c10b7d 0x70c0e388c28b7f 0x48e091800e9183) (w 0x105a4a1c33b0515 0x4824a2c41b05f2 0x101c37645538aa6 0x157412249478dd6))) (q (q (w 0x19fc20086809293 0x253615c82aa9297 0x14024a7c2db062d 0x19724a8c4fd02c2) (w 0xe2a373c6e7009e 0x29c0804953907e 0x19042b549558812 0x256642e864c92af)) (q (w 0x16fa4adc53d079e 0x91a4aec2cb05a2 0x208e06a89551046 0x257e10385570209) (w 0x1eea4b0c54304e5 0x42c1a147bb8a8e 0xa241438415082e 0x259617f849692c7))))) (q (q (q (q (w 0x90623982410979 0x11b22afc55f0bc5 0xaf4014496788f6 0x12ba00ac15f002a) (w 0x255c2f2415f88aa 0x3841e9878b057b 0xd341a385be8bcb 0xefc1dc828a868f)) (q (w 0x16fe1db8924877f 0xf4a492c3351285 0x25924a1c2cf01ae 0x255e25784a90326) (w 0xf3c305861f0bd1 0x11da305c2cf08e6 0xafc3e4828b05f6 0x145428783648c3f))) (q (q (w 0x99c06a81008f93 0x25ae150839e92d3 0x21f247ac8f50361 0xc6a43ec31d0032) (w 0x14f24b6c03d006a 0x1e9c2f5464d8c9a 0x14f43fd86488f4f 0x81c2cf85de8c93)) (q (w 0x1946328853c8b3f 0x4042abc557040d 0x16e602885b88ff7 0x25be1c5883f0209) (w 0x1112420c8410201 0x177a4b8c14308b2 0x1a42329c53d0ca6 0x170c141497384aa)))) (q (q (q (w 0x205e40b85248b87 0x1fc421a497584e6 0x25de25284fc8fe3 0x19522efc5f30bbd) (w 0x157432a49499292 0x16824bcc53d0492 0x7c1cd45a18b7a 0x6c18b497b8732)) (q (w 0x874277497d8636 0x2606197897c92ff 0xe623dcc7b909e5 0xe624c1c97b055a) (w 0x261e14689858742 0x262618b897d055d 0x10524c5c3af126d 0x740a6498d875e))) (q (q (w 0x4024c7c213042a 0xbec20a4991815e 0x25dc20a42fb85fe 0x1f3e3e7853c9327) (w 0x8524cac44f0869 0x50c22249978122 0xa0e2e082828287 0x170624e88c50a3d)) (q (w 0x110c22280210555 0xa96152844a8557 0x1f1622187c50895 0x13f2462c0e1048d) (w 0xb5c4c4499988aa 0x2676145893d1337 0x260a4cfc15708c5 0x25cc37449a1875e)))))) (q (q (q (q (q (w 0x17aa4b9c0e101ae 0x252429e45eb8be6 0x178e3c385e28be7 0x2bc103478784e6) (w 0x268e11587ba9293 0xf422fec8850bf9 0x221606d853d12b2 0x13b24acc2910611)) (q (w 0xa841cc49a5889a 0x26a622a84a8934f 0x221637487e71109 0x40a4d5c0510205) (w 0x27a438c05110e2 0x47c213409f8112 0x78608e81e0884f 0x10aa0a5c1190295))) (q (q (w 0x46c0c0442b823e 0x60e08d81828303 0x77a0a7c119029d 0x46c46841df823a) (w 0x1e8e2a287a291a3 0x73a169c27d05a5 0x4540e641cf822a 0x72e08a81ca839b)) (q (w 0x120a242c4310909 0x9fc1a844838862 0x5c6089817086a3 0x1092211c1170845) (w 0x10143c54117822e 0x1e2e12e8270884b 0x26423dac5450f69 0x4542c7499184d6)))) (q (q (q (w 0x258e1f989628b1f 0x213a441c3f71105 0x9ac476484f8d4e 0x257e135895e91db) (w 0x208a4aec27d12b9 0x9fc1a3482384ce 0x21c62058870868f 0x1f4a43fc28510fd)) (q (w 0x9744ba49ad8a86 0x153e2a7800092eb 0x482000c5510001 0x15dc09045518aea) (w 0x4862bc81208aeb 0x159229ec6550a79 0x16f42b045658c82 0x158e2de85628ac3))) (q (q (w 0xa0a2b3c5bd0acd 0x185430942838c5a 0x15d630a85748aef 0x16022a7c5f10a9d) (w 0x16bc2ca45798b5e 0x62d780008b03 0x3a08cc119001d 0x47c0074125824a)) (q (w 0x46e08d800e823f 0x3a08ec11d001d 0x1b4400745958d4e 0x16f636e800e8b5f) (w 0x3a2f8c6d9001d 0x1b5400746138dc2 0x1e003812c801f 0x4b2005c00b0259))))) (q (q (q (q (w 0xa04211400d801a 0x45e1408116825b 0x45a096c42d0259 0x55c3f44117885a) (w 0x108e2a1878a8503 0x22b230ac4091321 0x10142f2426584ca 0x18b618088828bcb)) (q (w 0x10d2320c0031119 0x150c37d465590ee 0x151c37c46a78a0e 0x1b5616789588da3) (w 0x21742e446d98dd6 0xc8419786d88dbb 0x49c23284ae8db3 0x2474370c4970326))) (q (q (w 0x220e06d82448fd3 0x1aa2446c5130fcd 0x22a424f48ad880a 0x2c003811c92b3) (w 0x1ba445688449323 0x223644686ef0a26 0x12b24adc2cf12b5 0x1a9c44649af85fe)) (q (w 0x114422985528d4f 0x26c631f8520911b 0x26ce00280911281 0x164a463c7af118d) (w 0x268c33b45938a9e 0x26de16a8988936b 0x15aa353c5110d4d 0x168410345558aaa)))) (q (q (q (w 0x26ee06b86149373 0x40a4dec48d1239 0x270618789bf90de 0xb9a4e1c85f07a9) (w 0xc7418b89c58072 0x12bc0c98496938f 0x23bc32849c98952 0x26c430c49cb92ce)) (q (w 0x128619084a09363 0x36c292881b07a5 0x136c4cc49cd87c6 0x27462ac880e939f) (w 0x1bd4250c47b0942 0x1f3c24e49d3920a 0x27561f189428f9f 0x1a441f1855f1285))) (q (q (w 0x275e04883608abf 0xfdc19b810b0831 0x157e2af86a893b3 0x1ee2077c56901dd) (w 0x163a4edc4a9089a 0x1c362458f82d2 0x1122362c00b001a 0xc2a4eec44d025e)) (q (w 0x25cc02889bf937e 0x14419189be92e7 0x277e06b8954937f 0x84a4f0c45512ad) (w 0xd741cf49e382a6 0x279e45686ee93cb 0x273a4f4c2a7073d 0x189c2e549eb876e)))))))) (q (q (q (q (q (q (q (w 0x1b741e749ed896e 0xb3c201834b0db2 0x17ea36cc32f0dd6 0x206c1e849ef8c7e) (w 0x27ce44887ae93e3 0x10d41e785eb0c01 0x18f24fac2cf0522 0x1be4266852313e6)) (q (w 0x22b41f086a70dee 0xfc437d83e90dde 0x173418749f38516 0x27e61a5888493ef) (w 0x9e6323879104f1 0x11ec10e86fb0a4a 0x1bd44fc85170de6 0x27e634886fb07c2))) (q (q (w 0xe400182af0639 0x26244fec2e713f7 0x1b644fa86eb13ff 0x221428b86f30842) (w 0xd2c4fc89990de2 0x1a441f883e10dda 0x1bdc1f486ef07e6 0x13f422685010d4e)) (q (w 0xa2c1b9837713e6 0x220c25a83d08db3 0x18f4410885d0a46 0x27e606d87af0c9a) (w 0x157a500c6e90fce 0x280428b86f308f6 0x1bd449b89a70dd6 0x157e34886a70dee)))) (q (q (q (w 0x18fc44184b50a45 0x9cc2d885b30f6e 0x145c37487e7110a 0x224432744b5843a) (w 0x1bcc21084350c6a 0x157c4cc86f1096a 0xf8436c8399051a 0x1a441f886fb06de)) (q (w 0x1bdc1f486ef07e6 0x13f422685010d4e 0xa2c1b9837713e6 0xa2c1f486ef115a) (w 0x157e0e487fa896b 0x1f72327c0190231 0xf8c41746d98382 0x232425b47e7899a))) (q (q (w 0x1eee26687ba8ff7 0x23bc2ee482f8456 0xa44210838908da 0x260a441c34b059e) (w 0x254c4aa488586a6 0x22b63548891014e 0x154a4a9c8910fa5 0x254a23fc48108fe)) (q (w 0x274c4a3448193ce 0x113c21087f08aa7 0x269c37a86f108f6 0xe641468887120a) (w 0x1054190855306a6 0xe841dc89b48aa7 0x1ba437d84cd0aa6 0x145428c850b0de6))))) (q (q (q (q (w 0x1be44a9853b0902 0x12d414586a70dee 0x154e4d686fa8903 0xe6a4a3c4550555) (w 0x132c28049ad868a 0x16ec13b49b5843a 0x13f410e844d13a7 0x16ec13a49f38a02)) (q (w 0x72441d88b08b77 0x1ba425086fa9163 0x145428c850b0de6 0xedc48286f5082a) (w 0x12044a9888713ce 0x26ca240c28b096a 0x113425444a1812e 0xfec1fe828a896b))) (q (q (w 0xff623d851e87f7 0x254e14683450731 0xe741cc809106c9 0x280614e84429367) (w 0x280e15d82b70951 0x281625682c10955 0xa4c1c68011061d 0x27a605d89e8940f)) (q (w 0xbbe17782eb08d9 0x33a1fec4cd07f9 0xaec222409f813e 0x12d421a4a098896) (w 0x282e153839c896b 0x2002506c29f0515 0x1062400c2bf0586 0x11ec2904a0f924a)))) (q (q (q (w 0x284e16189c89423 0x9c250ac2910711 0x135c26a847f0452 0x105a114c5250a46) (w 0x26ca23fca0f0756 0x272226bc287053a 0x26b222bc28508ae 0xc8c25149ad8142)) (q (w 0x28660ed8212942f 0x286e10e84cb09fd 0x86c10c81e903c1 0x287e22f828a943b) (w 0x282a500c45b1401 0xae41554a218176 0xeec1454a238886 0xddc49543c38786))) (q (q (w 0x289e22a8999144b 0x1e061b982f90f01 0x28a6143845f1255 0x1402515c4890951) (w 0x12c03f4a2d89ce 0xa1c160892a945f 0x171600085c49463 0x1402519c1d90435)) (q (w 0x7dc2734a35845e 0x28e61198502946f 0x120614382890901 0x28ee17982f51319) (w 0x139a4e8c9d10945 0x1b1251ec4630252 0x285251fc25704b2 0x24945154a158696)))))) (q (q (q (q (q (w 0x194e3298a149457 0x40251ac4dd1469 0x8d42804a41814a 0x231e26588c69487) (w 0x110a522c15d08c5 0xae44c44a478542 0x108421a4a49862e 0x1f1c1ce4a4b851a)) (q (w 0x137c49b47c78546 0xa5c4d94a4d850e 0xdc18d4a4f850e 0x114c09a843694a3) (w 0x114e0fe84ee826b 0x245a529c28d0869 0x27742794a5585ea 0x296615d831694af))) (q (q (w 0xe6a52dc2df0635 0x12a252ec35d0172 0xe4418b4a5f85ee 0x298e16b831694c3) (w 0xa2c196845f1391 0x246e196891a94cb 0x266a533c35d0735 0x23c0ef499b850a)) (q (w 0xe6c28084c90a26 0x20a44e2831c83bf 0x295c10449c58542 0x29a614b89c694af) (w 0xbdc3704a6b850a 0x297e52f89c88dc3 0x24a2370c6e11239 0xc541ef492985ea)))) (q (q (q (w 0x5241524a6d873e 0x29be1b68364854b 0xa841ce8091134d 0x1e4e3c9862a94e3) (w 0x29ce22182c30f89 0xe2a0a5c1530295 0xd2c1c44a758696 0xa5c1ae839894ef)) (q (w 0x29c1a5896e94f3 0x207e40f824692df 0xa1415c8801138d 0x16062c085c29003) (w 0x20b253dc4e10a09 0x29f620d8419077a 0x1f4c53fc5490de9 0x285421086549503))) (q (q (w 0x142437886f30522 0x1bdc254844d08aa 0xebc353848d0dda 0x13f2378c3a10b7e) (w 0x117c2548a838a62 0x1bc420a882d150b 0x1f4c36886eb0dde 0x1b42378ca810aa6)) (q (w 0x2a1e19a87d30b7e 0x1bcc16789730d51 0x1bac25285350a12 0xfc41a0865b0642) (w 0x137c27e892509be 0x1bc454386d1124a 0x1f4c37785531502 0x1bae3fd85d88cb7))))) (q (q (q (q (w 0x1ba434880db1159 0x13d429a850d147e 0x123425684a902ba 0x1bdc1a585490dea) (w 0x20b419286ed0cee 0x16fc1d783c10d4e 0x196c37787d3077a 0x1f4c36883a10aa6)) (q (w 0x152454286f48cef 0x1f4c33b8415105a 0x154e3e986d10aa6 0x1f4c2a9832f14fd) (w 0x115422145538cb6 0x150c28586fa8cb7 0x16fa2a9c5530fa6 0xdd42734677864a))) (q (q (w 0x1b4606d83d08d23 0x1ba600e80910231 0x1c32377c3b10739 0x210c21146f18456) (w 0x15662ac890e8de7 0x203a37ac0670635 0xfcc14546fb91aa 0x210e20a87fb87ee)) (q (w 0x52e00c81a50295 0x6b2456c063035d 0x19c18f48d5836a 0xd861b6836092e7) (w 0x23d647a814f0361 0x218653b834b10c1 0x6c2489c3731225 0x220251fc1af11a2)))) (q (q (q (w 0x28ac2df4881814e 0xdb44eb4a2b876e 0x22f62eb88bc93af 0x2852179c2f305cd) (w 0xe224e1c34b1386 0x1ee242fc3d510be 0x1ecc21c47b9889e 0x55c0a747b389e6)) (q (w 0x2a060c784ac94ff 0x1532542c0db04c9 0x1014081454d843a 0x23844834a8781ae) (w 0x1ef425a426584ca 0x238650986e0896b 0x13f2023c191008d 0x28f449b4191944a))) (q (q (w 0x22ec24e4a259256 0x2a261968316947b 0x10ec545c387096d 0xe64374839c951b) (w 0x8242ff843a951f 0xe1e1c384b88bff 0x6c2548c4a70359 0x14dc4ac4a93825e)) (q (w 0x2a56423860292b3 0x2a5e29d85370b45 0x14ec29b82230b2d 0xe7254cc1c90b2f) (w 0xa8c4908a6f94de 0x2a76047811c9537 0x23d40a781270305 0xee47a803b147e))))))) (q (q (q (q (q (q (w 0x20f2179c2f30639 0x1564407483d8446 0xb9617283de8ab3 0x6c254fc1470431) (w 0x28ba550c11b0232 0x6342554a2f8256 0xa8401f88f49547 0xe72552c31d0636)) (q (w 0x2a9e151892106da 0x233a554c53b1245 0x161423848cf82da 0x1616150844a88e3) (w 0x852555c28d0875 0x534094815503c2 0x29bc1cf4129943a 0x4ec09988c294df))) (q (q (w 0x4ee21084b68267 0x2892461c1c90975 0x26c424f4aad852e 0x140c280844d0996) (w 0xdb41c887ca9363 0x2ac60b687be955f 0x18ea169c5c505a5 0xaec1ce45c582da)) (q (w 0x20e4102463b8586 0x23dc2fd4ab38b62 0x8ea55ac43b08e6 0x2ade280895103e2) (w 0x2872299c533146d 0x112a51bc1290032 0x112a55cc0190036 0xa6c47d4abb8856)))) (q (q (q (w 0x23ee284842a8537 0x2af620b86770831 0xaba55fc2f505cd 0xae41574ac18576) (w 0x9dc3cb88e89587 0x14dc11583a70f2f 0x2640794ac58a76 0x108425c409981b2)) (q (w 0x2b1e22f84a881b3 0x2b26029805d0cb1 0x2b24358804f0cc1 0x2b2644385528cc3) (w 0x13fa565c3af106d 0x2bc4af4acd82b2 0x150c2a4877492bf 0x5c42a7857e959f))) (q (q (w 0x2c00385bc8aff 0x2c00386c695a3 0x46c08c81aa95a7 0x193a56ac00b000e) (w 0x193e0d681ab006a 0x2b52569c00d15a5 0x98c4294ad5801a 0x1c005859490a7)) (q (w 0x113c191879c95af 0x2ae403486b90d62 0x171c1854ad98a72 0xc8c167890f15b7) (w 0x2b6442786b115bb 0x1af410581b1009a 0x6cc0da824f0cb2 0x14ec29c8ad70312))))) (q (q (q (q (w 0x145c21586bb043a 0x1b0c26685190d6a 0x1ab428986bf0a1a 0x7640c4824e909f) (w 0x213e356884f001a 0x241a56bc00d15ad 0x6c213cc3e304f2 0x39c2ca814515b2)) (q (w 0x1ad426682790d1e 0x1b0c35d842b0d7e 0x143428b85130a32 0x9e43474ad98a72) (w 0x1b0c35d86b501c6 0x143428b851915b2 0x6d442786590d7a 0x14e40c4818f0366))) (q (q (w 0x2b5c36086ad043a 0x227c311878e909f 0x14e428b85130d7e 0x1b04227878f8d82) (w 0x6ac0a386b9025e 0xf4256ccad702e6 0xe6c40e86b310ea 0xf8c29083a10c7a)) (q (w 0x1ad434786230fce 0x193c07180950d7e 0x93c289851901a6 0x1af44518479032a) (w 0x82c28686c315b2 0x213c0d58147041a 0x1b0410e853b0a72 0x9743568ad702e6)))) (q (q (q (w 0x8c411a822d1122 0x6d4327423190a6 0x14ec29c8adc8fcf 0x8c61318230909f) (w 0x2b66148834b1519 0x2b760ac81550355 0x12ba56fc1450361 0xb3c1844ae1924a)) (q (w 0x2b96167830a95c7 0x2b9e0ac8155035d 0xf3c14689f70bd1 0x2ba60a2821a93ef) (w 0x1cda575c24d0435 0x144c53749019202 0x105c4a283fe94df 0xb441658346928b))) (q (q (w 0xa1414383fe85a3 0xe6c4bd80bc868f 0x2b5c09f88ac95db 0x4fe0b9817b0236) (w 0x6ac031805f0231 0x272a031c13f035a 0x227c35a8403059e 0x145c28c85130d76)) (q (w 0x10ac222413f8a82 0x9c2456c5170a26 0xf0420b49cb9566 0xcdc19e828a9567) (w 0x5c00e81ae867b 0x6dc0da8ad695df 0x11dc287842895e3 0x1404161899e95e7)))))) (q (q (q (q (q (w 0x267c2814af589fe 0x2bd42738375050e 0x2bde21b86b8933f 0x2b740d780370305) (w 0x2b760ac8155024e 0xc2257cc44f093d 0x115a424c3891092 0x12aa57dc287124a)) (q (w 0x5642824afd88aa 0x118425484af0a62 0x1474416885b077a 0x249420a45058936) (w 0x216c26f895090b7 0x138427e45058a0a 0x20b44c9853495ff 0x140422f84e103e2))) (q (q (w 0x2b5c4c9c4e115fe 0xb2447145058a0a 0x1ec354830502da 0x43c12e80db0372) (w 0x283c25686b50d1e 0x1aec44f850b04ae 0x123428485070a6a 0xf041db882d066a)) (q (w 0x13d456b86b90b7e 0x1ab4230845f08aa 0x13fa471c5050a1a 0x12342df4b0183e2) (w 0x14143c084a91607 0x149c5664b0591c6 0x2492293c4a9095e 0x149c0ac84ff09be)))) (q (q (q (w 0x149c58184aa8a4f 0x149e471850515ae 0x2c0c2708b010a69 0x14144718b050a4e) (w 0x149e16783d28a0b 0x1ab219fc33f0515 0x1af42a0813f108a 0x19dc19a88370d62)) (q (w 0x4fe35c85bf075e 0xcbc45484a30d79 0x100c29186b10c8a 0x211622683210a6e) (w 0x14042a183e3118d 0x132c2818845027e 0x4fe1f1813f0a02 0x27e2422c9251449))) (q (q (w 0x1aec28b86ad04ba 0xc841f185c108f6 0x11342a086bf0996 0x14ec09f48c78d7a) (w 0x170209fc4f7118e 0x11ec23684b7079a 0x1afc2a086bb113e 0x192c28c86b50a2e)) (q (w 0x128c35686170c0a 0x136c361854113a2 0xcbc49e86bd09be 0x1ae422684cb0642) (w 0x4fc4b1868e8b83 0x136c26f86c3076e 0x17f421a413f8b82 0x1aec44f86d5118f))))) (q (q (q (q (w 0x10d2471c2910806 0x5d435449639516 0x12943308ad708ee 0x138c09f834108c2) (w 0x1424422413f8b82 0xc2418682c9027e 0x100c27a82c10642 0x4fe21485c10d62)) (q (w 0x28410182170d55 0xd2c25d838f0382 0x141564217825e 0xdc4354c3651366) (w 0x85c21c48459342 0x172c46485db0c6a 0x4fc47142178b92 0x21143598291042e))) (q (q (w 0xf1c26583210d7e 0x13d416084f7089a 0x170435884030d72 0x150423d87ce827f) (w 0x162e2c5819e842f 0x17060cd858d0bd9 0x1f3e19880650635 0x21162a0847b1361)) (q (w 0x262415782f5138d 0xfec12c853491c7 0x26c60108a8e87f7 0x118a4e8c2c108cd) (w 0xd0a4fcc2c11522 0x84a545c2870512 0x2e42ca4a9183de 0xe6415d8982959b)))) (q (q (q (w 0x2c0e3de84369603 0x27bc21b4b058c52 0xde01b81aa93df 0x864109808f03c1) (w 0xfc424a8534811f 0x19c5524b078512 0xde01b81ae954b 0x2c2619783410cc1)) (q (w 0x4bc53a8877086d 0x13ec10a82130142 0xe2a585c3a1089a 0x177c25e84370406) (w 0x19443d288c90f7a 0x63c29a42038c9a 0xcd4282848d095a 0x1af4361882d0b7e))) (q (q (w 0x13d416185490a86 0x7240b287c08ca3 0xeec356899b0c3e 0x227c33985170786) (w 0x85435582030152 0x177c358838b0142 0x11341d087a50ca6 0x10a41a5837b09f6)) (q (w 0x80e32884330966 0x1ab45858517113d 0x12cc101825d10a6 0x5740ab81ae8407) (w 0xf0e23088b28777 0x187e1cc82bb0a05 0xd2c21d8877071d 0x244a328c53b0842))))))))) (q (q (q (q (q (q (q (q (w 0xdec40c4653875a 0xe4e1c989d68f83 0x203a299c3770a65 0x1504487499b8a86) (w 0x26460068990921f 0x16b2196c32d158d 0x150448345ad8a7e 0x275e2008a74920f)) (q (w 0x2ba253ac17511a9 0x100c4a14ae98176 0x1b5620186d49287 0x27524d5c40b1355) (w 0x10143f049d58806 0x28562018a148fc3 0x2be2400c2bf1001 0xecc30f4af98a8a))) (q (q (w 0x187e144887e8767 0x2a9237dc25d0df5 0x1504132487f8006 0x15662a4855884cb) (w 0xf0a2bfc1130afd 0x100c30543c3824e 0x281e2038a068c17 0x26fa4dbc285136d)) (q (w 0x150c45c49bf8816 0x270e20189c29173 0x25ba42fc40110bd 0x97c41e496f880a) (w 0x4460888132907b 0x2202099c42f1119 0x152413c442f8812 0x2126203884884f3)))) (q (q (q (w 0x27d23dcc2610f71 0x151c4ed4881880e 0x99e13387e0911b 0x29ba3f0c40114ed) (w 0x15141fe49db8a32 0x1bee2a186fa87fb 0x21824adc40312b5 0x150c3ea44018802)) (q (w 0x1f0e2a187c290c3 0x1ee2441c4071105 0x63424a47b98a92 0x27d60a28a1c892b) (w 0x29fa537c1b915c1 0x1b1221fc021087e 0x1b16256819515aa 0x6ac01b818d0305))) (q (q (w 0x29de5608316831b 0x273224bc285092d 0x4bc0d749cd859e 0x17dc08b4aa5809a) (w 0x784002814c822f 0x1cec148876683c3 0x2c2e1a284c88bef 0x2c360a3813d1145)) (q (w 0x241a24bc49708c9 0x51c57a4b0f8c7e 0x1114504846695eb 0x22f645e838c88cf) (w 0x282603480670b29 0x2c4627f81ef0429 0xa3414888890d71 0x1d8c22787769113))))) (q (q (q (q (w 0x2a860068aa09627 0x1c005800d0c25 0x23e645488f8962b 0x2c5e3a384cd0e95) (w 0x272258cc2cf08e5 0x132258dc4a90606 0xb140144b1d8996 0xb16032807e8053)) (q (w 0xc5c58fc3db1209 0x2c8e05b82149643 0x247a572cae50d61 0x27bc2904b2587ee) (w 0x27be29c847b0842 0x2c9e20a839b11c5 0x1c005800d023d 0x2cae0e889909653))) (q (q (w 0x1dc2596c37109cd 0x127a597c775099a 0x108422784b91176 0x21d435948bb8a72) (w 0x2cce1bb8a249663 0x296623182c114b1 0x170a59ac4131491 0x6141b581710af2)) (q (w 0x14ec07a80f307a2 0xc6018827d04ba 0x2b5a0c2c35912f5 0x2242031c0630366) (w 0x145c356427d828a 0x146435a436b84ba 0x170e0dc81ac8af3 0x2cde12881d1049d)))) (q (q (q (w 0x85259cc01f0431 0x28660ed8a19003a 0x740a08b2b0429 0x5c62be81709677) (w 0x2b5c595822f0425 0x112c28b842a8afb 0x6c4026830d051a 0x18a59ec53b02e6)) (q (w 0x13fc0e881d908ba 0x6aa031c1470426 0x8cc2be81b302e6 0x51c191865900c6) (w 0x13fc1178af080c7 0x18c35e8455095e 0x97435683211122 0x22b60a388ac80c7))) (q (q (w 0x18c50b85c71679 0x144c0d986590a72 0x1ab40b981470356 0x234127406384ba) (w 0x28240ec8a330b8f 0x113403186b1142f 0x2bc40c786bd115a 0x5cc0a3888b0356)) (q (w 0x1ab4119822f15ae 0x63c50b406384ba 0x285e0b981ab0362 0x1aec361884f0d69) (w 0x13428b850d0a32 0x285c35886590362 0x2bc44484a1782e6 0x6ce0d98a16967b)))))) (q (q (q (q (q (w 0x5cc0d5825d0d5a 0x1af412e86ad1122 0x48c0ec8212942f 0x2cfe2228ab902c2) (w 0x2d0612e85130d59 0x28435983a71179 0x15f451980b90d82 0x2cfc2268595051a)) (q (w 0x14e42228ab90896 0x87412e86ad0a76 0x1baa45ec2310ce6 0xe9c286838b0c46) (w 0x165405c86b310ea 0x2cac10d80a115de 0x1afc11886730a76 0x10ac45e86b9113e))) (q (q (w 0x214c0b9817b035e 0x224412e86ad02fa 0x1af259fc6c11682 0x13cc23c844f0956) (w 0x175c477862f08de 0x23be36085390bba 0xe9c47788750715 0x28cc05c80a10d66)) (q (w 0x87435d81650a76 0x1ae444f82310ce6 0x5ec0d7842b117a 0x1ab40be885302e6) (w 0x1b045a0889104ba 0x2ba245ecb3f02c2 0x1ab40bd8595049a 0x23be429889104ba)))) (q (q (q (w 0x97435682cf0af1 0x2d0e28686229467 0x974356853909e2 0x16025a2c6c1043a) (w 0x12f425b81cb099e 0xc7c35841cb84ba 0xa341648a33099f 0x1e0c302843b08e6)) (q (w 0x4bc0d38b450c5e 0x1aec0b288ef117a 0x224412e86ad02fa 0x160440286b88b03) (w 0x5f4259842b10a6 0x1606448825d0d5a 0x4bc0a3878315ed 0x5842798b3f0c5e))) (q (q (w 0x22444298539089a 0x1604519c6c1043a 0x5cc09e8ad7045e 0x214c0a386b9113e) (w 0x224412e86ad02fa 0x23240e545818966 0x2ad435a85fb059a 0xa341a2835b0876)) (q (w 0xe841d4839d0736 0x8bc44f86c10b02 0x2b5c35c808103c6 0x4f40a3820d0b2a) (w 0x1adc357812f028a 0x5ec0b9816504be 0x974356817d0d76 0x12cc11886731122))))) (q (q (q (q (w 0x22f447741cb90a6 0x8cc2be42cd8396 0x214c0e582cd06b7 0x974356889102e6) (w 0x9741ad86ac8397 0x16545778aea859b 0x5cc42982cd117a 0x224412e86ad02f6)) (q (w 0x222416484ce859b 0x181421d8473051a 0x28cc5a2862f0f06 0x8bc44f86c1074e) (w 0x51c0d38ad70d72 0x214c166812f027a 0x5f435d817302ca 0x19cc448825d0d5a))) (q (q (w 0x72c35984b30462 0xe7c15c89168397 0x9e42bc42b98736 0x97435682530d1e) (w 0x173c1978ae484a7 0x227c35a84370c02 0x113419085130a32 0x94c35e84ab0d8a)) (q (w 0x51c35c836b0d76 0x23cc0d5804d025e 0x2b5c0b9818f032a 0x974356853b03e2) (w 0x94e1308891043a 0x93c2ca80e30091 0x82c019807505fa 0x12b40d68197028a)))) (q (q (q (w 0x5cc0958af10356 0x1652019c25d0d5a 0x9e434780e301ce 0x8740a2820b049e) (w 0x1aec448817304a6 0x1ab428c86b50a2e 0x6cc0d5404984ba 0x5cc01986bd0092)) (q (w 0x97435682531122 0xbb415a80308067 0xf4c21b843b08de 0x20743c1860501ea) (w 0x1494323863d0ace 0x1654071868f07c6 0x82c12780d3006a 0x6ac0d6812f028a))) (q (q (w 0x227c01984790326 0x14ec29c86b70d72 0x22440b9851304c2 0x1ad428b86bb04a6) (w 0xc612e86ad0a32 0x1ab445684f700c5 0x4ac11e803104ba 0x275a018c8910462)) (q (w 0xd44454033874e 0x2e42ca817b049e 0x18bc2eb80330d66 0x284226801f09de) (w 0x51c10d84450896 0x87412e86ad0a72 0x93a024c2310ce6 0x2e42ca817b10a2))))))) (q (q (q (q (q (q (w 0x2ba412e86ad041a 0xe7c0978aaa80c7 0x21d435980630436 0x1e0c32584b7068a) (w 0x144c28b889f0d7e 0x2a3203ac25d0d5a 0xe6c146812f068a 0x1acc031839d0436)) (q (w 0x18bc27883a1074e 0x12435c889f00ea 0x1afc21586b50c46 0x1b0428b85130a32) (w 0xc45958ad7045e 0x1ab429c851d04a6 0x8c4339821d04ba 0x72c35f40319122))) (q (q (w 0x143436140499682 0xc612e86ad0062 0x5640aa80490355 0x2b32018c0311122) (w 0xc4429404995d2 0x6400b82188063 0xb0415f850280c7 0xebc1e080be80eb)) (q (w 0x97428686ac81c7 0x2c440ed8690832f 0xf0427f80bf042a 0x74427341b3875e) (w 0x1f2c35841cb83b6 0x214c0cb81b28417 0x6ce12e86ad0062 0x72c0958b3b0425)))) (q (q (q (w 0x286427f83750d22 0xc412e86ad0366 0x29120d9c19710a6 0x224444581a9167a) (w 0x18c13e821303a2 0x214c018825d0d5a 0x6aa0d4c1b30586 0x5740d541cb95e2)) (q (w 0x2b5a118c2c308c6 0x72c50b823108ba 0xc410981d10366 0x224412e86ad10a6) (w 0x249424884ac8463 0x2cac57885bf076e 0x974356821503a2 0x2cda129c8530062))) (q (q (w 0x38c129427981ce 0x8c40ab889115ea 0xc40d984f50352 0x220435840e390a6) (w 0x190435d86b507c2 0x21d4492889f10b6 0x138c26e85170a32 0x1134280825d0d5a)) (q (w 0x140c22a86b908be 0x1acc429803101c6 0x146409f86b48353 0x1ab412786c50a26) (w 0x72a09fc45504ba 0x2bc43f3813f041e 0x1404281819915ae 0x4fe01880e310a6))))) (q (q (q (q (w 0x24944d9896d0559 0x13740d48519049e 0x1ab40e881f709c6 0x115422f850104ba) (w 0x214c01880e30a06 0xe1c21b41998b2a 0x7040ed86bf113e 0x4fc1b5812f042a)) (q (w 0x97435681990396 0x1ae428084cb089a 0xc4071850308aa 0x18c56f413f90a6) (w 0x214c018813f0333 0x214c0188198827f 0x1ac442786588333 0x222c0268a0900be))) (q (q (w 0x139c35a828708c6 0x97435685130a32 0x165435e81970d86 0x1aec095813f0332) (w 0x38c281885306d6 0xc407185010062 0x6ce01885008353 0xc5c3598ad90d61)) (q (w 0xf403a82bb0766 0x227c1b285030d6a 0x146412786bf144a 0x7dc27184dd0a2e) (w 0x51c35c81b30996 0x2b5c2be8b2b025e 0x4fc0cc85950352 0x214c018825d0d5a)))) (q (q (q (w 0x6aa01ec0e3032e 0x4f401880e31276 0xf6448803d10a6 0x14ec280820309fd) (w 0x97435685190d6a 0x84c44881470d72 0x2c0a03ac03110a6 0x12dc2818629089a)) (q (w 0x1d426581f70d22 0x22440a386b9113e 0x93c43a85170d7e 0x2e404686b30a26) (w 0x7641098215025e 0x9743568197007a 0xca01ec8530062 0x1acc44f88750dd6))) (q (q (w 0x28405c86230d72 0x1afc35a8673028e 0x14644528213042a 0xc428b850d0a26) (w 0x1ab442981d90d82 0x27c42d6403384ba 0xca071c53b07c6 0x22ea09fc891007a)) (q (w 0x18fc2d6419788f6 0x133422789ee8333 0x2c8c59884b68353 0x8ac2fd86731192) (w 0x84c097878f086e 0x1b0c266803110a6 0x227c36086bf0a1a 0x97435685170a26)))))) (q (q (q (q (q (w 0xa0c0b884728367 0x148417783cd08fa 0x14e447b863f0b5a 0x5c61a484cd04ba) (w 0x17ec27889870875 0x19cc11581710c62 0xd1443a86b31646 0x1aec29c86b70d5e)) (q (w 0x84c09785190d6a 0x1b0c266803110a6 0x227c13086bf0a1a 0x97435685170a26) (w 0x2c341288b3c82e3 0x14841f184790d1e 0x12dc325863d0b5a 0x1af40d9845102e2))) (q (q (w 0x51c35c889f0352 0x13342ca802b1122 0x1afc35a812f003a 0x84c10a86bb0d86) (w 0x143428985190496 0x97435685390a2e 0xf436088530062 0x5c10841a9827e)) (q (w 0x5140e581b103a2 0x214c018825d0d5a 0x38c35a41db9122 0x93c347851901a6) (w 0xf436081d104f2 0x214c0d485130d7e 0x76c2ca825d0d5a 0x276c35940e3827e)))) (q (q (q (w 0x10ec148820f051a 0x193c09786b1049e 0x1ab457881cb03da 0x22440d4885304ba) (w 0x7b609f81db0b2a 0x1434361817101c5 0x214c12e86ad03a2 0x76c2ca802b08a2)) (q (w 0xf4360844f0d7a 0x7041c3402b827e 0x145c44f824f03da 0xac071caf10c9e) (w 0x1b0422786bd1122 0x144c35f813f007a 0xae12e86ad0352 0x144c35f813f01c5))) (q (q (w 0x224412e86ad0352 0x38c0e881b281c7 0xf4429825d0d5a 0xf40d940e38056) (w 0x1aec0cb86c2827f 0xf436085170a1a 0x97435685130d7e 0x38c35e813f0382)) (q (w 0x574233402b8056 0x22440a388050356 0xac35c803d0936 0x1ab442985130856) (w 0x74410940e384ba 0x1ab444881470396 0x4fe429803104ba 0x4fc35e851701c5))))) (q (q (q (q (w 0x974356802b0d72 0xf428986bf1686 0x2caa015c25d0d5a 0x51403182130776) (w 0x132c58284b6807b 0x1ae403a8875113e 0x4bc0a380330d66 0x76410982150092)) (q (w 0xc4226803d0b2a 0x5f40bd817310a6 0xac12e86ad1122 0xa44105403d8d7e) (w 0x13fc3288375051a 0xcc35986b50a06 0x4bc0d380a10a32 0x76410982150092))) (q (q (w 0x1aec0bd88530062 0xac12e86ad02fa 0x51412682128067 0x201435c80330b2a) (w 0x5ec4298031007a 0x22440be842b0d7e 0xae015825d0d5a 0x852018c4971165)) (q (w 0x144c01540338172 0x81a015c25d0d5a 0xf5c4d3403d8392 0xfac2bd8317123e) (w 0x101433f86810542 0xc5a024c6730812 0xfac145829907b6 0x1024339407587d2)))) (q (q (q (w 0xf5c18b40e38cfe 0x247c20d413f8732 0x184087417187d6 0xc6400b867502fb) (w 0x242c1cc809107ae 0x38c48f829702e2 0xfbc1f483eb0516 0x1a04202867281c7)) (q (w 0x16ea071c0e302e3 0x1a2c227853b0a6e 0x1a1c1bb894b1316 0xcac197893d0af6) (w 0x12434180e30642 0x132c10e88b88093 0x19ca071c4fd0a06 0x1240cbc67d0816))) (q (q (w 0x2c00686748093 0x1c00741a9800e 0x46a0d9c00d0016 0x1b2208dc00d000e) (w 0x72e006800b000e 0x154a0e8c1d30425 0x35434c41d38fca 0x76e081826703b3)) (q (w 0x9740b684710fc5 0x76607081d883db 0x13f429a840d0951 0x80e16785e483ef) (w 0x72410288cf0b39 0x19fa102c2690272 0x24c2105c0af014a 0xc4d842118272)))))))) (q (q (q (q (q (q (q (w 0x640c181ac8463 0x384347424b8006 0x1014358424d81b6 0x35c349424f8806) (w 0x92e125814e84a3 0x82c33c80a70e01 0x6743ed82668417 0x1c2d7425384ba)) (q (w 0x2b4213cc00b001a 0x102c4e0427d801a 0xb3606a8a40856b 0x2be2176c25d0be5) (w 0x8bc05e43498c3a 0xd6e0048003046e 0x230a1b5c05d0209 0x98c01543758696))) (q (q (w 0x1c1c09c875e84c7 0x1dba1c3c19f0fc6 0x150c40b43a78846 0x150c37943a98846) (w 0x15242a38772879b 0xfbe112864887af 0xf4a211c2910619 0x82c2af4451903e)) (q (w 0x266a231c25d0e02 0x2062237c6470f22 0x16c44cd44718a2a 0xf241b485d2892f) (w 0x133e16e86e88793 0x13fa1e6c25d0799 0x1eb43fc455f88aa 0x15f61e085008af3)))) (q (q (q (w 0x1eaa2c0c25d0c91 0x1b322d7c0510142 0x9122ddc1b7036a 0x1ebc07dc03d01f6) (w 0x150c12e88390f6e 0x9743fc87470392 0xb6c40c45d38a86 0xcc420d42db906e)) (q (w 0x1c042e986b28baf 0x187645b85208be7 0x21ca320c3210ab1 0x19261e08503108a) (w 0x15d426985d506a1 0x37407084b9097a 0x1f0c17688c902d2 0x3762a1825d0c9a))) (q (q (w 0x24144db83e914c9 0x20444834351865e 0x1d14320841507c2 0x20dc40c83c106a2) (w 0x87c111867f01ba 0x10842e9884b0442 0x1474365873f0e82 0x72423486b30a86)) (q (w 0x241206ec7010e8e 0x1eec45c83a107c2 0x134e3a3851d162e 0x97441c87b701f5) (w 0x9742c087f90392 0xbb40ff878481f7 0x206407083cd04ba 0x150c38085110e7a))))) (q (q (q (q (w 0x38417641ff8d66 0xbb6359873d1032 0x1d0c06e84330c91 0x88c33f82ed0a2a) (w 0x7242f9821d1096 0x150c38081ff0e8e 0xf8420a40dd8e26 0x149423583d283ff)) (q (w 0xf3619289b685db 0x168a056c0ad0a95 0x964366446b81aa 0x141c3a5457584ae) (w 0x1eb4389458181ba 0x168e389880f0b62 0x174e4d582bd1285 0x1d222eac01914fd))) (q (q (w 0x20dc3ea85471566 0x3743a581091056 0x11ac35945f38e26 0x1c043a381c904ba) (w 0x4341a0841c88d7 0x241439689ab0cc6 0x15243a487450782 0x16ac2ad846b0a8e)) (q (w 0x17cc34b80d5048a 0x1d1c0e486b304ba 0x17ce38987010b02 0x1c4c0e485810e8d) (w 0x20ec13745818e02 0x88c359820b04ba 0xb32324c7010cfe 0xb3634b80d50aaa)))) (q (q (q (w 0x160438985f30c91 0x15c612e85708aab 0x29ec36645f381aa 0xf040da81b708be) (w 0x8744258745105a 0x974407826f0a92 0x19361f688188c93 0xfc4327c45f15c1)) (q (w 0x15243a48745105a 0x17cc324880f0a8e 0x17ce35983f90d2e 0x17cc33f83f90599) (w 0x9742c085550c9a 0x3743a587010e26 0x97446c40dd8d66 0x10641dc833c859b))) (q (q (w 0x20841664555882e 0x1c4c430874a8be7 0x1d0c2e287468c93 0x16c43db85150a22) (w 0x192440c825d1336 0x37437687010e26 0xbfc14545c58e96 0x194625688a70c9b)) (q (w 0x127a331c50f0e8d 0xe844d2449f88f6 0xf8423c89050952 0x1e5431e85ad0a42) (w 0x97412185a70f6e 0x2ac0564675865e 0x1a4612e8858815b 0x230400081170269)))))) (q (q (q (q (q (w 0x440cf4001838e 0x4b426884b88023 0x153a08bc5f50242 0x12b202ac05900aa) (w 0x441044059890e 0x1e8441c87830002 0x1efc2d8816b02ce 0x1b2c39f872304e2)) (q (w 0x2ac409c854704ba 0x609c854704ba 0x2008c25d1395 0x4e42a380110392) (w 0x153c08b86628003 0x90c041816b02ce 0x1edc3258207048a 0x1d0c13885b11072))) (q (q (w 0x974365873f0e46 0x4409881370002 0x5b43ff40018a8e 0x151c12e85810002) (w 0x37437687491096 0x1aca000c7130e02 0xdcc32840118416 0x20dc3d481068107)) (q (w 0x2b42a841078d66 0x45e20f88ea815b 0x41c0b581670159 0x1b2c39f872312f2) (w 0x1acc02e883704ba 0x3ec35940ad8e5a 0x142c39e40fb8e02 0x45c4cc410781c2)))) (q (q (q (w 0x189c3a08873088a 0x1a442d3812f0272 0x7241e08107059a 0x41c23141178e8a) (w 0x3ec29b8549022e 0x1a5a07dc7010d66 0x2b4415810908d6 0x41c38087470392)) (q (w 0x59c09040ad8d66 0x804055819b00aa 0x20c42ad81010206 0x14dc16685a90b56) (w 0x88c33f8107015a 0x1d1c07d8221043e 0x1cfc39186b30a0e 0x1c04389825d0d96))) (q (q (w 0x42e280dd0dda 0x15641684168003 0x2ae11782330d99 0x12b42578491143d) (w 0x2b419c833e815b 0x3ee0b6824281bb 0x1edc21286d90489 0x97440785b10ad2)) (q (w 0x60c0d5410781c2 0x5840a14037806e 0x4863e8819a822f 0x4b60f581f10425) (w 0x13b2098c4710c91 0x4cc1e484350566 0x21c0e282ef08fa 0x3642d6852106d2))))) (q (q (q (q (w 0x192c31f87950276 0x16cc2da87830c0a 0x21e4cd84210b62 0x20642888747162e) (w 0x1c8c3a081310e86 0x1d2c2a186cb0e7e 0x4d632487490e26 0x13b41d08905106d)) (q (w 0xf8423d844d0e8a 0x10ac2d68521100a 0x20642888747162e 0x18fc3ca84710e86) (w 0x4d44cd85b30b6a 0x150c00086ed0c92 0x4d63a487130e96 0x144439e80e10d65))) (q (q (w 0x1d0c0b686fb0e26 0x4d4389874b0a1e 0x50e2378520826f 0x1b2c39f8723010d) (w 0x181c18d40878a86 0x524058880b05ba 0x70410982150cfe 0x134c33a821d0456)) (q (w 0x1c4c2a1825d065e 0x146c41b80010e8e 0x1d0c043874102da 0x4dc3a38b170262) (w 0x1d2c3a481350c92 0x11ec0a140878e26 0x4c43a180870e8a 0x150c3a48137162e)))) (q (q (q (w 0x99a043c7130e96 0x24d429040b180ba 0x113424f8872826b 0x19040ff4137900a) (w 0x16fc1a88745120e 0x50e3a1874b079a 0x22a40a18433026d 0x150c2d985b70c7e)) (q (w 0x10ac3a187130e96 0x20644cd80010a22 0x4c4389874b106e 0x1f8a043c0870c92) (w 0x1e843db824701fa 0x1d0c0b6825d0b62 0x1bb43a5899b0d66 0x1c4c0988649010e))) (q (q (w 0x3f62a3880e810f 0x1d242a387ad0b62 0x97446241318e26 0x50e2848086826f) (w 0x13d408785750a69 0x12b425481b9036e 0xfd42468335141e 0x5862df83c1076e)) (q (w 0xd0441683fb1229 0x12ac2568a0509ee 0x8d405585bb091e 0x1d140b08867045e) (w 0x58600080870262 0x14a4297845f03ed 0x168c2a4816082d7 0x1d042268a4a82c3))))))) (q (q (q (q (q (q (w 0x1cb44d484a9063a 0x99c026805d1612 0x16a42d587bd0ab6 0x5b412e80e1048e) (w 0x1c4c376873d0d66 0x15243a281430e86 0x50e04385070e8e 0x123c2df80ab10cd)) (q (w 0x5ac41640ab891a 0x1d14055814282d7 0x168c00080870a92 0x21c285813102c2) (w 0x4c628588188157 0x94a043c0870156 0x4342aa40ab80ba 0x2142c981ce8287))) (q (q (w 0x155c30a4115822a 0xa4446f4161815e 0x6540c78afc8307 0x71603481b0832b) (w 0x71e46986f10cf1 0xdec10580a90ce5 0x7de053836a839f 0x275a08dc00b0235)) (q (w 0x4e42c441ff907e 0x6ec0de89908403 0x19bc112865c843f 0x90e08c82128443) (w 0x94e34f80d70ea1 0x1b02138c54b0c21 0x10e2159c6ab07de 0x1a52177c139152a)))) (q (q (q (w 0x140a19cc72f01b6 0x474121433f88aa 0xd4646b876c8487 0x1cd21b4c237000d) (w 0x1bfa1b5c73308f6 0x95c569437b91ba 0x132c1ba43c984b2 0x10ce24689a886eb)) (q (w 0x118e16780d7137d 0x1db43518a850ea9 0x99c361446b8e3e 0x27c591446f8e42) (w 0x174356409f816e 0x17436144718e22 0x2c00386ce88fb 0x174543449f801a))) (q (q (w 0x134e352873b09a3 0x112a237c46f0ead 0xe72106c20d072e 0x10c03f452f94e6) (w 0x1994070865e8087 0x1fe0828101009e 0x152e05c80bb023d 0x1dba297c2a10a5d)) (q (w 0x20a22a7c72102da 0x27444d384d7099e 0xa845238a730f8a 0xdc44d944cf88ce) (w 0xe7226bc2a1134e 0x1c4a045518542 0xa843e545559322 0x12b417b89c68aaf))))) (q (q (q (q (w 0x16122adc2a11052 0x267c047457590fa 0x536010814c8b03 0x23e4c781e1011d) (w 0x28420f0c44f042d 0x1d9c3b1875f099a 0x109434c42178ec2 0x5b447e458992d2)) (q (w 0x6763fb819c8b27 0x1ce22d1c9070ea1 0xa22d3c66f00a6 0x7ec0e7402982c6) (w 0x73e12a83c882c7 0x91a122c25d0489 0x974124424784ba 0xf2612e87e28493))) (q (q (w 0x2b8a211c4070845 0x9ac52045ad8806 0x17162a482768b77 0x11420edc25d03b5) (w 0x10244af445184ba 0x1816143864e8beb 0x7da0b0c26b02c1 0x9a410041f7880e)) (q (w 0xd262a483488403 0x22ba1c3c25d070d 0x9a4108440784c2 0x97e12f83ee8423) (w 0x8a2015c02b0565 0x97401e42298a92 0x9a613085c4807b 0x149a135c26b1291)))) (q (q (q (w 0x97407d42b38806 0xafe15f8a3081f7 0xd220fbc26d03ed 0x151c12f426184c2) (w 0x3760dd80dc84bf 0xf22136c0a712d1 0x36c35243499062 0x13e0278a8687df)) (q (w 0x1d32201c0db04c9 0x1e8a293c69b01b6 0x119a2e2caf90f36 0xc44514467828e) (w 0x17dc028842e8063 0x1b0c338868d0e76 0x55c01b46078e96 0x10ea01bc8b30062))) (q (q (w 0xc84146890f0bf2 0x147a2fcc31b063e 0xc6a1f2c4d507ca 0x133a308caf30346) (w 0x291c2c2852f02ae 0x35606a824482af 0x1a3c35a83e30805 0x1af4201c6ad0d76)) (q (w 0xa841978574899f 0x1a4c027865e8a5f 0x15dc2c8404f8e2a 0xbc40f381cd0906) (w 0x264292852302ce 0xf8c12380f501e6 0x1dbc34e868501aa 0x3561a4856e8133)))))) (q (q (q (q (q (w 0x1ab207ac9e3131d 0x5cc08d404f809e 0xce0ee803282e7 0x1ee20e6c0b910a9) (w 0x64c45541e78456 0x19c0d68af30636 0x33a178c17f05be 0x25c50e409b8136)) (q (w 0x143438d40cf8436 0x1c443c4872e8693 0x120e0308a5a87c7 0x1cda291c6dd0b59) (w 0xfc52845758522 0x17e02f85c28aef 0x275c1c685750ec5 0x16464de828a8aeb))) (q (q (w 0xc5c14282f71239 0xc9c2c84615938e 0x25c4cb46278512 0xcce19984828c93) (w 0x145450e8017147d 0x1400185110a32 0x193e1d78a208907 0x2562328c1450905)) (q (w 0x16cc2db863f026a 0x14ec29b847b04ea 0x198e35d86bd026b 0x10243a281350e85) (w 0xc7a09ac8350cc6 0x144450e42f385e6 0x1edc0e080fa8cc7 0x9d409785b10436)))) (q (q (q (w 0x5b429d85370242 0x1aec204874281f7 0x9d616a85be8243 0x260233ac5bf0269) (w 0xf342df8675163e 0xa942858515106e 0x20dc28885150856 0x216c2858a248ceb)) (q (w 0xd4c14f828b07d6 0x193c1cd8185073a 0x61633a80bb075e 0x102c397429f9032) (w 0xa8c127c24f0d6a 0xa7c05d83af073a 0x1ff41234185830a 0x2b1405a8672853f))) (q (q (w 0x61444d840901f6 0xa6c28586e0816b 0x1af207dc981065e 0x20dc35c80fb016a) (w 0xa940908409030a 0x1ab428885150856 0x166c41b80870812 0x6400b8662816b)) (q (w 0x663288005016a 0x2d61be838112c5 0xc6200cc5190031 0x247c19282d5146e) (w 0xa8c1ce8511000a 0x28fa07dc0190176 0xc07d814500d2 0xe741a98a0c81f7))))) (q (q (q (q (w 0x19ca0a2c91f12f6 0x171214dc6bd03ce 0x1cd4480873b08f6 0xa9614d840b0e66) (w 0xc6635c840b0e61 0x1bbc1ce83a10549 0x144438a1d0042 0xc640c288990176)) (q (w 0x1428580fb13ea 0x146428880190176 0x1aec3f986c281f7 0x362152c5370d7a) (w 0xdf635f86bb0c46 0xe0635e840b0e69 0x6bc0d8815902e5 0x260416a814482e7))) (q (q (w 0x4ca2e2c0190176 0x135426681670e4e 0x13cc089854f08e2 0x1e540cd819f09e2) (w 0x9dc2d885b50f42 0x12442aa81e30456 0x28740978141123a 0x2264002853b0a6e)) (q (w 0xcd417482850632 0x614288850b0742 0xa2442d83b1032e 0x6405d814507d6) (w 0x146407d85c5110e 0xd6455d40fb8ca2 0x3ec0a489e9054e 0x206400cc5150032)))) (q (q (q (w 0xe741aa8a0c81f7 0x1ae2089c91f12f6 0x1b0a0a0c74d080a 0x1a020a2c757080a) (w 0xa6c202875103ce 0x5040c288950d4e 0xe741d086ef0032 0x59e07d80bb0546)) (q (w 0xe740b38069155d 0x3ec05d82a31242 0x2a9c002892106ca 0x3ec05d8019049e) (w 0x1d3c3fa875680d3 0x1454d41678ea2 0xa8c30a419b849e 0x6140898335049e))) (q (q (w 0x1a407d80bb0032 0x3ec05d80190336 0x2ec00c819b0a1e 0x1314225406981f6) (w 0x288415383ab06ca 0x3ec034814913d2 0x1b2200cc0050032 0x1cea034c5950816)) (q (w 0x21a07dc6c30816 0x1b3a089c7c10a26 0x1af20a4c595080a 0xc5a0c2c751080a) (w 0xeac1ca819b927a 0x9de01c831c83cf 0x101438a81d9152d 0x66a14dc1450806)))))))))) (q (q (q (w 0x274a0cdc355072e 0x66a151c44f0456 0x279a0cdc39704ee 0x24f40cd42778536) (w 0x1fac48f419b86aa 0x5f4127429b872a 0x83c0d8827682fb 0xffc1bb84c90382)) (q (w 0xa5c421817d0c5a 0xa6c1cc84150836 0x143c28980b70aee 0x2e40a4819b0a0e) (w 0xa8a0bec24f0032 0x262a0d8c53b0a6e 0x6c444a420f89b6 0xc84195893d041e))) (w 0x5c4287842702fa 0x2dc0a0824f030a 0xbec5110226 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227911766),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(8,963870386016665623),(10,109413823348873),(12,12282028127),(20,128103306305670),(21,1116992771736715294),(24,623996742093032377854448730280),(25,1094492919300546707),(27,5111781311226121239389141825085612),(29,579425458483194356600140841094),(30,11437499272096421175318),(33,62870636653077122505597064),(35,797222905616375946),(36,121506236194840),(39,708167595791297950663141965871),(42,139102718066848),(44,1139543212648169648),(47,1085463728873414795),(49,101167351849095),(52,927821796849270879),(58,1040453024655999183),(63,5801308944721869864794707848323094),(65,1085489020795486384),(67,14362820694),(71,599232499111769452597506064552),(76,156338702766177389933906664362069546375105103824556739379150970906),(77,65288783476244755810246792),(79,534855084556336815274632355976),(85,3357663238224448143391),(86,9187564032779745624237),(88,10551947481162623344671),(90,287236849568908836341021352023),(103,8929174493463661822102),(106,1292591920887226382),(108,13651113095330943262770),(110,1121528812594897041),(113,9187523502576551821374),(117,707150362641645626),(118,119859250954395),(119,19261292603),(122,8486331036855090684078),(125,138552290541663),(126,21475827771),(131,6789226048231775363103),(136,2089335797133173826439968242941962),(137,133605294260319),(138,282270278373146871828672757766),(139,1040455771153162409),(140,91819019944070),(141,98967590625448),(142,98416089710726),(143,124804368777350),(144,128657222615135),(145,92918531571846),(146,99515601338502),(148,599232499111764944048062873734),(150,103916131229862),(152,16980295775),(153,2454431560583041301546289728946210),(154,76171514195262913289830495),(155,1414180314733166623),(157,13651113095330943262802),(159,66801232180508277658476742),(160,126458467762271),(161,14765203601),(162,138553095848031),(164,981864992377716831),(165,100067437764751),(166,1035937327380496551),(167,1035927981128999046),(171,74962330121229603585056975),(175,1121528813870252208),(176,3209985700644520189978),(177,83568722632727),(179,5111761502069281702230788789698616),(181,1139547611097563357),(184,119856968753176),(185,6899915548466227757198),(190,8966198610189530357855),(192,837765199746654346),(193,108202661326189092844003375),(194,131956025983071),(198,8744810635517526139046),(200,9298280542513307295960),(202,1121528813870096557),(203,113259898986520),(204,1878069772211347548),(205,8966086009755096244363),(206,28412044368901199901179918),(212,810742502202212376),(216,4464621029226829185049),(217,1053941280395296874),(226,932341341542989959),(227,136351656902713),(229,927840490828922958),(230,986407080079843475),(231,1139514620849135674),(232,828762948898177171),(233,102266259095598),(236,981870484633411611),(237,86446239585475346231975950),(239,616567893005251421379734683830),(240,309521583996834513706960945214),(243,977399330532573335),(246,3984978645767281827854),(251,10551929466763308425241),(255,10588949062300115591190),(256,4722830405312002252814),(257,32342160285471893740576790),(258,34760565381055563587575855),(261,963870386016215063),(262,69823804979456082334638231),(263,75264598469620857803808968),(264,31435871654542306642878486),(267,7707939644316302170567715534610534),(271,1085466478256726161),(272,1116992772810154000),(276,517282369375258677201055587897399556161570),(280,118761685573767),(288,7505387856700126030729720984199195),(289,828762946549137542),(290,172627285393434),(291,172627285327898),(292,1414162721943142426),(293,4746653355894328173782950527434919),(294,85768014356507),(295,14631419999),(296,6862891406993494630427),(297,8855419025868774957083),(303,8120942647),(304,4464621031976144928815),(305,63),(306,37783101309053561691562010),(307,1288079525166702606),(308,175929444204591),(309,11437373169657520209951),(310,86441664482177448642060313),(312,13466420430076284846086),(314,1121516718302814411),(316,1035926881885814886),(317,196819561537603),(318,1089970077414260850),(320,136355079839911),(321,14647165200672710262850),(335,176475576025114),(338,5111761502065702952811297663025182),(341,8560329705974331457736),(345,12765628834750780792858),(346,23879015370797896071069710),(348,995413729243398294),(350,2842911),(351,1135044011537080521),(354,62871780364736984255660168),(358,1414193508872806426),(360,2028466291749516073564784185065478),(361,1825610005947136739023415943446534),(365,129206979223647),(370,579422437386256546727319519370),(374,63145347830456800377844449370605707290),(375,31435871654545605177761806),(376,76171182131349388753494155),(377,8634058125027579117706),(381,15906570445),(396,126457662455903),(404,932357836364963985),(406,1121528814205788361),(409,1085496716705276043),(412,8043708243427744768027),(414,14228791441),(415,1121528813870317752),(419,1135028616763613340),(420,139104327958586),(424,9150639005139001606187),(429,1121498024188764299),(432,981904030141407378),(436,9187311809207695777927),(437,8855491110951476633678),(442,111834677736913307106238519),(445,1117005969499996217),(446,916151800548492185382892748830),(448,131955220676703),(449,299616552599009877521965965362),(451,91282533493058972573622286),(457,119861331779735),(467,11807051242930184871992),(468,563009333223710776),(473,1121514518809747640),(474,9187564043225575915673),(477,128104850071694),(479,14564294809),(481,9298280541963685331113),(484,1360145915297783822),(486,1035948325181448397),(491,16644964481),(497,4422075381112023131038135575896086),(498,114852675792889122365546525),(503,9297861642867312123931),(509,9335151509361906786461),(510,114852565094406983399596124),(512,34760011924706101771681818),(515,576491541783429134),(529,12322888959833724805134),(530,1288079525166702614),(531,15705358563),(532,16242229475),(533,16242262243),(535,26599578080276728162492430),(537,9335174030110903369933),(543,128106460790951),(552,28413151371721600143802394),(553,930969599633468175430514532391),(555,9298244509318174605513),(561,279806791001833873330267201553),(563,74962256293718160435437736),(565,777501306706093033125370069039),(567,10552672637127211581454),(568,927843781712404495),(574,1134975281120272399),(575,132505916858528),(576,117109666349102),(577,986388935453491335),(578,13429788193594314162220),(586,1080994218401956011),(587,27649876027),(591,981883686357368922),(592,1035943925054292115),(602,128457260727661745998151750),(615,594281949061048159196651315230),(616,86441553765685859706986525),(617,5801393130689613225708248638021663),(619,74055635715979087561023695),(620,1139547611231617208),(626,1117027414004408500),(642,1139547611097038878),(657,12802522322347705884742),(659,8486484144393913065499),(663,72846304045475188767572112),(665,134706416558269),(670,237503102304318),(677,1022435325195247754),(678,14057252220474607173720),(679,9298212957725321977899),(680,1040450275608486038),(681,95663820357678),(683,8523373161384681005198),(684,563012083009585211),(685,596757829619378413292138127536),(686,3547451),(687,1121530463808970936),(688,3547409),(689,3547417),(690,3416349),(691,3547421),(692,3383583),(696,176475576090650),(697,3547423),(698,6937183316948720518830955654995990),(699,114363102224523),(700,576512433511161912),(701,121510733422799),(702,136905573728409),(703,163425616307353245215308726278),(704,5111783787408652625982233968566452),(705,1445689568400818190),(706,1040455773166624934),(707,11179006162634902126614),(708,86446239585475346231975958),(709,1508739963184005134),(710,3547439),(711,18943669405368483423012558906721632274),(712,76473708761179823500034248),(713,109412029908202683451793455),(714,80273610948638),(715,427872204525608982),(716,2974007),(717,117659421892654),(719,12654745688531666354198),(720,3547447),(721,114856808282398597606768730),(722,1360165706708410410),(723,9150512881256066572303),(726,12322906976431257542726),(727,45641672480316920833499153),(732,38689094571369149954703377),(733,10551960978765486702617),(734,1089951383434608754),(735,16711885004),(736,1562783158712483878),(737,1085463728873414798),(739,6936818042713054306451),(742,3481935),(743,3514703),(745,2170445636063934506369618433753105),(746,1049465169229701263),(747,118761148645521),(749,3449175),(751,3514711),(753,2842945),(754,3394610777814538117142),(757,3514715),(760,1080944184179867760),(761,1878064270491967514),(762,3209985700644520189966),(763,9298194954321929101383),(764,4198958958653245862691492030332966),(766,2941263),(767,255045269358192319330250965014),(770,136905372541104),(771,5111736737223424314328506623000638),(773,32342381650910976496230442),(776,584378731421040985658298343599),(777,1116972981198831736),(778,614091105900292572028834799814),(782,4722929496601989201976),(783,113813212414112),(785,1135043453391888414),(786,11142297343512682029070),(787,76473708761179823164465352),(790,8154384220769223819403),(793,2332742054721694221867881574293530),(794,3449191),(795,1697913690944749606),(797,128107534688406),(799,3416445),(800,941321049181347899),(804,116010826260627),(805,3383667),(806,130306960687304),(809,121510733488343),(810,1544791853705740358),(813,1121528813870399686),(816,113259361722383),(827,136903761993935),(851,16308879406),(852,4908912642396202648349303235002568),(867,837749804301860922),(868,927821796849270862),(871,981864992377716826),(872,104575551798932480008347677),(874,100949254004974105169363023),(880,623996742093032377856596467912),(882,1135006073687965820),(883,6715398548333900587023),(890,936862535503962251),(893,68723436503066),(958,1094495120471548102),(959,196819561537571),(960,14832836817),(961,3383655),(963,190773857861688),(964,38689094625415645897154582),(965,175930450862136),(966,783720353071489158),(968,3547457),(969,203967997395000),(970,3449209),(971,316949224232528776559396896824),(972,4722911482203211284535),(974,38690090862213657464012856),(975,21270102391349383588470439963623866382),(976,3383599),(977,13872496542763753201752),(978,235304079048766),(979,190773858123838),(981,4722789855321559056398),(984,3088695),(985,316949223900487379383126261798),(986,36574286196931022469922886),(987,3383611),(989,4612231017210124419128),(990,3481959),(994,9150666051479267770566),(995,972895730972352647),(996,129206845071506),(997,977397681265098894),(998,96218408665131),(999,113813010899089),(1001,8590704702),(1003,11142297325370740170794),(1004,481937390890770446),(1006,101167352135703),(1007,12483739711),(1008,12618090910408166268998),(1012,623996742093032377856596476104),(1013,936862535705477259),(1014,1135043461982617785),(1015,118211527385238),(1016,316946806196426614562297086022),(1018,37783396483988588098945080),(1021,14832697501),(1022,2629947),(1024,9335137988668561154249),(1025,12876277769596593307714),(1026,1044962122311065775),(1027,132505648357536),(1028,1121530463808848073),(1029,963850593868234838),(1030,3121523),(1031,21475885115),(1033,16912490526),(1034,132505648308384),(1036,14631485535),(1037,3121499),(1038,3383643),(1040,3416379),(1041,3209999204295301636121),(1042,1134987379708313724),(1043,139102718124192),(1044,1040449725382910154),(1046,16980353224),(1047,4612231017210124419097),(1048,3481903),(1049,116562259992776),(1050,138552827412575),(1051,14362984543),(1054,576490991423528982),(1055,2810143),(1056,232759326963731768409197854742),(1057,118761216082077),(1059,1950092726666313742),(1060,26599578134329822517215302),(1062,1040432131183337622),(1067,824241204979908742),(1069,132505916866772),(1070,3416411),(1071,27506309415048039130251290),(1072,8389378107),(1073,11474154054068413317134),(1074,16644055070),(1075,1139547611097399480),(1076,9298280537558256320614),(1077,15975159608053543911438),(1078,136353804197974),(1079,2744607),(1080,24181431293142290460262417),(1083,2941271),(1084,1544791853705510950),(1085,65289927187888124550340744),(1087,7933036814229268979851),(1088,2170475350252355925755882562535503),(1089,284758853980834210783664201807),(1090,69521315274641193637101768),(1091,113261375381550),(1093,1040432130981970062),(1094,72846488431799447537041464),(1095,8929260079443331440723),(1097,1085481321395232934),(1098,136354072559711),(1099,13208413754460270542886),(1100,136353267253343),(1101,136353804124255),(1102,1616862642554339408),(1103,1089999759597133854),(1104,972895731307430035),(1108,3481969),(1112,34760122474550209836146710),(1114,1400682712608161842),(1116,563013731270246456),(1119,316950433453554850310979813432),(1123,1508763056686776390),(1124,3416435),(1125,13688060629973029552184),(1126,13651153631026661179442),(1128,1053944579265749130),(1129,136349642858551),(1130,1085463729074946190),(1133,1711498159119638644),(1136,5111781311226121239406186403037387),(1137,4746653366473757432139193024839814),(1138,309521584070567438007828676663),(1139,1441222257623416887),(1140,113643491664804369251631160),(1142,36572035410387666129330190),(1144,32644945174231755805507610),(1146,8486322025257252274310),(1147,3416427),(1148,1914160142351212624),(1149,16980525283),(1151,1085497268072218825),(1153,120411020452000),(1154,132505916866767),(1155,1711436585461702748),(1156,968389382498779286),(1157,118211393167510),(1158,968387733030002838),(1159,1657393389933256784),(1160,1040449725315760270),(1161,121510733488328),(1164,995413729243439254),(1165,1085485721589465289),(1166,9150670557827942711496),(1167,14564384972),(1169,18740416487086828525240342),(1170,16174973137),(1171,2454451367926602397904283508342822),(1172,121510196502728),(1173,9298280542513307254996),(1174,14832853192),(1175,833265998702715032),(1177,136904768684149),(1179,9187577558973267247304),(1180,34155991790803599562948646),(1182,14228791503),(1183,132505044336838),(1184,8486326530506415587462),(1185,104576031414278396255133725),(1186,9298140916629864972444),(1187,75264524642109967228846280),(1190,977398780709625990),(1191,1058466322915647686),(1192,136905573990569),(1193,118761684885575),(1194,10551929457416385806361),(1195,9298244509318241820880),(1197,38689574245281106435366974),(1198,2028466290842674116885172300431366),(1200,175930249560120),(1201,35063091988392191936053318),(1202,1135037413930541228),(1203,13356005721448725102666),(1205,1040449725517127830),(1206,114363102093451),(1207,284753715345052500267926495246),(1208,1085494518957400233),(1209,932356186829086859),(1210,4722929492202868924472),(1211,9187577559523492823249),(1213,118761685926023),(1214,114363102478471),(1215,13872784779737511657576),(1216,132505044336775),(1217,8486475169637500305608),(1218,118211594469465),(1220,8486466158589753508040),(1221,9187577558973267239112),(1222,136903963369680),(1225,1139547611097399477),(1226,13208413754460270772294),(1228,1121530463808970968),(1229,21475860539),(1230,8671005660219757420744),(1232,9187514494833246453960),(1233,544999332492328985),(1235,1040450275608510671),(1236,1121528814205984976),(1237,10551893428619366842385),(1238,118761684885527),(1239,1085489020191482032),(1241,8929206035155875692742),(1242,136903694131257),(1243,8486488679886492393677),(1244,15975159621799385645078),(1245,10551947485560401289245),(1247,34155069322977379661070353),(1249,284757342233196325944452268058),(1250,70730683825120790760251596),(1251,8634058125577939419334),(1252,9298244509318241714380),(1254,2596457946922180315549132560752669),(1255,9187573055923462799573),(1258,104576695564619044209549341),(1259,12618090910408166268950),(1260,13758603409),(1262,127006881423399),(1263,86441553801714655652192281),(1264,76171514199766513923891408),(1266,1094492920239800467),(1267,119858445148206),(1269,1121529914053157077),(1270,1508769654561849426),(1273,75264635254966532226809918),(1275,492728548786953075409384194062),(1276,70428415436174596618125454),(1277,69521130771167260804972683),(1278,4746653365566915466453483746058440),(1279,579425459663930110651060027592),(1280,1121523315976626377),(1281,132506990485703),(1283,103375480398456633684475911),(1285,1040450275608019079),(1287,132505916833952),(1289,76171219020326789786992841),(1290,103367400792108542938767439),(1293,136904767873081),(1294,8929061901822569136274),(1296,1040450275608289415),(1297,8560329705974532849870),(1298,623997044361407791259610415304),(1299,76171514204273961841959128),(1300,9298280542513911234761),(1301,1121528814138884313),(1302,76171514204260216671240372),(1303,4219246331805963177450369021198472),(1306,1121529912375042229),(1308,1121523865061089449),(1309,136903627743435),(1310,13688060625574446301264),(1311,8633913992245169733770),(1313,1121530462130856089),(1316,8486479672687237652682),(1318,9335174029561080512725),(1319,8929206035155875651785),(1321,1612398074985767010),(1322,121510599155912),(1323,511836192119654995928174046706467483344918),(1324,8855486620551492485288),(1326,1094493471136735379),(1327,9298244509318241714379),(1328,8006855317922267128010),(1329,1058460275534569670),(1331,1094493471136465043),(1332,70730204196260227071967433),(1333,8634058129426297249993),(1334,544759813907237043329574289551),(1335,1085495067773624465),(1336,1040450275608486035),(1337,9150666051479267909830),(1338,1085496714558021774),(1339,70428415458710739180142726),(1340,8966090515553747280019),(1342,139104932724896),(1343,1049465169229701254),(1344,1085497266528559277),(1345,9335174027911947329752),(1347,10551947471814895312910),(1348,1085481323207401670),(1349,1080981022584717456),(1351,972895730300936330),(1352,1103483076057931942),(1353,96218677100583),(1355,52230762151962),(1356,4243179011357081280534),(1358,98416425255046),(1359,1040432681274695830),(1360,54408119017795615619891334),(1361,1085495065357689003),(1362,96768767614991),(1364,28714054498907519216566294),(1366,41875732786451682312181585703694098631),(1371,9187577545776375971992),(1372,127008760782983),(1373,1089999768187879590),(1374,136903963304096),(1375,1053963823470960778),(1376,1049465171377447046),(1377,1035947225669755014),(1379,1121528814205796553),(1380,113261375111214),(1381,136903761969247),(1383,16913399937),(1386,810744701695393960),(1389,13614120508748389236750),(1390,1053944579802652841),(1392,132506722140336),(1395,101716571005070),(1398,7969961829223346929810),(1401,1062978720112394410),(1404,1657391190910009447),(1405,1135039612953878729),(1407,1139547610493419701),(1408,8597218685024632193230),(1411,76473561182725833286451372),(1412,132505177284623),(1413,1099011914909237331),(1414,74962293209700666021634215),(1415,1878069771674411100),(1417,9150675058121249792105),(1418,1116991675178483832),(1419,9298249001915302977622),(1420,13355924648408021327914),(1421,9298244509318241714317),(1422,1094498968359288949),(1424,8892317050607614156998),(1426,121510599254173),(1427,38884584370724776037888227705829376134),(1428,124806650757288),(1430,1135041812513841332),(1431,9298249016208954138736),(1433,5111783788315420822729688700616904),(1434,8486479672687170502817),(1436,896317493198766215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1106479,get4 s1106479 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1106479 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242213bc82d0829 0xa6e192893d06aa 0x13241d783ab0fd9 0x7741ae8a5d0066) (w 0x250416c86f48067 0xa8e1aa84c70516 0x8ac0b384050549 0xebc1d8889502e2)) (q (w 0x524151839b0742 0x141c28784270066 0x242c00c81410536 0x93c288811302fa) (w 0x10242ca40338a22 0x102435c41139016 0x11ec13041678e82 0x1d1420486bc82fb))) (q (q (w 0xe14325813a84c3 0x2d43d187b50c5e 0x113c35f889f0c46 0x2d6090889b0812) (w 0x49405b823d0485 0x2612091c0190246 0x4ec276828d068a 0x1e0c3258795132a)) (q (w 0x108429b863d0c86 0x90e290823d889e 0xa8e3a784050d75 0xff2152c0e9021d) (w 0x102c39b423d847a 0x1aec2058732854f 0xa9e15386be86b3 0x8f21c2c8851449)))) (q (q (q (w 0x203409d423d899a 0x2be2201c5370a3e 0x14dc28f86451152 0x14ec11588b889ab) (w 0x15561d68a4e8a43 0x16d63a984050d7d 0x1716526893d04ed 0x59c13080b5010d)) (q (w 0x142c28a85190066 0x87409787b2816b 0x215c04982150436 0xa341c883df006a) (w 0xb5418d81e7062e 0xe8400c8537123e 0x59e1d5893d089e 0x3fc4b380a305a5))) (q (q (w 0x180c2fd857311ee 0x4bc478843b02de 0x184c04080930436 0xe441ef80d3006a) (w 0x79c18b804d051a 0x108417482d50636 0x1c7c23d893d123e 0x1b7c39487770d16)) (q (w 0x59c3bd876d0d82 0x14641e380190a76 0xec4183850b0a2a 0x2061d689130756) (w 0x874097863709e1 0x215c04982150436 0xa341c88a6d006a 0xb5418d831703ce))))) (q (q (q (q (w 0xe8400c8537123e 0x1dc42108913127a 0x2043b98769165e 0xeb41d5850b0a2a) (w 0x85c2a682148103 0x29b401a88570126 0xc6c18b81e70722 0x6429b891f05aa)) (q (w 0x1d8c26683a10a2a 0x24f428587670066 0xeb404087651226 0x20605a80330756) (w 0xc441ef82a50245 0xd4c1cd8399016e 0x105419880b5039a 0x105449e8081082e))) (q (q (w 0xa5c14540a38102 0xfac1f483d90732 0x20605a80810146 0x2264266847b0485) (w 0xe041ac82a701f6 0x14dc05a80810632 0x20628585150066 0x21c20485590d59)) (q (w 0x16fc20a80a38642 0x9841e68121106a 0x20428585150a32 0x20942ac85f0816b) (w 0x43c07480eb001e 0xe6405b831107be 0xcc449e83530736 0x26340e689030642)))) (q (q (q (w 0xf1c00c80b5075e 0x2d6040850b0a2a 0x24f42df8a771255 0xebc556839881d7) (w 0xfa41ec83db01d6 0xcc00c80b507d6 0xe1205ac0810a16 0xf6458040eb8a16)) (q (w 0xafc49584150247 0x20dc56580eb050e 0xcc2858081016a 0x4bc10e89268103) (w 0xd9404b80cf042a 0xeac1d0844f0726 0xe7c05c8148816b 0x93c40c80190fd6))) (q (q (w 0x18bc11588e881d7 0x3ac14689950f06 0xe84127891f127a 0x2d41d881710756) (w 0x16d428482a30842 0x2d640c81410a1a 0xe4409d8a630545 0x59e1278819068a)) (q (w 0x86410e853b0f75 0xe540b7c897025e 0x192c0b380eb051a 0x1334276862f0f06) (w 0x247c49e80b5028a 0x206429b83a10756 0x50422785b5049e 0x50419081b0816b)))))) (q (q (q (q (q (w 0x3ae05b8171082a 0xcc0c280b5073a 0x26520b3c0811032 0x59c0d8c28d113a) (w 0x14dc28482a30842 0xc840a0844f0b6a 0x2040c280b5082a 0x1e544bf41678066)) (q (w 0x4ac093861b011e 0x2bcc23c8499093a 0xb7c178831f0f1a 0x113c00c85370a36) (w 0xc9419883210282 0x93c0c280b5082a 0x16d40b38145099a 0x4ea10bc0330102))) (q (q (w 0xa9629b847b147a 0xbc410b83970251 0x52415282a30a2e 0x113c40c834506ae) (w 0x105449e83210282 0x641278185016a 0x16d40b38145099a 0xe6a094c0330102)) (q (w 0x61405a812901d6 0x2d604088190066 0x18bc146878302dd 0x2954276861f03ce) (w 0x14dc1d0840f123e 0x2bca075c4cd089e 0x128417d80cf034e 0x1f2418d828b0172)))) (q (q (q (w 0x4a628b892906de 0xb7c579847909a9 0xe6c05c81490aee 0xa8c07584cd0252) (w 0x20b40a283e1047a 0x16d42aa8019016a 0x20640a0824f030a 0x1862075c0330102)) (q (w 0x3ac19084a30332 0x2d41f0882d028a 0x6140a08537089e 0x206412785550b6a) (w 0x2bca05ac0810066 0x5e42db80eb91f2 0x8cc4f3800b04d2 0x146c2c082f1043a))) (q (q (w 0xc8427181850a6e 0xddc4c683990622 0xdc41cd80b90292 0x15544c585c5144a) (w 0x22541d78033049e 0x640408819016a 0x114073804082cf 0x28e4005810f02ee)) (q (w 0x108423d87f1089a 0x5240b385170546 0x2dc14683110626 0xe6419083310172) (w 0x138c4c68abd0736 0x514512837706e2 0x22541d7898b0b8a 0x6142da8555016a))))) (q (q (q (q (w 0x20440c8141049e 0xce01980190a6e 0x13f2022c50d010d 0xb6c47040818a52) (w 0xcbc4db85bf166a 0xb6c50940b59032 0x201c20c8a491226 0x39e40c832f136e)) (q (w 0x39c56080b51641 0x26dc28a850b1392 0xcc19780191032 0xeac1d68590816b) (w 0x522073c32f075e 0x293c05c83990336 0x39c13b890b052e 0x6405a8033065e))) (q (q (w 0x247417f87e882cf 0x1e320b7c615052e 0xda0bbc4ad00ee 0x24c4a0821b034a) (w 0x1244536803510ae 0xc6c0f3891d0722 0x1fa437083eb127e 0xcbc00c83af075a)) (q (w 0x145428c80b50066 0x246c14540358a16 0x24141f583e907b6 0xd605a8033006a) (w 0x25b403080f9021d 0x7540a4825b013a 0x106400c851303ba 0x133446580d8806f)))) (q (q (q (w 0x14dc0e080370b6a 0xde0b8822b028a 0x86c09e81a50061 0xc6c0f380371282) (w 0xbfc17b83030546 0x225448e84890922 0xec41d583ad123e 0xcc19783a1075e)) (q (w 0x59c00c8141016a 0x6ec0214031806a 0x52401bc0610016 0x2dc00a822f021e) (w 0xddc1cd85010172 0x201c4e383ff06de 0x255c22f884308c2 0x10e1978019120a))) (q (q (w 0x9c0878235013d 0xbec18d84ad00ee 0x210c02182891476 0x5bc4ab846108be) (w 0x59c00c80b5065e 0xc44828807006a 0xccc08740438066 0xe6c05c80b70292)) (q (w 0x143c2aa88430252 0xc440389050086 0xcbc00c80b5006a 0x133429040318066) (w 0x10e0188836806b 0xa9c07d853b105d 0xec40cb83a11132 0x10c018824f0a22))))))) (q (q (q (q (q (q (w 0x10541d583ad0b22 0x1860218033131a 0x14541ec8b0112ad 0x1841f683eb123e) (w 0x10c0188033049e 0x249448f888480c3 0xcec0218031049e 0xc60198061066a)) (q (w 0x102435f882f0ce5 0x324019c53b010e 0x10e41a889b0742 0xd8c1e280cd0c91) (w 0x25b41ef406186da 0xefc019409d85ba 0xe8440c883705aa 0xca04fc8351136))) (q (q (w 0x27c18d40b5821a 0x20d405a883700d6 0x119a04fc3a11136 0x27404f8a9f022e) (w 0x29cc14c804300c2 0x142c28a85110856 0x20dc01885190032 0x10e20c84151032)) (q (w 0x4bc0a384070b35 0x25c324821b043a 0x13429b83630122 0x25e01888190a22) (w 0x8742cd858304d1 0x86c10a812f028e 0xf7c089808d0126 0x6429d8097013a)))) (q (q (q (w 0xb5418d804d076e 0xc440c84150b7e 0x1d41308043106e 0x10e01888371032) (w 0x18404e8519013d 0x106428a850b08ae 0xc402189050a22 0x1d600c88371032)) (q (w 0x340e8822d0065 0x44c03a81471126 0x10ac0308971013a 0x1454288883508ae) (w 0xc428c80190a16 0x20dc48283a11032 0xce44d80430832 0x1ac00483630139))) (q (q (w 0x1dc288842b100a 0x28ac17b84af0636 0x26a422a83b70b7e 0x6448284190066) (w 0x10c01888371032 0xa6416d8a888067 0xfac1f4828b15f6 0x2064021803307da)) (q (w 0x1612019c031106e 0xa845388a8f023e 0x47c2a589e48087 0x1dc29740618856) (w 0x11fc2c281470ab6 0xb5453180610f8a 0xebc1d6891f14aa 0xa8418e80390086))))) (q (q (q (q (w 0xcc01880191052 0x1c4420586ac80c3 0x14443dd82a680eb 0x14ec28580fb0456) (w 0xec40cb83a11132 0x24e0308033082a 0x2dc1538035032d 0xa2c14e839d0efa)) (q (w 0xfac1f480fb123e 0x226404983e107da 0xd603080330062 0xa7422d877d0321) (w 0xfb41f583e90516 0xc401a83af131a 0xce030824f0066 0xe8401ac53b1345))) (q (q (w 0x18626683b1032e 0xfa420b8341021d 0xa2c1a9839b016e 0x20dc19a891f0676) (w 0x24e019832f049e 0x222c4438b090fb1 0xd641ef8039007e 0x146428a80e900ea)) (q (w 0x1a41a980310126 0xfa441b891f039a 0x6419a833b0516 0xfe019832f049e) (w 0x3ec01f86410701 0x14541ac851900ea 0x93c285824f0066 0x24e1ec839880d3)))) (q (q (q (w 0xebc4d383531279 0xcc28a842b02ae 0x25e0348031007e 0x269c0ab820d0a01) (w 0x67c4ee84a2813f 0x18ac314858d1152 0xc84018853b0a6e 0x27cc44a40b58066)) (q (w 0x279c05a84b7099a 0x11d44888973009a 0xd1404f841f0856 0x269c26b8043073a) (w 0x6142da8145123e 0x14ec29b82a1012e 0xc401f83210032 0x660198069064a))) (q (q (w 0x2d638984090d59 0xfc13080a30065 0x20d428c85150242 0x27a00cc0191032) (w 0x247c1ce84d711f6 0xfc01882a1012e 0x640198069064a 0x269a00cc0190262)) (q (w 0xc449e891f06aa 0x640198069064a 0xc428888188063 0x102c37f40198032) (w 0x2262018c0190d56 0x20dc4c6841500c2 0x234172403381f6 0x14ec458403f8012)))))) (q (q (q (q (q (w 0x8941da889880c3 0xfc05e80c700c2 0xd4c4bd839b0142 0x20dc00c841310b6) (w 0x247c44283350062 0xcec19a847f124a 0x156407d4061906e 0x1841c0832106b2)) (q (w 0x145428c80750066 0x111a019c2a70a16 0x1872030c44d025e 0xc2034c53b0a6e) (w 0xb5448f4075844a 0x6401a8678811b 0x23b43414097899a 0x29434240a38d72))) (q (q (w 0x192c01e80d906fa 0x13c431c862f0b42 0x25c0e480a311a6 0x14542858537099a) (w 0xf204bc0d3009a 0x1a2c46980a510c6 0x14ec04b870d0d82 0x25e069804d0032)) (q (w 0xf9427981690265 0x208431f8795048e 0x70c350856b0ada 0x29447680e501fe) (w 0x1c2c3bb85bd044e 0x1afc39386db0ed6 0x14dc04b87630d12 0x13428a80190a76)))) (q (q (q (w 0x2943cf409781a6 0x1c7c33d88d3099a 0x25c37e871d0d5a 0x146400c853b0a6e) (w 0x23b204bc0d3009a 0x1c3c3bd868d0392 0x25c3bc87210d86 0x6404e83df01a6)) (q (w 0x1344c085190a16 0xba41c880330636 0xc5c48e87e908f2 0x142c019808d1052) (w 0xec41d783a10a2a 0x89433c4097875a 0x6423c803500d2 0x3dc039810e80d3))) (q (q (w 0xc6c1ef891f060a 0x1ce1d88419011a 0xec41d084cd00d2 0x63437c40698066) (w 0x49c0c98633029e 0xf7c249828d01a6 0x234039897d062e 0x1a438687650eda)) (q (w 0x55c28c850b0032 0x14542158033012e 0x34c4354069875e 0xc6c1ef8639009a) (w 0x23411380a509e6 0x1afc589870b0eee 0x14ec29b87710d12 0xebc1d080330032))))) (q (q (q (q (w 0xa343da40738762 0x23421084cd062e 0x1c5c38c871f0e36 0x1cc1d0851900d2) (w 0x1454215803302ae 0x23a2034c097075e 0x89c05282070f62 0x1dec34687750392)) (q (w 0x1c84361870f0ece 0x6429d807300d2 0xec41d085190a16 0x10ac019809702ae) (w 0x2982034c3af0a2a 0x1a6019806907ba 0x1024355822511c9 0x2a6435540738032))) (q (q (w 0x58c33980190812 0x1afc039889b0782 0x20d405a84090d56 0x142c00c80690002) (w 0xeac49e40698a32 0x724113838280e7 0x1afc31186c10ce6 0x102433b83bf0d56)) (q (w 0xc940398001016a 0x142c019801900d2 0x15a407f40018a32 0x7242d886ab0dce) (w 0x14ec29b8a97101e 0x15643bc40698032 0x1a603487710ed6 0x1c6c09c84210bf1)))) (q (q (q (w 0x1c7439087170e32 0xec24080690dfa 0xc4c18883df01a6 0x269c1cd83990142) (w 0x14dc49e835312f6 0x145428c850b0032 0x10541988321120a 0x98201dc0010066)) (q (w 0x20d405a81210ab2 0x105448283210076 0x142c28c85150002 0x102438040018066) (w 0x1afa019c0190d56 0x20d458b84cd0812 0xbdc0a584ac8077 0x20a42c28557138a))) (q (q (w 0x1aac202870280d3 0x236c48e40738032 0x13c4318863f00d2 0xeac1d68171044e) (w 0x14dc48283a10762 0x1cc12788190032 0x42da8895099a 0x90c0a0408d8856)) (q (w 0x2340c2815708f6 0x133412788190a6e 0x415185b5112a 0x114c06c408d8856) (w 0x1e0c3258795086e 0x108424e86170c36 0x55c23d8141089e 0x234190832f030a)))))))) (q (q (q (q (q (q (q (w 0x206429b82a30856 0x22542668073049e 0x247a046c0010b6a 0x122448f409785ae) (w 0xeb404b8829123a 0x1f1c021409d920a 0x25e41482df012e 0x28e38a84050d59)) (q (w 0x25c0a0844f0f31 0x14ec29b809d030a 0x1334039824f1032 0x51404685b5112a) (w 0x247c40c408d8002 0x14ec29b88e6816b 0x12dc315879100e6 0x55c4d3841f068a))) (q (q (w 0x93c44a85b51032 0x1ca05ac001016a 0x14dc3ce80c9844a 0xc9405a8141089e) (w 0x16d40a284cd0642 0x2341978185112a 0x2f2046c001049e 0x140400e80b5818e)) (q (w 0x135c5388585073a 0xebc12780190542 0x5cc4f3401d9032 0x336039812f0272) (w 0x146a072c53b0bfd 0x140c10e80e5019a 0xa3418987f1089a 0x138c48483990142)))) (q (q (q (w 0x50449b842106e2 0xa8c215847b003a 0x51403985b50a6e 0x6141928321057e) (w 0x93c40c83af127a 0x14dc26b89f2819b 0x61440c83af0a76 0x4e449c40e5849e)) (q (w 0x113452c83bb13ce 0x5040c28073049e 0x16740b280ea81d3 0x14dc09c82091552) (w 0x5040c280730a76 0x5d4573811a81d7 0x87407589e711ea 0xebc00c80e90a06))) (q (q (w 0xa3418983111032 0x24241cc897b0142 0x39449b837109c6 0xc84192893d019a) (w 0x263415f8417120a 0x93c40c808d075e 0x1a40ab408d8002 0x1e5c0c240698856)) (q (w 0x324034814101ce 0x14dc20a83a10756 0x93c40c80190a76 0x26340008895011a) (w 0x6c2034c0011032 0x61422783210a6e 0x81a066c24f065e 0xe640508345116a))))) (q (q (q (q (w 0x28c0e480cd073a 0x324039853b0a1a 0x93c40c8325123e 0x16d41518421011a) (w 0x10ac40c81570282 0x93c034832f112a 0x742e240cd8002 0xc9448f8827019a)) (q (w 0x10ac034832f0656 0x4046824f1032 0xca000c08d0a12 0x1664236401d844a) (w 0xce097841f0412 0x2008c1630021 0xbdc44640698a22 0xe84127853b1052))) (q (q (w 0xec40b88227123e 0x1cc40c898d112a 0xf2c35a408d80d2 0x165c1228525014a) (w 0x16cc0e087b70c7e 0x132c13984c90b62 0x24741c88479006a 0x14dc04684270c2a)) (q (w 0xeb41d0824f0a76 0x22541d88171044e 0x28c0398819131a 0x428381450a26) (w 0x1e5452b403580d2 0x183c30480a10b42 0x107c262896712d6 0x20a41508a730592)))) (q (q (q (w 0x2361d0853b0a6e 0x61404687f50281 0x93c2838145006a 0x89c1d082a30002) (w 0x263444a83b102e2 0xd603480731032 0x20a44e282d90085 0xd601a8414811b)) (q (w 0x81c27781c11639 0x1e54112853b0a6e 0x1274310861b0b42 0x83c23d8895089e) (w 0x269c0a28141084e 0x247c1aa85070142 0xc9449e829b030a 0xd4190832f0656))) (q (q (w 0x1cc12785370546 0xd600080691032 0x1f1c41482df0085 0xd428780008087) (w 0x11ec20183188003 0xe041a284cb08b6 0x28a41d985010a06 0x41f080751132)) (q (w 0xd610e80fb054e 0x1e54104806109dd 0x28432386430b42 0xa741c0839d07fa) (w 0xf8429d853715f6 0x13341ac80310002 0x2c044e4403181f6 0x41f5891f07da)))))) (q (q (q (q (q (w 0xd143c9813a80c3 0x14dc11e838100c2 0x3ec26683e10a76 0xd6418c800107da) (w 0xfa414583ed0062 0xc600083eb123e 0x2264495845b0245 0xd421582a70062)) (q (w 0x247c1f4828b06b2 0x145400083ed07d6 0xa2c14b813e8063 0x1863298000806b) (w 0x1841f483eb0069 0xc628880010062 0xa2c15b840d0125 0xc400083e907d6))) (q (q (w 0x14ec00e88b88063 0xfb401d883507c2 0x4d200ec0310002 0x24ac15d894f1452) (w 0x7444d85bf07da 0x15ec1f483eb0516 0x144401888370002 0x20a417a89c4803b)) (q (w 0x2064000832f02de 0x502018c01d049e 0xc40c28157047a 0x22541f082a30856) (w 0x155441681450b6a 0x740008819049e 0xbfc414891c806b 0x145c051403b85ea)))) (q (q (q (w 0x191c030c5a1007a 0x247405084790a3e 0xdbc02182b90192 0xcbc01d828b123e) (w 0x1cc40c83e10a6e 0x44168145099a 0xee00e824f112a 0x924052824d0d69)) (q (w 0x89c2d0855d040e 0xec43d180490c72 0x2064000853b0742 0x2332034c01d00e6) (w 0x16843258207135a 0x32427786390c5e 0x28c0b281c900d2 0xbfc1fb851715e6))) (q (q (w 0x206429d853705ea 0x20b40a284cd00e6 0x6140a0844f0002 0x18431c4069803a) (w 0x1cc29b80c909de 0xdbc15c80a1003a 0x50422780690516 0x20b40a284cd012e)) (q (w 0xec0c288950002 0x20641278555006a 0x322030c01d0b6a 0x1ec401e4069803a) (w 0x113c051806909de 0x269c05081410a2e 0x103449e836f1232 0xd401d818500c2))))) (q (q (q (q (w 0x15544168145099a 0x93c40c80010a6e 0x742da889500e6 0xee14b882c806b) (w 0xc441683f514d1 0x7412788190002 0x23a458786308063 0x12441482270282)) (q (w 0xf841d083b114aa 0x206444a8073049e 0x51401881850546 0x12600e8001105a) (w 0x324151817d13cd 0x14dc45f4061803a 0x2c9c54e84c880eb 0x18443f814906ba))) (q (q (w 0x1d426584270032 0x2340a0844f0192 0x11ec40c824f006a 0x51401881850546) (w 0xf8400e8895105a 0x93c02487c70002 0x2064535801d1032 0x26e2018c01d049e)) (q (w 0x12740e0862100d2 0x504213844f0992 0x2840a289a708f6 0x209c0c2835506ee) (w 0x1034197893d0536 0xa8c01883210822 0x93c000853b0a6e 0x206401a889500e6)))) (q (q (q (w 0xc601a850f003a 0x19c0d185c70291 0x7f4051819f13ce 0x23241cd80d90392) (w 0x17ec1a2804d0b1a 0x258c18d84ad0c06 0xbd417f81ef086a 0x26cc14584e7051a)) (q (w 0x1404265853306ee 0x1f1c039853b043a 0x11342da8421049e 0x206401883af0322) (w 0xd6000801d105a 0x24a418d804d033d 0x168410480a10736 0x4e421b86030b1a))) (q (q (w 0x1cc12780010a76 0x7440c8031075e 0x2cc11b809a8093 0x340dc8027021e) (w 0x21fc4b28149095a 0x20b420d80191126 0x93c3e388430002 0x7440c8031075e)) (q (w 0xd4024806193ce 0x5042da842108c2 0x64453f844d0546 0x1f1c0468001105a) (w 0x20641278031075e 0x24da01ac019003a 0x441680351666 0xc41d787c7011a))))))) (q (q (q (q (q (q (w 0xd600e8819049e 0x134030853b05dd 0xbd449f831b051a 0x1134230814100e6) (w 0x4416895714fe 0xc41d787c7011a 0x6400e8819049e 0xd541bb81de8093)) (q (w 0xc41d780010032 0x1ca030c01d1032 0x43a034c01d0c4a 0x5241ae839b0166) (w 0x1a44f3832900ce 0x132c28f86470b1a 0x61449b804d08f6 0xa2c17a80490636))) (q (q (w 0x504213803500c2 0xf8429b87c7011a 0xebc421841b049e 0x20b40a288190062) (w 0xd600e82a30002 0x145c23b85770301 0xa2c09582f505fe 0x11da024c37709ce)) (q (w 0xbd417f831b02ee 0x284146821080c3 0xa2c1b7839b0732 0x124280821d00c2) (w 0x1f1c20d807313ce 0xd402184290282 0xebc0c8844d049e 0x7441688190062)))) (q (q (q (w 0x184425640498002 0x28ba030c2f505fe 0x43c11d80650372 0x31c05e80290012) (w 0xdbc1bb839b0a02 0x118402480610516 0x20b420d80190322 0x1f1c02188430002)) (q (w 0xc41d7824f006a 0xd4287801d1032 0xddc2878a248053 0xd40218029126e) (w 0xebc1278001105a 0xa6018801d1032 0x42406384d9068d 0xd43e380bc806b))) (q (q (w 0xa45278a791216 0x93c00080190836 0x7440c8031075e 0xddc4d389368033) (w 0xcbc195893d06de 0x93c01883af0032 0x6000801d1032 0x1bf400cc3230ab1)) (q (w 0x1c3c37f87070cba 0x56c012401d8e12 0x202012c4af058e 0x288a014c9b30576) (w 0x241c390403188aa 0x268201ac7190e36 0x10e1d789cf06aa 0x1322024c9770a69))))) (q (q (q (q (w 0x1c1a030c36f06ee 0x148c159406584be 0x1a638a87110e32 0x1db43bd82650ee5) (w 0x1c1c132870880e7 0x14fc3ba40758e1e 0xacc3ab408d8a8a 0xe62049c76f0e76)) (q (w 0xb0415b84fd0982 0x26e2a1895a812f 0x1041378165053d 0x9ba051c30105ea) (w 0x10f403081c10ae2 0x28c1ff836f0732 0x255c1a383bb08ca 0x28e28384110a1e))) (q (q (w 0x11aa064c3ef0ead 0x1e843db83c900ca 0x196000826f0b62 0x19437e825f0e3d) (w 0x258404940658002 0x16ac3db85eb0b62 0x168c3a740cd848e 0x217404980d987a2)) (q (w 0x2a3a072c0010c7e 0xbec48e40e9887e 0xdbc26283ff0896 0x3ae28383470732) (w 0x194361805d0e75 0x2b241f081c71172 0x2cc26585130fbe 0xe5c26484e9024a)))) (q (q (q (w 0xd1c156843d00c2 0x2a74208850f12ae 0x3a4075801f0a0e 0x143c208850712ae) (w 0x184c29f895a80c3 0x1b24367800f104a 0xffc17d891d1416 0xe6c1a2835d06de)) (q (w 0x141c1a3850f07c2 0x3de0c684ac80cb 0x18451f806d00ee 0x1f7c0758065003e) (w 0x141c4ab80e90a26 0x2182030c4110a1e 0x153c05540658002 0x194361873b0eae))) (q (q (w 0x1c5c2a182008157 0x2ac23886fd0e42 0xda403640ab8002 0x28fc0da81b9021e) (w 0x12b428080ab03a6 0xffc4c182fb0982 0x18402189e108c2 0x144c287895701d2)) (q (w 0x42088507068e 0x1c3c41e868c80c3 0x132c0e383d71172 0x28454e80b30992) (w 0xab41ae84410736 0x4bc54782310232 0xd1c28783e1147e 0x18428987df0a0e)))))) (q (q (q (q (q (w 0x1d412f807280db 0x41eb802b03b2 0x141c1f0806d1592 0x18428987df0a1e) (w 0x27542a087a680db 0x1c6439086930e36 0x1f7c35687150e22 0x401540738002)) (q (w 0x16c44cd809280eb 0x76c2b5856910ba 0x1cc1eb807503b2 0x4283850f0a26) (w 0x1cc036804d0157 0x144c287850707c2 0x2c4399406d80c2 0x16c40b685690e9e))) (q (q (w 0x1ce2a1880f0df6 0x28fc56484cf03b2 0x2c63ef80e301d2 0x32404985490f4d) (w 0x43ef80b10eea 0x11ec2a089cc8163 0x15ac410824681d3 0x3ae00081d90b12)) (q (w 0x1aec34780e90d79 0x3a600086b50d62 0x144c28785070161 0x3ee2b484968163) (w 0x3fe00080e903b6 0x32404982bd08dd 0x2c402680ff0227 0x2c6289850f0a0e)))) (q (q (q (w 0x4342b985bb0cf5 0x250c08bc65f0bda 0x1a4c38d80d708c6 0x1bf438a87110e32) (w 0x18403680b10d5a 0x144c3ef850f07c2 0x26ac11040618002 0x19840e980a306f6)) (q (w 0x1f7c07680fb03b6 0x150c03a81d90a26 0x18b41ff406d8002 0x3341b780a382ca) (w 0x1b408681c715da 0xf842a1807503b2 0x144c3ef850f0a0e 0x151c3d3406d8012))) (q (q (w 0x1b43bd80c90126 0x1f7c287850707c2 0x76a036c0010a26 0x42a1807501de) (w 0xf84036804d0226 0x1b628785070a26 0x13041ce80b50a01 0x141c4f08983055a)) (q (w 0x14fc3d340758a1e 0x1a4c38f89d50163 0x1c5438887190e42 0x143c03a806d0d5a) (w 0x1f7c2088507068e 0x18400480030a26 0x144110406d8002 0x3942d9827306f6))))) (q (q (q (q (w 0x1624050839b068a 0x41eb81d901f6 0xd1407285b280eb 0x4340e38aed04e6) (w 0x141c1eb80ab00ea 0x3a40ec85130fbe 0x18f406c40758a1e 0x91c2d587b70bd6)) (q (w 0x14432b40ab8002 0x241f08074816b 0x24c04687a680eb 0xf8403a877b0192) (w 0x144c3ef850f0a0e 0x1f3405540758002 0xe6c1ce8345087e 0x19842c481d30142))) (q (q (w 0x407481d901f6 0xdbc05180aa811b 0x43457680a3868a 0xf8407f80e3011a) (w 0x2428987df0a0e 0x143c07481d900ea 0x1d628780ff009a 0x19c4052810d0d19)) (q (w 0x1dd416784630bca 0x1dbc39d87570d4a 0xf8403a86c30e1e 0x144c3ef850f0a0e) (w 0x275406b811680eb 0x1c84349871b08c6 0x1bf438a87110e32 0x18403680750d5a)))) (q (q (q (w 0x144c28785070fbe 0xa0410d40618002 0x1b61cd839d098e 0x3c36482030d9d) (w 0x3e05080bb0b2a 0x131c03ac2310435 0x143c007839b10ae 0x2c4159400f94ba)) (q (w 0x1ac435d86c1049a 0x412e850f0d6a 0x14fc04c874e811b 0x974564835102da) (w 0x17c087409983b2 0x1594410863f0132 0x1624075856b02ca 0x1b405080b7011a))) (q (q (w 0x144c28785070966 0x424d800f03f6 0x37405b810e80bf 0x1184156800b073a) (w 0xc02189e1146a 0x1044287850712ae 0x1cec10187568133 0x284055c6c30ede)) (q (w 0x255c04c806d00be 0x104428383470a1e 0x17e1f08061001e 0x2c629f85410ee5) (w 0x162405080a30735 0xf8407f804d01f6 0x3a40ec85130a0e 0xf8400780010a1e))))))))) (q (q (q (q (q (q (q (q (w 0x131c42682ac8147 0x134c1cd839d03a6 0x17b42f285730142 0x1d5c0648093059e) (w 0x28c361876f0e76 0x974007800300be 0xd1c289850f07c2 0x3e00080610a0e)) (q (w 0x1b405082630201 0x17e00085130d5a 0x1b1c26380bb00e9 0x17c4f080991306) (w 0x1044287850712ae 0x18f401a851314ba 0x250c2f6881d0ae6 0x1c4438c869301ae))) (q (q (w 0x18400786ad0e2a 0xd1c289850f07c2 0x3ec2c4400f8a0e 0x324438867080bf) (w 0x17c07440618e76 0x1a2036c0ab0002 0x1ab438a869301ae 0x1a402f808c80d3)) (q (w 0x428785130642 0x17c03086c280bf 0x97428383410086 0x143c289832100d2) (w 0xa34050806900da 0xc841b783990736 0xd1c007841b128a 0x144c287850707c2)))) (q (q (q (w 0x2b2403f802a801f 0xc1188017147e 0xd7429e80bd0ae6 0x117c1cc80a10a86) (w 0x255c3fd82bb0c76 0x141c20881090216 0x144c3ef800f0a1e 0x249420d402b8002)) (q (w 0xae00783f30056 0x255c31d80a10bc9 0x1d5c3fd8925059e 0xac361876f0e76) (w 0xfcc287850707c2 0x6432c402b801e 0x17e35886bb0d7a 0x1861b5837b0751))) (q (q (w 0x1e243d580510cc9 0x2c403080698002 0x15bc418838680c3 0x1b6564866100fe) (w 0x13f426e823b15ba 0x143c14e82bb0a06 0x1d600085130fbe 0x8c400b8a3f00d9)) (q (w 0x131405e8a010006 0x18403a839906ba 0x1f7c1f080a10ff6 0x42c02f81090a26) (w 0x4287802b001e 0x744698272802f 0x2c429e87910162 0xaec3fd401d8002))))) (q (q (q (q (w 0xe74260801d09fa 0x42408580170736 0x1f7c007850f0a0e 0x1aea00bc02b0a26) (w 0x7635a86b112b6 0x186000806907c5 0x1a600080e107a1 0x1d443aa81e10e99)) (q (w 0x17ac00e80690e9e 0xd1426284430f4a 0xadc04b83990162 0x144c3ef850f0582) (w 0x106c3fd80010642 0xac00783e1002e 0x42c4df8670802f 0xc2c028867080db))) (q (q (w 0x1b420d8321067a 0x3841e985e90b9a 0x1cec3ab8775059e 0x5c036c6c30ede) (w 0x143c28383e10056 0x144c3ef800f07e6 0xd1404d40178002 0x249457d89571602)) (q (w 0x1c6438883f307c2 0x16e2015c7fb0e42 0x19ec32f80a50446 0x1d600081090216) (w 0xadc1cc834512b5 0x1c6c2a080750836 0x1c6439087fb0056 0x1ab437e87150e22)))) (q (q (q (w 0x141c1f087df002e 0x5e00785130a1e 0xae21282bd00d1 0x150c1a280610039) (w 0xaec31d83990142 0x104408589570ff6 0xaa00ec25d07c2 0x1d5c1cc80a1068a)) (q (w 0x1fec15d863b0d86 0x249420d8957003a 0xea200ec3f307c2 0xdac39c867d0456) (w 0x1db4114876880c3 0x18fc2d886d30eb2 0x15ac2b4827f059e 0x974212802b0bca))) (q (q (w 0x19a4483866a80eb 0x20742b9863d1356 0xe6c1a280690bda 0x97407080750142) (w 0x199400c875080d3 0x18403480198e9e 0xea410e810680c3 0xdac39a872f0a82)) (q (w 0xb3c2d883a680d3 0x87421285e50ad2 0x1d61cd83b30142 0xac27e80a10c75) (w 0x141c03a83450982 0x18403480190a1e 0x42c02f88430562 0x5c1f084110212)))))) (q (q (q (q (q (w 0x143c289800f003a 0xcf402f40198a0e 0x18202fc3f30a1e 0xac43f78097016e) (w 0x17c19e850f0686 0xfcc1f080190836 0x3c00e801707ee 0x1b4283850f0a26)) (q (w 0x141c1f0825d003a 0x3c1f985130a1e 0x16bc32f40178002 0x42c31d82630a86) (w 0xfcc492881512ae 0x43fd87210d5a 0xc8c56d890e8033 0x4085865f00a2))) (q (q (w 0xd14131895a803b 0x7420d82b70732 0xb3c00c871b0a82 0x1c4438c87210ff6) (w 0x3c00b86ad0e2a 0x144c287850707c2 0x207431f82ec801f 0x3343c585b10b66)) (q (w 0x19f43fd822b0672 0xec41d685430e72 0x1ccc39d872f075e 0x5e000825d07c2) (w 0x1dea00cc5430ead 0x17b43c8899b01fa 0x199200ec24d0566 0x1cc4d581d30372)))) (q (q (q (w 0x1ad43ab81d901f6 0x19a202fc00104ba 0x1cc4d581d30372 0x7435d876f01f6) (w 0x20c3fd805f049a 0xf8420683af075a 0x5c289800104ba 0x76283850f001e)) (q (w 0x17e23d822b12e9 0x32413985e30565 0x1a343fd85490456 0xf8403287750ef6) (w 0xeb41d883af04ba 0x1a042a1805e80c3 0x1843ab87510eaa 0x17e1d883af07c2))) (q (q (w 0x1a142a1822b0af1 0xec402f876f0eda 0x9740078507075e 0x3c00b80010a1e) (w 0x5e00e85070a1e 0xb3c00080db08a1 0x8ac3c389d4803b 0x1fec38f867b0d26)) (q (w 0xb0c2a183af0762 0x1c54007878112ae 0x1c84388850f0e32 0x98c00b86ad0a0e) (w 0x206c4ea405f8a26 0x1c8438c8693006a 0xf84356805f164a 0x143c38a8507001e))))) (q (q (q (q (w 0x3e28980170e22 0x26ba00bc2bd0565 0x118451c403585f2 0x1862a3873880bf) (w 0x21c2032c5470ea9 0x43e94069851a 0x1ce0b6860a80db 0x1d62a185470ef5)) (q (w 0x98c32f80d70ba5 0x1c4438c86930d5a 0x1dbc4a186c280ff 0x40a046c73b0d4a) (w 0x27da00bc001002e 0x41cd839d068a 0x266000825e812f 0x26e1b783731305))) (q (q (w 0x1ae2051c0510cbd 0x12a2052c69b09a2 0xe4c10a40ab88c2 0x260c04d86a88163) (w 0x4080409b801e 0x2ee0008104816f 0x40a05ec0010711 0x41e940cd8002)) (q (w 0x37600083d081b3 0xe32071c001079d 0x41c740e58002 0x3ae000838a81d3) (w 0xc2a077c00107a9 0x418640fb8002 0x3fe000830881fb 0x154a080c001061d)))) (q (q (q (w 0x436841038002 0x41e0008450820b 0x9b2089c0010339 0x42ba41178002) (w 0x60008840823f 0x4862e8879104dd 0x12b44c482f713f9 0x150c3bc4123865e)) (q (w 0x2da094c82d024b 0x36405085ed0ae6 0x14e41648a3b121a 0x4c6246812481b3) (w 0x1dc2e1816d0ded 0x1a2435f810f1046 0x234413e82570d42 0x14d4286818f0e3a))) (q (q (w 0x27ec3b585430ef2 0x118427a8a49133a 0x4c425484ad1352 0xedc2df83c10e8e) (w 0x4a44828419131a 0x2a0c4824129865e 0xef4563845f1452 0x2a0a094c32f0252)) (q (w 0x2b1c20a845f077a 0x29c0004131877a 0x5442c741338a72 0x91412384390446) (w 0x1e442ae87bd04de 0x4d629c85e10bba 0x28405482150e15 0x217c1a68135023e))))))) (q (q (q (q (q (q (w 0x95c0f586a101b6 0xa440c7827d03c6 0x13ec3b182cf0a6a 0x1c74226846109ea) (w 0x12b44d487530ed6 0x142c284850d0952 0x16fc1e0848d0d12 0x26343a382770742)) (q (w 0x1cdc3ae8131105a 0x24b404d41318252 0x4c609881248137 0x13402981ad0205) (w 0x4d409080fa826b 0x7c4167827d0316 0x87428585350ea6 0x25442808977094e))) (q (q (w 0x137c284876b09fa 0x4a439b8539105a 0xd04336833b0642 0x4940988925076e) (w 0x82c00886aa8243 0x4962a1874a8023 0x17dc3b386550179 0x4c62a1870e8253)) (q (w 0x4ee29c859f01d5 0x1d9a09ec5430d19 0x21e405e413f8a86 0x2c605884c88283) (w 0x18c18e80211671 0x18e05881dd023a 0x1a9c2c6816d0fad 0x8407281c50bc2)))) (q (q (q (w 0x47629c828d055e 0x14e401880330891 0x25407c80c88067 0x13241a2836110be) (w 0x2a401984270bee 0x7a40f9822f0262 0x11e424886e503e2 0x13ec0ac84a91636)) (q (w 0x1c8409283a1043a 0x1dbc39d82cf0a26 0xce28880190a1e 0x31436a806f0201) (w 0x6e42b185cd0ce2 0x39408185e10bba 0x14e405482230422 0x87c303406f859e))) (q (q (w 0x1bc38780b103aa 0x113443484270bee 0x14e401984ff0abe 0xebc09283a10936) (w 0x1dbc2df85110032 0x1cec1e0868d0a1e 0x2c60ea80b08067 0x844081824b01ed)) (q (w 0x2c409880a90446 0x21a437284270bee 0x2b4226845509f6 0x126c29c84af0786) (w 0x1a9c23e81ec815b 0xc4d48a3f08f2 0x2534154801b0042 0x1cec16780ad0066))))) (q (q (q (q (w 0x144400c83af024a 0x1a34287876f124a 0x144c2a187210782 0x1b0a00dc3bd0a0e) (w 0xc6c146804d085e 0x14e422a8a5f062e 0x2c2c0774021924a 0x15ac07081d710ba)) (q (w 0x71423786c3104a 0xce39086e5037e 0x1a9c09c8587070d 0x1dc0a58033036a) (w 0x88c08e831d009a 0x13ec03181310152 0x27ec52f88d108c2 0x4fc52481230592))) (q (q (w 0x1c8400d8021084e 0x283c2a1876f0d1a 0x144c0928019124a 0xe8429c85110a1e) (w 0xef428383c1075e 0x2a411189228037 0x5b409f81310272 0x54c35384450426)) (q (w 0x12a424886e5036e 0x1c8449285bf15c2 0x14e43b7874b0d1a 0x12fc2a183c1075e) (w 0x141c28785130986 0x6c27c84f509ba 0x1cec02986708037 0x231c08040218a86)))) (q (q (q (w 0x150c39d40338522 0x6e00d885a80a7 0x29c09882350279 0xedc20a4063815e) (w 0x26ec05a40ad8036 0x3a42f085730176 0x43c0658379068a 0x16c08a40b58a72)) (q (w 0x2dc135827b00ae 0x16843de80bb084a 0x3a42f085dd0ae6 0x78c0f98379068a) (w 0x4c405a81090476 0x204c148821d0a72 0x2ec21280a280af 0x10b4009895c80b7))) (q (q (w 0x108c07f834d074a 0x3943bf84350872 0x176c31a85cd01d2 0x4f402d856d0ade) (w 0x18c02b82350a26 0x25441b385391026 0x136c27e844d0a02 0xc841db84170522)) (q (w 0x14c4f5813f0682 0x10c0568507024a 0x6c1db8287120a 0x144400c40138242) (w 0x4e09085070026 0x2c2409781af0205 0x1ef42118439009a 0xa4419085390b9a)))))) (q (q (q (q (q (w 0x15e2a1808c8037 0x13f425484db0c99 0x23649784b080b7 0x2afa051c53904dd) (w 0xe47189890006 0x40421c804d1525 0x153c2e687bd0206 0x24c08385e902ca)) (q (w 0x1dbc39080c9059e 0xc02982910a86 0x16c4f0844d027e 0x14e43fd850f0a26) (w 0x6400983e10242 0x143c4ab4003824a 0x150c3b7405b88be 0x48402d80028127))) (q (q (w 0x1bc09840038026 0x143c213876f0162 0xe8400c81b50dca 0x4fc0298291027a) (w 0x7202dc543024a 0x144c3b787210a9e 0x16c08186a50a1e 0x13d427d80530a86)) (q (w 0x12a4524844d08c2 0x1fec17f89a90106 0xef41e08a550b7e 0xf8409085390006) (w 0x1692001c0190026 0xb242d4831b1062 0x153c06d8107048e 0x14e428785130e42)))) (q (q (q (w 0x4c090800f07c2 0x762a180030032 0x42422f82970049 0x961d787fb0216) (w 0x16e49f89290731 0xf8440980d701b1 0x106c3e380250d4a 0x64090800f075e)) (q (w 0x1be2a180130006 0x43c41280b314cd 0x1bc18d87cf00ce 0x150c352801d0206) (w 0x106c3e380250a72 0xc090800f075e 0x6c2f440038026 0x1134253850f00ae))) (q (q (w 0x27ac09284fd027e 0x1fec021805309b6 0xcec197840d124a 0xf8409080190006) (w 0x20fc07440038026 0x64c2a186e48037 0xcec3028ac702b2 0x962a18670803b)) (q (w 0x13f428184dd0039 0xc49683bd08be 0x1c12001c0130242 0x4e3a086b90bea) (w 0xa00ec0a90275 0x4a021c1210a0e 0x4e38287170392 0x15e0d585d50359))))) (q (q (q (q (w 0x1be05b842504a1 0x20e42d803507fd 0x2cb2056c0510175 0x2c64cc833f03ea) (w 0x1402059c3350865 0x228205ac22f1522 0x21bc07e40b98172 0x32e2478a80818b)) (q (w 0x57a06cc4df1331 0x1b0207bc9a90326 0xaf407740ff8a0a 0x4562108880820f) (w 0x434011823501a1 0x28434387090cd6 0x2dc4ef89bb1356 0x2de28487688047))) (q (q (w 0x47607780d1859e 0xa2c08683370839 0x8c343866b105a 0x8e29c89df1356) (w 0x1a3405381ff12a9 0x288a09cc3a10782 0x115451581458856 0xe8429c86070293)) (q (w 0x10ba0a5c3c1075e 0x24fc18d828d009a 0x1f2c3de8a52829f 0x275c210804d0bba) (w 0x64226886912de 0xb5c13a876f14be 0x1b0c053814b029e 0x12cc24d853913b2)))) (q (q (q (w 0x4941db83a10006 0xcd41e0813d075e 0x52e56780750b7e 0x9d400c80d70271) (w 0xe840018539029e 0x16fc19a83af024a 0x4f40a586a5159e 0x4e640980750782)) (q (w 0x108439085170edd 0x113420081290192 0x12a41a587670bee 0x244c17f80191352) (w 0xef41d0800307c2 0x16fc19a83af024a 0x4e40a58acf00ea 0xc1403d810e829f))) (q (q (w 0xcd420c83c1095a 0x1ee56780750b7e 0x180c2b981171025 0xf0409e844d086a) (w 0x6428c87210842 0x16fc244876f1106 0x1ec23c8acf0006 0x1d41d781250bee)) (q (w 0x14c1d0814f0ece 0x45e0a586a50272 0x4f406981331025 0x1d41d781250782) (w 0x286c25b40d38742 0x17643c888c90146 0xf7c1a280bd0bc2 0x108400c811701a6)))))))) (q (w 0x11e4244876f1106 0xc3b385f700f6 0x52c1d781250742 0x16fc0a7813900a6) (w 0x12cc0a48acf00ea 0x1d41d78acf0006 0x7b8272 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26599578080276728162500630),(1,1135044011469316210),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1094496220117393614),(8,117659959230487),(9,569517102465632822895342714894),(10,109413823348873),(11,264946977058585755172072538126),(12,138553095888986),(13,1292580927314640918),(14,319415129713762427550740922393),(16,9298086833846346965007),(17,214033720529048555203558831687935984736627329761255450),(18,138548129832976),(20,5132066197011603266104679483474121),(21,3394610782212584628246),(24,75264524642109967430238414),(25,31435871780660140250316814),(26,132505983885488),(27,596749970715936040035852312712),(29,1139532216189706439),(30,11437499272096421175318),(31,579422437386256546727319494803),(33,136905371951218),(34,16980295766),(35,797222905616375946),(36,626472924513770026206316077244),(39,708167595791297950663141965871),(41,138552290582606),(42,139102718066848),(43,8597218666330316988586),(44,1139543212648169648),(45,72845935065557718303047878),(47,1121528812863414441),(48,136353267327054),(49,76171513947507200765452311),(50,136354072633434),(52,60147011360698052473208849),(54,1048638),(55,86445058993852979754557462),(57,264948790484262719457119920175),(58,16913465473),(61,1135026416666026108),(63,579418204928159558188122464314),(64,1139547610493460696),(65,76171218948268646261457052),(67,14362820694),(70,596758434119136656263451410584),(71,599232499111769452597506064552),(73,138554169630826),(75,534855082268526168386226962446),(76,991287),(77,8486497688185728516296),(78,74962293205217409976893647),(79,40546362808845060489775204407403012247),(81,21475893304),(82,708171221461708926612297728047),(85,1121528814205796521),(86,10551893428619366809617),(88,76171514204273961841918163),(89,1139547611097522381),(90,1121515066753458342),(91,139104327958634),(92,972895731307700371),(93,1288063580368977934),(98,1292577078822617102),(100,9298140883638609731611),(101,1139543210836074669),(102,1288063580369010702),(103,8929174493463661822102),(104,9335133426786360746059),(106,1292591920887226382),(108,9335174030110903435477),(110,1558296054712647706),(113,1558296054712647754),(114,1540279456911376406),(115,9335137995265630986447),(116,1540278906820018198),(117,1540279456911474710),(118,119859250954395),(119,1558295504352788506),(122,8486331036855090684078),(123,1121528813870252205),(125,1504246261309063182),(126,1504246261309030414),(127,1139543208419590174),(128,1504245711217672206),(129,11677450286),(130,12765561280206010277917),(131,1292583126337929242),(136,2089335797133173826439968242941962),(137,2287607957414295584782),(138,2332742055024220923773504356761679),(140,91819019944070),(141,98967590625448),(142,856730980598515384097627037722),(143,846824135369716858559388114966),(144,1121529364296507506),(145,596757829582484924594896044208),(146,138552827453526),(148,5111736734802547192873086609973330),(150,103916131229862),(152,138550679969846),(153,38991104701380416334151705),(154,6494019569317285339151),(155,1414180314733166623),(156,1135026417001570428),(157,319415129713762427550740922390),(158,138548666703896),(159,138553901195366),(160,31435871735624144177905702),(161,14765203601),(162,73148646207873682847219918),(165,1135026413646127228),(166,1035937327380496551),(175,1121528813870252208),(176,3209985700644520189978),(181,1139547611097563357),(192,837765199746654346),(193,108202661326189092844003375),(200,9298280542513307295960),(202,1121528813870096557),(212,810742502202212376),(217,1053941280395296874),(227,136351656902713),(229,927840490828922958),(231,1139514620849135674),(236,981870484633411611),(251,10551929466763308425241),(258,34760565381055563587575855),(264,31435871654542306642878486),(280,118761685573767),(288,7505387856700126030729720984199195),(297,8855419025868774957083),(305,63),(307,1288079525166702606),(312,13466420430076284846086),(315,139102718132424),(316,1035926881885814886),(317,196819561537603),(321,14647165200672710262850),(341,8560329705974331457736),(346,23879015370797896071069710),(354,62871780364736984255660168),(358,1414193508872806426),(360,2028466291749516073564784185065478),(377,8634058125027579117706),(381,15906570445),(406,1121528814205788361),(414,14228791441),(415,1121528813870317752),(419,1135028616763613340),(420,139104327958586),(429,1121498024188764299),(442,111834677736913307106238519),(479,14564294809),(486,1035948325181448397),(491,16644964481),(509,9335151509361906786461),(512,34760011924706101771681818),(529,12322888959833724805134),(530,1288079525166702614),(533,16242262243),(535,26599578080276728162492430),(577,986388935453491335),(578,13429788193594314162220),(586,1080994218401956011),(591,981883686357368922),(602,128457260727661745998151750),(620,1139547611231617208),(626,1117027414004408500),(642,1139547611097038878),(659,8486484144393913065499),(680,1040450275608486038),(682,1089990971021189321),(683,8523373161384681005198),(686,3547451),(688,3547409),(691,3547421),(697,3547423),(702,136905573728409),(703,163425616307353245215308726278),(709,1508739963184005134),(710,3547439),(712,76473708761179823500034248),(713,109412029908202683451793455),(720,3547447),(723,9150512881256066572303),(726,12322906976431257542726),(735,16711885004),(736,1562783158712483878),(742,3481935),(743,3514703),(747,118761148645521),(749,3449175),(751,3514711),(760,1080944184179867760),(761,1878064270491967514),(763,9298194954321929101383),(766,2941263),(777,1116972981198831736),(778,614091105900292572028834799814),(787,76473708761179823164465352),(794,3449191),(813,1121528813870399686),(852,4908912642396202648349303235002568),(874,100949254004974105169363023),(968,3547457),(995,972895730972352647),(997,977397681265098894),(1006,101167352135703),(1008,12618090910408166268998),(1015,118211527385238),(1021,14832697501),(1022,2629947),(1024,9335137988668561154249),(1025,12876277769596593307714),(1028,1121530463808848073),(1033,16912490526),(1034,132505648308384),(1040,3416379),(1042,1134987379708313724),(1043,139102718124192),(1046,16980353224),(1049,116562259992776),(1057,118761216082077),(1059,1950092726666313742),(1060,26599578134329822517215302),(1069,132505916866772),(1070,3416411),(1071,27506309415048039130251290),(1074,16644055070),(1075,1139547611097399480),(1078,136353804197974),(1080,24181431293142290460262417),(1083,2941271),(1085,65289927187888124550340744),(1089,284758853980834210783664201807),(1095,8929260079443331440723),(1124,3416435),(1130,1085463729074946190),(1147,3416427),(1151,1085497268072218825),(1154,132505916866767),(1167,14564384972),(1170,16174973137),(1174,14832853192),(1177,136904768684149),(1182,14228791503),(1183,132505044336838),(1185,104576031414278396255133725),(1187,75264524642109967228846280),(1192,136905573990569),(1193,118761684885575),(1194,10551929457416385806361),(1195,9298244509318241820880),(1198,2028466290842674116885172300431366),(1207,284753715345052500267926495246),(1211,9187577559523492823249),(1216,132505044336775),(1220,8486466158589753508040),(1225,1139547611097399477),(1228,1121530463808970968),(1232,9187514494833246453960),(1235,1040450275608510671),(1236,1121528814205984976),(1237,10551893428619366842385),(1241,8929206035155875692742),(1242,136903694131257),(1249,284757342233196325944452268058),(1250,70730683825120790760251596),(1251,8634058125577939419334),(1259,12618090910408166268950),(1263,86441553801714655652192281),(1270,1508769654561849426),(1276,70428415436174596618125454),(1277,69521130771167260804972683),(1278,4746653365566915466453483746058440),(1279,579425459663930110651060027592),(1281,132506990485703),(1283,103375480398456633684475911),(1290,103367400792108542938767439),(1294,8929061901822569136274),(1296,1040450275608289415),(1297,8560329705974532849870),(1299,76171514204273961841959128),(1300,9298280542513911234761),(1302,76171514204260216671240372),(1309,136903627743435),(1313,1121530462130856089),(1316,8486479672687237652682),(1318,9335174029561080512725),(1322,121510599155912),(1335,1085495067773624465),(1338,1085496714558021774),(1342,139104932724896),(1345,9335174027911947329752),(1347,10551947471814895312910),(1349,1080981022584717456),(1352,1103483076057931942),(1360,54408119017795615619891334),(1361,1085495065357689003),(1362,96768767614991),(1371,9187577545776375971992),(1372,127008760782983),(1373,1089999768187879590),(1377,1035947225669755014),(1379,1121528814205796553),(1383,16913399937),(1386,810744701695393960),(1390,1053944579802652841),(1401,1062978720112394410),(1407,1139547610493419701),(1408,8597218685024632193230),(1411,76473561182725833286451372),(1412,132505177284623),(1414,74962293209700666021634215),(1418,1116991675178483832),(1420,13355924648408021327914),(1428,124806650757288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1106479 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x61c01682710909 0x23dc503846d08e6 0x18042fd85cf0bbe 0x4a421a8033069e) (w 0x1dbc21084a9089a 0xba41d0849b0006 0xb24029872b0dc6 0xbdc4d485f70ece)) (q (w 0x2b3c2df833500f6 0x4e403a83af024a 0x32428b8720805b 0xb428a80191386) (w 0xb2417b89a90ece 0x52c09c805300f6 0xebc09283a10006 0x2b3c03a85bf066a))) (q (q (w 0x644482402d8a86 0x2b3c00184b3005a 0x874051407b80ea 0xddc03a802d0a02) (w 0x17b43c882f50516 0xcbc4c482c901c6 0xd2c1f084b3144e 0x117c49680190006)) (q (w 0x241403a812500f6 0xb8a03dc02d159e 0x2bc40940a385ea 0x2f62a18720815f) (w 0x37405e85430191 0x2bc07485d910ba 0x6040d080b50262 0x145c57981890236)))) (q (q (q (w 0xf8417d80350156 0x12cc0168415144e 0x2b3c00180190696 0x290c09e40ab80ea) (w 0xb3407480c10262 0x159c2ae85db01e6 0x41420085ed0bce 0xb42a186a50192)) (q (w 0x2b3c00180190696 0x145c05e40b580ea 0x2ac1458377016a 0x4fc14883e10146) (w 0x1ec02984b3144e 0x4940168415068e 0x28e03a8acf0006 0x145c05e83750169))) (q (q (w 0x2bc07485d91192 0x2b3c00180190696 0x5fc07a40ab80ea 0xd417a81ef15e6) (w 0x13dc14584e705f6 0x64405e80b506ee 0x28c05581310a2e 0x4fc14883e1068e)) (q (w 0xc2598415144e 0x14c03a8acf005a 0x24b201ac12500f6 0x12cc20a80351452) (w 0x1d4567802d0006 0xd451487fa806b 0xb400184b3082a 0x24a01ac075159e))))) (q (q (q (q (w 0x24b400c834b022a 0x4944ab844d08be 0x4fc1f0807b00a6 0xc2598415144e) (w 0xd403a8acf005a 0x140c0318812806b 0x108c2e585db01d2 0x49403a813f0522)) (q (w 0x134190807b00a6 0x67c0814063805a 0x2ca424584ab036a 0xa34224812f02aa) (w 0x18a42c685cd01fa 0xaac20f84b70c56 0x266426584e30a06 0x1d4001853900c6))) (q (q (w 0xc8403d8053005a 0x2b3c01a89250676 0x145400c4063809a 0x2b3c00180630696) (w 0xde2031c12500ea 0x287410d84f70112 0x2bc0988219019e 0x1d400184b30822)) (q (w 0x2845678925005a 0x1fec1bb80b48113 0x2f4044841707c2 0x641a5851701d2) (w 0x18d421c812f0a2a 0xa4421185cb0bb6 0x18c2268455027e 0xb403a8003009a)))) (q (q (q (w 0xc8403d8053024a 0x2b3c01a89250676 0xf44da84ba80c7 0x17842ec85a11192) (w 0xc05781c901d2 0xf60168075159e 0x138c0478a7515a9 0x140c19f8501094e)) (q (w 0x2a82044c05f0a2e 0x29d4003c00b000e 0x1f8406180708017 0x172c2b085db01d2) (w 0x40c01080fd0ba2 0x8bc11a813d0016 0xf4098805f0112 0x1ec02984b30a72))) (q (q (w 0xd0401289250642 0x2f40168063006a 0x145400c834b0a2e 0x1d45678003024a) (w 0x18ac0108846807b 0x55400584b70206 0x132c271841f025e 0x2664155833f0892)) (q (w 0xa34148813f08aa 0x145400c834b007a 0x1d4001853900c6 0x1ec0298125005a) (w 0xd4492833b0682 0x196c09f400b959e 0x1d4567828d0522 0xf603d8053024a)))))) (q (q (q (q (q (w 0x8d409e81f71025 0x49421081830262 0x18d42e885730126 0x10ac01e80fd0b96) (w 0x1d400184b30016 0x2b3c1a0802100a6 0x18e01a832100f6 0x8d410d803f017d)) (q (w 0x72409781310906 0x18d425c843b0382 0xcd42e485cb1192 0x6440498421007a) (w 0xb427e83710996 0x40c28c80bd124a 0x10ac4a3813f00c6 0xcec00184b30016))) (q (q (w 0x2b3c03a807b006a 0x2a8c46a403f8a72 0x3f40268007036a 0x14c28c8add007e) (w 0x18c081803d0642 0x2c2158947027e 0x1ec19d80030966 0xb427e84e30a72)) (q (w 0x2b3c01a892500ea 0xd2c4f685ac807f 0x13f4265803f0032 0xc840298125005a) (w 0x251c09f8421007a 0xd419d84b30856 0xc005809300f6 0x204a01fc075159e)))) (q (q (q (w 0x173c07e806380a2 0x1c622684350c02 0x941908053007e 0x4fc210803d0682) (w 0xcec259842b128e 0x2c049807b006a 0xfe03a8acf0006 0x108401f80710a05)) (q (w 0xb401e8947027e 0xcec190807b00a6 0x10ac01a8341004a 0x1d456780030966) (w 0x462005c00b0126 0x4d4118851b02f6 0x1340108103035e 0x9400184b30a72))) (q (q (w 0xd4c19780530682 0xdc427e84a706ae 0xb403a800b124a 0x4442bf4021959e) (w 0x61c04281e5052a 0x10dc120802f0862 0x12dc25e843504f6 0x18d40778b1908da)) (q (w 0x172c42e88f71192 0xbe16784210b92 0xb3c017802101f5 0x4fc029832108d2) (w 0x11341a98019068a 0x28a44d0837109fa 0x249419780030966 0xb403a800b159e))))) (q (q (q (q (w 0xd0403180248043 0xbe567832f00a6 0xb245798165026d 0x15ac410885d01de) (w 0xbc409826701c2 0x840498517017a 0xd4c1b8801912ee 0x12cc51489a1068a)) (q (w 0x1d4016800b0006 0x665678925065e 0x14e402880c50159 0x28414688130043) (w 0x64058839b0732 0xb400580030966 0xd04012832100ea 0x66567832f00a6))) (q (q (w 0x26c3e385431049 0x12cc5148415144e 0x1d40168acf0006 0xdc012c0190016) (w 0x64423080b9045e 0x289c04d805b002a 0xdbc1cd80c7021e 0x10541bb85010836)) (q (w 0x2c51480191086 0x1d401680030966 0x6e4162402f959e 0x4ac1ad81030096) (w 0xbc098823b0422 0x31c10e8015021e 0xddc1cd85010142 0x106c29c828906de)))) (q (q (q (w 0x1184226813f1086 0x26c02d828d0322 0x12cc0058a29144e 0x105456780750006) (w 0x43a00ac02d0032 0x1aa017c077046e 0x1dc017800d036a 0x7e443d810e805f)) (q (w 0xd603b850109ce 0xd201bc235021d 0x1dc0138025005e 0x20c1458a3b0636) (w 0x106c421892d002a 0x1184513809b0f8e 0x28a400c84150322 0xb400184b30016))) (q (q (w 0x28b2012cacf00ea 0x6fc1cd812b018e 0x240338365021e 0x28ec18d8077004a) (w 0x118400a828b0106 0x289c49681910136 0x6420d84151086 0x12cc016800b1452)) (q (w 0xe56780750006 0x155414b850f138d 0x24141f683f5105a 0x17c2005c003065e) (w 0xc7418b80390a92 0xe641ce80910f8e 0x24f420a803b127a 0x2c1a00ac0030016))))))) (q (q (q (q (q (q (w 0x6611d8ab70256 0xd544a8842b013e 0x137c28080c7134e 0xc5268551104e) (w 0x96001850907ae 0x92013c5090005 0x6fa005c0150016 0x143400140158196)) (q (w 0xb61d7800a804b 0xbe0d285071575 0x4ac06584e50a69 0xbc01ac1bf0a0e) (w 0x123425684a908b2 0xa2c1508557013a 0xeac1d68591105a 0x2c01683d7065e))) (q (q (w 0x151c38f400b8006 0x23fc2848614805b 0xfb4197882d1406 0xbe00183d7120a) (w 0xba01dc5470eed 0xf5c00189050a5a 0xf626f84fc805f 0x7c44a8818b0235)) (q (w 0xfe24a85350a02 0x12e247818b0a69 0x27fa029c5490ee1 0x57c257848d08be) (w 0x2a0a02cc059095a 0x2414416832d08be 0x271a02dc003005e 0xbc27e82bb0a12)))) (q (q (q (w 0x10541f883f50516 0xc20a85290006 0x137c01b850080c7 0xa2c0018827005e) (w 0x1ae031832b064a 0x14244a880190a01 0x1c6a00cc00309be 0x14340b080530392)) (q (w 0x1c24280821d0a0e 0x1af4129800309be 0xc94145802f00d6 0x2c3a280630656) (w 0xf9a017c05b0a92 0x275c17583a51006 0x15b442e85db01de 0x38401584250ad6))) (q (q (w 0x1434029871b0696 0x1af434380a70a0e 0x1d4401780f10212 0x15243a287250eb6) (w 0x209c1b3800b0a3a 0xcac192828b0006 0x14a015c05b00c6 0xc017c34b0a0e)) (q (w 0x18e285800280b7 0xef41eb402b8056 0x1c62a3876c80d7 0x200203ac5471629) (w 0xac001806b00c6 0x20e2a3861280f7 0x12b2042c5470d15 0x12341828109008e))))) (q (q (q (q (w 0x11e416828b078a 0x151c345842f0d81 0x14e400480470772 0x24fc146802b0742) (w 0x20b420c831b009a 0x2c043832f00f6 0x99a004c0030a1a 0x19c081886501aa)) (q (w 0xb403880090106 0xc6c026850d0a12 0x14e4032832f1302 0xa2a004c0630006) (w 0xcbc1db89890166 0x19e2838002808f 0x2c015807b008d 0x1af2004c0090006))) (q (q (w 0xc6c146804d085e 0x15243a28687062e 0xf5c1db83c11066 0xe8400585390012) (w 0x14d2004c07b0056 0x12a427a8461002a 0xc193848d00b2 0x56031802b0016)) (q (w 0xcbc013862713f9 0x1ec005800307ae 0x25ba023c00900c6 0x95c00381a9009a) (w 0xe8429c8505021e 0x1640da81b7008a 0xc023802b00c6 0x95c08740078016)))) (q (q (q (w 0x14d4003849f0107 0x12a40da81b709ea 0x18c0218059002a 0x1ec52a800b0782) (w 0x16fc17b800314fa 0x1e00480470056 0x17842b984250691 0x14c35e80a713ae)) (q (w 0x1c3a287510d0e 0xe8400580030a0e 0xac1e0854900c6 0xac1db8833008e) (w 0x1a8a003c04700f6 0x38443240158a8e 0xb41a5885f008f 0xea02cc025010e))) (q (q (w 0xa3402c80898a0e 0x19401c832f063a 0xedc01382e707ae 0xe8400580030512) (w 0x2416480630056 0xc01a84ac8073 0xd61eb84a908b2 0xa3417981a50895)) (q (w 0xec1a5804710be 0x141c043802d0856 0xb6425680350a1a 0xefc52a802705ee) (w 0xf5c03283c5065e 0xac1d0800b0006 0x24164806300f6 0x1c6a01ac039000e)))))) (q (q (q (q (q (w 0x96408740598a92 0x46429a8083001a 0x110c22584f508ba 0x10ac1e083151572) (w 0xb6417b85070a12 0x1c004802b0b7e 0x1a7a006c003006a 0x15243a840838a92)) (q (w 0x2462a486bc811f 0xd2c42f809381c2 0x343e5828d011e 0x16fc059805300b2) (w 0xb24031802b0742 0xd401c80070012 0xc28680870a0e 0x20ca003c4190016))) (q (q (w 0x1a005c03900f6 0x1ec004800b14aa 0x152434340078056 0x2e285808e8013) (w 0x1d12006c00301ae 0x25bc029402b8a92 0xb54026808f0a0e 0x4cc14683170f96)) (q (w 0x244004800d0056 0xedc2df80b30106 0xe840018539075e 0x1064086810b082a) (w 0x1dc2ab4035800e 0xa2424684ad078a 0x4cc0424039850a 0xbc047407b851a)))) (q (q (q (w 0x176c0758003079a 0x3429c89550ada 0xedc145810b0106 0x43400480a7077a) (w 0xebc01580070122 0xcc4003400d8742 0x280c03b831c805f 0xd4006409b895a)) (q (w 0xedc14583f514fa 0xf5c017800300d6 0x13f415d89c6801b 0x105429483f5105a) (w 0x142c28483d7001a 0x20b2006c02f0006 0x1c29685d70136 0x1054006802f0006))) (q (q (w 0x15cc037406b805e 0x3940ec85e10e2a 0x287428280110002 0x5343138005003e) (w 0xc74173828d1586 0x6ec0dc807713f6 0x21c0918a49037a 0x1424286853901ce)) (q (w 0x1ac40083a10a0e 0x340a180030a16 0x1c01784190216 0x21c023807a8003) (w 0x2194032802d138e 0x401a8039138a 0x143400381430832 0xbc001850b0a12))))) (q (q (q (q (w 0x20b403583a1001a 0x142c006806b1002 0x12d42ee40018006 0xa444418a1508f2) (w 0x17f421b40058842 0x6ac026812f01f6 0x2a9407d4007835a 0x183431a85cf086e)) (q (w 0x362108b190c12 0x32008c5bf00e1 0x16fc030400d859e 0x594003401f8002) (w 0x1e1678421001a 0x1d92006c1210075 0x192017c5470b7e 0x4400680070b7e))) (q (q (w 0xc284850b0a0e 0xd619a801f0642 0x1c3434581c90039 0x112c5868547038e) (w 0x21c1a58849051a 0xb4167891f077e 0x34017845500ca 0x141c01a842b0022)) (q (w 0x7c28685090a16 0xe8400184ab089a 0xba00ec3350642 0xb3c51188490522) (w 0x194006842b0696 0x14342858507010e 0x184284891f0022 0xc841d080010006)))) (q (q (q (w 0xedc4924035866a 0x7425380350073 0x42598144803b 0xe448f84a50112) (w 0xcd400e8003090e 0x34441886c806b 0x19401a802f00ce 0x4401c891f0a16)) (q (w 0x7423c8487003e 0x7619a83a10006 0x151c2d3858b01f5 0xbc225812f0a72) (w 0xd2c424828d0522 0x142c03282cf10da 0x7c28480110856 0x400183ab076e))) (q (q (w 0xd0419a83210742 0x3429c801d0206 0x760018507124a 0x151c34580a90e19) (w 0x11c286802c806b 0xb3c2ec885d01de 0x341a58011003e 0x1941d5886d00ce)) (q (w 0xc14485090a16 0x17040774039876e 0x1434016804702da 0x112c09781470206) (w 0x1f840178035051a 0xd2c01c8a1513ae 0xb3c033800d0856 0x21b4008850b00ca)))))))) (q (q (q (q (q (q (q (w 0xedc1dc801f0a12 0xc29c82890756 0x17408940118742 0x18429c816d10ca) (w 0x1c4286802d0002 0x2a4200fc0030a12 0x51c096853503ea 0x197404c866e806b)) (q (w 0xb343fe826e8073 0x71c29c85470e1a 0x41c4d5403b805a 0xec443688650696) (w 0x1d401a80390076 0x7c08181b9036a 0x14e425684a902ba 0x142c03282cf0a1a))) (q (q (w 0x1424038800100c2 0x288a00fc01d0006 0xd6145891f0586 0xfd42468047003d) (w 0xb40088001006a 0xc28580650a1a 0xbc002886c803f 0x7c2c88285075a)) (q (w 0x142c038842b00ca 0x741d080030a12 0x4030800d0022 0x9ba00fc5bf0023) (w 0xbe34187050446 0x176c01787dd023d 0x3bc2f685e70f22 0xb3c12b81eb0a4e)))) (q (q (q (w 0x1d343af8717111e 0xc29c873104f2 0xb34383402f8002 0x36c097855d025a) (w 0x1c6434e81410bc2 0xa44002834b142a 0x28410a8702806b 0x177c13780e50446)) (q (w 0x10d430186010f22 0xd43a786810842 0xc12b85390522 0x21dc08f403583d6) (w 0x85409780a1086e 0x4ea01cc1eb025a 0x1bfc05482230392 0x1c441a584210072))) (q (q (w 0xd439787330cfa 0x1424f40358002 0xbc01a81cb0366 0x13d427d85350196) (w 0x12b4254844d02ba 0x7c01883f5091a 0x142428580870856 0x441d783c10a1a)) (q (w 0xe840008003001a 0x162002c067003a 0xc002850d0126 0x3ac2ec885d01de) (w 0x19c029834b0742 0xf5c1d7802b059e 0x29c048400d800a 0x241d7802b001a))))) (q (q (q (q (w 0x2c00283d70782 0x1cd2005c003000a 0x2da006c0010a92 0x3400580030a92) (w 0x42c20b4005800a 0xb4407d400b87f2 0xa3c2ed85cd01d6 0x842b6856f0526)) (q (w 0x4602885390176 0x37c2f783e701b9 0x3ec165895d0506 0x136200ec85d0b9a) (w 0x7e4d9839d018e 0xa4c14782d10239 0x173407d801f0056 0x15ac2b7828d10ba))) (q (q (w 0x94c0288a8710e2 0x2443358a8b0106 0xc29c81430212 0x1d6c36b83d70002) (w 0x105c20a83210a92 0x7200fc08f000a 0x15ac2b7837f0746 0x14407880ad0022)) (q (w 0x14e4048810f014e 0x1c9436b80030a3a 0x105c20a83210eb6 0x7c004808f000a) (w 0x1524335828f0526 0x3bc06880028023 0x16c4ef856b10ba 0x2c048808304a6)))) (q (q (q (w 0x152400185390022 0x7c004808f000a 0x29c00d89de8023 0x2c048808300b6) (w 0x6e00280030a72 0x19ac04880a70041 0xc842a480110036 0x240478005082a)) (q (w 0x95402c4009803e 0x43c43880f901c2 0xd9404580950122 0xe6c1a182fd0a0e) (w 0xc8400185390fde 0x1d1400f808f082e 0x2a2c2a4866b0012 0x4600284150002))) (q (q (w 0x4405080210121 0x1420a83210cd6 0x1042f840118a92 0xb8401f80b91442) (w 0x9407685090032 0xcdc19e84df149a 0xc005807d00f2 0x105c20a83d70002)) (q (w 0x141c4d9400b800a 0x2c5458011051a 0xc00f80090e8a 0x1420a85490002) (w 0x2da004c0030a16 0x8c2b5885d1286 0x14015809104a6 0x15241f883e107ae)))))) (q (q (q (q (q (w 0xfe404183ed011e 0xa2005c0030012 0xfb41f8800b001e 0xc1eb8009105a) (w 0x232004c0050002 0x2c0427e400b8a62 0x205402a40119332 0x216c27b800a8033)) (q (w 0x13840028867124a 0x192005c00309be 0x117c040401b8a16 0x1aa41af401d905a) (w 0x129413b401f89be 0x143438b402188be 0x84541885a8047 0xf400180050012))) (q (q (w 0x24944d440218042 0x108c09a8664804b 0x10d430085cf0daa 0xa629c84210522) (w 0x3ec167850900e1 0x2a1c015c56f0b9a 0x144001853900ca 0x1420a832110ca)) (q (w 0x19bc08486a30a16 0x2400c810d0a8e 0x1c2017c003000a 0x19428480d7002e) (w 0x14401783e107da 0x4342a3866f0d46 0x6443285390212 0xbe00180050012)))) (q (q (q (w 0x5c2a380d70d45 0xaec537810300ba 0x43c28489b300e2 0xfe44168065001e) (w 0x14e41f083ed07e2 0x2400c88650002 0x3e0178003000a 0xc84432802b04cd)) (q (w 0x1420a850d005a 0x19ba016c003001e 0xb400d402f8a8e 0x10541a0802f00a2) (w 0x140048865001e 0x42400a400f8006 0x2ec54380a7010a 0x194015801b8a72))) (q (q (w 0x64432832100c6 0x21b400180050012 0x250c00a402b801e 0x15ac42e802700e2) (w 0xfb41fc80650036 0x2194015841507c2 0xc00280090032 0x12b2007c00f10da)) (q (w 0xd040dc84150a5a 0x1740288103005e 0xc29c8865001e 0x27e2007c009000a) (w 0x137c06c803d0096 0x13ac07f828b024e 0x19a200ac33b066a 0x40c00a80510a12))))) (q (q (q (q (w 0x13420a83411612 0x113425380068037 0x137c06c84fd0cce 0x540288665124a) (w 0xc841a08b090206 0x10c00e84150036 0x2400280030a72 0xc285804d001e)) (q (w 0x5654184b0800f 0x2a00dca83158d 0x11844a885030472 0x14004800f00be) (w 0x10841a580728017 0x1434009808700fe 0x31c11a821d012e 0x6d408781030a06))) (q (q (w 0x3dc1f083f90376 0xcec40a885b002a 0x429c828708be 0x3c0218007000a) (w 0xb3c23480090006 0x2942c9804e8027 0x43c11a80570206 0x63c0c584fd0a02)) (q (w 0x14e42958259032a 0x1434007804300c6 0x241a084170006 0x172447b85d10ae6) (w 0x1420a832101f6 0x216a00ac007059e 0x1400a853509be 0xc004848f001e)))) (q (q (q (w 0x4e0018013105a 0x24247816b001d 0x17cc38340158006 0x2a1c38c82350ad6) (w 0x1a74286857d01ae 0x14241fd810f0d76 0x105414384df0682 0x4c00c801510b6)) (q (w 0x140018539091e 0x240078043000e 0x560f888668027 0x137c28485350366) (w 0x2bfc0d9401d90b6 0x105400e8487094a 0xa2a013c16b003b 0xfd401385311012))) (q (q (w 0x3a00ec01d07e2 0xc00280090042 0x232449984b68043 0xcc080844d0b92) (w 0xd2c16784210522 0x3840838266804f 0x9606c80248057 0xd141a580110089)) (q (w 0x9e401184e10056 0x10c00e82cf004a 0x2c00985050002 0x240078021000e) (w 0xad2008c003000a 0x384015808712a6 0x4401382cf047e 0x2c0098505003a))))))) (q (q (q (q (w 0x1c00480430a72 0x8e0018005001e 0x173420a832101f5 0x33400b856f07c2) (w 0xcec4d04017859e 0x9c0128415008a 0x4c00e80210022 0x2402180010016)) (q (w 0xc002800f000e 0x9e28686928023 0x4429a833b003d 0x9c1fc81cf082a) (w 0x94011801701ae 0x4c282801d0042 0x1400080030a72 0x12cc0058063000e))) (q (q (w 0x1e004800f0086 0x138420a80150091 0x244c9800e8023 0x2b1a009c003000a) (w 0x123c00c882d0822 0x3c0058013093e 0x1c00180050012 0x1a41ce401580c6)) (q (w 0x31c38a873d03b2 0x1d3c28680290afa 0x142422684a7021e 0xf433283fb0096) (w 0xc841a0833b09be 0x1d3400a841510b6 0x4c24f848f004a 0x10c00386b50032)))) (q (q (q (w 0x2400780630016 0x1e00280030a72 0x1bfc02b82050205 0x12c10e80370e62) (w 0x72c433871107f6 0xf423084a70a1a 0xcec00880190a72 0x142439984150682)) (q (w 0xc42d80d909be 0x40308043000a 0x137c4bb8007001a 0x4030841510b6) (w 0xc0028007001a 0x117c208801a8013 0x1400c8009105a 0x3400080610006))) (w 0x131806d000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h79 h95 h97 h111 h112 h114 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1106479 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1349,(R u63 Z2394 63),Z3791⟩,⟨Z406,(R u34 (R u1 Z1669 1) 34),Z2768,Z3930⟩,⟨(R Z747 u16 16),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4039⟩,⟨Z1070,Z2175,Z3525,Z1070⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1399 32),Z2499,Z3832⟩,⟨Z512,Z1789,(R (R Z2883 u24 24) u55 55),Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,(R (R Z3199 u30 30) u61 61),Z4064⟩,⟨Z1156,Z2223,Z3579,Z1156⟩⟩,⟨⟨Z244,Z1464,Z2636,Z3875⟩,⟨Z569,(R u98 Z1837 98),(R u125 Z2944 125),(R Z3979 u79 79)⟩,⟨Z951,(R u112 Z2057 112),(R u63 Z3266 63),Z4118⟩,⟨Z1235,(R u112 Z2268 112),Z3635,Z1235⟩⟩,⟨⟨Z330,(R u63 (R u32 Z1562 32) 63),Z2691,Z3906⟩,⟨Z634,(R Z1899 u97 97),Z3004,Z4014⟩,⟨(R u82 Z1011 82),(R Z2112 u97 97),Z3399,Z4154⟩,⟨Z1286,Z2329,Z3724,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1366 u59 59),(R u63 Z2401 63),Z3805⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z2782,Z3937⟩,⟨(R u112 Z816 112),(R Z1979 u55 55),(R u127 (R u125 Z3152 125) 127),Z4046⟩,⟨(R u82 Z1103 82),(R Z2191 u59 59),Z3540,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1412 32),(R (R Z2538 u97 97) u114 114),Z3839⟩,⟨Z522,(R Z1793 u97 97),(R (R Z2906 u119 119) u128 128),(R Z3963 u79 79)⟩,⟨(R u82 Z907 82),Z2041,(R u125 Z3209 125),Z4099⟩,⟨(R Z1176 u95 95),Z2243,Z3594,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1473 u61 61),(R (R Z2645 u119 119) u123 123),Z3880⟩,⟨Z598,Z1852,(R Z2962 u123 123),Z3994⟩,⟨Z963,Z2070,(R u63 (R u32 Z3273 32) 63),Z4122⟩,⟨Z1248,Z2277,Z3682,Z1248⟩⟩,⟨⟨Z345,(R u63 Z1571 63),Z2700,Z3913⟩,⟨Z653,Z1905,(R Z3017 u114 114),Z4018⟩,⟨Z1032,(R u34 Z2122 34),Z3460,Z4158⟩,⟨(R u82 Z1316 82),(R u112 Z2356 112),Z3738,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1388 u95 95),(R u112 Z2476 112),Z3810⟩,⟨(R u65 Z447 65),Z1763,Z2795,Z3943⟩,⟨(R u18 (R u1 Z833 1) 18),Z1985,(R u127 (R u125 Z3162 125) 127),Z4053⟩,⟨(R u82 Z1114 82),Z2198,Z3559,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1428,(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨Z541,Z1799,(R Z2911 u128 128),(R Z3969 u79 79)⟩,⟨Z922,(R u112 Z2046 112),Z3220,Z4108⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2256 112),Z3614,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z309,Z1532,Z2655,Z3884⟩,⟨Z616,Z1867,Z2969,Z4006⟩,⟨(R u18 Z972 18),Z2086,Z3327,Z4129⟩,⟨Z1262,(R Z2299 u61 61),Z3688,Z1262⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R u32 (R (R Z1628 u24 24) u30 30) 32),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨Z671,(R u34 Z1924 34),(R Z3094 u59 59),Z4028⟩,⟨Z1044,(R u98 Z2151 98),Z3465,Z4162⟩,⟨(R u82 Z1325 82),(R u112 Z2367 112),Z3756,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3827⟩,⟨Z460,Z1778,(R Z2805 u114 114),Z3951⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2006 u111 111),(R u127 (R u125 Z3166 125) 127),Z4060⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),Z3574,Z1129⟩⟩,⟨⟨(R u65 Z233 65),Z1440,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z554,(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨Z935,Z2053,(R u63 Z3236 63),Z4112⟩,⟨Z1218,(R u112 Z2262 112),Z3618,Z1218⟩⟩,⟨⟨Z317,Z1546,Z2680,(R Z3897 u79 79)⟩,⟨Z625,Z1882,Z2992,Z4010⟩,⟨(R u82 Z1007 82),Z2102,Z3335,Z4143⟩,⟨Z1273,(R u125 Z2308 125),Z3718,Z1273⟩⟩,⟨⟨Z388,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2753,Z3923⟩,⟨Z722,(R u98 Z1942 98),Z3113,Z4032⟩,⟨Z1059,Z2166,Z3495,Z4166⟩,⟨(R u82 Z1334 82),(R u112 Z2371 112),Z3784,(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1355,(R u63 Z2396 63),Z3792⟩,⟨(R u1 Z417 1),(R u34 (R Z1729 u2 2) 34),Z2776,Z3934⟩,⟨(R Z748 u16 16),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),Z4040⟩,⟨Z1074,Z2177,Z3536,Z1074⟩⟩,⟨⟨Z185,(R u32 Z1400 32),Z2511,Z3833⟩,⟨Z517,Z1790,(R (R Z2884 u24 24) u55 55),Z3959⟩,⟨(R u82 Z901 82),Z2021,(R (R Z3200 u30 30) u61 61),Z4081⟩,⟨Z1158,Z2227,Z3589,Z1158⟩⟩,⟨⟨Z276,(R (R Z1469 u30 30) u61 61),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨Z574,(R u98 Z1839 98),(R u125 Z2945 125),(R Z3980 u79 79)⟩,⟨Z952,Z2060,(R u63 (R u32 Z3268 32) 63),Z4119⟩,⟨Z1236,Z2269,Z3641,Z1236⟩⟩,⟨⟨Z332,(R u63 (R u32 Z1563 32) 63),(R Z2696 u114 114),Z3907⟩,⟨Z650,(R Z1900 u97 97),Z3007,Z4015⟩,⟨(R u82 Z1012 82),(R Z2114 u97 97),Z3439,Z4155⟩,⟨Z1288,Z2339,Z3733,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1369,(R u63 Z2402 63),Z3806⟩,⟨(R u65 Z441 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,Z3938⟩,⟨(R u112 Z818 112),(R Z1982 u55 55),(R u127 (R u125 Z3153 125) 127),Z4047⟩,⟨(R u82 Z1107 82),(R Z2193 u59 59),Z3542,(R u82 Z1107 82)⟩⟩,⟨⟨Z194,(R u32 Z1413 32),(R (R Z2539 u97 97) u114 114),Z3841⟩,⟨Z524,(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),(R Z3964 u79 79)⟩,⟨(R u82 Z910 82),(R u112 Z2042 112),(R u125 Z3210 125),Z4101⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2250 112),Z3595,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),(R u125 Z1480 125),(R (R Z2646 u119 119) u123 123),Z3881⟩,⟨Z603,Z1854,Z2965,Z3995⟩,⟨Z964,Z2076,Z3317,Z4123⟩,⟨Z1256,Z2280,Z3683,Z1256⟩⟩,⟨⟨(R Z347 u79 79),(R u63 Z1572 63),Z2710,Z3914⟩,⟨Z654,(R u34 Z1910 34),Z3071,Z4022⟩,⟨Z1037,(R u34 Z2126 34),Z3462,Z4159⟩,⟨(R u82 Z1319 82),(R u112 Z2357 112),Z3739,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),(R u112 Z2479 112),Z3814⟩,⟨(R u65 Z449 65),Z1764,(R Z2801 u114 114),Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z1991,(R u127 (R u125 Z3163 125) 127),Z4054⟩,⟨(R u82 Z1115 82),Z2200,Z3560,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1429,Z2594,Z3860⟩,⟨Z542,(R u34 Z1801 34),Z2912,(R Z3970 u79 79)⟩,⟨Z924,Z2047,Z3222,Z4109⟩,⟨Z1211,Z2257,Z3615,Z1211⟩⟩,⟨⟨Z310,Z1534,Z2656,Z3885⟩,⟨Z618,Z1874,Z2971,Z4007⟩,⟨(R u82 Z997 82),Z2091,Z3328,Z4130⟩,⟨Z1264,(R Z2300 u61 61),Z3697,Z1264⟩⟩,⟨⟨Z381,(R u32 (R (R Z1629 u16 16) u30 30) 32),(R (R Z2726 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1932 98),(R Z3096 u59 59),Z4029⟩,⟨Z1051,(R u98 Z2154 98),Z3467,Z4163⟩,⟨(R u82 Z1328 82),(R u112 Z2368 112),Z3763,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3828⟩,⟨Z488,Z1779,Z2859,Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2008 u111 111) u119 119),(R u125 Z3175 125),Z4061⟩,⟨(R (R Z1151 u24 24) u55 55),(R (R Z2219 u111 111) u123 123),Z3575,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1441 u96 96),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z558,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),(R Z3976 u79 79)⟩,⟨Z936,(R u112 Z2054 112),(R u63 Z3246 63),Z4113⟩,⟨Z1224,Z2265,Z3619,Z1224⟩⟩,⟨⟨Z318,(R Z1548 u96 96),Z2681,Z3900⟩,⟨Z628,Z1892,Z2994,Z4011⟩,⟨(R u82 Z1008 82),Z2103,Z3337,Z4145⟩,⟨Z1274,(R u125 Z2310 125),Z3719,Z1274⟩⟩,⟨⟨Z393,(R u34 (R u1 Z1663 1) 34),Z2755,Z3924⟩,⟨Z737,(R u98 Z1943 98),Z3117,Z4033⟩,⟨Z1063,Z2170,Z3496,Z4167⟩,⟨Z1341,Z2374,Z3786,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1363 u59 59),(R u63 Z2398 63),Z3801⟩,⟨(R u1 Z423 1),(R u98 Z1735 98),Z2779,Z3935⟩,⟨(R Z749 u16 16),Z1955,(R Z3123 u128 128),Z4044⟩,⟨(R u18 Z1082 18),Z2181,Z3538,(R u18 Z1082 18)⟩⟩,⟨⟨(R Z188 u66 66),(R u32 Z1401 32),Z2513,Z3835⟩,⟨Z518,Z1791,Z2897,Z3960⟩,⟨(R u82 Z903 82),(R u112 Z2039 112),(R (R Z3201 u30 30) u61 61),Z4095⟩,⟨Z1161,Z2232,Z3591,Z1161⟩⟩,⟨⟨Z281,(R (R Z1470 u30 30) u61 61),(R (R Z2642 u119 119) u123 123),Z3877⟩,⟨(R Z590 u16 16),(R u98 Z1841 98),(R u125 Z2955 125),Z3982⟩,⟨Z960,Z2064,(R u63 Z3269 63),Z4120⟩,⟨Z1242,Z2273,Z3670,Z1242⟩⟩,⟨⟨Z336,(R u63 Z1568 63),(R Z2697 u114 114),Z3908⟩,⟨Z651,(R Z1901 u97 97),(R Z3015 u114 114),Z4016⟩,⟨Z1023,(R Z2115 u97 97),Z3452,Z4156⟩,⟨(R u18 Z1297 18),Z2348,Z3735,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1375,(R u112 Z2472 112),Z3808⟩,⟨(R u65 Z443 65),Z1746,Z2793,Z3939⟩,⟨(R u112 Z821 112),(R Z1983 u55 55),(R u127 (R u125 Z3154 125) 127),Z4048⟩,⟨(R u82 Z1109 82),(R Z2195 u59 59),Z3543,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1423,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z529,(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128),(R Z3965 u79 79)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2043,(R u125 Z3211 125),Z4103⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2254 112),Z3596,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u125 Z1491 125),Z2647,Z3882⟩,⟨Z610,Z1860,Z2966,Z3996⟩,⟨Z966,Z2077,Z3318,Z4127⟩,⟨Z1259,Z2281,Z3684,Z1259⟩⟩,⟨⟨(R Z348 u79 79),(R u63 Z1573 63),(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R Z667 u79 79),(R u34 Z1912 34),(R Z3092 u59 59),Z4023⟩,⟨Z1038,(R u98 Z2145 98),Z3463,Z4160⟩,⟨(R u82 Z1322 82),(R u112 Z2358 112),Z3741,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1390 u95 95) u123 123),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3823⟩,⟨(R u65 Z450 65),Z1765,(R Z2802 u114 114),Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,(R u127 (R u125 Z3164 125) 127),Z4055⟩,⟨(R u82 Z1120 82),Z2205,Z3561,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1430,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z546,(R u34 Z1802 34),Z2922,(R Z3971 u79 79)⟩,⟨Z926,(R u112 Z2051 112),(R Z3229 u128 128),Z4110⟩,⟨Z1212,Z2259,Z3616,Z1212⟩⟩,⟨⟨Z314,Z1536,Z2678,Z3886⟩,⟨Z621,Z1880,Z2977,Z4008⟩,⟨(R u82 Z998 82),Z2093,Z3331,Z4131⟩,⟨Z1265,(R Z2302 u61 61),Z3703,Z1265⟩⟩,⟨⟨Z383,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),(R u125 Z2743 125),Z3921⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1936 98),Z3111,Z4030⟩,⟨Z1053,(R u98 Z2157 98),Z3488,Z4164⟩,⟨(R u82 Z1329 82),(R u112 Z2369 112),Z3773,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1394,(R (R u112 Z2487 112) u128 128),Z3829⟩,⟨(R Z509 u66 66),Z1780,(R Z2880 u55 55),Z3956⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2009 u111 111) u119 119),Z3177,Z4062⟩,⟨(R (R Z1153 u24 24) u55 55),(R (R Z2221 u111 111) u123 123),Z3577,(R (R Z1153 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1446 u96 96),Z2623,Z3873⟩,⟨(R Z559 u79 79),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),(R Z3977 u79 79)⟩,⟨Z948,(R u112 Z2055 112),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4114⟩,⟨Z1227,(R u112 Z2266 112),Z3620,Z1227⟩⟩,⟨⟨Z320,(R u63 (R u32 Z1557 32) 63),Z2682,Z3901⟩,⟨Z630,Z1893,Z2995,Z4012⟩,⟨(R u82 Z1009 82),Z2106,Z3339,Z4147⟩,⟨Z1277,(R u125 Z2319 125),Z3721,Z1277⟩⟩,⟨⟨Z394,(R u34 (R u1 Z1666 1) 34),Z2762,Z3928⟩,⟨Z739,(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),Z4034⟩,⟨Z1064,Z2171,Z3521,Z1064⟩,⟨Z1343,Z2375,Z3787,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1364 u59 59),(R u63 Z2399 63),Z3803⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),Z2781,Z3936⟩,⟨Z750,Z1958,(R u127 (R u125 Z3151 125) 127),Z4045⟩,⟨(R u18 Z1083 18),Z2183,Z3539,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1404,(R (R Z2537 u97 97) u114 114),Z3837⟩,⟨Z519,Z1792,Z2904,(R Z3962 u79 79)⟩,⟨(R u82 Z906 82),Z2040,(R u125 Z3208 125),Z4097⟩,⟨Z1167,Z2233,Z3593,Z1167⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1471 u30 30) u61 61),(R Z2644 u123 123),Z3879⟩,⟨Z597,Z1850,(R u125 Z2957 125),Z3986⟩,⟨Z961,Z2065,(R u63 (R u32 Z3271 32) 63),Z4121⟩,⟨Z1247,Z2276,Z3680,Z1247⟩⟩,⟨⟨Z342,(R u63 Z1569 63),(R Z2699 u114 114),Z3912⟩,⟨Z652,(R Z1903 u97 97),(R Z3016 u114 114),Z4017⟩,⟨Z1025,Z2117,Z3458,Z4157⟩,⟨(R u18 Z1308 18),(R Z2355 u48 48),Z3737,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1381,(R u112 Z2474 112),Z3809⟩,⟨(R u65 Z446 65),Z1751,Z2794,(R Z3940 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1984 u55 55),(R u127 (R u125 Z3161 125) 127),Z4049⟩,⟨(R u82 Z1113 82),(R Z2196 u59 59),Z3553,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1424,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z531,(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨Z917,(R u112 Z2045 112),(R u125 Z3213 125),Z4104⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 Z2255 112),Z3613,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R Z1494 u95 95),Z2652,Z3883⟩,⟨Z615,Z1866,Z2968,Z3998⟩,⟨Z967,Z2080,Z3325,Z4128⟩,⟨Z1260,(R Z2297 u61 61),Z3686,Z1260⟩⟩,⟨⟨Z360,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨(R Z668 u79 79),(R u34 Z1922 34),(R Z3093 u59 59),Z4024⟩,⟨Z1043,(R u98 Z2148 98),Z3464,Z4161⟩,⟨(R u82 Z1323 82),(R u112 Z2359 112),Z3745,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1391 u123 123),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3826⟩,⟨(R u65 Z452 65),Z1777,(R Z2804 u114 114),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3165 125) 127),Z4059⟩,⟨Z1126,Z2211,Z3572,Z1126⟩⟩,⟨⟨(R u65 Z232 65),Z1436,(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨Z548,(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),(R Z3973 u79 79)⟩,⟨Z934,(R u112 Z2052 112),(R u63 Z3235 63),Z4111⟩,⟨Z1215,(R u112 Z2261 112),Z3617,Z1215⟩⟩,⟨⟨Z315,Z1545,Z2679,Z3896⟩,⟨Z622,Z1881,Z2978,Z4009⟩,⟨(R u82 Z1000 82),Z2094,Z3333,Z4132⟩,⟨Z1271,Z2307,Z3716,Z1271⟩⟩,⟨⟨Z387,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R Z2749 u119 119),Z3922⟩,⟨Z699,(R u98 Z1937 98),Z3112,Z4031⟩,⟨Z1057,(R u98 Z2160 98),Z3493,Z4165⟩,⟨(R u82 Z1332 82),(R u112 Z2370 112),Z3774,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u32 Z1395 32),Z2488,Z3830⟩,⟨(R Z510 u66 66),Z1781,(R (R Z2881 u24 24) u55 55),Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2010 u111 111) u119 119),(R Z3198 u61 61),Z4063⟩,⟨(R (R Z1154 u24 24) u55 55),(R (R Z2222 u111 111) u123 123),Z3578,(R (R Z1154 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1447,Z2630,Z3874⟩,⟨(R Z560 u79 79),(R u98 Z1836 98),(R u125 Z2943 125),(R Z3978 u79 79)⟩,⟨Z949,Z2056,(R u63 Z3265 63),Z4116⟩,⟨(R Z1229 u96 96),(R u112 Z2267 112),Z3632,(R Z1229 u96 96)⟩⟩,⟨⟨Z329,(R u63 (R u32 Z1560 32) 63),Z2690,Z3902⟩,⟨Z631,Z1894,Z3003,Z4013⟩,⟨(R u82 Z1010 82),(R Z2111 u97 97),Z3341,Z4153⟩,⟨Z1282,(R Z2324 u111 111),Z3722,Z1282⟩⟩,⟨⟨Z402,(R u34 (R u1 Z1668 1) 34),Z2767,Z3929⟩,⟨(R Z745 u16 16),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4038⟩,⟨Z1065,Z2172,Z3524,Z1065⟩,⟨Z1344,Z2380,Z3789,Z1344⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
