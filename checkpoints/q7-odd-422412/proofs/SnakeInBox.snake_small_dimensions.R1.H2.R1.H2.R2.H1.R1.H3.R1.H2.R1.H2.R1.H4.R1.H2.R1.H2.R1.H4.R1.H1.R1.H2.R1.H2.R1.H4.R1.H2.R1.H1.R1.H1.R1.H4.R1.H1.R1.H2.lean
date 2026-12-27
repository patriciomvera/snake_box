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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 117659421818926) (lf 548871) (lf 548871)) (lf 129204361715851) (lf 8855378520966094717072) (lf 1794235)) (node (node (lf 96216999387275) (lf 138553095848026) (lf 96216999387275) (lf 96216999387275)) (lf 11363716797751741530132) (lf 12765570287955625000986) (lf 3457327)) (node (lf 118209782145171) (lf 139100905971869) (lf 127008761233574) (lf 3309923)) (node (lf 811043) (lf 50033081278475) (lf 132507057856721) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 120410953375891) (lf 210015311609918)) (node (node (lf 1225023080250834952) (lf 133057014022256) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 11437260579666835947542) (lf 68725718605853) (lf 3473723)) (node (lf 101715631349911) (lf 175930450886712) (lf 132506789404841) (lf 3309933)) (node (lf 56628003282983) (lf 7315628109) (lf 16309313715) (lf 128653061865496))) (node (node (node (lf 1138699) (lf 13825065027) (lf 1138699) (lf 1138699)) (lf 96218677297294) (lf 16443416725) (lf 3482023)) (node (lf 10403111059) (lf 8120639543) (lf 6376054863) (lf 3211591)) (node (lf 12550627467) (lf 47834057990151) (lf 1630361895557480490) (lf 3309941)) (node (lf 8486285992611741450374) (lf 12322848423588720623630) (lf 136905641320661) (lf 131951865233436))) (node (node (node (lf 15944059559947) (lf 136353267253326) (lf 15944059559947) (lf 15944059559947)) (lf 63225610002451) (lf 12617996333166656798742) (lf 3522845)) (node (lf 954862087519273109) (lf 1116994424628641944) (lf 827491) (lf 3359063)) (node (lf 10805764239) (lf 1646665) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 15637749897) (lf 44535523123217) (lf 13872528070709319761976) (lf 14631067738)))) (node (node (node (node (lf 1138823) (lf 128654538260526) (lf 1138823) (lf 1138823)) (lf 8633913991695749628042) (lf 63228026216531) (lf 14020102025498824900700)) (node (node (lf 11745222795) (lf 16241279077) (lf 11745222795) (lf 11745222795)) (lf 16443154611) (lf 14832853203) (lf 3277107)) (node (lf 118209782145159) (lf 1135011022429847708) (lf 62129454243881) (lf 3424615)) (node (lf 1859747) (lf 120410416455883) (lf 132506990739632) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 1360121175480811558) (lf 1089990970819895442) (lf 8658034801)) (node (node (lf 7674566190327676371080) (lf 138554706460786) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101717107957911) (lf 14832853197) (lf 3375425)) (node (lf 1269787) (lf 680003) (lf 136905372803241) (lf 3441009)) (node (lf 56628540203047) (lf 15906480331) (lf 68727597867123) (lf 138548666662936))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 48934106587207) (lf 3326221)) (node (lf 14161240211) (lf 66524279119897) (lf 1802400) (lf 3342667)) (node (lf 1286173) (lf 127007486189767) (lf 15772442795) (lf 3408249)) (node (lf 7046766631) (lf 114912858300559) (lf 139104933028053) (lf 11677319203))) (node (node (node (lf 95117487743115) (lf 126458199326806) (lf 95117487743115) (lf 95117487743115)) (lf 102816619602099) (lf 14430126230) (lf 3326245)) (node (lf 30238247673863) (lf 1414164371814629418) (lf 1892455) (lf 3490135)) (node (lf 10738647182) (lf 7047028745) (lf 139104396091565) (lf 3506559)) (node (lf 58827831877675) (lf 12396716465226540220488) (lf 16712106168) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 138550143057966) (lf 1335435) (lf 1335435)) (lf 1351139264859291660) (lf 102158438002440724053245970) (lf 16980549853)) (node (node (lf 13892706439) (lf 131956831289446) (lf 13892706439) (lf 13892706439)) (lf 12685058197) (lf 14698569883) (lf 3408183)) (node (lf 48929945346057) (lf 516143) (lf 66528037642313) (lf 3211625)) (node (lf 1482915) (lf 129207314800843) (lf 1990771) (lf 95667712540696))) (node (node (node (lf 7305658333200028598407) (lf 119859250413626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 7852433491) (lf 3187075)) (node (lf 1812127763) (lf 101167352135846) (lf 16980353229) (lf 3506497)) (node (lf 50029725442059) (lf 11953940565911115726914) (lf 1117024664621220008) (lf 3539313)) (node (lf 100617059377319) (lf 15906611405) (lf 68727329415221) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 16912449603) (lf 10403045515) (lf 10403045515)) (lf 1080961229026295952) (lf 48934106488855) (lf 3424537)) (node (lf 15944596496403) (lf 66524279021593) (lf 63229100089443) (lf 3457359)) (node (lf 1279072873654419468) (lf 118211393151111) (lf 68727060930667) (lf 3219847)) (node (lf 11879653543) (lf 936862535504150670) (lf 1135041812513849524) (lf 12482723875))) (node (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 48934106505241) (lf 3424553)) (node (lf 10268893331) (lf 12685107355) (lf 1612345298024710182) (lf 3440987)) (node (lf 1319065) (lf 15638077641) (lf 1135037413930401964) (lf 10939924496)) (node (lf 58827831861259) (lf 132505178595529) (lf 2072811) (lf 16241680498)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 118211795902611) (lf 1139544861982818492)) (node (node (lf 44531361898509) (lf 131957099724906) (lf 44531361898509) (lf 44531361898509)) (lf 31339772796967) (lf 68725718605909) (lf 3522871)) (node (lf 10330573028832560988180) (lf 21475344440) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 98967590600866) (lf 981897982156300426) (lf 1666395641519685682) (lf 113259898847256))) (node (node (node (lf 756688309946753158) (lf 131953878499386) (lf 756688309946753158) (lf 756688309946753158)) (lf 792729753094504590) (lf 14832804051) (lf 3326211)) (node (lf 5570453523) (lf 1515577) (lf 139103053652125) (lf 3195205)) (node (lf 10537361547) (lf 14228750536) (lf 59930564976683) (lf 3473779)) (node (lf 127005875364007) (lf 52232238784587) (lf 68727329169461) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 52232641372183) (lf 3326235)) (node (lf 810733705035423890) (lf 136901614297257) (lf 133606435250403) (lf 3162451)) (node (lf 8117414157133615939732) (lf 963883583378350214) (lf 68726792478765) (lf 3441021)) (node (lf 11879653513) (lf 1712209) (lf 66528306077753) (lf 13825761358))) (node (node (node (lf 43431850270727) (lf 128657491050586) (lf 43431850270727) (lf 43431850270727)) (lf 8929061900174174208146) (lf 1794139) (lf 3391789)) (node (lf 14429659287) (lf 12550758555) (lf 127558852821190) (lf 3318163)) (node (lf 1335331) (lf 1663051) (lf 13577380161132188991568) (lf 9664225296)) (node (lf 129204361732267) (lf 16174948557) (lf 1990875) (lf 100067235512366))))) (node (node (node (node (node (lf 548875) (lf 119858445107246) (lf 548875) (lf 548875)) (lf 129205167022219) (lf 1728595) (lf 1135040162709586106)) (node (node (lf 9731956871) (lf 15435874405) (lf 9731956871) (lf 9731956871)) (lf 12416622771) (lf 12765570287955624935450) (lf 3506479)) (node (lf 12282159239) (lf 139100905906333) (lf 1908841) (lf 3342691)) (node (lf 1368227) (lf 58829979607051) (lf 132507057856689) (lf 128652524994576))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 133605092909203) (lf 8658067577)) (node (node (lf 114908697059465) (lf 136355548954736) (lf 114908697059465) (lf 114908697059465)) (lf 11437260579666835849238) (lf 68725718556701) (lf 3506491)) (node (lf 720660063086346376) (lf 21475885112) (lf 136904835915977) (lf 3285391)) (node (lf 30239321546759) (lf 7315496973) (lf 16309182643) (lf 131951596797976))) (node (node (node (lf 2885787659) (lf 14362001475) (lf 2885787659) (lf 2885787659)) (lf 132503030849709) (lf 1098999269653364884) (lf 3514795)) (node (lf 12013723795) (lf 66524279136281) (lf 1576312102422495310) (lf 3342663)) (node (lf 14698111115) (lf 56630151012359) (lf 15906726115) (lf 3342709)) (node (lf 8486322021408760414342) (lf 12322848423588720590862) (lf 136905641320629) (lf 133051376877596))) (node (node (node (lf 24740957921293) (lf 138552290541646) (lf 24740957921293) (lf 24740957921293)) (lf 63225878437907) (lf 12617996332616565440534) (lf 3178789)) (node (lf 1237015) (lf 1116994424494424216) (lf 860261) (lf 3408215)) (node (lf 10403111055) (lf 5436416071) (lf 139104396091627) (lf 3408255)) (node (lf 1400875) (lf 62127843434513) (lf 136905641238713) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 50033618214931) (lf 1711438235534524524)) (node (node (lf 13892706443) (lf 16643981413) (lf 13892706443) (lf 13892706443)) (lf 12685090997) (lf 121510733439131) (lf 3326259)) (node (lf 7896026202252887867526) (lf 1135011022027194524) (lf 66527500755017) (lf 3457383)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 132506990543024) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 12482797626) (lf 11208417415) (lf 11208417415)) (lf 1360121175480811534) (lf 1089990970954113170) (lf 1056889)) (node (node (lf 7674638247921714299016) (lf 138555109113976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107859607) (lf 16980353243) (lf 3408193)) (node (lf 32437539397651) (lf 811075) (lf 136904835670185) (lf 3457393)) (node (lf 56628003266567) (lf 14832771277) (lf 66528306159701) (lf 10940022812))) (node (node (node (lf 9597722763) (lf 15704342595) (lf 9597722763) (lf 9597722763)) (lf 132503030800529) (lf 48934106587159) (lf 3457297)) (node (lf 14161436819) (lf 3825541145) (lf 14765654176) (lf 3359055)) (node (lf 51129237020685) (lf 127008023060679) (lf 15772246187) (lf 3424633)) (node (lf 7046897705) (lf 114912858267791) (lf 139104933028021) (lf 11678277678))) (node (node (node (lf 918820095555379338) (lf 128657222615126) (lf 918820095555379338) (lf 918820095555379338)) (lf 100617462112403) (lf 14430027926) (lf 3211559)) (node (lf 47830433718279) (lf 1414164371814629402) (lf 1612345848116297798) (lf 3539287)) (node (lf 10335993998) (lf 14027399367) (lf 132507057627309) (lf 3539327)) (node (lf 32438747488267) (lf 14027448525) (lf 16712007864) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 102158438020455122562727954) (lf 16980484317)) (node (node (lf 113811198697607) (lf 133056342933606) (lf 113811198697607) (lf 113811198697607)) (lf 16443220149) (lf 14698504347) (lf 3424567)) (node (lf 48929945329673) (lf 4228341815) (lf 66528037642281) (lf 3309929)) (node (lf 1417385) (lf 120410416439435) (lf 64329148424243) (lf 100065759117336))) (node (node (node (lf 13745036271623) (lf 12483076154) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510351) (lf 7852499029) (lf 3227907)) (node (lf 3422740499) (lf 101167352135830) (lf 14832738461) (lf 3522881)) (node (lf 50031738724379) (lf 1679561) (lf 1925227) (lf 3359091)) (node (lf 127005338443943) (lf 14832738445) (lf 64329148440629) (lf 10469531676))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 1080961228892078224) (lf 52232641470535) (lf 3490073)) (node (lf 29139004497941) (lf 101717107974297) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 121506840682651) (lf 127007486173319) (lf 62129722712141) (lf 3375485)) (node (lf 12416524455) (lf 114363102478478) (lf 1135043461982617780) (lf 12483584058))) (node (node (node (lf 25839664226315) (lf 138552827412566) (lf 25839664226315) (lf 25839664226315)) (lf 133603213631667) (lf 66526426882073) (lf 3162411)) (node (lf 100615582834835) (lf 102816351084699) (lf 128108608643271) (lf 3473755)) (node (lf 1319057) (lf 14027399305) (lf 1135039063399170220) (lf 95667175669776)) (node (lf 90067113590792198824411146) (lf 16174948559) (lf 2072795) (lf 16644333688)))) (node (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 133605361361107) (lf 1056863)) (node (node (lf 44531361882121) (lf 133056611369066) (lf 44531361882121) (lf 44531361882121)) (lf 31339772698647) (lf 51133398294557) (lf 3359035)) (node (lf 10330573028832560988168) (lf 175930450886712) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 1368103) (lf 1053955576194228362) (lf 1666395090623021106) (lf 117657945423896))) (node (node (node (lf 900812294115631238) (lf 133053390143546) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 16443416787) (lf 3350935)) (node (lf 10134659219) (lf 3825655861) (lf 9298154428528259072156) (lf 3227973)) (node (lf 12550643867) (lf 1630279) (lf 1630362445917470794) (lf 3506547)) (node (lf 127005338427527) (lf 52232104501263) (lf 112434528969722038816768052) (lf 10469810204))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 12617996333166656897094) (lf 3375389)) (node (lf 954848893111279762) (lf 136901614297241) (lf 128658297348258) (lf 3277139)) (node (lf 8117414157133615939724) (lf 1035941177416278150) (lf 68727060930637) (lf 3473789)) (node (lf 15637815465) (lf 62127843434573) (lf 13872528070710125199448) (lf 14362001443))) (node (node (node (lf 43433863553039) (lf 131956025983066) (lf 43433863553039) (lf 43433863553039)) (lf 1482805) (lf 52233044189267) (lf 3359023)) (node (lf 118209782161559) (lf 846779546229620890) (lf 127558852821158) (lf 3342687)) (node (lf 319523) (lf 50033081294923) (lf 1657395039200706664) (lf 113259361976336)) (node (lf 102815948431499) (lf 16174948553) (lf 1990843) (lf 102266258800686))))) (node (node (node (node (node (lf 548883) (lf 11677769774) (lf 548883) (lf 548883)) (lf 6862972516324592599178) (lf 50033618231379) (lf 2072701)) (node (node (lf 11745239183) (lf 15704342629) (lf 11745239183) (lf 11745239183)) (lf 12685058227) (lf 12765561280206010400794) (lf 3522863)) (node (lf 14429642887) (lf 851282596235411612) (lf 66528037642343) (lf 3359079)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 132506789224625) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 133053121708086) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488486540) (lf 1089990970954121427) (lf 8658067569)) (node (node (lf 97317584773263) (lf 138554572243056) (lf 97317584773263) (lf 97317584773263)) (lf 11437260579116744491030) (lf 68725718491165) (lf 3522875)) (node (lf 828750302635278484) (lf 581699) (lf 136904835915945) (lf 3375473)) (node (lf 56628540153895) (lf 14027432139) (lf 1099011914909499570) (lf 133051108442136))) (node (node (node (lf 1812062219) (lf 14630469699) (lf 1812062219) (lf 1812062219)) (lf 132503030849705) (lf 1761367) (lf 3547567)) (node (lf 14161207443) (lf 3825639449) (lf 14832771233) (lf 3244363)) (node (lf 14698373275) (lf 98530627489893313900199942) (lf 15906726091) (lf 3252619)) (node (lf 1384489) (lf 12322848423038629232654) (lf 139104664576213) (lf 136349911810076))) (node (node (node (lf 42333143965709) (lf 119861129461846) (lf 42333143965709) (lf 42333143965709)) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3227941)) (node (lf 30238247673875) (lf 1531963) (lf 893029) (lf 3424599)) (node (lf 10738679958) (lf 5973286983) (lf 132507057873069) (lf 3441023)) (node (lf 32438747504683) (lf 62127843418129) (lf 16712106216) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 63228026183699) (lf 1711438235534524508)) (node (node (lf 113811198697611) (lf 16912449637) (lf 113811198697611) (lf 113811198697611)) (lf 12416622741) (lf 14832853195) (lf 3391797)) (node (lf 1253401) (lf 516155) (lf 66527500754985) (lf 3506535)) (node (lf 1384611) (lf 113813212455051) (lf 132506722107568) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 113262180548666) (lf 13355901063) (lf 13355901063)) (lf 1360121175480778766) (lf 1744981) (lf 1056881)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 16980353237) (lf 3440961)) (node (lf 50029725442067) (lf 598083) (lf 1080992019110232232) (lf 3482023)) (node (lf 56628540137479) (lf 15906513101) (lf 66528306159669) (lf 95667980976156))) (node (node (node (lf 10403029131) (lf 16107044931) (lf 10403029131) (lf 10403029131)) (lf 797232803100295312) (lf 52232775721031) (lf 3522833)) (node (lf 7748434236364146507923) (lf 8120639529) (lf 1704096) (lf 3408207)) (node (lf 1279072873654468628) (lf 118210990497927) (lf 1062978719843958954) (lf 3449251)) (node (lf 7046766601) (lf 113813078204559) (lf 136905641074869) (lf 12214255651))) (node (node (node (lf 918828891648401546) (lf 131955757547606) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945179827) (lf 118211594469526) (lf 3260711)) (node (lf 47832447000599) (lf 1414164371814563866) (lf 1612345848116297766) (lf 3359067)) (node (lf 10805813401) (lf 15638012103) (lf 1135039063399416012) (lf 83572547584016)) (node (lf 58827831894059) (lf 132505178595533) (lf 136905574121656) (lf 16107462768)))) (node (node (node (node (lf 89070240874630) (lf 12214362166) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 120410953392339) (lf 139104664527069)) (node (node (lf 13892968591) (lf 136354877866086) (lf 13892968591) (lf 13892968591)) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3473719)) (node (lf 48932092846089) (lf 4228341807) (lf 62129453998121) (lf 3342697)) (node (lf 1482921) (lf 129206509461643) (lf 1666395641519816786) (lf 102264782405656))) (node (node (node (lf 22541666230281) (lf 126456320278586) (lf 22541666230281) (lf 22541666230281)) (lf 97318524477583) (lf 7852433429) (lf 3260675)) (node (lf 5570224147) (lf 101167352037526) (lf 16980353181) (lf 3547567)) (node (lf 10404224881745549475850) (lf 1745097) (lf 59930565173323) (lf 3391859)) (node (lf 127005875314855) (lf 15906480269) (lf 68727597867093) (lf 113260167282716))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 52232641470487) (lf 3522841)) (node (lf 46731190542357) (lf 136901614297269) (lf 106994141352965631956762658) (lf 3539279)) (node (lf 121506572230805) (lf 127008023044231) (lf 62129722712109) (lf 3391869)) (node (lf 15637749927) (lf 114363102445710) (lf 2039929) (lf 1335363))) (node (node (node (lf 43431850270731) (lf 14630559834) (lf 43431850270731) (lf 43431850270731)) (lf 133602945163411) (lf 66526426865689) (lf 3244331)) (node (lf 10268893319) (lf 12550824107) (lf 128108608413863) (lf 3490139)) (node (lf 10805813401) (lf 15638012041) (lf 1974385) (lf 100065222246416)) (node (lf 102816082665643) (lf 14027448465) (lf 2072763) (lf 16912449571)))) (node (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 120410819158163) (lf 1056831)) (node (node (lf 1225023080250851340) (lf 136355146301546) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 93694038668630720082395158) (lf 68725718605901) (lf 3391803)) (node (lf 10330573028832560971784) (lf 175930450886712) (lf 136905372803303) (lf 3506539)) (node (lf 30239724216359) (lf 1053962173263995018) (lf 16443662547) (lf 119856968712216))) (node (node (node (lf 900812294652502150) (lf 136351925076026) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688270) (lf 16443482325) (lf 3416479)) (node (lf 10403094675) (lf 3825655849) (lf 6376087639) (lf 3293509)) (node (lf 12550627475) (lf 47834058006599) (lf 1630362445917470762) (lf 3539315)) (node (lf 127005875298439) (lf 12322848423588720623686) (lf 112434676557187076642734132) (lf 126454307012636))) (node (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284424723) (lf 12617996333166656897046) (lf 3391773)) (node (lf 954862087250813074) (lf 833265998702641304) (lf 133056343859362) (lf 3342675)) (node (lf 10805797015) (lf 1035945575462789254) (lf 68727060930605) (lf 3539325)) (node (lf 12416524425) (lf 44535523155985) (lf 13872528070710125199416) (lf 14362632278))) (node (node (node (lf 43433863536647) (lf 133055537627226) (lf 43433863536647) (lf 43433863536647)) (lf 7852171315) (lf 52232909905947) (lf 3408175)) (node (lf 12282159251) (lf 103916399665309) (lf 1044962122311188646) (lf 3514795)) (node (lf 352291) (lf 58829174317131) (lf 1657395039200706640) (lf 117657408552976)) (node (lf 102816082649227) (lf 14027399313) (lf 1925339) (lf 11677491246))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126455514972206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913990596238000266) (lf 63228026200147) (lf 68727329366109)) (node (node (lf 13892722831) (lf 16107044965) (lf 13892722831) (lf 13892722831)) (lf 12148170901) (lf 12765570287405265141786) (lf 3195187)) (node (lf 14429905047) (lf 1135011022429913244) (lf 62129454243913) (lf 3408231)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 132506990739664) (lf 133050571571216))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 1089988771796639890) (lf 1056893)) (node (node (lf 114910844690577) (lf 136355683172466) (lf 114910844690577) (lf 114910844690577)) (lf 101717107957927) (lf 14832853205) (lf 3350935)) (node (lf 828750302635278472) (lf 614467) (lf 136905372803273) (lf 3408241)) (node (lf 30239724199943) (lf 14832738507) (lf 2007157) (lf 136349643374616))) (node (node (node (lf 2885804043) (lf 827459) (lf 2885804043) (lf 2885804043)) (lf 132503030849681) (lf 52232775721043) (lf 3383707)) (node (lf 12013756563) (lf 8120639541) (lf 1802448) (lf 3260747)) (node (lf 8043618171440365453450) (lf 118211393167559) (lf 15772442827) (lf 3375481)) (node (lf 3825541159) (lf 114912858300615) (lf 134706483601589) (lf 138548935098396))) (node (node (node (lf 9887797121270329483274) (lf 14362124374) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 92487031301390908245950482) (lf 14430126278) (lf 3309861)) (node (lf 47830433718291) (lf 32439015923739) (lf 958565) (lf 3473751)) (node (lf 10738679950) (lf 7047094345) (lf 139104396091597) (lf 3473791)) (node (lf 58827026571307) (lf 62127843385361) (lf 136905574121656) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 7315234829) (lf 102157552558725185994768402) (lf 1711438235534458972)) (node (node (lf 11745222791) (lf 128658296356966) (lf 11745222791) (lf 11745222791)) (lf 16443187381) (lf 121510733373595) (lf 3359031)) (node (lf 48929945346069) (lf 516151) (lf 57731273269289) (lf 3539303)) (node (lf 1417379) (lf 120410282221707) (lf 1085497268139327664) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 117660227125306) (lf 13356032135) (lf 13356032135)) (lf 11142112669538808283150) (lf 6241820755) (lf 3162371)) (node (lf 1204243) (lf 828762948696850582) (lf 14832803997) (lf 3473729)) (node (lf 32437539397643) (lf 630857) (lf 1117020816129196200) (lf 3506545)) (node (lf 88858040197222780681601030) (lf 14027432077) (lf 68727329415253) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 16643981379) (lf 13624254603) (lf 13624254603)) (lf 1080961229026328720) (lf 52232775720983) (lf 3227925)) (node (lf 1220629) (lf 8120639513) (lf 1859683) (lf 3440975)) (node (lf 1279072873654468620) (lf 127008023109831) (lf 1941613) (lf 3187075)) (node (lf 10920940896786378440712) (lf 114363102478534) (lf 1117027414004367540) (lf 12215148598))) (node (node (node (lf 918828892453732493) (lf 133055269191766) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816485367955) (lf 48934106603545) (lf 3326247)) (node (lf 47832446984199) (lf 12685107379) (lf 1612345848116068390) (lf 3391835)) (node (lf 1319069) (lf 13490512009) (lf 1080994218401956012) (lf 85771570872336)) (node (lf 58827026554891) (lf 14027448521) (lf 2072819) (lf 16241279011)))) (node (node (node (node (lf 1105927) (lf 113261912113206) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 133605092925651) (lf 139104664395965)) (node (node (lf 7600842263877932630150) (lf 138553901154406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1499191) (lf 1810525) (lf 3506487)) (node (lf 10330428896601853558792) (lf 4228309039) (lf 108807456308923179341512744) (lf 3359083)) (node (lf 1482925) (lf 1053962173398221003) (lf 1666395641519816754) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 128655343566906) (lf 40133852274697) (lf 40133852274697)) (lf 96218744414351) (lf 102762974726248130400632852) (lf 3293443)) (node (lf 3422773267) (lf 100617260679318) (lf 139103053717661) (lf 3178821)) (node (lf 10537361555) (lf 1745101) (lf 59930565173291) (lf 3424627)) (node (lf 100617059360903) (lf 1695823) (lf 68727597867061) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 13825253454) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 47834326425623) (lf 3244315)) (node (lf 10182981059645284720658) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3211601)) (node (lf 8117288054694580748428) (lf 1035945575865450695) (lf 68726792478797) (lf 3416479)) (node (lf 12416589993) (lf 113813011087502) (lf 66528306077785) (lf 13825064995))) (node (node (node (lf 25839664226311) (lf 126458467762266) (lf 25839664226311) (lf 25839664226311)) (lf 6863008549520194945170) (lf 66526426767385) (lf 3309867)) (node (lf 12282175639) (lf 12550824091) (lf 127008828350631) (lf 3539291)) (node (lf 10805813393) (lf 1044949476249747592) (lf 62129722695761) (lf 102264245534736)) (node (lf 96218878664843) (lf 132505178595473) (lf 1990891) (lf 16912769148)))) (node (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 133605361377491) (lf 778303)) (node (node (lf 1225023080250851336) (lf 138554169589866) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 11437260579666835947558) (lf 51133398229021) (lf 3440955)) (node (lf 88520954929301) (lf 21475885118) (lf 132506789404873) (lf 3539307)) (node (lf 25841275035655) (lf 6241755211) (lf 16309313747) (lf 126454038577176))) (node (node (node (lf 900812294652559497) (lf 138550948364346) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768655502) (lf 14832803989) (lf 3449251)) (node (lf 12013707411) (lf 3825655833) (lf 6376087631) (lf 3342661)) (node (lf 14698111123) (lf 56630687948871) (lf 1630362445917274154) (lf 3178869)) (node (lf 6715398561535624495238) (lf 12322785372643846045710) (lf 139104933028083) (lf 128653330300956))) (node (node (node (lf 1155085) (lf 133054732320846) (lf 1155085) (lf 1155085)) (lf 63225878470707) (lf 12617969311018801217558) (lf 3490077)) (node (lf 954862087519248530) (lf 1116994424628740248) (lf 133056612294818) (lf 3391829)) (node (lf 10805797007) (lf 1035945575865442438) (lf 62129722466349) (lf 3359103)) (node (lf 15637881001) (lf 62127843434569) (lf 13872528070710125068344) (lf 14630469667))) (node (node (node (lf 9731956875) (lf 136354072559706) (lf 9731956875) (lf 9731956875)) (lf 7852171285) (lf 12765570287955625001034) (lf 3440943)) (node (lf 14429642899) (lf 103916399599773) (lf 127558852591782) (lf 3162467)) (node (lf 417827) (lf 58829979639883) (lf 1657395039200673872) (lf 119856431841296)) (node (lf 129205167055019) (lf 16174948497) (lf 1925307) (lf 113261375242286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa456c41f08cd 0x13b2457c3250656 0xf4a458c17b0302 0x1c12459c3d706d6) (w 0x22de35488b58ec2 0x1aa245cc74d0cfd 0x191435948bb8ec2 0x22fe3a6874a917b)) (q (w 0x1d3439448c18d5a 0x1d8433d474b8e96 0xc4418787f89187 0x231e282857e918b) (w 0x1882464c5050bb5 0x232e32187698ed2 0x191c466c75f0c41 0x1d1a468c747119f))) (q (q (w 0x232427588d3916a 0x1d8434d48d58a0a 0x2366460832091af 0x190438548db8bbe) (w 0x19ea46fc4f111bb 0x238e19088e19176 0x1d8c31e869d05d1 0x239e18688e58c42)) (q (w 0xf52474c1d50a61 0x1d8439248eb804a 0x15fc477c75f11db 0x2332478c5050c42) (w 0xc7a466c647061a 0x1d7c32388f38d52 0x23de18688f58c42 0x23ca47cc1ff0481)))) (q (q (q (w 0x23ee11588f39186 0x8a447ec8c30e49 0x2406471822891ff 0x240e186830f1025) (w 0x1fea482c1ed0455 0x24261888907861a 0x5aa485c17302d1 0xb0414f490d820e)) (q (w 0x244618a8900921f 0x1c12489c36b08d5 0x90c2c4470591da 0x24562a7855110f6) (w 0x191c48bc6a90639 0x9de14182769233 0xba448dc8d70d51 0x1aa418c491d863a))) (q (q (w 0x1d14327491f8c8e 0x24860dc84fa8c9f 0x5a2491c3f30999 0x2540b3492581f2) (w 0x24a63ee8014924f 0x24ae3fc8095102d 0x1f3c496c0890029 0x24b4408492f8ff2)) (q (w 0x191c3a9492d8fee 0x19ee33d822c9263 0x1aac499c30d063d 0x1b4249ac7550c7a) (w 0x191c33d49378e5a 0x24e6499867b8d52 0x1b4a49dc3fb0999 0x1a0e34186d38dfa))))) (q (q (q (q (w 0x1a4a49ec2b90631 0x1d5c355493f8c7e 0x250e18f89418eaa 0x1a8a4a2c7610dd9) (w 0x1d5c34e46438c86 0x190e32186f4928f 0x1d4a3f0c7e10029 0xc4418f4949928a)) (q (w 0x220425e88729297 0x253e3fb8014929b 0x1afa3e9c7d30029 0x254633483310c76) (w 0x12b44a9c3ef0671 0x255626484cd0962 0x254a4abc34f079d 0x1d9431049598952))) (q (q (w 0x12c425683388ecb 0x200c04a885492b7 0x12fc260886492bb 0x25863aa860c92bf) (w 0x12f425f895510a5 0x1f84045885492c7 0x1a06320868092cb 0x206a4b3c3eb0671)) (q (w 0x1a3a4b4c819097a 0x22f4499496b8ec2 0x25be4b586a892db 0x1d3437249718546) (w 0x25ce3b086e08dcb 0x191439849758e8e 0x1aa2359c6b30afe 0x1f3c00a4977919e)))) (q (q (q (w 0x1a1632286848f9f 0x1b943674979845a 0x25f60fb823c92f7 0x25fe40c82c110e1) (w 0x1d524c0c1b9056d 0x7540cc49838eae 0x191c34d82ea930b 0x262649989878d52)) (q (w 0x5aa370c8bb0dc1 0x22c0b348bb812a 0x1f763ee81989317 0x6624c6c6b70661) (w 0x1aac18f47f78fee 0x62c31d8668931f 0x19a604481668c77 0x264609e80f102c9))) (q (q (w 0x17a42f585c31309 0x1ac418f49858306 0x26560a2816a9327 0x1ffa4cbc42108d1) (w 0xada4ccc08b0112 0x1f824cdc183030e 0x26760a28141027a 0x5044cfc08902d5)) (q (w 0xc44187892a9343 0x269618787ce9347 0xc8a4d3c141027a 0x251c348497192e2) (w 0x1b2a348c2a505d6 0x19ec18f49a99262 0x26b63b086ca9357 0x1b8c377c7570ddd)))))) (q (q (q (q (q (w 0x131a4d8c481135f 0x149c4ad833907f2 0x17a42f589b38b92 0x26de3158870936b) (w 0x26e643183f31149 0x179248fc91f0d1d 0x147443449bb8b7e 0x237437349bd90da)) (q (w 0x22e645c8692937f 0x9024e0c74d0d9d 0xd7402d89c38372 0x271604683d507a6) (w 0x271e449840910ed 0x523e5c7cb0029 0x55406f499b9336 0x520aac0bd087e))) (q (q (w 0x7f411e47d98fb2 0x11a24e5c08d1393 0x60c0e049cd8832 0x16241b8852e8383) (w 0x9c415949cf8b16 0x1caa4e9c0f313a3 0xeb42b949d58c82 0x27663b0871693af)) (q (w 0xbb24edc35307a9 0xbb24eec6470d36 0x65416f49df83da 0x18f44b042df85c2) (w 0x16a4170c5df0e92 0x19ee33d83208c7b 0x6a44b0c61f0c36 0x1cde3a6873693c3)))) (q (q (q (w 0xc6a38bc8ed0e2d 0x1cca4f1c61f0c36 0x279635487618ec2 0x15c24f3c54f0b11) (w 0x27a62c68589075a 0x1c5c29e49eb83be 0x27b60eb824c8e2f 0x18344a0c9410639)) (q (w 0x206c0d4887693df 0x27ce3b0872493e3 0x1782399c9310e65 0x260c3a449318e8e) (w 0x27de4c3831c93eb 0x198c4fcc74f0c5d 0x7bc4fdc18b000e 0x16ac2ef41ef83ce))) (q (q (w 0x27fe3a9860c93fb 0x1d5c39a4a018c8e 0x187c30d89169407 0x1cd43ab8706922f) (w 0x28162cd84f10e6b 0x281e30f861b11f5 0x18bc0034a0983da 0xdac1ae462f8c62)) (q (w 0x282e4c187268c63 0x1662506c02d07a9 0x1a041144a0f8b52 0x1a3c32389169423) (w 0x187c15f89178546 0xf5c31883d29427 0xc7a50ac3930c63 0x24643474a179236))))) (q (q (q (q (w 0x286e10982069433 0x16a450ec9430c19 0x286650c82a0943f 0x288615f82c10f4d) (w 0xc74511c91b05d9 0x203a512c61f0c36 0x1fe2513c83d03da 0x19143524a298582)) (q (w 0x1a962a7860e8c8b 0x5aa515c5a90c19 0x6a42784a2d81c6 0x13760c484dc945f) (w 0x1a52518c8d70ea5 0x78c1764a338c82 0x1a6e32382410d36 0x178251ac2c10641))) (q (q (w 0x23b43654a378a0a 0x23b632086ae8d97 0x28e60cd81e30481 0x27de30f861b13ed) (w 0xc84395c8ed0e55 0x28ee12f89f691db 0xc7a51ec0710455 0x25bc1504a3f8d5e)) (q (w 0x2906396871a92df 0x290e10a82190479 0x1c2a522c1d10479 0x97c1754a339466) (w 0x1c663ab8718948f 0x24ca524c43b084d 0x147c2c34a4b8c36 0x23f647e822a949b)))) (q (q (q (w 0x161a503c071140d 0x1d3c36c4a4f8a9e 0x103c528c6b70db3 0x16a44314a538662) (w 0x2566253895894ab 0x131a52bc4c9099a 0x2543e54a5987e6 0x11cc2f04a5b8122)) (q (w 0x28de30d8a3694bb 0x125252fc5510c1d 0xac0b54a61883a 0xd1c2354a638122) (w 0x131c1e3846a94cb 0x299423483390872 0x29a62a8857c94cf 0xf5a535c74d0e11))) (q (q (w 0x12a419c4a6d869e 0x29c604a83d294df 0x29ce013802f07a1 0x15ea53ac4a7098d) (w 0x29de11484ed0a6e 0x161c2c581db0a5d 0x29ee10c830494f3 0x11ac1d2836b0671)) (q (w 0x22e41144a7d898e 0x282c2bd48b98546 0x2a0612a82b694ff 0xce2541c19305c5) (w 0xa3c2e84a858872 0x29ba543c5e50bd6 0x11cc2ef4a6f894e 0x9440c9824e9513))))))) (q (q (q (q (q (q (w 0x9460eb82dc849f 0x28ce2778a330545 0x140c545c5a70bc9 0x2a3e28185ea951b) (w 0x1c9433f870b14ed 0x1a54323863f0c82 0x1414151868f0d26 0x6a430f861b0586)) (q (w 0x17a40ef852c8c7f 0x1c1427746418bca 0x76c2f5468f8afe 0x7dc349c25303ae) (w 0x902382c23f0482 0xfbc4b3470b8402 0x7b447e857c92cf 0x1a0411548fd8aa2))) (q (q (w 0xfd404383d094ef 0x2a4604a83d6810f 0x24a2549c3f3079d 0x70254ac7e1097a) (w 0xadc54bc2b303a6 0x1e3e3c780149533 0x191e32387530c1d 0xcc400389f90d6d)) (q (w 0x34401b80330d6f 0x27e608c811b01aa 0x2a6e12b825d13f5 0x2a7643084bf10fd) (w 0x1f620c6c18d0029 0x32454fc7e1097e 0x2a8e1fd83389543 0x2a9640d84bf102d)))) (q (q (q (w 0x2a9e3cc84bf0f39 0x1322554c273056d 0x214a555c4cd0756 0x2ab64af8855097a) (w 0x24a2557c5030bcd 0x62a558c7d90982 0x1304435495192a2 0x13043bd4ab390b6)) (q (w 0x13044004ab58efa 0x130442e4ab78ffe 0x19141754ab990da 0x20bc25e88309577) (w 0x219409987b6957b 0x21a425e8876957f 0x200425e88029583 0x1e6c25e879c9587))) (q (q (w 0x2b1e250860e958b 0x21ea564c61b0aa2 0x59a565c86d097a 0x5a2566c07f02e6) (w 0x5c44c84acf8116 0x17940ef85e895a3 0xe8c107895095a7 0x183c16382cd086a)) (q (w 0xc740a6814f0c1a 0xb1e354865b0ea6 0x11fc32dc6ef0ec5 0xb4408d4ad58c42) (w 0xe0435b4ad7806a 0xdac27f4ad986f6 0x189c18e4adb86e2 0x236e31588da95bb))))) (q (q (q (q (w 0x131c26481770801 0x15c256fc337066a 0xb9c2cd4ae18762 0x191c37642e78a82) (w 0x154429d4ae388fe 0x8c1b7803c95cb 0xdbe28e858c8047 0x2b9e20584050d6d)) (q (w 0x2b82551c3f91545 0x2ba62c68587043a 0x11fc38d872d0de5 0x2bae1bf871b8a82) (w 0xf4a522ca450481 0x1882576c05900a2 0x232c37a47638ec6 0x188448c875e9197))) (q (q (w 0x18e435386c89233 0x1882577c007070e 0x1b4439687678ece 0x2bc63ab87628da3) (w 0x1afc1984af38eaa 0x3ee07d87908d7f 0x179257ac08b02d5 0x1bf43744af78b02)) (q (w 0x1884323875e8dd3 0x1d7e55d876a8c8f 0x1a6255dc7250af5 0xb423446998d6a) (w 0xa41e74af988ce 0xb41eb4afb87a6 0x2bfe0b8816495fb 0x12843ab87550c1d)))) (q (q (q (w 0x236646c85e08eab 0x2c0657c835b08cd 0x2c0e1e78afb06b9 0x702582c16f0f59) (w 0x2c1e15882b30056 0x2422579c90915e5 0xeb42634b0984e6 0x10ec3204b0b8762)) (q (w 0x1882587c339161b 0x141427548ef91de 0x2c4e0eb82b49623 0x17aa58ac0c50565) (w 0x2c5e29284fb03a6 0x149458cc1b509f5 0x1aee35d83308a4b 0x2c6e2bc8a0b0c11))) (q (q (w 0x13e427d802f06b1 0x13e44748500963b 0xbb4578869c91d3 0x2bc628e85e48d3b) (w 0x204258fc5a70c19 0x2c8e3128b218bde 0xcc2592c1d50a59 0x72428d46bd8d7a)) (q (w 0xcc2593c4eb09e2 0x1bf437a4a5194a2 0x2c2658488c48deb 0x13aa3afc75f0c41) (w 0x23c44034b298a06 0xfcc53c48f19016 0x2cb65808ab69657 0x202a597c1071189)))))) (q (q (q (q (q (w 0x3ea598c8071622 0x1c2207dca29059e 0x1b441de47099382 0x28a61ec857e9383) (w 0x196e310865b0901 0xcfc1de4b338266 0x2cde1a78466966b 0x2cca59cc51d0b0d)) (q (w 0x13b2599c7fb1212 0xf644634b3b8336 0x2cfe377847e967b 0x1204376ca010dd9) (w 0x2d0601782b69403 0x9e226dc18909b5 0x60c0df4279830e 0x137e0c484de837f))) (q (q (w 0x81a102c1850409 0x60c0e14207830a 0x8260c282088387 0x296a13bc18704ed) (w 0x61450d4a5b8116 0x232631488c89437 0xe1a28bc4e30a2d 0xc9c1c24387864e)) (q (w 0x14662718518870b 0x16f228dc4e30a35 0x139c2dd45bd89ce 0x99e0bf82668b77) (w 0x6ba132c17f04c9 0x13942b041af82f6 0x104e19484128ac3 0x1042207c329081d)))) (q (q (q (w 0x5f40f944118652 0xd16192834483e7 0x134a26ac18109a9 0x60426b44d38302) (w 0x135e044870a8303 0x2352385c30d0635 0xc3c48748d58c52 0x2b7e2578ade921f)) (q (w 0x2442577c32715dd 0xc4c34849118c5a 0x7be0be81ee8d23 0x2b9a56cc32715b1) (w 0x189c47a4ae78652 0x1c1604487049687 0x1a31bc637000d 0x18cc00346398c72))) (q (q (w 0x1e31a80068c67 0x62a31ac6630315 0x199c0c546638cca 0x73e33881ce8317) (w 0xa02108c6790421 0x1ae419842818d1a 0x10de36f84368663 0x1882261c6fb0985)) (q (w 0x1d5c32e46218ed6 0x8463ab82108cbb 0x10da140c7570501 0x1d3432844378eae) (w 0x73e3a681ce8ca3 0x194a325c72d0c95 0x1bf432f46538dfa 0x193635a864c8cbf))))) (q (q (q (q (w 0x198232ac6b50ca9 0x1d3c37f46618d6a 0x199e3a786728ccb 0xcc2338c7510d0d) (w 0x1d1431943318ea2 0x198e3a286628c67 0x19b2339c7450d75 0x1c8c363466d8e46)) (q (w 0x1e39180068cf3 0x1af231bc6f90c6d 0x1a9c32446878df2 0x196635386588c93) (w 0x1a2a337c6a70cdd 0x1a9c31c468b8d4e 0x60e0c180148c73 0x520c8c1910029))) (q (q (w 0x5e400a41898312 0x6160c2801482f3 0x520c3c1870029 0x1f5400a418f831e) (w 0x1a9e3f280148d1b 0x5235ac7f10029 0x1eac00a46b98fda 0x1af63f980148d77)) (q (w 0x52363c7e90029 0x340cc40158ee2 0x460088198801b 0x1352009c0130331) (w 0xcac26941998656 0x606195818089a7 0x134a0ccc4e10331 0x13840c044d389c2)))) (q (q (q (w 0x1356313870a8303 0x231a36fc31513bd 0x244e246f98c52 0x1bf631388108df7) (w 0x18ac40746ff8bde 0x11cc0b887908e47 0x1d161bf8b348e5b 0x1544590474d8ffe)) (q (w 0x17dc40485050af2 0x202c587880f0e9f 0x1d5e37786cc8ea3 0x202428285511575) (w 0xfcc3a6476b8bee 0x14bc2c6474d87b2 0x1dc62b8821d0326 0x202c3a687ab94f2))) (q (q (w 0x1d9c46789370ed6 0x2024401880f1612 0x200456188110bee 0x4cc175476b900e) (w 0x131c25787ad0fab 0x1d8c49b89470e9a 0x1dac3208b090ece 0xce440388011586)) (q (w 0x9542fb88091006 0x41c3fc476b8ff6 0x153c59547e58626 0x1d4c564860f1016) (w 0xbac4a388d70ec6 0x125c25787ad0266 0xa1c0b780d88fd3 0x1fa42648443023e)))))))) (q (q (q (q (q (q (q (w 0x30c12a85f71012 0x1fa61548276823f 0x30c3f2811f0bd2 0xce43b584691602) (w 0x17bc40885a51006 0x17dc26d85fb0ff6 0x47e2f788110c4e 0x23c23b5c5fb1211)) (q (w 0x2b0c3b389370e9a 0x188c40388031002 0x1fb626383d91022 0x22fc3f8c0fb0bb9) (w 0x14142a885790e52 0x11a45808a591016 0x188c1ec876b0fda 0x10f4408880f098e))) (q (q (w 0x47c2d385c50b82 0x17dc4048339100e 0x17164ea857a823f 0x24dc4ea874d0ea1) (w 0x20042fb88090ece 0xf644038339082e 0x200c263876b0dfe 0x47c20b8ac30872)) (q (w 0xada08fc5f90672 0x340c34751804e 0x1d3c40547ed8022 0x132c3a7c3d907f2) (w 0x1f543d684b302de 0x1d9c3b189d5128e 0xf4a3f9c8031586 0xfac1c688c782c2)))) (q (q (q (w 0x2c0455580c30f96 0x27da4e2c46915f2 0x27143f949df8266 0x16942fd82550ff6) (w 0x1dac2fb811f09b6 0x4cc3d647f3900e 0x131c24b84b30902 0x1da44ea86f50e9e)) (q (w 0x1d3e201880f0ece 0xf4c23283a714f9 0x108c1f58a5b07aa 0x1d3c25f8ac30ffe) (w 0x203c3f985fb0ff6 0x200c08f8337100e 0x285c3ea474f8ed6 0xfe426384b30f5a))) (q (q (w 0x17ec12a87fb0c82 0x200c08f84db0b4a 0x1fce3a7876b0bee 0x183a4e2c37f15a9) (w 0x260c17684850a72 0x1aa435588d7128a 0x17ec3fd8133063e 0x12cc4ad87ad1022)) (q (w 0x19041fc84c7092e 0x100c2fb8809023e 0x1dac401874f0fe6 0x1fce1d8858a8e9f) (w 0x183237fc6ff0e9d 0x202c282855114fe 0x202424b83ab15d2 0x12fc478474f9022))))) (q (q (q (q (w 0xf641fc83eb0ffe 0x654297874f098e 0x201c2f7876b0ba6 0x169c2fb811f066e) (w 0x22f418f45d3901e 0x23c64fa88c88e9f 0x142e285850d12a1 0x200a4fac9830c15)) (q (w 0x1d122e9c6ff0ba6 0x2c0425f88010da2 0x131c1ec83eb0ffe 0x1ffc4638468942f) (w 0x1d4c46784bf1586 0x125c1d383ab0c1a 0x2aac3b58a171006 0x2024401811f100e))) (q (q (w 0x16fc40885a70bee 0x183208fc6ff0ba6 0x174e0b787ad0942 0x285e00580c51531) (w 0x47e37f859d023d 0x15f24ffc8cf13fd 0x16fc37e4a7d8e56 0x47e37f811f0e46)) (q (w 0x1bfe1fc8b231015 0x47a1c4c3891605 0x23b437c411f8bf2 0x29fe4bd83c48df3) (w 0x59a55dc9af090d 0xf0424180710252 0x1d9c3b489370dea 0x1541ce4ad586fe)))) (q (q (q (w 0x2c3e1ea83cf1613 0x12fc5618b370ffd 0x163410e85709647 0xcec4e04b2b8b0e) (w 0x105c5614b3588ce 0x27d4393441b8836 0x2d161ec857c93eb 0x120c377876b0ec5)) (q (w 0x125c25787ad0266 0x120a5a3c37f0ff6 0x1284099860f1292 0x2d2e19d88e89693) (w 0x15445a48adf0f59 0x1ffc1bf87fb1016 0x17bc40885f91006 0x17dc40483390bf6))) (q (q (w 0x128409982c695bf 0x5bc1de87ad067a 0x203c3b488cf0da6 0x20043e487fd100a) (w 0x1da62e08af0858f 0x1da416384171669 0x131c26483d90ed6 0x40c07e8188858f)) (q (w 0x2d1c1638ade8f93 0x17dc40487ff06fe 0x17bc4088339023e 0x17e440185fb0ff6) (w 0x260c1868762858f 0x202440585510c1e 0x169412a875e95bf 0x2a4c595876b09e6)))))) (q (q (q (q (q (w 0x125c1bc8adf07e6 0x4cc4088439087a 0x1bda56fc4af0f5a 0x4cc56f848312da) (w 0x25b624b84af0f5a 0x2d1456fc72b1265 0x29644058b358aa2 0x20244b684c7168f)) (q (w 0x47c2fb82c71022 0x17ec3fd85ef0672 0x2c8a163c5f91006 0x17e440182c70836) (w 0x15e2163c339023e 0x27542be441b91de 0x133c474496d87c6 0x27641de853b0676))) (q (q (w 0xf642be8725135a 0x120c3a786f6969b 0x2d464a1860e969f 0x27b25a9c4970c8d) (w 0xa4406e4b55843a 0x5940ab815b0176 0x56e36883c081bb 0x15f2148ca7d063d)) (q (w 0x1d5c24346d193ea 0x161c28188d894fb 0x4c00687ca96af 0x1d3c38f4b598022) (w 0x2d76005814696b7 0x202440585510c8d 0x251c29c82ec8c8f 0x1eb4099876316a6)))) (q (q (q (w 0x4cc24b8b4f0966 0x202416384b30f5a 0x1fec2f788110bee 0x2d325a7c76b0bf6) (w 0x202c3ff855106fe 0xb1c08f83f907d6 0x17bc40885f71012 0xaca5a6cb4f098e)) (q (w 0xb1a5a7c27501fa 0x2d243d6816f1556 0x202c3ff855106fe 0x17dc40483f907d6) (w 0x17bc2fd87fb1022 0x14745744b49858e 0x2d7e2a88b5096a7 0x132c24b8b530c8d))) (q (q (w 0x153c5a846479022 0x202a5a8c51d0b0e 0x1eb42508b5116be 0x191c408880902de) (w 0x17ec5a689091692 0x191e08f85f70bde 0x191e32385f91005 0xa425a4c1d10561)) (q (w 0x108c23642918aa2 0xd3c1ea8a5b01fe 0x2b0c25f87ff07d6 0xb1c32385f91006) (w 0x1da440742c7823e 0x2c8431286231016 0x11b608f82c70672 0xb1a323c3f30995))))) (q (q (q (q (w 0x159c37e4b218c5a 0x2c84405851d0b0e 0x1bfc08f862b101e 0x182208fc2c708da) (w 0x13442a885950e66 0x3fc0c242c78b52 0x1bf639b86ce88db 0xd0c1e146ff8b2a)) (q (w 0x1d5c23f473380f2 0x12fc204874d1643 0x1d361f987ff06fe 0x2cc430489830e0d) (w 0xef2598c4d10aa2 0x15441bf86091352 0x2d3659788ce9353 0x59419d80e308c5))) (q (q (w 0x165409484cf11d2 0x11a25a8c4090902 0x200a5a6c801169a 0xdfc5714b239646) (w 0x1bd43864b5f8aa2 0xdfc19f84eb08fe 0x17fc579860c96c3 0x2c6c2a88af39012)) (q (w 0x202c2d488070a0a 0x137c5a589a89637 0x203440785a91012 0x4cc50049a99016) (w 0x25143b08b509697 0x1544304875312e6 0x2d2c3fd85ff1012 0x202c40785a90812)))) (q (q (q (w 0x1d4c3f288ce96a3 0x17fc3f2c7fb0c1a 0x2cdc23487ff1352 0x131458d8b511002) (w 0x203c2d4849707b2 0x1fea4d4c11f101a 0xb1c5a588090bfe 0x16a459842c78b52)) (q (w 0xcec57988071016 0xb1c204880108ce 0xb1e40585a9100e 0x1d4c4b9872d08b5) (w 0x154447486090676 0x1fec2ff880909be 0x203c2d484091696 0x2d34405811f101a))) (q (q (w 0x1d4c4d484cd058e 0x203440785a90c1a 0x1772163c497023e 0x14143c887f90586) (w 0x11a440380f9020e 0x22fc1638ac31646 0x125c405860d0eb2 0x200c25787ad0872)) (q (w 0x203440785a9094e 0xce42568811023e 0x153c3ac8608858f 0x1d342ca8a790e6e) (w 0x1fec2ff880909a2 0x203c2d484091696 0x1d66403811f101a 0x2cac57081930a5d))))))) (q (q (q (q (q (q (w 0x151446349a994f2 0xfcc53c84cd1352 0x1d644008b0108d2 0x12bc3d68439092e) (w 0x12b440884a71006 0x11fa3acc2c70672 0xfcc3ff837f0dda 0x125c2d488010812)) (q (w 0x1822376c11f101a 0x260c23f85950a6a 0x1d244a287610a6b 0x176a3a4c5a90e8e) (w 0x2cac28187490e5a 0x17fc40486ed099a 0x20042048b4b0ff6 0x200c25787ad092e))) (q (q (w 0x203440785a9094e 0xce42568811023e 0x16a43f246ed858e 0x13145978ad48e5b) (w 0xf123a4c49707b2 0x1d1c3f847e5926e 0x2cac2818b2f119e 0x1cb42ff88090e92)) (q (w 0x1bb459b84690ffe 0x200c21c84970eb2 0x203440785a9094e 0xce42568811023e) (w 0x15141e946ed858e 0x3fc53c89a914b6 0x2c8c596846907e6 0x12b416386ed1586)))) (q (q (q (w 0xb1e19c84a70872 0xc8a2a2c4091665 0x1d263ae86ed917a 0x154415c88110c1e) (w 0x202c2a285ff1012 0x15163d68811092e 0x243acc35d07a9 0x2c0c1ce87f180aa)) (q (w 0x13443a68b610ffe 0x201c59985ff1012 0x2004204854515e2 0x12bc3d684ad092e) (w 0x47c40684a71006 0xb1c2f285030bd2 0x12022a2c339087a 0x1bbc30687d50b26))) (q (q (w 0x233c3b18753128e 0x1d8e3fd89090266 0x231e2bc86cb0779 0xf8c26681730ee5) (w 0x15441bf88c707b2 0x1ffc3b185ff1012 0x20344058641166e 0x179428187ad023e)) (q (w 0x18323b1c4670676 0x235c4c187d50b26 0x2ccc18e86a90d56 0xae42ff87fb1212) (w 0x29ac5978764918f 0x231c40484d109d6 0xcec3b18af1100e 0x125c2a2846708d2))))) (q (q (q (q (w 0x1eb425688110872 0x20342538803095e 0x179428185e9023e 0x151619c843d058e) (w 0xa0c14582fb0c05 0xf4c16e839500b6 0x133452d87cb02ba 0xfcc07c80ff020e)) (q (w 0x2cb42348af90c82 0x17a42a28ac31646 0x10e421e82c715a6 0xce408f84a7095a) (w 0x40c07e87ca858f 0x16a42508a1c8a8b 0x231e01381828ec7 0x26a62d484a105c1))) (q (q (w 0x145c56ac6390e29 0x2bce2d488da95c3 0x1a1c3904b1b859e 0x290437345618ac2) (w 0xcfc268845b0a76 0x2c02390c40906fe 0xf642654b2d882a 0x2cf416788ec9663)) (q (w 0x132426381710f22 0x1ffc52c880b0c3e 0x2c8c4038b33897e 0x5c44924b239006) (w 0x2d2e0818168924b 0x20442fa89091231 0x11cc1678b051352 0x1cb2582c1710f22)))) (q (q (q (w 0x17c42ff88110942 0x20241bf89c08e5b 0x2cbc0b787ad0e5a 0x200423384690676) (w 0x23ba396c7ff160a 0x11a44038b3d165e 0x202c5828801166e 0xf64264872d14b2)) (q (w 0x2c14264472d898e 0x128459083bc91df 0x2024408833b06fe 0x2cbc2ff85f508d6) (w 0xb3c48c89c19212 0x5bc0b887ad0f22 0x131c1ec84c90ffe 0x23bc400872d0806))) (q (q (w 0x47c40682c7101e 0x16a42508a00960b 0x17d40b588110252 0x5bc3d68909165e) (w 0x296c3c882cf1232 0x200420c8b0502e2 0xce4396840311de 0x132408f880d101e)) (q (w 0x242447a472d858e 0x1cb639688030c02 0x2042477c0e302d1 0x2542500c5f50b52) (w 0x200a582c55d0ab6 0x151c26f4b3d8c02 0x296c1a783d711d2 0x2ccc52c8419100e)))))) (q (q (q (q (q (w 0x2b0c25f87ff1646 0xb1c19c811f1006 0x2ada591c72d101e 0x97c4b74b33968e) (w 0x41c07d87f915ba 0x2ccc20a846901c6 0x1fec408861f098e 0x17f430085f31012)) (q (w 0x2034407872d1646 0x3ee1638339023e 0x169c2f285030afd 0x2c8e5a188108e5b) (w 0x1002599cb550b0d 0x2d3616384c702e6 0x201c5a8c51d1639 0x47c40684450e9a))) (q (q (w 0x2cbc20184688e9b 0x12843a688011382 0x137c408816f0f5a 0x17fc2fa84011012) (w 0xf6408f890902e6 0x2d34264474d8ffe 0x169c2e949c1858e 0x1d4c18e82b90bd2)) (q (w 0x131c3a688cf0d52 0x174e07d82c70992 0xae45a6c5a70bd1 0x131c3a6891896ab) (w 0x17a415c82c70992 0xce42e988110b92 0x1d543d645d381f6 0x15445a2816f0e4e)))) (q (q (q (w 0x17fc2fa88091022 0x1d3640588f51212 0x140c3aac6b30641 0x17a42f28b638572) (w 0x29643a64b658b92 0xb1c26384c90ba6 0x200419f84ea8ba7 0x10ec4038b0109a2)) (q (w 0x17ac2f485030a3a 0x1aa4535831d0572 0x20244e088cf0eca 0xce448487ff0bfa) (w 0x180408f880d01f6 0x20445a385d31006 0x18042f988090ff6 0x131c2e988030bfa))) (q (q (w 0x6fc27d45d3858e 0x137c28e8b17020e 0x17f4580846915f2 0x5cc4018401082a) (w 0x47c3ff8ab7097e 0x1d3619c84c70992 0x250e30f89431591 0x260c4ea872d0c19)) (q (w 0x128418f86ab0d5e 0xc7a396c7ad1022 0x2d9439646b38d66 0x132430f880302de) (w 0x296440584c707b2 0x97c4b789e28e5b 0x1fec59a88109383 0x17f430085f31012))))) (q (q (q (q (w 0x1cb452c880b098e 0xb1c07d85d30e9a 0x32c50b40fb8672 0x1bc22e9c429058f) (w 0x16a44ff472d8e6e 0x104652884108e9b 0xce24ffc0f908d1 0x10a225bc4b70972)) (q (w 0x12e62358467018a 0x2cd61b6836b0b0d 0x103a5a3c0f908d5 0x2d962cb85950172) (w 0x14ea5b3c33b08d5 0x18e21cfc3a1073e 0x18ec38a4b6980ea 0x29465288b6496d7))) (q (q (w 0x13ea5b6c0410c5d 0x11aa5b7c50106da 0xd3419c435586aa 0x2dc606382b2869b) (w 0x183a5b9c5510c15 0xcfc22d4935926a 0xcd41b584b896eb 0xcd41a584b896ef)) (q (w 0xccc28f8b2a96f3 0x2dee1f1857e8a3f 0x11aa1aac10506a9 0xdb45434b7d820a) (w 0x13e401781be96ff 0xa0c13c41bf89f6 0x6f45c0c2b7056a 0x149c19c4b838206)))) (q (q (q (w 0x2e1e29184f8970b 0x2bc45c4c43d150d 0x149c5434b8b8a3a 0x2db44c64b8d866a) (w 0x172c16a85e696db 0xcd41b88a86971f 0x18d433381f29723 0x2e4e13882b68ccf)) (q (w 0x18325cac2d50bd1 0xb642f54b97969a 0xcd419b80fa9733 0x2e761d384c69737) (w 0x2b7c2bf4b9f874a 0x14b40ca85d095bf 0xc041818b589743 0x2dd62048b748603))) (q (q (w 0x2e525d1c3d90b15 0x2c5c0df4b958b86 0x2e9e16d85e8974b 0x13e25d4c5091609) (w 0x13442754bab869e 0xd44475846a975b 0xcd42e4864091d7 0x2ec621d8338975f)) (q (w 0x12e25d9c5c90671 0xf4a5dac335068e 0xcc43604bb780a6 0x14340d284ec8d83) (w 0x1a1c3a085ba9773 0x2ef603883d29777 0xf4a5dfc36d079d 0x4042344bc1872a))))))))) (q (q (q (q (q (q (q (q (w 0xea42c34bc38846 0xfc42938b2a978b 0x108c2344bc78672 0x255c58483d49793) (w 0x1640b34b09869e 0xea43b84bcb87ae 0x2f165e28b2a8ee3 0xaca3b8c77114f1)) (q (w 0xdb45954bcd81ee 0xccc2fc85f7161e 0x1dc45814bcf87e2 0x2f4e1d38a8497a3) (w 0x992468c8d10bc1 0xd9c2754bd58d12 0x11ac0628b3697af 0x169c2cc4bd9869e))) (q (q (w 0x16543a7873c97b7 0x2e1e1a48b8697bb 0x116a22ec40908b9 0x3f40b24bdf8812) (w 0x11fc4d7846297c3 0x190e32182ec935f 0x17a25f1c2550561 0x10f419c4be58b96)) (q (w 0x2fa6316880a97cf 0x18542f24beb91ea 0x2fbe293858717db 0x1c8c5f8c4c712b6) (w 0x2fce5f58b2311ea 0x11ac13c8b4106b5 0x2d0658081070832 0x20042048a7d0e89)))) (q (q (q (w 0x4cc0b882dd1682 0x20243fd828b06fe 0x17c42fa87ad136a 0x160429486190602) (w 0x47c40683d90ffe 0x201c25684c907f6 0xc0655185c915e2 0x179253ec6d30e39)) (q (w 0x1c8c55185c90602 0x200c5918beb17e6 0xfcc5f4430191ea 0xc0618088f517e6) (w 0x2042391c51d09f1 0xc0447a86270be6 0x2c8e2fc8a868603 0x1b423a0c6370e81))) (q (q (w 0x3dc0b446d18c3a 0x18f630e863c9683 0x2fa62db85b51609 0x60a5f5c1330901) (w 0x5925f9c02b018a 0xb3c4134bf582de 0x2fe61f1857c97ef 0x183a4bbc97709a9)) (q (w 0x29a25fdc4a50ab6 0x288c499472b8e56 0x12cc25783389447 0x8f25ffc4c717fb) (w 0x3fc3e74c018486 0x70c1204c03820a 0x10244d84c05948a 0x286c12049b197be))))) (q (q (q (q (w 0x5bc0b34a1b847e 0xf52604c13b180f 0x25cc4984c0b812a 0x30361d2839c9263) (w 0x29fe19f8a7f16e9 0x2aee2048abb16e9 0x303e0a0813d0f9d 0xc8c45bc8b709d9)) (q (w 0x2b40ec80229823 0x141446c40238152 0x178446984ee8153 0x70a056c2cf0a0a) (w 0x87c03648d383aa 0x1b7a036c15702b2 0xf6426641598266 0xdfc25f83c1043f))) (q (q (w 0x236641080711256 0x28c636f8a3114bd 0x7b436f8a770d41 0x29de5c485e48dbf) (w 0x19025c4c25f0b2d 0x15e25d0ca871742 0x1cd42ca49f393e6 0x119c5f9846a9827)) (q (w 0x64c12189ce982b 0x1cd639a8596982f 0x250260cc5850479 0x90260dc61f0c36) (w 0x22f44f14c1d8336 0x171630d85c4983f 0x2622610c2bf13c1 0x28624c4c61f0c36)))) (q (q (q (w 0x286630f861b057e 0x30960718c2384be 0xf52613c0c3030d 0x30a65488c0d981a) (w 0x30ae12080571435 0x24ca616c2bf12e1 0xe6c24a472b8e56 0x30c60dc82b4985f)) (q (w 0x187c30d8a2112e1 0x6140c1824092e3 0x30d610b85889867 0xf4c1a7805b1809) (w 0x22c5e54c3787aa 0x41407f87e09797 0x187c30d89389873 0x22e630f88b89273))) (q (q (w 0x28424edc09113b5 0x3b45094a1183da 0x30f607f81649877 0x30fe3cd80ff0f1d) (w 0x2b6a620c34f0a01 0x2bf44944c438336 0x5a40a1813f0926 0x9e41594afd82ce)) (q (w 0x2e040e0819503a6 0x6ac0d089fa988b 0x6ae26885948343 0x15ea623c25f0b31) (w 0x17a428185a713ea 0x187c48b49f58bd6 0xd12624c1a9122f 0x13b2360c3250d82)))))) (q (q (q (q (q (w 0x97c14f4c4b8a06 0x313e1a7846a989b 0x2402470c8e10451 0xe341e94c5183da) (w 0xcac27089fa98a7 0x31561bc854089c3 0x11aa62bc1a91069 0xdb42354c59966a)) (q (w 0x1aa44b5829e98b7 0x150438c870698bb 0x78c5124c5f89e2 0x2b4c14582dc98c3) (w 0x312c2f34c638bd2 0x31140138b809897 0x9c014850098cb 0x31a62d485dc98cf))) (q (q (w 0x20e44058a091131 0x40c07e892898d7 0x24007810a98db 0x31be636816a8217) (w 0x8a4174819b17c5 0x309a5f1c6850c8a 0x31c615a82b10206 0xf52639c0d30239)) (q (w 0x31d61f88b2b06da 0x8a263bc51d09f5 0xfc41ae4c798336 0xc4c12b82e898f7) (w 0x5c461d8ac498fb 0x3c407a87e098ff 0x8b403881689903 0x320418f86a91186)))) (q (q (q (w 0x187c30d8c3b0f3a 0x2a52641cc7f097a 0xd4c0b381690182 0xe72642caad0796) (w 0xaec4fd4c878a8e 0x220426a81e503d6 0x21d42ff85f1157a 0x2af2644c8450fbe)) (q (w 0x21e426f81ed0bf6 0x259411580af1912 0x321c1eb80710122 0x1a14556895f0c3e) (w 0x140c2bf8731117a 0x186c64284ff0a02 0xfac1ec819d034e 0x2ab41f98acb097a))) (q (q (w 0x320c0cd81a91582 0x19e41c24c85899a 0x150436d80730aae 0x7bc20988fb0a7a) (w 0xcec267887908be 0x21f427f84fb09b2 0x2bcc2db85b50a06 0x21d423985df0bc2)) (q (w 0x27644b984bd108a 0xc8435688bf0d52 0xfa21c2c61f0c36 0x27458283310dae) (w 0x27e40a5803700e6 0x129425181190236 0x29645828aca806f 0x2ab44af803708e2))))) (q (q (q (q (w 0x12f442287df10ea 0x21f201bc4a3092e 0x9640a5cabd0bf6 0xdc30643e984ae) (w 0x2b2a01bc61b169a 0x104e281851d0af6 0xdc30585a70bce 0x257c1c2887f07d2)) (q (w 0x260c0768a19097a 0x275435686510d56 0xafc19086af0c96 0x104a01bc61f0c36) (w 0x17bc43e43858c36 0x97c2fa8abc8827 0x286425e85ef10fa 0x5c456280ed0cf3))) (q (q (w 0x52e130814a8daf 0x1b5c440803704ba 0x1dfc56280ed1432 0x5bc0b981710f72) (w 0x69c0ce8ac1190a 0x12f4641819b0352 0x5ac03889aa806f 0x186c07e82b3018e)) (q (w 0xbdc0a342618c3e 0x298c0b482b302de 0x9843f080910056 0xdc40d8c710336) (w 0x14f201bc4bd155a 0x2a52130c1ed09a2 0x59a36bc00d0026 0x1b6e3f081470122)))) (q (q (q (w 0x298e08180fd1529 0x320e43e85a91101 0x256a643c5f70be2 0x1c449c4c898692) (w 0xadc0cd899d157a 0x257c4b28165018e 0x298c0b48091097a 0x97c55e4939955a)) (q (w 0x322e2fb85ff10fa 0x21d40f6814b03dd 0x32144b4414b908a 0x322c50c41ef9272) (w 0x5c456284bd01da 0xba40cd8a809273 0x1b5c11281e31222 0x24e440d8a6305b2))) (q (q (w 0x21e42ff8abd060e 0xa3c2e4888114d2 0x93c35488d70bca 0x153c0b783eb00d6) (w 0x15fc2818227168a 0x1abc4ea83f31596 0x187c01b82b90642 0x259c30d817307b2)) (q (w 0x24460f78aad097a 0xf4c642c3a70739 0x21e40a5822b00e2 0x244426388c31272) (w 0x31fc1f4819d034e 0x2b1407682a1155a 0xc84354896b02e2 0x187c01b82b90c36))))))) (q (q (q (q (q (q (w 0x7020a5c4bd03de 0x17c40178a7709ea 0xfa626385f707aa 0x2af44ce8c8514e5) (w 0x5ac1f4887903da 0x66c116822900e2 0x131c1138aad0c3e 0x114c59485e487d3)) (q (w 0x13442cb859b0b4e 0x276c5548ac110fa 0x2ab406387e1028e 0x298c15b8255097a) (w 0x9c40f68abc9273 0x1c404889650456 0x2ab44af893902d6 0xadc3b088b502de))) (q (q (w 0x230c48882d907d2 0xae430d83210d52 0x7bc531861f006e 0x24e625e814b1036) (w 0x93c11283b300d5 0x8b40d08ac11716 0x16c40f180710a9e 0x1240b5860d0c1e)) (q (w 0x31c440830705d2 0x2e042f889f7015e 0x17dc2ff887d157a 0xadc12a893910f2) (w 0xb6436b820b07d2 0x52c40d8a6305aa 0x21d448884c7092e 0x5bc11388450fbe)))) (q (q (q (w 0x260c35488d71186 0x12f40b983210d56 0x187c01b82b90c36 0x2ccc2c6414b83de) (w 0x17c44a643e987e6 0x9d443e84df0b52 0x13fc15b8353152a 0x2ab4531887f09f6)) (q (w 0x79455e46d785be 0x5ac317813d0c6a 0x1c4039807704f6 0x8b411482e3015e) (w 0x6f40cd81d3152a 0x2a456086d70a26 0x177c28183e91596 0xb7c2398a630bc2))) (q (q (w 0x230c45f814b10fe 0x2b1419086a90d5a 0x7bc0b981710efe 0x187c30d80370572) (w 0x21143ef8875155a 0x21e201bc227097a 0x4a417681ed190e 0x157c31a40738c3e)) (q (w 0x34c068857d0c5e 0x46c08c83e50066 0x2af20a5c61b13f2 0x38c0b5899d00e6) (w 0x11cc28985df0296 0x21143ef887510fe 0xdc04580410012 0x5c4562816f0f72))))) (q (q (q (q (w 0x194445f86a911ae 0xc8435789d50d5a 0x5cc3bf861b0572 0x1ce556861f097a) (w 0x82c1b48c730315 0xb6438a80110a32 0x206c31c863705aa 0x52c07680e701d6)) (q (w 0x12f442287df10ea 0x7be2ea82b90082 0x1afc03283e50141 0x34407583698c72) (w 0x145408e811b01aa 0x1f7c43a81ef039a 0xae402084bd108a 0x34403b8368823b))) (q (q (w 0x7340e48117045a 0x44c0a841ef8c3e 0xf942be80a10742 0x1464388833100ca) (w 0x11bc238844f03de 0x13a403985d5023a 0x10442287df10ea 0x2b140b787b9006e)) (q (w 0x197435488c302e2 0x275435686510d56 0xae419086af0c96 0x12f40b9877f0c36) (w 0xe5431840738c3e 0x155410840a18012 0x45a089c1e700c6 0x26c31c822d003a)))) (q (q (q (w 0x5440a680b70132 0x230c31d80d30502 0x1944355865d0d52 0x187c30d83210d5a) (w 0x10dc22a814a8133 0x26435f80d508de 0x179426385a7092e 0x21d42be8b4507ca)) (q (w 0x2b1402088450fbe 0x2754356865102e2 0x28443c81130d5e 0x1aac55680370116) (w 0x1dfc30f861b0642 0x12f40b787b902e6 0x115422389f88133 0x21f454581aa8137))) (q (q (w 0x15444a6809b0bde 0x28443c80990aa6 0x1414284850710fe 0x1f7c43a80731582) (w 0xdc0458041108a 0x5c4562816f0f72 0x1ab432886a90ec2 0x1dfc30d82b90642)) (q (w 0xfa4565861f097a 0x1ce556822702e6 0x26622c844d13f1 0x13ac05084d110f1) (w 0x26e556808b09d2 0x253406ac95b098d 0xd241ca88790aa2 0x2ab404583d507a6)))))) (q (q (q (q (q (w 0x15442f7894c8227 0x28404d887910fa 0xf9404c81131582 0x1cc2bd857f07b2) (w 0x1f7c43a83e91596 0x22c0208227108a 0x5bc3dc8aad006e 0x1aa445a8171158a)) (q (w 0x1abc4ea86ad0ca2 0x1dfc30d82b90642 0x1ce30f84bd02e6 0x2644a6809b0825) (w 0x2662bd85530aa2 0x10442287df10ea 0x5c4562816f0f72 0x1ab432886a9116a))) (q (q (w 0xae419086af13aa 0x187c0b9877f0c36 0x12f443c80730a06 0x2ab401b808b0142) (w 0xdb43f8409b89d2 0x2b2c1f9863107aa 0x22c00484e90136 0x26e0398aad006e)) (q (w 0x44a08ec61b14b9 0x14741c28acb1452 0x2b0408e887f0227 0x275403985030136) (w 0xc8435686af117e 0xdc30f861b0572 0x1ce25e8171158a 0x26e281861b0225)))) (q (q (q (w 0x1f7c43a861b0131 0x26602084bd108a 0x44e1f985270eb1 0x28443c80991596) (w 0x47443f809b1582 0x22d445f865113aa 0xc8435486ad0d5e 0x22c004861f0c36)) (q (w 0x5bc3dc8aad006e 0x5cc3bf8171158a 0xd7204cc503097a 0x894008409b86da) (w 0x185430b85cb02a3 0x13c19c84bb0a56 0x10f41e8838d00b6 0x2ab404584c70bd2))) (q (q (w 0x2dca027c0090136 0x1c9c44085a71306 0xfbc2bf8baf0c82 0x93c02783d912ce) (w 0x28443c81131596 0x2ab404580090c36 0x13e281816f02e6 0x187c30d83d90d65)) (q (w 0x17a421e84c68227 0x44c1e9838d0672 0x13c28e85231596 0x140c04c82cf10fe) (w 0x2ab401b808b044e 0x1cc25e8171158a 0x13c03985ea809f 0x3440198ae08133))))) (q (q (q (q (w 0x46408d814b065e 0x2bb45168ad713f2 0x21143ef887509d2 0x11cc0458041097a) (w 0x14ec0f384e083df 0x3440198a4f0a7e 0x28b408c811b01a6 0x2b2c3188aed06f2)) (q (w 0x284282850d10f2 0x243ef81ef1582 0x2ab401b808b0082 0x11cc027816f0f72) (w 0x275432886a913b2 0x1ab445f811d0d5e 0x5cc3bf861b0642 0x26443f82cf0c3e))) (q (q (w 0xce0b88ac5097a 0x1864159828504f1 0x253440d899d0bde 0x2fa407180ed145a) (w 0x14445a2814b0a9e 0xfcc2628acb0a26 0x4742ef85a70066 0x1abc45f865113aa)) (q (w 0x11cc16783210d5a 0x2b14039809910fe 0x5cc0b887b90efe 0x21d430f861b02de) (w 0x2425e88450fbe 0xdc0458041001e 0x140c2f24033955a 0x259c2bf843d009f)))) (q (q (q (w 0x21fc26484cd07b2 0x2ab425e861b08e6 0x1ac44f140738066 0x21d4039814b0ca6) (w 0x23bc02088450fbe 0x2ab401b808b0066 0x10f42f44099897a 0x79e60f87308297)) (q (w 0x52c4b340998132 0x52e55684c9099a 0xae40a582cf10fd 0x26601984bd0132) (w 0x19444ea80730235 0x24cc16586ad0d5e 0x267455e88ef0c36 0x26401a800902ce))) (q (q (w 0x22c01989231596 0x1ce55684bd006e 0x1dfc1fa8023010d 0x59c02c804d00e6) (w 0xdc04584bd021a 0x21fa011c033155a 0xa8451582b90296 0x1a7c46b893f0ea6)) (q (w 0x17dc43e825f05d6 0x25a455e8a3110f2 0x38c07b8129133a 0x132424b816902ce) (w 0x2204004861f0c36 0x22c4918acb12aa 0x12f4011879d155a 0x59a011c033006e)))))))) (q (q (q (q (q (q (q (w 0x8c3dc804d8272 0x2ab401b808b0066 0x16943014023897a 0x13dc34882551916) (w 0x2af421e84390336 0x25a4264835d0482 0x3dc5e580570282 0x38c4aa8c8101ea)) (q (w 0x25740b3812902d2 0x259c0118ac312be 0xce55683ef097a 0x15c08589c306b9) (w 0x59c0b480091796 0x1b6c25784c8806f 0xb41208c2903fe 0xcc01b87e10056))) (q (q (w 0x2b0c0b481670182 0x259c4af802312ba 0xce55683ef097a 0xf54576802d0fc1) (w 0x5a40b380c10066 0x8c4af84bd12ba 0x12ec2634033955a 0x152c5ce839c806f)) (q (w 0x25ac151819b0482 0xf4c30f8add0d52 0x298c4b482bf01c6 0x8c4ae8aad1586) (w 0x12f40b88ac512be 0x19e456240738066 0x1cc4a6803302e2 0x1ce0718a6312d2)))) (q (q (q (w 0xc740cd869b0d51 0xafc30f861b1876 0x17ec268887c810f 0xc8435489d90a82) (w 0x9040f181ff10f2 0x26744ed802f1582 0x186c15f8087157a 0xcc0b88ac50c3e)) (q (w 0x2ab41e9837907aa 0x2574039816b0252 0x8c561895f097a 0x26617982b6810f) (w 0x2674017811b8482 0x2af20a5c16b07aa 0x21c40d814b1496 0x12f44ae8073155a))) (q (q (w 0x7be0118ac312be 0xe7426385f10975 0x6e41ae8333066a 0x235c17681e30482) (w 0x51c00581ef0d52 0x21c40d814b157a 0x187c039816b0252 0xf541e9803302de)) (q (w 0x8c4ae8aad1586 0x2b2a039c95f097a 0x21fc59a8473015a 0x131c2f584bb0c26) (w 0x1bec560809b066a 0x42c0cd82ab0372 0xe3402d816b0482 0xcec039800900b2))))) (q (q (q (q (w 0x257430d83d307aa 0x2ab40118ac312be 0x5c456284bd02de 0x230451b40738066) (w 0x186c16784730642 0x141c5d440878c3e 0xbac305857f04b6 0x235c4c189d5157a)) (q (w 0x1aac3578129133a 0xc840b5887d0d52 0xaac2d385c11102 0x17ac2f28baf0572) (w 0x14b4560808710fe 0x206c0d881b70372 0x187c30d819b1876 0x257442287df10ea))) (q (q (w 0x2b140118ac312be 0x10b41f783d902e2 0x1cc1f98acb12ce 0x2b601984bd155a) (w 0x5cc12082130d25 0x8fc03983f30066 0x25745568ac3015a 0x52e4af84bd0046)) (q (w 0x253430c85f50609 0x14442d3854f17d2 0x275408e85df0afa 0xc8435686af117e) (w 0x52c43f82cf08e6 0x84c1298195038a 0x2b2c0568241047e 0x1cc1ec83f3098a)))) (q (q (q (w 0x5bc0b98171158a 0x8c561895d0066 0x12f443a87df108a 0x2ab44af861f0c36) (w 0x18403189fa8047 0x4b4068814c8067 0x1ce268859680c7 0x812056c5270b0d)) (q (w 0x18b4452414b832e 0x12ea108c62703df 0x54e26384cd02a6 0xcbe0f986370ced) (w 0xcc6008800d0d69 0xda6008800d0fa5 0x5a2189c3130fa5 0x1f3a1c2c0f5011e))) (q (q (w 0x1d5c1e043138626 0x6140c1823a8743 0x231a1e8c011001a 0xfa611e823b00a2) (w 0xda2209c37f106d 0x4c1e844378026 0x122c21c842887a3 0x29a436583c0889f)) (q (w 0x297a22ac3e306fe 0xfa222cc4a10e92 0x187422a44e18486 0x23c0c844558c3e) (w 0x23c0c2450d8112 0x90c11d823f03ee 0xd665b783588a2b 0x8ea29fc4d909f5)))))) (q (q (q (q (q (w 0x1bca2afc1d703a6 0x102459f461791be 0x31c15b46538d9a 0x9040fc8a1a8cf3) (w 0x1a6e2b48c168d27 0x59a34fc08f02d5 0x3d40788121125e 0xc3c1888aff01ee)) (q (w 0x75c0e9823881e3 0x303c0b8838481eb 0xc3c18688c51026 0x6dc12046d781e2) (w 0x1c460b881688db7 0x273a3acc6d701ee 0xf8c34748c18aca 0xcfc46088390a0a))) (q (q (w 0x8d441a8469105e 0x187415b819b0372 0x1a3e186882d107a 0x141441f869b1071) (w 0x29ac24184ef0942 0xf1436686cf0dde 0x20d4234882f067e 0x4a430f819b0372)) (q (w 0x20f4078807101ee 0x25441686d705b6 0x20dc1bf82b7061a 0x20b43d888310d1e) (w 0x31c09f80c90eee 0xb5c16d813d026e 0x1b5c07b8095010a 0x63c18680f10eb2)))) (q (q (q (w 0x1a3e3ac808f0112 0x7c5cd80df0245 0x3dc169861d02be 0x4f40a087cb0dae) (w 0xc4407889090276 0x1b5c07b87110d1e 0x1a3e047899a81bf 0x2d6407b808f0e21)) (q (w 0xda40a0899b0622 0x3c418680df0026 0x1b5c07b82d705a6 0x3c6047823e81bf) (w 0x11a2169c237056d 0x41c4cd869b8192 0x1d660dc80968daf 0xdac21485ef02a5))) (q (q (w 0x11ac1ad8333066a 0x24240dc8469001e 0x230636b8143020e 0x65c1718b0d12cd) (w 0x29c1f9846904a6 0x230457688b307d2 0x3c06f89090372 0x1440b4805900ae)) (q (w 0x23060e981070dae 0x231e3208c5b0bc9 0x15c46082411211 0x2a1a36bc6d700a2) (w 0x316c26385e50c22 0xb8c235835b16ee 0x106421180df1183 0x32c15b81d30842))))) (q (q (q (q (w 0x2244cd809508d2 0x23be36b890d020e 0x1632488cc5b0a5d 0xd401949399546) (w 0x26b404e809f0e66 0x15fc39887250c9a 0x24e441c83e30a0a 0x9ec16a883d1222)) (q (w 0x1c430f861d11de 0x1f44419882b015e 0x1ddc41680df0f2a 0x106441a87b1010a) (w 0x32c15b823503a6 0x2244cd809508d2 0x23be36b890d020e 0x11a23a4c7491455))) (q (q (w 0x6e415b89118196 0x5bc4774965820e 0x2244cd816512ca 0xc3408386d7121a) (w 0xa0c15b46d79212 0x37c48482e3036e 0x74c078890891df 0x41c477496583ae)) (q (w 0xda2477c6d712ca 0x6dc0478693061a 0x259447782d51212 0xda636b80090016) (w 0x70a36bc5630b11 0x8f411d808f03a6 0x25961bf83bc91df 0x269a1b4c3691205)))) (q (q (q (w 0x28a60b48167020a 0x4f461e4a3786d2 0x21404480149497 0x41c51b4015811e) (w 0xda4525801502d2 0xa0c14582fa946f 0x7f4527c0f505ba 0x414083815d134a)) (q (w 0x5451b836901be 0x2976017846a946f 0x269417c8a738482 0x5451b816b0282) (w 0x6dc08d49a586d2 0x5044d2811b9336 0xda400a8a3702d6 0x108414588c0802b))) (q (q (w 0x11a417d84190846 0xadc0e981b9046e 0x1dd2460c00b04e2 0x21446089a5861e) (w 0x4f407f816b012a 0x561b480df002a 0x11a251bc1050d3d 0x28dc0c28a8b81fe)) (q (w 0xb7a54ac36903fa 0x2b4c16e4abd81be 0x37c2e88abd1583 0x208255ec3690bea) (w 0x11544114ac3861e 0x2b0c187881b1052 0x11ac62d835b15e2 0xa3c03889a30bca))))))) (q (q (q (q (q (w 0x1f963f286f288ab 0xb7a56bc47f0676 0x37c2fa8abd08aa 0xda430081ff002a) (w 0x8dc15b809501fe 0x106406580ff02d6 0x28dc0c28a950846 0x266a00ac36903fa)) (q (w 0x266c4d34455820e 0x6dc15b49a7827a 0xda417c8014952b 0x23c187892e802b) (w 0x292c5148abd844e 0x41c34781689453 0x1a3c0a081648d1f 0xda45258a29020e))) (q (q (w 0x2244868a4e8d1f 0x29cc4d34a298282 0xa0c14582fb02ba 0x28a455e80f505ba) (w 0x37c1b480150d1e 0x266c04786da81eb 0x5451480f5020e 0x206a07ac0df06d2)) (q (w 0x2a2c07a468f861e 0x157c46082dc934f 0x269c06582fb0516 0x4f407f816b012a) (w 0xda406f801501ea 0x3d620c8338802b 0x5ac5ec8173012d 0x4f452581c11183)))) (q (q (q (w 0x269e0e9800b001e 0x10ec23584f50bc9 0x9c0e084690852 0x17ec30082f102d6) (w 0x266a514c1d305c6 0xbec0a08a4f94ba 0x41c06f89a71452 0xda400a88c5054e)) (q (w 0x50409e8a4e934f 0xda44d3828b05f6 0x5446282a7020e 0x1fc041899a934f) (w 0x77c1714083820e 0xd6c20084fb15e2 0x10ec21c846b098e 0x11a42148335066e))) (q (q (w 0x11aa514c0090116 0x28a44cd8a4f8052 0x2aa42ff860109be 0x2e4c04182b70506) (w 0xda406f8107134e 0x2432041c015118a 0xadc1b4808305ee 0x269c00a88c5020e)) (q (w 0x269e08384688107 0x292c13888c1142d 0x41c005800f027a 0xda400a88c5134e) (w 0x269e17a82b69183 0x5ac029899b004e 0x544628083020e 0x20c17c88c106d2))))) (q (q (q (q (w 0xa40b5401586d2 0x5aa1b4c46b0107 0x41404148c1812e 0x187c59083c48107) (w 0x28a652a885e942f 0x1e1a52ac5a91135 0x21f2539c78b0b52 0x2aac25d4a8b8b52)) (q (w 0x134440f4ae18992 0x187c3f2848295ff 0xbe617c82408fcb 0x2c364628abd02cd) (w 0x1eba590c30f103d 0xac17c4b29861e 0x2cce4628c0f02d2 0x2cfe25085f51051))) (q (q (w 0x231455e830f1665 0xc3c4144abd961a 0x2af409e8166961b 0xdfc32988d89667) (w 0xc3c40c881b104a 0x292c113861f0ca7 0x18044628b331346 0x2af42ff85fb1586)) (q (w 0x1b41d784ca91b3 0x2ec46c849702ae 0x2af409e800f02ca 0x1b64628b33010a) (w 0x2ee19983350975 0x2b0c34784a10ca5 0x2c342ff86010bf6 0x187c0368b290bea)))) (q (q (q (w 0x268c55e8a4b044e 0x1322036c8c51666 0x317418d41578176 0x94015823e875f) (w 0x15342fb84dc8057 0xcd459285ea8ca7 0x2c1246cc5e90ba2 0xb2616882c908ee)) (q (w 0x157c11f8053040d 0xb460eb81d30326 0x147a4d1c5050af5 0x162228fc3351546) (w 0xdfc0ad4abd8a3a 0x2a8c263415b897e 0x186414585e69587 0xdfc2414b058b96))) (q (w 0x132421e8ae0964b 0x2d1660984ea9667 0x10a425c800b06b5 0x18942a8841a973b) (w 0x8ac02282ec8837 0x2ea60f688c311ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,14429921343),(17,119861129502807),(21,96768768532615),(25,16616688715103144019930474951534026758),(27,9298140914430573641884),(38,87971467477131),(39,16712106089),(49,10478165015062468829203),(54,102816552321087),(57,13651113095330943262770),(65,118210855911559),(67,4464621029226829242393),(76,6899906536318566621334),(77,1049465171377447046),(80,8671005660219421343883),(84,38690090848697359949873208),(86,1121528814205796553),(93,1135028616763613340),(106,16980246728),(110,66498742218954119836795020),(111,12416393279),(120,96768768655495),(122,968389932053233811),(125,918844286824349742),(133,963870386017198219),(137,114906549256287),(141,463044889506038158310771900554),(142,113643491624267574021652505),(143,133604085973038),(165,837769048171569290),(168,584364524697841970863217410187),(169,9298140914430573641883),(170,121508115734677),(171,1135026966354985116),(172,11585037213481465929757),(173,38689574240771459292577806),(188,80273610948643),(192,194621209395299),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(204,194621209362531),(208,17115838850114959986196219847254360074),(213,13651113095330943262802),(215,10846928735012546469894),(223,8560329705972183711912),(224,1035923583082487942),(225,1035927981128999046),(231,15532626915213766344712),(243,24763949112),(247,138554572284028),(249,10994520702001000833034),(258,837765199746654346),(259,1053944578930204810),(260,1053944579064422538),(264,16913399937),(271,1310801),(295,131953275027600),(296,833265998702715032),(304,109412029912708484048576559),(306,11289668611578937106450),(307,11289920813158069854226),(315,837771247731761298),(316,1089973376486105234),(320,15385107005820423782420),(328,4722929494952654798910),(355,1035943925054292115),(356,170161290326087664951897333753144326504473),(360,1053944579802652841),(361,6752310067930112114831),(367,136351858475160),(368,38690238458685893739479096),(371,7505387856700126030729720984199195),(380,842269348727054478),(384,95663820357678),(393,6863008530825745580095),(407,1338782648789837784812605715595270),(408,8929034874177625145458),(418,12027664488512367419398),(422,968390481809039495),(426,15503908999),(428,69823804974949734867583110),(436,118207835979911),(439,1121528813870252208),(450,96218006102151),(451,12175328513094859710474),(452,69521315265630145689002184),(463,1630361895557636173),(464,12802463769505168965646),(471,4722645736836559159334),(488,810744701695393960),(500,792729753094414482),(519,12470404365078758055954),(520,2312442308819152052944432278290450),(521,8633913946059842347066),(525,37783101309060161110409278),(539,837768498281513018),(551,1089992620019769490),(554,968374534997622918),(556,38690238422652148850819101),(558,103367400751576146292432918),(566,968367938263400582),(603,139103053611165),(604,1089990971021230278),(609,1837520880809984078),(617,194620672491619),(618,175930249535544),(619,129204361674891),(621,15705358563),(622,16242229475),(623,16242262243),(624,8892118868581959295122),(645,20106703344301110340738612848971055138),(646,99517547561103),(650,1085463729074913426),(651,13282160193960348811304),(652,13282196222757367775272),(653,13282196226605859799080),(655,1135039612953878729),(658,1121523315976364201),(666,4650209049288385189583074884517069763633700946),(671,1094503917638443174),(674,824254399454986286),(687,101716571013289),(688,2271899778577775247328590166507564),(733,13724918087124272185396),(734,13724936103172250435636),(738,1914091971288039519),(745,73148498570860252624249006),(779,1562805702123634726),(784,237503102304318),(791,14351864145614343323654),(792,8486466158039661658246),(793,14647012050793696149510),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,37783396492987540009639992),(799,2454451368833296749082463522988054),(800,1121530463741853896),(801,1562783159517790234),(802,3547451),(803,132505916792992),(804,3350797),(805,3481873),(806,3547409),(807,3252501),(808,3449113),(809,1062978720112394410),(810,3547417),(812,3350811),(813,38689094629935189986885658),(814,3416349),(815,3514653),(816,3547421),(817,14647165183078376472610),(818,3187043),(819,2028384577127457100133599765872650),(820,96218006110347),(822,3285287),(823,3350823),(824,3219763),(825,14647165200672710262850),(828,824250001677009043),(829,4722645736836022190094),(832,3481903),(833,2744623),(834,3547439),(835,14942313105852063088706),(837,3350835),(838,80273610948675),(839,119858981978175),(840,2176963526167573512214),(841,6862977020473640075402),(844,3547447),(845,118207903088787),(846,4722789855323438268442),(847,96217603424391),(850,1711498159119638620),(851,1035908187906162790),(857,576522881690370110),(858,1089951383434608754),(859,2028448957264014187361744988487686),(860,1080944184179867760),(861,702641815480746012),(862,1116972981198831736),(863,15052993570294320398402),(864,247614002861602096447494873094),(867,1053922586415644778),(869,3023183),(872,4612208498113818263615),(873,3514703),(875,1139543212648366256),(876,3187027),(877,824254950485901447),(879,3947882487389488365582),(880,2810177),(882,3449175),(884,3514711),(886,29059186744),(887,3416411),(890,3514715),(892,38690090848697359413002296),(893,64685206127272410331078795),(894,3039567),(895,1508769654561849426),(898,9187559508836334305419),(900,2941263),(901,175930450862136),(904,10268885134),(907,1661887643309064234),(908,3416427),(909,264948790558054204299589271594),(912,2332744531810993868252225357930575),(913,1121528813870399686),(917,4722929494952654798907),(918,3039579),(921,100949106390483070995275783),(922,1616856045618741298),(923,3449203),(928,13761568335255637671942),(930,826976288808761382545797021775),(932,4722929499351238279224),(933,3088753),(934,38690238458685344117915710),(935,29059186750),(936,824256598411174023),(938,4722875446807511941176),(939,2842959),(940,571990564581816351695794421894),(943,4722789855323438333978),(944,3383667),(945,38690238458685343916343325),(946,230906032537662),(947,233105055793214),(948,1121529914053157077),(949,16308879423),(952,623996742093032377856596467912),(967,684627416971264024),(981,623996742093032377856596476104),(996,124806851911818),(997,783706608773414958),(999,819735405792378934),(1001,837749804301860922),(1002,11584965139944509423645),(1004,927821796849270862),(1006,963869287847886934),(1008,981864992377716826),(1010,227808473205825071900833038350),(1012,837771247530205330),(1014,810746350761476242),(1016,69521130771167260804972683),(1017,1085489020191482032),(1019,1135006073687965820),(1110,133605361377478),(1111,196819561537603),(1112,196819561537571),(1113,113813011112078),(1114,3383655),(1115,1445712661903589414),(1116,28714054498907519216566294),(1117,113811198787734),(1118,3547457),(1119,3449209),(1120,62266099870727869073277062),(1121,3383599),(1122,12215238719),(1123,9187577558973267239062),(1124,13872496542763753201752),(1125,190773858123838),(1126,227057741840443),(1127,227057741840446),(1128,38690090808160015501213752),(1129,1049465169229701254),(1130,36574286196931022469922886),(1131,3383611),(1132,623997044361407791257462669479),(1133,544999332492329016),(1134,3481959),(1135,1914086473058533414),(1136,1445689568400850982),(1137,166584602050616),(1138,4722789855323438333994),(1139,576512433309761578),(1140,9150666051479267770566),(1141,118211460325511),(1142,202868485767224),(1143,8486335539904828006570),(1144,14056963983500848717912),(1145,20335034430),(1146,8590704702),(1147,8590704699),(1148,1058448728514674830),(1149,576494840318345230),(1150,2596457948433337527001079985070094),(1151,1661862350514634790),(1152,4722645736836022222886),(1153,12483739711),(1154,11142315339769518088206),(1155,102266258841646),(1156,12483674175),(1157,10067517582),(1158,118209782169742),(1159,1396182408629731366),(1160,118209513701523),(1161,118211527385238),(1162,574470071142725062103885766746),(1163,427872754617073686),(1164,70375052918840),(1165,2629947),(1166,4722645738485893709866),(1167,20871364664),(1168,1044962122311065775),(1169,16174932128),(1170,14429659278),(1171,113811198836890),(1172,963850593868234838),(1173,819733752497750062),(1174,9297816617319285096494),(1175,6715272446999947296814),(1176,12655042961844489355320),(1177,21475885115),(1178,576529479028670523),(1179,3481935),(1180,132506722140336),(1181,16174882976),(1182,21476352062),(1183,3449143),(1184,209465555533880),(1185,38690238422652149119541277),(1186,3383643),(1187,3416379),(1188,3121499),(1189,21475885103),(1190,1135026967227105375),(1191,1134987379708313724),(1192,2028448957264014187371642338213922),(1193,116562259992780),(1194,16980238496),(1195,1040449725382910154),(1196,121510733422799),(1197,16980353224),(1198,981863339888590894),(1199,119861129502799),(1200,427872754080202766),(1201,1139528364207104091),(1202,100949253964441708053258310),(1203,14228791503),(1204,981902378725531702),(1205,3383607),(1206,15680308985535077670929),(1207,11843088949288446083094),(1208,9150269659933791535126),(1209,3383639),(1210,3088727),(1211,4722929484504274264120),(1212,1950092726666313742),(1213,2810191),(1214,792729753295634571),(1215,1117010367546572857),(1216,1040432131183337622),(1217,3416445),(1218,1121529910227468455),(1219,1445689569206222874),(1220,52230762151962),(1221,113810192154763),(1222,14315123807345938333762),(1223,27918336062),(1224,102815075868819),(1225,28723642430),(1226,120409073827982),(1227,120410952876179),(1228,78624410157102),(1229,824241204979908742),(1230,102814740168794),(1231,96217603424395),(1232,102816082477195),(1233,13577380165530571079783),(1234,100065222320144),(1235,842273747109200022),(1236,316950433453550337364429570077),(1237,576494840318312462),(1238,3383631),(1239,232760536037201907819716591638),(1240,284754622187009192525403045914),(1241,1139547611366039785),(1242,139104932995256),(1243,136353804197974),(1244,1135022013384884302),(1245,139104933011688),(1246,9187528005075795230806),(1247,2941271),(1248,34760122474550209836146710),(1249,1040432130981970062),(1250,316944992291134308760995618878),(1251,8929260079443331440723),(1252,842269899086741643),(1253,932347939015483531),(1254,118211795402899),(1255,9150670557827942449320),(1256,842274297670189203),(1257,842274297670213779),(1258,3481969),(1259,1135039063399211180),(1260,3383659),(1261,127007553347719),(1262,1860020734924242970),(1263,3505291234010257047581),(1264,3800457151938784780302),(1265,21475614776),(1266,3039553),(1267,132506721845357),(1268,9298244509318241452204),(1269,76171219020309195453202601),(1270,833263249520951440),(1271,4722929496600915460152),(1272,8486484158686758821927),(1273,13688060625574446301264),(1274,9187307281415926587500),(1275,427874403951722522),(1276,3122240455364105195389349438561857214248787978),(1277,2028404384168011861222355525255174),(1278,113643749955256794804297784),(1279,14430126233),(1280,6899865976430840930350),(1281,3416435),(1282,34760417784597621097512998),(1283,78621457113130),(1284,481937390890770446),(1285,3121521),(1286,936862532081139847),(1287,13651153631026661179442),(1288,15680214381902067785766),(1289,427872203720302614),(1290,69521315265629591570571398),(1291,227808473316528056540720521230),(1292,427872204525608982),(1293,8633913992245169733770),(1294,576529479565541438),(1295,4722929499351238279230),(1296,136349642858551),(1297,576494841123651610),(1298,427874403951656986),(1299,9150422825756194070571),(1300,9298248997517256466510),(1301,14020102025499160502364),(1302,10335928343),(1303,13208332681418425950255),(1304,316950433158366403935867363354),(1305,257522660594037598166517596182),(1306,1441222257623416887),(1307,118209245298823),(1308,96216797241383),(1309,4243179011357148635162),(1310,1360165706708410410),(1311,28455206974),(1312,3481963),(1313,103915594293390),(1314,96218677321870),(1315,11585073226335566356506),(1316,1103514963975757970),(1317,118210050654355),(1318,1085497268072218825),(1319,118207567487111),(1320,503637179181652529255754080857739783372866),(1321,2028463815567242959403672777801746),(1322,8929278042715825545322),(1323,14698537120),(1324,16175038671),(1325,113809252540462),(1326,118208708395143),(1327,14020102025498623565916),(1328,8117553797862142460051),(1329,8043744287073070301279),(1330,118211393167510),(1331,968387733030002838),(1332,13577380167729594327120),(1333,3449191),(1334,1040449725315760270),(1335,14832853192),(1336,114363102478511),(1337,9298248963432396005392),(1338,14698586320),(1339,1135044011537268957),(1340,9150670557827942711496),(1341,851282596235452572),(1342,2974031),(1343,2332732148481149351820365128089614),(1344,100616455241779),(1345,1116994424494465176),(1346,121510196510920),(1347,1135044011537268948),(1348,113643749955257344492765209),(1349,8929205985121787617370),(1350,16711065705),(1351,16711614569),(1352,113813011087535),(1353,132505044336838),(1354,824256600088952967),(1355,69519986937908557633470598),(1356,8486326530506415587462),(1357,16616688732438838669006218255830958086),(1358,1117012568180719711),(1359,8043708237934213775455),(1360,65894242622823140103864415),(1361,16174973137),(1362,981897980679020598),(1363,981897978665754648),(1364,1094477526070509718),(1365,1679520),(1366,119861130412127),(1367,136905573728361),(1368,7896134285344537362527),(1369,1053959974374162527),(1370,963883579619401744),(1371,963883581632667694),(1372,1080981572138434655),(1373,2332732148481149351820365128089626),(1374,1121528814205984944),(1375,8043744272225300602907),(1376,9187577528733475963032),(1377,16175038676),(1378,981902376712265752),(1379,14020102025498287890461),(1380,114852565058373787126030365),(1381,1080983771698561119),(1382,10335953035),(1383,113810192121995),(1384,12550611091),(1385,16712106153),(1386,13318846477486608433158),(1387,492728548786953075409384194062),(1388,2028466290842674116885172300431366),(1389,127007620407462),(1390,175930249560120),(1391,576522881690370107),(1392,1135026967093182620),(1393,316950432973840416405763801162),(1394,13356005721448725102666),(1395,2028466291749516060052333485178886),(1396,9298244509318241820880),(1397,264948790558054204299589312554),(1398,114363102093451),(1399,262466865186225991416331452422),(1400,136905574195431),(1401,4612231017210124419128),(1402,113809789468811),(1403,1121530463809020113),(1404,14430126215),(1405,114363102478471),(1406,8080637788415232950358),(1407,8486321992267675230262),(1408,1035946125889749192),(1409,8486466158589753508040),(1410,9335174027362191507637),(1411,8486331036855090659496),(1412,70730683825120790760251596),(1413,1941709),(1414,138550679928895),(1415,8634058125577939419334),(1416,13208413754460270772294),(1417,824256049930616982),(1418,950360688727310483),(1419,136904701657257),(1420,1044962122311065769),(1421,4612231017210124419097),(1422,8560329705974331457736),(1423,1711502557166149724),(1424,126456051843135),(1425,1135044010866073812),(1426,104576031423286146071388186),(1427,7302553858654636807934968194465862),(1428,100066027626524),(1429,9298244509318241714380),(1430,8486488680436583743688),(1431,118209178165311),(1432,14765260881),(1433,1135041810902810780),(1434,132506990485703),(1435,127008023134415),(1436,1121528814205984976),(1437,1612380482799722594),(1438,102816014876718),(1439,6899901989832951775261),(1440,100616052613262),(1441,8389378110),(1442,35063091988392191936053318),(1443,14430027929),(1444,828762948696940713),(1445,100616052523143),(1446,16711614581),(1447,133603012305043),(1448,75264524642109967228846280),(1449,76171514199766513923891408),(1450,16711065657),(1451,596758433233332617564522004536),(1452,810743601982406702),(1453,24361566270),(1454,8043618171440365387911),(1455,2596457948433337590067969590444111),(1456,17780534069267299817583672046115242063),(1457,8597015974656042729534),(1458,916177787583101432530488442964),(1459,14429634631),(1460,1012658830855501803807421095942),(1461,13318999609771288756258),(1462,2819502548305685706285523610517510),(1463,127008761258150),(1464,828762947153215635),(1465,14020102025498824941675),(1466,846785747288966696202599587919),(1467,1089990971021205705),(1468,1089998118048161993),(1469,13577380161131920351249),(1470,14430027911),(1471,9298280542511964954823),(1472,8929061901822569136274),(1473,8929264565456209068167),(1474,1121528814004502732),(1475,1121523315976560841),(1476,13651113095330338922551),(1477,9298280542513911357661),(1478,1135044011537342665),(1479,1139547610493149365),(1480,1135044011537080521),(1481,842273746773524627),(1482,136905506611381),(1483,14020646993490135195740),(1484,136904768413865),(1485,117109666349102),(1486,599232500292500700848365093064),(1487,1679563),(1488,76171514204273412018962632),(1489,132506990280785),(1490,9187523510829667762350),(1491,136905573720217),(1492,15237492524133038546955),(1493,1044962122311327951),(1494,13208386729564038815814),(1495,1139547611030405333),(1496,134704336044232),(1497,1139547611365736648),(1498,1089990971021189321),(1499,936862535503929483),(1500,13208413748962376736809),(1501,2434178864865468816033824912195636),(1502,114363102478351),(1503,1049453076279804105),(1504,1058460275534053515),(1505,133605092679827),(1506,9298244509318241714379),(1507,76171514199766512648708300),(1508,133605092409491),(1510,101167352135833),(1511,1135040712935071945),(1512,5111781311226121239404537135620296),(1513,121510196502728),(1514,14757656497436332810258),(1515,13208332681419164295238),(1516,127008023109779),(1517,1666466560019677234),(1518,4722888963654916128830),(1519,103367400751576146292432966),(1520,100616052621459),(1521,130873009199295553906008106),(1522,139104932528309),(1523,134705007132872),(1525,104575551798932480008347677),(1526,1139547610829095133),(1527,9335174030110232281289),(1528,139104932995280),(1529,116009685147786),(1530,10537353366),(1531,1116992766971658265),(1532,13577380161132188786705),(1533,14020102025498623320093),(1534,14832697501),(1535,13960282269),(1536,1085463729074946190),(1537,968373985577353270),(1538,8486322025257252274310),(1539,10537353358),(1540,12550643854),(1541,114363102445743),(1542,70730204160228680669446282),(1543,842273196279382070),(1544,4722834913862317703206),(1546,118210788909194),(1548,8892380097151891751054),(1549,25569255480),(1550,96218677100583),(1552,3800457151388491915278),(1553,4243179011357081280534),(1554,5571434676448194387993),(1555,98416425255046),(1556,70730204160225930346872970),(1557,8633913992245169840270),(1558,4722645736285662289942),(1559,579422437386256546727319519370),(1560,1040432681274695830),(1561,788210208669253766),(1562,1085495065357689003),(1563,532377088673105276788441964678),(1564,981902926401323098),(1567,5608490317826732245016),(1568,1040455773166624934),(1569,127007620407335),(1570,599232499111764944048062873734),(1571,13651113095329265180727),(1572,3800457151938784780310),(1573,108208048433037489554079782),(1574,93695994050526330485137446),(1575,127008023109782),(1576,38689574110155523683115046),(1577,936862535705018507),(1578,1630414672719790122),(1579,8486339975326613233703),(1580,1085497266998419606),(1581,128107534688406),(1583,32342566145363964701524006),(1584,770167767042555930),(1585,1121530460318908568),(1586,599232499111764944048062873743),(1587,127008760782983),(1588,113643749973274493660758072),(1589,72544183090869442272026638),(1590,963870935705796694),(1591,7896030706951422820438),(1592,101167352037514),(1594,76171219020321291960393870),(1595,1121528813870399654),(1596,1360178900847943722),(1597,72846267097940547285344390),(1598,1414162722278776874),(1601,9298249004114326233178),(1602,1053963823470960778),(1604,1139537714150498503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b25e5c1ed0a79 0xe441e94be98d06 0xc1c0cb83088723 0x18942a889f4860f) (w 0xd741d38b0e8613 0xc0c30c49f59606 0x256c52c4303896e 0x304e20489ae896f)) (q (w 0x1e52092c0df0249 0x1e4a60bc83d08e6 0x305260fc82708e6 0xdc42984c3b805e) (w 0x40c0db8030987b 0x19e45f04031811e 0xdc45f3467981fa 0x2f9e2668aab0992))) (q (q (w 0x14b262ec0cb04f1 0x100260cc3711832 0x131c639c335066e 0x320653b8a8718ff) (w 0x187c20486ff0e89 0x50c0c14c8789a2 0xa241584c8b827e 0x12a41c78494991b)) (q (w 0x119c1b68b00871f 0x3246029823a991f 0xad415880c304f1 0x32561ec84c69927) (w 0xcdc256856f0c31 0x30de0468c36992f 0x13b2648cc91047d 0x75411f4c99937e)))) (q (q (q (w 0x4f44cd4c9b83b6 0x3276083890d0282 0x327e04d8c1907a9 0x22ca63ac33318e9) (w 0x27a2650c333073a 0x3f44e84ca38a52 0x272604489c893a3 0xdfc2688617090d)) (q (w 0x4f40c146178c3e 0x329e0b58ca58282 0xa52654c30f1031 0x183406782550b4e) (w 0x251c4c1814d05d6 0x111401149478cba 0x113e064844e8047 0x24ca636c10718d9))) (q (q (w 0x18945344cab8c4e 0x1fb600987ec94d3 0x28aa1f8c3f10159 0x189452f4a2b8c46) (w 0x117625e845c94bf 0x1d12656c1f91801 0x12fc5ba4745897e 0x31be4868c6e96eb)) (q (w 0x26a2657c6291345 0xca420849a98c46 0x2e0e0058b828823 0x288a5ddc4e71775) (w 0x2461b4a23861a 0x28c63128a30986f 0xcba395c62d0e55 0x1874170432f82fa))))) (q (q (q (q (w 0x328e0c98ca285c3 0xe22575c4bf15d5 0x188c3b143898666 0x250e31289428ec7) (w 0x2b7a4f7c62713dd 0x12fc55d4adf8c4a 0x26be25e89ae9577 0x23ea5fdc62517f5)) (q (w 0xc3c61648fb8622 0x6860bd81a0985b 0x1162285c4e30a15 0x13045b044598c5a) (w 0x2d5e3158b5696c3 0x2f7a18ac31517c5 0x17cc5914bdf897a 0x288e3138a229647))) (q (q (w 0x27124a5c6271295 0x12f44d849c5897e 0x29fe2608a7e9363 0x23da5f1c0951851) (w 0x189c47348f78c4e 0x304e25e8c1291cf 0x23f2390c4c10e41 0x291464f48fd8c4a)) (q (w 0x15be10b856e9853 0x123e02c848f0739 0x301264fc1b71701 0x1c45164cb1869e) (w 0x32d651588269967 0x2d7265bc4d109d9 0x154c4a84b5d8012 0x13d44694cb98aaa)))) (q (q (q (w 0x85c1034cbb805e 0x15c210bc23b1922 0x1c0c0c045718666 0x32fe1bf8a7e997b) (w 0x2a42660cc8b02d5 0x266a63dca7118f6 0x244600a82b31222 0x70613c800b0381)) (q (w 0x330e431833f112d 0x14ba662c35b08d5 0x260c52f45718ae2 0x332609b8be0998f) (w 0x332e07e8275056d 0x2f8e5f18ca106b9 0x137a650c05707d1 0x2dbc2984ccd8a92))) (q (q (w 0x24c4230453189f6 0x187c30e833f0a0a 0x333e24b8b309263 0x334644b85051155) (w 0x334e07e8b7117c1 0xcdc21c8401098d 0x3dc0b24cd5866a 0x14665b5851899af)) (q (w 0x60a5b5c4df09f1 0x30ca66ccc71036e 0x179a66dc0fd0206 0x2144854cdd8526) (w 0x28360498a0c9217 0x229a66fcc270561 0x30ca670c8930a0a 0x40c1574ce38026)))))) (q (q (q (q (q (w 0xd6428042af836e 0x22ec07e8b7086b3 0x2dc604a8cd919b6 0x21ca292c52504a5) (w 0x29c2672c86f0b52 0x339e27d83590b0a 0xaca674c37f0a81 0x169c2d24ceb802a)) (q (w 0xd5c01f803099db 0x33be21d8468807f 0xf2678c1f90475 0x14145bd403d86ea) (w 0x1b0623a86c086eb 0x892164c4750591 0x622035c56d00d6 0x89600680110026))) (q (q (w 0x60a2b6c2690fd9 0x10ec2e84cf38026 0x1e1c1f1885e99eb 0x22942d488a099ef) (w 0x20942d4882699f3 0x33f621e8ba099f7 0x2efe2968371177d 0x53406880d30065)) (q (w 0x260c5cb4033829e 0x297c5058a68972f 0x33fe4ea8a689417 0x137a680c02d0569) (w 0x34162808d038bfe 0xad2683c47308b9 0x17aa684c027004a 0x9a42e84d0b86e2)))) (q (q (q (w 0x3041594d0d84e6 0x2d82687c27105f6 0x15c44f44d118812 0x27a608082b28ae3) (w 0x1d32689c1b90561 0x41c618474d8c46 0x286c02d8ce69a2b 0xd6404a89c3047e)) (q (w 0x339e26f8b830372 0x1e3a68bc25f0541 0xf3c1ea88eb00aa 0x34662358467018a) (w 0x346e16a82d90449 0x256421c8b371589 0x2f643c74d1d92ce 0x276c1a783d50116))) (q (q (w 0x12341e749db9a3a 0xce41a4c3491a3f 0x2b1425384a91a43 0x1e824edcd1d13b6) (w 0x161c32987a30aa2 0x1aac4c1860f0a9e 0x1c447d831f03c6 0xf3c1e9879106da)) (q (w 0x186c24b848d14e2 0x129c19c89db0c3e 0x347625587a90952 0x22d4275833b1a31) (w 0x29dc281831f0d52 0x187c30d859109a2 0x2b1430289db0f3e 0x17ec3ca4d199a3a))))) (q (q (q (q (w 0xc7c35488d702b2 0x30da691c61f0c36 0xe9c247839d121a 0x348c3c8809514e2) (w 0x1e342998d190f4a 0x1e7456284cd02de 0x30fc2344d199a3a 0x1532691cbd3072a)) (q (w 0x1aac0f189830d4a 0x1e44038894b11f6 0x13746918a7107a6 0x34643d088eb0bee) (w 0x125c266816f0176 0x2b1401189db0c36 0x1e32352c6051a3a 0xce43d284b30ec6))) (q (q (w 0x1e3c23489cd0846 0xf4c1a3808b187e 0x1e74011861f079e 0x1a943d38ac511d6) (w 0x30fc5324d199a3a 0x23ac68c83951a46 0x348e68e8ac50046 0x16a4692ca2113dd)) (q (w 0x1dc44a187a29a4f 0x276c3c680bb1a32 0x1a9469187a10c0a 0x1332352cd1d0f3a) (w 0x11aa352c6a502de 0xd1c4aa83d502c2 0x1a943d4877192b6 0x1aca352cd1d158a)))) (q (q (q (w 0x1414359c61f0c36 0x1e8c21e86410f4e 0xf641f783f312ce 0x1a964ed879f0d4a) (w 0x1e9a4edcd270f4d 0x125c1b68a77143e 0x129c19c861f0c36 0x1e9425587a90952)) (q (w 0x13043cd8aa7083e 0x276a68cc6a50f32 0xf8c35949db8c3e 0x2a1c5c685030f46) (w 0x30fc566876d13b6 0x11ac08381050f26 0x122c20f87a51a32 0x12ac3d484a70672))) (q (q (w 0x13043cd8aa70952 0x122e24b86a50f32 0x17ac2d382b913dd 0x17e43d249db8bca) (w 0x1e9c30f8d250b52 0xdb4083879313b6 0x1ea4245846708d2 0x12a4255879b0672)) (q (w 0x1e6455384c1094e 0x122e24b861f0d4a 0x4c008800d0d8d 0x4c00681848d4b) (w 0x4400687d8987f 0x241c1804d198026 0x34462688d10920f 0x20d44188cbf105d))))))) (q (q (q (q (q (q (w 0x204a65fc8371076 0x1a5268ec30d062e 0x6a412f829f1422 0x2a1457c429f862e) (w 0x2a1612f88369423 0x28ca691c07b10bd 0xc346264a338352 0x30ee0048c3a989b)) (q (w 0x44009800d0d4d 0xcc600983309a4b 0x1a0e11586830781 0x349e41381a91129) (w 0x1d7a456c36b1159 0x23b4657475f861a 0x2c412e82a491db 0xed42b94d29861a))) (q (q (w 0x15ce2048c46876b 0x99c2dd868b0e85 0x16c40c5426784fa 0x18dc43481a500e6) (w 0x2c402481e90a02 0x28ec174819b003a 0x21bc12f8c4d1a2e 0x130442188670fb6)) (q (w 0x25ac46b8761119e 0x1a2e313831d0d52 0x2adc047835906bd 0x38c09481ed02d6) (w 0x345c17582e90336 0x25ac46b88cf189a 0xedc18e868b0d52 0x1a2e12f8627061a)))) (q (q (q (w 0x5c42f48be70bd5 0xafc4bf8be78f36 0x21bc3458c478572 0x28c01d468b852e) (w 0x12c0a8403b86e6 0xdfc447405380a6 0x28e1e183c1067e 0x241441081a9111d)) (q (w 0x7bc18d4151845a 0x184459941ef89aa 0x189c4bb4b338992 0x18b431588a292ef) (w 0x20842fb88249a57 0x34be16089189a5b 0x2724698c9d119b1 0x34d66488c709a67))) (q (q (w 0x133269bc33f0785 0x65c5414d3982e2 0x190e32184829507 0x34ee3ae88bd1955) (w 0x5a269ecc6d02c9 0x145a69fc0f7012a 0x16446494d41833a 0x13ec64d85309a87)) (q (w 0x21bc6728b889a8b 0x11ec2178a529a8f 0x294e042816688f7 0x29425f9c39317e5) (w 0xe4c1e94a518ec2 0x2f3606f8bcc9a93 0x179a169c2d318dd 0x90c3ee45e78a3a))))) (q (q (q (q (w 0x2cd41ea4d4b848a 0x140c4f34d4d94f2 0x353e207859a93cf 0x182a6a8c3f50999) (w 0x125c52c4d539282 0x181467289ef1aab 0x4a46038abe9aaf 0x356e09488ba9ab3)) (q (w 0x235c68b82eb01c6 0x357612f830d12d6 0x5aa6afc3f31a71 0x189c48c4d618252) (w 0x2f9e15f8be69ac7 0x359604a8aad119d 0xfcc2a78b570b75 0x18343078435021e))) (q (q (w 0x12840a6874310da 0x3a43db86391592 0x1c440b4879b02de 0x9040cd82a301c6) (w 0x78c0f8825704ba 0x2ab46ac8a2505d6 0x21943ed8843119e 0x197435488d712d6)) (q (w 0x189c18e86ab1306 0xc743548d65061a 0x311c3138819061a 0x21ac2fc85911032) (w 0x1a2a2ddc82f0bee 0x2ab42fe886b09be 0x1aa46ae885312ee 0x21bc313830d063a)))) (q (q (q (w 0x20bc2dd8819188e 0xe261f583888b77 0x2c7a345cabf0ebd 0x17bc4394ac9892e) (w 0x23344174b1f8b76 0x20bc49986a9188f 0x359618686209abb 0x16f2469c02711a5)) (q (w 0x2c7c43745bd8862 0x359e40c882f04be 0x261a4b7c96f0631 0x149c49c4987861a) (w 0x258c6b2882e9273 0x21cc0b685f310ca 0x20bc186874f0b76 0x97c2f7886e9acb))) (q (q (w 0xbac0948bf49ad3 0xc3415080e3061a 0x25ac46b8819105e 0x1e6c15f831d0d52) (w 0x20bc1868d671aca 0x5bc2644d659032 0x291e1868a469acf 0x2afa6b5c1710991)) (q (w 0x35b64378a470be6 0x235c2dd8873163e 0x206415f83190d52 0x359c6b5879b061a) (w 0x17bc6b64b1f905e 0x17cc5564d6d91ae 0x35c612f875e9adf 0x35944998d6d0d51)))))) (q (q (q (q (q (w 0x16ec4398819105e 0x12b45518bee9acb 0x21c44368bef92b6 0x21cc6b2862b0c5a) (w 0xb422ddcb1f0b76 0x291a36bc1df0dae 0x23dc4394b1f8c8a 0x34a43af4d65905e)) (q (w 0xc34310869904ba 0x79403e89fa9a53 0x8b415e82bb03d6 0x188434289770452) (w 0x189c0d48d29061a 0x25dc14c822880fb 0xc3431386210d0a 0x6045dc429991ce))) (q (q (w 0x18bc31b86350e02 0xa8c0f581e50032 0x230c4b588b50452 0x1aa412f825704ba) (w 0xc3426a83af0cf6 0x18e2473c1a90c4e 0x69c058870303d6 0x345c52384d305d2)) (q (w 0x21bc6a3825f189a 0x17dc18687db1086 0x1aa44b588d70ec2 0x219c3ed88e709aa) (w 0x21c44bf85331086 0x20642dd880110e6 0x238426a48e7905e 0xec419c4d47861a)))) (q (q (q (w 0x21cc0d48d469adb 0x2f2a6b9c86b03da 0x18d438085590332 0x97c12e862f0c6e) (w 0x27645d482e918fa 0x1aa40d3819d11ae 0x7b418684d51a8e 0x239c4358d730333)) (q (w 0x1f6c433884312fe 0x16ec43988011032 0xeec1a248e7905e 0x60427684f10a1e) (w 0x18e431a87010d86 0xa8c00c862f0c6e 0x95c12e896b116a 0x1aa40f581e504be))) (q (q (w 0x13546a383af0cf6 0x6a4313830d12ee 0x18dc03b877c8303 0x214c116818b1aa2) (w 0x1f434281eb03ca 0x210c3108d290532 0x189c18687db10ce 0x2e5c33e407d8352)) (q (w 0x2ab214cc30d0452 0x13346af8aa3094e 0x1aca1a2c1710992 0xf644b3843d155e) (w 0x129c68583388777 0xd1443683bb155a 0x2aac26684c900fa 0xaec15f879b02e2))))) (q (q (q (q (w 0x210c0c082b9057a 0x14cc43987db10ce 0x133c2d38b8880fb 0x17dc5d285e510de) (w 0x21ba0c0c8190a3a 0xba412f82bd8bee 0x1aa446b8819061a 0x16c42cb434589aa)) (q (w 0x18dc381818b09a6 0x69c0ce80b10c72 0x97c1868c4d1a2e 0x7942fb886f148e) (w 0x235c3b0834503d6 0x210c26a86a912d6 0x14cc40c87db10ce 0xeee15c8be6868b))) (q (q (w 0x21cc40c807d068a 0x132424b829880fb 0xae415f879b02e2 0x66214cc6271a8e) (w 0x7b414c81a90776 0x210c473807d10d6 0x200440c87db10ce 0x1f641788730b76)) (q (w 0x235c3a98d551455 0x2a6a0ccc30d05d2 0x7940f581a7033a 0xc340f688e48533) (w 0x18e465e8bb8868b 0x13321ddc25d1536 0x143e26484af12ce 0x1f2361c0190459)))) (q (q (q (w 0x16f42cd48e58bde 0x1d0c26985bd8b2e 0x18d631a863b0cca 0x62c26985ad0b2d) (w 0x1b0c15148e78e02 0x230c4b588b50776 0x240435481eb03ca 0x1f6c43388430636)) (q (w 0x31440d4862b061a 0xeee0d4862b061a 0xeea361c30d075d 0x6a431586c304be) (w 0x20646b4807c8777 0x239c15e4901905e 0x2c40f581e50c6e 0x1d8415082eb05d2))) (q (q (w 0xc6c354896b11ae 0x1f6c433884310d6 0x6740d383bb061a 0x247215ec62b0d86) (w 0xc3448082bd03da 0x2004438897f0c56 0xaf641788190b76 0xeee556816f0c8d)) (q (w 0x166c2d9847d081d 0x1c0436e84d30b2e 0x79431b86390c6a 0xba405881ed03d6) (w 0x1d844678d17148e 0x69c0ce896b11ae 0xc6c1d786a90352 0x13220f2c25f061a)))))))) (q (q (q (q (q (q (q (w 0xebe49d81eb92b6 0x604435447d82e2 0xba40d481ed10d2 0x25ac46b8761189a) (w 0x18b443683190d52 0x1f6c433884303ca 0x20042ea8605061a 0x1a2a0c0c81904be)) (q (w 0x12d4255862d155a 0x255423e84c910da 0x60415f879b02e2 0x20bc472886f04be) (w 0xaf403e85bb1032 0x6060f18a2280fb 0x79616a82d90fb9 0x162c2c6856b1709))) (q (q (w 0x11f60f688fa857b 0x309a2b5c1ed05d1 0x30c41588c910056 0x91436b45b38372) (w 0x18d6268859a8b77 0x191e64882070475 0x8a2345c1df1631 0x17f455f46c391e6)) (q (w 0xa2c15846d7905e 0x6044e14701850a 0x60603e882f1ab2 0x11e43b183bb0f6d) (w 0xeec2fe88648777 0x21bc438882f061a 0x260c51584970bee 0x17dc43788710d56)))) (q (q (q (w 0x2ab40b88d3e8777 0xb3c3cd85fd119f 0x189c18683bb063a 0xeee03e8871105e) (w 0xb2426481710f35 0x182c46485dd092e 0x1ab44c188bf1456 0x1f6c43388430d56)) (q (w 0xeec4368cab0a0a 0x189c2fb886f19ca 0x3594438882f10e6 0x2f3c5e842c990d2) (w 0xeee2fc8aad07e6 0x11ec27583650bb5 0x96c1cf85590a16 0x28ac305842f0172))) (q (q (w 0x260c45f81ab00e6 0x1ab445a89d90ec2 0x32ac26886a90d56 0xd964378ce50173) (w 0x1f6c43388430776 0x21c441788730c4e 0xb2443588691aca 0x1e6c16788ec8777)) (q (w 0x20bc313830d119e 0x17e41b2442f80fa 0xeec4368551085e 0x210c43482c910d6) (w 0x21cc31387db10ce 0x20046b28871105e 0x31bc09b87b68593 0x25426b84a11252))))) (q (q (q (q (w 0x21945568a2b1706 0x6e42fb85fd10de 0xb3c630436580fa 0x2543cd8d591386) (w 0x1f44178aad119e 0x1544673886c8777 0xeec2fc8ce50c16 0x1aac4c1836510d6)) (q (w 0x20046b282c91956 0x20bc439862700fa 0x1c447d42c990e2 0x20bc31385f91ab2) (w 0xeee0f68a2286cb 0x21ac0f683651445 0xb2441788730bee 0x10be69d860a86cb))) (q (q (w 0x21943b18d670f6d 0xc344388a1f092e 0x20bc43985fd0c4e 0x2e2472c36510de) (w 0x189c3ed88671086 0xe4c50383d28173 0x1e6c0de80f31252 0xb3c12a82b10566)) (q (w 0xfcc6ab81990572 0x1f4437882f061a 0xc344708caa8333 0x2e0c1ac819b11c3) (w 0x7b426f86030332 0x239443580b910d2 0x35941b2886f19ca 0x20bc43988710592)))) (q (q (q (w 0x154421740b980fa 0x239443580b910da 0x189c438836519ca 0x121205cc82f10e6) (w 0x1f541bc860d0b26 0x25144c186310942 0x1aac0db87b711ae 0xc74349816f0d52)) (q (w 0x298c15c81e502d2 0x189c18680a116e2 0x21942fb886f10e6 0x17f455680951ab2) (w 0x20bc03e80b91aca 0x17f455680950302 0x143a0c0c8731aca 0x1dc33d419982de))) (q (q (w 0x35c165819f00ce 0x1b2432786630c92 0x121457783870d8a 0xe8c021820f0b26) (w 0x183c12d8263086a 0x5340a78a230c1a 0x1edc36b84a10faa 0x251432e89830332)) (q (w 0x32ac35486ab11ae 0x17f44328aad12be 0x1f6c43385f710de 0x20bc4398627061a) (w 0x35940c088010a66 0x19e546860a8087 0x35640b780891a79 0x1f44178129157e)))))) (q (q (q (q (q (w 0x6062818b3a81af 0x534306843504cd 0x19744c182eb00c6 0xc3435486ab11ae) (w 0x16443db8cab0942 0x180c06b81990f36 0xa5c4328aad119e 0x175441788730c4e)) (q (w 0x1f405c8d650086 0x31bc0818a14833f 0x131a12dc0951176 0x17ac2c285e91592) (w 0x29a2133c24303ca 0x1aa44ec8ae50772 0xaf2164c6af13aa 0xe6c53042bd94ea))) (q (q (w 0x2244be43659252 0xfe4253803f06ca 0x2e3415e8aa307fe 0x96c2fc82db03ca) (w 0x2a3c276403f9946 0x99c01f8d350336 0x96c42982c910da 0x260c35488b510e6)) (q (w 0x21ac43484d10d56 0xfe03e85f910de 0x50c6368c9f1251 0xfa12dc07d027e) (w 0x17e412d88730c4e 0x31bc0b98704807f 0x339c1ac809515fa 0x96c26f81b91706)))) (q (q (q (w 0x32aa12dc07d0bf2 0x21cc0cf825b007e 0x359402180b9105e 0x66455f8a22807f) (w 0x1ec26140b9955a 0x2b34131877d0c72 0x6c46b8c6f05d2 0x1aa40948071008a)) (q (w 0x288c47d88e110de 0x2e423c85f91956 0x359401f880103da 0x21cc313804310d6) (w 0x20bc18687db1086 0xfcc6a6401b80fa 0x1aa43158932807f 0x20bc438862b119a))) (q (q (w 0x11604a89c28087 0x352c3ee85690b11 0x13442768503171e 0x66c0dc81b110d2) (w 0xadc0448c6c8173 0xbac0f182550482 0x21bc05c80d705da 0x235c03e830d0bde)) (q (w 0x17c4435882f116a 0x1c46ac40b98036 0x20040f6890505da 0x311c316886d0172) (w 0x20bc18685f110d6 0x235c46180430036 0x26d205cc01b0be6 0xc3418c886d0572))))) (q (q (q (q (w 0x10c05c86a9105e 0x10e6ae862d0036 0x2e62b481e51369 0xfa0cfc1b11925) (w 0x17cc5568ce7012a 0xfe03e85ef0be2 0x22d41768a3909d9 0xc3418e86a911ae)) (q (w 0x270c434850509a2 0x1aa446b82ed03c6 0x2543cd82cf063a 0x21ac55688cf01ae) (w 0x20bc18685f10be6 0x17bc43788710c36 0x10c01f886d00fa 0x35644ee403f8036))) (q (q (w 0x23ec49980710d52 0x7960f6861b061a 0x21aa12dc17112c5 0x6c41781e50be2) (w 0x17cc01f88010086 0x184c52c403f8036 0x270c4d1886884cf 0x235c4ea82ed03c6)) (q (w 0xc3418e86a90d5e 0x99c436807d105e 0xb3c01f854f0c36 0x6c432825b0f36) (w 0x2ab404a80d710e2 0x79443540d78086 0x31e427d42678ac6 0x21ac26f850303da)))) (q (q (q (w 0x230c4ea85f10af6 0xc8443486a90d5e 0x2004133886d11da 0x17bc3cd82cf01ae) (w 0x20bc186886504b6 0x21c4021861b0036 0x6c2f9803f0a9e 0x2e41f884b6807f)) (q (w 0x2ab400d807d007e 0x2ebc4b340b98086 0x1344278833b1816 0x270c12088690336) (w 0x235c45a82ed03c6 0x24cc40086a9012a 0x21bc43580b903ca 0x6642f785f1157e))) (q (q (w 0x6c417830d155a 0x1f401f80430c36 0x23ea00dc01b0be6 0x33fc357403f80f6) (w 0x1f0c2d487c68087 0xc9419484628173 0x66619f8a2e81af 0x34320f2c0930481)) (q (w 0x2fdc3c9425b887a 0xc443c842679442 0xd96165818a8593 0x1fb21c3c011187d) (w 0xac2124c2490496 0x2dd4403424b8306 0xee640187ff101a 0xca442289c51095))))))) (q (q (q (q (q (q (w 0x215409987b4885f 0x6d60da8c92896f 0xc840cd82b90569 0x14742f544c3845a) (w 0x92e0c3824a8a1f 0xd6a2b1ca271139 0x195c09a45938012 0xdfc3df46338c66)) (q (w 0x216c2a8885c8c93 0x1ed417e8d188c9f 0x198e18889aa8caf 0x4400680130d71) (w 0x15ce2d385728cf7 0x21d43ef884512a1 0x1b264ec85408d8b 0x1b5e19f84d11409))) (q (q (w 0xe1a3edc1ed18a9 0x56443f47dd8426 0x56641e889d0f8a 0x2262467c4b71059) (w 0x1f82470c83903da 0x4e0098011001a 0x1dfa472c2d517c9 0x8b4473c85500f6)) (q (w 0x21c4672860c91db 0x119428048f390e6 0xde424a49018556 0x20fc0f6889e923b) (w 0x2de45f9895692bf 0x2eac4748c3d166e 0x266a474c531069e 0x6d24b1cb81037a)))) (q (q (q (w 0x154413041b5832a 0x2cdc21d84b884c3 0x346794977869e 0x33bc2e7497d8022) (w 0x236646c8c9292ff 0x70658381c11925 0x295220dc5050835 0x16a45b949a38aa2)) (q (w 0x224444b8893111e 0x277652f887a9357 0x2f824c5c1391315 0xc344684a05827e) (w 0x1af43e986b90a0a 0x32446048d18d4e 0x11a45c1896317b2 0x1ec43048c1820e))) (q (q (w 0x348c3c349638f12 0x123e1d3848e940f 0xea01ec1e10079 0x88c1da401f803e) (w 0x7860838cea8077 0xbb2111c30d05d5 0xc3417442eb861a 0xbb618687d485d3)) (q (w 0x34da1dac30d1209 0x12fc4b247d58982 0x25963168b7a920b 0xc8236fc30d0dbd) (w 0x41c4884a1f8622 0x146627185189223 0x23f20bec17d0ccd 0x13942b04667861a))))) (q (q (q (q (w 0x190e18686428ac3 0x24e20f7c30d03dd 0xca423d48fd866a 0xa660bf829888f7) (w 0x54249cc3111469 0xc5c5194151861a 0x28e25e80a2862f 0x2a6a25ec30f1a5d)) (q (w 0xc3434e417f82fe 0x251e18689468d3b 0x345a513c62d063d 0x12fc5924a2f861a) (w 0x15ae186856a9467 0x12f249cc62b1271 0x3f40c244bd8c56 0x28a44644a358206))) (q (q (w 0x61a51cc85d10b2 0x297464e4a558116 0x21ea53ac10702be 0x31742344a8d995e) (w 0x4cc3df4a9b8566 0x266a3afc3450ebe 0x5a40288cd31a12 0x14d255fc10702ca)) (q (w 0x1f5229ac6ef1406 0x131a564cb7b0d96 0x125c64a4aef8956 0x2c66534883695fb) (w 0x1f1a592cc17105d 0x12843d84b3b8266 0xcfc43b4b719062 0x2e161f187d496e7)))) (q (q (q (w 0x2b22333c3e30ccd 0x20b4282807b07c6 0x20f441c8777106a 0x35c4214ac9905e) (w 0x2e26252860e81af 0xd161a2875f10f1 0x16a4657874b1191 0x6e4298475f8aa2)) (q (w 0x1e0038bd49193 0x13442a88717195d 0x1e7c3d287a90e2f 0x21bc38b8868971f) (w 0x1c5e5c7847310e6 0x2e3e43484730f3d 0x20e441a84730ebd 0x1e54417883f1076))) (q (q (w 0x15c44e7475f906e 0x182c25080b88ae3 0x20be3058a8b0c1e 0x2e224e7c08d0141) (w 0x7543234a8b8aae 0x177408a85da8c8f 0x1ca432688bf013e 0x4561f18b7b0e62)) (q (w 0x33640db80891939 0x78400a8271056a 0x352436345db820e 0x15fc2a8864f07b2) (w 0x1ca62828caf16f6 0xe7c21985b112a1 0x16921cfc60f0c16 0xde42a6443384aa)))))) (q (q (q (q (q (w 0x55c45684cc8b63 0x67e0ca819e82af 0x310462781d511d1 0x100c48e41d59756) (w 0x2476250885491d3 0x21fa4a8c4a11455 0x2c1a546c877151a 0x6dc6454b079692)) (q (w 0x2e260f182e89693 0x1a0a5cbc0d30501 0x9c44f4468386fe 0x2e9600a8abe93d3) (w 0x32425d4c1f5070d 0x4044cb4bab8362 0x2ee607e8b92932f 0x2f2e13881011531))) (q (q (w 0x194c1e9821d13ad 0x8041ca808d047a 0x27444d086b8811b 0x2f46188880a979f) (w 0x2f5615b80cb1701 0x2a5e1388a971725 0x2f9609e813b0d75 0x2f9e09f8c6d1335)) (q (w 0x22ea5f9c0891219 0x5b466b4bf781fa 0x305e19f885e82db 0x30c621483351989) (w 0x2eda1f6c3ed00dd 0x66c46f4bb780b6 0x30fe204863491bf 0x11742308c171125)))) (q (q (q (w 0x30c66188468982f 0x29e25d5c2451755 0xf3c19983a98752 0xb3c5444c47961e) (w 0x9140d8823a98a3 0x31760b08cda98ab 0xe6a58ac0cb1629 0x2632630c99f1176)) (q (w 0x104213862f085a 0x1443184c79801e 0x50c5f34c7d80b2 0xf241cc4be7888a) (w 0x2e040128a1a9917 0x242fc86010bfa 0x180400d4c938016 0x124e24983d6992b))) (q (q (w 0x124a035c30700d5 0x2440058b81005e 0x2aca249c5f90206 0x20b436181ed0bfa) (w 0x2e0400d819b0982 0x40c005861f0c36 0x328e2fc8493156e 0x6c26089891059)) (q (w 0x328c0db82b704aa 0x124e09484930206 0x1abc4c180670b89 0x186c2a8831f0d56) (w 0x180424940678c3e 0x42424884688927 0x30341eb44918926 0xbdc15b8493805e))))) (q (q (q (q (w 0x24400d85c58bfe 0x8c0048aad14c6 0x5bc0b449898922 0x298e0058009028e) (w 0xa453182f7056d 0x2624084846b005e 0x17e45c044918922 0x2c081816b004e)) (q (w 0x9542b540278922 0x66c35482b711ae 0x187c30d86c3063e 0x1804013498983da) (w 0x2ab40488c6e804f 0x9c01184910012 0x11ac0148c6e94c7 0x9c0118a630212))) (q (q (w 0x109a013c0090922 0x246c175410999aa 0x1e840438898884f 0x1e52248c89d111e) (w 0x20f441c8835010e 0x21c3d44a639312 0x11345a24c0d9156 0x75c5d44447888e)) (q (w 0x20fa226c23f0482 0x281c50449f793ee 0x20425d4c83b1136 0x130a579c80d15e6) (w 0x1782261c8bd0d0a 0x22d445f84eb0d82 0xf941f386a90d5a 0x186c282875513c6)))) (q (q (q (w 0xd321f2c2cf0c3e 0xd3657c846b082e 0x1b0643b84bf10b1 0x328e43d84bf10b9) (w 0x320a657c4bf0efd 0x283a641ca29097e 0x246c17449e593ca 0x117a48dc1ed1266)) (q (w 0xb3c23983210dc2 0x2bd2370c61f0c36 0x2546194cbd8286 0x8c2fd801a998b) (w 0x11944b383ce99a7 0xb3c3aa4465882e 0x33ae30f861b0a0a 0x334a677c5c10c81))) (q (q (w 0x11a2679c5f9020e 0x227267fc967082e 0x2a0a68bc83d1312 0x15c11e8253118e) (w 0x242c4cf82d10e22 0x167454c82b30112 0x266c2fd85f70b46 0x334c67984690846)) (q (w 0x11a2463c0270bf2 0x6aa07aca6501ea 0xb3c4f74cf38806 0x259c06a4d238c3e) (w 0x12246474d29975e 0x34d61ec8cea9a5f 0x186c2a889f30355 0x21e043879893e7))))))))) (q (q (q (q (q (q (q (q (w 0x218269bc4c10f31 0x34f64388d3b8982 0x92c15b80f705c5 0x6440c68183030e) (w 0xf6422989f28497 0x1344263844711aa 0x1a9c35a85a90a0a 0x1ae449486bd0d8e)) (q (w 0xf242634453929e 0x2fdc0b582c7092a 0x285246ac0fd027e 0x235422989f38116) (w 0x231c2f985fd004e 0x134422388f088a7 0x16a42a886090a0a 0x1af436386a70d6a))) (q (q (w 0x186c4a786b91252 0x1d7c23e8af2888f 0x187c30d8473059e 0x122c2488a63101e) (w 0x3f450281710036 0x1c40458095088e 0x125c300848d0c62 0x231c01385fd08a6)) (q (w 0x265c4cd44478be6 0x111c229c107197a 0x21c4304447804e 0x452043c4c110b2) (w 0x214c3cd850519ca 0x2ad4043886910e2 0x5ac0b8817300e2 0x186c07e813f140a)))) (q (q (q (w 0x111c55c85f3118e 0x3dc0438c94822b 0x2ac40a18ab902d6 0x21e2238027022a) (w 0x1c5c4d583751471 0x34f45598ab90c36 0x230c4c188bf0e4a 0x7b41da867d0cfe)) (q (w 0x2b246228ab301ee 0x2243008ab70bfa 0x2b3455a808700e2 0x186c08a8ab10286) (w 0x111c2f988c7004e 0x2fcc3008c44810f 0x2f9c23484210496 0x231c0138087020e))) (q (q (w 0x1ae403386c6810f 0x17f42f98027129e 0x45601389f3010e 0x1a9421b89d904c1) (w 0x1fdc1988d2516b2 0xe24190806b0d52 0x236463582b905b2 0x824127826b00e2)) (q (w 0x2a640b5816f02e6 0x4fc5028bf7152e 0x186c08a800f01fa 0x17cc46380270c3e) (w 0x9c22980870bfa 0x4565c8840080d7 0x218c416864f1269 0x131c24b801b0982))))) (q (q (q (q (w 0xe3c30085fd022a 0x2ac40a18acd0212 0x14241cf41098c36 0x275429e857b03d2) (w 0x1abc1f389d91306 0x32ac39586a90d56 0x218c41684d10c9e 0x21043eb885910be)) (q (w 0x6c55984c110ae 0x2ae430d86010bfa 0x4245028173156a 0x21c2f988c7004e) (w 0x2dfc1ad410980d6 0x41c234846b082a 0x17cc043806b0212 0x6a035c8c7004e))) (q (q (w 0x42601180878bea 0x250c08ac5f510e5 0x219400d8c090f6e 0x22c050886b1596) (w 0x2532050c06b0046 0x4f400d42099286 0x4f45fb8a968497 0x31b401389290036)) (q (w 0x28603580230142 0x11a2130cd17101d 0x2840838bf7058e 0x41c013899b0d36) (w 0x194c30143758142 0x10a410e843b0c32 0xfa423482530432 0x5cc5388a45098a)))) (q (q (q (w 0x5a402c8057188a 0x3c045890d193a 0x9c050810706ea 0x13ba050c06b118e) (w 0x1aa445a850516ce 0xe7e30885e486eb 0xd6c1b5836d098e 0x278c1ba8a9d08d6)) (q (w 0x2e821f3c6c1155a 0x278a1f4cc8118b6 0xf9c1f48a9d06ea 0xadc48582b90336) (w 0x106406582c7162a 0x328c08384691862 0x1ac0508aad0d82 0x1eaa035c027118e))) (q (q (w 0x311c1a38a790762 0xdd62d48d228143 0x26c1e7848d14b1 0xe242f985fd1656) (w 0xe2603583f3004e 0xccc59541098212 0xf9e623809b06ba 0xf9c1f4c5ff0035)) (q (w 0x8c03583f3004e 0x27d21f3c1090712 0xfcc0138a59171a 0x4241c48cd300d6) (w 0xe2401183e907ce 0x2a641638a548213 0x11a45e98a7107a6 0x4240838a6514b2)))))) (q (q (q (q (q (w 0x426035802707e6 0x2c6c3cc42c79ade 0x130442f886310c2 0xe2630f81710036) (w 0xe2400d84731a75 0xddc5cc80388713 0x18041c443e78a4e 0x122c19c83e70bf2)) (q (w 0x12a4253817102e6 0x1ac26384cd0956 0x9c084835f155a 0x6c1c48d3686bf) (w 0x18d442f438982e2 0x180455643e790b2 0x4fc53043e98212 0x2ab42538ab10736))) (q (q (w 0x7b436486a8888f 0xaac2f544539296 0x2adc5d582411832 0x15402d816b08a6) (w 0x1344416886306f2 0x130442f88591566 0x17f422381430036 0x17e416383e90712)) (q (w 0xfe455184a70992 0x2ab4013806b06be 0x68455b44538212 0x6ac28a827d04c6) (w 0x1d8415584ed07ce 0x1aa40b5820b116a 0xb5456e80530022 0x2b4c28185850572)))) (q (q (q (w 0x10ec57b85e50bd2 0x50c22984950806 0x1344223800f0082 0x218c41685fd1566) (w 0x215c420885910be 0x6c18383890982 0x5bc2fc82c707d2 0xfe455184a70992)) (q (w 0x9c30f8aad06be 0x2ba20d5c10900d6 0x98e2fe8489191e 0x266c044860118c9) (w 0x2f9c4cb841f121a 0x6ac013810708d2 0x20b425f8830858f 0x220425f886286bf))) (q (q (w 0x215456387b487cf 0x107e64188da87d3 0x21543da89df1059 0x256c3098c58888f) (w 0x5bc05d835a88a7 0x114c23ec4cd08d6 0x9c08382c7098e 0xb1e0d5810900d6)) (q (w 0xfec1ad810708d5 0x1ac08481ab058e 0xb3c4b0406b804e 0x12a4690806a8213) (w 0x21aa0d5c4c7094e 0x6c2ff85f50412 0x8c432816f0f6e 0xb1e0458bc08413))))) (q (q (q (q (w 0x1332125c24b17c1 0x2532248c1ab0412 0x17ec2fa8ce513de 0x5c4562801b059e) (w 0x248c31ac0230c3e 0x8c248886d10e2 0x19f626384970356 0x184c59585f71715)) (q (w 0x19f459c851d0762 0x8c248886d098e 0x1b0a0d5c06b0356 0x6e44168ab703da) (w 0x2acc1ac84c10336 0x18042fe84df0036 0x1ac30f861b0bf2 0x6ae0d58027155a))) (q (q (w 0x2f6460a81891881 0xf5402a8491869e 0x1ac0138957069e 0x1224234467d8356) (w 0x19fe0d58107098e 0x1a6e25f83e30efd 0x1a963ff84bf1005 0xfa2364ccaf0ef5)) (q (w 0x1cac41843e98c9e 0xfa425f83e310f2 0x1c5e3ac82b687d3 0x186c1f44759921a) (w 0x32c38b43e99946 0x10e4214890d001e 0x9c0b98469089e 0x19f433f810700d6)))) (q (q (q (w 0x113e26684c70356 0xacc1f482b91835 0x256c1f385a30bf6 0x1b24234846b0696) (w 0x6ac083816f02e6 0x19fc22785f7098e 0x19f6266806b0cfa 0x5a40648051153d)) (q (w 0x12fc3dc467f82ca 0x198c40847178f6a 0x13d415b475f8c36 0x1dee234846b0b46) (w 0x114c22785f715d2 0x1ac0d58107098e 0x122423341ab8cfa 0x17a21a5c34b089f))) (q (q (w 0x114e59b81d51202 0x29a233ecb630bd1 0x2cda3d5c61f11fe 0x1fea3dcc967082e) (w 0x22f43428cab045a 0x42440447d78c3e 0x1f5c3988a690f42 0x2c8c5618c6b04c2)) (q (w 0x2e040cd84f50ebe 0x2fcc2f986010bfa 0x11ac234899b082a 0x1c42628171132e) (w 0x9c5f3890d02ca 0x1ac08381ab07b2 0x248454189ec8213 0x153c28182b30b12))))))) (q (q (q (q (q (q (w 0x182c2ee8255099e 0x260c45f8a0f0b2a 0x1aac356887d0ec2 0x27bc56e84a10d52) (w 0x2bc454e8c83059e 0x1c5c55384030876 0x13240b7817108d2 0x187c30d83ff1546)) (q (w 0xf9c03581070356 0x32c3ac42618212 0x31cc214800f0192 0x9c13084c902e6) (w 0x41c08484690356 0x9c33f426180d6 0x20b44c4885a8c17 0x345c167896100f6))) (q (q (w 0x335421d8b9b15e2 0x6e4460800f0852 0x17c42fa8bd50336 0x5c4553861b04c2) (w 0x11a430581730d92 0x1314083810900d6 0x41c0d584690c16 0x1ac0838c4f0212)) (q (w 0x14743598ab88213 0x137c5c88b1d0a06 0x18042fe84c90712 0x6ac1ec806b0be6) (w 0x2daa130c109155a 0xce41b8836b0bfa 0x2ab413084a9094e 0x98608481ab00d6)))) (q (q (q (w 0x19fe45186e10f45 0x7b42b186e10f29 0x1b843d047598f56 0x1a2c0da46e1913a) (w 0x1d644af86c28ebf 0x19fc37085310336 0x3ec03583d90c3e 0xfcc1f7861b07d6)) (q (w 0x2a2c63c467f8356 0x288c22f812b08e2 0x23844b9898300ee 0x22643d1883918d6) (w 0x221c45287850f82 0x1aa435587eb109a 0x140c15c83210eaa 0x3ec33f85e50bd2))) (q (q (w 0x4241ec861f0c36 0xfac1f783f507e6 0x98426f875f0356 0x232203bc40300d6) (w 0x292403b81b90e0a 0x38c1eb84950676 0x22c65e81430726 0x17cc0d583f507e6)) (q (w 0x132400d817102de 0x17f426f875f0212 0x1ae03582610c02 0x1b1c3e9872b129d) (w 0xf64013806b0d72 0x9842f981ab07e6 0x259a035c5fd0c02 0x5ac1e48495083a))))) (q (q (q (q (w 0x6ac03580fd027e 0x129c19c406b84c2 0x9841f583ef00d6 0x50400d406b8356) (w 0x2b2c104808b02ce 0x8c13081ab07e6 0x24a203bc10900d6 0x2b2c10480770496)) (q (w 0x9841f9806b0046 0x9e0d580270212 0x25041f4406b8bf2 0x1b241598aa30572) (w 0x5bc0b985a3082e 0xf9c08384c908d2 0x6ac30f861b155a 0x17bc2fd85f700d6))) (q (q (w 0x41c67f4077804e 0x17ec03b81098036 0x1ac01180270356 0x41c305846880ef) (w 0x1dc262806b155a 0x8c2fd81090356 0x9e0d5802700d6 0x1ae00780c1185d)) (q (w 0x13f203bc61f1381 0x186c6a940c18336 0x279426a41098c3e 0x31220d5c2c104be) (w 0x33ac40f424b8582 0x98601388230f26 0xf640f3c1e714d1 0x2c241c684908793)))) (q (q (q (w 0xe5424843d792ae 0x34ba1f4c8eb12ae 0x19c410441d8a46 0x9c4118829104e) (w 0x203c693866280cf 0x20fa22fc0270c36 0xdac22744d59846 0x113e25384a90672)) (q (w 0x2844ab83a71611 0x13f61a3895a8143 0x812305ccfd0c81 0xec42ff854d176e) (w 0x174419c8197074e 0x2cdc32043b1887a 0x204a331c439087a 0x24bc410867f9412))) (q (q (w 0x1fe2361c071004e 0x19fe01388210cfe 0x205c3ba87f900f6 0x1caa370c173004e) (w 0x1dd4409875987c6 0x208c41488171042 0x187c67c88da8f57 0x228c03d86668faf)) (q (w 0x22743c4880f107a 0x1b7a333c8611156 0x1fe4409885780f6 0x230640b88210eea) (w 0x231e4508a3b1071 0x23564498a3b1069 0x247220fc61f083d 0x186c2be860f0d36)))))) (q (q (q (q (q (w 0x23662f783e68d37 0x28a4539896d0d5d 0x187c30d88db063a 0x23fe25f887891e3) (w 0x193e651864f0aa2 0x187c30d842f1081 0x23fe47f885a885f 0x24060138d3904cd)) (q (w 0x187c46d89a311e1 0x16b465c491d82e6 0x14442ef89fd0afa 0x1d5445f89d50a26) (w 0x278c1f186ad0d5e 0x2144446878b10c6 0x2474454889f0fea 0x5cc30f861b0fae))) (q (q (w 0x134c5b2889a8bbf 0x42433286d90aa2 0x138c2eb8505131a 0x16a467b857889c7) (w 0x199630d85dd1346 0x10a271c84b09c5 0x1dbc3df89e307c6 0x10e3e087c70f6a)) (q (w 0x29ca3b7ca6f098d 0x4242eb8a2912ca 0x2e5a3ebc17311e2 0x14e4242425984b2) (w 0x18c25b8a250822 0x139c42a885b105a 0x1974354894513de 0x2b7435589830c1e)))) (q (q (q (w 0x104638b861b0c3e 0x251c095812f0c5d 0x68c08f82430026 0x62c01a81cf033a) (w 0x1f7c43c88310ab2 0x26343438411097e 0x1ab42178027154a 0x183c32789ef09ce)) (q (w 0x187c56e86ab1306 0x148423b87170c36 0x29e42c583070a06 0x11142fd858716ae) (w 0x1b240b8848b05be 0x16d42d48c8302e6 0x193c2a789ef0b6e 0x260c30788ff0aae))) (q (q (w 0x133430f8add0d56 0x2a740138aa50582 0x2ffc26384970c36 0x4ae3b780d507ce) (w 0x4aa0d1cc8313dd 0x131c24b81a30bee 0x2a7416080d507ce 0x9c30f876f154a)) (q (w 0x4ac2fc8aac8257 0x73e0768a188347 0xe22208c4c110c5 0x132c2f983898c02) (w 0x68c0958aad14de 0x54462b822c8257 0x17ec1e980710cfe 0x68e53880270c3e))))) (q (q (q (q (w 0x10be3d784591045 0xc8435488c30345 0xe9c4ab8a71023e 0x99c095861f0c36) (w 0x34b20d1c02702e2 0x95450c881b085e 0x28423485a501c6 0x12ec26d8439087a)) (q (w 0x122c13381a31612 0x4ac013816f02e2 0x30120d1c4cd0b22 0x78c4af8811012a) (w 0x20fc1eb813305d6 0x220401385fb11d6 0x278c35488d70f8e 0x9c41482c117fa))) (q (q (w 0x2b720d1c12b0346 0x9c30f817104ce 0x1d7445e84cd085f 0x227405088a314be) (w 0x125c09581a31156 0x21f20d1c4c70bde 0x16a467c889b08b2 0x2e630f89ef0172)) (q (w 0xf9445a81ad09d9 0x278c66884d10d52 0x227c3c588a5112e 0x2e4454888d1052) (w 0x125c050848b03aa 0x5bc26f8445076e 0x9c0b8826702e6 0x13340d1812b098e)))) (q (q (q (w 0x228c05084c68347 0x5c43e28a2108b2 0x209c43f812b02de 0x68c44e88ab004e) (w 0x228c4a187c487cb 0xf9426580a117fa 0x68c43f88ab113a 0x2f22050c0d50256)) (q (w 0x128405c41a381fe 0xf963e088a510f6 0x6342ff8c23086d 0x3fc35a87cf0322) (w 0x9c475846901c6 0x13340b8848b058e 0x186c4174485898e 0x29cc4f7878a8997))) (q (q (w 0x152c60245218c3e 0x14e6013809514e2 0x203440881ab0ff5 0x78c234822b0806) (w 0xf4c2a6807102c2 0x131c30f83a71616 0x23ac29c84dd099a 0x3fc0c741ab87d2)) (q (w 0x23ac163848508d2 0x34b44a887ae890b 0x17fc0d588291036 0x260c24284390976) (w 0xc8435486ab1186 0x14cc013861f0c36 0x354266816f098e 0x13340b8802704ce)))))))) (q (q (q (q (q (q (w 0x6ae09580a10bee 0x14e45e98bbd08bd 0x131c2fb88eb090a 0x2840d5812b07d2) (w 0x3d607f80f48143 0x21c2050c76f0141 0x125c05080230c6a 0x131c53784c7099a)) (q (w 0x4ae2fd807c8143 0xf34576810b02d5 0x6ae0138b0f073a 0x33ac45a8bad19ed) (w 0x328c4f185050d52 0x23fc360833b166a 0x17c43098b790972 0xf3655683350bde))) (q (q (w 0x117e42f84bf10f9 0x5bc0b983cd0175 0x34e426384cd154e 0xf360508a9d1202) (w 0xd3619981050699 0x7b401f84b705d5 0xf540b08a64897f 0xf341a384cd0a97)) (q (w 0x125c31a43cd8142 0x131c01183cd10e2 0x349c48b43cd899a 0x16d60138827101e) (w 0x223c2dbc3e31415 0x21643c08891112e 0x229467c860c8c6b 0x1ca44b288628cff)))) (q (q (q (w 0x260c4ea867f0a0a 0x186c19086ab0d5e 0x308c41c47298c3e 0x16dc44e476f9142) (w 0x99c39488611156 0x1e22394c02702e2 0x18d43b787290a42 0x2be407180ff02c2)) (q (w 0x122413187ab08d2 0x5cc57785f90c02 0x122c24b802704ce 0xf34263834b02e2) (w 0x98e1e685fd0142 0x13321a5c61f13dd 0x17e41c4426384c6 0xe2131c3cd04c6))) (q (q (w 0x7662c6837703b2 0x98a1c4c41110e5 0x1aaa131c3cd0be6 0x122655c8411998e) (w 0x217a131c2630999 0x27ba290c86f0982 0x18d6013861f19f6 0x28413183470a95)) (q (w 0x17e41e6454b899a 0x225c60688a48e53 0xd24050478990e6 0x347a1a4c3cd04c6) (w 0x98c0508ae906da 0x472050c3cd0956 0x339467c88bf19c2 0xc744f786ad0b52))))) (q (q (q (q (w 0x5c4133861f0c36 0x4760b88789004e 0x22744518411085d 0x17f4050811d1156) (w 0x125c255848b0692 0x1ca40b8854b079a 0x193a050c4cd098e 0x27ea08ecaf10bee)) (q (w 0x30b412e81a5035a 0x30cc07180411432 0x22c413d84e708fa 0x140c35488b5115e) (w 0x27b428686c10bca 0x153c05d86410b16 0xc7435589830c1e 0xb740b981970c36))) (q (q (w 0x27bc2d385e915a6 0x2a9c15f84c7092e 0xf9c0b78aa502e2 0x9c0508aad0c3e) (w 0x2461d8a1a84bb 0x23fc1af855904ba 0x27b42fb85fb0a1a 0x153c0d181730b16)) (q (w 0x17a456982dd032e 0x183c08e80bb0c82 0x186c18e86ab1306 0xafc24b89ef0b4e) (w 0x9c5528171154e 0x2ab4263861f02de 0x276a08ec0a107ce 0x130440b425d8c3e)))) (q (q (q (w 0x1e6a131c0271032 0x4721a4c7990982 0x9dc2d2411d8bf2 0x9de2e084170bd2) (w 0x22c3618c210d4d 0x29c41e9811f00e2 0x9c13b84bb173e 0x5c4245816f0176)) (q (w 0x23ac1eb84db0346 0x17ec2fb80a1023a 0xd461a88b7c823b 0x8c013811d0255) (w 0xc24411411d898e 0xd2c15c82bf1042 0x17e408e412b804e 0xcec25c411d8bde))) (q (q (w 0x2c0426884eb0872 0x23fc3278b8b0d82 0x29dc28183e708be 0x2e2c3294309955a) (w 0x25942348ca317a6 0xba422380e303c6 0x17fc1af825f1846 0x2ab453b850308be)) (q (w 0x153c35789d511ae 0x1aac4c1860f0612 0x1aa445a84970c36 0xafc30f83e715ba) (w 0x5bc05d8027154a 0x5c424581730d92 0x12e41b6839e8613 0xc24256895b079b)))))) (q (q (q (q (q (w 0x10745374309955a 0x104618484ab14ee 0xafc5c684890639 0xe241318ab314de) (w 0x125c30f861b0822 0x5c418484ab0916 0x1dd44b288228823 0x17f4208441d902e)) (q (w 0x131c08e80a10612 0x30dc5cf839c8613 0x162a208c02714e2 0xb742a7819713da) (w 0x169c4c185e90c1e 0x186c56e89ef0d56 0x5c405080270c3e 0x287a223c49702e6))) (q (q (w 0x204426881a9116e 0x111c454889f112e 0x14a45c585030c36 0x11f608e80a114ee) (w 0x14a423e84471051 0x474050802714ee 0x20a42d38a1c888f 0x111c15c82bf0bd2)) (q (w 0x125c30f861b0822 0x4745da80d50916 0x9c05081710612 0x17fc0a5854c8823) (w 0x12ec2f48b0b05ba 0x14e45e984390762 0x137420882c7090a 0xd440b78b8b0a52)))) (q (q (q (w 0xc245da80d514ee 0x474050802702e2 0x182c1f483d68297 0xd445da80d50296) (w 0x52e0508309023a 0x2e2c58183a70355 0x4740b785f50176 0x28418485ff02e2)) (q (w 0x9c011814b00fa 0x6ac1048aca8357 0x12345df414b8296 0x29dc53785230a56) (w 0x129c2fe8bc7023a 0xc240a584ab0952 0x297c41f40a18142 0x131a08ec8371072))) (q (q (w 0x17fc03e40a18142 0x28605084cc8297 0x66c27b84330d21 0x15c301835f0482) (w 0x19a404481290282 0x256c2628027154a 0x38c2338b01087a 0x10e423480ff153e)) (q (w 0xeac5568a110672 0xfc25b41ab8142 0x23fc0f6861b144a 0x2a740138aa50586) (w 0x2a9c05083ff0d92 0x17ec641834a807f 0xf9c24b803f06be 0x2a9c1618bfd12b6))))) (q (q (q (q (w 0x2a740138aa513fe 0xeac55683390872 0xfe0d586a50142 0x4a40a08a3106bd) (w 0xfc2008ca3159a 0x256c1f3849711fe 0x10e423480ff153e 0xeac5568a110672)) (q (w 0xfe0d586a50142 0x7b43608c431171 0x38c1fd8ca30c7e 0xb0c0508aad1226) (w 0x55a0d5c027154a 0x1a9404485ef009a 0xd7c54f8aa70356 0xd342fd81a3168e))) (q (q (w 0x2ab401f8b7706d6 0x2a7405084c511fe 0x55e69a80a0807f 0x193c2bc8cc70e4d) (w 0x179457885031946 0xf9c21c843d1602 0xf6430d895b0672 0x2841d5849711fe)) (q (w 0x18220d5caad007e 0x16fc1f3864f1836 0x342c2f282b90b4e 0x6ac1fd8b7706e2) (w 0x28430d8497007e 0xd4362403f955a 0x45c2ab855908ee 0x4cc067853d0232)))) (q (q (w 0x28942e38295099e 0x16140f1801109f6 0x8fc1208515048a 0x28640cd825504ae) (w 0x2a7c07181611426 0x2be4234835f060e 0x68c20b85fb1602 0x1b245568027154a)) (w 0x284551842d07fe 0x5c4553816f0e2e 0x3587ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,98967590600839),(8,98967590600843),(9,981883686357368922),(10,14429921343),(13,14362820694),(15,114910240563337),(17,14630510679),(19,1499231),(21,96768768532615),(24,891813343278465159),(25,386577386038278509654456906192164514570246),(26,2219263087069895481717009961332426330498014053433762111544),(27,9298140914430573641884),(29,138554573168781),(30,128103306305670),(31,1053963823470985311),(33,5111761502068839138021547042078748),(34,1040445325658415274),(38,87971467477131),(39,16712106089),(41,71333560143779537324466315),(49,10478165015062468829203),(51,9298240005711097225270),(53,579422437386256546727319494803),(54,102816552321087),(57,13651113095330943262770),(59,4243179011357148635158),(62,117660227911766),(65,118210855911559),(67,16980295766),(70,76171182131349388753494155),(76,6899906536318566621334),(77,1049465171377447046),(80,1704031),(81,827014676888993628745944915982),(84,38690090848697359949873208),(86,1121528814205796553),(92,343044839871536191583236520335556588830776),(93,1135028616763613340),(96,1044962122311188519),(106,16980246728),(107,1540348726613663766),(110,66498742218954119836795020),(111,12416393279),(120,96768768655495),(122,118211393192083),(125,918844286824349742),(132,563013732344258616),(133,963870386017198219),(137,114906549256287),(138,117660294545494),(141,463044889506038158310771900554),(142,114857251103395487123472442),(143,133604085973038),(146,720660063086346303),(149,616566683746935494877788209177),(165,129206979051606),(168,91282533493058972573622286),(169,9298140914430573641883),(170,121508115734677),(171,544997684231790617),(172,777501306706093033125370069039),(173,38689574240771459292577806),(182,100615851294873),(188,80273610948643),(190,247605539200129040543652315146),(191,2028404386284037923462673126735878),(192,1612416770911297634),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(204,108202661326189092844003375),(207,8929061902373466005673),(208,2089335797133173826439968242941962),(209,16309215379),(215,10846928735012546469894),(218,8929264565456276480169),(223,8560329705972183711912),(224,599232499111769452597506064552),(225,1035927981128999046),(231,427889797047402521),(234,74962330121229603585056975),(236,596757224307841808043638653062),(240,118209782366271),(242,932341341542989959),(243,4612194984015528853560),(245,16980181152),(247,1441290435330269240),(249,10994520702001000833034),(258,837765199746654346),(259,1053944578930204810),(264,16913399937),(267,8744810635517526139046),(271,1310801),(273,172627285393434),(274,124806650757288),(292,1085466478256726161),(293,4464575988829824344086),(295,131953275027600),(296,833265998702715032),(300,1032477055855779342284392472601),(301,9298262516566905512115),(302,1121523858953461852),(304,72544035363765327065907254),(305,117661569376310),(306,11289668611578937106450),(307,136351656902713),(315,616567590146557677969201348754),(316,1089973376486105234),(320,15385107005820423782420),(328,4722929494952654798910),(332,247607957310063223079140941863),(335,34760565381055563587575855),(343,828762948696924295),(350,9187564036628036321453),(355,129206576603275),(356,95667712679960),(360,1053944579802652841),(361,453139858034552657618440110166),(367,136351858475160),(368,37783396497491139637010488),(371,7505387856700126030729720984199195),(372,172627285393450),(373,172627285327898),(374,1414180314733232157),(380,842269348727054478),(384,95663820357678),(385,9335151509361906786461),(387,138551150198940),(393,6863008530825745580095),(394,15975709130773181620266),(395,31435871654542306642878486),(407,163425616307353245215308726278),(408,1089970077414260850),(418,579421830598687629373501489199),(420,963883580156272664),(421,563013731471818808),(424,14430101639),(426,15503908999),(428,8523413693231168536710),(431,981897980947456058),(434,122105197386626057571155993),(436,118207835979911),(439,1121528813870252208),(442,4612231017210594426905),(450,96218006102151),(451,98967590625448),(452,1135024767666978911),(455,986403780873633931),(456,1058466322915647630),(463,139104932921565),(464,12802463769505168965646),(468,74962293182692814099144904),(471,16980517024),(474,1360145915297783822),(476,6937183316949163745137512682283054),(477,563008781253206042),(484,7711302034893602283576),(486,626472924439892976819351748809),(488,810744701695393960),(498,41875590804630882761625549599146762296),(499,1135026966690234463),(502,72845492303143909704466573),(504,1121528814205788361),(519,12470404365078758055954),(521,8633913946059842347066),(525,309521583996834513706960945214),(526,111230030769542853118722102),(527,623994927855626567801660702776),(531,176475576025114),(535,1441288231005954143),(539,837768498281513018),(550,6899915548466227757198),(551,121510733471953),(553,4949507178814094298067711963881623),(554,968374534997622918),(556,4612194984015260221469),(558,12618090910408166268950),(559,1089990970416447583),(562,8966086009755096662167),(566,968367938263400582),(573,247616723276773655335487995922),(581,121506236194840),(583,128657693171867),(584,1040449725315235974),(585,70730204160208885702017159),(603,8043708243427744768027),(604,1089990971021230278),(606,8120942647),(607,6369216419669188609743272934760465),(609,130872972157224902868721678),(613,7707939644315490162489976549113951),(617,194620672491619),(618,623977999425754235273392365590),(619,129204361674891),(621,15705358563),(622,16242229475),(623,16242262243),(624,8892118868581959295122),(625,18581704767539140737600201831164309459507468294238144517701688),(638,1139532216189706439),(645,2454431560583041301546289728946210),(646,99517547561103),(647,136905372786872),(650,1085463729074913426),(651,13282160193960348811304),(652,297137347494716228791800496162),(653,13282196226605859799080),(655,1135039612953878729),(656,1089988771393192031),(658,616566683636709930837038432400),(664,9150666051479267508390),(666,69288605738238080202272175032671887442),(671,1094503917638443174),(674,824254399454986286),(687,101716571013289),(688,277331515939597768003812868140),(689,9150639005139001606187),(693,1414189110826254383),(694,842273747646120104),(695,1080994218401956011),(696,623996742093032377854448730280),(697,111834677736913307106238519),(713,1035941177416278155),(728,1062978719843696715),(729,1040432681274704047),(730,74961887102073227461459990),(731,4612194984015327518737),(733,9335137971074227364009),(734,921139219441970303187357696050),(738,4422077857296362573309615776284807),(745,73148498570860252624249006),(749,968376736504209471),(751,41875590804630882318926209827113467960),(755,1121530463808970936),(779,19109822912278910582534009236425588762),(784,237503102304318),(791,14351864145614343323654),(792,8486466158039661658246),(793,163425615864559321056148537350),(794,74962329603240870652870710),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,37783396492987540009639992),(800,1121530463741853896),(801,28413151371721600143802394),(802,3547451),(803,70730757467960454830981289),(804,8633778838071021232156),(805,3481873),(806,3547409),(808,3449113),(809,1062978720112394410),(810,3547417),(811,62266653421680964301078556),(812,3350811),(813,38689094629935189986885658),(814,3416349),(815,3514653),(816,3547421),(817,75264487703579776154984648),(818,4193041033181758238442714896213214776628338744),(819,5111781310923889676399093340045432),(820,96218006110347),(822,3285287),(823,3350823),(824,3219763),(825,14647165200672710262850),(828,100616455323795),(829,1080962878159519856),(830,75264635331527725892108350),(831,940910601112829796524198068316),(832,3481903),(833,2170450587824128617957102752972814),(834,3547439),(835,14942313105852063088706),(837,1040455771153162409),(838,80273610948675),(839,119858981978175),(841,6862977020473640075402),(844,3547447),(845,63145794266321769899008106521732833309),(846,576512433309696026),(847,96217603424391),(850,981897980142149678),(851,1035908187906162790),(857,62129387069520),(858,1089951383434608754),(859,2028448957264014187361744988487686),(860,1080944184179867760),(861,702641815480746012),(862,1116972981198831736),(863,15052993570294320398402),(864,1035947774887903327),(866,539769061058762446553242501160),(867,1053922586415644778),(868,981897978128883728),(869,3023183),(872,4612208498113818263615),(873,3514703),(875,284758551601733291994249576486),(876,3187027),(877,824254950485901447),(879,481917598875992078),(880,70729761343779374063411254),(882,3449175),(884,3514711),(886,29059186744),(887,3416411),(890,3514715),(892,38690090848697359413002296),(893,64685206127272410331078795),(894,3039567),(895,1508769654561849426),(896,103916131229862),(898,9187559508836334305419),(900,2941263),(901,175930450862136),(904,10268885134),(907,981897978934190108),(908,3416427),(909,264948790558054204299589271594),(912,284758853980834210783664201807),(913,1121528813870399686),(917,563012083009585211),(918,3039579),(921,100949106390483070995275783),(922,1616856045618741298),(923,3449203),(928,13761568335255637671942),(930,100949254004974105169363023),(932,4722929499351238279224),(933,3088753),(934,4612231017210527318078),(935,29059186750),(936,824256598411174023),(938,4722875446807511941176),(939,2842959),(940,4612194984014454939665),(943,8929264587446643253417),(944,3383667),(945,4612231017210325745693),(946,230906032537662),(947,233105055793214),(948,1121529914053157077),(949,16308879423),(951,599235521425994181610370703382),(952,1139532216189714639),(957,8966167085544042324118),(967,684627416971264024),(981,623994323983012606585745834038),(988,1094501717474156751),(996,124806851911818),(997,783706608773414958),(999,819735405792378934),(1001,837749804301860922),(1002,12322888959833724805134),(1003,500937519698341847111850181835391125676088),(1004,927821796849270862),(1005,13356356998920520818735),(1006,98967926169768),(1008,981864992377716826),(1010,227808473205825071900833038350),(1012,837771247530205330),(1014,98968060395688),(1016,69521130771167260804972683),(1017,1085489020191482032),(1019,1135006073687965820),(1067,3947959048583153664017),(1110,1094495120404390089),(1111,196819561537603),(1113,113813011112078),(1114,3383655),(1117,113811198787734),(1118,3547457),(1119,3449209),(1120,579418204928276668274597871642),(1121,3383599),(1122,12215238719),(1123,599235521425994181610438058010),(1124,74962256293718160435437736),(1125,190773858123838),(1126,227057741840443),(1127,8043708259925653831707),(1128,337599989490859269897237404605286579896376),(1129,1049465169229701263),(1130,599232499111400109041227587610),(1131,3383611),(1132,1094494570043899999),(1133,544999332492329016),(1134,3481959),(1135,1914121657766395974),(1136,8855491099955487432747),(1137,166584602050616),(1138,139104932520117),(1139,8043708236831480209423),(1140,990912324880195659),(1141,118211460325511),(1142,747781677786245809525953519654),(1143,8486335539904828006570),(1145,940910601334199779887437021270),(1146,8590704702),(1147,8389378107),(1148,1058448728514674830),(1149,70371898638350),(1150,136905372541104),(1151,1053962173397418079),(1153,12483739711),(1154,12322906976431257542726),(1155,102266259095598),(1156,12483674175),(1157,11745280145),(1158,118209782169742),(1159,1396182408629731366),(1160,968374534460719167),(1161,118211527385238),(1162,574470071142725062103885766746),(1163,427872754617073686),(1164,70375052918840),(1165,576519580135342127),(1166,343044839749772392090789870836646442369080),(1167,20871364664),(1168,1044962122311065775),(1170,14429659278),(1171,113811198836890),(1173,819733752497750062),(1174,9297816617319285096494),(1176,2454451367623817491130021256298518),(1177,21475885115),(1179,3481935),(1180,175929981067311),(1181,16174882976),(1182,21476352062),(1183,3449143),(1185,4612194984015528943645),(1186,3383643),(1188,3121499),(1191,1134987379708313724),(1193,116562259992780),(1194,16980238496),(1196,121510733422799),(1197,16980353224),(1198,981863339888590894),(1199,9298212957725321977899),(1200,427872754080202766),(1201,9150512881256066572303),(1202,1657386792259280913),(1203,14228791503),(1204,981902378725531702),(1205,3383607),(1207,279253966913945622),(1208,9150269659933791535126),(1209,3383639),(1210,3088727),(1211,9039994594235728453839),(1212,1950092726666313742),(1213,2810191),(1214,98967590600871),(1215,9150688575523980214422),(1216,1040432131183337622),(1217,3416445),(1218,1121529910227468455),(1219,176475576090650),(1221,113810192179339),(1222,14315123807345938333762),(1223,27918336062),(1224,102815075868819),(1225,28723642430),(1226,120409073827982),(1228,78624410157102),(1229,824241204979908742),(1230,102814740168794),(1231,96217603424395),(1232,102816082477195),(1234,100065222320144),(1235,842273747109200022),(1236,37783396492986990253768733),(1238,3383631),(1239,27808651550416138681237526),(1240,34760011924706101771681818),(1241,1139547611366039785),(1242,139104932995256),(1243,136353804197974),(1244,1135022013384884302),(1245,139104933011688),(1246,9187528005075795230806),(1247,2941271),(1249,1040432130981970062),(1250,38689574245281106435366974),(1251,8929260079443331440723),(1252,102816149790859),(1253,932347939015483531),(1254,118211795402899),(1255,8671005660219421614219),(1256,102816686727315),(1257,842274297670213779),(1258,3481969),(1259,1135039063399211180),(1260,3383659),(1262,114856808282398597606768730),(1264,3800457151938784780302),(1265,21475614776),(1267,132502963200105),(1268,968376736571383955),(1269,76171219020309195453202601),(1270,833263249520951440),(1271,563013731270246456),(1272,8486484158686758821927),(1274,4746653366473757432139193024839814),(1275,76169189383015642314457114),(1276,3122240455364105195389349438561857214248787978),(1279,14430126233),(1280,6899865976430840930350),(1281,3416435),(1283,8929151952371149299727),(1285,563012083009683536),(1286,936862533691826311),(1287,13651153631026661179442),(1291,227808473316528056540720521230),(1292,427872204525608982),(1293,8633913992245169733770),(1296,136349642858551),(1297,68723436503066),(1298,427874403951656986),(1299,21475762238),(1300,9298248997517256466510),(1301,1711436585998639196),(1302,10335928343),(1303,11437499272096421175318),(1305,12765628834750780792858),(1306,100616790794378),(1307,118209245298823),(1309,4243179011357148635162),(1310,1360165706708410410),(1311,28455206974),(1312,3481963),(1313,103915594293390),(1314,96218677321870),(1315,1414193508872806426),(1316,1103514963975757970),(1317,118210050654355),(1318,1085497268072218825),(1319,118207567487111),(1320,562165746292053944971454513336003915743298),(1321,96218006110353),(1323,14698537120),(1324,16175038671),(1325,113809252540462),(1326,118208708395143),(1327,1711436585461702748),(1331,968387733030002838),(1332,1657393389933256784),(1333,3449191),(1334,1040449725315760270),(1335,14832853192),(1336,114363102478511),(1338,7932942225441947918491),(1339,1135044011537268957),(1341,851282596235452572),(1342,2974031),(1343,284757342233196325944452268046),(1344,100616455241779),(1345,136351858401432),(1346,8633913959255793655859),(1347,1135044011537268948),(1348,113643749955257344492765209),(1350,111230326070596813047300186),(1351,16711614569),(1352,113813011087535),(1353,132505044336838),(1354,824256600088952967),(1355,69520134534379144305860742),(1356,8486326530506415587462),(1357,73147945024407458219982998),(1358,1117012568180719711),(1359,8043708237934213775455),(1360,65894242622823140103864415),(1361,16174973137),(1362,981897980679020598),(1363,981897978665754648),(1364,1094477526070509718),(1365,1679520),(1366,119861130412127),(1367,136905573728361),(1369,1053959974374162527),(1372,1080981572138434655),(1373,284757342233196325944452268058),(1374,1121528814205984944),(1375,118209849516192),(1376,9187577528733475963032),(1377,16175038676),(1381,1080983771698561119),(1382,10335953035),(1383,113810192121995),(1384,12550611091),(1385,16712106153),(1386,13318846477486608433158),(1387,492728548786953075409384194062),(1388,2028466290842674116885172300431366),(1389,127007620407462),(1390,175930249560120),(1391,563012082808258619),(1392,1135026967093182620),(1393,316950432973840416405763801162),(1394,13356005721448725102666),(1395,2028466291749516060052333485178886),(1396,9298244509318241820880),(1397,32342381650910976496230442),(1398,114363102093451),(1400,136905574195431),(1402,113809789468811),(1403,1121530463809020113),(1405,114363102478471),(1406,761937),(1407,8486321992267675230262),(1408,1035946125889749192),(1409,8486466158589753508040),(1410,9335174027362191507637),(1411,8486331036855090684078),(1413,1941709),(1414,138550679928895),(1415,8634058125577939419334),(1416,13208413754460270772294),(1417,824256049930616982),(1418,116010826260627),(1419,136904701657257),(1420,111229809318510637894729786),(1422,8560329705974331457736),(1423,1950121864529895450),(1424,126456051843135),(1425,136904768708820),(1426,9150548933144977547322),(1427,7302553858654636807934968194465862),(1428,100066027626524),(1430,8486488680436583743688),(1431,118209178165311),(1432,14765260881),(1433,134704805445788),(1434,132506990485703),(1435,127008023134415),(1437,9297861642867312123931),(1438,102816014876718),(1439,6899901989832951775261),(1440,100616052613262),(1441,8389378110),(1442,35063091988392191936053318),(1443,14430027929),(1444,986388935453499547),(1445,100616052523143),(1446,16711614581),(1447,133603012305043),(1448,75264524642109967228846280),(1449,76171514199766513923891408),(1450,16711065657),(1453,24361566270),(1454,981886983818403975),(1455,2596457948433337590067969590444111),(1456,2170475350252355925755882562535503),(1460,1012658830855501803807421095942),(1461,1089999768255258822),(1462,2819502548305685706285523610517510),(1463,127008761258150),(1464,8043618171438351753274),(1465,8486484108109022879815),(1466,103367400792108542938767439),(1467,1089990971021205705),(1469,13577380161131920351249),(1472,8929061901822569136274),(1473,1089998115900416135),(1474,100949475365900790123339790),(1475,1121523315976560841),(1476,172634801659954),(1477,9298280542513911357661),(1478,1135044011537342665),(1479,8486466127797655748697),(1480,1135044011537080521),(1481,842273746773524627),(1482,136905506611381),(1484,136904768413865),(1485,117109666349102),(1486,599232500292500700848365093064),(1487,1679563),(1488,76171514204273412018962632),(1489,132506990280785),(1490,118209782218815),(1491,136905573720217),(1492,599233708775467815929411002415),(1493,1085468127255666827),(1495,1139547611030405333),(1496,134704336044232),(1497,1139547611365736648),(1499,114363102224523),(1500,102816619479187),(1501,297140974714950986839901093940),(1505,133605092679827),(1506,9298244509318241714379),(1509,69521167570066619963170950),(1510,100617260572735),(1511,594267742928275589939755794544),(1512,131953073193023),(1513,121510196502728),(1514,8929174493463661822102),(1515,13208332681419164295238),(1517,1666466560019677234),(1518,4722888963654916128830),(1519,12618090910408166268998),(1520,100616052621459),(1521,4746653365566915461932287771361414),(1522,842258351731556380),(1524,1508739963184005134),(1525,104575551798932480008347677),(1526,1139547610829095133),(1527,139104932995293),(1528,139104932995280),(1529,968374536943911051),(1530,10537353366),(1532,13577380161132188786705),(1533,1711436585461456925),(1534,14832697501),(1535,13960282269),(1536,1085463729074946190),(1537,968373985577353270),(1538,8486322025257252274310),(1539,10537353358),(1540,12550643854),(1541,114363102445743),(1543,842273196279382070),(1544,4722834913862317703206),(1545,34760011924705551143452694),(1546,118210788909194),(1547,6937183316948720518830955654995990),(1550,96218677100583),(1551,9150404799260976144438),(1553,4243179011357081280534),(1554,5571434676448194387993),(1555,98416425255046),(1556,576949579437753854169768378502),(1557,8633913992245169840270),(1558,576490991423528982),(1559,579422437386256546727319519370),(1560,599232500292500697545736077446),(1561,788210208669253766),(1562,1085495065357689003),(1563,7933036814229268979851),(1564,981902926401323098),(1565,14429773959),(1566,1117024664621293736),(1567,111829881547431942942285874),(1568,1040455773166624934),(1571,614091105900292572028834799814),(1573,108208048433037489554079782),(1574,11437499272096421175334),(1575,127008023109782),(1576,13872528070710125060121),(1577,936862535705018507),(1578,1085468127255675049),(1581,128107534688406),(1582,824254949881995402),(1583,32342566145363964701524006),(1584,8633995072432229269654),(1585,1121530460318908568),(1587,127008760782983),(1588,113643749973274493660758072),(1590,100615448510550),(1591,824243403734728790),(1592,101167352037514),(1593,1080981022584717456),(1594,9298244509316563935374),(1595,1121528813870399654),(1597,72846267097939447437975686),(1598,8486466158036507517062),(1599,1080984871143850128),(1601,76171255841751290015031391),(1602,1053963823470960778),(1603,2353044272575195520487022754652223),(1604,1139537714150498503),(1605,8043721780623295242378),(1606,1103483076057931942),(1607,1049465171444646094),(1608,96768768655499),(1609,986388935453491335),(1611,76473561182725833286451372),(1612,1544791853705740326),(1613,128104850071694),(1614,968376736503939206),(1615,73146875099735434166681735),(1616,792729752087707787),(1617,1080983771161690207),(1618,102815545647238),(1619,842264949606695046),(1620,117659958689855),(1622,1085496714558021774),(1624,532376786146502467953674535046),(1625,10334953487),(1626,114857103268174190911127606),(1627,13208386729564038815782),(1629,128106460790951),(1630,120410416005259),(1631,40213893525859272070707472436092682254),(1632,986380137682550918),(1633,9298194954321929101383),(1634,932341339932147846),(1636,100616052646035),(1637,133602945056915),(1638,16242204843),(1639,10738180177),(1640,9298276032309361516649),(1643,100616052621465),(1644,828762948495360138),(1645,824254949210833034),(1646,1121523863249158325),(1647,6789226069126523469958),(1648,9150675058121249792105),(1649,54408119017795615619891334),(1651,599235825428872510129172832431),(1652,13355924648408021327914),(1654,1094498968359288949),(1655,9187573055373639852232),(1656,1058442681200779430),(1657,13651540937845836177511),(1658,1135041812513841332),(1659,8929151952371149840465),(1660,9298249016208954138736),(1661,9150675031733708955702),(1663,1094492920978464918),(1664,896317493198766215),(1665,16242204859),(1666,1089998116705755302),(1667,103367622207080622914215958),(1668,101167351849095),(1669,136903225057464),(1670,9298262511619103187123),(1671,6936818046012461760659),(1672,284758551638698843234070356047),(1673,1040432681274720431),(1674,1040449723772100783),(1676,927840490828922958),(1677,1121521114201645228),(1678,102266795712559),(1681,4612231017760350240793),(1682,1035926881885814886),(1684,9335174029561080438984),(1685,16644964481),(1688,842274297670393994),(1689,842274297670402223),(1692,1704089),(1696,891350682082698669771368816679),(1697,6863017558368784269427),(1698,74962256293718159898493070),(1700,986402681496125579),(1701,8892294512816187367510),(1703,7505328435577908255056601729613842),(1706,16174932061),(1709,113811198754843),(1711,16174932121),(1712,10067492891),(1713,68725785477176),(1715,1802397),(1717,1802393),(1718,130306960687304),(1720,4722884448507799199770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc07480750c5d 0x7344878917013e 0x4c13d818b0392 0x16244c68687048a) (w 0x21143ef8855122a 0x156423b84a10a06 0x17742a784e50aae 0x320c265841f1456)) (q (w 0xf6430d803508be 0xffc3648027154a 0x2a9c0508aa3085a 0x5bc38b83e702e2) (w 0x27843898d40806b 0x2114473868712c2 0x1774272855708ee 0x320c265841f0ec6))) (q (q (w 0x12fc1af85fb08be 0x194432580350d4a 0x235c4ec8983117e 0x1aac35686af12d6) (w 0x186c1f3842f0d52 0x1b242ba8a9d0c3e 0x284551842d07fe 0xb7c553816f0e2e)) (q (w 0x9c55281711442 0x20c20c8a9e806b 0x4a4234846b133e 0xd7c6118a3b01c6) (w 0x2a8c0138aa50bea 0xd7a067caad0142 0x1aa446b84bf0bea 0x117c06786a51272)))) (q (q (q (w 0x2a9c51080350bde 0x1324364816f02e2 0x2a94050861b07fe 0x79a01aca9d004e) (w 0x2841ec81711442 0x282067c027154a 0x33c26441198792 0xfc01a8ca307ce)) (q (w 0x66c62640cf91fe 0x1b04281896b09f6 0x278c0ab87550d52 0x2841ec861f0c36) (w 0xd7c0138aa50586 0x17bc26f845f0bea 0xfc01a8ca3153a 0x2a9a01ac0cf11fe))) (q (q (w 0xd601f80351ad6 0x1aa436e87611a9d 0xc7442287df0c72 0x3940748133025e) (w 0x186c12f8c231476 0x2a7a067c0230c3e 0x6ae55680ff020a 0x79e3b484171601)) (q (w 0x14742e682dd0bd5 0x6aa104caf1162e 0x6a423586a51922 0x13ac276833b0336) (w 0x10ec2f285030b0a 0x8243608b0109a2 0x2a8c0f384df08be 0x4643548ca3116a))))) (q (q (q (q (w 0x23fc050861f15ba 0xd46b58aa7057e 0x9c5528aad007e 0xc2657b86188357) (w 0x9c55185c918c6 0x137c58b434d8142 0xeb458282dd0bde 0x1d5428185eb0802)) (q (w 0xafc05083d902e6 0xd346518aa5154e 0x186c30f81ab07ce 0xfc01a84c91ad6) (w 0x33cc58043ad804e 0x17942d383ad0d82 0x1d5435485030ec2 0x117c1a68ca313c6))) (q (q (w 0xafc0d583e70bde 0x186c01a8d6b154e 0x2ab405083d90c3e 0xfc0138aa511fe) (w 0xfec08c8ca2806b 0x9c55282c30142 0x2d1c55388d9153a 0xdac47f8aad16ee)) (q (w 0xf9a01fc0a1006a 0x2ddc15c85ef0232 0xfec651803f1a16 0x28455688ff006a) (w 0x2b3c5e98464806b 0x13141f78b370922 0x208a01fc0a106a2 0x4a44fb81191432)))) (q (q (q (w 0x17ec1e5825502ce 0x10f407184670b4a 0x9c4b38cff0872 0x136c05084c507e6) (w 0x9c0868267007e 0xd360ab888e8357 0xfcc0d5889d1132 0x169201fc03f0142)) (q (w 0xd20d5c439087a 0xf94451403f807e 0xeb6050803507e6 0x334408c80b91139) (w 0x186c13383ad0eaa 0xfcc1ec80270c3e 0x2ff408680a1006a 0xfcc01f84df03aa))) (q (q (w 0xd4050849707de 0x27fc21c8966807f 0xd4050803f0916 0xd405084c512aa) (w 0x2e63dc80a0807f 0x6b40d2865d0065 0x25c425081330d56 0x21ec4488839085e)) (q (w 0x221c3e08785114a 0x9c41187eb109a 0x22720d2c16f021a 0x1d546688119069a) (w 0x2841ec861f0c36 0x6b6013810d04ce 0xfd41f985fb034a 0x38c26480a1006a)))))) (q (q (q (q (q (w 0x2e401f80a119fe 0x99c37c41a5806a 0x3e43d3879f0f46 0x9c30f861b19fe) (w 0x2e405083f307b2 0xeb20d2c035034a 0x434133816f035a 0x262c1d6434d804e)) (q (w 0x28401a83f30d72 0x137c0ea81ac875b 0x28401a83f3034a 0x3d41a883ac8763) (w 0x9c133834d0762 0x69426f81d507d6 0x434050803507e6 0x1e8c5108458834b))) (q (q (w 0x1ea43ce87a10f26 0x9c0b781710f1a 0x1324050803507e6 0x33a0d2c03f034a) (w 0x1f0441c80cf89a2 0x228441188991122 0x28401a83f3004e 0x4cc46a434d82de)) (q (w 0x5bc43b87bd106a 0x1f14067883c875b 0x5bc6708505113a 0x186c3aa83ad069a) (w 0xd3405083d90c3e 0x209c0ab881e819f 0x33e013834d019e 0x1e340abc1331475)))) (q (q (q (w 0x1e543ce87930f4a 0x75421685f5019e 0xd41f985ef09be 0xfc0d28d6b04ce) (w 0x259c050816f004e 0xfc26480350142 0xb0408c8114807f 0x21ac013807d12d2)) (q (w 0x8c01a83f31596 0x8c01f88710142 0x4f40a086b8807f 0x1a1c12c818a819f) (w 0x4662be85550aa6 0x57402d82fb0edd 0x313c536828301c6 0x318c32082dd0172))) (q (q (w 0xd2c2d385e915a6 0x1f043d184a1057e 0x208c1f7816f02e2 0xfcc35c808b004e) (w 0xd4405083eb01ea 0x313c071876e834b 0x26e42f78d290bea 0x208c43d87a3034a)) (q (w 0x13246b583b7004e 0xfcc1f789670cc6 0x69601f80350142 0x137c4bb867d09f1) (w 0x187c30d834f0172 0xfc01a80a107b2 0x250c44740b9834a 0x5bc43b87bd112e))))) (q (q (q (q (w 0xfbc4b386630992 0xfc01a80a107e6 0xa4212cc0b9034a 0x2841ec861f0c36) (w 0x6a43828b9a8523 0x253c3d48c2d0336 0x1284095434d8c36 0xa443d088790f7e)) (q (w 0x3d41a883f5069a 0x13240b78d6b07d6 0x38c2d381a50cc6 0x2e4320843b08d2) (w 0xfc4b383f307de 0x19c12c80a1006a 0xd401f83f30baa 0x259c05c8baf0142))) (q (q (w 0xfc050803507e6 0x19e5fe84c8807f 0x2e605083ef02de 0x2b2c435894310c9) (w 0x2e43db80a107e6 0x45401f8023006a 0x9c011803f00fa 0x1dc634883c806b)) (q (w 0x9042818b9b1752 0x1ab40cd88bf09f6 0x5cc30d842f12e2 0x137c013817104ce) (w 0x45a01fc0350bf2 0x1e40e6862f01a2 0xefc2ee827b0316 0x19440088687131a)))) (q (q (q (w 0x156423b89ad117e 0x129435486ad0486 0x8f4522810911b6 0x1b8467d8635085e) (w 0x205c41387930f5e 0xfc40a87cd103a 0xde41cd805b0082 0x38c0ae8161092a)) (q (w 0x119c23486010676 0x2a8c21684150bf2 0xf6430f861b07f2 0xd405084c502de) (w 0xfe013817104ce 0x2da2068c5f90069 0x25c404f80e501d2 0x1c4c28b81c9039a))) (q (q (w 0x177425286870d7e 0x33e433f847708ea 0x260c45f864b0bbe 0x10bc35586ad0d5e) (w 0x213444387c10f46 0x217441188a30fd6 0x5bc1ec861b007e 0x13a4013817104ce)) (q (w 0x1dda01fc0a101a2 0x11a430080e300ee 0x1e1c3c28aa3082a 0x5cc068803f0eea) (w 0x5c413380350142 0x2cb4551403f804e 0x294208ac0a107f6 0x11d41a586a9094a))))))) (q (q (q (q (q (q (w 0x33e421784d108ee 0x1e8c45088910bbe 0x228c42688870f82 0xd423c803f022a) (w 0x5c4133816f088a 0x20da01fc0d1004e 0x11a430080e300ee 0x226c44c8aa3082a)) (q (w 0xd4050803f1042 0x344013817104ce 0xfec53784c8807f 0x125c1a541158142) (w 0x228c1608cf90992 0x34401381151046 0x135201fc03f006a 0x11a43d4860101c6))) (q (q (w 0x454454841502e2 0x20a445280d11546 0xd40508027007e 0x45622780a0807f) (w 0x45e44d872b1075 0x156c2a884a309c5 0x24743eb8a2b0a22 0x10c01a84790cca)) (q (w 0x10e2ba817302de 0x45c02182911139 0x1aa43b080a107b2 0x1ab445f86ab1306) (w 0x99c21786af13aa 0xd43008171004e 0x1322021c03f088a 0x3440218035022a)))) (q (q (q (w 0x25c406081ac8087 0x244c5a380e30916 0x284537837106d6 0x3060138829006a) (w 0x275428985d70231 0x11d435586af0eaa 0x1ea42ef89e308ee 0x186c0b781710f8e)) (q (w 0x15d405083d90c3e 0x223442887f5113e 0x9c41482c11152 0x137c06084c8822b) (w 0x34402188ab022a 0xfe01a85f3007e 0x295a021c9590141 0x119c1e3849502ba))) (q (q (w 0xfac19c841508d2 0x10e02180a107de 0x2e4201fc03f006a 0x2842558a6f115a) (w 0x100410483388183 0x11a40ae8495173e 0x10c05080271602 0x30426481731ad6)) (q (w 0x15ac4cf880a8087 0x20e43b7825f01c6 0x50c354860111ae 0x1e8c15f86b915ba) (w 0x229441188991142 0x10846b580270c3e 0x10545518ba106aa 0x137c0508b910086))))) (q (q (q (q (w 0xfc01a80c10bf2 0x2a1c281811281a3 0x2845c88043082a 0xfc01a85f909be) (w 0xfe01a85f301a2 0xe245518a0b1571 0x125c01f83d91566 0xd425384ab0142)) (q (w 0xeac01a84a712a6 0x3b461140438142 0xd24416852101a3 0xfc03e84c104c6) (w 0x44e01a85f9004e 0x1e8c41c80d11141 0x1e8208ac0271046 0x2a140e741198522))) (q (q (w 0xfc03e81190522 0x1cac4094119804e 0x9c08b81191042 0x22a208bc0a107b2) (w 0x20a43d4883f01a2 0xfc03e8115022e 0xfcc01a85f9004e 0xd430080a10226)) (q (w 0x132201ac0350be6 0xd601a81710086 0xd469185f71905 0xd201fc3e7092e) (w 0xfc54e40438bee 0x3462fe8034807f 0x11a201fc48b007e 0x2ddc19c8439184a)))) (q (q (q (w 0x2a941af804308be 0x2841d58027155a 0xae42d3834a8227 0x2841b88d0b0bca) (w 0x44c060838914de 0xfe24b848b007e 0x12943b0847b141d 0x1aa4072847709ca)) (q (w 0x308c20f81091a46 0x8c30f871715ba 0x97c64182c307ce 0xd7c0138aa508be) (w 0x2a9c0218a9d1ace 0x95c14040c1807e 0x136458b40d381a6 0x34c36285070d82))) (q (q (w 0x128c2e182dd038a 0x17ac2f284a10c0e 0x140c5fd855d04ba 0x2841ec86b30d36) (w 0x5cc0b78717006a 0x1abc4ea86ab1306 0xafc30f861b063a 0x34e0138aa5154e)) (q (w 0x328c1fd81e71545 0x34e55680a101a6 0x134c274808306b5 0x18e420187030b36) (w 0x5ec422846908d6 0x3940748129025e 0x28ec62682ed01c6 0x117c5bb825f00ee)))))) (q (q (q (q (q (w 0x25ac46b876101a6 0xafc18e87170d52 0xd7c06084c902de 0xf9c5538aad154a) (w 0x284013861f0c36 0x34401f80350a66 0x5fa01fc0350bfe 0x67444188351092)) (q (w 0x286461681a9034e 0x17f401140778c36 0x1dc13085b48107 0x3ec4eb820b04ce) (w 0x15c020808d0ca6 0xf2c1e38167028e 0x2cdc234846701c6 0x259c5fe80f50872))) (q (q (w 0xfac01a83d90c36 0x8c03e83ef07e6 0x284262803f004e 0x231c41140778916) (w 0xc8435789d50afa 0xe5453686530a9e 0x4a40a3815f00ae 0xd41ec861f0c36)) (q (w 0x8c03e80a107e6 0x29b2060c16f004e 0x75424885470116 0xd4405083f3006a) (w 0x1aec250837481a3 0x1f8435a86bd129e 0x98412583ac81a7 0x5ac07d80e30b6a)))) (q (q (q (w 0xf6430d808b011a 0xfbc1f983eb006a 0x99c02180a1007e 0x34c3c740e5804e) (w 0x10c01f80c101ca 0x3d4013826702de 0xfc1f5835101a2 0x8c03e80430142)) (q (w 0x1de03b84c9004e 0x55a060c3cb08d5 0x1f3c35d878f057e 0x9c3f087d30d6a) (w 0x34e0d483ac81a3 0x204c3d781331449 0x9c11480d31036 0x186c19086a91186))) (q (q (w 0xec32940d38c3e 0x2b7c409403b80ba 0xf6401388291046 0x2b7c3d140e58142) (w 0x39415f87a90f2a 0x34c15c85eb0a06 0x11a40ae803b03c6 0x23432080fb0876)) (q (w 0x344045839514da 0x259c05c86630992 0x1f403b835101ea 0xf64013861b0046) (w 0xfbc1f983eb006a 0x17f402180a1007e 0x8e01a85ff006a 0x1444ff8a4f1541))))) (q (q (q (q (w 0x2ab407c81650e22 0xd42fe802302e2 0x3e406089248077 0x52c01d80230142) (w 0xd40418035004e 0x288a011c0350be2 0x12f4455883d0ac6 0x2ba465d8241004f)) (q (w 0x246201ac023052e 0xc3c01a803b9a56 0x230201ac0231442 0x2ba43bd8cbb0482) (w 0x11ac2fd85f70bde 0x251424088ec807f 0x66c19086a91186 0xadc0f083010572))) (q (q (w 0x34ac3d589c30566 0x17dc24b8035007e 0x168c201846b0bf6 0xd601185ef08d2) (w 0x47443c88e70769 0x230c4a289830902 0xc6401186a90d56 0x32ec3828301007f)) (q (w 0x179415c80150ef6 0xd6c01a8af10bd2 0x16740a3800900ae 0x11a423584030846) (w 0x5cc0af815d0176 0x125c266816f02e2 0x4a42fd85f70bde 0x3fc4e640358046)))) (q (q (q (w 0x19ea021cae1028e 0x1b1c4a783fb1416 0xce40c68191031e 0xce203bc3d9020a) (w 0x12bc09b80771226 0xeac26284970086 0x204c17687ae80ef 0x25ac46b829d1036)) (q (w 0xa5412a83190d52 0x291412080110336 0x14402b800f09c2 0x1f64818139060e) (w 0x4a403e80271181 0x99c16f802307fe 0x1f625e8820804f 0x904180856303da))) (q (q (w 0xbac12a81ab09ee 0x235c4c1811d0446 0x125c19086a90d56 0x17ec48185f70bde) (w 0x99c01380231a56 0x38c0838b0108ce 0x5a44928439087e 0x14405d8ae11666)) (q (w 0x17bc03b813900ae 0x131409485fb0bee 0x258c36f4027806a 0x221414c4077913a) (w 0x24fc0f682a31096 0x8c3b2869d068a 0x208442b87748107 0x215c43140a1902e)))))))) (q (q (q (q (q (q (q (w 0x20c311889f0f16 0x1a0a03bc0770142 0x218c440895f00f6 0x20e011889f0f16) (w 0x28631486231149 0x227c4318a331101 0x17942ce84668173 0x9da060c37106d6)) (q (w 0x11a423384f3020e 0x79c67785e5001e 0xce459980430872 0xeac01380c117fa) (w 0x17ec2f78035098a 0x4cc1dd8300804f 0x1aec61986c7129e 0x3fc0828c390fa6))) (q (q (w 0x271201ac02302c2 0x1f84363894f0c4e 0x100c21180290fb2 0xd4234846b02d6) (w 0x17ec2fb85ef1206 0x2f0c1b4899a806b 0xd601a8043820e 0x41461381890355)) (q (w 0x17bc0b28ae101fe 0xd60138497006a 0x304353841b0d79 0xce45518adb0cf6) (w 0x63c363894f0626 0x4140c681830322 0x13340b283d901fe 0xd40b784af0966)))) (q (q (q (w 0x17ec2fb85ef0086 0x109a01ac023004e 0xe9c02e831903c6 0x261c18c40438766) (w 0x119c27981ab04aa 0x14bc02184bb0872 0x17dc57480bb1936 0xc02021c5ef098a)) (q (w 0x17dc2f7804300ee 0x189c46540438046 0x20b441b883f1466 0x17bc24b80431062) (w 0x8c2fd89030bee 0x1de59d88808087 0xa5402e82551711 0x36c1d983a701a3))) (q (q (w 0x342069c00f0976 0xcdc21f839700de 0x326c121801101a6 0x3461d3839680df) (w 0x93410d821300b9 0x153c2c581db00de 0x1aac46b89830c1e 0x27bc18e85a70d52)) (q (w 0x34424b80770c4e 0x358c41f406f95d2 0x17dc133804300de 0x240c2f78307098a) (w 0x10e01182df0bf6 0x20e201dc0230075 0x20dc41f87b108b2 0x10c01d406f9062))))) (q (q (q (q (w 0x41c0b0890304ce 0x5c456685fb01c6 0xed403e81588077 0xc6435488c311ae) (w 0x12f441e40438046 0x10e01180431026 0x284471407d84ce 0xae40cd8667045a)) (q (w 0x1dec15982b715d2 0x1c408f890900fa 0x5ac4cf85a306b6 0x17dc01d846908d6) (w 0x2ec56680090bf6 0xee0b884c50bde 0x235c17588f700ed 0x1f601183190d52))) (q (q (w 0x78c03e8b43107d 0xecc2f4805d0572 0x79c58084bb0b3a 0x2ec2fb80d116a6) (w 0xd401d84c50bde 0x8c2fd8903004e 0x291410d825280fb 0x2e2069c05d047a)) (q (w 0x235c37a86a915ba 0x21e206dc2eb0d46 0x4cc32440e593ba 0x25144c180e508fe) (w 0x100c18e86a90d56 0x12dc03b84670c4e 0x170c2f280db09ea 0x26140e982dd0386)))) (q (q (q (w 0x1c1406981e303ee 0x53a069c0230012 0x7b402e87bf00be 0x1f0202fc0db03c6) (w 0x39409987bf14be 0x19744c1805f00ee 0x34c08f81ef0d56 0x17e481806f159a)) (q (w 0x1e8c3b687590f29 0xafc3d087a90f32 0x125c03e87ab00be 0x2b342fb80d10bf6) (w 0xec0b885ef0176 0x1e0a02fc027006a 0x27540f688e116f6 0x7bc31386af11f6))) (q (q (w 0xfc03784b700ee 0x179457882b90a06 0x100c2ce835b0bd2 0x224234846b023e) (w 0x240c02f807102c2 0x242fd85f7092e 0xec2f780bb159a 0x179201fc027006a)) (q (w 0x11ac2ce835b0ef6 0xec01f810708d2 0x2ec01a8009004e 0x3474021403b8bde) (w 0x1c408f81e704ce 0x19a4200810701f2 0x2aac0b2816715c2 0x17bc05d803b099a)))))) (q (q (q (q (q (w 0xd456685fb0bee 0x2c64470403b804e 0x1a04041822b02a2 0x199c050876713aa) (w 0x30401189071a3a 0xdac233859f09f2 0x41c551840106e2 0x594334807107b2)) (q (w 0x12bc02684b3099a 0xd4566803b02de 0x17ec2fb85ef004e 0xd665d8c14804f) (w 0x23da01dc2170b15 0x94235403f8046 0x11ac1ad80438052 0x220202fc107121a))) (q (q (w 0xeac3f9406f8c4e 0x20e2948b9880fb 0x1fa2050c02316bd 0xdfc57240c18186) (w 0x34631588608187 0x2332069c62b10fd 0x99c18d40db8046 0x51c2c9846a81cb)) (q (w 0x8fa02fc05f020e 0x221456c40e9848e 0x8c47a40f58fce 0x189c31588aa8213) (w 0x11ac2018ad68227 0x2c0208ac02308d2 0x8c3b241178872 0xff40b984cc8233)))) (q (q (q (w 0x47e011865a823b 0x11fa095c5290b0d 0x4be011837f0742 0x9c58081171739) (w 0x54651488608297 0x120a0abc02308b5 0x8c24041598046 0x5fe011847e82f7)) (q (w 0x118a0c6c02308c1 0x8c243419d8046 0x69e01183c0834b 0xef20d6c0230785) (w 0x8c1e241c58046 0x73e0118b42839b 0x18820eac02315c5 0x8c39941ef8046))) (q (q (w 0x88e01183008437 0x2faa115c0230e35 0x8c48342478046 0x95e011874c8497) (w 0x35c212cc0230c85 0x8c468425d8046 0x35e01180d684c3 0x305a131c0230a69)) (q (w 0x8c48c42818046 0xa4601286da8047 0x2b9a14ac1290349 0x7341ee807500f2) (w 0xa6619f837f0e8a 0x1b5414ec8bd0631 0xb7e31388a88587 0x2962176ca5912b6))))) (q (q (q (q (w 0x2b42938b8d17da 0x2fb2176c3f305da 0x29bc0a543018a4e 0xc4e5f882de8297) (w 0x1c403d823d0445 0xc6c16181a68637 0xa2c1bf8331042a 0xae42f9861910fa)) (q (w 0x2b4c2f48af70b0a 0x17242f8889b0bca 0xbb442f861d12b6 0xffc3c383fb07b2) (w 0xb0e16f83131546 0x20a216fc62710e5 0x189c3d442ed8c4e 0xc8631388968627))) (q (q (w 0x1e2a198c02f1a01 0xd16313886300f6 0x6721a4c62710c5 0x2fc06c434b8806) (w 0x227a1a6c4430b4a 0x24dc3a28837007e 0x1d1407a81c4807f 0x66c277870d0da6)) (q (w 0x3ac0738471056e 0x1b9c0ce815701c6 0xd3420185a3007e 0x2e542fd85f709b6) (w 0x17042f28503085a 0xc4c0b78321067e 0x1b9a07ac4c902e2 0x17dc2fd819d007e)))) (q (q (q (w 0x3b414684430806 0xc4c07a82ed05ba 0xf642f48ad302e2 0xd243b48321067e) (w 0x170426385ef05be 0x132419a8a5903ce 0x1ba01fc2c31586 0xb0c2f7803f0bf2)) (q (w 0x161c2e08d6c807f 0x9442c740f58bca 0x94630e831883cf 0x27d458180091909) (w 0x13bc0388c1c869b 0x24dc46e8223039a 0x96437981e312be 0x20fc03b837f0172))) (q (q (w 0xd2419f8627113e 0x2d4c2818321069a 0x2ff42fb85fb01ea 0xfc24b82c30c3a) (w 0x2ba205cc2df00de 0x227a1a6c5270bee 0xd3405c434f8c4e 0x253a05cc03f0586)) (q (w 0x28f21a6c1a3058e 0xde435083d30d02 0x257c099825905d6 0x18742fb85fb107e) (w 0xfc1618027092e 0x96631380b900de 0x5d4293834703b1 0x119a0bbcbfd02ee))))))) (q (q (q (q (q (q (w 0x9da0ecca9317a6 0xd3408385fb09b6 0x299c25d88eb0346 0x2ec07a851d173e) (w 0x9c26688eb02ee 0x189c01f80b90586 0x1f1c12c822314e2 0x23ac0bb861d0c4e)) (q (w 0x2e41618027099a 0x31c0a340b9807e 0x3040b4816500a6 0x6ac2fd8283060e) (w 0x2bdc2c285f709b6 0x1da42f28ad30bd2 0x13145518bfd0b82 0xfc16180b907f6))) (q (q (w 0x87431387f680a7 0xfec47e80ad03ae 0x306313878a8173 0x17942f585c30171) (w 0xb0c0298a6f0a4e 0xb0c2f7803f807e 0x8ec469823c80a7 0xdfc051886a8173)) (q (w 0x2b0c03e84ba81eb 0x143c1478cf482ef 0xa3c16e41a395e2 0x137c2a18abc8357) (w 0x82616e820903ae 0x2f4c21c8a710ba5 0x149211ec10708d2 0x17a212cc213199a)))) (q (q (q (w 0x341213bc2d5191a 0xa3e5c181bd06a6 0x6e464882591385 0x40608089cc84b3) (w 0x17ac2f485271761 0xd1e62d852c860f 0xd921a6c1d7033d 0x17d45e24351858a)) (q (w 0xd562e48af086a7 0x5620e5c1cb0a31 0x224600435b8262 0xd960078ca086bf) (w 0xa1e14380bf04f1 0x4221b4c30d0045 0xe94645436b8622 0x274c4d08cd886eb))) (q (q (w 0x2a621c4c0df01ee 0x1bbc0d243958ea2 0x1cb40d243a18d9a 0xfb402e43a58b36) (w 0x9c40c143ab87a6 0xeb615a82b3036e 0x341c2d489751511 0x1f544bd8b748763)) (q (w 0xed60dc85008767 0x5aa1ddc1bb194d 0x124c17c43bd85f2 0x38406643bf8bfe) (w 0x6dc65340e1884a 0xf0e1bf8a168783 0xad21e2c5a91511 0x9f40be43c794ea))))) (q (q (q (q (w 0x4141e343c9841a 0xf2e5d2806c878f 0x69208fc409023d 0x13445b043d78812) (w 0xf962f8889887bb 0xfa60d283e786fe 0xfc2c88a7714b1 0x9421f6c1130422)) (q (w 0x10f408985e90572 0x1bdc45e83a70672 0xfcc581837902fe 0x102424b85911716) (w 0x149c537806f007e 0x296408982df07da 0xe9c1cc42518422 0x3b40b883128733))) (q (q (w 0xff6313883e87db 0x5ec1fe862700ed 0xfb40ce86e30dde 0x814118827705da) (w 0x17fc3298213070e 0x1334585807d0256 0x16442638b8b092e 0x84401f806f0812)) (q (w 0x2e9c189412b8226 0x291c0ce810f05da 0x198432286e5029a 0x91c4d886f70de2) (w 0x102431387c700ee 0x44c108803f00de 0x1dc2ff83fc80ef 0xe640958339087a)))) (q (q (q (w 0x2e2c190833f092e 0x2ec12883490b22 0x84401f82df098e 0x15cc03b412b8226) (w 0x1b8c50185ff07fa 0x1bc20483ed033a 0x8160898211007e 0xa243298201160d)) (q (w 0x1744585807d074e 0x1dc21e85e30672 0xbb42ff8a7707fa 0x133405d812b040a) (w 0x2e2c190833f092e 0x84401f8591098e 0xb7c12883490226 0x1f45c68a6e80fb))) (q (q (w 0x84401f8591098e 0x2e345fe407d8226 0xfc2c884c700fa 0xd3a03ec1130422) (w 0x29bc037840907ba 0xb7c57485030a4e 0xc8424b82510692 0xfc2c884c71716)) (q (w 0x1f603e81130422 0xfc095c59114ed 0x60a102c2110226 0xadc06680310112) (w 0x16640af8255072a 0xb542d38cf50882 0x20c2f585e5003e 0x67407183ed05da)))))) (q (q (q (q (q (w 0x1b343678a030dca 0xc841ab833f0faa 0xb7c089803f0b22 0xfec1ec82510692) (w 0x81426482111546 0x8b4111401f80e2 0x8942b285890486 0xcec27f819b03a6)) (q (w 0x1ce43428937035a 0x2c7426785950e7a 0x2bc42d385cd0bd6 0x44c01f861d003e) (w 0xfec1ec82510692 0x1c4108807d1546 0x10242fe806e803f 0x44c108803f003e))) (q (q (w 0x2fc221401f85be 0x2f545c082b70bc6 0x13141f682ed056a 0x2a8c089803f0b22) (w 0x1da018c0e30422 0x132424b8bfd087a 0x17fc0ce83fd0062 0x66c2fe806f0812)) (q (w 0x1b3c3728a6b09de 0x1474190833f0faa 0xfc038801f0a06 0x9441a482df0226) (w 0x1f455183fb07b2 0x4a4516401f8422 0x1bbc372817b033a 0x5aa018c6cd0d9e)))) (q (q (q (w 0xb540e18b5d0056 0x194c656823f070e 0x7141a283790446 0x17a42c280310faa) (w 0x17fc53b8ad315ee 0x7c1ff83d90c3a 0x2a8c21e8bfd092e 0x16445c58321067e)) (q (w 0x1bc20482510692 0xb7c03e83fb14de 0xc60898211007e 0x280c5178b550b31) (w 0x67437586e30d32 0x84401f83ed04be 0x32b41e840778226 0x17a42c285cd0382))) (q (q (w 0x20c2ff85eb0a1e 0x440068ce2817f 0x27a066ccad001b 0x1b940ce8bdf0222) (w 0x6b436a86cf0c9a 0xc4c0668223068a 0x20c05f82d505b6 0x164430e807705da)) (q (w 0x2a8c1ec82510692 0x7c03e83ff0182 0x17fc1fe80310992 0xb7c2fe806f0812) (w 0xc60898211007e 0x88c39e834512f1 0x66c0e980cd0b2a 0x13fc2d385cd099e))))) (q (q (q (q (w 0x14745788b1d0a1e 0xc419d833f0642 0x7c2fe806f0812 0xb7c089803f0c3a) (w 0xfec1ff82510692 0x7e108807d1546 0xcec19f87230641 0xd2416f81130422)) (q (w 0x1f6c24a403184a2 0xadc300815d07fa 0x165c204825500de 0x13242d3843b0b2a) (w 0xbb40cd82050bca 0x13ac0cc84f10a06 0xd3c55182df09a2 0x29ac3668a030e32))) (q (q (w 0x137c01881ad0d9e 0x44c01f8591003e 0x8441ff83450692 0x1de03e83d904a2) (w 0x1ac28a801118b9 0x97c0cd82ed056e 0x29ac2cb84f104aa 0xfe436686cf1406)) (q (w 0x13241a784d10062 0x10ec2e685a714ee 0xb441fe8aa30bca 0xc8403b82230c02) (w 0x164400f84df16a2 0x94403e83fb007e 0x1ae30e82110226 0x341218c351801)))) (q (q (q (w 0xb4403581ad00e2 0xc41ec83490c02 0x2d4419080770446 0xfc2c8801f09be) (w 0x173430e825107f6 0x1f455181130bca 0x1bfc482406b8422 0x169c035806f0812)) (q (w 0xf641a482df0bca 0x2d4419084d10062 0x1f41fd859109be 0xfc00f834f04a2) (w 0x3302035c1130422 0x313417681b70556 0x180411f83fd0336 0x24140d6806f00e2))) (q (q (w 0x1c3c38686990da6 0x1ac281858509d6 0x187415c80770446 0x134401883d90692) (w 0x164426f8b510642 0xd3c128807d07f6 0x44c108803f003e 0x4fc66c82ec80d7)) (q (w 0xe1c24a825f03ee 0xc6c1bc83fd0446 0x7142cb8601068a 0x1b4c501806f035a) (w 0x2d1438687070812 0x169c21e85cd09d6 0x17a428185290b0a 0x134403585eb060e))))))))) (q (q (q (q (q (q (q (q (w 0x18740188b510642 0xf64128834905be 0x30455183fb07f2 0x164426f807d07fe) (w 0xd3c0898211007e 0x7f40c1401f803e 0x8fc18d8c3b0c06 0x187403883450446)) (q (w 0xffc060803f0b22 0x106420a83f30692 0x2a8c21d85e50b0a 0xc61088113003e) (w 0x9f41a181a1065d 0x124272820d016e 0x13ac45784ed05ce 0x33a429d85950b36))) (q (q (w 0x1c645018a6b034a 0x134436686cf0dde 0xc40d3406b86fe 0xf64299837f00d6) (w 0x1bc20183210692 0x10ec2f28503082a 0xfc2c88b8d1602 0x7c1088aa307e6)) (q (w 0x31bc01a40318226 0x80411f816f028e 0x1c41a2831b0446 0xffc06084450c3a) (w 0x17942c284190692 0x2c0421d84150bfe 0x16445c683f31546 0x844089801f007e)))) (q (q (q (w 0x8fa035c031069e 0x23bc2868201006a 0x69c0f185b0806b 0x1a543408937045e) (w 0xd411181a9189a 0x5bc02f82ed05ba 0xd241ec861d02e2 0xc1c15c84190642)) (q (w 0xff42f2858515a6 0x10ec57b84150bfe 0x13741fc8aa31602 0xfc2c88b8d07e6) (w 0xd3c1088113003e 0x822018c06b0062 0x17342348121020e 0xc457881a30a1e))) (q (q (w 0x44c00f803f0b22 0x45a018c2111546 0x2a8c01884c91716 0x164400f8b8d07e6) (w 0xc61088113007e 0xc5c0c88c370445 0x8f407f82ed05ba 0x140c1908a6f0c3a)) (q (w 0xcec4758a770a52 0x2e345c5814b03b2 0x38c108803f0b22 0x133421c84690242) (w 0x131c21e85e90572 0xd6089801f0062 0x2940cb809513d9 0x1ac6af82dc80d7))))) (q (q (q (q (w 0x65c04a824c80d7 0x1be05285e90ba2 0xf4c037823d00d5 0xd40bb8339173e) (w 0x52c2668bff14de 0x131c53b85291716 0x164400f8b8d0062 0x7e1088113007e)) (q (w 0x7c1f9877114b1 0x15431686b88063 0x31447583d5079e 0x13f44b3846708d6) (w 0x7c0188967098e 0x318c0cb8c96806b 0x137c229803f85ba 0x48459b841715a6))) (q (q (w 0x313c4aa85c90bd2 0x17c4695801f175e 0x17c400f406b803e 0xd4018806a80df) (w 0xd62fa801e8063 0x311a035c62b1079 0x256c59a8a4d0be2 0x34ac52c84ab07e6)) (q (w 0x18ac4534077803e 0x2964309807680fb 0x179203bcd2b003e 0x17d410340838b92) (w 0x27e109801f176e 0x326c0eb8bb30bd9 0x94c1f783eb0466 0x84c04f83f3049e)))) (q (q (q (w 0xe1a04fc077003e 0x17a41458ad3042a 0x1724256856f0c32 0x7c1f783eb0672) (w 0x15a410a8618814b 0x1dc1f980a4816f 0x149c1ce8b02814b 0x162c2c68bb70ace)) (q (w 0x18b445040bf86de 0x3162f280768183 0x18b4436840910f5 0x67400e8ad48223) (w 0x237437484f1164e 0x8ac39c873b0706 0x226444884d10b2a 0x1fac426888710f6))) (q (q (w 0x169c088862d10da 0x2bc4dd80c1018a 0x2c0c04d818506c2 0x2c3c1ce833b15f6) (w 0x125c0f185d5176e 0x29405f84c70962 0x7c0188077013e 0x746448b0e803b)) (q (w 0x7c05284c70962 0xc041f8401d80de 0x7c03b8a5912b6 0xdb42f88b0e8063) (w 0x12c419c80770bca 0x184400f84c7095a 0x88a037c01f098e 0x235c17588e1008a)))))) (q (q (q (q (q (w 0x20e409983190d52 0x17a415c85f10bea 0x172400e861d175e 0xfac19c801f00ee) (w 0x1f0443d806f07de 0x17a200ec0310c5a 0x17242f88ad3007e 0x25540b88077003e)) (q (w 0xfbc1f58339003e 0x5bc00e803100de 0x30200ec01f12aa 0x7c20480318bde) (w 0x742f9801e807f 0x116315889c803b 0x1f12037c5ef003d 0x1de099816f0c56))) (q (q (w 0x1f0204dc62d1071 0x18b443d409f8c5a 0x2fe31687a2814b 0x72062c62d10d9) (w 0xfd400e411382e6 0x7408984cc803b 0x44e37a8a32803b 0x1f208bc40d0349)) (q (w 0x2fa40d341218586 0x52e30e862b12c6 0x18ac3d380ed104d 0x666315882682ef) (w 0x38c27689bf0501 0xa1438082b30336 0x68e31588948343 0x26a0d4c5f50135)))) (q (q (q (w 0x22420e1c5f50266 0x1c46b041d98c5a 0x2172102ca7f1576 0x7aa104c01d0c5a) (w 0x5fa0f5c173023a 0xcfc20481c50eae 0x18b41f3801e8423 0x2c7c4114213814a)) (q (w 0x14040d281b90dee 0x26c06084df0812 0x7c2f885f50bde 0x18457342258c5a) (w 0x1bbc04e81a500ca 0x69c36a86cd0c9a 0x84c112822300f6 0xf6444387eb0c3a))) (q (q (w 0xd0419d80a5098e 0x1e1419f81d9067a 0x13240b7809f0c5a 0x7c0b7809f0386) (w 0x13240b980a50992 0x1960b984c880c3 0x29204ec90507c9 0x127c35b403f807e)) (q (w 0x2b640d2817f0262 0x39c075847108de 0x1b9401f819d02ae 0x27436686cf0dde) (w 0x7c030816f013e 0x18b4443884d0fd6 0x29426484c707b2 0xfa201fcd6b017e))))) (q (q (q (q (w 0x1bbc2fa809b0266 0x5bc04e809f0d9a 0x131c1ec84c9003e 0x11a4201862d014a) (w 0x186316803f10da 0xafc0608a2f0351 0x1b5441185ef0d32 0x184071809d020e)) (q (w 0x29426383d9003e 0xfc4368d6b017e 0x17bc25c40618c5a 0x19463980610676) (w 0x7400f803f10da 0x7c2f984c70c5a 0x1b9c49b809c807f 0xa340aa816480c3))) (q (q (w 0x3b43d18123024e 0x444030819d01c6 0xdcc1b889bb0182 0x2944ad8d2b098a) (w 0x7c062803f0956 0x44401840618c5a 0x27436786e5033a 0x18469c80bf01da)) (q (w 0x31401f84ab014a 0x2daa030c62d003e 0x76429189bb0be2 0x184032c33b067e) (w 0xfc4ad8d2b1046 0x186316801f018a 0xfc4ad80651a55 0x2b62032c0c5003e)))) (q (q (q (w 0x11bc059809b81d6 0x2fc2cc817f033a 0xb6c2d3811117be 0x26ec2f585e50182) (w 0xd8424b88870fd6 0x12ac052862d12b6 0x34ac062801f007e 0x11bc096809a8167)) (q (w 0x2f7c108817b033a 0x125c44387eb0222 0x294316895b06c2 0xfc25a809f0956) (w 0x2fc01880c5003e 0xdc42918d3903b2 0x1bbc50186e50166 0x19404e86cd0d9e))) (q (q (w 0x2944ad8d2b00c2 0x18b400f803f0956 0x18614e870e8063 0x18b428183dd07c9) (w 0xfc25580a5092e 0xe7c0ec80c1003e 0x1bc25580c10222 0x7c01f8d2b018a)) (q (w 0x73403d822280cb 0x1bcc41189371242 0xdfc609817f01da 0x17c430e889909be) (w 0x30408880650a46 0x29424b8d2b00de 0x7ac3c280c50956 0xc41ec8d39017e))))))) (q (q (q (q (q (q (w 0x18b400f803f12b6 0x774010803880cb 0x148c2f5837709fe 0x19419d833f03b2) (w 0x7ac01883d91a72 0x7c01f895b1a56 0x9c1e64021818a 0x256c25584ad0042)) (q (w 0x7400f8d2b007e 0x9e30a81e68043 0x1792018c4b51acd 0x2b0a01ccaf1191e) (w 0x7c01c85c90c22 0x2bf4519403f803a 0x1a5c49b86f5120a 0x1141338a2f0d2a))) (q (q (w 0x41c01f819900d6 0x27fc234833b01c6 0x17d42f8801b08ce 0x10242018021003e) (w 0x1dc01a806a80cb 0xd6010801f075e 0x2a8c56185e3004d 0x7c2e485cb136a)) (q (w 0x9e00f89b51582 0xd401f8087003d 0x100c010840900ca 0x14c037807c806b) (w 0x34a01ac021006a 0x1f5201fc01f0be6 0x134418d84eb0e12 0x21e419f8013042a)))) (q (q (q (w 0x1864281858510ca 0xe42f88877051a 0xf6457b85e515a6 0x131c2e483550886) (w 0x1dfc5f789b51586 0x7430e81eb0be6 0xd401f8053003e 0x1092009c0210806)) (q (w 0x160406a4035973a 0x17d441a40398a4e 0xe45f68ac2807f 0xe4041801f0042) (w 0x2b0a01cc01f0042 0x7c01086110106 0x10ac22140658bca 0x1dfa02fc05f01b2))) (q (q (w 0x1b4c3a287d50636 0x134419f84eb0e1a 0xe84051406f8c3a 0x21dc099831b06fe) (w 0x1bc3de8781106a 0x26c0ce406f8c3a 0x11c437786e5034a 0x1f541d986cd0d9e)) (q (w 0x20dc099833f0636 0x21e444787830f42 0x1bc44287e70f7e 0x17c05781010036) (w 0xa2c0138305016e 0x161421685f50be6 0x17c430c817107b2 0x256c1d784c71586))))) (q (q (q (q (w 0x7430e85e903d6 0x149c28185910062 0xe403289b30a3a 0x7c010801300a6) (w 0x140c1ee89b6804f 0x2cd42c381a30972 0x184c4ad84c5149a 0xebc0098497095a)) (q (w 0x17cc06985f1008a 0x7c2f78121004e 0x5dc15140318042 0xe630e819904ce) (w 0xe4673814b0445 0xcfc0d185010336 0x7ac00e861d136e 0x1a642f784df02e2))) (q (q (w 0xf64482833b0dee 0x1bcc49b8031098e 0x1ac03b837f034a 0xebc2f980d30bea) (w 0x17c402280130042 0x28ba01cc027003e 0x38c083819904ce 0x241419d803908d6)) (q (w 0x24dc01884c707b2 0x69437b86f30d32 0x34c090807706fe 0x17cc2f7806b008a) (w 0xebc0b885f50be2 0x8400f8013004e 0x865f680ac8027 0x131c184828b1369)))) (q (q (q (w 0xa7c11140278b96 0xc642c88170172 0x2a6401cc0c702d5 0x3f4007800b012e) (w 0x66c03084ec808b 0xb6c02f80450476 0xc0c05b82b90062 0x17d468c89b5105a)) (q (w 0x17cc28185290b0a 0x9c2c8861d0106 0x134426383ff07f6 0x21642e485f110b6) (w 0x14c00f8ac306aa 0x4c104801d01a2 0x131c56185c915ee 0x4c104801d01a2))) (q (q (w 0x13140104027803e 0xebc013895b0a4e 0x82400e80d1003e 0xae401140138026) (w 0x304c418401d8026 0x10240ce401f9076 0x9e0458d488043 0xc72018c0130211)) (q (w 0x231411140458026 0x2c0818b8080a7 0x186187803080bf 0x672032c0131325) (w 0x4c5ee406b8dd2 0x1de009898e80df 0x1b5203ec0f5034d 0x24ec03340978e9e)))))) (q (q (q (q (q (w 0x24e04983be80cf 0x17aa04ec28b19b9 0x42204fc5e50356 0x2552051c0131952) (w 0x5d403340a582e2 0xbfc17e83d080cf 0xc340368812815b 0x1afa05bc1710167)) (q (w 0x208a05cc3df07b6 0x2fe1ec83f31416 0xca060c30d0061 0xce25083230596) (w 0xaca062c6ed0e79 0x6c42b6867b0516 0x34e0db80ce81a3 0xf0a06ac1cf1149))) (q (q (w 0x21ec19f84a10812 0x21b4038860110ba 0x3542ed816b1176 0x17ec45085ff1132) (w 0x34417f87c101a6 0x17d445281b91122 0xbec1538bce81a3 0x34e06881b703ea)) (q (w 0x15b417d823702d5 0x33c06881b101a6 0x86433d40d1836e 0x34e145823b0abe) (w 0xe9206ac37f0409 0x4a444c837f09a2 0x5ac47c885d1122 0x1ae404781e51386)))) (q (q (q (w 0x10244d0825504e2 0x176c436860110f6 0xadc0688aa91142 0x1a7c35c40d981a2) (w 0xadc4d0827105e6 0x4c08480d101b2 0x36663389c281a3 0x3f408189c90d71)) (q (w 0x19ec0eb80ed81a2 0x904040825281eb 0x342040c1fd1922 0x14417d410181fa) (w 0x94080819103fa 0x9614580d10552 0x902028c1950101 0x3d40128051146a))) (q (q (w 0xbea012c0d10556 0xaac22680d302c6 0x7d40cb80d10552 0x33c17d4025804a) (w 0x3441488241055a 0x9468786b90112 0x336a028c0d10522 0x8d410c8253159a)) (q (w 0xbc415881b101da 0x94068805105de 0x940fe8a34804b 0x2a3c275402581a2) (w 0xcfc268811914d6 0x2065ad854080a3 0xc9c195853b1095 0x15602a8374819f))))) (q (q (q (q (w 0x8ec068c2430fd9 0x3432069c26918aa 0x34c2f4825b18fe 0x3b615681fd0552) (w 0x3d60818271030d 0x216c42c8c3f10a5 0x82080c85510be 0x7f40694021867e)) (q (w 0x446039887881a7 0x271c2cc412190fa 0xfdc30083968247 0x1fc03480ab00ba) (w 0x3dc01e81410492 0x9a43f681fb0012 0x6742048a06807b 0x17619f81210faa))) (q (q (w 0x17602e81231125 0x26f4437807310d5 0x1cdc369810100ba 0x180408c89930dca) (w 0x29645cd83d90622 0x343419b803d098e 0x17fc2f485a704b6 0x17ac28785290026)) (q (w 0x15d4071827304aa 0x41c15682a901a6 0xdaa01ec5f501ea 0x7f4120405d8026) (w 0x2e6a039c08b00d3 0xaa42f48d0d00ba 0xab42fa80730026 0x224120405d81ea)))) (q (q (q (w 0x1024090407f83fa 0x1d845ed408b8b32 0x271c4b287250bd2 0x224444988590f02) (w 0x2b342fa80ec8157 0x1ffa069c0f50282 0xc44069877312ca 0x1ce450189d5131e)) (q (w 0x50456685a70116 0x1742f585030026 0x9cc12a82a901ea 0x17ac28180ab0bd2) (w 0x17407a8141159a 0x95413982a9007a 0x217418880508117 0x22c01288991016))) (q (q (w 0x17ac28180ab0026 0x17407a8141159a 0x95413982a9007a 0x2594365874480a3) (w 0x21f4450878719ee 0x2ac028889b10be 0x17ac2818141159a 0xaa407a803d00ba)) (q (w 0x241ac825504e6 0x3d4083805d09be 0x2002028c273055a 0x26b40d3807b01a6) (w 0xdfc4b283e30e4a 0x21b442988650efa 0x17ac281805110d6 0xf4154805d159a)))))))) (q (q (q (w 0x17fc07a8141020e 0x10ec214403d8c02 0x4c2bf40518bd2 0x22e1f181ac80bb) (w 0x1a4a055c3670395 0x6e41ac800918ce 0x7f4658810a81a7 0xac0c140ed805a)) (q (w 0x3d604a823f1396 0x40618685f50ff5 0x15143e58a5b0b89 0x1fec0a28141027a) (w 0x296a085c7f9061a 0x2460b58091152e 0x2e6c0b78967006d 0xe340b386010c3a))) (q (q (w 0x3f452d81070c62 0x1fec04881030a8a 0xb3c1d84037861a 0xf44008791101e) (w 0x2bd448680e301ee 0x1874138818714b6 0x1eb2048c30d0ff6 0xec44d480e317ea)) (w 0x204430e8473059e 0x121901a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,810744151738220686),(8,98967590600843),(9,129),(10,14429921343),(13,14362820694),(14,1515582),(15,4908882922159277873238764220268566),(16,103367400792108542871592982),(17,8590442552),(18,1080966727188471920),(19,120410483581067),(21,96768768532615),(24,62),(25,29233199626681592791980712730929811912669628866566),(26,73148498570860252624437448),(27,623991300672235800642114281518),(28,98416358219918),(29,72846414644858892733243558),(30,1121499123834839191),(31,139103656788026),(33,14429577351),(34,21475344440),(38,87971467477131),(39,16712106089),(40,9187568539678109270162),(41,12215238702),(42,119860794843279),(46,202317723664464),(47,1089973376687325319),(48,55),(49,10478165015062468829203),(50,3506238),(51,16174522521),(52,842269348726947979),(53,1932092074401251350),(54,102816552321087),(55,522480785270915134),(57,932347938948300939),(59,3407934),(62,827014676889547573699134742542),(63,102816082608267),(64,4722848421910810181674),(65,139104932921557),(67,16980295766),(69,12322933991431280402446),(70,76171182131349388753494155),(72,281784209531922796434175513350389700747310),(73,65894094963313153764573319),(75,22482518078),(76,6899906536318566621334),(77,136128068501605072126751667825461067702290),(78,136904768463029),(79,1121523862779265176),(80,316950433158366403938015133775),(81,14362787926),(82,16980238489),(84,38690090848697359949873208),(85,297137347494756763937762803746),(86,6973711529761297465501),(89,100066296062006),(91,100065826299958),(92,123314603015258981840576578),(93,1135028616763613340),(95,63174011846634748972335158),(96,59),(97,109412398870107956041179215),(98,24898437176),(102,8892389088408227872910),(103,199027308986435),(104,8892141389879100956840),(105,571996610354788220889556443309),(106,371416772350995155627658633295),(107,188030850195478),(108,8523413676186657964167),(109,27717009467),(110,66498742218954119836795020),(111,12416393279),(112,329429556983314167756427346892381201023123),(114,11807033199947460640830),(116,1085463728604979342),(118,4198951544615528829146742870098059),(120,96768768655495),(122,7637794316414841184402),(125,918844286824349742),(128,139099898372142),(132,1048638),(133,7637735758067296288814),(136,916146359274931756155043266610),(137,15827788350986566361114),(138,64985297241889629805297678),(139,12765664862996902658067),(140,28186771518),(141,463044889506038158310771900554),(142,1646737),(143,38689869393186286123597850),(144,41875590641198615480601957758549737497),(146,720660063086346303),(149,1135044010866090099),(151,32342160285473544417697806),(168,9298276038911934242894),(169,9298140914430573641883),(171,1540279456911474758),(172,1558296054712582170),(173,38689574240771459292577806),(182,100615851294873),(188,80273610948643),(189,1558296054712647706),(190,247605539200129040543652315146),(191,1558296054712647754),(192,1612416770911297634),(193,91819019944070),(194,94018043199622),(196,124804368777350),(197,14905419600110310195234),(198,1540279456911376406),(199,95117554827398),(206,1540278906820018198),(207,8929061902373466005673),(208,22107777130751814746162230067769695640298151673943),(210,1558295504352788506),(214,1504246261309030414),(215,10846928735012546469894),(218,8929264565456276480169),(223,8560329705972183711912),(224,599232499111769452597506064552),(226,1504246261309063238),(230,1504245711217672206),(234,38690238400125904376971338),(240,118209782366271),(242,932341341542989959),(247,28992077886),(249,10994520702001000833034),(259,1053944578930204810),(267,8744810635517526139046),(269,12322888955985366491143),(271,1310801),(273,11677450286),(293,12483674158),(295,131953275027600),(299,563016481593065534),(300,5050919226832352456510669782630539),(302,576523978181894170),(304,41210936217145906969877612866856222776),(305,8458081755156015649691427482067026),(306,11289668611578937106450),(307,136351656902713),(315,136901480063142),(316,1089973376486105234),(323,133053390676117),(327,1089998117309702279),(330,1558330689328922698),(332,454635022720153215127120197213664087130129),(343,828762948696924295),(350,9187564036628036321453),(355,129206576603275),(356,95667712679960),(360,1053944579802652841),(361,453139858034552657618440110166),(368,37783396497491139637010488),(372,172627285393450),(380,842269348727054478),(394,15975709130773181620266),(407,163425616307353245215308726278),(408,109413756493959),(419,8855486620552029077654),(421,1540347076876484630),(422,8929061901823307538601),(424,14905419602859089215513),(425,8892384613398117703867),(428,8523413693231168536710),(429,12765561280205473161227),(431,1085463729074946187),(434,96768768565387),(436,8590417976),(450,96218006102151),(451,98967590625448),(452,842273747377528895),(455,986403780873633931),(456,1058466322915647630),(463,139104932921565),(468,74962293182692814099144904),(469,40047192331988312521137636160897663115),(470,6899911046515867697290),(473,284757342233196325944519417870),(474,1040455772025577647),(476,6937183316949163745137512682283054),(477,8523238031402606968974),(478,842269348727013518),(480,6899906538517656944782),(482,930969599781064652067789275161),(483,64986662715332833068671111),(484,2373311824781095194888908734529546),(485,118210050654271),(491,12765664862997775466522),(519,12470404365078758055954),(521,8633913946059842347066),(526,111230030769542853118722102),(539,837768498281513018),(550,6899915548466227757198),(554,968374534997622918),(556,4612194984015260221469),(558,12618090910408166268950),(566,968367938263400582),(583,128657693171867),(604,1089990971021230278),(609,130872972157224902868721678),(619,129204361674891),(621,15705358563),(622,16242229475),(623,16242262243),(645,2454431560583041301546289728946210),(653,13282196226605859799080),(655,1135039612953878729),(664,9150666051479267508390),(671,1094503917638443174),(674,824254399454986286),(687,101716571013289),(688,277331515939597768003812868140),(693,1414189110826254383),(696,623996742093032377854448730280),(729,1040432681274704047),(731,4612194984015327518737),(733,9335137971074227364009),(734,921139219441970303187357696050),(749,968376736504209471),(755,1121530463808970936),(779,19109822912278910582534009236425588762),(792,8486466158039661658246),(793,163425615864559321056148537350),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,37783396492987540009639992),(802,3547451),(803,70730757467960454830981289),(809,1062978720112394410),(810,3547417),(811,62266653421680964301078556),(812,3350811),(815,3514653),(816,3547421),(820,96218006110347),(822,3285287),(823,3350823),(824,3219763),(825,14647165200672710262850),(828,100616455323795),(834,3547439),(835,14942313105852063088706),(837,1040455771153162409),(838,80273610948675),(839,119858981978175),(844,3547447),(851,1035908187906162790),(858,1089951383434608754),(861,702641815480746012),(862,1116972981198831736),(863,15052993570294320398402),(866,539769061058762446553242501160),(867,1053922586415644778),(869,3023183),(872,4612208498113818263615),(873,3514703),(875,284758551601733291994249576486),(876,3187027),(882,3449175),(884,3514711),(887,3416411),(890,3514715),(893,64685206127272410331078795),(894,3039567),(896,103916131229862),(898,9187559508836334305419),(901,175930450862136),(904,10268885134),(908,3416427),(912,284758853980834210783664201807),(913,1121528813870399686),(922,1616856045618741298),(923,3449203),(928,13761568335255637671942),(930,100949254004974105169363023),(932,4722929499351238279224),(933,3088753),(938,4722875446807511941176),(943,8929264587446643253417),(949,16308879423),(967,684627416971264024),(996,124806851911818),(997,783706608773414958),(999,819735405792378934),(1001,837749804301860922),(1002,12322888959833724805134),(1004,927821796849270862),(1006,98967926169768),(1008,981864992377716826),(1010,227808473205825071900833038350),(1016,69521130771167260804972683),(1111,196819561537603),(1113,113813011112078),(1114,3383655),(1117,113811198787734),(1118,3547457),(1119,3449209),(1122,12215238719),(1124,74962256293718160435437736),(1127,8043708259925653831707),(1134,3481959),(1135,1914121657766395974),(1138,139104932520117),(1140,990912324880195659),(1145,940910601334199779887437021270),(1148,1058448728514674830),(1150,136905372541104),(1153,12483739711),(1154,12322906976431257542726),(1156,12483674175),(1157,11745280145),(1158,118209782169742),(1159,1396182408629731366),(1160,968374534460719167),(1165,576519580135342127),(1167,20871364664),(1168,1044962122311065775),(1171,113811198836890),(1173,819733752497750062),(1174,9297816617319285096494),(1176,2454451367623817491130021256298518),(1177,21475885115),(1179,3481935),(1182,21476352062),(1186,3383643),(1188,3121499),(1191,1134987379708313724),(1197,16980353224),(1198,981863339888590894),(1202,1657386792259280913),(1203,14228791503),(1207,279253966913945622),(1209,3383639),(1214,98967590600871),(1215,9150688575523980214422),(1216,1040432131183337622),(1217,3416445),(1224,102815075868819),(1225,28723642430),(1226,120409073827982),(1228,78624410157102),(1230,102814740168794),(1231,96217603424395),(1232,102816082477195),(1234,100065222320144),(1235,842273747109200022),(1236,37783396492986990253768733),(1238,3383631),(1239,27808651550416138681237526),(1240,34760011924706101771681818),(1247,2941271),(1249,1040432130981970062),(1250,38689574245281106435366974),(1251,8929260079443331440723),(1252,102816149790859),(1255,8671005660219421614219),(1256,102816686727315),(1258,3481969),(1260,3383659),(1267,132502963200105),(1268,968376736571383955),(1269,76171219020309195453202601),(1272,8486484158686758821927),(1276,3122240455364105195389349438561857214248787978),(1280,6899865976430840930350),(1281,3416435),(1285,563012083009683536),(1286,936862533691826311),(1291,227808473316528056540720521230),(1293,8633913992245169733770),(1299,21475762238),(1301,1711436585998639196),(1305,12765628834750780792858),(1306,100616790794378),(1307,118209245298823),(1311,28455206974),(1312,3481963),(1313,103915594293390),(1314,96218677321870),(1316,1103514963975757970),(1317,118210050654355),(1321,96218006110353),(1324,16175038671),(1325,113809252540462),(1326,118208708395143),(1327,1711436585461702748),(1332,1657393389933256784),(1333,3449191),(1335,14832853192),(1336,114363102478511),(1338,7932942225441947918491),(1341,851282596235452572),(1342,2974031),(1344,100616455241779),(1345,136351858401432),(1348,113643749955257344492765209),(1350,111230326070596813047300186),(1352,113813011087535),(1354,824256600088952967),(1355,69520134534379144305860742),(1357,73147945024407458219982998),(1364,1094477526070509718),(1367,136905573728361),(1373,284757342233196325944452268058),(1375,118209849516192),(1377,16175038676),(1382,10335953035),(1384,12550611091),(1388,2028466290842674116885172300431366),(1394,13356005721448725102666),(1397,32342381650910976496230442),(1398,114363102093451),(1402,113809789468811),(1406,761937),(1407,8486321992267675230262),(1408,1035946125889749192),(1414,138550679928895),(1415,8634058125577939419334),(1416,13208413754460270772294),(1417,824256049930616982),(1418,116010826260627),(1422,8560329705974331457736),(1424,126456051843135),(1425,136904768708820),(1426,9150548933144977547322),(1427,7302553858654636807934968194465862),(1428,100066027626524),(1431,118209178165311),(1432,14765260881),(1438,102816014876718),(1439,6899901989832951775261),(1440,100616052613262),(1442,35063091988392191936053318),(1444,986388935453499547),(1445,100616052523143),(1446,16711614581),(1447,133603012305043),(1454,981886983818403975),(1462,2819502548305685706285523610517510),(1463,127008761258150),(1464,8043618171438351753274),(1465,8486484108109022879815),(1466,103367400792108542938767439),(1467,1089990971021205705),(1469,13577380161131920351249),(1472,8929061901822569136274),(1473,1089998115900416135),(1474,100949475365900790123339790),(1475,1121523315976560841),(1478,1135044011537342665),(1479,8486466127797655748697),(1481,842273746773524627),(1482,136905506611381),(1485,117109666349102),(1489,132506990280785),(1490,118209782218815),(1493,1085468127255666827),(1497,1139547611365736648),(1500,102816619479187),(1501,297140974714950986839901093940),(1509,69521167570066619963170950),(1510,100617260572735),(1512,131953073193023),(1514,8929174493463661822102),(1515,13208332681419164295238),(1518,4722888963654916128830),(1520,100616052621459),(1521,4746653365566915461932287771361414),(1522,842258351731556380),(1529,968374536943911051),(1530,10537353366),(1532,13577380161132188786705),(1537,968373985577353270),(1538,8486322025257252274310),(1539,10537353358),(1540,12550643854),(1541,114363102445743),(1543,842273196279382070),(1544,4722834913862317703206),(1545,34760011924705551143452694),(1551,9150404799260976144438),(1556,576949579437753854169768378502),(1557,8633913992245169840270),(1559,579422437386256546727319519370),(1560,599232500292500697545736077446),(1561,788210208669253766),(1566,1117024664621293736),(1567,111829881547431942942285874),(1568,1040455773166624934),(1573,108208048433037489554079782),(1574,11437499272096421175334),(1576,13872528070710125060121),(1577,936862535705018507),(1578,1085468127255675049),(1582,824254949881995402),(1583,32342566145363964701524006),(1584,8633995072432229269654),(1590,100615448510550),(1592,101167352037514),(1593,1080981022584717456),(1594,9298244509316563935374),(1595,1121528813870399654),(1597,72846267097939447437975686),(1598,8486466158036507517062),(1603,2353044272575195520487022754652223),(1608,96768768655499),(1609,986388935453491335),(1612,1544791853705740326),(1614,968376736503939206),(1615,73146875099735434166681735),(1618,102815545647238),(1619,842264949606695046),(1625,10334953487),(1626,114857103268174190911127606),(1627,13208386729564038815782),(1630,120410416005259),(1631,40213893525859272070707472436092682254),(1633,9298194954321929101383),(1634,932341339932147846),(1636,100616052646035),(1637,133602945056915),(1638,16242204843),(1639,10738180177),(1643,100616052621465),(1644,828762948495360138),(1645,824254949210833034),(1647,6789226069126523469958),(1652,13355924648408021327914),(1654,1094498968359288949),(1656,1058442681200779430),(1659,8929151952371149840465),(1665,16242204859),(1667,103367622207080622914215958),(1668,101167351849095),(1672,284758551638698843234070356047),(1673,1040432681274720431),(1674,1040449723772100783),(1676,927840490828922958),(1677,1121521114201645228),(1682,1035926881885814886),(1688,842274297670393994),(1689,842274297670402223),(1697,6863017558368784269427),(1698,74962256293718159898493070),(1701,8892294512816187367510),(1706,16174932061),(1709,113811198754843),(1712,10067492891),(1717,1802393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb540b78b9b01c1 0x200c30e8121101e 0x5943c881e11002 0x2f3457a82b30f96) (w 0x200c01b828f0122 0x1fec2fd880d0c02 0x314a091c811061a 0x2e1c5cd80fb12ce)) (q (w 0x151452d8121101e 0x2f343c8812301fa 0xa3c04881e11002 0x203426f8803006e) (w 0x18742fd85ff0c02 0x42c408830d0ff6 0xc3c3fc87ff0202 0x24c60740378622))) (q (q (w 0x24630088bb1342 0x3ee17d8a4304a5 0x304c3e780ff0145 0x28341bc833b01da) (w 0x128405f8a711816 0x38c05b816f0f5e 0x2094414881b0122 0x20842fd85f50c02)) (q (w 0x205c059892b0bfe 0x89c187830d1026 0x2ec2634091806e 0x41c66d86fb0167) (w 0x20e205dc479012a 0x30ca05fc30d14b2 0x2fc049c13d0126 0x5644a2875314be)))) (q (q (q (w 0x22ec0948aed091e 0x181404a84790176 0x14cc53883790292 0x6dc04c81e4817f) (w 0x20c204cc8bb133a 0x2bb404c8a1b1692 0x26604a830d1176 0x336c37d80270165)) (q (w 0x14cc05f8099020e 0x2ce0a48605012a 0x26443c802719b5 0x6dc4ce40bf812a) (w 0x336c41888bb11f2 0xc3405f82c70722 0xf0447c40bf812a 0xd7419a815281db))) (q (q (w 0x2d7406381e11302 0x336c45d80ed028e 0x181404a82c70716 0x11e45388c0b0292) (w 0x22f433080328203 0x56461986f7002e 0x1c44094813d0f42 0x212c05d89a11176)) (q (w 0x40441b88850fce 0x181404a861d061a 0x2fc53883790292 0x336c07640bb8166) (w 0x2ec3c18777058e 0x2ce04a830d0166 0x336c4e782011385 0x23205dc095020e))))) (q (q (q (q (w 0x612046c4d70372 0x270c1478981018e 0x69205fc8bb012a 0x10241bc860d1292) (w 0x110c00d86310b4e 0x31c06480bd03c2 0x17f4418814716ba 0x259c41d808d017e)) (q (w 0x3b409484c50bee 0xc3405d88bb02d2 0xfcc30280950c3a 0x31c0f08be2811b) (w 0x336c45d8c33027e 0x75c15740c9812a 0x286c0fa82f304a6 0x22ec0db81e5047e))) (q (q (w 0x2602080c09519b6 0x40461980c9018e 0x40604a8cdb1176 0x42e41b8a0b1071) (w 0x1cc52282ad01f5 0x268407a814103fa 0x404007810b00e7 0x2cc1ec83f3011a)) (q (w 0xdc04a8091061a 0x254039408d8292 0xcec1a54073801e 0x125407189730036) (w 0x32f43928bf31522 0x2dc453481430726 0xfcc03988371072 0x24401b830d07b2)))) (q (q (q (w 0x296403940b3892e 0xc3405980271062 0x2ce24b80370122 0x336c08083f30131) (w 0xdc04a80910166 0x3b42fe8b708133 0x23425080990176 0xdc04a8091061a)) (q (w 0x5043d8408d8292 0x2541868927009a 0x31ec63a87f0809b 0x7f403989c307e6) (w 0x2ec026816f0f62 0xc34081810719b6 0x2440468605012a 0x6dc17c404d806e))) (q (q (w 0x1ec44d0813d0d76 0x13445d816902de 0x24404a830d011a 0x514049404d806e) (w 0x2d72046c0951176 0x5bc45d81b71926 0x322049c09502d2 0x17bc05f80930be2)) (q (w 0x236186808d107e 0x17bc0f0819704f1 0x270c1f9835d04a6 0x20fc54888b3148a) (w 0x1641b2805715da 0x234004800f1342 0x3e04a830d1176 0x6e43af82590a61)))))) (q (q (q (q (q (w 0x141464c8d0680b3 0x2342f5883c811b 0x30a4418819b0556 0x134402d83930482) (w 0x20e402c88350c62 0x25466d810301c6 0x41c00d80f70f2a 0x137c186883b106e)) (q (w 0x355400f40598176 0x302c01383790676 0x17bc02c83f314e2 0x38c186883f0036) (w 0x2540078cdb020e 0xfcc1a983aa804f 0x1cc12189c31852 0x30240a089c903fa))) (q (q (w 0x41c66d80bb004e 0x244026800f0206 0x31f2007c037012a 0x336c56680571386) (w 0x242c04a8103020e 0x3e0488037001e 0xc34416813d0235 0x5ac00780370122)) (q (w 0x16242818c10804f 0x2154110845910ba 0x13443da8d1910c6 0x2b414585f50c02) (w 0x8dc2fd82fb10be 0x18740cd81b1046a 0x17fc42d82b90122 0x3c186882d006e)))) (q (q (q (w 0x27444c08859056e 0x23c3ec813d04e2 0xc34007882d004e 0xdc4d08091006e) (w 0x9e186800f105a 0x266418680691059 0x9c08180fd0fb2 0x3c01b82270122)) (q (w 0x11cc2f48860809b 0x98c04e815080b3 0x11740d086e30a06 0x102414984a100b2) (w 0x134442a8d190cae 0x218c42d86011486 0xaac2fa85ff05f6 0x216402681b1055a))) (q (q (w 0x7f42fd89c310be 0x1f643cc89990282 0x38c08180fd01ee 0x20b42ed8853004e) (w 0xdc1138091001e 0xad2007c61d061a 0x5aa013c2b1007a 0xf604780378206)) (q (w 0x5045f2404d828a 0x16e0058bca80b3 0x3a034c1f706bd 0x285c00740738fca) (w 0x2460058a96811b 0x8a2049c6230789 0x321c00740998622 0x2ee498800e8167))))) (q (q (q (q (w 0x3a050c6250141 0x18b43aa40bf8c2e 0x3d618884c28193 0x2afa054c6290151) (w 0x126c34340fb878e 0x2dcc4324101893e 0x21da03ec07d035a 0x21943bf887b170a)) (q (w 0x194c2fe80548217 0x1e54167883c80ab 0x4864a2817e8237 0x732091c1d11625) (w 0x342093cce914fa 0x9544c040d1848a 0x164426784dd0b36 0x52e2d385e6828f))) (q (q (w 0x5461b885850a59 0x20e20a9c01304b9 0x28fc4ea857f0182 0x240c04f85030026) (w 0x178c68a80d28183 0x20d20aac19302a2 0x20dc418883b0166 0x2ce00d8023061a)) (q (w 0x248415c80351602 0x35ac06081550bd6 0x17d40c98013049e 0xf6426f85f30b4e) (w 0x173c19984c9014e 0x65c2f78619066e 0x8742f884c707d6 0x2ecc61e40358432)))) (q (q (q (w 0x392060c19306e2 0x4c1db800f014a 0x20c00981ef117a 0x3c30c80350182) (w 0x13240538c73076e 0x29610c821d098e 0x173c2f5817105b9 0x17bc0c98197014a)) (q (w 0x131c01a80c10992 0x29610c821d0c32 0x17ac5bb82b90165 0x169c0cb85cf0672) (w 0x422059c01307b2 0x31cc1db8155801e 0x4c12789210166 0x17d401a80c1014a))) (q (q (w 0x17c426f85f30c32 0x131c26480a70bde 0x39201ac219043a 0x22f40b882e30382) (w 0x24240c9819703de 0x41c4bf40a58026 0x20c0528b1d037e 0x161412183fb07e6)) (q (w 0x64c0cb80351586 0x17c426f85f50c32 0x87426384c90bde 0x148c4ad80358432) (w 0x17d458788ce8107 0x125c009800f023e 0xd425584b1096a 0x2dec0b98780814b))))))) (q (q (q (q (q (q (w 0x275426688910026 0xdfc688817f0de6 0x149c0a88503014a 0x125c041895b06da) (w 0x29620480350326 0xc34053c5f5106d 0x29e09980a68167 0x2cc0538013023d)) (q (w 0x125c25a80a50f7e 0x2c3c42a40a5806a 0x28fc46e84eb067e 0x54425885030026) (w 0x13440c9895b06da 0x29443c808310ee 0x20c2053c0350956 0x294053830d0bea))) (q (q (w 0x20ea052c0350956 0x29e2f7830d0bea 0x33da059c013147d 0x2cc49b8745023a) (w 0x12ac43e88a1076e 0x2c3c42f40c1806a 0x12ac4ad84b10182 0x17bc449889b006a)) (q (w 0x149c0a880a5014e 0x64c041895b06da 0x12e40434083806a 0x12b44ad836d0106) (w 0x17c401a84ab0bde 0x21e37780768107 0xe7a052c01306d1 0x15f201ac0350106)))) (q (q (q (w 0x31443ce40838026 0x29e009886510fe 0x1e32060cccd0a01 0x16445c640e5859e) (w 0x20dc2688834823b 0x54657f8820823f 0x1a9a0acc7150a35 0x3dc1c28ad11342)) (q (w 0x23c353417582e2 0x5940b4813d02ef 0x17d444b41879342 0x5d42ed8b8f1352) (w 0xae40c3816f0f7a 0x201c2fd889313a2 0xc3441a8b210622 0x4bc5d188908323))) (q (q (w 0x225c11084a108b2 0x8d411b85f505f6 0xb6416a8b931a4a 0x3c2048191112a) (w 0x5bc3de85db10d2 0x274415c8271030e 0x17ec449816b00e2 0x201c09e85ff111e)) (q (w 0xc3441a8b210622 0x64430088768323 0xc4440389a10d4e 0xfa0c8c30d106a) (w 0x19840198897061a 0xdfc0d286f7117a 0x21dc4e3888f0252 0x13455480ed02d6))))) (q (q (q (q (w 0x64400b81b7011e 0x61c3c0816f0f7a 0x1f8c42488831216 0x176c434800f0026) (w 0xc4440381750f3e 0x5e590830d106a 0xfe1db801302a9 0x327a026c2b90191)) (q (w 0x77c29840c98016 0x40c35d40ed89f6 0x24c3c6415581fa 0x269c5c0409381ca) (w 0x3041ac800b005a 0x99c4d4400b999a 0x107428e8827183e 0x140c00783b71652))) (q (q (w 0x28ac40740c1861e 0x202c4a2851d0ea6 0xdfc25080a102fe 0x2e0a072c8090f5a) (w 0xd64014802d077a 0x1c920bac1b9076a 0x3041bf84a10242 0x3940ba88211652)) (q (w 0xedc2c8840909be 0xc3c1888445001e 0x240c2fd88248183 0x52c41c4121861e) (w 0x297c30682b90236 0x276445e87530646 0x20dc5b88ce90e3e 0x2244e181e303fa)))) (q (q (q (w 0x11e408180f70312 0x133c007861d061a 0x52e0dc84df1996 0x137c0a585a11301) (w 0x13642ff883a8297 0x52e090830d0296 0x52c0c3c76b1019 0xc440c3414b8622)) (q (w 0xe1c1368980830f 0xcc406c802d0d16 0x3c1db835901a6 0x3452069c3b50372) (w 0xa0c3ee4191802a 0x1a2c11f8981032b 0xcc406c8029005a 0x6e41da819106b2))) (q (q (w 0xedc090814b030e 0x6440ba4029801e 0x202a06cc00f076e 0x3940508b1d0a3e) (w 0x200420483b71012 0x17fc30287ad0942 0xa42c880d91212 0xd62072c00f0622)) (q (w 0x3c1db85010662 0x3c1bf81148243 0x52e18887ad0942 0x52c0cbc5ff1011) (w 0xad40de8c9d00e2 0x24240728015020e 0xa42c8831101b2 0x394681890881cb)))))) (q (q (q (q (q (w 0x51a0a5c0290b22 0x187400d8409018a 0x137c26b87c90572 0x23c0c440c58b22) (w 0x1f2406288f91726 0x6e40c884d718e2 0x164407284df0296 0x30458e40c58052)) (q (w 0x164426f83b70146 0x208c28f80b70052 0x128404289a50b6e 0x23142ff88211652) (w 0x31400786051206 0x12840388115061e 0x17fc410837f1652 0x3c062830f1206))) (q (q (w 0x3041dd83bc8183 0x3060628903118a 0xb40fe846d06b1 0x1d22016c5010482) (w 0x119a072c82704ce 0x394028809f09ea 0x11e400a80ff01f2 0x6cc59484a10c3a)) (q (w 0x137c0608161005a 0xa42c8806d0bfe 0x3c1db8903061e 0x32d2016c0c5118a) (w 0x208c4a287230ea6 0x26bc050817f0676 0x38c01680a30812 0x208426f837f0182)))) (q (q (q (w 0x240c59484a10bfe 0x3c0148591018a 0x5bc0364029861e 0x27e0148903005b) (w 0x17ec050c4df01b1 0x23c50d40c18bfe 0x3a43bb40c58312 0x73405c80791072)) (q (w 0x18cc32c8341038a 0x1b4c37a8a33026a 0x33a4202840b0e3a 0x2244e181e315d6) (w 0x34c26780c50082 0x20dc050837f1996 0x20cc3e881b9001e 0x64400d830d1056))) (q (q (w 0x31626c80d28173 0x18cc1a080eb0339 0x1bd40bf817b0702 0x51c057873b0dd2) (w 0x2e0c20487c90312 0x1e54062883b01b2 0x2e426b8c7101be 0x3043e8882b0036)) (q (w 0x3c18681b90322 0x17fc48440b98292 0x1c410f812e81a7 0x2004204816f1812) (w 0x36600783111212 0x203406c816f0795 0xc4406988090ed6 0x2fd205cc0b91212))))) (q (q (q (q (w 0xa2069c9090276 0x151205cc09f0172 0x5b40b280dd0096 0x4ec0b78b9b1812) (w 0x12e188861d1212 0x59c334808f0fa5 0x3760478b4a81b3 0x19e406c81390fa6)) (q (w 0x12c0dc80c102de 0xa404f80b9092e 0x48c0ca4029861a 0x90411f8cd9056e) (w 0x1f4c081808f036e 0x27e09b830d0272 0x5aa01bc0370fa5 0x27c186803701fa))) (q (q (w 0x1f4c0b78cc8806f 0x240c1868037011e 0xdc0448c06806f 0x302201bc903013e) (w 0x5bc598409f8112 0x1b9c24b89370e8a 0x10241bf819d135e 0x31b435a86c7067e)) (q (w 0x3c07180fd0206 0x4ec2fd85ff17ea 0xda05cc037013e 0x33240bb402d805a) (w 0x27c05c816f1812 0xb60148037005a 0x1a9c19e834116d9 0x38c07e81031826)))) (q (q (q (w 0x18c30685af002e 0x1bdc4a286610ea6 0x1e7c0ea817f0aae 0x271c1c484a106fe) (w 0x1f8c3de8893111e 0x11e443488491106 0xb4014800f0c3a 0xde2ff85fb0bb6)) (q (w 0x27e0468cb3135d 0x8d430789e709dd 0x944c18a6b0336 0x16dc36686cf1726) (w 0x23c3c381cd0d6a 0x26840b5890b00e2 0x2eea05cc00f0c3a 0x634167855708e2))) (q (q (w 0x1b94191860f0c1a 0x1b3436788bd1306 0xa62060c61d0daa 0x9ec060874507c2) (w 0xab417d8a430616 0x7f456682410f0e 0x3f408186b50112 0x22243f780b901c6)) (q (w 0x27c1948409080a 0x17ec016860506fe 0x3c01b833f0942 0x227455784ee8173) (w 0x28ac0cd82ab0b4e 0x23744c182410c1a 0x1b9c371808903fa 0x3f4081819d0d8e)))))))) (q (q (q (q (q (q (q (w 0x3c19f861d01c6 0x183c23885608183 0x24dc4c189f90116 0x1bac37386e30caa) (w 0x396007861d033a 0x2b6423883e10765 0x10b410580e501d6 0xbec14580e112fa)) (q (w 0x9c45c981b1046e 0x1e0c15c86c7015e 0x242c1d68071011e 0xe0406089a102d6) (w 0x226c204809f06f6 0x2e43f3884b110a 0xb40078479067e 0xdc2ff85fb0bb6))) (q (q (w 0x1622057c10d0942 0x312a05cc23b0302 0xa2c14988f30336 0x1aac17d89830e02) (w 0x2e46a5832304d2 0x2374520853b0a9e 0x176c43784d10c3a 0x2e435783228173)) (q (w 0xdfc01b85fb0c3a 0x21ac25085b7004a 0x3c2ff86050bb6 0xbd451a82d28173) (w 0x2e605c80c183fa 0x33a429d855902f9 0x140c27687070e32 0x9a40cd82fb013a)))) (q (q (q (w 0x33646a580270082 0xb2c4e88d3310e2 0x2e415c82cf058a 0xc4418685b7004a) (w 0x3c1bf84d10942 0xdc43385ff10d6 0x176c06085fb10de 0x2760b98a52804f)) (q (w 0x1df41c480270f35 0xdfc04f40278bb6 0x3c3d287a10812 0x3060b88cd68173) (w 0x2e605c84a10f19 0x3860b2866902a9 0x1c6453580c3164d 0x1a1c36686cf0e26))) (q (q (w 0x1c42388473039a 0x1274268816b01aa 0xcfc204809f0932 0x1b9a061c00f06fe) (w 0x6740fe824111be 0x30c071815502c2 0x1f0c20484d101c2 0x2bc3df87bb0f66)) (q (w 0xb4007833f0172 0x30401b85ff0bf6 0x2bc01387b6815f 0x9e2ed802d013a) (w 0x50402c81551529 0xadc0db8ca4813b 0x2e619f8c12815f 0x1b1c35a837f18da))))) (q (q (q (q (w 0x128405780e30206 0x4f40a082f7013a 0x17ec2ff8037004e 0x28a013c02d001e) (w 0xbc278846b067e 0x1bcc46e83bd0336 0x17fc41081511466 0xa440f800f104a)) (q (w 0x4a40168b290942 0x1b40af830f181e 0x28a017c5fb004e 0x2dc3c980c3022a) (w 0x20841bf816b00e2 0xbc2fd88250bfe 0x207c40a881d001e 0x2ca4250830f0052))) (q (q (w 0x3012017c02d004e 0x1b40b0800903fa 0x2e460180a28013 0x20841bf85fb104a) (w 0xbc07180090bfe 0x9c40f8b290942 0xb4014830f001e 0x16942d382e08013)) (q (w 0x100c592883d0236 0x27c00f8b9504da 0x2eac034833f001a 0x5740b08c5d0036) (w 0x11e4071810701ee 0x7e1868903001e 0x1c4408d8b950c05 0x28cc37b88bd0646)))) (q (q (q (w 0x1a4006899f0252 0x187423c80891756 0x14cc1868903001e 0x13442858bba804f) (w 0x9fc1d1820f06ce 0x13bc307860d086a 0x5340a7874509e2 0x198449b88dd0ea6)) (q (w 0x28cc37b86f3128a 0xbe007833f0c3a 0x6dc488801b1ac2 0x1f4441a8a1b0336) (w 0xde299830d1056 0x20ec306827519d9 0x1b3420184091306 0x6c19f81cd011a))) (q (q (w 0x1c404789110fa6 0x187400f8027006e 0x2dc43d88903106a 0x18140048479061a) (w 0x136c007837f005a 0x1dda00fc0290a66 0x20e42db802782e6 0xc345b8800f003e)) (q (w 0x7e016800908f2 0xb140c581310c6d 0xc8c284855d0066 0x2dec5fc80630436) (w 0x5c43bb879507c6 0x19844d689d502e6 0x1d743a9875b117a 0x20cc3e8800f0c3a)))))) (q (q (q (q (q (w 0x62a019c30d1056 0x141c28486bf0b72 0x22f41a88322806f 0x18e401b89650e62) (w 0xde007861d0c6e 0x86c01b838106b5 0x197c36986f500c6 0x46a01bc00f07c6)) (q (w 0xc8c5bd82b9155e 0x1e5401b86b10e5e 0x3c0b981710eee 0xc3441588330fa2) (w 0x169c307855d0ab6 0x20d430e80330c1a 0x11e45b887b10052 0xce1868009005a))) (q (q (w 0x90c2b280550b15 0xb6421b80cd03f2 0x16a441e85e905aa 0x240c01485f71076) (w 0xcc41c801f106e 0xce2d3830d0012 0xc8a01bc1711649 0x156186861d0236)) (q (w 0x78423480cb00a1 0x5fa028c015020e 0x11bc238819d0136 0x6c19f8b750812) (w 0x11e42fb883b00a2 0x1f444818835001e 0x18c02a830d1066 0x25cc4a281710f2a)))) (q (q (q (w 0x1d743a988bd0cc2 0x7c41b80330c1a 0x2dc43d880290c3a 0xb40048479061a) (w 0xce5f080d8803f 0x1b940a6810f0339 0x5ec37b86f10cc2 0x30aa028c4091362)) (q (w 0xbc039819b00e2 0x20ec2fb883706fe 0x1e54019812900a2 0x2dc43d8882b0fa2) (w 0x6c19f802d08f2 0x20d4481801f174a 0x3c18680290012 0x33640448b40805b))) (q (q (w 0xbe48180df169e 0x3dc09282871799 0x240c00f802d005e 0x34243e540098012) (w 0x264466b8b410282 0xc4448480df00a6 0x11a4400401f8012 0x7a016c4030812)) (q (w 0x1b5c0cb401f82e2 0x9540cd8c311002 0xacc15a80911a12 0xedc23c816b005a) (w 0xc444038053001e 0x65a016c5911212 0x102404f802f86fe 0x3c5978801067e))))) (q (q (q (q (w 0x1eb42508909100e 0x15601480090622 0x5440080c3032d 0xa44038055005a) (w 0x1e443fe88051212 0x61c0048311003e 0x240c3402d8012 0x3c19f805080ab)) (q (w 0x200400a80fa80a3 0x5043e5805500a2 0x1e440168129027a 0x14c3d684a1003e) (w 0x24240148311100e 0x10c486401f8012 0x2004083805b1862 0xc44029800f076e))) (q (q (w 0xb60c385911212 0x2402984970095 0x2e2021c01f0622 0xc4440380e3005e) (w 0x4ec0c3802d001e 0xa40048909003e 0x7c069804308f2 0x1b2c5bd40098012)) (q (w 0x21f400488a8803f 0xc3441d86010bea 0xc7a017c1ef0053 0x4c01788bd0052) (w 0xbe0c986468053 0x8a021c9370165 0x2a0a011c0130bb2 0x12e103818f01e6)))) (q (q (q (w 0x241200fc01f0115 0x4c4994051812e 0x1e74239887e80a7 0x1560c6819d0812) (w 0xa202dc5fb0051 0x4c0f740638bde 0x22740ad887e80db 0x181c5ee40738026)) (q (w 0x28fc520853b138a 0x236009837f0012 0xd0c3398bd700a1 0x2040f9832f0cea) (w 0x4c08c8a6b06fe 0x28cc57e807280a3 0x101c0288049008e 0x155c2ac808d081a))) (q (q (w 0x20437a8a410a76 0x241bf8993147e 0x180426888ab10fe 0xa42ff889d0bea) (w 0x222c42788950bf6 0xfc430822705ca 0x2140b540518026 0x3f44c0805080e7)) (q (w 0x1af4187882704e2 0x4c084808f0112 0x206004883e80a3 0xa2046c24319e1) (w 0x164426f40918bf2 0x26e2d08028812f 0x178204ec0130645 0x4c2bd40b78026))))))) (q (q (q (q (q (q (w 0x30e13980288183 0x462065c5911491 0x4c06d40cd8026 0x3562c88b8081a7) (w 0x32fa06cc0131511 0x4c48d40db8b22 0x3962c883b881c3 0x982074c5911535)) (q (w 0x16440da40eb8026 0x3e62c8819e81e7 0x30c207dc59117a9 0x16443af41098b22) (w 0x17e2c8805e821b 0x3d2087c5910699 0x4c38540f58026 0x48e29f80288233))) (q (q (w 0x282062c0c50051 0x164406440a18b22 0x4be2c881748193 0xa2005c5910015) (w 0x4c00f40299996 0x21e40f680988027 0xe415b401f9062 0x29741de403981fa)) (q (w 0x245864099820a 0x176c00e41058d1e 0x26604780988263 0x20a209ac19313d5) (w 0x227a09bc81b0012 0x19209cc8790012 0x253c00484a10226 0x17fc3ec86c70bea)))) (q (q (q (w 0x50402c899d198a 0x16604c8129027a 0x44e48782c1123d 0x1eba09dc4550f9d) (w 0x45440d816f167e 0x89c495837f00e2 0x180440d805902d6 0x292c07f85ff1042)) (q (w 0x3fc09889e881ff 0x26604c80610276 0x27207fc1050061 0x456398809d917a) (w 0x1645f985f501fd 0x60a02cc0990c02 0x14a04cca37133e 0x1a140364053917a))) (q (q (w 0x85c2c184fa81ff 0x5261608c4c8263 0x204411180091005 0xc3404088308297) (w 0x536235801a8103 0x25ba0a7ca410165 0x21fc40d825f0582 0x17d4418830d00c6)) (q (w 0x119c00d41518be6 0x1b1416680b70892 0x4442cd85ab0806 0x350c158827b04aa) (w 0x21e403184d10bea 0x7419d85f30be2 0x32dc02e83630336 0x14142aa85531622))))) (q (q (q (q (w 0x232443b8a8d09a2 0x21ec43c8097021e 0x280c05988dd13aa 0x21fc06688bf00ee) (w 0x17d4418830d00c6 0x8ea00ec5f10be6 0x17d41558c910096 0x337a025c02b0be2)) (q (w 0x141465b819b1922 0xac02585b310ee 0x237443d8879003a 0x17c4031887f0166) (w 0x17cc2fa8831061a 0x54200ec0e302a2 0x92c0f680e3062a 0xc340368879003a))) (q (q (w 0x17c42f985f51062 0xc3403688bd127a 0x762f985f51062 0x11442cd8a8102a1) (w 0xcec235801b0892 0x21dc26880a91622 0x21ec43c809701da 0x1dc50180b311ba)) (q (w 0xc342f8806310fe 0x742f985f51062 0x141465b402b8572 0x88c464887700bb) (w 0x74c626881b003e 0x25c15c802b0336 0x1a64342887b10f2 0x21fc05988dd00da)))) (q (q (q (w 0x20c418685f100c6 0x92a015c5f30bea 0x7e0cd81b9003e 0x21dc00f81491035) (w 0x21ec43c819b00ba 0x237403686990d0a 0x17c4031887f0166 0x17cc2fa8831061a)) (q (w 0xc34089887e80bb 0x17415a881b04be 0x20c4031802b003a 0x532076c5f30bea) (w 0x2c442cd844b0676 0x18c2fa84d10152 0xbc2b5824a8153 0x21dc29884fb03b6))) (q (q (w 0x97c076829b0152 0x17415a881b02a2 0x2374501801d0056 0x1b405980770c8a) (w 0x21e4031809710fe 0x20c418685f110f6 0x32ca00ec5f30bea 0x4c3bf402b8252)) (q (w 0xac0b5895d010a 0x88c19d80e30252 0x21ec2fa8831061a 0x140c07081530be6) (w 0xa840cd84fb0a02 0x97c43c8097189a 0x17c4031806d0d32 0x17cc2fa8831061a)))))) (q (q (q (q (q (w 0x16f405a87408027 0x2ac060402b8b36 0x1b64207402f8106 0xac218873f01de) (w 0x14dc2cb859b0b7a 0x97c0f881e9005e 0x1dc50180b313aa 0xba40a980b1061a)) (q (w 0x21e43ef88450c0a 0x1b4322825f0baa 0x13a42fa8831061a 0x17cc2f880630576) (w 0x16f429b82e88057 0x3042aa863b0e86 0x71c27d85030576 0x4c01582a50336))) (q (q (w 0x21d43ef80970c0a 0x742ea887b10f2 0x1b4322869904be 0x1dc50180b313aa) (w 0x20c418685f100c6 0x72009c5f30bea 0x21dc08885a70bd2 0x1dc501825f0026)) (q (w 0x17d4418830d0be2 0x6a015c0630be6 0x140c1a384eb08ae 0x88c16885e501c6) (w 0xae462682a113e2 0x4442cd85a70056 0x280c009887709a2 0x2cc03b869911ba)))) (q (q (q (w 0x18c14b825f00da 0x20c418685f110f2 0x4e00e85f30bea 0x140c08c82b90bd5) (w 0x20c406986a9003a 0x350a015c5f30bea 0x32dc0cd88e5127a 0x2cc35488dd0056)) (q (w 0x17c443c806301a6 0x742fa8831061a 0xae2f980131036 0x17cc2fa80a51061) (w 0x3fc00f402f8572 0x17d4418830d0be2 0xac43b80131036 0x9dc6a1401f8be6))) (q (q (w 0x4c40d802f003e 0x18c2f985f5003a 0x1e13e80068027 0x45a00ec2c10089) (w 0x1cdc066401f825a 0x260417989c28057 0x11647c8096805f 0x90202ec18906b1)) (q (w 0x172041c08f0376 0x7fc47c808314b6 0x351404a835880bb 0x1b1c1bf87d88107) (w 0x4a409e899d07ae 0x25a043c087014b 0x23c01f83590bfe 0xbec13781828153))))) (q (q (q (q (w 0x180408285ff010e 0x28c11b8089011e 0xa4c2f440878372 0x2b4404940ab8516) (w 0x33445f82570942 0x2c600e88288127 0x16a40498ad1014d 0x1b445f88bd0162)) (q (w 0x24e08280a3019a 0x24c45e801d0f9d 0x414055805100da 0x25f404380ad0c02) (w 0x2a40d981b9046a 0x17d401f808f0112 0xc43008104803b 0x11409740518bea))) (q (q (w 0xfc00e80510372 0x146300814a808b 0x1f4a022c5f5008a 0x192036c13f0286) (w 0x4d42b8406b80d6 0x24e0a78ae4810f 0x1ba01fc03f1081 0x28e194832b0b52)) (q (w 0x210c194832500d5 0x2a602181cc814f 0xca41938d5b0349 0x19403586f501c6) (w 0xedc0078329064a 0x2b6015859a8157 0x4a40998c070f65 0x2c61948327034a)))) (q (q (q (w 0x4a40d280530ded 0x20ac1948327121a 0x2054048884500b6 0xa540b5405380c2) (w 0x1ac03b80e30dde 0xc9c19280531086 0x16c415830d0652 0x10a029c091108a)) (q (w 0x14c03881cd061a 0x20ac1938325007e 0xcac056404380b6 0x2052029c0430652) (w 0x35a035c06101ea 0x1b9403580e3020e 0xc940e686d50d9e 0x1ae0308815064e))) (q (q (w 0x5a40718107014d 0x1c403d877902e6 0x18440a831100d6 0x214201fc7fd007e) (w 0x8c457406b8146 0xcac03780cd14d6 0x1a32011c0430652 0x3dc56883851342)) (q (w 0xc34415803f02e2 0x99203dc061102a 0x6bc2d6866b0ce2 0x22bc2ca859b0392) (w 0x1b8c46e8a0309e2 0x1e5c23981570dce 0x20ac2ed884300f6 0xc944248023061a))))))))) (q (q (q (q (q (q (q (w 0xca400280010656 0xfc1138061102a 0x20aa011c043109e 0x10c18680a10bfe) (w 0x1ee0308815007e 0x10c42785f500d5 0x10a035c02300f6 0x19c53d40a38146)) (q (w 0x344c380804b05c6 0x169c12a86191302 0x4c401585950b36 0x2dbc086895b1192) (w 0x28c42885f1012e 0x8c0dc807b00d6 0x10c194832b109e 0x8e0308815007e))) (q (q (w 0x9dc1ec804d1a85 0x140c4ad884d098e 0x25c4908b6f18ee 0x20ac18680430be2) (w 0xfc03088150372 0x31dc049884c8057 0xcac193884b012e 0x205401f81b90086)) (q (w 0x2ac097404b80c2 0x10c03088151086 0x1c4058404d807e 0x1aa44d68945039a) (w 0x1346208841144e 0x6e41868327064a 0x1360308815007e 0x2102033c095007d)))) (q (q (q (w 0x270c03880670152 0xc9c192804d0a92 0xc3401f8061102a 0x147468d85ea809b) (w 0x1344268c77011a 0x214402585fd108a 0x20ac18680230056 0xfc03088150372)) (q (w 0x29ac02788ae8057 0x212403780cd0b4e 0xcac415830d0056 0xae01180430652) (w 0x13c445781c9035d 0x184000832b064a 0x1132000c03f044e 0x21240dc8d1305aa))) (q (q (w 0x1c4344866d0002 0x9f453581cd04ca 0x1bc06686d304aa 0xc9c192806500a6) (w 0x205419480050656 0x8c01f804300c2 0x562002c02b05ca 0x33c0e4866f0aee)) (q (w 0x29040e284f10002 0x165439c893711ba 0xcac1938325168a 0x6021832d0652) (w 0x15042cd81c90791 0x280c27888af019e 0x1b9c37188dd1482 0x211c1958327064a))))) (q (q (q (q (w 0x89c02183290006 0x5aa001c84b007e 0x73412a8071015e 0x1c3439c86d30b36) (w 0x179428184eb11ba 0x169c00180d701c6 0x176c42485ff0002 0xc9c192800500f6)) (q (w 0xfc02183290656 0xb9403088150baa 0x642080230056 0x1c640bf8607019d) (w 0xc9c03b806f0dde 0xedc00783290656 0x17d44288601108a 0x4021802b0bfe))) (q (q (w 0x2f4401288388003 0xdfc05c4003861a 0x12ac41b80631062 0x3c26485f1092e) (w 0xc344098ba50036 0x66c05f4005861e 0x36c41886790896 0x224031806d0fa6)) (q (w 0x4a441b8071011e 0x242401985f102d2 0x2e9400d833f09d2 0x3c187830d1026) (w 0x282002c00501c6 0xc3440980630be2 0x20d2011c909061e 0x161868023000a)))) (q (q (q (w 0x204c01980dd00d9 0x96484830f061a 0x18c2f884131575 0x1f4c02b89c3106a) (w 0x5a459280fd0206 0x2e9400d800f1682 0x4a401280811062 0x242418788130066)) (q (w 0x494592402b861a 0x1f4c05e8163174a 0xcc015808f0112 0xc34484830f1026) (w 0x26c466783b2807f 0x20d401f8063067e 0x58c3e980c71302 0xac038808f0112))) (q (q (w 0x242400780330252 0xc3c4098ba50036 0xc3401280811062 0x9400280808057) (w 0x7c106832e800b 0x1d41bf872119d2 0x20dc08f80db00f2 0x5cc2f887b10eee)) (q (w 0x204222831102de 0x1bbc3738a4108f2 0x20d40078b750dc6 0x7e0028001061a) (w 0x1b2019c63d107d 0xc3c409816b0192 0xfe484830d1062 0x27e415c85eb0235)))))) (q (q (q (q (q (w 0x9040f1854106fa 0x13ac27885030336 0x47c32a88dd1482 0x17f437586e7106e) (w 0x38c66d818d0082 0x1f441878813007e 0x3c41a833f1066 0x1ddc0b787b11212)) (q (w 0x20c40b8879502e6 0x55a01fc001061a 0x1b4c37481cd11d2 0x13c447e870d14de) (w 0x3c19f819b046a 0x1252020c0711212 0xec53783f918c2 0x3ec16a80d111fa))) (q (q (w 0x47c02082b5056e 0x20d418788130bfa 0xea201dc909061a 0x1061cd833307f2) (w 0xca021c0fb0929 0xce18684970956 0x2c5411a8a83010d 0x10424a80430be6)) (q (w 0xc3c409800f076e 0x23c18680890fa6 0x46c01985fd1212 0x57c0b0803b107a) (w 0xc344188171007e 0x2dc3a589648067 0xc3441e811b0a0a 0x4c41f403b801e)))) (q (q (q (w 0x3c1f1811514d2 0x204c2fe88370006 0xfe1868831061e 0x20fc2a88b4d0da1) (w 0x20dc01f82b90026 0x1ddc1f1803b0bfa 0x3c41a817302e2 0x7c01980031062)) (q (w 0xc3c1868813000a 0x4240a180988027 0x3a413582b50276 0x41c0f080150192) (w 0xc34409800f076e 0xda00fc909061e 0x1cd42784037861a 0x17a40cd82550b4e))) (q (q (w 0x20e201fc2b50566 0x1f545c283d9057a 0x8d4278870d0da6 0xcfc18689090336) (w 0x1c3a020c071001e 0xcdc6174043813a 0x13ac2818b230256 0x10407d85f30086)) (q (w 0xfc15c82d5086e 0xcfc1db85fd023e 0x1ddc4cf800f106a 0x324036816b00e6) (w 0x7c00d8013006e 0xc3c4098909000a 0x173421b403f861a 0x17cc08e80690672))))) (q (q (q (q (w 0x1c941c789651072 0x17a445a85030196 0x66c15584f10bd6 0x3c00d833f1212) (w 0x40c07e87d302ba 0x5cc3bb830f1026 0x1c12020c30d000a 0x10413b843700d2)) (q (w 0x1f4c2fe811f02e6 0x242401f80fd0206 0x6c0098037106a 0xc344098005003e) (w 0x7dc11c403f861e 0x204c07e81610fa6 0x106484830f061a 0x1c461f86fd0399))) (q (q (w 0x35415b803904aa 0x204c19f805f0082 0x3c1bf830f061a 0x27c08086768073) (w 0x317c094804903e6 0x11c401c819b017e 0x5c401a87b10f2a 0xc34419831102de)) (q (w 0xdfc1058409067e 0x20dc08f8001001e 0x20447284370be2 0x4c01b803f1062) (w 0xc3c409801f0036 0x161868835000a 0x4e03180910101 0x8c0404005800a)))) (q (q (q (w 0x20200fc0050122 0x28401180358bfa 0xc344098005003e 0x482002c909061e) (w 0xb446898d150136 0xc3c40981b10142 0x7e18680051212 0x31c434585490abd)) (q (w 0x140d8801f09ae 0xc3c18688131212 0xb6407c80128047 0x24241878813000a) (w 0x2ec0014013861a 0x2eac08d801b164a 0x31c407180f7020e 0x204c00281b1056a))) (q (q (w 0xc3441e8909061e 0xe61868835006f 0xc013c03b004d 0x102441880250066) (w 0x204c16b8b25106a 0x6c1868005061e 0x9a00dc039002a 0x3c40c24025861a)) (q (w 0x140d88c551756 0x2424187830d1026 0xc012802a804f 0x2c9400d8029004e) (w 0xe416b801503ae 0x6c401188350026 0xc3c1868813000a 0x48c075401b9212))))))) (q (q (q (q (q (q (w 0x2c940ef82b90052 0xb4400a82d905ae 0x75c11f808f1922 0xc3440980050362) (w 0x22a011c909061e 0x51c19d8739126e 0xec41a808309fe 0x2140118a350eee)) (q (w 0x8fc6488071011e 0x75c0ef8b250abe 0x3c16c82d7002a 0xc48480050362) (w 0xe187830d1026 0x345407980c5003d 0xc3c1868813000a 0x4c01b401f9212))) (q (q (w 0xc009c01f106a 0x4a001c01b061a 0x16ec01a4013861a 0x31545d582070026) (w 0xc3c18688130006 0xe00281931212 0x17d4028400580b6 0x6e18880030027)) (q (w 0x6e405084d700b9 0xc188801b13a2 0x4a00fc00300b6 0xc188801f00b2) (w 0x29d4300802c8027 0x41c5d28059056a 0x7e0098003088a 0xa011c5f50005)))) (q (q (q (w 0x17d40a54025932a 0x200c5208ce8804f 0x26841d640298dce 0x82015c0030036) (w 0x6a010c4f1137e 0x82016c0031a62 0x21cc661889709a2 0x8600783b70012)) (q (w 0x1c3437485e900a9 0x2194268833f09e2 0x34149802110ee 0x16c17d81391486) (w 0x7f404485f50c02 0xc00785ff005a 0x3dc071801f0026 0xab400d81b10336))) (q (q (w 0x50466c400d8056 0xc00d89d1001a 0x3403f802c801b 0x253a006c01b0006) (w 0x40c4ce80090bea 0x4e001813d0282 0x6402380e7000d 0x33a40ce8c3f0b2a)) (q (w 0x29043728737039a 0x134437986f1126e 0x1b1c052840906fe 0xc344ce81790f1e) (w 0x4f40a0830f076e 0x4007833f0006 0x6dc04783bc8003 0x37c2ff80010006))))) (q (q (q (q (w 0x60098003001a 0x4c00080c3015d 0xc4401340018006 0x5140008003000f) (w 0x51400340018006 0xbc00b40078006 0x4e0018103011e 0xedc0c4812f0d4d)) (q (w 0x5040068015001e 0x1c0098003027a 0x6001805b0002 0x2194004802310e5) (w 0x5400181450002 0x1e01e8001801a 0x21942fa800910e5 0x3400a80030c02))) (q (q (w 0x661bf81268027 0x134419f86010fc2 0xc00786c70d4e 0x3a00fc1e30026) (w 0x2ee400f40198032 0x3400a8071003a 0x7fc0fe81f5000e 0x1f82002c0050006)) (q (w 0x3f44a780098012 0xc0b585f50c02 0x1c0fe80050002 0x11402d40058006) (w 0xc0fd800d002a 0x1344014401d8622 0xedc02d802501ca 0x201c0098003001e)))) (q (q (q (w 0x280402d401f8622 0x6344b9874701b2 0x201c19f801f01c6 0xae40078473003a) (w 0x37c16481e30026 0xc1018809001a 0x4200ec0050622 0x7440782d905aa)) (q (w 0x34001831103f6 0x15140b54011800a 0x1400083110022 0x134400c8b3c8023) (w 0x16c03881e31012 0xc00283110022 0x460078013067e 0x5400783b70015))) (q (q (w 0x2e001805b001a 0x2c40385ff0021 0x160018311000a 0x24b2005c6010005) (w 0x2245dc83110012 0x1c00585f50482 0x1600180050036 0xdfc1ec858b0215)) (q (w 0x1c3436981cd00fa 0x5c19f84d109e2 0xa2c09c897d0442 0x8d430082fb0bea) (w 0x17fc0388085046e 0x3c00381b9194e 0x74c0cd8013002a 0x14155805b054e)))))) (q (w 0x6c0008003001a 0x2c2fa81368003 0xc4001830f0002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h79 h95 h97 h108 h111 h112 h114 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4023,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1065,Z2060,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z329,Z4132,Z329,Z329⟩,(R Z1311 u30 30),(R Z2299 u61 61),Z3540⟩,⟨Z554,Z1545,(R (R Z2646 u119 119) u123 123),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2897,Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1120 82),Z2103,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4162,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R Z1364 u59 59),Z2339,Z3594⟩,⟨Z597,(R u32 (R (R Z1631 u16 16) u24 24) 32),Z2680,Z3816⟩,⟨Z924,(R u34 Z1922 34),(R u125 Z2956 125),Z3935⟩⟩,⟨⟨⟨Z194,Z4079,Z194,Z194⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3335⟩,⟨(R u65 Z443 65),(R u32 Z1401 32),(R u63 Z2399 63),Z3644⟩,⟨(R u79 Z658 79),Z1764,(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨Z966,(R Z1982 u55 55),Z2994,Z3957⟩⟩,⟨⟨⟨Z249,Z4112,Z249,Z249⟩,Z1251,(R Z2195 u59 59),Z3458⟩,⟨(R Z511 u66 66),(R Z1445 u96 96),(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨(R u79 Z755 79),Z1799,Z2776,Z3881⟩,⟨(R u82 Z1012 82),Z2018,(R Z3096 u59 59),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1075,Z2076,(R Z3198 u61 61)⟩,⟨⟨(R u79 Z340 79),Z4147,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1323 82),(R u125 Z2308 125),Z3559⟩,⟨Z558,(R Z1550 u96 96),Z2654,Z3787⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R (R Z2907 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u24 24) u55 55),(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨⟨Z401,Z4166,Z401,Z401⟩,Z1370,(R u112 Z2357 112),Z3614⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2691,Z3828⟩,⟨Z935,(R u98 Z1937 98),Z2966,Z3939⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,Z2172,Z3380⟩,⟨(R u65 Z450 65),Z1410,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3670⟩,⟨Z671,Z1778,(R u125 Z2744 125),Z3859⟩,⟨(R u18 Z974 18),Z1988,Z3003,Z3981⟩⟩,⟨⟨⟨Z276,Z4118,Z276,Z276⟩,Z1262,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3496⟩,⟨Z520,(R (R Z1469 u30 30) u61 61),Z2594,Z3722⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1815 34),Z2794,Z3885⟩,⟨Z1032,(R Z2032 u48 48),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4033,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1100 u24 24) u30 30),Z2088,(R u125 Z3209 125)⟩,⟨⟨(R u79 Z344 79),Z4154,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1331 82),(R u125 Z2321 125),Z3574⟩,⟨Z574,(R u63 (R u32 Z1562 32) 63),Z2664,Z3794⟩,⟨(R u82 Z903 82),Z1892,Z2912,Z3922⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,Z1156,(R u34 Z2125 34),Z3318⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),(R u112 Z2369 112),Z3618⟩,⟨Z627,(R u34 (R Z1729 u2 2) 34),(R Z2699 u114 114),Z3832⟩,⟨Z948,(R u98 Z1948 98),Z2972,Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4101,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1233 u96 96),Z2179,Z3434⟩,⟨Z460,Z1414,Z2499,Z3684⟩,⟨(R (R Z697 u16 16) u30 30),Z1790,Z2755,Z3868⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),(R Z3016 u114 114),Z3985⟩⟩,⟨⟨⟨Z300,Z4122,Z300,Z300⟩,Z1273,Z2232,Z3510⟩,⟨(R u79 Z539 79),(R u125 Z1483 125),(R (R Z2620 u55 55) u59 59),Z3737⟩,⟨(R u112 (R u79 Z810 79) 112),(R u98 Z1837 98),(R Z2804 u114 114),Z3899⟩,⟨Z1043,Z2043,(R u127 (R u125 Z3152 125) 127),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),Z2094,(R Z3229 u128 128)⟩,⟨⟨Z357,Z4158,Z357,Z357⟩,Z1343,Z2335,Z3579⟩,⟨(R Z588 u16 16),(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2671,Z3803⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1900 u97 97),(R (R Z2935 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4061,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3327⟩,⟨(R u1 Z426 1),Z1394,Z2375,Z3633⟩,⟨(R u79 Z646 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2710,Z3839⟩,⟨Z961,Z1960,Z2984,Z3951⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,Z2188,Z3449⟩,⟨(R Z506 u66 66),Z1429,Z2525,Z3697⟩,⟨Z720,(R Z1794 u97 97),Z2762,Z3876⟩,⟨(R u82 Z1008 82),Z2011,Z3086,Z3994⟩⟩,⟨⟨⟨Z307,Z4128,Z307,Z307⟩,Z1286,Z2276,Z3528⟩,⟨(R u79 Z545 79),(R u125 Z1493 125),(R (R Z2641 u119 119) u123 123),Z3756⟩,⟨Z830,Z1852,(R Z2880 u55 55),Z3904⟩,⟨Z1053,(R u112 Z2051 112),(R u127 (R u125 Z3162 125) 127),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4024,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1069,Z2064,(R u125 Z3175 125)⟩,⟨⟨(R u79 Z331 79),Z4141,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1316 82),(R Z2300 u61 61),Z3542⟩,⟨(R u79 Z555 79),Z1546,Z2647,Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,Z2898,Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1121 82),Z2106,(R u63 Z3265 63)⟩,⟨⟨Z386,Z4163,Z386,Z386⟩,(R Z1366 u59 59),Z2348,Z3595⟩,⟨(R Z613 u108 108),(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2681,Z3823⟩,⟨Z925,(R u34 Z1924 34),(R u125 Z2957 125),Z3936⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4081,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1212,(R Z2166 u108 108),Z3337⟩,⟨(R u65 Z446 65),Z1404,(R (R Z2404 u15 15) u48 48),Z3651⟩,⟨(R u79 Z659 79),Z1765,(R u125 Z2731 125),Z3849⟩,⟨Z967,(R Z1983 u55 55),Z2995,Z3958⟩⟩,⟨⟨⟨Z261,Z4113,Z261,Z261⟩,Z1254,(R Z2196 u59 59),Z3488⟩,⟨Z512,(R Z1446 u96 96),(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨(R u79 Z761 79),(R u34 Z1800 34),Z2781,Z3882⟩,⟨Z1023,Z2021,Z3112,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2077,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u79 Z341 79),Z4149,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1325 82),Z2309,Z3561⟩,⟨Z562,(R Z1552 u96 96),Z2655,Z3789⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,(R (R Z2909 u119 119) u128 128),Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u24 24) u55 55),(R Z2116 u97 97),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z402,Z4167,Z402,Z402⟩,Z1375,(R u112 Z2358 112),Z3615⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),Z2693,Z3829⟩,⟨Z936,(R u98 Z1942 98),Z2968,Z3942⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4093,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1227,Z2174,Z3395⟩,⟨(R u65 Z452 65),(R u32 Z1411 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3680⟩,⟨Z689,Z1780,(R u125 Z2746 125),Z3860⟩,⟨(R u18 Z985 18),Z1991,Z3004,Z3982⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4119,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1264,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3500⟩,⟨Z521,(R (R Z1470 u30 30) u61 61),(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1826 98),Z2795,Z3886⟩,⟨Z1037,(R u112 Z2039 112),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2089,(R u125 Z3211 125)⟩,⟨⟨Z345,Z4155,Z345,Z345⟩,(R u82 Z1332 82),(R u125 Z2322 125),Z3575⟩,⟨Z580,(R u63 Z1566 63),Z2665,Z3799⟩,⟨(R u82 Z906 82),Z1893,Z2922,Z3923⟩⟩,⟨⟨⟨Z146,Z4057,Z146,Z146⟩,Z1158,(R u34 Z2134 34),Z3321⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),(R u112 Z2370 112),Z3619⟩,⟨Z628,(R u98 Z1735 98),Z2700,Z3833⟩,⟨Z950,(R u98 Z1949 98),Z2975,Z3947⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1234 u96 96),Z2181,Z3437⟩,⟨Z471,Z1423,Z2511,Z3686⟩,⟨Z701,Z1791,Z2756,Z3873⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),(R Z3017 u114 114),Z3986⟩⟩,⟨⟨⟨Z303,Z4123,Z303,Z303⟩,Z1274,Z2233,Z3517⟩,⟨Z541,Z1490,Z2623,Z3738⟩,⟨(R u112 (R u79 Z812 79) 112),(R u98 Z1838 98),(R Z2805 u114 114),Z3900⟩,⟨Z1044,(R u112 Z2045 112),(R u127 (R u125 Z3153 125) 127),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),Z2096,(R u63 Z3235 63)⟩,⟨⟨Z366,Z4159,Z366,Z366⟩,Z1349,Z2336,Z3589⟩,⟨(R Z590 u16 16),(R u32 (R (R Z1628 u24 24) u30 30) 32),Z2673,Z3806⟩,⟨Z917,(R Z1901 u97 97),(R (R Z2938 u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4062,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3328⟩,⟨(R u65 Z434 65),(R u32 Z1395 32),Z2380,Z3635⟩,⟨(R u79 Z647 79),Z1746,(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨Z962,Z1976,Z2989,Z3953⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,(R Z2191 u59 59),Z3451⟩,⟨(R Z507 u66 66),Z1430,(R (R Z2537 u97 97) u114 114),Z3703⟩,⟨Z721,(R Z1795 u97 97),Z2767,Z3877⟩,⟨(R u82 Z1009 82),Z2014,(R Z3092 u59 59),Z3995⟩⟩,⟨⟨⟨Z310,Z4129,Z310,Z310⟩,Z1288,Z2277,Z3536⟩,⟨Z548,(R Z1494 u95 95),(R (R Z2642 u119 119) u123 123),Z3757⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R (R Z2881 u24 24) u55 55),Z3906⟩,⟨Z1057,(R u112 Z2054 112),(R u127 (R u125 Z3163 125) 127),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1070,Z2065,Z3177⟩,⟨⟨(R u79 Z334 79),Z4143,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1319 82),(R Z2301 u61 61),Z3543⟩,⟨(R u79 Z556 79),(R Z1547 u96 96),Z2652,Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,Z2904,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1126,(R Z2111 u97 97),(R u63 Z3266 63)⟩,⟨⟨Z387,Z4164,Z387,Z387⟩,(R Z1367 u59 59),Z2349,Z3596⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1663 1) 34),Z2682,Z3826⟩,⟨Z926,(R u98 Z1932 98),(R Z2962 u123 123),Z3937⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4083,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1215,Z2170,Z3339⟩,⟨(R u65 Z447 65),(R u32 Z1406 32),(R u112 Z2476 112),Z3665⟩,⟨(R u79 Z660 79),Z1768,(R u125 Z2734 125),Z3854⟩,⟨Z970,(R Z1984 u55 55),Z2997,Z3959⟩⟩,⟨⟨⟨Z262,Z4114,Z262,Z262⟩,Z1256,Z2211,Z3491⟩,⟨Z515,Z1447,(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1801 34),Z2783,Z3883⟩,⟨Z1025,Z2027,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),Z2083,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z342,Z4151,Z342,Z342⟩,(R u82 Z1328 82),(R u125 Z2310 125),Z3564⟩,⟨Z565,(R u63 (R u32 Z1557 32) 63),Z2656,Z3791⟩,⟨(R u82 Z901 82),Z1882,(R (R Z2910 u119 119) u128 128),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1154 u24 24) u55 55),Z2117,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z403,Z1381,(R u112 Z2367 112),Z3616⟩,⟨Z625,(R u34 Z1714 34),(R Z2696 u114 114),Z3830⟩,⟨Z937,(R u98 Z1943 98),Z2969,Z3943⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4095,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1229 u96 96),Z2175,Z3399⟩,⟨Z455,(R u32 Z1412 32),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3682⟩,⟨(R (R Z694 u16 16) u30 30),Z1781,(R Z2749 u119 119),Z3861⟩,⟨(R u18 Z986 18),Z1997,Z3007,Z3983⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4120,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1265,(R (R Z2222 u111 111) u123 123),Z3503⟩,⟨Z522,(R (R Z1471 u30 30) u61 61),(R (R Z2616 u55 55) u59 59),Z3733⟩,⟨(R u79 Z804 79),(R u98 Z1828 98),(R Z2800 u114 114),Z3895⟩,⟨Z1038,Z2040,(R (R Z3123 u108 108) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4036,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),Z2091,Z3220⟩,⟨⟨(R u79 Z346 79),Z4156,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1337,(R Z2324 u111 111),Z3577⟩,⟨Z585,(R u63 Z1568 63),Z2666,Z3800⟩,⟨(R u82 Z907 82),Z1894,(R (R Z2933 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨Z158,Z4059,Z158,Z158⟩,Z1161,(R u34 Z2137 34),Z3323⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),(R u112 Z2371 112),Z3620⟩,⟨(R Z639 u15 15),(R u98 Z1736 98),Z2706,Z3835⟩,⟨Z952,(R u98 Z1950 98),Z2977,Z3949⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2183,Z3439⟩,⟨Z472,Z1424,Z2512,Z3688⟩,⟨Z704,Z1792,Z2757,Z3874⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3071,Z3991⟩⟩,⟨⟨⟨Z304,Z4125,Z304,Z304⟩,Z1277,Z2239,Z3521⟩,⟨(R u79 Z543 79),(R u125 Z1491 125),Z2630,Z3739⟩,⟨(R u112 Z816 112),(R u98 Z1841 98),Z2859,Z3901⟩,⟨Z1051,(R u112 Z2046 112),(R u127 (R u125 Z3154 125) 127),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),Z2097,(R u63 Z3236 63)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4160,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1362,Z2337,Z3591⟩,⟨(R Z591 u16 16),(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2678,Z3808⟩,⟨Z922,(R Z1903 u97 97),(R u125 Z2944 125),Z3930⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4063,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3331⟩,⟨(R u65 Z437 65),(R u32 Z1399 32),(R u63 Z2394 63),Z3639⟩,⟨(R u79 Z656 79),Z1751,(R (R Z2722 u55 55) u61 61),Z3841⟩,⟨Z963,(R Z1979 u55 55),Z2991,Z3955⟩⟩,⟨⟨⟨Z244,Z4110,Z244,Z244⟩,Z1247,(R Z2193 u59 59),Z3452⟩,⟨(R Z509 u66 66),(R Z1441 u96 96),(R (R Z2538 u97 97) u114 114),Z3706⟩,⟨(R u79 Z751 79),(R Z1796 u97 97),Z2768,Z3879⟩,⟨(R u82 Z1010 82),Z2015,(R Z3093 u59 59),Z3996⟩⟩,⟨⟨⟨Z319,Z4130,Z319,Z319⟩,(R u18 Z1297 18),Z2289,Z3538⟩,⟨(R u79 Z550 79),Z1532,(R Z2644 u123 123),Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,(R (R Z2883 u24 24) u55 55),Z3907⟩,⟨Z1063,(R u112 Z2055 112),(R u127 (R u125 Z3164 125) 127),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4028,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1074,Z2070,Z3194⟩,⟨⟨(R u79 Z335 79),Z4145,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1322 82),(R Z2302 u61 61),Z3555⟩,⟨(R u79 Z557 79),(R Z1549 u96 96),Z2653,Z3786⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,(R (R Z2906 u119 119) u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R Z2114 u97 97),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z399,Z4165,Z399,Z399⟩,Z1369,(R u112 Z2356 112),Z3613⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1666 1) 34),Z2690,Z3827⟩,⟨Z934,(R u98 Z1936 98),Z2965,Z3938⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4087,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1218,Z2171,Z3341⟩,⟨(R u65 Z449 65),(R u32 Z1407 32),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3666⟩,⟨Z669,Z1777,(R u125 Z2743 125),Z3858⟩,⟨(R u18 Z972 18),Z1985,Z3001,Z3960⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4116,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1259,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3495⟩,⟨Z516,Z1464,(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 Z1811 34),Z2793,Z3884⟩,⟨Z1027,Z2030,(R (R Z3119 u123 123) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1095 18),Z2086,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R u79 Z343 79),Z4153,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1329 82),Z2311,Z3572⟩,⟨Z569,(R u63 (R u32 Z1560 32) 63),Z2657,Z3792⟩,⟨(R u82 Z902 82),Z1887,(R Z2911 u128 128),Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1155 u55 55),(R u34 Z2122 34),Z3317⟩,⟨Z406,(R Z1388 u95 95),(R u112 Z2368 112),Z3617⟩,⟨Z626,(R u34 Z1719 34),(R Z2697 u114 114),Z3831⟩,⟨Z938,(R u98 Z1944 98),Z2971,Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4099,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1232 u96 96),Z2177,Z3415⟩,⟨Z459,(R u32 Z1413 32),Z2488,Z3683⟩,⟨(R (R Z695 u16 16) u30 30),Z1789,Z2753,Z3866⟩,⟨(R Z995 u24 24),(R (R Z2005 u111 111) u119 119),(R Z3015 u114 114),Z3984⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4121,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1267,Z2227,Z3506⟩,⟨Z532,(R u125 Z1480 125),(R (R Z2619 u55 55) u59 59),Z3735⟩,⟨(R u112 (R u79 Z807 79) 112),(R u98 Z1829 98),(R Z2802 u114 114),Z3896⟩,⟨Z1039,(R u112 Z2042 112),(R u127 (R u125 Z3151 125) 127),Z4011⟩⟩⟩,⟨⟨⟨⟨Z88,Z4038,Z88,Z88⟩,(R u82 Z1109 82),Z2093,Z3222⟩,⟨⟨Z349,Z4157,Z349,Z349⟩,Z1341,Z2329,Z3578⟩,⟨(R Z586 u16 16),(R u63 Z1571 63),Z2670,Z3801⟩,⟨(R u82 Z910 82),(R Z1899 u97 97),(R (R Z2934 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,Z1167,Z2140,Z3325⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),Z2374,Z3632⟩,⟨(R u79 Z645 79),(R u98 Z1739 98),Z2707,Z3837⟩,⟨Z960,Z1958,Z2978,Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4106,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,Z2185,Z3445⟩,⟨(R Z483 u2 2),Z1428,Z2513,Z3690⟩,⟨Z719,(R Z1793 u97 97),Z2761,Z3875⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3085,Z3993⟩⟩,⟨⟨⟨Z306,Z4127,Z306,Z306⟩,Z1282,Z2243,Z3524⟩,⟨(R u79 Z544 79),(R u125 Z1492 125),Z2636,Z3741⟩,⟨(R u112 Z818 112),(R Z1850 u108 108),Z2871,Z3902⟩,⟨Z1052,Z2047,(R u127 (R u125 Z3161 125) 127),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1119 82),Z2102,(R u63 Z3246 63)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4161,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R Z1363 u59 59),Z2338,Z3593⟩,⟨Z592,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z2679,Z3809⟩,⟨Z923,(R u34 Z1910 34),(R u125 Z2955 125),Z3934⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4064,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3333⟩,⟨(R u65 Z440 65),(R u32 Z1400 32),(R u63 Z2396 63),Z3641⟩,⟨(R u79 Z657 79),Z1763,(R (R Z2724 u55 55) u61 61),Z3842⟩,⟨Z964,(R Z1981 u55 55),Z2992,Z3956⟩⟩,⟨⟨⟨Z247,Z4111,Z247,Z247⟩,Z1248,(R Z2194 u59 59),Z3456⟩,⟨(R Z510 u66 66),(R Z1443 u96 96),(R (R Z2539 u97 97) u114 114),Z3708⟩,⟨(R u79 Z752 79),(R Z1798 u97 97),Z2769,Z3880⟩,⟨(R u82 Z1011 82),Z2017,(R Z3094 u59 59),Z3997⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4131,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1308 18),(R Z2297 u61 61),Z3539⟩,⟨(R u79 Z551 79),Z1534,(R (R Z2645 u119 119) u123 123),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,(R (R Z2884 u24 24) u55 55),Z3908⟩,⟨Z1064,(R u112 Z2057 112),(R u127 (R u125 Z3165 125) 127),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
