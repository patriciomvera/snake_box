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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138553095848026) (lf 90119) (lf 90119)) (lf 97318524510375) (lf 1540278906820018198) (lf 3359023)) (node (lf 13892722831) (lf 66524279136281) (lf 827491) (lf 3342687)) (node (lf 101715631349911) (lf 127007486189767) (lf 139104396091627) (lf 113259361976336)) (node (lf 56628003282983) (lf 114912858300615) (lf 2072763) (lf 117659421818926))) (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 32439284441139) (lf 1646745) (lf 3522871)) (node (lf 97317584773261) (lf 1414164371814629418) (lf 127558852591782) (lf 3506539)) (node (lf 14698111115) (lf 15638012103) (lf 132506990739664) (lf 119856968712216)) (node (lf 3825541159) (lf 62127843385361) (lf 16980353213) (lf 131953610063926))) (node (node (lf 1138699) (lf 8929061900174174208146) (lf 14698504347) (lf 3195205)) (node (lf 7748434236364146507923) (lf 1135011022429847708) (lf 132506789404873) (lf 3506547)) (node (lf 10403111055) (lf 113813212455051) (lf 133605898215603) (lf 128653330300956)) (node (lf 58827831894059) (lf 63228026200147) (lf 3293443) (lf 14362001475))) (node (node (lf 24740957921293) (lf 11437260579666835947542) (lf 6376054863) (lf 3162451)) (node (lf 100615582834835) (lf 811075) (lf 1630361895557480490) (lf 3416479)) (node (lf 811043) (lf 14832771277) (lf 139104933028021) (lf 15435874339)) (node (lf 7315234859) (lf 1744981) (lf 3244315) (lf 136353267253326)))) (node (node (node (node (lf 9518817198302440800262) (lf 16241279077) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688294) (lf 14430134423) (lf 3506479)) (node (lf 11745222791) (lf 8120639513) (lf 1892455) (lf 3342691)) (node (lf 32437539397651) (lf 127007486173319) (lf 139104396091565) (lf 128652524994576)) (node (lf 56628003266567) (lf 114363102478534) (lf 1925339) (lf 128654538260526))) (node (node (node (lf 10134610055) (lf 138554706460786) (lf 10134610055) (lf 10134610055)) (lf 63225878470707) (lf 52233044189267) (lf 3473723)) (node (lf 1204243) (lf 12685107355) (lf 62129454243913) (lf 3285391)) (node (lf 51129237069845) (lf 1908937) (lf 1085497268139327664) (lf 133051108442136)) (node (lf 11879653543) (lf 14027448521) (lf 778303) (lf 12482797626))) (node (node (lf 2885902347) (lf 12416622771) (lf 68725718605853) (lf 3342661)) (node (lf 46731190542357) (lf 4228341815) (lf 136905372803273) (lf 3342709)) (node (lf 10738647182) (lf 129206509461643) (lf 66528306159701) (lf 138548935098396)) (node (lf 102816082665643) (lf 63228026183699) (lf 3449251) (lf 15704342595))) (node (node (lf 918828891648401546) (lf 101717107957911) (lf 14832771233) (lf 3408215)) (node (lf 12282159251) (lf 1679561) (lf 15772246187) (lf 3359103)) (node (lf 1859747) (lf 14832738445) (lf 2039929) (lf 16107044899)) (node (lf 12684992683) (lf 7852433429) (lf 3522845) (lf 126458199326806)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 132503030849709) (lf 16711868629) (lf 3277107)) (node (lf 7600842263877932630150) (lf 101717107875993) (lf 1612345848116068390) (lf 3457383)) (node (lf 50031738724379) (lf 1035941177416278150) (lf 62129722695761) (lf 138548129792016)) (node (lf 127005875314855) (lf 113813011087502) (lf 2072701) (lf 138550143057966))) (node (node (lf 13355901063) (lf 92487031301390908245950482) (lf 12765570287955625000986) (lf 3375425)) (node (lf 10134659219) (lf 12550758555) (lf 57731273269289) (lf 3457393)) (node (lf 88521223397517) (lf 58829174317131) (lf 1666395641519816754) (lf 95667980976156)) (node (lf 11879653513) (lf 16174948557) (lf 1056893) (lf 12483076154))) (node (node (lf 10403045515) (lf 12416622741) (lf 14832853197) (lf 3342667)) (node (lf 1237015) (lf 175930450886712) (lf 1117024664621220008) (lf 3424633)) (node (lf 1319069) (lf 1053962173398212746) (lf 64329148440629) (lf 12482723875)) (node (lf 102816082649227) (lf 118211795902611) (lf 3383707) (lf 16912449603))) (node (node (lf 43431850270731) (lf 101167352135846) (lf 63229100089443) (lf 3539287)) (node (lf 14429642887) (lf 1630279) (lf 62129722712141) (lf 3473791)) (node (lf 1482915) (lf 52232238784587) (lf 1693423836756508728) (lf 16643981347)) (node (lf 15906250925) (lf 2007253) (lf 3326245) (lf 136353804124246)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 16711868617) (lf 3408183)) (node (lf 1225023080250851340) (lf 1116994424628740248) (lf 127558852821190) (lf 3359083)) (node (lf 12550643867) (lf 7047094345) (lf 1657395039200673872) (lf 100065759117336)) (node (lf 127005875298439) (lf 62127843434569) (lf 1711438235534524508) (lf 117659958689846))) (node (node (lf 22541666230281) (lf 102816485367955) (lf 121510733439131) (lf 3506497)) (node (lf 14161207443) (lf 139100905971869) (lf 108807456308923179341512744) (lf 3359091)) (node (lf 8117414155484147122316) (lf 99739700883462732043010058) (lf 16443662515) (lf 113260167282716)) (node (lf 32438747504683) (lf 16174948497) (lf 3162371) (lf 133053390143546))) (node (node (lf 13624369291) (lf 9002857885867424759956) (lf 16980353229) (lf 3457359)) (node (lf 47830433718279) (lf 21475885112) (lf 59930564976683) (lf 3187075)) (node (lf 1335331) (lf 7315496973) (lf 112434528969722038816768052) (lf 14362001443)) (node (lf 6862972516324592599178) (lf 1089990970954121427) (lf 3227925) (lf 126457662455886))) (node (node (lf 9731956875) (lf 1515577) (lf 133606435250403) (lf 3473755)) (node (lf 1253401) (lf 56630151012359) (lf 68727060930637) (lf 95667175669776)) (node (lf 98967590600866) (lf 12322785372643846045710) (lf 136905574121656) (lf 100067235512366)) (node (lf 1360121175480811558) (lf 47834326425623) (lf 3162411) (lf 128657491050586))))) (node (node (node (node (node (lf 548871) (lf 15435874405) (lf 548871) (lf 548871)) (lf 97318524477583) (lf 1540282755446259734) (lf 3408175)) (node (lf 11745222795) (lf 3825639449) (lf 860261) (lf 3514795)) (node (lf 12416458905) (lf 113812943986823) (lf 132507057873101) (lf 117657408552976)) (node (lf 56628540153895) (lf 114912858300559) (lf 1990891) (lf 119858445107246))) (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 63225610018867) (lf 2039961) (lf 3359035)) (node (lf 7674566190327676371080) (lf 1414164371814629402) (lf 127008761233574) (lf 3539307)) (node (lf 14698373275) (lf 13490512009) (lf 132506990739632) (lf 126454038577176)) (node (lf 7046766631) (lf 12396716465226540220488) (lf 1139544861982818492) (lf 133053121708086))) (node (node (lf 2885787659) (lf 1482805) (lf 990912328639266970) (lf 3227973)) (node (lf 1220629) (lf 516155) (lf 132506789404841) (lf 3539315)) (node (lf 87971266216078) (lf 120410282221707) (lf 1099011914909499570) (lf 131951865233436)) (node (lf 58827026554891) (lf 63228026216531) (lf 3326211) (lf 14630469699))) (node (node (lf 42333143965709) (lf 11437260579666835849238) (lf 1576312102422495310) (lf 3277139)) (node (lf 10268893319) (lf 598083) (lf 15772442827) (lf 3441021)) (node (lf 1368227) (lf 15906513101) (lf 1117027414004367540) (lf 15436374118)) (node (lf 7315234829) (lf 6241820755) (lf 3326235) (lf 138552290541646)))) (node (node (node (node (lf 1138823) (lf 16643981413) (lf 1138823) (lf 1138823)) (lf 96768768688270) (lf 14430036119) (lf 3522863)) (node (lf 13892706439) (lf 66524279021593) (lf 57731273482279) (lf 3359079)) (node (lf 50029725442067) (lf 127008023044231) (lf 132507057627309) (lf 131951059927056)) (node (lf 88858040197222780681601030) (lf 936862535504150670) (lf 1925307) (lf 131953073193006))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 63225610002451) (lf 52233044189211) (lf 3506491)) (node (lf 1812127763) (lf 102816351084699) (lf 62129454243881) (lf 3375473)) (node (lf 51129237020685) (lf 1646729) (lf 1990771) (lf 136349643374616)) (node (lf 12416524455) (lf 132505178595529) (lf 210015311609918) (lf 113262180548666))) (node (node (lf 9597722763) (lf 12685058227) (lf 68725718556701) (lf 3342663)) (node (lf 10182981059645284720658) (lf 4228341807) (lf 136905372803241) (lf 3252619)) (node (lf 10335993998) (lf 981897982156300426) (lf 66528306159669) (lf 11677319203)) (node (lf 96218878664843) (lf 102157552558725185994768402) (lf 3482023) (lf 16107044931))) (node (node (lf 918828892453732493) (lf 101717107859607) (lf 1712289) (lf 3424599)) (node (lf 14429642899) (lf 1745097) (lf 1062978719843958954) (lf 3383707)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 66528306077753) (lf 16107462768)) (node (lf 15906218155) (lf 1745107) (lf 3178789) (lf 128657222615126)))) (node (node (node (node (lf 1335435) (lf 133056342933606) (lf 1335435) (lf 1335435)) (lf 132503030849705) (lf 1761481) (lf 3309875)) (node (lf 1187857) (lf 136901614297257) (lf 1612345298024710182) (lf 3506535)) (node (lf 10404224881745549475850) (lf 1035945575462789254) (lf 13577380161132188991568) (lf 85772107743256)) (node (lf 100617059360903) (lf 1712209) (lf 68727329366109) (lf 102266795671606))) (node (node (lf 13356032135) (lf 102816619602099) (lf 12765570287955624935450) (lf 3408193)) (node (lf 10403094675) (lf 846779546229620890) (lf 66528037642313) (lf 3482023)) (node (lf 8117288054694580748428) (lf 58829979639883) (lf 1666395641519685682) (lf 100066027552796)) (node (lf 15637815465) (lf 14027432081) (lf 8658034801) (lf 126456320278586))) (node (node (lf 11476787339) (lf 16443187381) (lf 16980353243) (lf 3359055)) (node (lf 30238247673875) (lf 175930450886712) (lf 1925227) (lf 3449251)) (node (lf 1319065) (lf 1679437) (lf 68727597867093) (lf 12483584058)) (node (lf 129205167055019) (lf 133605361377491) (lf 3326221) (lf 117661569302606))) (node (node (lf 25839664226311) (lf 101167352135830) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 14429905047) (lf 47834058006599) (lf 62129722712109) (lf 3506559)) (node (lf 1417385) (lf 52232104534087) (lf 16712114409) (lf 16644333688)) (node (lf 12684992653) (lf 1745045) (lf 3211559) (lf 138552827412566)))) (node (node (node (node (lf 1543626759) (lf 133056611369066) (lf 1543626759) (lf 1543626759)) (lf 797232803100295312) (lf 2040021) (lf 3424567)) (node (lf 1225023080250851336) (lf 1116994424628641944) (lf 127558852821158) (lf 3391851)) (node (lf 12550627475) (lf 7047028745) (lf 132507057856721) (lf 102264782405656)) (node (lf 6715398561535624495238) (lf 44535523123217) (lf 1711438235534458972) (lf 119858981978166))) (node (node (lf 40133852274697) (lf 102816619585683) (lf 14832853195) (lf 3522881)) (node (lf 12013756563) (lf 139100905906333) (lf 108807751456828358694338600) (lf 3391859)) (node (lf 10805797015) (lf 99740291179273090748661770) (lf 16309313747) (lf 117658213859356)) (node (lf 58827026571307) (lf 1728595) (lf 3187075) (lf 136351925076026))) (node (node (lf 13624500363) (lf 1499191) (lf 14832738461) (lf 3490127)) (node (lf 47832447000599) (lf 581699) (lf 1630362445917470794) (lf 3219847)) (node (lf 319523) (lf 14027432139) (lf 112434676557187076642734132) (lf 14362632278)) (node (lf 8633859947400709554314) (lf 981902380739747986) (lf 3424537) (lf 128656685744206))) (node (node (lf 96216999387275) (lf 3825655861) (lf 128658297348258) (lf 3490139)) (node (lf 1261038683667218452) (lf 56630687883271) (lf 68727060930605) (lf 100065222246416)) (node (lf 1368103) (lf 12322848423588720623630) (lf 2072819) (lf 102266258800686)) (node (lf 1360121175480811534) (lf 52232641372183) (lf 3244331) (lf 131956025983066))))) (node (node (node (node (node (lf 548875) (lf 15704342629) (lf 548875) (lf 548875)) (lf 96218744414351) (lf 12617996332616565440534) (lf 3440943)) (node (lf 13892706443) (lf 3825541145) (lf 893029) (lf 3162467)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 132507057873069) (lf 119856431841296)) (node (lf 30239724199943) (lf 114912858267791) (lf 1990875) (lf 11677769774))) (node (node (node (lf 9597689991) (lf 138554572243056) (lf 9597689991) (lf 9597689991)) (lf 63225878454323) (lf 1117010369560772760) (lf 3391803)) (node (lf 7674638256168252850316) (lf 1414164371814563866) (lf 1908841) (lf 3178861)) (node (lf 8043618171440365453450) (lf 1712329) (lf 132506990543024) (lf 128653061865496)) (node (lf 7046897705) (lf 14027448525) (lf 1056863) (lf 136351656640566))) (node (node (lf 1812062219) (lf 7852171315) (lf 1810525) (lf 3260741)) (node (lf 15944596496403) (lf 516151) (lf 136904835915977) (lf 3178869)) (node (lf 10738679958) (lf 129207314800843) (lf 2007157) (lf 133051376877596)) (node (lf 58827831861259) (lf 50033618214931) (lf 3350935) (lf 827459))) (node (node (lf 9887797121270329483274) (lf 11437260579116744491030) (lf 1810641) (lf 3342675)) (node (lf 12282175639) (lf 630857) (lf 15772442795) (lf 3473789)) (node (lf 1400995) (lf 14027432077) (lf 1135041812513849524) (lf 15704342563)) (node (lf 1351139264859291660) (lf 7852433491) (lf 3391773) (lf 119861129461846)))) (node (node (node (node (lf 1204359) (lf 16912449637) (lf 1204359) (lf 1204359)) (lf 96768768655502) (lf 118211594469526) (lf 3162419)) (node (lf 113811198697607) (lf 101717107974297) (lf 1612345848116297798) (lf 3408231)) (node (lf 32437539397643) (lf 1035945575865450695) (lf 1135037413930401964) (lf 133050571571216)) (node (lf 100617059377319) (lf 114363102478478) (lf 1794235) (lf 133052584837166))) (node (node (lf 13355835527) (lf 63225878437907) (lf 52232909905947) (lf 3522875)) (node (lf 3422740499) (lf 12550824107) (lf 66527500755017) (lf 3408241)) (node (lf 1279072873654468628) (lf 1663051) (lf 64329148424243) (lf 138548666662936)) (node (lf 15637749927) (lf 16174948559) (lf 8658067577) (lf 117660227125306))) (node (node (lf 10403029131) (lf 16443154611) (lf 68725718491165) (lf 3244363)) (node (lf 954862087250813074) (lf 4228309039) (lf 1080992019110232232) (lf 3375481)) (node (lf 10805813401) (lf 1053955576194228362) (lf 68727329415253) (lf 11678277678)) (node (lf 129204361732267) (lf 102158438020455122562727954) (lf 3514795) (lf 16241279043))) (node (node (lf 1171471) (lf 100617327796375) (lf 14765654176) (lf 3473751)) (node (lf 118209782145171) (lf 1745101) (lf 1941613) (lf 3408255)) (node (lf 1384611) (lf 8707854109071898132620) (lf 1693423836756607080) (lf 16241279011)) (node (lf 12685025453) (lf 14832804051) (lf 3227941) (lf 131955757547606)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 132503030849681) (lf 2040023) (lf 3326259)) (node (lf 44531361898505) (lf 136901614297241) (lf 128108608413863) (lf 3539303)) (node (lf 10537361555) (lf 1035945575865442438) (lf 1657395039200706664) (lf 10939990040)) (node (lf 127005875364007) (lf 62127843434573) (lf 14020102025498824900700) (lf 12214362166))) (node (node (lf 7305658333200028598407) (lf 100617462112403) (lf 12765561280206010400794) (lf 3440961)) (node (lf 10403111059) (lf 103916399665309) (lf 66528037642281) (lf 3506545)) (node (lf 8117414157133615939732) (lf 50033081278475) (lf 1666395090623021106) (lf 102265050841116)) (node (lf 15637881001) (lf 16174948553) (lf 1056889) (lf 128655343566906))) (node (node (lf 13624270987) (lf 12685058197) (lf 16980353237) (lf 3408207)) (node (lf 47830433718291) (lf 21475885118) (lf 59930565173323) (lf 3473785)) (node (lf 1319057) (lf 6241755211) (lf 68727597867061) (lf 13825064995)) (node (lf 129204361715851) (lf 120410953375891) (lf 3457297) (lf 119860592590926))) (node (node (lf 43431850270727) (lf 101167352037526) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 118209782145159) (lf 56630687948871) (lf 68726792478797) (lf 3539327)) (node (lf 1482921) (lf 52232104501263) (lf 16712114361) (lf 16912449571)) (node (lf 15906349229) (lf 1761367) (lf 3260711) (lf 14630559834)))) (node (node (node (node (lf 2617368583) (lf 136355146301546) (lf 2617368583) (lf 2617368583)) (lf 1080961228892078224) (lf 1745049) (lf 3473719)) (node (lf 1225023080250834952) (lf 1116994424494424216) (lf 1044962122311188646) (lf 3441003)) (node (lf 14698111123) (lf 14027399367) (lf 132507057856689) (lf 113259898847256)) (node (lf 8486285992611741450374) (lf 62127843434513) (lf 16980549853) (lf 126456051843126))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 14698569931) (lf 3547567)) (node (lf 14161240211) (lf 851282596235411612) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 10805797007) (lf 120410416455883) (lf 16309313715) (lf 119857237147676)) (node (lf 58827831877675) (lf 50033618231379) (lf 3227907) (lf 138550948364346))) (node (node (lf 7453250302387237781643) (lf 31339772698647) (lf 6376087639) (lf 3539279)) (node (lf 47832446984199) (lf 614467) (lf 1630362445917470762) (lf 3375485)) (node (lf 352291) (lf 14832738507) (lf 139104933028083) (lf 14630469667)) (node (lf 8633913990596238000266) (lf 1089988771796639890) (lf 3490073) (lf 131955220676686))) (node (node (lf 9731956871) (lf 3825655833) (lf 133056343859362) (lf 3539291)) (node (lf 1261038683667218440) (lf 98530627489893313900199942) (lf 62129722466349) (lf 102264245534736)) (node (lf 30239724216359) (lf 12322848423588720590862) (lf 2072811) (lf 11677491246)) (node (lf 1360121175480778766) (lf 1540282755446358086) (lf 3309867) (lf 133055537627226))))) (node (node (node (node (node (lf 548883) (lf 16107044965) (lf 548883) (lf 548883)) (lf 792729753094504590) (lf 14430134471) (lf 3457327)) (node (lf 113811198697611) (lf 8120639529) (lf 958565) (lf 3309923)) (node (lf 1269787) (lf 118211393151111) (lf 139104396091597) (lf 126453501706256)) (node (lf 56628540203047) (lf 113813078204559) (lf 1990843) (lf 126455514972206))) (node (node (node (lf 13355786375) (lf 136355683172466) (lf 13355786375) (lf 13355786375)) (lf 32439284424723) (lf 1794139) (lf 3440955)) (node (lf 7674638256168252833928) (lf 12685107379) (lf 66528037642343) (lf 3342701)) (node (lf 1286173) (lf 15638077641) (lf 132506722107568) (lf 131951596797976)) (node (lf 7046766601) (lf 132505178595533) (lf 1056831) (lf 138550679928886))) (node (node (lf 2885804043) (lf 7852171285) (lf 51133398294557) (lf 3293509)) (node (lf 29139004497941) (lf 516143) (lf 136904835915945) (lf 3309941)) (node (lf 10738679950) (lf 120410416439435) (lf 68727597867123) (lf 136349911810076)) (node (lf 90067113590792198824411146) (lf 63227757748243) (lf 3416479) (lf 15435874371))) (node (node (lf 774704907479523466) (lf 101717107957927) (lf 1810593) (lf 3359063)) (node (lf 14429659287) (lf 11953940565911115726914) (lf 129207851638955) (lf 3539325)) (node (lf 1466531) (lf 15906611405) (lf 1135043461982617780) (lf 15704809578)) (node (lf 11879686315) (lf 7852499029) (lf 3490077) (lf 14362124374)))) (node (node (node (node (lf 1335431) (lf 128658296356966) (lf 1335431) (lf 1335431)) (lf 96218677297294) (lf 1761493) (lf 3195187)) (node (lf 13892968591) (lf 136901614297269) (lf 1612345848116297766) (lf 3424615)) (node (lf 50029725442059) (lf 963883583378350214) (lf 1974385) (lf 136349106503696)) (node (lf 127005338443943) (lf 114363102445710) (lf 1135040162709586106) (lf 136351119769646))) (node (node (lf 11208417415) (lf 92484965266054652776169490) (lf 12765570287955625001034) (lf 3350935)) (node (lf 5570224147) (lf 12550824091) (lf 66527500754985) (lf 3441009)) (node (lf 1279072873654468620) (lf 50033081294923) (lf 1666395641519816786) (lf 10940022812)) (node (lf 12416589993) (lf 14027448465) (lf 8658067569) (lf 119859250413626))) (node (node (lf 11476770955) (lf 12685090997) (lf 14832853205) (lf 3260747)) (node (lf 954862087519273109) (lf 21475344440) (lf 1117020816129196200) (lf 3408249)) (node (lf 10805813393) (lf 1053962173263995018) (lf 68727329415221) (lf 12215148598)) (node (lf 102815948431499) (lf 133605092925651) (lf 3547567) (lf 16643981379))) (node (node (lf 25839664226315) (lf 828762948696850582) (lf 1859683) (lf 3490135)) (node (lf 12282159239) (lf 14228750536) (lf 68727060930667) (lf 3441023)) (node (lf 1417379) (lf 1695823) (lf 1693423836756607032) (lf 16241680498)) (node (lf 11879686285) (lf 1810645) (lf 3309861) (lf 133055269191766)))) (node (node (node (node (lf 89070240874630) (lf 138553901154406) (lf 89070240874630) (lf 89070240874630)) (lf 132503030833297) (lf 1761433) (lf 3359031)) (node (lf 1224988445433233416) (lf 833265998702641304) (lf 127008828350631) (lf 3342697)) (node (lf 10537361547) (lf 5436416071) (lf 1657395039200706640) (lf 95667712540696)) (node (lf 127005338427527) (lf 44535523155985) (lf 1711438235534524524) (lf 113261912113206))) (node (node (lf 13745036271623) (lf 133602945179827) (lf 12765570287405265141786) (lf 3473729)) (node (lf 12013723795) (lf 103916399599773) (lf 62129453998121) (lf 3539313)) (node (lf 8117414157133615939724) (lf 58829979607051) (lf 16443662563) (lf 10469531676)) (node (lf 1400875) (lf 14027399313) (lf 1056881) (lf 131953878499386))) (node (node (lf 11476885643) (lf 16443220149) (lf 14832803997) (lf 3440975)) (node (lf 30238247673863) (lf 175930450886712) (lf 59930565173291) (lf 3539321)) (node (lf 10805813401) (lf 7315628109) (lf 68727329169461) (lf 13825761358)) (node (lf 129205167022219) (lf 133605092909203) (lf 3522833) (lf 13825253454))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 7896026202252887867526) (lf 47834057990151) (lf 68726792478765) (lf 10939924496)) (node (lf 1482925) (lf 12322848423588720623686) (lf 16712016057) (lf 16912769148)) (node (lf 1433647) (lf 52232641470487) (lf 3326247) (lf 126458467762266)))) (node (node (node (node (lf 4764852231) (lf 138554169589866) (lf 4764852231) (lf 4764852231)) (lf 1466419) (lf 2040009) (lf 3506487)) (node (lf 97317584773263) (lf 1531963) (lf 1044962122311188646) (lf 3457387)) (node (lf 12550627467) (lf 1646791) (lf 132506789224625) (lf 117657945423896)) (node (lf 8486322021408760414342) (lf 62127843418129) (lf 16980484317) (lf 128655075131446))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 14698569883) (lf 3178821)) (node (lf 14161436819) (lf 1135011022429913244) (lf 136905372803303) (lf 3473779)) (node (lf 10805764239) (lf 129206509478091) (lf 16309182643) (lf 126454307012636)) (node (lf 32438747488267) (lf 63227757764691) (lf 3260675) (lf 13825065027))) (node (node (lf 15944059559947) (lf 11437260579666835947558) (lf 6376087631) (lf 3211601)) (node (lf 10268893331) (lf 680003) (lf 1630362445917274154) (lf 3391869)) (node (lf 417827) (lf 15906480331) (lf 136905641320629) (lf 14631067738)) (node (lf 1417261) (lf 1089990970819895442) (lf 3522841) (lf 133054732320846))) (node (node (lf 11745239183) (lf 8120639543) (lf 133056612294818) (lf 3318163)) (node (lf 1261038683667202056) (lf 118211393167559) (lf 110016824881924623227781164) (lf 9664225296)) (node (lf 25841275035655) (lf 12322848423038629232654) (lf 2072795) (lf 113261375242286)) (node (lf 11142112669538808283150) (lf 1540282755446358038) (lf 3391789) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b616d82e10919 0xe32417c32505dd 0x1a2a418c391063a 0x20d631888338dd6) (w 0x18c241bc6d30c09 0x173c31d48398dd6 0x20f636986d09077 0x1b4c357483f8c6a)) (q (w 0x1bac30048418da2 0xb1c16287789087 0x211e2538518908b 0x16aa424c4a70ad9) (w 0x1ba42d5484b8de6 0x1b34427c5d1109b 0x214e37586cc90a3 0x1b462e486d10add))) (q (q (w 0x188a42ac8330d99 0x21442b748578dd6 0x216e41f82d690b3 0x172c348485d8ade) (w 0x2122430c49310bf 0x20e4300485190a2 0x185a431c2d71073 0x6b4268485390a6)) (q (w 0x20be1ad882e90cb 0x1bac3554867871e 0x21ae1a082ee90d3 0x21362e882c31099) (w 0x1744436c63105a9 0xb0c437c5ab0dd2 0x21ce0e9820e90e3 0x21b243ac18703f1)))) (q (q (q (w 0x21e60fd88779086 0x51a431c86303f1 0x9ca43dc149016a 0xb143c9487d81a2) (w 0x219c1c8487f8586 0x22060e081fa90cf 0xb1c441c2c30ef5 0x221e0aa8148910b)) (q (w 0x8c42f586d90c19 0x3cc0a5460d82d6 0x222e13f825e9113 0x22361908495099d) (w 0x148a447c2530acd 0x1a2a448c52706c6 0x210428a468b90d2 0x16b427784a70ae2))) (q (q (w 0xc441d382ee9127 0x18c41694895863a 0x18c244cc5d1112f 0xb4c150889b90ae) (w 0x227e2808520913b 0x22862e88631059d 0x126a2ecc6cb0bb1 0x23c0a348a3832a)) (q (w 0x229e3ad8016914b 0x23c3cb48a98106 0x20c00b48ab8ef2 0x22be3bc874f115b) (w 0x22b63bb88ad0f21 0xb52300c60103f9 0x1acc32c48b18586 0x18c42e886009167))))) (q (q (q (q (w 0x196a45ac8b10c03 0x1826304865b8d06 0x186a45bc279059d 0x1b8431948b98b92) (w 0x22f616a88bb8dbe 0x18aa45fc6eb0ce5 0x1b84312462b8b9a 0x18ae315867a9183)) (q (w 0xb523afc75f002d 0x11743f948c3858e 0x1ddc00b48c59002 0x1d4e3a98016918f) (w 0x17c417385c50c91 0x232e1d482ee9193 0x232a466c3050711 0x1bbc2d548cb88a2))) (q (q (w 0x11641d2846c8ddf 0x233e210841d05de 0x234622c845505dd 0x234e3c1808f0fa9) (w 0x235622f84610fc9 0x1f4a46bc6df0b31 0x236622e845f119e 0x236e3af80850fa9)) (q (w 0x1b72303c5cb0c0d 0xe9417748dd9086 0x1e6422e879a91bf 0x238e375861691c3) (w 0x239e13188e58c62 0x19aa2e6c5cd0c3d 0x1bac333466b8da6 0x1ada474c6cd0ccf)))) (q (q (q (w 0x18ee31d85190b9e 0x22c4475c84f0c61 0x1d3e3a7801691db 0x195a305c5cf0c15) (w 0x9fc3f848ef8cd6 0x9da479c79911e3 0x1b8436f48f5832a 0x174431182a28dbf)) (q (w 0x23e645888f78c62 0x82a47dc08f0295 0x1d6c0bc48fd811e 0x23fe31f82e68eb7) (w 0xb523bbc77702f1 0x17142f849018c66 0x20c0a345c582d6 0x46c06f81448be3))) (q (q (w 0x241631c82d49207 0x1dfa483c1230295 0x9da484c0850106 0x1d7a485c16302ce) (w 0x2436091811f0236 0x47c487c0830295 0xb1c16288aa9223 0x2456162874e9227)) (q (w 0xb6248bc11f0236 0x180416a48e791ce 0x246e08e80169233 0x19d248ec6eb0ca5) (w 0x247e33486758dc2 0x12fc41249218862 0x16d43f84923902e 0x1f8c1d68824924b)))))) (q (q (q (q (q (w 0x22864508616924f 0x1244494c85f0cd9 0x186e41b861a9257 0x11b41c4835d05dd) (w 0x24b63698656906f 0x16c497c195041d 0x21c1c7838d0626 0x204c1e187f69263)) (q (w 0x1d363a680169267 0x5a485c90b002d 0x74410547578eae 0x67249bc087126b) (w 0xc9c267419d82c6 0x1bca49cc5250a46 0x8ec13946f38d06 0x149a49ec0e11277))) (q (q (w 0x1ac249fc3250652 0x1bac34c49418b96 0xe3a4a1c6cd0d33 0x188c15249458612) (w 0x70415249478ba2 0xa6c0ba82989293 0x1b3c2e388d68533 0x235e2a3829b8ade)) (q (w 0x1694300c60105ad 0x25360c3894b8b52 0xb4235ec6d30d79 0x1ae24a7c5a90b4a) (w 0x13b429146eb8dd6 0x148c1b1850c92a3 0x254e0da83638a4e 0xb4a4aac1af0435)))) (q (q (q (w 0x1b324abc5991176 0xe4c1c7495990ae 0x1b3e36f86ce92b7 0x97a47bc8f705a5) (w 0x8a40e081ff0c36 0x1b642dc495d8b52 0x5ac00485eb12bf 0x258e0dd81c312c3)) (q (w 0x16624b2c5490add 0x1b8435d49678dba 0x1744366856e92d3 0x15ba35cc5a50d72) (w 0x14cc1fb826110a6 0x1ae62d485a50d72 0x214e2d485a5112d 0x1aee35d86e10d19))) (q (q (w 0x21e244bc5350926 0x7044b5c5a90b4a 0x16ec2dc800892db 0x16ee18e83128b73) (w 0xe3a4b7c6df0d59 0x15142cb49718062 0x25d630381f892e7 0x98c30b85d110a5)) (q (w 0xe32429c5a904fa 0xd1c2ddc3910b76 0x185e44c861692ef 0x180a4bcc1e703b9) (w 0x16624bdc6250dc2 0x25fe2a3897d917a 0x1caa30bc61704c1 0xa924c0c27d04fe))))) (q (q (q (q (w 0x169416989839136 0x7043c749858b52 0x11142cc49878f76 0x173e2e7862c9313) (w 0x52a316c5470b31 0x5a423e498b81a2 0x263642b86dc88fb 0xa924c7c5cb0c39)) (q (w 0x17441078623036e 0x8a42a386b88c47 0x264613f82d68d73 0x194a4c9c4a70ae1) (w 0x172c31b465390d2 0x5ec0db820e8b97 0x16a42d288f690d3 0x172e2e586b091ef))) (q (q (w 0x8a447b46b185ae 0x1ffa4cbc7ab132b 0x18dc16a499984fe 0x15c02981469337) (w 0x158e1f88562933b 0x1a7a472c8e504c1 0x2686314899f8d66 0x268e0f481ed0415)) (q (w 0x1a424d2c1a90415 0x8a41514691931e 0x269e370869a931f 0x268426e46198c32) (w 0xeac1c749a1854a 0x171c31282a49353 0x26ae2d288b08c4b 0x14824b5c06d12d5)))) (q (q (q (w 0x1b6433049ad89da 0x26be2a387e28cc3 0x232a48dc91b0ffd 0x23c3a648cb889e) (w 0xcac05349b18116 0x264e2d289928657 0x1aaa4d9c4ef0b35 0xbc0a549b58cce)) (q (w 0xfcc06749b78116 0xbba4dcc0c104a2 0x26ee20682ff081e 0x1a3c27083730925) (w 0x18142e385c90d36 0x11c40e081ff0c06 0x13bc28b43738b52 0x1726369868e8b8f))) (q (q (w 0x103234dc45105dd 0xbba4dec02f0066 0xd8419289bf87de 0x2706047838c86c3) (w 0x133a4e1c1770439 0x271629085250366 0x271e207841305dd 0x11b215ec1ed0579)) (q (w 0x186c0fc49c982a2 0x107c17749cb84c6 0x273e0b9829c939b 0x268234dc44f0d35) (w 0x1a4413149a18b52 0x1a2c24846918922 0x754107468b8a32 0x274e1d488de93a3))))))) (q (q (q (q (q (q (w 0x13bc0fd88dd0b35 0x23762d485a50382 0xe2a4eac60703f5 0xe424ebc3af0102) (w 0xeb41c449d9811e 0x1d7c22e88a693b7 0x277e0d5819c93bb 0x278e13b89e184e6)) (q (w 0x166a38ac715002d 0x98a2e8c5d10dba 0x257c31f461b8c36 0xdc31fc2e70012) (w 0x3f406480c50076 0x89c4b0495f81f6 0x117c3ff49e58442 0x5b400b49e78fc2))) (q (q (w 0x1d7c22f875682db 0x27ae1da82ee93d3 0x27b63cd845f0f2d 0x1c824d0c1c11341) (w 0x9da4f7c71d08be 0xbb421249f1847a 0x11743e949f385d2 0x15e24fac8d50faa)) (q (w 0x118445349f7894a 0x23240b549f98eae 0x25664ac89929193 0x114c4fdc32508d9) (w 0x1f6c23087ea93fb 0x1c0c230870093ff 0x1dfc23087809403 0x1fb423087dc9407)))) (q (q (q (w 0x281e2e782a2940b 0x28263d6845d0f5d 0x282e3f281110e75 0x28363f4845d0fed) (w 0x283e3c0845d0f05 0x284638f845d0e41 0x13bc509c4490b35 0x11743fd4a158b4a)) (q (w 0x5540a34a178fda 0xc7c1874a1980f2 0x240e0a989029437 0x11f250ec3450711) (w 0x8d41394a1f892e 0x10bc33a86ec9443 0xa2c07e4a238b56 0xcd431f428b8072))) (q (q (w 0x16c41694a25865e 0x21762da885c944f 0x19ca514c3670a19 0x136a339c42f0ba2) (w 0xc8c01f4a2b89de 0x12fc2934027804e 0xf141de863e8647 0x108420e82ee945b)) (q (w 0x28c614482d6945f 0x27aa4e6c41b1399 0x7c451449eb8762 0x19e2514c5270a42) (w 0x1384217869f0d66 0xf7a519c3330d3f 0xfa51ac5890b06 0x9605380a5004a))))) (q (q (q (q (w 0x83a01fc3050819 0x1441c640a7934a 0x1bb42d549a580b2 0x14bc34186c08ddb) (w 0x22643744a378cf6 0x18bc32848998b56 0x28e6004833b0b86 0x173613085cd0cdd)) (q (w 0x1acc378c6f10b55 0x130c24d46598cb2 0x6a40ce4a3b8322 0x16ac379866e947b) (w 0x192632482e68de7 0x166a51fc0850295 0x1a0c33748bb9176 0x16ac2e886e88cdf))) (q (q (w 0x1ba650386f48ba3 0x166a503c6ab0a29 0x20ec5134a41931a 0x188631e86209487) (w 0xe22522c3930a25 0xeb4523c38d005a 0x292e0a981449493 0x86a42dc85b0ae1)) (q (w 0x291c1894a4d82aa 0x5443984a4f8712 0x9cc017819c94a3 0x8f44424a5384e2) (w 0x295e253848c94ab 0x9ca52cc1af04e9 0x64424d4a5b8172 0x19ca52fc4c714bb)))) (q (q (q (w 0x190c1734a618892 0x126c019830e8c87 0x21942514a638932 0x15ec3c848658932) (w 0x293a533c5af14cb 0xbbc4e98a69867e 0x29b60d684cc94d7 0xb9a537c1231109)) (q (w 0x1a0c33d46478c8e 0x295652a88448cf7 0x1e2a374c6e90b55 0x2172428c78710a2) (w 0x3cc4224a718512 0x1a3e496868e94e7 0x11b2496c2891131 0xbd41bb4a7587de))) (q (q (w 0x29e6252856c94ef 0x123a53dc4bf0a41 0x19d42174a7d82f6 0x11ee0b4847a94ff) (w 0x66a120c1670481 0x5a423f419b82c6 0x7660b281d888ff 0x76a0eec16503b9)) (q (w 0x58c0cf41db82ca 0x26c604289b0833f 0x21224bcc16512f1 0x120c25c48498b66) (w 0xcee16e833a8973 0x12ea19cc2dd0671 0x120c25e44bb8906 0x156e243855a897b)))))) (q (q (q (q (q (w 0x8c22acc4870ab1 0x57c117423182be 0x62e0ad818a845f 0xf3227fc48509fd) (w 0xb7c1e543cd85be 0x71e0ae81c68797 0x11d217ec2db05f9 0x584239447582c2)) (q (w 0x5860b0847688e7 0xb4223bc08313a1 0xb1444549d18586 0x246e3b9891a9117) (w 0x28e2306c15f0c19 0x5744b14a3985ba 0x289616e8a2492c7 0x21ba516c2df1459))) (q (q (w 0x17040044a818b62 0x170e2e180088b83 0x222dec5bd0011 0x17ac0b540098b7e) (w 0x17ae2f6816a8b7f 0x7920b5c5ef02d5 0x190417341e58bfe 0xb9e32282e68bdb)) (q (w 0x16aa231c68108c5 0x1b842f245ab8dea 0x79637081e48bcb 0x17522edc6d30bb5) (w 0x1a0c2ee45d58d66 0x179e34185e68bbb 0x177a2ebc63d0bad 0x18f42f445df8c7a)))) (q (q (q (w 0x17be36c86848bd3 0x183a2fcc6d90bf1 0x1b6c2f645ff8db6 0x16f636585bc8bdb) (w 0x190a2f5c6cb0bd5 0x1aa42fa460f8d96 0x18f6354864e8beb 0xb9a004c6a90011)) (q (w 0x19fc2e042e78d52 0x190633f86468b83 0x178a2e9c62f0ba5 0x18bc2fb45e38c5e) (w 0x185631786148bef 0x5a2e1c62f0b85 0x5c400b416382c6 0x5a60b4801682e3))) (q (q (w 0x5a0acc159002d 0x59c00b416582ca 0x5be0b7801682cf 0x5a317c763002d) (w 0x1dac00b46438ede 0x191e39780168c8b 0x5a327c773002d 0x1bdc00b467f8ece)) (q (w 0x3e0078178802f 0x5e2009c01302f1 0xb8423a4015802a 0x11ce170847282f3) (w 0x5e20b0c2e102c1 0x120423941798902 0x586240816088e7 0x274223ac1ad1119))))) (q (q (q (q (w 0xb2c4a446818b62 0x1a162d988468d07 0x1232354c00b1261 0x16c43c846b39252) (w 0x1e3a369c57b0d97 0xccc53b46d98b6a 0x2992370c77f0db7 0x1e24253851309de)) (q (w 0x19d432a45138b06 0x129c2778a068deb 0x1b8237bc5830f12 0x149a397c393075a) (w 0x14340f88173099e 0x1cbc3b3c9c50ec7 0x213c45986f70f16 0x1e0c3c78a550de2))) (q (q (w 0x283c3c885830f12 0xa8a37bc7870f02 0x106c37b472f8222 0x150c177840f05de) (w 0x16c42c1847b0af6 0x221237bc57b0f22 0xfc437b476b8b0e 0x161417783eb05de)) (q (w 0x4c00781668def 0xec4289878a8edf 0x1dce23685138726 0x1cbc398845b02a2) (w 0x1bc437689411182 0x1dca423c783141e 0x2304397873108b6 0x1dce37886ed1282)))) (q (q (q (w 0x5240a280bb1361 0x1dfc1d288370816 0x87c176877308be 0xa2408888f68ee7) (w 0x23b40a88731111b 0x211c20b87170ee6 0x150c2c3821f0ef6 0x160c3c186f708f6)) (q (w 0x1cc23b9c7870ed6 0x111422d84310222 0x23b60a98424908f 0x105c38b8289144d) (w 0x144c423846d11da 0x16ac4a0867b1076 0x1e3c17686f11096 0x101c1c745138776))) (q (q (w 0x1dfc1eb83a51362 0x1dec289845f141e 0x1dcc2bd85870f22 0x1e0c37b87870f1e) (w 0xe9437045138ed6 0x54423686e18726 0x2304397873108b6 0x283c37886ed1166)) (q (w 0x87c3bd84150f02 0x11ec3c385430b0e 0x160c3c487830dee 0x288a3b9c5130ed6) (w 0x278c3bc48478666 0x212c33783ff01b6 0x1c5c00680b9017e 0x108c3c08a0f07b6)))))))) (q (q (q (q (q (q (q (w 0x144c3b983bb082a 0x1b4c3b586f705da 0x214422f877e8a27 0x1c5a369c3b1074a) (w 0x1b5c20b883b1462 0x1e2c4288849141e 0x20ec16a47738f0e 0x1b3e367884891ef)) (q (w 0x1cc43c58851142a 0x1e443c3845b1452 0x2322428c7890da6 0x165a498c4ad095e) (w 0x293444849498dbe 0x1b4c428846d0ee6 0x5d40bb84cf110a 0x1e3c2bd85870ace))) (q (q (w 0x160c3c186f705da 0x16622b3c5130a8a 0x11b40a887310892 0x1b7445989890dc2) (w 0x283c442884f0de2 0x1e442c384150f02 0x1bdc3c385670aba 0x15142c187890f06)) (q (w 0x2e44f145678a26 0x213c4b346d3801a 0x1bc62e585168dc3 0x159c36c855d0d95) (w 0x29c438b45138a26 0xec4533878a8abb 0x1bde19e8a4e8acf 0xdfa289c5850a25)))) (q (q (q (w 0x141c4e2477391de 0x259e48f843690a3 0xe244c4c055069d 0x7c42864a07871e) (w 0x1ab2511c5210a4e 0xe4c28b46ad9292 0x3bc07481689293 0x24b42c388829463)) (q (w 0x10744e687170f1e 0x103c5074a5585de 0xbbc2c28a5514cf 0xbc4237886494ab) (w 0x247434c837709b6 0x29de1c985170d56 0x2a0e21988f70cf9 0x1742542c8bd0b35))) (q (q (w 0x2e41ed4a87888a 0x2a260f889548173 0x4dc05882550199 0x1a22066c1450266) (w 0x19641bd41378b86 0x1bc637882d48cb3 0x1dfa356c6ad0a2d 0x2a2e1968333119a)) (q (w 0x2a3629084a510b5 0x1d32306c1bd0c19 0x2a3e0098015001e 0x50a548c8f70d45) (w 0x10dc1ff810701a2 0x7c03882f3145a 0x19bc1bd837700da 0x212c19986750cb6))))) (q (q (q (q (w 0x11ac37c877f0dda 0x1e141c983b3074a 0x7e3c483530e96 0x17420a1c00d0249) (w 0x17463c4878b09de 0x2a1c46084d90549 0x116c39881110dda 0x1cc408884451506)) (q (w 0x160c3c48a5508b6 0x161c3bd857b0f22 0xccc53b44d98ed6 0xe943c5877f09de) (w 0x1e2452a85130762 0x212e2bd87910b06 0x160c3c48a8b11d9 0x11b452a82ed0a26))) (q (q (w 0x294253bc4d91096 0x2942541c4330892 0x18c445f8a830222 0x105c38b828905a6) (w 0x212c2368a7711da 0xbb43c7876b09b2 0x1dec2bd879114aa 0x7c3c044d98b0e)) (q (w 0x161c26c8885082a 0x28a200fc58314aa 0x13bc542484b897e 0x111442585d091db) (w 0x2a122e8c79108da 0x29de25f852109da 0x112453b88ed0f15 0x1e443c481510e62)))) (q (q (q (w 0x1364442801f0ba2 0x144c2c1857b0b0e 0x7c2c28782803f 0x136627786f0803f) (w 0x3ac2e8c3d70819 0xe94182838f1362 0x1e0c507845f0efe 0x23b6185840c8de3)) (q (w 0x295400f85850de1 0x106c3c7401f8a26 0x7c1778a650b5a 0x29561d6846c8de3) (w 0x1b2a532c5b7003d 0x1e2c25f85210a0e 0x144c2da878f14ca 0x7e00f86f10ace))) (q (q (w 0x144e03a82f906f9 0x1a322b3c6f5085d 0x34420246cb8dbe 0x11bc432814505e2) (w 0xf0c218852f020e 0x13bc19986728de3 0x22fc37586f094cb 0x1652378c6dd0cce)) (q (w 0x1b7c217852f09aa 0x29de459837e89ab 0x1b9c541c83b05b1 0x2a1e189838e950b) (w 0xd3c545c0550016 0x166254aca4f1527 0x1e3c2a384490de2 0x3bc074874c8de3)))))) (q (q (q (q (q (w 0x1b944a08684952f 0x112437885990f0e 0x1a163c785470f16 0x5140a380e91361) (w 0x1bc644288450232 0x25f62a3844912f9 0xa6a54cc02b02c5 0x1a5a54dc5470892)) (q (w 0x217225cc4b90b86 0x2a7e1448a9d8a8e 0xa240a88a9b0e61 0x19b2550c1530e2e) (w 0x11c41fe84db133e 0x2a8e1e1833305ea 0x28aa552c07d0291 0x151c23888491286))) (q (q (w 0x2a9e1c9846c9287 0x2262554c0ef0291 0x2a6c3c88581110a 0x54c38b828914a2) (w 0x2aae2c0879094a3 0x522550c8851542 0xffc0368aad81a2 0x19dc459866b06f6)) (q (w 0x151c3c84aaf8cf2 0x41c55784369563 0x34406a8a25028a 0xff41ff82f705e6) (w 0x1e041e1874b0f0a 0x16045584aaf8efe 0xa24442856f1563 0x2abc33386f30d9a)))) (q (q (q (w 0x107438b878f07c2 0x103c4df846d0726 0x1bce00f878d05de 0x2abe27d84f91191) (w 0x1cc42c086850f21 0x7c3c686f1110a 0xe4c177840f0f02 0x26fc23686f3075a)) (q (w 0x107438b878f125a 0xa2442c468585de 0x7c3c68547110a 0x16342bf87910f1e) (w 0x107438b86850f06 0x16343c1468585de 0x1bce4428aa10de3 0x1e0c2bf8a9f0f21))) (q (q (w 0x1c5c34286f314a2 0x1e343c782ef083a 0x299c1774685803e 0x10742ae46f38d0a) (w 0x1bcc2bf87910a8e 0x1e343c786850b52 0x1e422aec2ef003e 0x2a2429046859502)) (q (w 0x216631d82d68de7 0x1576177841b0ab9 0x22f62d488bd1429 0x1b4a31dc63b05a9) (w 0x1af433b492d817e 0x28de51b842e94a3 0x1482533c02d0819 0x151c3704a89894a))))) (q (q (q (q (w 0x12940bd849a8dc3 0x2a8611485711116 0x1482353c5c50d4d 0xdfa559c321063a) (w 0x2ad617b84030036 0x136a476c0f511d9 0x1a5a1aac35706aa 0x1042dc4ab78b8a)) (q (w 0x128c190849a9573 0x2a26544848c9577 0x227e1928329113d 0x11b255ec0bb04e5) (w 0x13bc2cb4abf93d6 0x2b0e17a83fc9583 0x288a562c40f157d 0x1462563c2e90982))) (q (q (w 0x8f41384ac9873a 0x9e42a285789597 0x9d41248240959b 0x3bc0cc8acf84ee) (w 0x2b4e26482ee95a3 0x104620c841105dd 0x298a20cc4c50931 0x1482262c499063e)) (q (w 0x2ae447f4ad58a06 0x1584147857891ff 0x16fc2fc81c69573 0x2b5e11d82768bf3) (w 0x157256cc1e70435 0x2b0a56dc2eb05da 0x27ac56a4ac38786 0x43c223863e95ab)))) (q (q (q (w 0x2b761c98524888f 0x123256fc325158d 0xc1424c4ae190be 0xe2418f8a4e95c7) (w 0x132c25f819c95cb 0x14d4122855a95cf 0x14c1c64ae98a5e 0x12bc0c1848e95d7)) (q (w 0x1904363855895db 0x26fe1ae89be95df 0x1482578c3490719 0xcfc1c44af386be) (w 0x29a61748a6895eb 0xc144668989071d 0x2bde02c81469313 0xd7c3b14af98722))) (q (q (w 0x2bce5798a228ec7 0x9ca3b1c7631389 0xc845114afb81ca 0xba42c28583140e) (w 0x1d8c5274afd8756 0x2c06308822e95ff 0x2c0e20683870885 0x52a582c3190919)) (q (w 0xf7a583c443070e 0x2d401f4b0987d6 0xca44324b0b817a 0x19bc3604b0d8932) (w 0x2c4647b86c2961f 0xc0420c4b138a5e 0x2c560d4819a8833 0xff258bc3c307fd))))))) (q (q (q (q (q (q (w 0x3a40a24b198786 0x10bc48f84049637 0x18ae31582a4963b 0x9c258fc31f140d) (w 0x227c5034b21843e 0x234244fc2e9063e 0x1e2a591c46d083e 0x1aca592c86f0b6e)) (q (w 0x1e2417a8ac308e2 0x129425f857d0f0e 0x141c3c0878d0a42 0x107c4e68415003e) (w 0x21bc36c877f0f06 0x1b62593cb250d0a 0x2ca61d8886f139a 0x2c9a595c65b0d41))) (q (q (w 0x2932592cb251652 0x6cc2b985a303da 0x1e2c28385250a42 0x23441d2846d0b6e) (w 0x2c94437841f139a 0x1a1643786d90d0a 0x1e4236cc4bf0931 0x1a1443785b10afe)) (q (w 0x29361d289cc8d0b 0x1592363c5c10d8d 0x2c962bc856587e2 0x235a356c5a70d59) (w 0x6cc2684b278b4e 0x154c5574b298652 0x5440a24b2d8aaa 0x2cc614487a4965f)))) (q (q (q (w 0x1a02599c39d0a2d 0x12d455748eb91d6 0x172c2e34b358966 0x260e4c188b08b97) (w 0x2cde22d845705dd 0x2c5601582031629 0x1d3a59cc2110415 0xf6a59dc0f101d6)) (q (w 0x67c10743db87d6 0xf0c4904b3d814e 0x25e410749219632 0x2b544e64b3f841a) (w 0x5440a34b418836 0xe3a5a2c1191687 0xfac05c4b47811e 0x2d261ad834e8173))) (q (q (w 0x1dce17a87731585 0x259e1e189671585 0x247e21b891f07f9 0x2d2e08f811b0e9d) (w 0x20d616c8835091d 0x28c05281b1004d 0x28e253885a804f 0x129c2b888550921)) (q (w 0x6b40cf40a58512 0x216e0f6852490ab 0x1a25a6c3671389 0x1a6099813503e6) (w 0x109209ac1110d05 0x7ce1f78adf1096 0x1fc3d0839d0df5 0xe4c3ce846d03e6))))) (q (q (q (q (w 0xdfc1bd879905ea 0xccc22f80eb01be 0x1b401488ab115e 0x26ca0f9c79f0ef2) (w 0x2a224c6c683131a 0x27543144a8990be 0x14c2341c1c10d06 0xeac1c449d58452)) (q (w 0x1aee35d852e969f 0x2d460b982111271 0x253a5a9c51f0415 0x18943014b559076) (w 0x290c361462583f6 0x9d410f82790a6a 0x52a5abc5a904ee 0x23e25acc0eb023a))) (q (q (w 0x185a47cc5a90b4a 0x185e2d485a504fa 0x2dc0b34b5b8452 0x67c0b981dc96bb) (w 0x2cf402b8b3f167a 0x2d265a4838e96bf 0x15c59f4b6193b2 0x9f44734b63841e)) (q (w 0x2d9618f831091cf 0x2da61ea8b67881a 0x9d22e5c5cb1161 0x58c1074b6b832a) (w 0x16c59e4b6d82ca 0x2dbe1c7838d060a 0x66a57cc08515f1 0x66e24c84a3035a)))) (q (q (q (w 0x22544e2835f0719 0x8a409b8160912b 0x7040df801b015a 0x7f4131825f0926) (w 0x210c471883303f2 0x16a42d282d70c62 0x169445a40ad830e 0x9f405641378b52)) (q (w 0x22d60458944815b 0x214a4a2c1c112e9 0x25ec150485381b6 0x5124bdc1fb12eb) (w 0xca42504b7181d6 0x2dd618284a296e7 0x5d40d5824104e5 0x10325bbcacf033a))) (q (q (w 0x11245204b799612 0x2582520c5a5026a 0x14ba5bdc1890302 0x12942474b7d88e2) (w 0x2e06114825e96ff 0x218a41cc83903f1 0xd041c64b838382 0xb842408960970b)) (q (w 0x2e260c387b2970f 0x97a5c5c3290a41 0x26125c6c63111c6 0x16a44bd4b8f836e) (w 0x10340168b6492f7 0x2dfe5bf857896cb 0x2e465bb802b159d 0x128a0ffc97503fd)))))) (q (q (q (q (q (w 0x20624bac02b005a 0x2e4e3db878b12da 0x2e5607780e9114d 0x3de005801101ed) (w 0x2c825cbcb950295 0x173c0fc82a102f6 0x3bc5ae4b218c16 0x3fa5ccc27504e2)) (q (w 0x11fc2514b9b818e 0xc0e18189a8973b 0xeac5118321071d 0x2e7e25f849a9353) (w 0xc4a5d0c17b03f1 0x88415043ab8756 0x214c50842c98592 0x38c3af4ba382a6))) (q (q (w 0x1b40a44ba581be 0xb54318884303fa 0x16944298721174a 0x2e8e5d1845d0b52) (w 0x51c0a480b513b9 0x2e9e4fa83850612 0x25825d4c4e3069d 0x1a040dc81bf04f6)) (q (w 0x162c2be8a091002 0x2eae3e1875d0fea 0x2eb60e085871411 0x2a45d587f908fe) (w 0x1b404588db03f6 0x23542d48ba90722 0x1adc41d860b13ea 0x128425184a50a32)))) (q (q (q (w 0x5f40c285a5174e 0x285c22e83a50726 0x61c50689f5075a 0x26625d3cba302f6) (w 0x266613e87210846 0xf450b81b10a49 0x2cc3fc8105131a 0x16940a28583020e)) (q (w 0x11b44688801088a 0x1ae43fe89031412 0x240c2118a090ffe 0x21ec0408999174a) (w 0x61c50688b513ba 0x234440089f51746 0x11b41f782ef06ce 0x257a01ec45d174e))) (q (q (w 0x25ec30f81bf0bba 0x160c3fe822904c2 0x1fd42d488dd0ff2 0x1ada059c7c30eba) (w 0x126c25285151486 0x161c3fc847f09de 0x285c0598a090b16 0x284421280db14f6)) (q (w 0x116c1b3873d007a 0x2344177880106a6 0x5ec4cc85a90b4a 0x21ec040870500da) (w 0x61c50688b513ba 0x111422e89f51746 0xf65d3846d07de 0x5ec01e830116e5))))) (q (q (q (q (w 0x27d45d18187141a 0x13d431e8338807b 0x1374270866300de 0x10044b183cd10f2) (w 0x11e4178846f0ff2 0x12943fe84a10936 0x15c454e85550aa6 0x11743e187f50ade)) (q (w 0x20f431886990cce 0x16a42d282d70c6a 0xfa401d8aae8103 0x12fc07d80fd142e) (w 0x1fd42a282450af2 0xe8a059c7c30eba 0x26455785ed0cbe 0x257c095803b00de))) (q (q (w 0x113422580fb01fa 0x1f0c3ae87f511aa 0x161c3fe410588ba 0x884111812b9412) (w 0x2cc08285988673 0x285a059c45d0b4a 0x15e425284bf0a2a 0xce405985970a8a)) (q (w 0x117446a80810ffe 0x18cc36f80db0c2e 0x17544a086350bb6 0x169413e82d70c6e) (w 0x15f423f40818b52 0x4162bd87fc8167 0x1ff411485811411 0xe8e30b845d0af6)))) (q (q (q (w 0xf360a98a1101b6 0x89c095c22b0255 0x185c1e688010102 0x1cf43828a1101b6) (w 0xf40a8815502a6 0x61c0c2817d141a 0xf622e8ba302f6 0x2ec0a5806d1231)) (q (w 0x16a42d280e904e6 0x54415781248103 0xbc4db814904e6 0x5ec040875f0116) (w 0x27d401e879b1732 0x22c0a3403d88ba 0x2c8a040c75f024a 0x3a44ee422b949a))) (q (q (w 0x151c40043cd81de 0x160c2be844b8ffa 0x28240368136889b 0x2ec13b817b121a) (w 0x117446a88db028a 0x27d41e681490116 0x7042c187f8826f 0x28244ca88790ffa)) (q (w 0x1b40458107121a 0x16a42d28149028a 0x8a450445ed93ea 0x187e2c1858b0ffa) (w 0x1fd40e0812b12c5 0x161c5ce412b8f86 0x260c3af8a090612 0x1b40a38107016a))))))))) (q (q (q (q (q (q (q (q (w 0x187c3fc812b03f6 0x283431888430672 0x6140be82d70c2e 0x2844429817b030e) (w 0x16942f680d1174a 0x9e422e89f50b52 0x4ae09b88e1007a 0x185a09bca4d08d9)) (q (w 0x284422e80db0c3e 0xfdc4af433982a6 0x1e6c5048b57037e 0x200409f83390b16) (w 0x11fc19f857d071a 0x1f0c3ae87f50a56 0x54c50881510e7a 0xd4c23586350bb6))) (q (q (w 0x126c23781fb139a 0x18c442181fd02f6 0x1c1413c85a505ae 0x4ac2d4845d02aa) (w 0xce601e857713ea 0x1ff423c8bad0ff1 0x7ec2bb849b0672 0x18c442181fd02f6)) (q (w 0xf413c85a505ae 0x282219cc5a908ba 0x7041e682770476 0x29a40c387f90f36) (w 0x7ec0bd8339141a 0x18c442189f503fa 0xf413c85a505ae 0x2734095846b0b52)))) (q (q (q (w 0xcfc3fc433988ba 0x5ec0fc81c1071a 0x2ec08d82771412 0x34406d879b0296) (w 0xce4036806f12be 0x1f0c3ae87f513ea 0x54c50881510e7a 0x18d42ed86311086)) (q (w 0x16940aa870505ae 0x11ac2d4803d04f2 0x11744e683530256 0x14bc122822e8673) (w 0x161c3fe84710a6a 0x184c0a58125053e 0xfdc06d80d50b82 0x1d743fa895f01a2))) (q (q (w 0x1d7c00c873d0f86 0x70c0fd43f788ba 0x29a43fc83f700de 0x1d7c04588b5141a) (w 0x11ac4e683530672 0x54c508815113ea 0x176c31886eb1086 0x55438282d70c6a)) (q (w 0xf413c85a508ba 0x149a19cc12b0b52 0x23121fbc3ad0de6 0x1ff423f85470afa) (w 0x9dc18489dd047e 0xf343ff849b0942 0x28222f6c29913ea 0x16e408d85bf0372))))) (q (q (q (q (w 0x1bc03982430296 0x7e414e80a900da 0x5ec0d589dd03fa 0x28342f684b50332) (w 0x12941fb8a170146 0xa641e685710ade 0x210c41e83390ffe 0x1c1416b86310c6a)) (q (w 0x9e4095815502a6 0x27d42d485a5007a 0x11743e1875d0fea 0x11343fc403d83ee) (w 0x16a408382a50382 0x16e427e85be8257 0xdc06380c50a2e 0x257c07e80fb073e))) (q (q (w 0x4ac50443398b4a 0xce4068814b121a 0x1fd43ff84b50ade 0x10400587c30eba) (w 0x54439e803d010a 0x18c442b81531422 0x250431a85db107a 0x169413c82d70c6e)) (q (w 0x16a422e81550e0a 0x2e6c0b5412b93ea 0x4c25d81df0636 0x170414782930d2e) (w 0x35406c879b0b86 0x1d743fa833901b6 0x9e4020845d0f86 0xe7c04e431b8ad2)))) (q (q (q (w 0x3642e1864900c6 0x3fc07e80c9018a 0x1fd418d81a7096e 0x10422e87c30eba) (w 0xf4244812b04f2 0x54c50881510e7a 0x17544a086350bb6 0x169413c82d70c6e)) (q (w 0x16a422e81550e0a 0x2c1a485ba80c7 0x18427981e4813b 0xc4c1c5412b8376) (w 0x2c4e6841f0682 0xc6e23589f5010a 0x18c50684a70ffe 0xfdc50b845d007a))) (q (q (w 0x18e4fa81f702aa 0x1fe21a4c3fb12bd 0x1224246809d08e2 0x1ffa1c5c9f5010a) (w 0xe341a089cd0ae2 0xe4c4fa80850b4a 0x285c031839f8a32 0x27d401e81f707ee)) (q (w 0x18dc4a08635107a 0x5542d2827905ae 0x412031c5a908ba 0x13bc1a488c50716) (w 0x1fd4082c51509e2 0x1cf402087c30eba 0x20cc0a98a1102a2 0x250431a85db0c62)))))) (q (q (q (q (q (w 0x169413c82d70c6e 0x12942d481550e0a 0x27422e87f900c6 0x12244fa803d010a) (w 0xe3c1908a8a8693 0xd2450b83ad0b76 0xf4042800b0912 0x15c21a4c06313ea)) (q (w 0xe7c50b438b8b4a 0xe2c3ff839f897e 0x18c2528349141a 0x18d431b883d1282) (w 0x16a42d2827905ae 0xe7a031c45d007a 0x4121a4c4a50b4a 0x1f0c3ae87f50b4a))) (q (q (w 0x2a1a082c04108ba 0x41450b83ad0992 0xd24506809d0ff2 0x176c4a0838b0ffe) (w 0x18d431b8833107a 0x16a42d282d70c62 0x27d401e80850016 0x54c50881510e7a)) (q (w 0x129422e81550e0a 0xd261908312820b 0x16a42d283930c75 0xfde1a089cc873f) (w 0x285c1cf83fb871a 0xa243ff831b097e 0xf404284a5020a 0x11740a98a1113ea)))) (q (q (q (w 0x21423583fa820b 0x12e218dc9f5007a 0xce417280c5006e 0xa2c4af80fb01fa) (w 0x1fd424489a51316 0x10422e87c30eba 0x6ec5c3428b810a 0xdc4d684df09b6)) (q (w 0x3ec07e80c7018a 0x16ec4d2832d1316 0x129c25787f9142e 0x1d741458a0d013a) (w 0xf404280410016 0x4140a8873d13ea 0x25042ed86310d32 0x18d441e838b0c6e))) (q (q (w 0x55438285a505ae 0xc6c3ff82890b52 0xde0a98a1108ba 0x168c139824b0481) (w 0x23143cd890d0af6 0x2cb406880db1316 0x12cc4a4833909da 0xeb42348a17096a)) (q (w 0xe2c2b78545006e 0x18dc41e85db1282 0x1ffc14482d70c6a 0x1c1450880630636) (w 0x5440aa81530e7a 0x1d743fa85a90b4a 0x44005845d0f86 0x27d401e80850082))))) (q (q (q (q (w 0x177431c894e806f 0x1f0c3ae87f50672 0x21401b8aad0082 0x18e22e89f5007a) (w 0x18c07dcb550d6d 0x21452683fa80c7 0x1ffa145c9f5020b 0x1174031828b0512)) (q (w 0xc7c4354063807a 0xe3c236838d07de 0x176c07e428b875a 0x169445882850c6a) (w 0x51c4868a09155a 0x285c03180390016 0xf404280370516 0x275a031c9f508ba))) (q (q (w 0x18c38283af004e 0x3e40a38059009a 0x27d401e808508ba 0xc7c1894027806e) (w 0x27d40428af680c7 0xb961d28a2e8517 0xa2c1c6831b93ea 0x21422e80270e42)) (q (w 0x9e01b89f5007a 0x1cf4145c117028d 0xf40428037004e 0xc4a013c45d13ea) (w 0x2be402b80f7125e 0xde0a381490016 0xa0450689590549 0x4dc59487ff093a)))) (q (q (q (w 0x139c504808108ae 0x27645b081b703a6 0xbc018820f041a 0xdc1e6875f11c2) (w 0x41c2d4831b1422 0x283c0a48147016a 0x274c46a802711a6 0xeb450b83a908ba)) (q (w 0xc43af403793ea 0x2d401b838f134a 0x11744698149028e 0xde4fa802711aa) (w 0xc4c50b8a7b0849 0xba4176835f09de 0x13a43fc834f09be 0x98c0bd820f036e))) (q (q (w 0x289c31888e30d32 0x3441c6832d0b52 0xc41e688e104fa 0x234c4fa8a0f071e) (w 0x54c50888d5004e 0x284201ec03708ba 0x231401b81530746 0x3441e688e1007a)) (q (w 0x5ec3118630807b 0x16a42d2885305a6 0x11c43fe408184fa 0x18c434c84e10b0e) (w 0x6dc0e987f905ae 0x22d40198a0d041e 0x9f40408a09121a 0x54c50885a90b4a))))))) (q (q (q (q (q (q (w 0xe34196838f006e 0xf40a5810713ea 0x283c46a845d11a6 0xaac13b4081804e) (w 0xcc19cc20f0637 0xe2e0a5838f121a 0x1e6c1c589ab1411 0x234c01e89f50102)) (q (w 0x9c50788d508ba 0x83c0ca8062873f 0x215c15281b70747 0x494006839f0c62) (w 0x2043cd838b1412 0x16a401e814b020e 0x283c1c7803702a2 0x117401388d313ea))) (q (q (w 0xc7c354403d91aa 0x1640a580f70103 0x234c1c6838f007a 0x27d40138a0f11aa) (w 0x9e01b815308ba 0xb5c01ec83f1325 0xe2e2d485a50512 0x9e01b846b004d)) (q (w 0xde02f806112c1 0xe7e08580c50259 0x20921fdc4710a61 0x17f2226c5b10b6e) (w 0x190a22bc1c70b82 0x1d4a234c013001e 0x52225bc013001e 0xdea25cc0e30112)))) (q (q (q (w 0x58c10444df8dea 0x139e009800f02ca 0x82c10480511531 0x177619987b489fb) (w 0x139a2f6c015096d 0xfb41ef44e7802a 0x2a144d943ed8872 0x23c0ce44398892)) (q (w 0x2aec18745fd8056 0x6bc0d58208861f 0x19541e18a7e8c27 0x188e05d82768c3f) (w 0x18f610781cd167d 0x52a32fc50916a1 0x22bc0a346f38112 0x39407180df0202))) (q (q (w 0x38e16282c71496 0x4060d781ab040d 0x1e4c5a581530971 0x38c16282c3108a) (w 0x20fe0c9820e8deb 0x394429c1530291 0x141449c486b8dea 0x129c1ce868a90f7)) (q (w 0x1eb417a887b0f6e 0x65410187b316ca 0x1eec2d3827702f6 0x1eda345c2c30f56) (w 0x112425387bd0cbe 0x19d42e484330922 0xbd41bf86550cae 0x6543d98b650f5a))))) (q (q (q (q (w 0x39408385a902f6 0xa543dd80e300da 0xb0c04787ab0dea 0x1a2c3da833304ee) (w 0x1bf43d587350f5e 0x45405d811d017a 0x1fc14882950236 0x21ac37a80e5011e)) (q (w 0x20c0b782c301c6 0x2aaa32fc86b0112 0x1cc43c782791536 0x23b45b2468b8f1a) (w 0xac4f8868a90d7 0x1bd414a80e50b4e 0x47c3a68a6f0f06 0x38c44281190236))) (q (q (w 0x394429865f058e 0x22448542958dea 0x39404488528cbf 0x47c48582c7151e) (w 0xb0c14a8015096e 0x394148828d01c6 0x22410640e38dea 0xa461028276851b)) (q (w 0xa7214ac3d30249 0x103c44a468b882a 0x1eec05287b71376 0x1c6c3d98015051e) (w 0x5ec07185a70586 0x65418882f10356 0x103418f80bb04ee 0x1a2a052c0f3017a)))) (q (q (q (w 0x6ac07180a502ee 0x3cc48580bb04ee 0x65404840a5910a 0xfc2fe431196ca) (w 0x2d940ca88848deb 0x9dc0d580a50dea 0x3cc48580bb017a 0x1ef41998a60814b)) (q (w 0x13b451a857b0f6a 0x11ac23389c706da 0x1ebc3d583eb07be 0x2d9c1dd82c30e6a) (w 0x16400885a90b4e 0x524090804d022e 0x65407980a500a2 0x11ac4d2487b910a))) (q (q (w 0x294028814910f6 0x83c442487b81e6 0x294028805710f6 0x6ac071868a814b) (w 0x2d9405f827710f7 0x3cc041890b011e 0x133a44ac0a51112 0x27ac29348db8652)) (q (w 0x144c01c80369293 0x175c48e80990136 0x129c28c86b70d56 0x236c4a487b7073a) (w 0x2254121828f0f76 0x2a403685a90b4e 0x1c6c3a887b10f52 0x1fc37e87ab01c6)))))) (q (q (q (q (q (w 0x6ac1e887b30e6a 0x2d9405f82770406 0x3cc041890b011e 0x1ef204cc0a51112) (w 0x12942a3849b0166 0x195c41e85710ade 0x16a42d3839d06fa 0x1eec3dc86fd0f56)) (q (w 0x6bc0da89488137 0x1eda059c40f053a 0xbc420a80b30136 0x92411f80bf081a) (w 0x38c13c819504ee 0x1fc04780f300da 0x54404c409b9112 0x20c48581450136))) (q (q (w 0xb0c07980a51112 0x92413b4099910a 0x38c442829d0326 0x6ac14688848137) (w 0x3cc04d40a5835e 0x12da04dc099014a 0x64c044863d0586 0x29404d828f110a)) (q (w 0x26604c800b001a 0xdda04dc0d712bd 0x26443f40a58666 0x51c07889168133) (w 0xa3604c80b38292 0x5a1e8c11b16e1 0x5e044807f0106 0x5c0a480f30519)))) (q (q (q (w 0xaca146c09907a2 0x40414b8249049e 0x4ec48a81d1096f 0x26407180f101e6) (w 0x26f2146c017051a 0x161c10785d79612 0xac444ac14b0246 0xa340a5811f122a)) (q (w 0xce246dc099002e 0x236c19cc90b0326 0x5c146814b023e 0x93c34540178132) (w 0x9dc0d582050566 0xb1437d428d8476 0x52c03f828d11b7 0x38c00b811b01d6))) (q (q (w 0x3c437940178132 0x38c15689b8922b 0x74448a816501d6 0x38c14c49598132) (w 0xb143cf4961882a 0x263653b867892f7 0x25824ccc4150531 0x3ac0a5820504ee)) (q (w 0x24540b28959017e 0x242a4acc09903a2 0x242c48b496181e6 0x64c13b49178236) (w 0x26415889589357 0xb14457495982a2 0x2cc4d6c1f70112 0x197c0a440b387a2))))) (q (q (q (q (w 0xf44059865f81e6 0x256604c81d112b2 0x3cc32f811f0289 0x2ce04c83d10166) (w 0x47c0418889096d 0x4ec44a8916896f 0xa5c124824f0566 0x2cc25b89ad0202)) (q (w 0x2ce071809912b2 0x3cc4858089107d 0x2644ac84b70166 0xb143cd40b381c6) (w 0x341888ad68cbf 0x12dc00b80931332 0x46c0a5808f12b2 0x38c05980eb0132))) (q (q (w 0x184c1468296802f 0x5c05f82b3049e 0x2cc08d80eb0296 0x5e04c80e312b2) (w 0x242049c57715c5 0x242a049c09302aa 0xacc08f811b0bae 0x16342c3887b049e)) (q (w 0x211413380f30132 0x1f448540b3802e 0x126a03cc0f300f2 0x2c245b2868b036a) (w 0x2c24435407d810a 0x11fc03e890b0116 0x9244f8858b0b1a 0x3cc0598ad704ee)))) (q (q (q (w 0x5c422809901c6 0x1f4157888880fb 0x211407982770132 0x242a03ec0b3002e) (w 0x9da059c053005a 0x47c155890b137a 0x3cc20680b31112 0x1bd40a783108167)) (q (w 0x2b5c4dc814b0356 0x4408d83d10476 0x2ce07980b3001a 0x76c0bb80930539) (w 0x52c0d5858b08fe 0x8ec56b83d70da6 0x34008811b07a2 0x211403e80b301e6))) (q (q (w 0x24e0718099002e 0xac059c2ad04ed 0x3cc0a580531216 0x26400b884500fa) (w 0x26403e82b10126 0x16a42b3837e802f 0x24e4d787de80fb 0x26638885470e19)) (q (w 0x1e720a7c58716f1 0x263421941db88e2 0xac4107428d8b52 0x21144d68146852f) (w 0x12de162879c8563 0xa5a2b3c2c50e65 0x21145a58149005e 0xac442289ad058a)))))))) (q (q (q (q (q (q (q (w 0x1b4e16287a68563 0x1bd6158811b028d 0x1e8c199861f03e5 0x7ce16287990f36) (w 0x244c1e881f70b52 0x16342c888450dea 0x5142c5858712f6 0x11b230fc2b10236)) (q (w 0x1114099806906ca 0x440a280b10c3e 0x1bd403f82b10236 0x16043694069908a) (w 0x11240f9406980d2 0x161c0a2897b0cbe 0x1604369858b0b1a 0x7dc2d480690ace))) (q (q (w 0x244c15883d10236 0xb42034c8450dea 0xedc17740b1971a 0xbc10641338766) (w 0x160c23e41f38052 0xca453642b189d6 0xede2b283658af2 0x184c106805303b9)) (q (w 0x187e0d781ab02e6 0xdda37ac4a70a29 0x1962435c3fd11de 0x10ca32cc45f0666) (w 0x1a3c246487b8666 0x1aee35d848c912b 0x15dc0da832909a1 0x7ec02282a49227)))) (q (q (q (w 0x245e0e0884310ae 0x7f24acc1c109b9 0x182c33e497b8c12 0xd141c6498d83f2) (w 0xafc0bb82c09333 0xb061e18b1c857f 0x188e07486231635 0x13324d6c0bf0481)) (q (w 0x58a4d7c32716a6 0x9c24dbc11d0242 0xd0c221424d849a 0x1b2c24749b988a2) (w 0x14e02982088d97 0x9d413880b70481 0x275e0438b6e816f 0x28ba029c0530419))) (q (q (w 0x24a42474a3585d2 0x2c5c58785349497 0x46c4854a4d8786 0x3cc444811f14c3) (w 0xd244d7838e94db 0x26a617489a8935f 0x29be174834f1061 0x24ea53bc4cb06c5)) (q (w 0x20c49a493b81d2 0x47c08d8162926b 0x1e62542c14b14ff 0x104c34d4a87858a) (w 0x11844f68799151f 0xfd40134a9986de 0x2e620480b8804f 0x2e521f6c0bd07d9))))) (q (q (q (q (w 0x16c44584aab81e6 0x171e2d785c6955b 0x18b23b7c0150edd 0x16bc4d9462d8b5a) (w 0x2b8e22e8b169367 0x26aa57bc1cd1671 0x117c36d4af981ea 0x2b0e22f8ac28db7)) (q (w 0x2e5a192c325113d 0x16cc37a489f9112 0x2a6e2d68a9a961f 0x2bba568c00d15a1) (w 0xb0c4c14aef890e 0x275e00589d69307 0x115a2e5c5b70b95 0x169c14d445782ba))) (q (q (w 0x29de0b98a768537 0x2ad2519c45f1465 0xba437b4ab588c2 0x25f62d6897c8def) (w 0x255a45ec5af1179 0x121455749578b62 0x259e22f8966890b 0x2c7248fc45d123d)) (q (w 0x120c59a4aaf88ba 0x21e61638878962f 0x2dea473c2c511cd 0x120c498415b82b6) (w 0x10e62db84389263 0x1a2a435c46110d5 0xb1c051468b8206 0xc460158310963b)))) (q (q (q (w 0x2c82546c5b51519 0x117458c42cb8596 0x53e2c6814e9633 0x230a4c1c5b11305) (w 0x117c42348c38b62 0x248622e8920908f 0x2d823b9c4610ee5 0x16c44384b21811e)) (q (w 0xb0622e82c090e3 0x2c72551c4611545 0x29c4d74b1d8b6e 0x299e0148a66935f) (w 0x2cf2594c193159d 0x1b44c54b2d860a 0x2cd631687a49317 0x123a5a8c13d0415))) (q (q (w 0x2c0a14b5388e2 0xcc24a88548287 0x14c0f581dc90ab 0xba428641eb8412) (w 0x28860748a208a1b 0x2d56036817b0419 0x1dca5abc68902c1 0xeac4ec4b618666)) (q (w 0x2fc5b343ab9382 0x2dbe00b82731216 0x2dc6120800d0339 0x2dce3f182f5102d) (w 0x2de60ca818d1271 0x26ca267c50d099d 0x45458d450d8dbe 0xd960ca836496f7)))))) (q (q (q (q (q (w 0x2e1e074823f04ed 0x29be5908a6f0625 0x11fa27ec05709f9 0x2aec2684b8d89ca) (w 0x111455344d18936 0x2e5e5108014972b 0x2e6e40b84a71055 0x2e8e0748abd1635)) (q (w 0x12ea5d2c0e50289 0x11fc24c44bb956e 0xc0e0458302956f 0x2e9e5cc819302c5) (w 0x2ea607480ef16d9 0x221a5d5c2570af1 0x2344b8488780fe 0x2eb65ae827092e3))) (q (q (w 0x9ba5d7c01516d9 0x193a137c19301de 0x2ec60078013002a 0x2af2187c30f0945) (w 0x2ea447d8abd81d2 0x8725d9c08f174e 0x151c3f94bb594be 0x147c4e04bb78fde)) (q (w 0x13825dcc49b061e 0xdac5114bbb8666 0x5c139436b8a42 0x2efe2a28542977b) (w 0xe3a5e0c1cd0411 0x14ba23ac20d08ea 0x129c5644bc38786 0x11c43658596978b)))) (q (q (q (w 0x5a2365c5a709de 0x2f1e0078013002a 0x58a5e4c2330edd 0xe743ef4bcb802a) (w 0x151c4104bcd8e1a 0x11243ff4bcf904a 0x151c3d24bd18e8e 0x31c01b4bd38f46)) (q (w 0xde097812d018a 0x3164d9896f0b8d 0x9ca063c03104e9 0xbe11e8acb005e) (w 0x128c4b7c58b08fd 0xac01482749597 0x27ac285852497ab 0x9ca5ebc9cd0836))) (q (q (w 0x2d611d82b3016a 0x1b2e2a384a70d95 0x9ca267c4cf06c5 0x6541384bd981da) (w 0x1b862d686e097b7 0x2ee25eec0f316d5 0x24bc1068b3f00b6 0x2b440ca830f011e)) (q (w 0x8a41304bb988fe 0xa3c1498bc697bf 0xac40db8624978f 0x1c6c08888dd0e4a) (w 0x214393871507a2 0x291c1c689c500da 0x270438b88cd0b52 0x26fc1b3845b0e26))))) (q (q (q (q (w 0x27bc5088413138e 0x119423384450e42 0x23341ae89c68c4b 0x10ec1c448dd86c2) (w 0x11445f0c2ef0602 0xd8446e8a11089e 0x1c9c277872486c3 0x166c27685210562)) (q (w 0xb540db86330dbe 0x1c5c190806d10f2 0x10ec4e08389071a 0xd842d485a5088a) (w 0x1cb4228844f05de 0x1054508432188a6 0x189619086250642 0x1894396841311a1))) (q (q (w 0x18ea190c3211422 0x1cac25385a90b4a 0x232c3938a11082a 0x1c8c1908393075a) (w 0x271c38f432186c2 0x1c744f7846108a2 0x23c23a43218642 0x4c007867e86c3)) (q (w 0x3c0b24475802a 0x3c3ab4625802a 0x1a12465c0150026 0x2d843d648839106) (w 0x1ed43dc87b30f5e 0xb0c166879291bb 0x168c232852096c3 0x97c4a2861c97c7)))) (q (q (q (w 0x187616681870452 0x1f7a4a2c2290f69 0x61c3484be580ee 0x1e4c0e0879e8d23) (w 0x2e061618b8097cf 0x2c01581dd0415 0x3c317419f833e 0x11a25f4c013002a)) (q (w 0x18241bd4469802a 0x6044b1460983f6 0x61c40a41898312 0xb0c3744beb8f4a) (w 0x1ac63588b0e8dd3 0x1b221f8c3f1111d 0x91411885590c2a 0xfec2a7816a8463))) (q (q (w 0x128c2e087e90306 0x840558049037a 0x2f7c4ca82a102f6 0x1d643f782291702) (w 0x213c23087c10fce 0x18c447188570dd6 0xc52010c5b105a6 0x52c5018089061e)) (q (w 0x5ec06881070382 0x2e045ef82a30542 0x18c44718857109e 0xb0c1b782d30042) (w 0x1c7a010c2290b62 0x9f447980498846 0x96c3f780210307 0xbd4199880e8043))))))) (q (q (q (q (q (q (w 0x203a18ac37d06f6 0x7f4440879f030e 0x1a042d888ba8c2b 0x23ae2d888ea9177) (w 0x2fb62db85b51045 0x105c39d845b145d 0x2fc649d8ba697df 0xbd41be4bf3926a)) (q (w 0x273e0bb89ce97eb 0x2ab2315c62b0865 0x5125fbc6e71076 0x23c0a44bf99556) (w 0x14ac05b4bfb81ca 0x1fbc5db89d497fb 0x2ffe03f814693ab 0x2bea600c3470719))) (q (q (w 0xa4444f4afb81c6 0x300e25f85788523 0x301610982110eb5 0x2ace4e28ab3071d) (w 0x1fba4a8c4a512a1 0x2d0c5054c07953a 0x41c47d4c09820e 0x2f7c15180d11817)) (q (w 0x8a416188e310ae 0x303e083814a981b 0x213a024c27d0091 0x1562608c08f13ea) (w 0xfa41d684ed151a 0x1b243f685990b36 0x170c50a8449025a 0x1c7c0a880d70e76)))) (q (q (q (w 0x98c06888530292 0x884113820f02f6 0x261415181b7038a 0x1f0442789f51812) (w 0x215c47187e50eb2 0x18cc36f85e50c62 0x304416185b105a6 0x1e6416182d30c62)) (q (w 0x14ac3cc81830b62 0x1eb42c187eb0b0a 0x1fac23f80208ab3 0x1f4c47589f50b12) (w 0xb0c1698631181a 0x1e640c187ef0b62 0x1bda010c7ad0ab2 0x15ec3f94183874a))) (q (q (w 0x21343d645598042 0x1eb44588631130b 0x304616185aa981b 0x304e2da84230fe1) (w 0x1fba2adc3e50ab5 0x1e643d682290ab2 0x239647282ce982b 0x1eb260bc4c91291)) (q (w 0x15fc3f288d91822 0x23dc01087f3029a 0x1fba608c7ad0586 0x306e1148c198af6) (w 0x5140a380df1151 0xa8c0838b2e9153 0xb0c13080d10586 0x238c42b87990f5a))))) (q (q (q (q (w 0x1c7c13e82d30c62 0x1eb41618c151822 0x106c55f4c118f32 0x16dc3f887ed02a2) (w 0x30766088c158b6a 0x30644c7c2c3131d 0x1e6425c88a9020e 0x215c0a980210fe6)) (q (w 0x304c3d688b10c62 0x263c2bf8a0a9153 0x1fcc2ac8c138fde 0xb3c31888570042) (w 0x1c7c161879904fa 0x15663d68c1d1152 0x22a642b857b1825 0x1ba2609c57f13e9))) (q (q (w 0x22a431846e98452 0x1e643d68c111162 0x1482454c0210fe6 0x11544f584c90b3e) (w 0x1fc43f6845591a2 0x1fcc45485b50b6e 0x1fca010c5590042 0x25ca2acc7ad10e2)) (q (w 0x584576487189da 0x16e42e085bf0d0e 0x98c0df81b90036 0x210c471883303f2) (w 0x18c41148221044e 0xb0c34080b10c02 0x170a454c1870b62 0x6140558689037e)))) (q (q (q (w 0x2f7c4c784730542 0x1fbc4ea82291702 0x160c16187590f82 0x18c447188570dd6) (w 0x1f9c3ac88a90d02 0x1fc447984d30f82 0x1e6401087810fe6 0x20e434048a98f5a)) (q (w 0xd9c17749738586 0x25ca49fc525127e 0x1fac0e087f3030e 0x13dc0bc895893ab) (w 0x16e42e085bf0d0e 0xa841648229044e 0x5f442b8699122e 0x1a044b98631030a))) (q (q (w 0x27540bcc1c10586 0x1f0447988a90fd6 0x1e043cc87590fce 0xb263d680210fe6) (w 0x124c258837505f9 0x1a1c3258161091e 0x16e42e085c30b7e 0x238c41982630036)) (q (w 0x6e41148221044e 0x2c43008631037e 0xb0c475868112e6 0x1f0402481870b62) (w 0x134c3f987590fce 0x88625f8b4082c3 0x8a417ec5830fdd 0x215c3cc82c30542)))))) (q (q (q (q (q (w 0x14c21bac6810c62 0x1a240b584730a9e 0x5f405585c30b82 0xb0c5c08bdf030a) (w 0x160c3f7898f0452 0x1bac1ba81bf0372 0x1a0431888e310ae 0x1e643ac87e70f82)) (q (w 0x1e640b0804909a6 0x1244b941618fe6 0x61c024817886eb 0x5843f581c106ea) (w 0x1d643f387c10592 0x1fcc01087810f32 0x29e429041618f5a 0x20f436e859709da))) (q (q (w 0xb0c150862710ae 0x2d5c5764179875a 0x89e11389e50b86 0x4dc164c45b1399) (w 0x12c6164846c86eb 0x582313c01b03f9 0x156c29a464b8af6 0x1b24239855b8a62)) (q (w 0x17be2df85c50bde 0x5ac239854b0a61 0x140429246818d0e 0x89c31382628d13) (w 0x6e442188e31066 0xb444318631037e 0xb0c3ac87e70f82 0xb0c5c181870b6a)))) (q (q (q (w 0x2c2113c1870b6a 0x8a411346278586 0x89e0c385b50c4e 0x218e0aa83b908d9) (w 0x1eb43cc8c1b02c1 0x170434082fc9153 0xa8405581bf0372 0x215c37582610546)) (q (w 0x1fac168863111c6 0xb0c3ac87e70f82 0x189c0be8185044e 0x70444e42278b6a) (w 0x16d416188a9044e 0x843c087f111e6 0x2952113c7ad0f32 0x24fa17ec9f502a2))) (q (q (w 0x10b41e543ef87de 0x11cc29885350aa2 0x170c2f786870cca 0x7040df81b90b82) (w 0x2f7c4c782a10156 0x238c42b86eb109e 0x18c40c3818502fa 0x8a416182d10162)) (q (w 0x1fa411087ea8163 0x2e0415081870382 0xb3c31888e310ae 0x1f0405885b70fda) (w 0x164416187590fce 0x1e6411487810ad2 0x1eb432587ef0092 0x89c0b080210f32))))) (q (q (w 0x1260db89828043 0x2c614782930eb5 0x1494293850b15a5 0x15e4438852882c3) (w 0x6160e0887882fb 0x2d720dcc1c10541 0x2dac138805303e6 0x11c429a41bf832a)) (w 0x14c0ee82088443 0x44f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,14429921343),(15,133604085973038),(16,117660227911766),(18,515043509127709532471063355532),(19,14630510679),(23,1094477526137757831),(27,386577386038278509654456906192164514570246),(30,11843354693005763928120),(31,1040449725517127830),(36,94016633266202),(41,96768768655499),(49,126458200121478),(52,102816552321087),(60,968374534997680271),(62,227808473316528056540720521230),(64,64685206127271860575264907),(73,9298248997517256466510),(76,9298248963432396005392),(77,3122240453370060352856836095339397995703648263),(78,8671005660219421343883),(81,4722911480553876734008),(82,100949253964441708053258310),(83,96218677321870),(86,2089323418942223355135155673251865),(88,9187442420744721891414),(89,842273747109200022),(90,6936818046012461760659),(91,8929061902373466046630),(92,14631461015),(98,563012083009683536),(99,896317493198766215),(102,66498742218954119836795020),(113,12416393279),(123,963870386017198219),(125,24763949112),(128,833262149740863630),(130,16711803019),(149,126034686140896751493816337),(153,14228791441),(154,11585037213481465929757),(155,136903963304096),(161,981886983818403975),(167,968382784086392978),(172,80273610948643),(173,2089335797133173826439968242941962),(176,9187564032779745624237),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(188,4888573260346555178290987321933866),(190,7707932216373539738358353635573885),(193,1035948325181448397),(194,576519580135317518),(196,2170472873464402218495466168180754),(197,10846928735012546469894),(205,8523413684433464967302),(206,1035923583082487942),(207,4746653355894328173782950527434919),(220,11585037197538547351599),(223,1040432681274704047),(227,10994520702001000833034),(236,837765199746654346),(237,8486321992267675230262),(238,1053944578930204810),(242,1878060421261639692),(245,8744810635517526139046),(249,96768768532615),(255,18740527145033272645697550),(272,13651108587333000773682),(275,8633913992795529773222),(277,139104932716704),(279,11289668611578937106450),(280,36272091640008663909163026),(288,1089973376486105234),(294,1103483076057931942),(311,828762948696924295),(325,87971467477131),(326,227808473205825071900833038350),(328,453139858034552657618440110166),(330,601703846640862854327546560650),(331,842269348727054478),(332,136351858475160),(333,4612231017760148676664),(344,1062978720112394410),(350,851282596235452572),(351,138551150198940),(352,34760011924705551143452694),(356,16711917725),(357,15975709130773181620266),(370,14027448473),(371,14794739153262386675778),(382,8892321555307155398751),(385,132505044328583),(391,8523413693231168536710),(392,4361238061868040971532107659731082),(394,6774904233074746505169469876854798),(397,6899906536318566621334),(400,121506236194840),(401,1121528813870252208),(402,1139543211507310793),(405,7674750854956036792460),(412,463044889506038158310771900554),(413,12175328513094859710474),(420,1049465171377447046),(426,1630361895557636173),(432,9150634513636217192623),(433,9298244509318241452204),(434,75264635363083714307678375),(437,9298244509318241714317),(441,2332742054721694262400277683683342),(442,136903090503837),(453,544997684231790617),(463,10478165015062468829203),(465,64684873977778947734225030),(469,72846267097939447437975686),(475,623997044361407791257462669479),(485,12470404365078758055954),(486,8043744287073070301279),(488,118210050654355),(493,119861130453138),(502,133055739748507),(503,132505983910064),(504,138555110105273),(507,136903090856075),(509,13651113095330943262770),(520,16711868620),(524,1121523315976560841),(540,4612194984015260221469),(547,136128400889713847613745612530154444308486),(549,9298249004114326233178),(550,16913399937),(554,139104932995293),(555,163425616307353245215308726278),(561,1837520880809984078),(564,1089970077414260850),(570,1053941280395296874),(571,129204361674891),(573,15705358563),(574,16242229475),(575,16242262243),(578,2535581007851665260734022372622370),(600,136903157612701),(603,126456051843135),(604,96218006102151),(605,2434149150677748454006948261855266),(606,13282196226605859799080),(610,1044962122311319758),(615,5111781311226231937892171847663784),(616,9150666051479267508390),(618,4650209049288385189583074884517069763633700946),(620,4722929494952654798910),(623,12802463769505168965646),(627,810744701695393960),(638,792729752087707787),(639,13429788193594314162220),(646,1878069771674411100),(649,100949106390483070995275783),(684,1135024766324555862),(685,921139219441970303187357696050),(686,918844286824349742),(689,136355885498548),(690,138554908754100),(691,100066027626524),(725,237503102304318),(732,14351864145614343323654),(733,8486466158039661658246),(734,14647012050793696149510),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,1657393389933256784),(740,3449191),(741,563012083009585211),(742,12654745688531666354198),(743,3547451),(744,1094492920239800467),(745,3350797),(746,3481873),(747,8929206034602898112647),(748,3252501),(749,3449113),(750,8633913946059842347066),(751,3547417),(753,3350811),(754,3416349),(755,3514653),(756,3547421),(757,14647165183078376472610),(758,837768498281513018),(760,96218006110347),(762,3285287),(763,3350823),(764,2028384577127457100133599765872650),(766,1035941725024346255),(767,3219763),(768,4722645736836022190094),(771,3481903),(772,232756908816962648371078971406),(773,3547439),(774,18943669405368483423012558906721632274),(775,14647165200672710262850),(777,101716571013289),(778,747786514375139104973186785294),(779,427872204525608982),(780,2974007),(781,11179006162634902126614),(782,34760565381055563587575855),(783,1053944579802652841),(784,3547447),(785,100616455323795),(786,810742502403670154),(789,232760536037143350028437635098),(790,1711436585998639196),(791,1035908187906162790),(797,576522881690370110),(798,6862977020473640075402),(799,2028448957264014187361744988487686),(800,14942313105852063088706),(801,1089951383434608754),(802,1080944184179867760),(803,702641815480746012),(804,15052993570294320398402),(807,1116972981198831736),(809,3023183),(812,38689574240771459292577806),(813,3514703),(815,119858981978175),(816,3187027),(819,3383639),(821,3449175),(823,3514711),(825,316950432973840416405763801162),(826,3416411),(829,3514715),(831,1053922586415644778),(833,3947882487389488365582),(834,95663820357678),(836,1139543212648169648),(837,968375636791197857),(839,2941263),(840,257522660594037598166517669910),(844,3383659),(845,14832853192),(847,264948790558054204299589271594),(851,13466573562360965169186),(852,64685206127272410331078795),(854,4612208498113818263615),(856,38690090848700109735575608),(857,1544791853705740358),(860,309521584070567438007828676663),(861,35063091988392191936053318),(862,3449203),(867,13761568335255637671942),(869,309521584070648513799190470694),(871,1715937986267193447),(872,1896085819988279352),(873,138550679928895),(876,1121528813870399686),(877,100949254004974105169363023),(879,3416445),(880,4612231017210527318078),(884,4722884448507799199770),(885,3383667),(886,228707009282110),(887,230906032537662),(888,102816014876718),(889,96217603424391),(890,13577380165530571079783),(891,8486488679886492393677),(906,684627416971264024),(919,11584965139944509423645),(934,783706608773414958),(935,819735405792378934),(937,837749804301860922),(939,927821796849270862),(941,963869287847886934),(943,981864992377716826),(945,623996742093032377856596467912),(947,623996742093032377856596476104),(949,16308879423),(951,98968060395688),(953,34760417753075173089165326),(955,1135006073687965820),(1046,196819561537603),(1047,14228791499),(1048,113813011112078),(1049,3383655),(1050,4722834913862317703206),(1051,7822356349788219818144),(1052,1445689568400850982),(1053,3547457),(1054,3449209),(1055,824254950485901447),(1056,3088753),(1057,3383599),(1058,12215238719),(1059,38689574245281106435366974),(1060,1693419988130340967),(1061,76171514199766513923891408),(1062,227057741840443),(1064,76473708761179823231574216),(1065,10268885134),(1066,128106460790951),(1067,3383611),(1068,4722875446807511941176),(1069,1085497266528559277),(1070,66528238616632),(1071,3481959),(1072,1914086473058533414),(1073,16175038609),(1074,9150666051479267770566),(1075,116562125701262),(1076,96216797241383),(1077,3210102807980673679430),(1078,27649900606),(1079,8590704702),(1081,1058448728514674830),(1082,11142297325370740170794),(1083,20335034430),(1084,70371898638350),(1085,104576031423286146071388186),(1086,101167352135703),(1087,12483739711),(1088,11142315339769518088206),(1089,102266259095598),(1090,12483674175),(1091,11745280145),(1092,118209782169742),(1093,1396182408629731366),(1094,36573511334576542389084185),(1095,1135043461982617785),(1096,132506722082992),(1097,4612231016111888195640),(1098,1508763056686776390),(1099,34760417784597621097512998),(1100,70375052918840),(1101,2629947),(1103,824243403734728790),(1104,20871364664),(1105,1044962122311065775),(1106,113811198836890),(1107,963850593868234838),(1109,819733752497750062),(1110,9297816617319285096494),(1111,6715272446999947296814),(1112,21475885115),(1113,3481935),(1114,127007553347719),(1115,21476352062),(1116,3449143),(1117,563009333223710776),(1118,4612194984015528943645),(1119,3383643),(1120,3416379),(1121,21475860527),(1122,1135026967227105375),(1123,1134987379708313724),(1124,2028448957264014187371642338213922),(1125,927840490828922958),(1126,1040449725382910154),(1127,139102113759385),(1128,16980353224),(1129,981863339888590894),(1130,119861129502799),(1131,4722929499351238279224),(1132,9335016359588489060443),(1133,100065222320144),(1134,4908922549543368172693782652207118),(1135,116562259992776),(1136,981902378725531702),(1137,3383607),(1138,279253966913945622),(1139,576490991423528982),(1140,3088727),(1142,1040449725516931207),(1143,2810191),(1144,1117010361103884343),(1146,1040432131183337622),(1147,29059186750),(1148,52230762151962),(1149,113811198787734),(1150,113811266068650),(1151,2819502548305685706285523610517510),(1152,27918336062),(1153,12550611091),(1154,28723642430),(1155,120409073827982),(1156,78624410157102),(1157,824241204979908742),(1158,102814740168794),(1159,96217603424395),(1160,102816082477195),(1161,16108036281),(1162,118209245298823),(1164,576494840318312462),(1165,9150283194377475915866),(1166,3383631),(1167,3357699279667662995482),(1168,4243165518152533065754),(1169,9298280537558256320614),(1170,136353804197974),(1171,1135022013384884302),(1172,2941271),(1173,1544791853705510950),(1174,1035943925054292115),(1175,1040432130981970062),(1176,2454431560583041301546289728946210),(1177,8929260079443331440723),(1178,102816149790859),(1179,932347939015483531),(1180,9150670557827942449320),(1181,102816686727315),(1182,842274297670213779),(1184,3481969),(1185,37783396492999086157127754),(1186,8633913959255793655859),(1187,1860020734924242970),(1188,132506722140336),(1189,427872754080202766),(1190,3800457151938784780302),(1191,21475614776),(1192,132502963200105),(1193,76171219020309195453202601),(1194,833263249520951440),(1195,563013731270246456),(1196,13355929156955920621615),(1197,113812742193233),(1198,2332742052302514354012721793777678),(1199,381132867843024945416319464148066944294922),(1200,968374534997622918),(1201,2170465435547780508135207559380998),(1202,13872528070710057934904),(1203,34760417753075173089165338),(1204,3416435),(1205,78621457113130),(1206,481937390890770446),(1207,16242204859),(1208,936862533691826311),(1210,127008760782983),(1211,69521315265629591570571398),(1212,1053944579265749130),(1213,1508739963184005134),(1214,4612231017210325745693),(1215,4722929499351238279230),(1216,136349642858551),(1217,68723436503066),(1218,15237974477467519008854),(1219,9150422825756194070571),(1220,70730683825120790760251596),(1221,10334953487),(1222,1562783158712483878),(1223,1414193508872806426),(1224,1441222257623416887),(1225,13872496541113814605880),(1226,4243179011357148635162),(1227,510087515479367775317572116506),(1228,1058466322915647630),(1229,28455206974),(1230,11476926603),(1231,3481963),(1232,32644945174231755805548570),(1233,103915594293390),(1234,114363102093451),(1235,3416427),(1236,9298244509316563935374),(1237,824256600088952967),(1238,1089987120784113843),(1239,576949579437753854169768378502),(1240,113809252540462),(1241,1711436585461702748),(1242,3023191),(1243,120407731691654),(1244,986403780873633931),(1245,968389382498779286),(1246,118211594215559),(1247,14832722120),(1248,114363102478511),(1249,1080963428250878096),(1250,9150670557827942711496),(1251,1761484),(1252,14765654173),(1253,18740416487086828525240342),(1254,2040012),(1255,136351858401432),(1256,175930450862136),(1257,14228791503),(1259,7933036814229268979851),(1260,113813011087535),(1261,132505044336838),(1262,8043744266731232739423),(1263,1035929630799093894),(1264,69519986937908557633470598),(1265,8486326530506415587462),(1266,16616688732438838669006218255830958086),(1267,1117012568180719711),(1268,8043708237934213775455),(1269,16174973137),(1270,981897980679020598),(1271,981897978665754648),(1272,1094477526070509718),(1273,136353804820632),(1274,119861130412127),(1275,136905573728361),(1276,7896134285344537362527),(1277,14765596832),(1278,139102919401632),(1279,1053959974374162527),(1280,963883579619401744),(1281,963883581632667694),(1282,1080981572138434655),(1283,8634058125577939419334),(1284,981902378993967162),(1285,8043744272225300602907),(1286,1035947775424774239),(1287,981902378188660782),(1288,981902376712265752),(1289,14020102025498287890461),(1290,114852565058373787126030365),(1291,1080983771698561119),(1292,10335953035),(1293,117661570228358),(1294,1058466322915647686),(1295,133056142303399),(1296,101167352160403),(1297,9298244509318241714380),(1298,2028466290842674116885172300431366),(1299,175930249560120),(1300,9298244509318241820880),(1301,13356005721448725102666),(1302,2028466291749516060052333485178886),(1303,1671321),(1304,124806851911818),(1305,32342381650910976496230442),(1306,1646745),(1307,287236849347507371761057022026),(1308,262466865186225991416331452422),(1309,1085494518957400233),(1310,1035925232752582790),(1311,113809789468811),(1312,309517654766505787482681237533),(1313,238052656529464),(1314,13577744960948678787176),(1315,114363102478471),(1316,132505044336775),(1317,1544791853705740326),(1318,34760233299147434435690518),(1319,8486466158589753508040),(1320,3039579),(1321,8486331036855090659496),(1323,13208413754460270772294),(1324,824256049930616982),(1325,950360688727310483),(1326,1044962122311065769),(1327,1121523315976364201),(1328,6899906527521399718022),(1329,8560329705974331457736),(1330,2596457948433337590067969590444111),(1331,118211594018951),(1332,8671005660219488985293),(1333,8671005660219757420744),(1334,968376736503939206),(1335,4746653365566915461932287771361414),(1336,66528238616601),(1337,118209178165311),(1338,14295892128),(1339,9298280541963685331113),(1341,1121528814205984976),(1342,1612380482799722594),(1343,102815545647238),(1344,8389378110),(1345,29059186744),(1346,842264949606695046),(1347,117659958689855),(1348,128457260727661745998151750),(1349,69521130771167260804972683),(1350,8892393607397393285176),(1351,14832853207),(1352,24361566270),(1353,4746653365566915466453483746058440),(1354,579425459663930110651060027592),(1355,824254399454986286),(1356,995395579582996534),(1357,4612231017210325696541),(1358,563016481592819768),(1359,563016481592819737),(1360,62480003920864785225875750683276673079),(1361,34760602292582301121044559),(1362,87970997739655),(1363,14765260881),(1364,100616052523143),(1365,100615448510550),(1366,21475860539),(1367,27808651550416138681237526),(1368,6899865976430840930350),(1369,74962293209726506692632718),(1370,12619077196526933065735),(1371,1089999768255258822),(1372,1139547610493149365),(1373,127008761258150),(1374,101167351947411),(1375,132505916833952),(1376,14020102025498824941675),(1377,12618090917005437362255),(1378,132505916858528),(1379,9298244509318174605513),(1380,13577380161131920351249),(1381,1089998116705755302),(1382,136904767873081),(1383,8929061901822569136274),(1384,1089998115900416135),(1386,1085496718383546573),(1387,842273746773524627),(1388,797232803033186448),(1389,117109666349102),(1390,132506990280785),(1391,1135039612953878729),(1392,1914087023150121030),(1393,1540294300586926102),(1394,1035945575999725770),(1395,9187564044322335940742),(1396,921139219441970303187357958226),(1397,936862535503929483),(1399,297140974714950986839901093940),(1400,1058460275534053515),(1401,9298244509318241714379),(1402,1058460275534569670),(1403,1085496714558021774),(1404,968374537145409671),(1405,100617260572735),(1406,1135040712935071945),(1407,5111781311226121239404537135620296),(1408,14757656497436332810258),(1409,544759813907237043329574289551),(1410,13208332681419164295238),(1411,66499000698578623949652118),(1412,133055538421906),(1413,1040449725315375251),(1414,1117024664487215302),(1415,1657391190910009447),(1416,24898437182),(1417,4722888963654916128830),(1418,100067437764751),(1419,2535600816102142132265419658395682),(1420,1540294300586926150),(1421,100616052621459),(1422,544997684231471151),(1423,8634058125577939419337),(1424,8634058125027579388042),(1425,139104932724896),(1426,9298280542513306992820),(1427,4612231017210392862776),(1428,73146875099735434166681735),(1429,2974031),(1430,532376786146502467953674535046),(1431,10537353366),(1432,1116992766971658265),(1433,13577380161132188786705),(1434,114857103268174190911127606),(1435,14832697501),(1436,1085463729074946190),(1437,968373985577353270),(1438,8486322025257252274310),(1439,8633913992245169733770),(1440,136905372819688),(1441,10537353358),(1442,12550643854),(1443,114363102445743),(1444,70730204160228680669446282),(1445,842273196279382070),(1446,74962293182699961126068424),(1447,1085481323207401670),(1448,792729753094463643),(1449,13208386729564038815782),(1450,96768767614991),(1452,120410952851598),(1453,4243179011357081280534),(1455,579425458483194356600140841094),(1456,102266795712559),(1457,8633913992245169840270),(1458,8486470663288824971407),(1459,8486470663288824971398),(1460,69521315270132641979064454),(1461,1040432681274695830),(1462,788210208669253766),(1463,569517405434962012344515870783),(1464,599232499111751435999570624679),(1465,9298194954321929101383),(1466,1040455773166624934),(1467,599232499111764944048062873734),(1468,74962293209700666021634215),(1469,100616052646035),(1470,13651113095330943262802),(1471,108208048433037489554079782),(1472,11437499272096421175334),(1474,936862535705018507),(1475,133602945056915),(1476,8486339975326613233703),(1477,132506990543049),(1478,16242204843),(1479,770167767042555930),(1480,599232499111764944048062873743),(1481,72544183090869442272026638),(1482,10738180177),(1483,828762948294213779),(1484,101167352037514),(1485,9298276032309361516649),(1486,1089999768187879590),(1487,1121528813870399654),(1488,1360178900847943722),(1489,101167351988371),(1490,100616052621465),(1491,828762948495360138),(1492,824254949210833034),(1493,1121523863249158325),(1494,6789226069126523469958),(1495,54408119017795615619891334),(1496,1116991675178483832),(1497,932346290217803914),(1498,616566683636709930837038432400),(1499,9298249001915302977622),(1500,599235825428872510129172832431),(1501,13355924648408021327914),(1502,968374537145204799),(1503,1094498968359288949),(1504,1058442681200779430),(1505,13651113095330339184727),(1506,111225898316026437949841425),(1507,1121521114201645228),(1508,842273747646120104),(1509,6641602578041531351174),(1510,8929151952371149840465),(1511,9298249016208954138736),(1512,9150566931049000927325),(1513,9150675031733708955702),(1514,101167351849095),(1515,136905372336301),(1516,968375087236792467),(1517,1040432681274720431),(1518,1040449723772100783),(1519,93695994050526330485137430),(1520,69823620530030295048118476),(1521,9335151512113102258364),(1522,8929151935873978343439),(1523,8633913996085943459883),(1524,1035926881885814886),(1525,9150620988537844391975),(1526,16644964481),(1527,121506303229980),(1528,842274297670393994),(1529,842274297670402223),(1530,100949106390486919353589774),(1531,25569501243),(1532,824246703074918486),(1533,932345739924996249),(1534,6863017558368784269427),(1535,96218006110353),(1536,986402681496125579),(1537,1121530463808970936),(1538,8892294512816187367510),(1539,73147907856165092404478008),(1540,8043744264528719208475),(1541,113811198754843),(1542,963872583429374038),(1543,10067492891),(1545,139102583898207),(1546,990909576302829654),(1547,1121528812595126448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae4216c3290999 0x15460da8a5c88e7 0x13fa2f7c87703f1 0x162450546278d4e) (w 0x269c270464b8f5a 0x1c7a332c4710dda 0x29a46038289145e 0x1eb416183ad0b06)) (q (w 0x92c12782708d03 0x3024024892e8d0f 0x9da024c0210f5a 0xbf439d46a78a7a) (w 0x1f92376c42712fa 0x1eb416186ed0b12 0x11142c187ef0fe2 0x1fc431986df0c5a))) (q (q (w 0x2fea427c5830fde 0x1624438c9f502a6 0x213c16982890e3e 0x1fc43d685b10586) (w 0x20f4424484f8042 0x21de3f68aad0c6a 0x1fcc2c18bb7109e 0x1fa42ac87f10f5a)) (q (w 0xeb457e8afe909f 0x15b244ec58513ea 0x8941aa84f71262 0xfec316859707c6) (w 0x1bac36f883d16fa 0x18c431986350d32 0x2edc1f1caad08e2 0x1f0444e88a98fde)))) (q (q (q (w 0x1eb43f985b10eb2 0x1fac3f485590fe2 0xa24358489d909e 0x16c416188710e3e) (w 0x22a2475c0210f5a 0x1fb427788eb0b0a 0x1fa442787eb113a 0x1fcc2d887590f82)) (q (w 0x1e042ac87f10f5a 0x227c08a873a909f 0x23c23b8449114e 0x1f944fa862d15a2) (w 0x6542c185890fde 0xa245c7489d8042 0x23c38f8c09125e 0x843d689f510e2))) (q (q (w 0x13bc5dc87ec9153 0x22a42c28bb70b2e 0x18cc36f889d0fd6 0x1e042ac884f155a) (w 0x1eb43f985b10042 0x1b443c484f8fe2 0x1eb42d885851812 0x160c3f581c11306)) (q (w 0x227642787ad0fe6 0x165a340c68113e9 0x162434048a997ee 0x1fcc3f488770fe2) (w 0x22745db85590f5a 0x111437646818fe2 0x16242d887e512fe 0x1bb63f787ad0586))))) (q (q (q (q (w 0x11b4275838110c9 0x54423781b713f6 0x10ac39d852f054a 0x1f944fa897d0852) (w 0xb0c3f8897f088a 0x13b431886eb10ae 0x2ab431986df0b2e 0x1a0437685890b62)) (q (w 0x1fbc2ac87ad0fe6 0xe063f8889d176e 0x16c43ac87c107c5 0xd1c4b5838c87c7) (w 0x1c7c0cc80e1114e 0xa2410f827104e6 0xeb4603817904f2 0x843d685b10586))) (q (q (w 0xb0c41c8aac82f3 0x2b44187817b0853 0x70423f858f02f2 0xe043f583e30fd2) (w 0x156444e87ef176e 0x1eb43f987f1109e 0x13bc45441798042 0xe043f581790fda)) (q (w 0x16c43f8889d176e 0x10d20bcc7ad0fe6 0x1cbc19685990a5a 0x22fc36f85bb0892) (w 0x18cc0c9873b10ae 0xb4c31e81510c62 0xf3413c80b10292 0x16c4161809d1766)))) (q (q (q (w 0x1f942c187ef0fe6 0x16244fa808f1812 0x1eb401081790ab2 0x16244fa808f0092) (w 0xdd2024c7f30ab2 0x1cc300437582a2 0x32c142817f00ca 0x19442ec85eb0ba6)) (q (w 0x10d451c833b0c9a 0xd6402181e30a5a 0x166c112822d07d2 0x4b409789830b32) (w 0x1cec32584490e5e 0x22fc2f286df06ea 0x2ab4318863310ae 0x16243f289f511aa))) (q (q (w 0x1d643f385830fde 0x1eb43f985b10586 0x1243c084d302f2 0x20c5fc40438ab2) (w 0x41c5058c0902a2 0x29f2024c0210f5a 0x5f40f58065894a 0xfa411840cb8a4a)) (q (w 0xa8c1cf812d0b32 0x18cc42b85e50dbe 0x2ab422482c30c62 0xdd438f852b0e76) (w 0x27d4438858f0092 0x1fcc2d8825b0fca 0x156402185690f5a 0x25da0bec02102f2)))))) (q (q (q (q (q (w 0x23c47d889f01de 0x8c61ee89b882ff 0x2e9c12dc9cd0836 0x84410980b1172e) (w 0x28ac1b885c68677 0x18dc4a086310d32 0x2c65eb80b086e3 0x32c1c0c41b13d5)) (q (w 0xdc43f6833b0162 0x20cc3f9817f0fa6 0x11c431986df0c62 0x16143f787eb0fd2) (w 0x2ca445340b18042 0x8408e81211556 0x1fcc2d880b08197 0x96a058c5850196))) (q (q (w 0x23c47d889f01d2 0x11fc0ca8ad1061e 0x32e01085850196 0x5f406580b11559) (w 0x10c0bc87ad0fe6 0x282c4c140b18ab2 0x118a065c9f506ea 0x8b438185c300ee)) (q (w 0x215c44f82a11432 0x41c0368045003a 0x21e421487ef0c62 0x109c2c28aad1306) (w 0x2c43c081c10196 0x5e402187eb0ab2 0x1d643e087f30b62 0x7601087ad0586)))) (q (q (q (w 0x22c2021c3ad1565 0x16d442686310b6a 0x148a022c7ad0fe2 0x2ae4602875b0a12) (w 0x1fa4238848f094a 0x2c60bd8195031a 0x83c13b80831555 0xa9415181b7043e)) (q (w 0x15ec3f780b10092 0x20cc42b80210586 0x742be87eb0f5a 0xa940368c088197) (w 0x32c3c081c11102 0x1fac4c285b70fda 0x743d682c30afa 0x15fc42b8843008a))) (q (q (w 0x15f400e40cb803a 0x136c0de862682f3 0x1a3419989a709c2 0x1a1c35480b10fa6) (w 0x15cc51085a3174e 0xec42928521180a 0x273420f83530a0e 0x1f9c13c8283050a)) (q (w 0x1fbc3d685910eb2 0x84211871f0af6 0x1eb416182cf0fda 0x1fb45dc87e908e2) (w 0x32c31881790fd6 0x742bd87ef008a 0x13245f140b18042 0x2c20bec59d0b42))))) (q (q (q (q (w 0x30342db87ed08aa 0x2c63f28045003a 0x132c10d8177016d 0x1494290815502f6) (w 0x181c1d88abf03f2 0xa9431489cd0836 0x30541678a0b04f2 0x1eb43c081c10586)) (q (w 0x16dc3f681790fd6 0x5e6010801d0af6 0x23420bfc5071399 0x1fb40bf817902fa) (w 0x2c4606801d0b6e 0x15fc02280cb0c62 0x63405b4045803a 0x2ee404780428163))) (q (q (w 0x15ec2be857f13ea 0x21a424740438042 0x18c442b8833054a 0x129c23882c305a6) (w 0xa940db892f0fd2 0xa24169863110ae 0x21c4024808f0e3e 0x15f42bf87eb13ea)) (q (w 0x1fc42d287ad0586 0x1fb4010857b0fde 0x10e00e80450086 0x1b43188c09128d) (w 0x169416188791162 0x54c46c40cb8382 0x32c2be87ea82f3 0x1e04022801d0f5a)))) (q (q (q (w 0x10e00e857f0086 0xeb44e083251525 0x1fa20becbb90a0e 0xa940db892f0dea) (w 0x18c431b88571282 0x843d682c305a6 0x16942be817d0fda 0x842bd804309da)) (q (w 0x1f940bc871f0512 0x23c02487f1003a 0x1faa024c04513ea 0x126a0bec5010196) (w 0x11fc25281c11742 0x25042be85150fd6 0x1fa431886371086 0x5f43f686b105ae))) (q (q (w 0x1c7c14480490f02 0xb0c3f281790af6 0x1142d2801d0f5a 0x15fc02184ed0fe2) (w 0xfdc2dd4043803a 0x24bc107819314de 0x23c42b82a5036e 0x32c45887810c62)) (q (w 0xdd42be8a0b0fd6 0x743d682c313ea 0x8402180450b4a 0x1d2200ec01d0afe) (w 0x7ea021c7450a8e 0x2c44299404580ee 0xb6c16f84048093 0x5f6046820e8197))))))) (q (q (q (q (q (q (w 0x5fe4c08b310e31 0x189219dc28502d5 0x8643b743718026 0x58c1384217842e) (w 0x1e3456187868433 0x1a921bac7830efe 0x211c3e443e38b72 0x2da1fbc2df0f86)) (q (w 0x120c2b644298322 0x9e413a442b890e 0x10d60fe82d702f6 0x207210cc1670431) (w 0x17840894455930e 0x13bc3ee44638b7a 0xad4465452d8fb6 0xb1c48c45598e72))) (q (q (w 0x3c00a86448b3b 0xf0c29a45a18026 0x1f0c46445bd8452 0x225a2e9c7f50eba) (w 0x29ea2ecc2f508e2 0x79c1b845e18a0e 0x17ae0c38b528bcb 0x2074413861d0f75)) (q (w 0x1d1c09a87fe8c03 0x1f6a09ac7bb103a 0x2062303c7ab1102 0x7fa30ec7b70382) (w 0x3c3af41ff8382 0x1c12312c0150026 0x7f4313c7d500ee 0x1fc45db85988c53)))) (q (q (q (w 0xcc5b3464b8fe6 0x5a2326c275081a 0x110a328c0ed01ea 0xc145864681865a) (w 0x1ef40e0881e8d4b 0x10a60ba84288d63 0x1bae3b7800f13c5 0x1bb6009800f1795)) (q (w 0x281a37ac30510cd 0xc14466852506be 0xede1db80b68e5f 0x1d665298b71016d) (w 0x204c40785471581 0x7623adc811102e 0x3bc55241d9933a 0x1e407981489073))) (q (q (w 0x127e2a0849e80f3 0x1440488b0b1215 0x213e08e8b1a8a83 0x3cc0a285410291) (w 0x1c3c03b87e08a83 0x21c65f2870c90d3 0x25d413b82af0295 0x3cc5de48778332)) (q (w 0xa8e16182a290f3 0xa82152c2c30549 0xb0c44042a18586 0x225e2308bf49103) (w 0x2b22052c45f0149 0xb0c341489d8b6e 0x22a616382d68d07 0x12ea46ac0f316dd))))) (q (q (q (q (w 0x5742fc44838906 0x17e6161862a8977 0x2642315c2eb182d 0xb0c30a48d9858e) (w 0xb3616686908c2b 0x279218ac45d0629 0x16dc16a415f82be 0x23ae1618bde8d23)) (q (w 0x6e243dc45f10f5 0x16d446c41b98586 0x117622e8a4c91b3 0x51443b811f1215) (w 0x59243bc0f307a2 0x2122479c0ef01d2 0x245e3ee87d90126 0xb6c3e68b190f81))) (q (q (w 0x48c2eb8a6c8f9b 0x2c2453345d7827a 0x24fe58787fa9233 0x251e13989ad0c99) (w 0x242a4b5c1110e81 0x5240288ba317aa 0x13524b9c0f3028a 0x225a26ac67512d2)) (q (w 0x11724bfcac90ca6 0x29d4212498588e2 0x26460888748930f 0x26763d784490e69) (w 0x4840a380550885 0x10941f58171135b 0x279620e8abe93ab 0x2b8c4fdc2f50fed)))) (q (q (q (w 0x2c7c4c34a0b8806 0x29361ce88969473 0x25fa4f9c9f31471 0x1eac2538077073a) (w 0x1eec3db86fd0f66 0x32c3e047ad8f5a 0x9619580248197 0xcae39f81110fed)) (q (w 0x151c58788411091 0x654268497f89de 0x260048b009473 0x1ee43db897f0f65) (w 0x24e24bfc7b50f7a 0x21c04e44cf899e 0x89e0d68226810f 0x2b24357883d0ad9))) (q (q (w 0x64c0418a6c8adb 0x5c11d8275174e 0x1d62357c0f310f2 0x23223acc0b70352) (w 0x165c1aa83e70a9e 0x5d405843558b36 0x1e408e858e8163 0x2b4407981450a82)) (q (w 0x3414a8a6680f3 0xfc42a1429580a2 0x188c11f840d092e 0x14414a890b07ae) (w 0xa5607981450292 0xc2c489849f04ed 0x5244858a670332 0x25cc5bd8145022e)))))) (q (q (q (q (q (w 0xfc64b9829501e6 0x1f5224bc3bb0d01 0x11fc43b449f8892 0x2b7c17746818b16) (w 0x21de2c4844f08a2 0x23263fb893f0ffd 0x2f6249cc193136d 0x5c4b9493f8476)) (q (w 0x29560e4837094a7 0x14a4dbc9b7028d 0x8fc5ec4a5d831a 0x29a61448b1c94cf) (w 0x27c253cc0e915ad 0x278a53ec23d13c2 0x1912552c23b01da 0x1e2a559c93b1222))) (q (q (w 0x1f242424ac1858e 0x2fc56744858eca 0x278456b4ad384ee 0x46432349e18476) (w 0x2aac4854aed8236 0x20c4444afd823a 0x2c0607488fa95ff 0x1f7a0a6c14d1749)) (q (w 0xe9c0354b0b85ea 0x2bae02d8aea80d7 0x882430c17b10c1 0x2c2c40942218786) (w 0x2d9a585cae30806 0x21441774b0f9612 0x29761098a5c90a3 0x2712588c8810e49)))) (q (q (q (w 0xe241748b1f86be 0xe9c4284b31940e 0xa242b74b5785da 0x84c0c6820896bb) (w 0x2dc609f8ba896df 0xd3252dc0bf14b5 0x16ea5bec90f11f6 0x2bf25c1c05900a2)) (q (w 0xd2a57ec3f50242 0x15f422a434b8706 0xb1c46181fb1056 0xa459f43838f1e) (w 0x16142c68589159e 0x7222ac00d0016 0x64c22a4b8f8b1a 0xcc22083909743))) (q (q (w 0x22c5d1c00d159e 0x27fa5dec58501de 0x1eac2f781c10b12 0x2b3c00e817b08c2) (w 0x3bc00685a90b4a 0x20e25e5cbbd1406 0x16145e5483982aa 0x118447c87aa9797)) (q (w 0x64c13b821f003a 0x41c5de80ef1796 0xe425dec4150b1a 0x2d2601983919692) (w 0x2f2e2c582af04ee 0x27d41e6808b003a 0x2ef65de80270016 0x2c09281510291))))) (q (q (q (q (w 0xabc13b4bd7801a 0x2ef620a8bbc97b3 0x52c0158585159d 0x2f7e5de800d01de) (w 0x9dc42b821f0371 0x17bc16a817b0c62 0x2f8e0e085a90b4a 0x2f7a5f2c33d1399)) (q (w 0x22c44f4bdf8b1a 0x9c5de800b13ea 0x1eaa5dec41517be 0x280c00e846117c6) (w 0x162456789ff0326 0x2f7e077800d0b0a 0x2f7a5fac3eb07b9 0xe2c40c4bdf8b1a))) (q (q (w 0x2fde40e880f0e4a 0x1edc3d9838b0e35 0x2e8a5fccbe30f76 0x22c0a581230b0a) (w 0x1cb25d1c0ef17be 0x29525efc82b0716 0x2956106820f035e 0x2e444de843f1111)) (q (w 0x2fee07a800d159e 0x1ee440d887112d9 0x1c4403b8372980f 0x2a743de881f0fc6) (w 0x1e421b9c5a9180e 0x2fea604c78d153a 0x16345d18ba10b0a 0xc2c1e98b9c9743)))) (q (q (q (w 0x2e8c5d0819911da 0x20ec30584349743 0x7f403b8098886b 0x210c60489170ade) (w 0xb5c31a883d0c62 0x2e825d1c5a90b4a 0x20f42b84ba18b12 0x1694253894f0c6a)) (q (w 0xd3c5ab876297f7 0x285c5248303075a 0x2ef43f88a0d0716 0x2f5c2c588531422) (w 0xf344fa808b113e 0xc0e5d080270016 0x2f5c181819917b1 0x27d40458027113e))) (q (q (w 0xc0e5d0800b079a 0x22c444858717ad 0x227e18180f51742 0x3d45d08bd71111) (w 0x224c4004a498606 0x1f725ebc7fb0ff2 0x117c3ed87e31126 0x117c3ec4bd797ae)) (q (w 0xa245eb4c0d8fee 0xc0c2bd841713de 0x2e846068bbd13ce 0x2e44524489f913e) (w 0x2f5e18180f5001a 0x5245ecc5d717b1 0xc0c07a800d1112 0x3448c4bd797ae)))))))) (q (q (q (q (q (q (q (w 0xaac080800e9233 0x2e9c57c89cf0466 0x22244298a4917ae 0x34005889f1232) (w 0xc0c07a8ba1177a 0x227e2c38a488203 0x2be63fd845f0fb9 0x29225ebc5830201)) (q (w 0x4045eb89190b16 0x2cc2080c3031742 0x25643d74bd7860e 0x15c422f848b0ff2) (w 0x1a6441e860703fa 0xb5c31886351086 0x1c12245c5a90b4a 0x13b4245460788be))) (q (q (w 0x1bac4aa81b50a52 0x30344f382e9003e 0x27c413c806d1072 0x2f5420b89cf046e) (w 0x2f5c44f802b04ee 0x2ef407a89c70762 0x22408083031742 0x117c225402b913e)) (q (w 0x2f6452441018126 0xac48c88890292 0xc0c07a8ba1001a 0x292207ac5830057) (w 0xac2c580f51232 0x128a015c3031742 0xc2c20783df0a76 0xc0c015819911da)))) (q (q (q (w 0xa82015c00d1742 0x3d60e088b11136 0x1eec461889b0371 0x48451f43039056) (w 0x112e0478b6c87bf 0x122e01385870039 0x103c20589d30711 0x1614079848a8a53)) (q (w 0x274c1e789ba8dd7 0x103c44743cf874a 0xf5c5338543082a 0x2f8c40e4839847e) (w 0xf3c4d2488f8f76 0x20e448580851112 0xac2bd858308f6 0x227e2c2848b0dd6))) (q (q (w 0x82c10e81770d15 0x243c30f814900ae 0x278c1398083110e 0x242c2c385830a7e) (w 0x1bac44f8b6707ae 0x1bae01585850916 0x227e2d4828912ad 0x1b5457289411489)) (q (w 0x16944a18849065a 0x1c7236ac4a709de 0x11843f048498716 0x151c36a48c38fe2) (w 0x193c33f862f0c86 0xa7236ac8c70c8a 0x59c10c827701ca 0x5b60b8816d02c6))))) (q (q (q (q (w 0x1e3c3c889430f19 0xcb45fb8bf90f0e 0x24b403684431726 0x213c580814b02a6) (w 0x15fc2c480e9023a 0x25da10cc58d0dd6 0xac10c86d5010a 0x866375857f0b12)) (q (w 0x151c27786cf0b29 0x193c33f862f0c86 0x16562d288c70c8a 0xa244bf81851811) (w 0x2fe43c785a90b4a 0x213c0a9832117ee 0x214047859501d2 0x163421d85bb00da))) (q (q (w 0xac2c48219088a 0x2c0a0c2c57f0dd6 0x242c0a2892d08ce 0x2bf41ef88fb0296) (w 0xac0c280f30433 0x1f6442487e0830b 0x2edc2b6443b88c2 0x1fa43f887d3094e)) (q (w 0x54c0aa8a010876 0x15fc37585a5109e 0x2e3a2b6c185140a 0x28140a580e50876) (w 0xac2b689f90242 0x2f1448b443b830a 0x230c50285a50eb6 0x210c36f883d0d56)))) (q (q (q (w 0x27fc44086030c0a 0x163450185890f5a 0x280421d806d0106 0x15b44fc81211432) (w 0x15fc375802b0b4a 0x16345bb443b830a 0x2d9c1ea816d15fe 0x61421d80f315fa)) (q (w 0x27320c2c6eb0056 0x61420a81850306 0x27e4090825a8877 0x6f4255835484b7) (w 0x1b7c4a084dd0a2a 0x18cc31b83a10d32 0x14b455685cb0c62 0x1f7c3f187ab08e2))) (q (q (w 0x1f5c3df87550fb2 0x162400e89ff08c2 0x280450285a50b1a 0xac12d884f02aa) (w 0x10ec0c2857f0dd6 0x720c2c185082a 0xd56013825b8b02 0x22f421dc5810fe5)) (q (w 0x1f9400e8b450e76 0x21404e87eb142e 0x231204ec185004e 0x46c00e456d917a) (w 0x46c58089e08b2b 0x2aac01588a7003a 0x2760c28027013a 0x29a43928be30e35)))))) (q (q (q (q (q (w 0x1c5c446877a8c0b 0x1cc2302c60511a6 0x1816302871314d2 0x1e1a367c88f0f1d) (w 0x1b5640787b317c6 0x20643db8be30f15 0x61436786d50c0a 0xac4f1821f06de)) (q (w 0x1ca2302c09d01e6 0x1cb4389872112fa 0xa245348c088dab 0x44447c47558daa) (w 0x1d6e3ff87bb0e8e 0x1eb640b8a9d1025 0x1d5431a8bcf0da1 0x1b5414487ad05ae))) (q (q (w 0x87c302857d0eb6 0x2a944f1815302a2 0x16944448b011636 0x614375802b0b52) (w 0x772302c09d01e6 0x11ac105838d09d2 0x6344e78149043a 0x9dc20b808f110e)) (q (w 0x46c05d8abd13c6 0x3cc015890b0c0a 0x13a604e8415013a 0x1645bb846b1381) (w 0x2144448a6d0292 0x27407984e90022 0x279a04ec6eb0056 0x9e44a7803d082a)))) (q (q (q (w 0x3cc5b38b0f14b6 0x2744fa8c0d15f2 0xf601586eb030a 0x1054207841310a1) (w 0xd9c3b3409d875a 0x61659882ff138a 0xd143b1832915e5 0x15fc4e682ff95ca)) (q (w 0x60e01e83ad0306 0xba4511434586aa 0xd5659883490626 0x1cec274c2891535) (w 0xbf601387e505fa 0xd54302c58b0039 0x9c01e83ad0056 0x27821aac3450306))) (q (q (w 0xd045a389dd079a 0xac4e68ae500c6 0xd540c1803d075a 0xd140c1848b0b1e) (w 0x60e0c180270c0a 0x60c079802b0431 0x2a9441c858e8433 0xe344f1808502ce)) (q (w 0x140c1af847b1382 0xac20a89c7138a 0x104c04e83ad0432 0x60e01e818301e6) (w 0x2a7c38e42199826 0x11843ef87e30fc2 0xd162d48153003a 0x114451483290ecd))))) (q (q (q (q (w 0xd564fa834508da 0x28845cb82110eb1 0x132c2bb89f90a4a 0xac579834306be) (w 0x16142c6858906aa 0xf40c1821913ea 0x15dc1018526879b 0x110c0488a5b15a6)) (q (w 0x27e4074811d0296 0xbbc1e688630056 0x16241aa841f0836 0x8644fa85850b1a) (w 0x8c21e6c03d0306 0xbbc1e680110242 0x16241aa841b083e 0x8644fa85850b1a))) (q (q (w 0x107c34d803d0306 0x16142c6858906aa 0x60c4fa803d0432 0x213c4d689f88433) (w 0x113c015846b07d6 0x8644f5823193ea 0x2da210cc183007a 0x16a454f40ed81da)) (q (w 0x20c2c68b9086ab 0x3b41e988891216 0xac0798b6715fa 0x1eba076c1830432) (w 0x1f8a1e6c7ab08be 0x1ce2245c80108be 0x260a368c7d51426 0x1fe43d785d3037a)))) (q (q (q (w 0x12b42a986d108be 0x20f42b78571095e 0xb5c31986350dbe 0x297408380130486) (w 0x14fc4f489e3121e 0x16a42d2858f07ae 0x303401580f316ce 0x27bc144835302a2)) (q (w 0x13b423689e7082e 0x271c4e2850b0a06 0x105420788510916 0x3b410c803d0826) (w 0x40442e43d78306 0x21441eb8587095b 0x103c20989ef0512 0x16a420a89e7082e))) (q (q (w 0x60c0768219007a 0x23442cf8b8a81db 0x104c5a689c68307 0x86401e80ed082a) (w 0xf5e1d889c681db 0xf601e821901da 0xf74212810314b5 0x269422140ed87d6)) (q (w 0x4745834103868e 0x3b4081816d01d2 0x12be58682198602 0x170c0d3805f012d) (w 0xf9c2a786490906 0x22ec2cb85150742 0x1e4406c84ef0b8e 0x1d2c398877d0ef6))))))) (q (q (q (q (q (q (w 0x1c5c3c686f90f0a 0x17540fe84010f12 0x210c33386df1282 0x18c4319863703be) (w 0xa3c0bd82d7002a 0x2b4c1a980a904f2 0x27341dd83dd14b6 0x4f41788b930886)) (q (w 0xe341c4806d027e 0x16a42d28be51382 0x5440a9857f0912 0x15a42c6801d02aa) (w 0x11b42578a5f0836 0x16242c2847f0056 0xa244a5405f807a 0xc0c0ff871b012f))) (q (q (w 0x25c39241a78b52 0x30410f81a7103a 0x1b409f817b02da 0xfcc56d81030882) (w 0x3b44ed838f0946 0xac2d28219084a 0x161423f858d1772 0xf42bf8589158e)) (q (w 0x25e02f846d02a6 0x12fc29381f10435 0x11fc51d809714f6 0x16342c285891772) (w 0x17e01e805f10c6 0x113c2288be10079 0x15b43f5405f80be 0x1cec00e858b0b02)))) (q (q (q (w 0x25e01387e502a2 0x46c5078a411411 0x144485808f09de 0x3944298bef118a) (w 0x1fac4f98179174a 0x25c23687e50056 0x2bc2076c05f004e 0x18140764103810a)) (q (w 0x2c6a076c05f004e 0x2144ee816d8b2a 0x3b420f89bf071a 0x9c015809708da) (w 0x142c10d40ed80be 0x12fc4e685271146 0x28ec17e87f114f6 0x160423f87ef118a))) (q (q (w 0x284400e85870b16 0xf4236886302a6 0x17c01380ed0fda 0x2edc4ab88c482f3) (w 0x7414485870b02 0x9c2d481531422 0x740288a60834f 0xac5d280e510a6)) (q (w 0x2d3c27184988433 0x10944f984c10602 0x1fc40d38a750432 0x9c07687ed007a) (w 0x69e0bc844500be 0x69c53d83671399 0x9c07687ed02f2 0x17ba02fc03d00be))))) (q (q (q (q (w 0x6543d58a030382 0x27fc187846102f6 0x16342c4847f003a 0xf42d485a50b0a) (w 0x17e02f802b13ea 0x11fc0b486510ba1 0x86c4e78a5a81db 0x27c0b180e9081a)) (q (w 0x2dd451d81950e5e 0x2bd40768865158a 0x104c4e389bf067a 0xe3c02a8415082e) (w 0xf401588cd060a 0x11fc43240ed80be 0x28e20bcc3d3080e 0x1540488bdd0c3e))) (q (q (w 0x11fc58684070886 0x5542c2858d0b12 0x2bf444480f3028a 0xac01e80ed00be) (w 0x3cc57e814508ce 0x17c20a805f0056 0x19040dd816a834f 0x1c1210cc7bf0fb6)) (q (w 0x86217ec45f073a 0x57422f89650a96 0x7f40fc862910e2 0x12d4215856f0b52) (w 0x2be42d285710966 0x1dfc22f878282bb 0x126c0bd815d0433 0x20f42b884a51146)))) (q (q (q (w 0x169431886351086 0x1c02180c47f007a 0x15f408043038c0e 0x18d441e856f0602) (w 0x14b436843018b4a 0x1fe42e587ae8743 0x122c1d0845f073a 0xc042c185870af6)) (q (w 0xc0c4a786330dbe 0x5544f783530512 0x11b420b89c702a2 0x10544f38af90b4a) (w 0x69e07681a700be 0x79c0ec430188ce 0xc4403c802509d6 0xf440c88195143e))) (q (q (w 0xda4206890b0c46 0x1444df88d106ce 0x105c20989c707da 0xac18081450292) (w 0xf402f80ed01e6 0xf441f84025834e 0x104c02888d11216 0xc040a28149082a)) (q (w 0x17c079802b004a 0x1cf2012c1a7007a 0x228a03cc73908be 0x2f8c00f81950d4e) (w 0x117c4ce84a50ff2 0x161c368859b0ae2 0x18d408086df107a 0x122c513885d0c66)))))) (q (q (q (q (q (w 0x2a3427685030a0e 0x16944f389ef0512 0x105407980ed0b52 0x271c209815302a2) (w 0x9401e805f158a 0x16942ce87908203 0x15c452186d68323 0x7fa0d3c5a90b4a)) (q (w 0x1c6c3928717043e 0x69c13c828904e6 0x1b3c0c880f30b52 0x101c0bd8499094a) (w 0x444dc8083159e 0x271c0a9841501e6 0x11fc2c6857f158a 0x9401e85890b0a))) (q (q (w 0x40457e888900da 0x1a2a0c8c05f0056 0x6545ee82770492 0x222451d81910122) (w 0x161457e858908fe 0xac56288630202 0xf402f80f301da 0x125431140ed804a)) (q (w 0x163c206890b15aa 0x1a044e383ed00a2 0x119c53a81450292 0x3cc0c188770056) (w 0xf402f802501da 0x25cc22d82948203 0x161c4258467138e 0x3b40c181010b06)))) (q (q (q (w 0x96012803d00be 0xac57e846b0289 0x27a202fc0f3004a 0x150402881950c46) (w 0x11ac09981450292 0x3cc012802b081e 0x17e02f80ed807a 0x17c080c3a5138d)) (q (w 0x484221405f804a 0x213c41783dd13f2 0x94015846b0462 0x2ada0c1c05f13ea) (w 0xbbc193831d0b12 0x27d40c18451089e 0x60e02f8025007a 0x26dc13889130935))) (q (q (w 0x21944ea83850482 0xac177841d0836 0xea401e83ad00be 0x11fc2c68183074a) (w 0x94235884f0b12 0x6462a88428807b 0xea401e844f05dd 0xf60128183074a)) (q (w 0x2140a3811f0039 0x941d68a17012e 0x17c01e80270306 0x69c0b688a6834f) (w 0xf40138a17012e 0xac02f8183075a 0xf62c2802b804a 0x17e01e80ed13e9))))) (q (q (q (q (w 0x17c00e80f3079d 0x9c01580250b0e 0xcf44e34025807a 0xf613f86b88057) (w 0x26241af8b150a49 0x17e4668b750dea 0x271a04bc33f138d 0x23344e280ed8a06)) (q (w 0x1a920b6c413012e 0x136a02fc47f00be 0x5ec23782630c32 0xe4c07d85c68307) (w 0x15bc140832081f7 0xbfa0d3c5a5145e 0x76618f8a1d15be 0x614466835d1311))) (q (q (w 0x7fe1aa8714830b 0x48448d8643118e 0x8c62138443023a 0x130c10d8b5902dd) (w 0xd0c57985250122 0x66c203823106be 0x11b40aa8417004a 0xa564e3857f08fe)) (q (w 0x1e9438c82891519 0x2572180c0250b52 0x20740aa8c0710d2 0x10fc0a543118f76) (w 0xc2c4ba80f1081a 0x1e4a14ac47f052a 0x22bc3cf831d92da 0x2052193c06d004a)))) (q (q (q (w 0x61c1b9433d8f5a 0x1e3a1b4c1550c02 0xcf41b483739812 0x163419383699302) (w 0xf54204843f0296 0xc9e20b85a90462 0x1de43c984711341 0x943d1879d0f3e)) (q (w 0x16a4083812306d2 0x1e7c18e87788743 0x16341b4831d804a 0x3c41d0814b00da) (w 0x1d8c4e284ed064e 0x11b420b85a9052a 0x26f459f42958afe 0x2d64090843f16da))) (q (q (w 0x102411843278296 0x190a1b4c41701e2 0xf54456864f03fe 0xc9c04480830462) (w 0x7fe0fb841706d2 0xe6c07f80c90c91 0xbc42df83790072 0x16e42e181bd00da)) (q (w 0x434150814b081a 0x8a406880d701a6 0x176c5ad89950486 0x1c3c3dd8857123a) (w 0x1d1c5d8872b103a 0x209c3b887cf1016 0x2a3431886350fc2 0x130c108898105ae))))))))) (q (q (q (q (q (q (q (q (w 0x10f422085250602 0xcb43b1835f15e6 0x169414a858d03fe 0x5540a884170b52) (w 0x271c2bf835308da 0x1de403b831c8193 0x55401287970df6 0x1c645e98a70852b)) (q (w 0x942d487a70f4a 0x16a44a687ac8603 0xc9c4a68814864f 0x52a1b4c373064f) (w 0x8c41a180910882 0x105c43281790616 0x2464e3847f02aa 0x190c46389430c5d))) (q (q (w 0xd0c322864f0cfe 0x61c6044179865a 0xd0e0aa85a91746 0xd0c3c78beb0621) (w 0x16a414a8981067a 0x105c048858d004a 0xa561ce85ca8123 0x1e5c3cf86fb0f26)) (q (w 0x2172188c7a10f4e 0xde219ec5a9179e 0x15bc0498099073a 0x18c431a891d107a) (w 0x5542d2833d129e 0x1eec14a88228133 0x1f84415881d0e1e 0x1b418889810132)))) (q (q (q (w 0x1104206814b05e2 0x16340ff832d087a 0x55420b80250122 0x2c340bc40918afe) (w 0x4ec205857f0886 0x24407580f10812 0xcf2048c9c708fe 0x26543db409997f6)) (q (w 0x32404841799042 0x12b2048c58508da 0x141c54640c98b52 0xbf44cb41ff8b52) (w 0xa5601289ed179a 0xd42026c04d00cd 0x268c026836d00b2 0xa5428b84ed0b46))) (q (q (w 0x1694083813d0b02 0x253c31b894102a2 0x1eaa14ac46d02aa 0x145c5e682fd1702) (w 0x33c12a85a309da 0x243c4f485810182 0x57410f8219052a 0x101c185817b04be)) (q (w 0x16a4432849b0816 0x238c421847f06a6 0x303431b89410c62 0x15142b884a51326) (w 0x253c31a883d0ade 0x54406481ff15f2 0x16940aa840f138e 0x2444f6898113ce))))) (q (q (q (q (w 0x5762368417004a 0x189c44085871339 0x16a451386311086 0x57a0ffc0790892) (w 0x30c06b80ff0072 0x7140de825912be 0xe647c82a5043e 0x3fc06b803b0c7d)) (q (w 0x424086812912be 0x161c15f899d0072 0x7fc00f82130c4a 0x11243e1875d0ff2) (w 0x149c276850b0b36 0xc0c01289ed151a 0x154c2a2848706a6 0x1b7c318885710ba))) (q (q (w 0x15c425285db0c66 0x122c5138635107a 0x15ec2d280790b52 0xe6236815502a2) (w 0x145c2cd82fd093d 0x13bc242403b8b4a 0xee2a985550076 0x122a000c0010135)) (q (w 0x12d4259803b0af6 0x20f44a085710ade 0x18cc31a86370dbe 0x57401c8af9129e) (w 0x1e44f78981138e 0xa6404889ed13ce 0x1694236815102aa 0x2a3201cc417004a)))) (q (q (q (w 0x1eb201dc5a901da 0x162401c40798132 0xa042c180c88123 0x944f6841713de) (w 0xe42be809b93ce 0xec03c40398122 0x2a643cb403b8b52 0x117c3fc4091804a)) (q (w 0x16941fb87be8187 0x26cc3b240d78b52 0x2a3457c40ed962e 0x154c1b380d701da) (w 0x1b7c2cd885d0aaa 0x20f42b884450c66 0x271c2d48a270c6a 0xa042d288d10916))) (q (q (w 0x105c1908a8f13ce 0x234404d80390122 0x1f6a01cc039151e 0x16144fa409b8186) (w 0x36c30b40c38072 0x3b623087e281af 0x15fc07fc58d0689 0xe44fa869b08da)) (q (w 0x2e240fe40398186 0xe34036831d0c2a 0x270401285a90b0e 0x227a061c6311086) (w 0x49405d85430a8a 0x101c23d8145010a 0x2cdc4668529071a 0x29d422289bf106e)))))) (q (q (q (q (q (w 0x119c2c384170642 0x29a43c841098072 0xc8446689c1102e 0x6144128417137e) (w 0x289a084c0390212 0x16a40a9810d82fe 0x105c0864129804a 0x208c4d986e71076)) (q (w 0x424415881d030a 0x111401c80250b52 0x30c46c41098af6 0xe3400f806d063a) (w 0xd7c2c388cd1382 0x105c0bf85a9151a 0x30e01c89c7004a 0x2c3409f853b007d))) (q (q (w 0x79201fc3050dea 0x24c427b8061037a 0x206438587b71022 0x203a030c7690f96) (w 0x1844c987f7142a 0x155436f883d0ae2 0x217431986350aa6 0x5542d485a50252)) (q (w 0x1d04449873e80c3 0x161c01f80610e86 0x105c0bf8151081e 0x30c4e38353004a) (w 0x186084846d0072 0x205c3c882f10159 0x23344e089db0f7a 0x16a4546835f0b0e)))) (q (q (q (w 0x1e9c3e88775138e 0x2b620b872d004a 0x20f42b8803f1735 0x2b4412894f0c6a) (w 0x103c01c85a500c2 0x42420b846d02fe 0x4d43c7403f804a 0x27141828587168e)) (q (w 0x215c36f859b09da 0x10e431886331046 0x20743a384490252 0x169401f87ff1056) (w 0x11b40bf81510072 0x15ec0128109082e 0x206c21c87fc807f 0x255c0218547179e))) (q (q (w 0xc9c18040438b52 0x27041c68c0900da 0xfc01c85a90ec6 0x264012815302fe) (w 0x5fc207805f0f5a 0xe401285a902a6 0x11140214061807e 0x205c58e87908087)) (q (w 0x940bf8043104a 0x6144df8b371382 0x29d4236841700be 0xfc01c802500c2) (w 0x103c02f89c48087 0x208c36f859b09da 0x260409484390c66 0x5440a9874717a2))))) (q (q (q (q (w 0x1ffc01f80390b4a 0x207441580250f4a 0x22f43a340618086 0x11b40c28b371046) (w 0x1ffc415881d00c2 0x5e2021c0390086 0x1fec2c087b70222 0x54401287a10e86)) (q (w 0x4ac0b5406188da 0x12d44b2854b0c82 0x1c1c40987870966 0x15c439f87c70ec2) (w 0x20f42b789930856 0x169416b86330c6a 0x46c5af40998b52 0xc1c2058b6d11f6))) (q (q (w 0x940478b4713ae 0x203c5348788815b 0x258a04cc0990e4a 0x123c06982230956) (w 0x11c447381f904be 0x1c3c40a8beb0002 0x2074413872b0e8e 0x1e943b887cf1016)) (q (w 0x210c47188330bb6 0x18c431a80990f1e 0x5fc03080ad05ae 0x55402f8353013a) (w 0x105c20789c702a2 0x16a42d288d108da 0x10c01f8039004a 0x20544a6878e8003)))) (q (q (q (w 0x160c2be803a807f 0x5fc01c8097119a 0x1e9201dc025082e 0x940bf803b007e) (w 0x1b44e088cd082e 0x401c8097071a 0x291c20382308003 0x15fc2c284170712)) (q (w 0x401c802b0d36 0xae2c380208003 0xee0128001004e 0x5444788a9b0e75) (w 0x214453403f8fe2 0x240c4df838d148e 0xe401f898708da 0x9401087e511c2))) (q (q (w 0x4013803b0fde 0xec2c088c48077 0x401280270042 0x22a201fc5850077) (w 0xd8436b855d1076 0x2bcc252851d0ae2 0xbb42d485a5151a 0xec00084250b12)) (q (w 0x940a9817f0072 0x98c5e987a68087 0x15c4252849b02f6 0x344471883d0ade) (w 0x253c0a586310c6a 0x11040218865070e 0x940bf85a90b4a 0x22d4118858908fe))))))) (q (q (q (q (q (q (w 0xfc000842507d6 0xe434d846d02a6 0xbfc03c40438076 0x5fc00085a90086) (w 0xfc012846d02a6 0xe601d80390d36 0x36c5ad858d0f75 0x1e94413872b0087)) (q (w 0x54c01f80390fe2 0x4012869b08da 0x601d857f0076 0xe63ef845f0ff9) (w 0xee000841313e9 0x281a01fc4130001 0xec174831f0b16 0xfc01280010042))) (q (q (w 0xe74062403b804e 0x20945e7859880bf 0xfc2c280fe80c3 0x3b43f940798076) (w 0xec2bf8078812f 0x2814286863280f3 0x5fc1948a29144e 0x401285a90842)) (q (w 0xfc22289ff012e 0x2662c1807908da 0x2763f784610fbd 0x20f417481a70121) (w 0x4222862d0dc6 0x11b401f88c30a8e 0x25c03c8099013a 0x403c89fd007e)))) (q (q (q (w 0x161401d40798076 0x205c5ef88248123 0x1c5c588871a8133 0x11fc1948498815b) (w 0xda418040c3863e 0x219c03680c30afe 0x24418f8a1d168e 0xec00082eb0b52)) (q (w 0x940a9817f00f2 0x2660a980988187 0x762069c9930f59 0x41758abf08a6) (w 0x30c01f80790076 0x1274069806081db 0x18d40bd86df107a 0x302416b894b0c66))) (q (q (w 0x28745a3806d08fe 0x1694194831f10ce 0xec00082eb0b52 0x111404880ed00f2) (w 0x1e94021882680c3 0x940bf80610fe2 0xc8401d8091007e 0xea01fc0c308da)) (q (w 0x108401f403b8afe 0x1e5a000c0010076 0xee012879908c2 0xfe38e84610e3d) (w 0x9401384150055 0x1e82015c5850002 0x10e3cb86fb113a 0x1eaa030c4bf0989))))) (q (q (q (q (w 0x8423080db16b6 0x2742c6803b004a 0x420a89f5007e 0x283a03cc02b02a6) (w 0x12340c382f1168e 0x28342528471091e 0x166c2768a7b0a42 0x18cc50b88330dbe)) (q (w 0x112451384390c62 0x1f9403c85a90b4a 0x54439d802b0fde 0x94470827d004e) (w 0x420a81531422 0x9c01087eb0876 0xae0008415004a 0x199c20080db0159))) (q (q (w 0x110c1dd886d1086 0xbc4036813d063a 0x16341c4838d0042 0x16a42d28be51382) (w 0x105403c8153004a 0xae015800108ce 0x9c03cc58b0041 0xac2c48091804a)) (q (w 0x285a015c001082a 0x1f94527884b117a 0x26fc11588c50fd6 0x27d4164873b083e) (w 0xac20a802708da 0x1a6c23640ad8002 0x2b4000802b083e 0x420a8090815b)))) (q (q (q (w 0x11b420f869b015a 0x27d2000c0010056 0x2015c00107ae 0x27b4140809181f6) (w 0xac57c89e7004a 0x105c4f7409b8136 0x122c4fa809b015b 0x126c0bd8b808137)) (q (w 0x18c460684a511c6 0x16944a7838b10b2 0xa0400083930b52 0x2a82061c02513da) (w 0x18c431a88e3107a 0x30c1e640d38b4a 0x15ec23f80390b02 0x26c0158af913ce))) (q (q (w 0x27d420a89f5015a 0x20741c5880e8057 0x169442c8b9b0122 0x5fc00083930b52) (w 0x201cc02501f2 0x10ea04dc02b0202 0x84470827f0122 0xeb450b87eb004a)) (q (w 0x1fc400080270056 0x1912056c0270136 0x1362061c11b023e 0x41c985a90b4a) (w 0x54459b813681db 0x1f9207dc0010752 0xeb450b87eb117a 0x2b407d873b0002)))))) (q (q (q (q (q (w 0x10ec04d80270056 0x94013809b0042 0x204dc5850057 0x1a6c56240ad88d6) (w 0x2a7207dc001076a 0x1e84411882104fe 0x26c01285a901f6 0x2092056c0ad0056)) (q (w 0x2b600080ad07ae 0x3ee40d85cb0f71 0x206a07fc0ed1039 0x5fc04841098122) (w 0xd543924091804a 0x5fc0848091103a 0x26c0568025082e 0x253c0698038821b))) (q (q (w 0x20ac13f84170e5a 0x20a43de80250f4e 0x2b404d810d08fe 0xac2bf802b0b1a) (w 0xf43d54039882a 0x163404e802108c2 0xec01580250b0a 0xf601c88c30072)) (q (w 0xac01e857f012d 0xa04393403d8072 0x20843db8a2f0d72 0x1e841d285850b1a) (w 0x249c0128001075a 0xe43f6836f0056 0x401e83ad1046 0x15ba04bc02b0afe)))) (q (q (q (w 0x20f42d2809b8a8e 0x54c0bf894f0c6a 0x25c08480ff004a 0x54c0bf802b0b0a) (w 0x34c04c40ad804a 0x20ac3d388290f7a 0x54c0bf894f015a 0x11fc000803d075a)) (q (w 0x94015858d0b0a 0x24435c87b48133 0xe401080970212 0xf2056c27f004a) (w 0x1614056800105ca 0x242056c02b0b1a 0x2b43cf8091945e 0x401e83a5004a))) (q (q (w 0x24440e40ad812e 0x401e83a5015a 0xc244db4091812e 0x1294586849b070a) (w 0x1b344c98571102e 0xa0406d88eb11c6 0x20a43de8a2f0e5a 0x264048882b0f4e)) (q (w 0x16142c6847f0042 0xe401580250b4a 0x401e83ad074a 0xf6015857f012e) (w 0x274048c0db16b5 0x118401d803f0f56 0x161401280390042 0x244410403b8056))))) (q (q (q (q (w 0x943d087270f6e 0x25e0768724807f 0x25c076894501ad 0x25e01280390042) (w 0x25c3cf85cb0f25 0x41c9802501f6 0x1ef40488828812f 0xfc04b87a70e5a)) (q (w 0x161401280390042 0x401d83ad0056 0xac2bf802b0b1a 0xac211803c8057) (w 0xaa01cc5830057 0xa04064403b8b12 0xe44f3802513da 0xec4fa841513de))) (q (q (w 0xee2c480268073 0x8400081010071 0xac2c48025004e 0x1e420b802b0b16) (w 0xac01d802b004a 0x2002000c02b0afa 0x7ac29240219322 0x9e2d88800804b)) (q (w 0xccc00081110bf1 0xe60008a648057 0x1f8201dc3331455 0x16d43ff403d8b6a) (w 0x1e6000884c807f 0x832048c17f05a1 0x44374097842a 0x16c42da882a8133)))) (q (q (q (w 0x16ac41d8090813b 0x61c2ce40918002 0x32600086ee815b 0x419984df085d) (w 0x2e605c827281a7 0xff2049c0930fc1 0x421940d78002 0x3ee000843081db)) (q (w 0x100a07fc001085d 0x420241018002 0x43600083fe8213 0xdea094c001086d) (w 0x41be412b8002 0x4de0008376826b 0x2a020aec00106fd 0x4339415f8002))) (q (q (w 0x61600085aa82f3 0x144a0d3c001146d 0x434241d98002 0x7fe000869e83cb) (w 0x220a10cc0010c11 0x437042238002 0x8c600085f88457 0x1ba212cc0010cc9)) (q (w 0x4505425f8002 0x32e00080ca8503 0x2c2a14ac00109a9 0x444c42998002) (w 0xafe014883e8003 0x28b2164c1070251 0x5741cb807100ea 0xb4617a83330db6)))))))) (q (q (q (q (q (w 0x1494527835f1525 0x16c441442d7875a 0x293a175c8d105cb 0xb9217ec36714f6) (w 0x215410742ff8a0e 0x2c8404783019766 0x7b44bc81550436 0x16c441485a30b02)) (q (w 0x2b9453586f71516 0x29ec26585730aee 0x273417f85210a4a 0xbac23684150836) (w 0x1832175c41f075a 0xa94248827d0342 0x173c42f82cf0546 0x169c338866d1076))) (q (q (w 0x36c13987a285ff 0xf1417f829901a2 0x92c3a28111123e 0x7b423482430572) (w 0x204c19985a305ea 0x129426585730aee 0x29ec3fe881b0f72 0x15f42c085210a4a)) (q (w 0x108c28387290afe 0x234420a87ef139a 0xbac3ef8809083e 0x1a0a172c38105ca) (w 0xa0c0c442eb8222 0x182c16781fb03fa 0x5741e2865d1076 0xbd42d38333123e)))) (q (q (q (w 0xbfe33781008313 0x35a181c5b10fe5 0xc1e5b988170d66 0x2840f781310099) (w 0x1e9a026c52506da 0x173408641318b62 0x16c4396430b8b4e 0xc762d888168623)) (q (w 0x150a18fc92b01ad 0xcc06340b98172 0x59c5ea838f018f 0x21d2190c0b9047e) (w 0x19c400f860b0382 0xc4c019810102fa 0x1282193c5a705e2 0x60e2d380610306))) (q (q (w 0x247c05e81390041 0x2dcc2a183bb07b6 0x4c406d818308f6 0x93c1248251051e) (w 0xdac276850b0eee 0x9e42bb81af0a42 0xccc2c387bd0606 0x9c2c1881f0fc6)) (q (w 0x2540ae40bd8b0a 0x22cc38880fd0db6 0x19c433682150bbe 0x9f4166810103ca) (w 0x25619985a701b6 0x54403b80210311 0x85c1088711003e 0x1e9c05c82370eee))))) (q (q (q (q (w 0x248c23d8b73012a 0x15e460184a50996 0xc0c20f850f017a 0x27342c28027082a) (w 0x160c40f880d0fa2 0x161c3de84230e5a 0x8dc05c40bd8fc6 0x7940cf802481fb)) (q (w 0x4c406d827d059a 0x1ddc23d8b7301fa 0x129425f85771246 0x169c2938a7702c2) (w 0x5544aa41398a1e 0x300c53d8b3f0a16 0xc3401680330016 0xc0c09c80bd1436))) (q (q (w 0x27344f58585082a 0x16c4211872d0b06 0x107c2bd8587157e 0x27c4e0821a817b) (w 0x2bcc0d7850b071a 0x12fc6018a7b1292 0x2d1c10d413993d6 0x61c30d861482c3)) (q (w 0x27c0b08211003e 0x9f4193838f00da 0x15dc190813101b6 0x2a2c57989790996) (w 0x11ec18e8ae505ae 0x1cb43de80bd0272 0x273455f85b1103e 0x160c2c3830313d6)))) (q (q (w 0x108c20a85a70b0a 0x272a04fc41f0af6 0x4c40c380db04fa 0x126c13881c1063a) (w 0x1ddc10981a9003e 0x27344a485210a16 0x1fcc39687bd13d6 0x107c20a85a7103e)) (w 0x14e429b85b10846 0x157c2bd85830b0e 0x7e04f85750ae6 0x27e17a889502b9))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8590442552),(4,1338782651207984607975840436797446),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,14429921343),(14,14362820694),(15,9187573055922724569217),(16,9298140883638609731611),(18,72846414644858892733243558),(19,138553095888986),(21,32342160285471893740666909),(23,1094477526137757831),(27,386577386038278509654456906192164514570246),(28,316950433158366403938015133775),(29,109412398870107956041179215),(30,136353267327054),(31,136354072633434),(33,111230030769542853118722102),(34,11142189238979146366993),(36,4722888963653842223154),(38,596758433676414809490880471195),(41,96768768655499),(47,4612194984015327518737),(48,9187564043226314358990),(49,126458200121478),(50,1612416770911297634),(52,102816552321087),(53,72845492303143909704466573),(60,27717009467),(62,227808473316528056540720521230),(64,64685206127271860575264907),(67,8671005660219421614219),(72,1116992773347606590),(73,9298276038911934242894),(74,188590803097186271220013437148684785425709082211704857),(75,1085463728604979342),(76,1048638),(77,13872528072909484089400),(78,16913465473),(79,31435871780660140250316814),(81,4722911480553876734008),(82,12322906976431257542726),(83,96218677321870),(86,576517380843626510),(88,8929061902373466005673),(89,842273747109200022),(90,6936818046012461760659),(91,8929061902373466046630),(92,73753441132045577401852082),(97,1080966725309087856),(98,563012083009683536),(99,109413756493959),(100,28186771518),(101,188030850195478),(102,66498742218954119836795020),(105,32342160285473544417697806),(107,188022327492678),(113,12416393279),(118,1558296054712582170),(122,576519580135342127),(123,963870386017198219),(125,1558296054712647706),(126,73753441132045577401852085),(127,1558296054712647754),(128,188022327394326),(129,129206576603275),(130,16711803019),(132,1540278906820018198),(134,188022327492630),(148,1558295504352788506),(149,1504246261309063182),(152,138550679969846),(153,14228791441),(154,1504246261309030414),(155,1504246261309063238),(161,981886983818403975),(166,100615851294873),(167,968382784086392978),(172,80273610948643),(173,2089335797133173826439968242941962),(174,1504245711217672206),(175,1024062),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,9150670557277180264655),(183,95117554827398),(184,99515601338502),(188,38690238400125904376971338),(190,932341341542989959),(191,136351656902713),(194,28992077886),(197,10846928735012546469894),(200,8929264587446643253417),(205,8523413684433464967302),(206,1035923583082487942),(211,35063091961364546388115530),(220,1414189110826254383),(223,1040432681274704047),(227,10994520702001000833034),(236,12322888955985366491143),(237,8486321992267675230262),(238,1053944578930204810),(242,11677450286),(245,8744810635517526139046),(249,96768768532615),(255,32342381650910976496189482),(268,24181431311156690043617294),(272,111829881547431942942285874),(273,12483674158),(275,70730757467960454830981289),(277,563016481593065534),(279,11289668611578937106450),(280,3394610777814538207258),(288,1089973376486105234),(294,1103483076057931942),(300,38689869460746876731506730),(301,16980295766),(303,576523978181894170),(311,828762948696924295),(320,103371644061172647355605014),(325,87971467477131),(326,227808473205825071900833038350),(328,453139858034552657618440110166),(330,8458081755156015649691427482067026),(331,842269348727054478),(332,103372086837123639960854550),(333,4612231017760148676664),(336,172627285393450),(337,172627285393434),(338,172627285327898),(344,1062978720112394410),(350,851282596235452572),(351,824254950485975175),(352,34760011924705551143452694),(356,1558330689328922698),(357,15975709130773181620266),(360,454635022720153215127120197213664087130129),(370,1121529364296507506),(371,14794739153262386675778),(373,3948013091778682134542),(382,5050916745209249165889712244211912),(383,235851083202582),(384,576942627560785165049297748106),(385,138552827453526),(387,623991300635076561630015447122),(389,38991067785366575807610902),(391,8523413693231168536710),(392,138548666703896),(394,827014676888993628745944915982),(397,6899906536318566621334),(398,138553901195366),(399,3837386685927465205798),(401,1121528813870252208),(402,1139543211507310793),(405,8486484144393913065499),(412,463044889506038158310771900554),(413,122105197386626057571155993),(420,1049465171377447046),(421,8043721780623295242378),(433,9298244509318241452204),(434,75264635363083714307678375),(440,98967590625448),(442,846824135369770964982606520366),(448,16712081617),(449,96725208519585828392861710),(456,8634058125027579117706),(463,10478165015062468829203),(465,64684873977778947734225030),(469,72846267097939447437975686),(475,5111783787408652625982233968566452),(485,12470404365078758055954),(488,118210050654355),(495,120410416005259),(497,13466420430076284846086),(503,132505983910064),(509,13651113095330943262770),(520,16711868620),(524,1121523315976560841),(534,131957033582760),(538,130872972157224902868721678),(540,4612194984015260221469),(547,136128400889713847613745612530154444308486),(549,932341339932147846),(550,16913399937),(554,986388935453491335),(555,163425616307353245215308726278),(558,4243192539750297124886),(561,163425615864559321056148537350),(569,76473745650164369345388712),(570,1053941280395296874),(571,129204361674891),(573,15705358563),(574,16242229475),(575,16242262243),(577,297137347494716228791800496162),(587,990912324880195659),(600,136903157612701),(603,126456051843135),(604,96218006102151),(605,247605539200129040543652315146),(606,13282196226605859799080),(610,1044962122311319758),(615,623996742093032377854448730280),(616,9150666051479267508390),(627,810744701695393960),(628,4612231017210325475353),(638,792729752087707787),(639,13429788193594314162220),(680,1040455771153162409),(684,62266653421680964301078556),(685,921139219441970303187357696050),(686,918844286824349742),(689,136355885498548),(690,138554908754100),(691,100066027626524),(720,1080962878159519856),(732,14351864145614343323654),(733,8486466158039661658246),(734,111829881506892948957519927),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,1657393389933256784),(740,3449191),(743,3547451),(745,539769061058762446553242501160),(747,599227965676834873488524402834),(748,284758551601733291994249576486),(750,8633913946059842347066),(751,3547417),(752,9335174030110903369933),(753,3350811),(754,98967926169768),(755,3514653),(756,3547421),(757,108203104088588605979025455),(758,837768498281513018),(760,96218006110347),(762,3285287),(763,3350823),(766,1035941725024346255),(767,3219763),(773,3547439),(775,14647165200672710262850),(777,101716571013289),(778,91282533493058972573622286),(782,8855491099955487432747),(784,3547447),(785,100616455323795),(786,981883686357368922),(789,136905372541104),(790,1711436585998639196),(791,1035908187906162790),(797,576522881690370110),(798,6862977020473640075402),(800,14942313105852063088706),(801,1089951383434608754),(802,1080944184179867760),(803,702641815480746012),(804,15052993570294320398402),(805,940910601334199779887437021270),(806,69521167673662056447795350),(807,1116972981198831736),(809,3023183),(812,38689574240771459292577806),(813,3514703),(815,119858981978175),(816,3187027),(819,3383639),(821,3449175),(823,3514711),(826,3416411),(829,3514715),(831,1053922586415644778),(835,103916131229862),(836,1139543212648169648),(839,2941263),(840,21475762238),(844,3383659),(845,14832853192),(852,64685206127272410331078795),(854,4612208498113818263615),(855,968376736504209471),(856,9298212957725321977899),(861,35063091988392191936053318),(862,3449203),(867,13761568335255637671942),(869,309521584070648513799190470694),(873,138550679928895),(876,1121528813870399686),(877,100949254004974105169363023),(879,3416445),(886,98967590600871),(888,102816014876718),(889,96217603424391),(890,1040449725651345550),(906,684627416971264024),(934,783706608773414958),(935,819735405792378934),(937,837749804301860922),(939,927821796849270862),(943,981864992377716826),(949,16308879423),(951,98968060395688),(953,34760417753075173089165326),(955,1135006073687965820),(998,1540364127829712963),(1046,196819561537603),(1048,113813011112078),(1050,4722834913862317703206),(1053,3547457),(1054,3449209),(1056,3088753),(1058,12215238719),(1059,38689574245281106435366974),(1064,76473708761179823500034248),(1065,10268885134),(1069,1085497266528559277),(1071,3481959),(1072,1914121657766395974),(1073,16175038609),(1075,116562125701262),(1076,9150512881256066572303),(1077,3210102807980673679430),(1081,1058448728514674830),(1084,118209782366271),(1085,12765628834750780792858),(1086,101167352135703),(1087,12483739711),(1090,12483674175),(1091,11745280145),(1092,118209782169742),(1093,1396182408629731366),(1096,132506722082992),(1099,12322888959833724805134),(1101,2629947),(1102,1657386792259280913),(1104,20871364664),(1105,1044962122311065775),(1106,113811198836890),(1109,819733752497750062),(1110,9297816617319285096494),(1112,21475885115),(1113,3481935),(1115,21476352062),(1116,3449143),(1119,3383643),(1120,3416379),(1123,1134987379708313724),(1124,111230326070596813047300186),(1125,927840490828922958),(1127,139102113759385),(1128,16980353224),(1129,981863339888590894),(1130,69521167655635010467184703),(1131,4722929499351238279224),(1133,100065222320144),(1134,4908922549543368172693782652207118),(1135,116562259992776),(1138,279253966913945622),(1140,3088727),(1143,2810191),(1145,100616790794378),(1146,1040432131183337622),(1147,29059186750),(1149,113811198787734),(1150,113811266068650),(1151,2819502548305685706285523610517510),(1152,27918336062),(1153,12550611091),(1154,28723642430),(1155,120409073827982),(1156,78624410157102),(1158,102814740168794),(1159,96217603424395),(1160,102816082477195),(1161,16108036281),(1162,118209245298823),(1164,1089990971020664967),(1166,3383631),(1167,3357699279667662995482),(1168,4243165518152533065754),(1169,9298280537558256320614),(1170,136353804197974),(1172,2941271),(1175,1040432130981970062),(1176,2454431560583041301546289728946210),(1177,8929260079443331440723),(1178,102816149790859),(1179,932347939015483531),(1180,986388935453499547),(1181,102816686727315),(1182,842274297670213779),(1183,968376736571383955),(1184,3481969),(1187,4908912641489139218137072927146134),(1192,132502963200105),(1193,76171219020309195453202601),(1194,833263249520951440),(1196,13355929156955920621615),(1197,113812742193233),(1199,381132867843024945416319464148066944294922),(1200,968374534997622918),(1201,2170465435547780508135207559380998),(1203,34760417753075173089165338),(1204,3416435),(1205,8633778846318163615771),(1207,16242204859),(1208,936862533691826311),(1209,118209849516192),(1210,127008760782983),(1212,1053944579265749130),(1213,1508739963184005134),(1218,34760565381073157853954070),(1221,10334953487),(1222,1562783158712483878),(1223,1414193508872806426),(1228,1058466322915647630),(1229,28455206974),(1230,8043618171438351753274),(1231,3481963),(1233,103915594293390),(1234,114363102093451),(1235,3416427),(1236,9298244509316563935374),(1237,824256600088952967),(1239,576949579437753854169768378502),(1240,113809252540462),(1241,1711436585461702748),(1242,3023191),(1244,986403780873633931),(1247,14832722120),(1248,114363102478511),(1249,1080963428250878096),(1250,9150670557827942711496),(1251,1761484),(1252,14765654173),(1254,2040012),(1255,136351858401432),(1256,175930450862136),(1257,14228791503),(1260,113813011087535),(1261,132505044336838),(1263,1035929630799093894),(1264,69520134534379144305860742),(1266,132505916407961),(1269,16174973137),(1272,1094477526070509718),(1275,136905573728361),(1277,8486484108109022879815),(1292,10335953035),(1296,101167352160403),(1298,2028466290842674116885172300431366),(1301,13356005721448725102666),(1303,1671321),(1304,124806851911818),(1305,32342381650910976496230442),(1306,1646745),(1308,74962256293718160435437736),(1310,1035925232752582790),(1311,113809789468811),(1317,1544791853705740326),(1318,100949475365900790123339790),(1319,8486466158589753508040),(1320,3039579),(1321,118209782218815),(1322,6899915548466227757198),(1323,13208413754460270772294),(1324,824256049930616982),(1325,116010826260627),(1326,1085468127255666827),(1329,8560329705974331457736),(1335,4746653365566915461932287771361414),(1337,118209178165311),(1338,14295892128),(1340,102816619479187),(1341,1121528814205984976),(1342,73450729886136376067539078),(1343,102815545647238),(1345,29059186744),(1346,842264949606695046),(1347,117659958689855),(1348,128457260727661745998151750),(1349,69521130771167260804972683),(1352,24361566270),(1353,4746653365566915466453483746058440),(1354,579425459663930110651060027592),(1355,824254399454986286),(1357,4612231017210325696541),(1361,34760602292582301121044559),(1362,69521167570066619963170950),(1363,14765260881),(1364,100616052523143),(1365,100615448510550),(1367,27808651550416138681237526),(1368,6899865976430840930350),(1369,594267742928275589939755794544),(1370,12619077196526933065735),(1372,1139547610493149365),(1373,127008761258150),(1375,132505916833952),(1376,131953073193023),(1377,12618090917005437362255),(1380,13577380161131920351249),(1381,1089998116705755302),(1382,136904767873081),(1383,8929061901822569136274),(1384,1089998115900416135),(1385,8929174493463661822102),(1387,842273746773524627),(1388,797232803033186448),(1389,117109666349102),(1390,132506990280785),(1391,1135039612953878729),(1392,1914087023150121030),(1393,1540294300586926102),(1394,1035945575999725770),(1395,9187564044322335940742),(1396,921139219441970303187357958226),(1397,114363102224523),(1398,842258351731556380),(1399,297140974714950986839901093940),(1401,9298244509318241714379),(1403,1085496714558021774),(1405,100617260572735),(1407,968374536943911051),(1410,13208332681419164295238),(1412,133055538421906),(1415,599232500292500697545736077446),(1417,4722888963654916128830),(1420,1540294300586926150),(1421,100616052621459),(1423,74962293182692814099144904),(1425,139104932724896),(1426,9298280542513306992820),(1427,4612231017210392862776),(1428,73146875099735434166681735),(1429,2974031),(1430,532376786146502467953674535046),(1431,10537353366),(1433,13577380161132188786705),(1434,114857103268174190911127606),(1435,14832697501),(1436,1085463729074946190),(1437,968373985577353270),(1438,8486322025257252274310),(1439,8633913992245169733770),(1440,136905372819688),(1441,10537353358),(1442,12550643854),(1443,114363102445743),(1444,70730204160208885702017159),(1445,842273196279382070),(1448,792729753094463643),(1449,13208386729564038815782),(1450,96768767614991),(1451,76473708761179823164465352),(1454,1693423836756607001),(1456,102266795712559),(1457,8633913992245169840270),(1458,8486470663288824971407),(1461,1040432681274695830),(1462,788210208669253766),(1463,1085468127255675049),(1464,824254949881995402),(1465,9298194954321929101383),(1466,1040455773166624934),(1468,74962293209700666021634215),(1469,100616052646035),(1470,8633995072432229269654),(1471,108208048433037489554079782),(1472,11437499272096421175334),(1473,8486466158036507517062),(1474,936862535705018507),(1475,133602945056915),(1478,16242204843),(1482,10738180177),(1483,828762948294213779),(1484,101167352037514),(1486,1089999768187879590),(1487,1121528813870399654),(1490,100616052621465),(1491,828762948495360138),(1492,824254949210833034),(1493,1121523863249158325),(1494,6789226069126523469958),(1495,54408119017795615619891334),(1496,1116991675178483832),(1498,616566683636709930837038432400),(1501,13355924648408021327914),(1503,1094498968359288949),(1504,1058442681200779430),(1505,13651113095330339184727),(1507,1121521114201645228),(1508,842273747646120104),(1509,4422077857296362573309615776284807),(1513,9150675031733708955702),(1514,101167351849095),(1517,1040432681274720431),(1518,1040449723772100783),(1522,136903896195275),(1523,8633913996085943459883),(1524,1035926881885814886),(1526,16644964481),(1528,842274297670393994),(1529,842274297670402223),(1530,133055269986450),(1534,6863017558368784269427),(1535,96218006110353),(1536,986402681496125579),(1537,1121530463808970936),(1538,8892294512816187367510),(1541,113811198754843),(1543,10067492891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42205ec5b10fc5 0x106c00f41398776 0x169c167401f85ca 0x3f404a813082c3) (w 0x1ddc2c1847b103e 0xbd418880270422 0x16c4181831d017a 0x1ef4358802a812b)) (q (w 0x1d242c18587103e 0x2f42d8809503ca 0x129426585730aee 0x29ec1f7852115ca) (w 0x26fc4e68b3706ce 0xb942d3841f0846 0x1054013801f088a 0x1a6a015c01f08ca))) (q (q (w 0x7e00f802b083e 0x7a015c0db0615 0x1faa04ac2e50af6 0x178207ec333062a) (w 0x2e345da41838762 0x25bc187418783ce 0x6fc05b81e7057e 0x2b2a05bc19516d6)) (q (w 0x62656881990612 0x6540298187125d 0x6660d780b0830f 0x67e147824d1805) (w 0x2bca0f3c2830675 0x142442d42158b02 0x29ec0f88322842f 0x6960d2848283e3)))) (q (q (q (w 0x2ce2128c10f01d9 0x4427e42cd8106 0xc26161800085af 0x2e9a18ac35b0695) (w 0x38c072893d1222 0xc8601785d6863b 0xc9e29a8a510251 0x1761c6806b00b9)) (q (w 0x9cc0c9823b02c5 0x23a42b7406b84ea 0x3fa19dcae30a8e 0x2b0a19ec6690cea) (w 0x128a1a1c89711de 0x65c5424345832a 0xd4614b814a8697 0xd562c58b49052d))) (q (q (w 0x3020f8c3ad03e1 0x2a121adc3d9019e 0xccc03e43618326 0xc86190827486d3) (w 0xdae0f082450975 0xc86078811b0641 0x4a21b9ca5300d1 0x15f440c43778786)) (q (w 0xdee23f84c486f3 0x12c21bec4bf1682 0x2744e683b102a2 0xc41a4437f889a) (w 0xaa1c2c8670296 0xacc098821f04fa 0x86c56c827503da 0xe1404785fd027e))))) (q (q (q (q (w 0x106c08380210f7a 0x218c1bf84230622 0xd7c2928a7b08ce 0xcfc57984cb0aee) (w 0x9c1e189cd0762 0x7c20a830317ca 0x258a098c09d089a 0x7940c080d5048a)) (q (w 0x1384571852f0a6a 0x19ac35e8b47091e 0xbc417d885f133e 0x4a448f86790cee) (w 0x248c1e184710262 0x207c5798027094a 0x169c196833f17ca 0x1054181850f003e))) (q (q (w 0x27341d884230622 0x113440687d1013a 0x15e40ba85648263 0x7c419189550436) (w 0x4c452789c1097e 0x7c295846710c6 0x27341d8841f082a 0xbf2098c44d013a)) (q (w 0x10540988abf06ba 0x27341d8841b083e 0x207a098c44d013a 0x8423887bd0b16) (w 0x2dcc2528921060e 0x29ec29083c3102e 0x111434d8367004e 0x1054181841f003e)))) (q (q (q (w 0x113404e89cd0762 0xc7a0c0c13106fe 0x110c0bd80270786 0x20c02783dd041e) (w 0x284033821b0022 0xdb425284cb03de 0x14ac290804d0a4a 0x1054181841b003e)) (q (w 0x2744e683b108da 0x2d440f2404d889a 0x41c1528959036e 0x1a3422185cf134e) (w 0xc1c24683bb0d2a 0x11b42d384a50a3a 0x16343de84710762 0x140c40f8aa3004e))) (q (q (w 0x13b4226801f139a 0x10541818b73009a 0x2f40c08817013a 0x792027c37f0262) (w 0x256413c87a7174e 0x173c4d38161131e 0x169c34a868d1076 0x6c410d40678f7a)) (q (w 0x124c0bd820f006a 0x4740ee88c700ce 0x554090813d0276 0x2a8c0138471020e) (w 0x7c20a8303103e 0x4c405e809d089a 0x584566852e806b 0x19c4334883b12d2)))))) (q (q (q (q (q (w 0xd422183bb01ae 0x9c2c6804f1122 0x142c40f8aa308e2 0xc3402684ed0a06) (w 0x107c00f881716e6 0x2f41bf84150606 0xec40c0846d0262 0xdf4226809d139a)) (q (w 0x1054226801f0a56 0x13fa01ac131013a 0x784023804d87c6 0x269c55a84db09c2) (w 0x1a4c346865b0cde 0xc1c246809f078e 0x207c2388521094a 0x1dd41a9850f003e))) (q (q (w 0x205c19680bd0fa2 0xd41af8a7b16e6 0xc0c22689cd0762 0x13e098809d082a) (w 0x259c010858b0f79 0x205c0278589004e 0xd4196835f14f6 0x7c1bf8131017a)) (q (w 0x27341d884150606 0x2e6200fc44d013a 0xd04045857715ce 0x2d1c4ed838f15e6) (w 0x16c400f40218762 0x4c0078bae803f 0x7a013caf7001f 0x85c10d40358afa)))) (q (q (q (w 0x19e2c0801e809f 0x276101857b1739 0x5dc10b85630b45 0x27404fc21b0af6) (w 0x141c29285210986 0xbbc18286f502da 0x103c209885111a2 0x7c20a8bed075a)) (q (w 0x2862da87ba813b 0x208205ec5b5104d 0x8c43db41318b6e 0x1eda0b0c5b70ff6) (w 0x5843fd87430222 0x132454a41618b6e 0x149419185270a0e 0x15ec098416d8d12))) (q (q (w 0x7a0d8c3c30303 0x107c5f641ef8afe 0x86e2da881c83e3 0xc92118c5b51761) (w 0xa9600f81f103de 0x23c41d860b0705 0x16d44138b190ce2 0x276c17881ef007e)) (q (w 0x741d6838d00da 0x7c2bd8581013a 0x293c0c182ee85f7 0x7a17ec3ad0836) (w 0xa9417e43038af6 0xbee17d801f013a 0x20642c082eb0f6d 0x27043a181e50afa))))) (q (q (q (q (w 0x1fec1c6806d02a2 0x106c46f8b230b6e 0x7c2d382fb17da 0x16e2175c1ef054a) (w 0x1b14037807301aa 0x19ac57481fb15c6 0x1a8c34e83e70c16 0xf0c29784e103fe)) (q (w 0x354011804c80df 0x3fc1ab81bb0386 0x136c2708ae31632 0x1b044cf866f0cf6) (w 0x168a011c3c30d7e 0x14842b984cb009e 0x7c1d3850702da 0x302a026c1ef013a))) (q (q (w 0xbc4031891f0062 0x2d5c549404f968e 0x7c5f683ad006a 0xbac0f782a5013a) (w 0xcb41e1804e80e7 0x27400f82eb04b6 0x234c1808b468377 0x16042bb89790376)) (q (w 0x5b4026852103ee 0x2a2c0f7836f012a 0xd415289bf013a 0x1cc4e6835f003e) (w 0x160430e404d85d6 0x794011806f012b 0x1c2c3e587690b22 0xf0c238804f1032)))) (q (q (q (w 0x204439388190262 0x15ec02687ed0ff6 0x27400f85a7006a 0x16d4175832d03de) (w 0x237c03984230b6e 0x8e03982a50836 0x4440a885b50e8d 0x2841e1891f009b)) (q (w 0x2f2027c067003a 0xbc4027806f8af6 0x1541d6838f14ea 0xd41a78bed007e) (w 0x27400f82ed0836 0x13e175832d03de 0x130c00f809f0a49 0x128a039cbed0a42))) (q (q (w 0x247c17883910406 0x11fc05e83c3009a 0x16042bd801d0142 0xd7c1a0852500e6) (w 0x28bc46789bf006a 0x2fb401f8425075a 0x7bc152809d003e 0x13c01182eb065a)) (q (w 0x23f4510819a806b 0x16040bb81dd043a 0x27e2be857b08fe 0x1eda0b6c1b912d5) (w 0x5b43fc419b8b6e 0x180c46081b90546 0x794060821f03fa 0x33c47e813d027e))))))) (q (q (q (q (q (q (w 0x540f482bb03da 0x5ec0b185a3013e 0x128c2b98913098e 0x1b41c389750932) (w 0x15f423f84230b4e 0x7bc027857b07b2 0x66c1a0835f013a 0x8c17589cd0306)) (q (w 0x5600f8581006a 0x247a04fc5b70e85 0x1fea067c3c30222 0x272404f416d8b6e) (w 0x219c178816d019e 0x60c098819b002a 0xbac19681ef139a 0x15ec01a804f0046))) (q (q (w 0x27400f8581003a 0xa9446f401588da 0x26fc00a4023809e 0x5615282eb0046) (w 0x5b2011c5b70e4d 0x16dc3f640358afe 0x2760aa8014809f 0x2c8a067c3af0029)) (q (w 0x2fb4067801f013a 0x2744318014813b 0x15fc04e832511a2 0x19ec43d4015803e) (w 0x13b4544866c813b 0x11c417a8aa31586 0x5b61e48128819f 0x5ec095868f091d)))) (q (q (q (w 0x60e105820900da 0x196c2478b550255 0x2eec34e86a10b92 0x273410d41bb88e2) (w 0x6ee19981ba8387 0x7a600a89cd0079 0x11c40dd81b70305 0xb9405e41838666)) (q (w 0x16d44e68814817b 0x60c4e6803e8377 0x15fc2bd81c3017a 0x7a41c9801f0afa) (w 0x8a401541838762 0x16d40bf87a50e56 0x21ac17884a316f2 0x271c517801d0786))) (q (q (w 0x12fc01f80a10666 0x11fc0e180bd0376 0x15f42bf857b0306 0x148c25281e90b02) (w 0xae1d88393003e 0x131443582f50375 0x2f423f83c30666 0x15fc2bd801d007e)) (q (w 0x15f44e381c30b02 0xe4c00a801f007a 0xac28f83810762 0x54295837a8057) (w 0xe044e3851b00de 0xec4015801f0a02 0x2f4551892480df 0xfc03781bb0606))))) (q (q (q (q (w 0x70c1c089c70afe 0xac276850103d2 0x4aa015c3b1003e 0x169c2da886912f6) (w 0xbd40dd84a302f6 0x24941e1886b05e2 0x11fc2bf803f0666 0x106c0f4857d0386)) (q (w 0xe4c00a801f081e 0xac0f283b90762 0x15ec4f580bd0b4e 0x36c3d2402b803e) (w 0x282037c5b50e56 0x19d4094804d0b02 0xccc0158a750cd2 0x2f41e181c303d2))) (q (q (w 0xfc20789250606 0x7c176857d0afe 0x263409441838836 0x1604050804d0382) (w 0x128c0bd819503ca 0x2c640dd806f05e2 0xf0c0c18ac315c6 0xccc18180bd08fe)) (q (w 0x24940e1857f007e 0x107453a81e90afa 0x169c176840f0836 0x1ca037c02b003e) (w 0x1ce01581f710c6 0x1a1c2d182530499 0x226c1674183832a 0x169c2da87a5131e)))) (q (q (q (w 0x60c0a980a102fe 0x1cc0f282110462 0x169c29285210366 0xac236801f0b02) (w 0x271c19484c480e7 0x134039418385de 0x60c22c850708da 0x284015806f002a)) (q (w 0x7c2bf803f0b02 0x6ec0678924809b 0x13442882e90826 0x15fc10d847f007e) (w 0x1bc015801f0afa 0xf600a803d017a 0x9f4167403f939a 0xa62026c7230f3a))) (q (q (w 0x20ec335804d10fa 0xcac094867d0cee 0x24cc19982b90496 0x2fa43fb880f0f66) (w 0x5400f85a70fb2 0x1a1c4c7879e809b 0x19c4088817b0b9e 0x2b0c3da8741063e)) (q (w 0x1be17a80cf0786 0x9f406882730f35 0x20ec33782cf0202 0x11c424686950d26) (w 0xbd403787f90e42 0x92c00f82b90b4e 0x123c494829880df 0x1a1c139817b01a2)))))) (q (q (q (q (q (w 0x8a418540738496 0x1cc3cb80db04fa 0x1c743d583c308e2 0x5403787d50fb6) (w 0x11d4067862480df 0x85c026806f1196 0x6cc2b985770b46 0x141c2928521094a)) (q (w 0x11fc01f806108b2 0x16042be857f003a 0x2f401e84150846 0xc0c0158015003e) (w 0xe4c0d880d28057 0xac5f68415009e 0x7040b0403d803e 0x109c0a880670336))) (q (q (w 0x1c2a01fc02b0666 0xecc01e80770b6e 0xbbc22c803f08da 0xac0f88bed0836) (w 0x15dc451403d803e 0x16dc40887a116d6 0x2b0c06880db007f 0x3fc33b866b15c6)) (q (w 0x13c098847f0786 0x2fb42118023082a 0xf40f2857b0056 0xccc269801f0b4e) (w 0x1604088819a807b 0xac00f8151013e 0x4ac0368146809b 0x1164026846d0726)))) (q (q (q (w 0x7c45f6841b05de 0x4a4083801f0056 0x19b433488b30cea 0xc0c09883c3021a) (w 0x2fb420a804f0666 0x1b4607404d8056 0xfc030c77312ce 0x11fc02680d101b6)) (q (w 0x105402783030262 0xac5f684230046 0x11b201fc33309a6 0x4a2026c1550266) (w 0x272433a809f088e 0x7ec1c9839b0c06 0x11641a985a70432 0x106c0f882ef003e))) (q (q (w 0x25403b802b17da 0x1da43e588070e16 0x35406c804d0b6e 0xbbc22c84230046) (w 0x134c00f81f10836 0xfc0f2803d0666 0x105402783c30b4e 0x66a011c02b17da)) (q (w 0xfc0f281c100ce 0x1c2a01ec02b0b4e 0xf42db804d008a 0x8c08686710c16) (w 0x116420a804f0786 0x7c45f6841b05de 0xfc0f2801f0056 0x7c01581810b4e))))) (q (q (q (q (w 0x8e00f802b006a 0x5600a85b70fb9 0x8c00f85b706f1 0x1eca00ac02b002a) (w 0x9e4000401f8b02 0x2b43c94023802a 0x1eba015c6150f66 0x42201ac7b90582)) (q (w 0x214600403d8786 0x11600a8098807f 0x792026c01505a5 0xb14022404f908a) (w 0x1be00a890480cf 0x2c4a04ac66f0211 0x19bc037409f802a 0x2b600a89008143))) (q (q (w 0x1fca05ec0fd0255 0x23dc32e40cf82be 0x28d459b89e481fb 0x23604683548263) (w 0x262099c24f1755 0x4c20b0c015150e 0x1594601413182ae 0xadc15a84e682af)) (q (w 0xb0c03487928303 0x19220cdc1530307 0x1e820d8c399072a 0x6ee1c983ad018a) (w 0x112416c8285006d 0x70e17f8904806f 0x2a0c36141e985ea 0x1684127827283df)))) (q (q (q (w 0x30a0f8c18d1792 0x57c41241fb8326 0x11241e1836882bf 0x16343ee87fb05ea) (w 0x52c47d87ed00da 0x162c40c815f0d5e 0x1d0c0fd85871042 0x65440881f1056e)) (q (w 0x2aca0afc581104a 0x64c0e482b304ce 0x8140a541f182be 0x6340f88bc90566) (w 0x57e0c980c302be 0x82430981ed0b41 0xccc03041f1849e 0xccc238832680c3))) (q (q (w 0x1f7440881071032 0x5f4497814b10e6 0x87c11d86450112 0x16343fd83c31222) (w 0x27c441086af0fda 0x7ee0af827702be 0x8ec15586f30c89 0x57c0fd82771222)) (q (w 0x24ba0afc0150132 0x24d432241fb92ea 0x7f60af80e901de 0x8720ffc5a1035e) (w 0x744029820f00f6 0x82e074815e80f7 0x5c40e880510565 0x57c13480290416)))))))) (q (q (q (q (q (q (q (w 0x5d403d4029849e 0x144479820e80a3 0x57c13581ff0052 0x7c40a082b28053) (w 0x57c134826b14aa 0xa601481c902ee 0x83c13680c30565 0x1914041815f057e)) (q (w 0x57c15f8029016a 0x87450c8ba880a3 0x6340fe820303da 0x14415382a904e2) (w 0x23ca014c02902be 0xa60af802903a2 0x14658c83c30679 0x1f2203dca9109c1))) (q (q (w 0x2d616e82e109b6 0x2c9202ac0550629 0x30e119823d085a 0x8240afc2110edd) (w 0x2da0b8c23316de 0x8f43b780c3082a 0x74413481710466 0x8ec0b340b784da)) (q (w 0x8843e940c381de 0x1f543ef87db0fb2 0xf617a803c83db 0x1fe20b8c1d102e1) (w 0x7f63fe81f187f6 0x1e243c389850f05 0x4320ffc78d0f02 0x7b406781e91266)))) (q (q (q (w 0xb1c064866b0d7a 0xbbc4dc802103fe 0x34410f841b002a 0x132411d8bf5023e) (w 0x2c1a4826d02e2 0x2c94061858b01e6 0x8f4134823302ae 0x74410740218b02)) (q (w 0x30a042c085019f 0x20c1074105820a 0x26d444e415783a2 0x1f643838ae302e3) (w 0x1c220ffc8130fee 0x217c44e848d08e2 0xa0417a866d1282 0x1f544c287da8417))) (q (q (w 0x5c414c420b8416 0x82c3ef87fd0e1a 0xf0c0fe417183fe 0x160459241fd8a66) (w 0x7fe0ff88108417 0x81c0d98581016d 0x2de061826d03a2 0x8cc10584a502e1)) (q (w 0x414061811f1432 0x87c11e80d104d2 0x1f7416381e882e3 0x540b880290f16) (w 0x8cc10584a503fe 0x414061811f1432 0x8f406882690042 0x41423f800b061e))))) (q (q (q (q (w 0x8f413680c301e6 0x1dc05b878082e3 0x1aac48e812b00da 0x1c0c199889d073a) (w 0x1fac3f687d30fca 0x286410584a502e2 0x9a4119823d020a 0x30c08f80f30042)) (q (w 0x1462010c58d0b16 0xe7409a40b7802a 0x41618c81a48187 0xa3c11b855f0171) (w 0x2c4ba863c8173 0x3da095c195061e 0x3de01881d1165a 0x83449b81f302c5))) (q (q (w 0x16043bd4171811e 0x26c45e541a58586 0x47c08d8a970e9a 0x1de4161877b0246) (w 0x22c4f089b083d3 0x1b2c3c7408b8296 0x6b41b18b250f16 0x6744ef817502e6)) (q (w 0x1e343c8817b147a 0x1dec2c587890b0e 0x1e3a0cec7870586 0x9e419d855d083e) (w 0x1e343c885a704e2 0x3442c687830b0e 0x16ec0ce83410f02 0x2a5c07489b101e6)))) (q (q (q (w 0xb0c3bd808b01de 0x67410f845c833b 0x22c06880f30f02 0x161c3c6878708e2) (w 0x16343c1858b0f12 0xcea045c2c30ef6 0x1e0438b878f0512 0x222406880e50042)) (q (w 0x8ec0b389b1147e 0x59e161877b0b4e 0x2a6c0688b2f0e61 0x1e442d382890676) (w 0x2b6c1ad419d8f1a 0x6743c7828f02a2 0x21e43c087830b4e 0x9cc3a681450e2e))) (q (q (w 0x6240b38afb147e 0x1e342c687830116 0x1e44161877b0b0e 0x15744e98b84835b) (w 0x6743c7841915b6 0x6b40748a971362 0x21e43c08afb0e2e 0x1e0c045818902ce)) (q (w 0x162c2c6878d08fe 0xb0c3bd85a70b0e 0x1dfc0d281e90f22 0x22e16382c50ef2) (w 0x23ec488808d1695 0x268c10e41678b1a 0x3ac0b0419d8566 0xbc407b82c10e9e)))))) (q (q (q (q (q (w 0x27045a38971065a 0x54439984490376 0x1e6c0b380d10336 0x16042c687a30f4e) (w 0x22ac2c5879f0b0e 0xb0c3c987970306 0x3ae04581f7058a 0x20607980811751)) (q (w 0x18a07bcb47011e 0x2cfc05d819510f2 0x59e04781250286 0x23608d808d16d9) (w 0x3dc47d89a502ce 0x2d1c093808f084e 0xc6c0be416789a6 0x60e47d890d0326))) (q (q (w 0x60c59f89390f5d 0x23c16188fb134a 0x134c0b380810307 0x2ea2040cb47011e) (w 0x23c0c187f9007e 0x21cc0c9890c82cf 0x26645d487af11f6 0x23c16181670206)) (q (w 0x6961b0887282cf 0x2ec43c88f500c5 0x23ec0d281250286 0x49c04781031752) (w 0xda031c427168e 0x19f400c883b0bd2 0x46c39280ed16da 0x244447d8853020e)))) (q (q (q (w 0x20143b287c901ee 0x169c16180630f6a 0x59c4e0832d011e 0x2ea40d240638102) (w 0x18c38486fd0206 0x18e04782c30102 0x2ea404381d5125d 0x592040c08f01e6)) (q (w 0x24bc0c488f50176 0x522043c8fb011e 0x3b6047808108d6 0x47405d887914dd) (w 0x23c5d488fb16da 0x8740d7826e81ef 0x83459f81c90556 0x2ea447d819302fa))) (q (q (w 0x2ec47a4103811e 0x23ec0818b6d01ee 0x1eda081c08f1752 0x672062c7b5018a) (w 0x74404280a704da 0x2164888171023e 0x3b40818011018a 0xb0c0318393075a)) (q (w 0x18e045808f01d6 0x216008808f0109 0x199c00e82f10271 0x2bfc4ec844301a2) (w 0x4841a383df0d56 0x1ed43db899d0b8e 0xb0c1c983ad010a 0x31622280eb0116))))) (q (q (q (q (w 0x60c57580f30745 0x3ac00580c5168e 0x60a062c08b011e 0x3145d48103075a) (w 0x316045808f01d6 0x2040d285891339 0xb0c0318449018a 0x49c045808f01d6)) (q (w 0xa2c08f873480c7 0x31604782c3114a 0xeb41d589a91515 0x1cd40e88085125e) (w 0x2ea404080c502a2 0x23c16180ef01e6 0x22c07580630b22 0x191c0c98296818b))) (q (q (w 0x54439a89110236 0x18c06288fb0292 0x22c075808f0586 0x23ec091808c80c7) (w 0x11540a1408d811e 0x5240a888fb0326 0x15f407b40c5811e 0x1ef42bd8087018a)) (q (w 0x902043c2c3011a 0x8742bd887902ee 0x29c49783ad0626 0x26943de89d91062) (w 0x244402c82d700ae 0x23ec043800b0022 0x1342008c08f0586 0x1660ca8191030e)))) (q (q (q (w 0x21e2538a4b15c5 0x5ec04389cd0f75 0xd1c1a0820f0f5e 0x1ecc2dd847100b6) (w 0x3bc06887b700b2 0x3cc00e808f1752 0x11fc16187b90f6a 0xc9435440598102)) (q (w 0x15ec02c83ad007e 0x2ea407982c30f7a 0x17201fc08f0022 0x24bc4d783ad042a) (w 0x24d40e880850422 0x20401f8b45023e 0x4407780f31752 0x22c04780eb00c6))) (q (q (w 0x15c4978b828023 0x3bc0798ba91432 0x22c0088887011e 0x46c19c401181d6) (w 0x22c07582c30f56 0x20d201fc14b0022 0x10e43ee8523094a 0x232c3f187d503ea)) (q (w 0x16042c684710e72 0xacc3ef8181049e 0x63410182050b0e 0x9e407585a702f6) (w 0x1eac045858b0fb6 0x1f6413b80110586 0x46c11d893b11ea 0x1eac01f80890eae))))))) (q (q (q (q (q (q (w 0x3ac04582c30022 0x443d5808b1222 0x33c3d5403f8586 0x3a43ab89090586) (w 0x7dc075803f01de 0x24a02cc0110116 0x19a425282950266 0xf0c2248ae300e6)) (q (w 0x11c43ea88cb0ab2 0x1f8c3ed858d1346 0x9ac2c0858b0566 0x1f6402c818d04da) (w 0x7442c3892f0fbe 0x3a43ab8909023e 0x1f4c01f80d101de 0x3ac00887ab0d5e))) (q (q (w 0x169c161808b03ee 0x9c401082748023 0xfe077814a8043 0x16e09180598112) (w 0x2a9202ec11f15d9 0x72c1664063801a 0x206146801080e7 0x278203ec07d0021)) (q (w 0x16b404d4085801a 0x22e16381f8810f 0x10d201cc5af0071 0x16cc051408d858e) (w 0x26e19089728127 0x1f92051c11b0bad 0x29e05e813513f6 0x1c143fd8a4d0fed)))) (q (q (q (w 0x162402a40bd8fca 0x7f449940558562 0x1eea024c04912d2 0x3fa062c71b0512) (w 0x6a452c40cf917e 0x24600a809081d7 0x3b65dd8b2b02b9 0x35a07bc21302bd)) (q (w 0x104c4e2410385ea 0x14d410f88f4824b 0x4d6295846f08fa 0x4343ce80db0e45) (w 0xbc53e41398206 0x2860508ae2805f 0x97a0a1c5451805 0x4404c415f802a))) (q (q (w 0x59e00a863a82cb 0x2b20b8c0151335 0x5418441778cea 0x60e1a982e682fb) (w 0x145a0c3c27d0e41 0x2d743904189802a 0x20420c6c0150ffe 0x20843fd88190442)) (q (w 0x2e34251419d8fda 0x6b614487128353 0x6be3da84710f65 0x12f20ddc1db0f3d) (w 0x244431741cb8d2e 0x54c07284b91206 0x7a6044862e83b7 0x24440a281490236))))) (q (q (q (q (w 0x2a6c2c0881683f3 0x9e40fc81510e7e 0x1e1c2c388131276 0xb0c3d984b7058e) (w 0x34c56e881083fb 0x205c0fa84490872 0x80c10285810566 0xa4c1478ad717d2)) (q (w 0x441e181fd102a 0x54439f86af0fd2 0x24ec13c823b03f2 0x161c409814b00da) (w 0x1e1c08d858b101e 0xb0c3d984b7058e 0x34c2c687f681a7 0xb1c3c389110c5e))) (q (q (w 0x7a069c2c30f66 0x17a401b88170586 0xccc094867d1076 0x1fdc499880f020e) (w 0x16c4f881a50296 0x34c00c81930112 0x7e438381510e7e 0x1d843e38803110e)) (q (w 0x1abc3f48011002a 0xb1c3c381db0e46 0x6625b82c30f66 0x7e1b7801502c9) (w 0x1fd44048bc30fcd 0x240202dc4870902 0x3459440498092 0x5960ba89c281a7)))) (q (q (q (w 0x69624d81b509a1 0x6d607480ef0c8d 0x2b3a043c1ad010d 0xc3c00680310166) (w 0x2a6a059cb8d0352 0x12fc0d4c7a502fe 0x441b785670086 0x1e3a0d6c2c5094a)) (q (w 0x76e398871709d2 0x12fc36e862d0f1d 0xe407f878b117e 0x1e2439883330892) (w 0xc41a88ad083f3 0x6541a2830f005a 0x112406786aa83fb 0x1e7c2b381ad0666))) (q (q (w 0xf0c23f81f903fa 0xfd4008836f0a56 0x1e8a067c2c5058e 0x6b6162887f0b0e) (w 0x9e406281430f6d 0x1b7416c89b30b32 0x2eec35186991076 0x6dc0e887b5133a)) (q (w 0x3940b48083125e 0x169c161842701de 0x11fc5c3846f0022 0x14f447a4143832a) (w 0x1ee20a1c47f0286 0xb0c0a184790b16 0x1dac3c64143835a 0x50e163814303ff)))))) (q (q (q (q (q (w 0x23d20ffc2c703fd 0xc42a88371046e 0xc3c09580c703f6 0xd140ca801106de) (w 0x81e00b8bdc8257 0x23d4105c2490bc9 0xb40188551041a 0x81c18780c703f6)) (q (w 0x50c0ff8195068a 0xb6008836f035a 0x441b7820703f9 0x298c56f878a8063) (w 0xdbc3c481f90072 0x1cc422487810786 0xc4442858b0b22 0x44163802d0a56))) (q (q (w 0x128c063830e8287 0x76a063c01106de 0x6b61638415082e 0x50a0edc58b0f11) (w 0xb42958031035a 0x50c4b788848287 0x4d20d6c02d0a56 0x169c00e83c303de)) (q (w 0x11fc23b8a3104f2 0x2240b441ef8a56 0x28c40f7887315ae 0x65410384771732) (w 0x14ac0a1847f035a 0x33c5314143805a 0x14ac23f836f02c2 0x1e8456f819b005a)))) (q (q (q (w 0x112403f88db00be 0x21142c5879f0ace 0x50c008859110fe 0x10540d440cf858a) (w 0x159c016819b019e 0xd42067c143058a 0x21fc42280cf0696 0x5fc46b40cf8286)) (q (w 0x169c07384150f4a 0xb406785670892 0x2cd2073c143058a 0x1e8445f86d90dba) (w 0x2abc01c80ff05e2 0x34407381610786 0x1e7c23f8333019e 0x21fc2b384490b16))) (q (q (w 0x44016852b0286 0x544034402d858a 0x33e016887f0073 0x161c073c47f0061) (w 0x22459f41438b16 0x25c37e417f82d2 0x5740d880750f6e 0x118c2f182f7026e)) (q (w 0x196c33d887b0226 0x2eec1de83c50d42 0x20c49781b71466 0x4ac237817f0082) (w 0x1ed40738333170e 0x1ec43a881950022 0x81c00e82c30f52 0x44e23c812a812f))))) (q (q (q (q (w 0x118c17b80d90211 0x19ec07f80fb066a 0x4d405486c10cde 0x2b441e18a3102d2) (w 0x1c6c08987b90062 0x25c23b8b9901c6 0x50c3a887a9003a 0x441618195040e)) (q (w 0x162c4424031824e 0x514068810c812f 0x19dc335811902a2 0x22143c083c301fe) (w 0x3ee0088333058e 0x1e3407d815106e5 0xb1c04b87890ed6 0x2cba018c031110a))) (q (q (w 0xb204bc8850232 0x2a5a018c0cf0062 0x5340a280cd0096 0x4640a88adb168a) (w 0x12e16385a7110a 0x51c2f880890ea5 0x3ee0448aa8819b 0x188c06681170ea6)) (q (w 0x12c0ca814302a2 0xb40678031088a 0x3ac105402d8586 0x834018cba704ee) (w 0x3bc0448193041e 0x45416181170ea6 0xfe01f8752819f 0xb0c01f80e90295)))) (q (q (q (w 0x5445bd403f819e 0xb0c01f80890ea6 0x20c5a1403f90fe 0xfe43f80cf007e) (w 0x2a9a067c0831689 0x111445986db02a2 0xccc0848aaf0cda 0x190c33f82f50786)) (q (w 0x34407480ef1556 0x161c2c58b2f0022 0x3ae01f80cf0232 0x7a201cc039007d) (w 0x3ac0a88b4516f6 0xb401f8039019e 0xbcc17b88fe8073 0x3a407782c10c5e))) (q (q (w 0x16642a6801901a2 0x22fc2f486dd073e 0x5e407f84f50cfa 0xc7422483330e46) (w 0x1cfc409880f1266 0x1fa43e388030ec2 0xb400885a7084e 0x162c2c386af0072)) (q (w 0x1f44c58aae807f 0x166c4a88490819f 0x1b7c2e4817b0406 0x195432b8ad70052) (w 0x1c340ae864300be 0x52c443806d0112 0x3ae00885a71222 0x43632b866b0201))))))))) (q (q (q (q (q (q (q (q (w 0x43436d839b05a1 0x3bc3218a190e1a 0x1db407580d101d2 0xccc06783c31012) (w 0xfc17a84490b0e 0x27dc24840eb8022 0x5ec1358545103a 0x1b7c10785990c5a)) (q (w 0x19a404181d110be 0x3bc084867f0cda 0xbd42d380d101d2 0x177c4af410d8022) (w 0xd0a089c1090ce2 0x44c06c8a250736 0xacc127835b07c2 0x2a411d8ad7040a))) (q (q (w 0x22438482790cfe 0x52c443806b00da 0xcbc19a810d1222 0x201440d83c3019e) (w 0xbd407587650f92 0x1abc01c8011084e 0x112401f858b0b0e 0x19429140a981f2)) (q (w 0x5ec5bf40658412 0x1a1c12782570c96 0x8cc31982b30dbe 0x13b40328c0505b2) (w 0x169c42f899f09b6 0x19635787ef08e2 0x169c032863705b1 0xa4199803f0b0e)))) (q (q (q (w 0x1abc3f5844900be 0x196008858b0b22 0x74415688f30521 0x12ea032c06501b3) (w 0x269c5dd84db09ee 0x4cc252848f0d1a 0x104119817b0566 0x1fc45d38c050042)) (q (w 0xa0c142893b17e6 0xa403282790512 0x112416382c300be 0x1fac008833308e2) (w 0x1fbc01f87e70b16 0x8635780d90b0e 0x1c7a032c15517fd 0x1abc381831d0042))) (q (q (w 0xf0c19980ce8043 0x36600887290e4a 0x1c4a075c1531749 0x6d206cc0d90892) (w 0x4207cc1450be2 0x2184336406180c2 0x4fc08481d1041e 0x3e403080d1036a)) (q (w 0x1d043a283c308e2 0x4417a80d90152 0xfc2c585870072 0x8439d40a981d6) (w 0x1abc01c80650152 0x1740da89aa8043 0x64c53f4065823e 0xbd416040a984ee))))) (q (q (q (q (w 0x190c1998aab01b3 0x2a406880ef0cfe 0x47c15780650892 0x162c01f80210236) (w 0x8601c80110b0e 0x124c0a782f502c1 0x217c1a8817b0066 0x1e7c0dd887b0cf2)) (q (w 0x1e7400887a30b16 0xe42b38449005a 0xb145a5811b020e 0x161c0108069027a) (w 0x10545e981a6807f 0x1840b08b650776 0x1e7c0dd83330296 0xfc2c387a30b16))) (q (q (w 0xb43ce801106de 0x842b38449058a 0x74459e403f8072 0x2e034813f0016) (w 0x1e8c06c8b3b02c1 0x162c3cf83330b0e 0x112401f80d10016 0x44010879d0ace)) (q (w 0x2e01c802d058a 0x3142a185450535 0x2e411b83bb0f76 0xbd400780cf006a) (w 0x2dc400e8a5d00e6 0x3cc072813b027e 0x21fc008842701a2 0x2e42c740218586)))) (q (q (q (w 0x20ec16c8853018a 0x243c083887b0cfa 0x20c52e8073001e 0x21fc00885a7084e) (w 0x2bba007c4d30586 0x78c18c84711262 0x16641f4824706b2 0x1b6c24984910b36)) (q (w 0x217c36e812d025e 0x19e445f85e91166 0xbd42d3887b0cfa 0x7460780358022) (w 0x2cfc0bd819311aa 0x1ea43a887b306de 0xfe26980110586 0x1ee42cc823f177d))) (q (q (w 0x19541dd83c30dbe 0x7417a815d00fa 0x1b404488d50ea6 0x169c010800f007e) (w 0x1cd443f87b306de 0x2c21382c3133a 0x4419980390b22 0x3e01684d308f6)) (q (w 0x1edc02f81550df9 0xb0c4ce8011001e 0x3e01c800b084e 0xa0c0b5810f0b81) (w 0xb6425584fb006e 0x2b24599839f03b2 0x54c37e871b073a 0x17a448e894102aa)))))) (q (q (q (q (q (w 0x1b9c36e86e51076 0x1ec43a880110b4e 0x5aa010c2c30f52 0x12a425586490aae) (w 0x20ec0f382d8806f 0x170c01b889d0d6e 0xde00885a70b82 0x76401b833504a1)) (q (w 0x179c32d867b073e 0x31201bc011073a 0xb64564827913ee 0x1c6c01b86390d6a) (w 0x440aa81530dfa 0xb0c3d487b10ea2 0x15142cd84fb09f2 0x1ecc2d380210b32))) (q (q (w 0x109c4ce8735005a 0x86161800b0072 0x75447982010061 0xcb410884eb172e) (w 0x11ac02885030a4a 0xc62c180b1139a 0x84428280550a49 0xa4c2f68027039a)) (q (w 0x7417a8031051e 0x11f42a387bb082a 0x1ecc00885830f72 0xe44ce887f005a) (w 0x1edc00787b5084e 0x86161800b0042 0x21e432680bf1611 0x441b7801701e6)))) (q (q (q (w 0x9c561801c804f 0x4421385830f72 0x199c161887f0f66 0x1ed401085990dba) (w 0x267401685a7001e 0xe400584270586 0x8658d80cc801f 0x2040bd806d16c5)) (q (w 0x160c3da8333006a 0x8408389210f72 0x267439a87a90ea2 0x7417a8039084e) (w 0x1ecc43f800f14a6 0x44161802d0016 0xf0c32687808017 0x3e008836f0776))) (q (q (w 0x2c3c3c085d903b5 0x2145ea821f02f6 0x52c007827304ea 0x13c008836f084e) (w 0x14ac44282c70f0e 0x9e19981da801f 0x1e0417a83c3019e 0x22143c3801114e6)) (q (w 0x2c16387310892 0x1840ed4031805a 0xc400780170f02 0xb1c442802d0f0e) (w 0x3e00581ff0016 0x2482018c00b03fd 0x26a01ac01105ea 0xc401a8781002e))))) (q (q (q (q (w 0x41c08d811f0e9a 0x13c3988449001e 0x221401682c70f0e 0x2464444400f8016) (w 0x1e040798063161e 0xb1c027801106de 0xc60ff852b110a 0x2c02784450095)) (q (w 0x36201ac00f058e 0xb1c3c380d1004e 0x4640ff80310022 0xb40058885001e) (w 0x3c04b8035084e 0x2d84111400b8016 0x9e3298ac8801f 0x16043fe800b1051))) (q (q (w 0xb616187b90b1a 0xb416a4035830a 0xb600a80351076 0x5c201ac173044d) (w 0x15ac00040379166 0x3844e74001802a 0x30a01cc1dd02de 0x3f40524027804e)) (q (w 0x12e00a88b0807f 0xb201dc4710075 0x15ec016404f8b0e 0x15600a818480a3) (w 0x5440e86590ffd 0x211c2c98b1280bf 0x2c4cd899f09b6 0xfa030c0150666)))) (q (q (q (w 0x17ec17c860f160a 0xccc03d81c708ae 0xfe00a80c90b92 0x11c02f83930249) (w 0xf0c1e087f1007e 0x13d427b80610792 0xec26d882309da 0xccc4cd807b133e)) (q (w 0x11c441587ff0016 0x162c40e85810b1a 0x1f3c40a8587005a 0x1f840fb829f1016) (w 0x3a447a8015003e 0x193c16287a50476 0x5404c80890106 0xfe00587bc8077))) (q (q (w 0xb202fc2111781 0x14ac23f40618b0a 0x19600a82d880c7 0xf62034c0150ae1) (w 0x5428a40738a56 0x1f611e802c80f7 0x1e2040c0150191 0x542b74079802a)) (q (w 0x25e29588dc810b 0x96204cc01501e9 0x14ac1ba409b802a 0x2e629583b6814b) (w 0x1f3205fc52b128d 0x14ac05840c38a56 0x28e29580a28163 0x2c3a064c52b15a5))))))) (q (q (q (q (q (q (w 0x14ac0c840cd8a56 0x3662958198819f 0xaa046c0150119 0x544e8402b802a) (w 0x39600a81c281c3 0x7b2075c52b1649 0x14ac0ce40f58a56 0xb6017802c81f3)) (q (w 0x122017c52b01cd 0x16a024c52b002a 0x14ac069405b8a56 0x39e29581fc81a7) (w 0x9a059c52b0165 0x7040454015802a 0x53a013c7af0ff2 0x3c400683510066))) (q (q (w 0x197c00586d2801b 0x22e35780228067 0x254a006c0890019 0x2c3d340f182e6) (w 0x2c40f40fd8f36 0x274037410d8ff2 0x1604463800b0892 0x112c2c587570cfe)) (q (w 0x46c08f805d121a 0x228202ec00d020e 0x1d3a04ec88b04fe 0x54c048410f92c2) (w 0x16042c68033082a 0x22c49f409187a2 0x34033810f0122 0x22e0198044801b)))) (q (q (q (w 0x19635b883b00c9 0x17457f85810115 0x58a006c00d0b1a 0x12a02ec915121e) (w 0x182c02a404b9076 0x7ac28e849a8117 0x44e13f8b808123 0x1e440f2800b0f05)) (q (w 0xb0c01f87ae822b 0x45e4cf8170807f 0x1e6c114827f11c9 0x1ebc16180510ffe) (w 0x1a208cc57f0b02 0x7c42a485d3050e 0x2ff41388243043e 0x15fc2be80510b02))) (q (q (w 0x2dc18b817b0046 0x13cc2788a5716a6 0x1fdc4648471094e 0x1fe403180d91472) (w 0x5c442f89410ff6 0x20441e80ad12d2 0x1ebc16180510ffe 0x2de2be857f0b02)) (q (w 0x9ac02980390411 0xe60f9857d0b02 0x2d4c0bd80531759 0xe40df87f7094e) (w 0x1fec3fc80b703e6 0x1443ff817110be 0x16043d782c30afa 0x2de06881190afe))))) (q (q (q (q (w 0x70406882cb0231 0x1543fc80b70446 0x15fc2c087af0586 0x15441d88b70afa) (w 0x15fc2c087af0586 0x69404987f6816f 0x1443ff87fb00c6 0x16043d782c30afa)) (q (w 0x2d4a06cc2790afe 0x28e43fb8125894e 0x2e043cd802703ca 0x9e406c817b0356) (w 0x182c3fd87f900c6 0x5c442f80550c42 0xb0c2be80510ffe 0x3662bf85810f5e))) (q (q (w 0x5ec0ca80270445 0x49c089879a824f 0x1fe40bd81250fee 0x154310860b0ff6) (w 0x1443ff817110be 0x16043d782c30afa 0x2743ff41138afe 0x9d43cd82290586)) (q (w 0x14406c80b70226 0x2762bf85810f5e 0x6cc01a81b90445 0x24c3fb84d10936) (w 0x464114809d04ba 0x36408982750f36 0x1ffc02a85cf016e 0x1fec3fc805100c6)))) (q (q (q (w 0x16043d782c30afa 0x41c4c540938afe 0x1fc00a8704813b 0x41c04e814b11a6) (w 0xb0c0f282f101a2 0x15fc3fd85810f5e 0x128c252809902be 0x2e04130817b0936)) (q (w 0x188411487f900c6 0xb0c2be805100aa 0x562bf85810f5e 0x14d42ad80af0d8d) (w 0x624082807a8133 0x37433083ca813b 0x156c04c83e50d8a 0x27426b85310a6a))) (q (q (w 0x250411481c5037a 0xb0c056896902e2 0x1644150815f0156 0x15a43fc875d0f86) (w 0xb0c02a85cf0452 0x9ec24485810f5e 0x2662bf857d00a2 0x1b242ad84d70541)) (q (w 0x9ec03d84f30b8a 0x5ec0d0849b094a 0x164400a809904ca 0x1fe43fa875d00c6) (w 0x8a404985690ff6 0x250402a85cf0c42 0x144056896902e2 0x16043d782c30afa)))))) (q (q (q (q (q (w 0x6cc01a40158afe 0x17ac26681e5006b 0x1fe42bc84a50652 0x15140b8885f0126) (w 0x8a400a87f703e2 0xb0c2be80ad12d2 0x1442bf85810f5e 0xfe4206801c80f7)) (q (w 0x26606883bb05e2 0xf2c20881830cc5 0x108c390409d803a 0x1234254809d01b6) (w 0x9e413080af0132 0x7c429a83e500f6 0x25a400a87f708e2 0x5c4056862110be))) (q (q (w 0x1f0c028822900aa 0x15f43fd87f90fea 0x15fc2c087af0586 0x9e407040158126) (w 0x1ebc0f885450af2 0x15fc2be80510b02 0x741df864080f7 0x5ac4e6841506a6)) (q (w 0x794058862503be 0x15140bd809f004e 0x38413c857917fa 0x12a455c807b044a) (w 0x1d743e184a50956 0x1e6c04987fb0fea 0x18c43fc8471002a 0x25a402a860b00f2)))) (q (q (q (w 0xb0c2be8051015a 0x9e2bf85810f5e 0x2ff203dc17508e5 0x2d4c0bd807b116e) (w 0x5c4318885f004e 0x1fe4028848900f2 0x16043d782c30afa 0x15fc00a879b0126)) (q (w 0x16040be87ae804f 0x49a03cc2790afe 0x1ebc161857d0116 0x1fdc00a879b0b02) (w 0x7203dc57f004e 0xbc4068840b01ca 0x1e403d84a304ea 0x543cd80270fee))) (q (q (w 0x15fc2c087af0586 0x562be805100c6 0x2c6433780c700dd 0x15f403184a305e2) (w 0x542c0801d00a2 0x9c43f806e804f 0x128c1788b190cde 0x160400e857d00c6)) (q (w 0x1332013c051002a 0x15f42c08329006a 0x1b043378ac2806b 0x6bc04f852f0022) (w 0x6ea03cc3c30f66 0xb0c04f80490452 0x15142b0807917fa 0xf0c2bf857d0b02))))) (q (q (q (q (w 0x108c09c404980a2 0x1e6037866f0786 0xac0b3806d12b5 0x1e407a857d0b02) (w 0x15fc0dd822901f2 0x15430580810d7a 0x1bc3378b1905e2 0x7402880150afa)) (q (w 0xcdc0ad402b8b02 0x2d4c4ac809b09e6 0x1e745f3822d044a 0x16f429a879f0f42) (w 0x267c2e483c30056 0x1bc33780c302e2 0x20435e805b002a 0x1442c0801d0afa))) (q (q (w 0x17ac3c9402b8afe 0x172401587b50f66 0x5d45fe800f0102 0xca401a84cd0446) (w 0x9c0248579094a 0x160400e80150afa 0x8e011800f80a2 0x21ac336851115c1)) (q (w 0x2a8c199810305ea 0x1ed43db87b3035e 0x126c01182c30022 0x741e1800f1226) (w 0x15f402880630b02 0x22007c415002a 0x12fc0214009848a 0x9fc0264023894a)))) (q (q (q (w 0xae085816c804f 0x20201ac3eb00e5 0xaac49740438d7a 0x21cc031404991ea) (w 0x16e0b4830e809b 0x1ce0448197041d 0x21cc03989b100b5 0xccc3ab405b83a6)) (q (w 0x46c48683770cfe 0x1e60bb8073820e 0x7c187858b00c5 0x8e40b1407b8112) (w 0xcc2c580790566 0x81404180890b1a 0x61a045c19502c2 0x34406f82630142))) (q (q (w 0x8c01a81630182 0x5c445c89410266 0x5840bd80790102 0x92c2c6803304aa) (w 0x112448180868047 0xd6040883d0456 0x63203cc0270f4d 0x1e42a380351206)) (q (w 0x20402a883d1076 0x9c3a740358066 0xec02a80351076 0x1634019858b0046) (w 0x80c376808b0302 0x1fc03d818f032a 0x160400f80890106 0x1142c680328047)))))))) (q (q (q (q (q (w 0x13407340278b02 0x7c0118027032a 0xce2c68114804f 0x1d4a013c581004e) (w 0x1ba01ac11d0242 0x3c4267403b812a 0x15608b8a2a809b 0x27a00fc01f0f7d)) (q (w 0x1e616f82e10a8e 0x1f0416f82db0075 0x21e01b815c80f7 0xb7c16e8c0b0251) (w 0x1bc01d867b01a2 0xdbc00882df05b6 0x24e02185348117 0x41c0888b430e6d))) (q (q (w 0x25616f82dd0252 0x41c094804b0cf9 0x1ea416f82dd1112 0x1e5403087c3009e) (w 0xb240a5404b80ce 0xec05680d10cea 0xb7416d804b0f82 0x13c3d482c305be)) (q (w 0xda01dc0610f86 0xec036815d0586 0x1ea416e82db003e 0xb840494037809e) (w 0x1e5201dc03705be 0x32a025c067011a 0x19ac02580d101e6 0xb6c0ae865d0cae)))) (q (q (q (w 0x12e033879505ba 0x52406880f300f5 0x1b403b86ff02aa 0x19c3ca82c70096) (w 0x1f4200fc77d003e 0x4416404b80f2 0xb8404f80810b92 0x8ba000c03705be)) (q (w 0x62c2a585f30bfe 0x20b429785350346 0x19a442f89690926 0x1abc3e080d70cda) (w 0x1f1c00082c30f52 0x1c00182e105b6 0x7dc033879505be 0x601b87cf003e))) (q (q (w 0xb0c017858b0f51 0x19c3ca801f006e 0x1f3c2c0804a80ef 0x12e0008077006e) (w 0xaf203cc079006d 0x1a1c01c829d0262 0x87c2d188f517b6 0x10c29785350a8a)) (q (w 0x33c4688a390122 0x1f442be80631576 0x65403b804b00f2 0xb7c17087cf0002) (w 0x19c3ca801f006e 0x18c5cf800e8003 0x1e540ca80370afa 0x1f2a007c01f00ce))))) (q (q (w 0x1f240318b9f00aa 0x65401b82e105ba 0xe60338795003e 0x1e543e0808b01cd) (w 0x10e00f803700ce 0x22fc0ae806d0129 0x1efc3488631123a 0xb7416d804316ea)) (w 0x1e5400f81950586 0x4380ce 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031683),(4,2373205349243847972272472651284486),(5,8389353535),(6,14429937839),(7,139104932913219),(8,639039),(9,98967590600843),(10,16980508762),(11,14429921343),(12,126453904359487),(14,14362820694),(15,1425475),(16,6863013050369768112186),(17,69823362131477731656982643),(18,72846414644858892733243558),(19,8523359635189950996526),(20,1080966727188471920),(21,12765664862996902682643),(22,69520134538887693346193522),(23,8634116658627051675711),(24,8486484154293007597631),(25,138551015882798),(26,986390583378493498),(27,933955),(28,9187532518022143565886),(29,4496801842),(30,103367400792108542871592982),(31,138553096355903),(33,8523413637698113003579),(34,62),(36,69822365989283351690920078),(38,623996742093032377855052742828),(39,1532018),(40,2072690),(41,96768768655499),(44,100617059254407),(45,4766938249840723615202039720656942),(46,7932888173449453944978),(47,1085496714558021798),(48,1794162),(50,3022904),(51,55),(52,206716307046456),(53,6899911046515867697290),(55,3506238),(57,7018293141068443015225189143044183),(59,15502696511),(62,102816619585650),(64,3440702),(66,206716307144760),(67,355825057190625294),(75,4746653365566915367323706019233806),(79,522480785270915134),(81,64986662710820437348278387),(82,846820508149536202534379249710),(83,827014676889565655717609332750),(84,6899906540167461298326),(86,3407934),(89,69823362217050522556612723),(90,199027308986435),(92,5111783786803820583133962007117939),(94,6774919088359793276237139554197518),(95,4665486585323319638737845700706419),(98,1116994972370288697),(100,7785363769252576936051),(101,188030850195478),(102,569518312461471699435135221875),(105,6863013050369096867955),(107,188022327492678),(113,12416393279),(115,69823804974949733793914995),(117,9298280537012527595635),(118,264948790447315183715521740814),(123,1085466478256726191),(125,100617059303559),(126,1135026965079121974),(127,1558296054712647754),(128,188022327394326),(132,1540278906820018198),(134,1135035763588415551),(135,968354193495605302),(138,138553096257582),(155,1504246261309063238),(171,102816082608267),(172,80273610948643),(174,1504245711217672206),(178,131953543487632),(180,124804368777350),(197,10846928735012546469894),(207,9187564043223428407462),(215,8634112156672665083962),(229,15053083657681976754216),(272,111829881547431942942285874),(279,11289668611578937106450),(383,235851083202582),(417,34760417753075173156315150),(424,842269348727013518),(434,75264635363083714307678375),(437,2373311824781095194888908734529546),(448,16712081617),(555,163425616307353245215308726278),(571,129204361674891),(587,990912324880195659),(739,1657393389933256784),(740,3449191),(750,8633913946059842347066),(751,3547417),(762,3285287),(763,3350823),(789,136905372541104),(791,1035908187906162790),(813,3514703),(819,3383639),(821,3449175),(823,3514711),(826,3416411),(831,1053922586415644778),(845,14832853192),(854,4612208498113818263615),(855,968376736504209471),(861,35063091988392191936053318),(862,3449203),(886,98967590600871),(888,102816014876718),(906,684627416971264024),(937,837749804301860922),(943,981864992377716826),(1046,196819561537603),(1056,3088753),(1071,3481959),(1084,118209782366271),(1090,12483674175),(1102,1657386792259280913),(1110,9297816617319285096494),(1113,3481935),(1123,1134987379708313724),(1146,1040432131183337622),(1155,120409073827982),(1158,102814740168794),(1160,102816082477195),(1168,4243165518152533065754),(1172,2941271),(1175,1040432130981970062),(1181,102816686727315),(1199,381132867843024945416319464148066944294922),(1203,34760417753075173089165338),(1204,3416435),(1231,3481963),(1235,3416427),(1255,136351858401432),(1296,101167352160403),(1321,118209782218815),(1322,6899915548466227757198),(1325,116010826260627),(1340,102816619479187),(1346,842264949606695046),(1355,824254399454986286),(1361,34760602292582301121044559),(1368,6899865976430840930350),(1376,131953073193023),(1377,12618090917005437362255),(1423,74962293182692814099144904),(1427,4612231017210392862776),(1465,9298194954321929101383),(1470,8633995072432229269654),(1482,10738180177),(1487,1121528813870399654),(1491,828762948495360138),(1492,824254949210833034),(1501,13355924648408021327914),(1507,1121521114201645228),(1517,1040432681274720431),(1528,842274297670393994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1efa025c08f003d 0x24bc036804b010e 0xb7416d804309ca 0xb0c00f80670f2a) (w 0x67c5e380ea8087 0x1f2c5cf805f097e 0xe42c487c30086 0x401b800f0fa2)) (q (w 0x1e540ca87a90586 0x32a007c01f00ce 0x5ec13b80d1082a 0x19bc10f85c90926) (w 0x1f1c037803b0102 0xb6c3d482c3001e 0x19c3ca800105c2 0x20b40d1818a801f))) (q (q (w 0xc17082db0926 0xe00f81f700ce 0x6545ed828f14a9 0x18442fa80030f8e) (w 0x17240ae822f00da 0x20432d821f048a 0xb6c037803b013e 0xb7c00382e105ba)) (q (w 0x7c01b80670f2a 0x1e007829f0002 0x68c2fb85110395 0x4dc2498003016a) (w 0x1afc459885f133e 0xb7416d86bb0a5e 0xdc17182df05c2 0x14d40d1836a8007)))) (q (q (q (w 0x124c41680b509c2 0x19a442f899f12d2 0xb8416e82db0cda 0xdc16f80050f8a) (w 0x35c3e4801f03ee 0x1f1c3e0858b0006 0xb6c00380770d5e 0x1e542b4801f05be)) (q (w 0x4007829f00ce 0x164c05a40018f7e 0x27c33a89a701fe 0xb7c17082dd015a) (w 0x16343e1836f0022 0x3c2c585810fa2 0x1eda000c001006e 0xe1618ac10052))) (q (q (w 0x1e4c028857d005d 0x1644282c50586 0x1e4c01080fb0069 0x1e44282c50586) (w 0x1442be85dd12cd 0x1d4c02b892f0f66 0x440a480e901de 0xfc3d78a53003a)) (q (w 0x1e4c0108107000e 0x3e1618885058a 0xbd44908b950685 0x2ec47a87b300a2) (w 0x22404181410ea6 0x84083800f00da 0x294c00e88850022 0xfc3d782c50f26))))) (q (q (q (q (w 0x115a003c2c3000e 0x2a8c5dd802b03c2 0x25c03a80710666 0x1cd437e87b5035e) (w 0xb1c0a881550afa 0x267c213803f07ea 0x2b0c33486750cda 0x416187b30022)) (q (w 0x2c9c3de400f800e 0x52c0698034803f 0xb0c3d782c50f26 0xe040624021910a) (w 0xcc4276895f0a42 0x83c0db84e109ba 0x123424984a502f6 0x6bc2ef885f133e))) (q (q (w 0x1624338866d0f6a 0x3445d481010082 0x1d4416287930042 0x443d982f50f62) (w 0x1bf40a88735110a 0x1ebc0a9871b02aa 0x35a010c0010586 0x196c337815d092e)) (q (w 0x124c31586930d36 0x4417a817b0406 0x110a014c06d110a 0x9434d83b116fa) (w 0x32414780f70c56 0x6bc014827504ee 0x1ecc16287930b12 0x2c7a012c8850586)))) (q (q (q (w 0xa61a682e90762 0x7a015c0c90885 0x7e161844508a6 0x296c10189cf0099) (w 0xa4221802b0afe 0xb143c9801106de 0x22416180830ea6 0x31400f8589110a)) (q (w 0x4f409f80250f76 0xb0c3d781530042 0x1a4420889c803f 0xb0c3dd80c5094e) (w 0x543de40218022 0x441ce80650b8e 0x1e4c2c487b50006 0x9616187af058a))) (q (q (w 0x2e9c029854506c9 0x13bc51081650d5a 0x9e400a87bd0172 0x842c487b5004a) (w 0x5540a986fd073a 0x1ebc00887b3110a 0x1c007801f0006 0xe16282c30f26)) (q (w 0x43c066812100b9 0x34c05f823504ea 0xdbc0798879002e 0xb1416187930022) (w 0xc00e4007910a 0x18401f4003800e 0xe001800780a2 0xbc0028589007d)))))) (q (q (q (q (q (w 0xb0c3c98003000e 0x13c001c885058a 0x1e2c08032800b 0x16a007c2c70006) (w 0x24ec0ca802f08ee 0x13c00182c7001e 0x3400340158006 0x1e00182c7002a)) (q (w 0xb4051858d0061 0x3cc529800d04ea 0x36003800307ea 0xa00ac5810005) (w 0x160408a401d920e 0x1e0c4cf8bba803f 0x244403540218cda 0xf2012c003001e))) (q (q (w 0x3a014c4931252 0xa2015c00317e2 0x1fcc5b9881708e2 0xa6008836f0016) (w 0xbd424982ff0d25 0xa43fb87e508e2 0x16042c6804f021a 0x1c00180110b16)) (q (w 0x940bd80d1001a 0x1c0ab802a800f 0x231a003c00f0006 0x3bc486800b0b02) (w 0x36001811b023e 0x6c02380d50011 0x2eec08482210a5e 0x267c33586bd02ba)))) (q (q (q (w 0x11c433c86771166 0x19fc03983c30666 0xb0c48681590e2a 0x46c08f82c506de) (w 0x400882f50006 0x64c04483508003 0x38c2c580010006 0x60068003000e)) (q (w 0x34000807d0151 0xb1c00f40018006 0x48c00080030013 0x48c00440018006) (w 0x12400c40098006 0x3600180ef0112 0xdbc0b480e70c5d 0x47c00380170022))) (q (q (w 0x2400680030236 0x6001804f0002 0x1f9400580150fe5 0x5c00181230002) (w 0x2602c8001800e 0x1f942c0800b0fe5 0x1c00b80030b1a 0x5619980ec801b)) (q (w 0x11c417a858d0ebe 0xc008867f0c5e 0x4200dc1b7001a 0x29e400d4015802a) (w 0x1c00b806d0046 0x74c0e881c90012 0x1d7a002c0050006 0x3a4463800b8016))))) (q (q (q (q (w 0xc0a585810b1a 0x240e880050002 0x9c02740058006 0xc0e78007002e) (w 0x11c4010401b858e 0xdbc027801d014a 0x1e1c00680030022 0x2ac4027401d858e)) (q (w 0x40433386cd010a 0x1e1c17a801d01a2 0x3413c80110036 0x75c3c48007036e) (w 0x6e00282c70006 0x1e3c149828f0025 0xc16381cf0036 0x52a009c005000e))) (q (q (w 0x41638013152e 0x543784013800a 0x1b40db878908e2 0x141638013009e) (w 0x4400682f50006 0x441b780b28027 0xc0278007002e 0x1e1c2c58012802b)) (q (w 0xc1638005002a 0x4e2c68002800b 0x29e4163800b1159 0x4c2c0820f0106) (w 0xc002800f0012 0xe4c29280bc800b 0x196c0ae80a70666 0xbd423884930d26)))) (q (q (w 0x43437681f50032 0x16341598581049e 0x1b403f82050406 0x240ca8a850b16) (w 0x5ec00680170022 0x9ac02782670356 0x40018007000a 0x160407e4001801e)) (w 0xc16280010026 0x8a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4132,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1156,(R (R Z2194 u44 44) u59 59),Z3536⟩,⟨(R u79 Z335 79),Z1404,(R u34 (R u18 Z2551 18) 34),Z3757⟩,⟨Z597,Z1778,Z2781,Z3906⟩,⟨Z924,Z1985,(R u127 (R u125 Z3154 125) 127),Z4023⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1236,(R u112 (R u108 Z2267 108) 112),Z3579⟩,⟨Z393,(R (R Z1469 u30 30) u61 61),(R (R Z2645 u119 119) u123 123),Z3808⟩,⟨(R u79 Z659 79),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3930⟩,⟨(R u18 Z972 18),Z2030,(R u125 Z3213 125),Z4046⟩⟩,⟨⟨Z194,Z1286,(R u125 Z2322 125),Z3633⟩,⟨Z455,(R Z1550 u96 96),Z2679,Z3840⟩,⟨(R u79 Z761 79),Z1882,Z2958,Z3956⟩,⟨Z1038,Z2070,Z3325,Z4081⟩⟩,⟨⟨Z261,(R Z1364 u59 59),(R u63 Z2399 63),Z3697⟩,⟨Z541,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z3004,Z4005⟩,⟨(R u18 Z1083 18),Z2117,Z3445,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4147,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1177 u95 95) u119 119),(R u108 Z2200 108),Z3542⟩,⟨(R u79 Z343 79),(R u32 Z1413 32),Z2594,Z3774⟩,⟨Z624,Z1791,Z2794,Z3913⟩,⟨Z936,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),Z4029⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1248,Z2277,Z3594⟩,⟨Z406,(R u125 Z1483 125),Z2653,Z3823⟩,⟨Z678,(R u108 (R u98 Z1839 98) 108),(R Z2911 u128 128),Z3937⟩,⟨(R u82 Z997 82),(R u112 Z2042 112),(R u63 Z3246 63),Z4051⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),Z2339,Z3641⟩,⟨Z472,(R u63 Z1566 63),Z2690,Z3849⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1894,Z2968,Z3960⟩,⟨Z1051,Z2083,Z3333,Z4093⟩⟩,⟨⟨(R Z296 u66 66),Z1370,(R u112 Z2476 112),Z3718⟩,⟨(R u79 Z550 79),(R u98 Z1735 98),(R u125 Z2746 125),Z3880⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),Z3071,Z4009⟩,⟨(R u82 Z1107 82),(R u34 Z2137 34),Z3458,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1212,(R u108 Z2252 108),Z3559⟩,⟨Z349,Z1428,(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z628,(R Z1795 u97 97),Z2871,Z3917⟩,⟨Z952,(R (R Z2010 u111 111) u119 119),Z3177,Z4033⟩⟩,⟨⟨(R u65 Z129 65),Z1259,(R Z2299 u61 61),Z3614⟩,⟨(R u65 Z434 65),(R u125 Z1493 125),Z2657,Z3829⟩,⟨Z699,Z1855,(R (R Z2934 u59 59) u61 61),Z3943⟩,⟨(R u82 Z1008 82),(R u112 Z2051 112),(R u63 (R u32 Z3268 32) 63),Z4057⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),(R u112 Z2357 112),Z3670⟩,⟨Z512,(R u32 (R (R Z1628 u24 24) u30 30) 32),(R Z2699 u114 114),Z3860⟩,⟨(R u112 (R u79 Z807 79) 112),(R Z1904 u97 97),Z2975,Z3985⟩,⟨Z1063,Z2094,Z3341,Z4101⟩⟩,⟨⟨Z304,(R (R Z1389 u95 95) u123 123),Z2499,Z3724⟩,⟨(R u79 Z556 79),Z1746,Z2756,Z3884⟩,⟨(R u82 Z903 82),Z1960,(R (R Z3096 u44 44) u59 59),Z4013⟩,⟨(R u82 Z1115 82),(R u108 (R u98 Z2157 98) 108),Z3496,Z4122⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,Z1227,(R u108 Z2257 108),Z3574⟩,⟨(R (R Z377 u16 16) u24 24),(R Z1443 u96 96),(R (R Z2641 u119 119) u123 123),Z3801⟩,⟨(R u79 Z647 79),(R u34 Z1811 34),(R (R Z2884 u24 24) u55 55),Z3923⟩,⟨Z963,Z2017,(R (R Z3200 u30 30) u61 61),Z4039⟩⟩,⟨⟨Z158,Z1267,Z2309,Z3618⟩,⟨(R u65 Z447 65),Z1545,Z2670,Z3833⟩,⟨Z722,Z1874,(R u125 Z2945 125),Z3949⟩,⟨Z1025,(R u112 Z2057 112),Z3317,Z4062⟩⟩,⟨⟨(R u65 Z238 65),Z1337,(R u112 Z2369 112),Z3684⟩,⟨Z521,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2710,Z3866⟩,⟨Z830,(R u34 Z1924 34),Z2989,Z3995⟩,⟨Z1070,(R Z2111 u97 97),Z3415,Z4108⟩⟩,⟨⟨(R u79 Z328 79),Z1394,Z2525,Z3738⟩,⟨Z565,Z1765,Z2767,Z3900⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1981 u55 55),(R (R Z3119 u123 123) u128 128),Z4017⟩,⟨(R (R Z1151 u24 24) u55 55),Z2185,Z3517,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4141,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1161,(R (R Z2195 u44 44) u59 59),Z3538⟩,⟨(R u79 Z340 79),(R u32 Z1406 32),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R u108 Z610 108),Z1779,Z2782,Z3907⟩,⟨Z926,Z1988,(R u127 (R u125 Z3161 125) 127),Z4024⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1239,(R u112 (R u108 Z2268 108) 112),Z3589⟩,⟨Z401,(R (R Z1470 u30 30) u61 61),(R (R Z2646 u119 119) u123 123),Z3809⟩,⟨(R u79 Z660 79),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3934⟩,⟨(R u18 Z974 18),(R Z2032 u48 48),(R Z3229 u128 128),Z4047⟩⟩,⟨⟨(R u1 Z200 1),Z1288,(R Z2324 u111 111),Z3635⟩,⟨Z459,(R u63 (R u32 Z1557 32) 63),Z2680,Z3841⟩,⟨(R (R u79 Z772 79) u111 111),Z1887,(R Z2962 u123 123),Z3957⟩,⟨Z1039,Z2076,Z3327,Z4083⟩⟩,⟨⟨Z262,(R Z1366 u59 59),(R (R Z2404 u15 15) u48 48),Z3703⟩,⟨(R u79 Z543 79),(R u34 Z1714 34),(R u125 Z2743 125),Z3876⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R Z3015 u114 114),Z4006⟩,⟨(R u18 Z1095 18),(R u34 Z2122 34),Z3449,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4149,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1179 u95 95) u119 119),(R u108 Z2205 108),Z3543⟩,⟨(R u79 Z344 79),Z1414,Z2598,Z3784⟩,⟨Z625,Z1792,Z2795,Z3914⟩,⟨Z938,(R Z2006 u111 111),(R u127 (R u125 Z3165 125) 127),Z4030⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1251,Z2280,Z3595⟩,⟨(R u1 Z417 1),Z1490,Z2654,Z3826⟩,⟨Z689,(R u108 (R u98 Z1840 98) 108),Z2912,Z3938⟩,⟨(R u82 Z998 82),Z2043,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4053⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1319 82),Z2348,Z3651⟩,⟨(R Z483 u2 2),(R u63 Z1568 63),Z2691,Z3854⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1900 u97 97),Z2969,Z3981⟩,⟨Z1052,Z2086,Z3335,Z4095⟩⟩,⟨⟨(R Z299 u66 66),Z1375,(R u112 (R u108 Z2479 108) 112),Z3719⟩,⟨(R u79 Z551 79),(R u98 Z1736 98),(R Z2749 u119 119),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),Z3086,Z4010⟩,⟨(R u82 Z1109 82),(R u108 (R u98 Z2145 98) 108),Z3488,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1215,(R u112 (R u108 Z2254 108) 112),Z3560⟩,⟨Z353,Z1429,(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R Z639 u15 15),(R Z1796 u97 97),(R Z2880 u55 55),Z3918⟩,⟨Z960,Z2011,Z3194,Z4034⟩⟩,⟨⟨(R u65 Z130 65),Z1262,(R Z2300 u61 61),Z3615⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),Z2664,Z3830⟩,⟨Z719,Z1866,(R (R Z2935 u59 59) u61 61),Z3944⟩,⟨(R u82 Z1009 82),(R u112 Z2052 112),(R u63 Z3269 63),Z4059⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R u112 Z2358 112),Z3680⟩,⟨Z515,(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2700,Z3861⟩,⟨(R u112 (R u79 Z810 79) 112),Z1905,Z2977,Z3986⟩,⟨Z1064,Z2102,Z3380,Z4103⟩⟩,⟨⟨Z306,(R (R Z1390 u95 95) u123 123),Z2511,Z3733⟩,⟨(R u79 Z557 79),Z1751,Z2757,Z3885⟩,⟨(R u82 Z906 82),Z1969,(R u108 Z3111 108),Z4014⟩,⟨(R u82 Z1119 82),(R u108 (R u98 Z2158 98) 108),Z3500,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4159,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1229 u96 96),(R u112 (R u108 Z2261 108) 112),Z3575⟩,⟨(R (R Z378 u16 16) u24 24),(R Z1445 u96 96),(R (R Z2642 u119 119) u123 123),Z3803⟩,⟨(R u79 Z656 79),(R u34 Z1815 34),Z2897,Z3924⟩,⟨Z964,Z2018,(R (R Z3201 u30 30) u61 61),Z4040⟩⟩,⟨⟨Z159,Z1273,(R u125 Z2310 125),Z3619⟩,⟨(R u65 Z449 65),Z1546,Z2671,Z3835⟩,⟨(R u79 Z751 79),Z1875,(R u125 Z2955 125),Z3950⟩,⟨Z1027,Z2064,Z3318,Z4063⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R u112 Z2370 112),Z3686⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z2991,Z3996⟩,⟨Z1072,(R Z2112 u97 97),Z3434,Z4109⟩⟩,⟨⟨Z329,(R u32 Z1395 32),(R (R Z2537 u97 97) u114 114),Z3739⟩,⟨(R (R Z588 u16 16) u44 44),Z1766,Z2768,Z3901⟩,⟨Z917,(R Z1982 u55 55),(R u127 (R u125 Z3151 125) 127),Z4018⟩,⟨(R (R Z1153 u24 24) u55 55),Z2188,Z3521,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4143,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1167,(R Z2196 u59 59),Z3539⟩,⟨(R u79 Z341 79),(R u32 Z1411 32),(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨Z612,Z1789,Z2783,Z3908⟩,⟨Z934,Z1991,(R u127 (R u125 Z3162 125) 127),Z4026⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1242,(R u108 Z2273 108),Z3591⟩,⟨Z403,(R (R Z1471 u30 30) u61 61),Z2647,Z3810⟩,⟨Z669,(R u108 (R u98 Z1836 98) 108),(R (R Z2909 u119 119) u128 128),Z3935⟩,⟨(R u18 Z985 18),(R u112 Z2039 112),(R u63 Z3235 63),Z4048⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),Z2329,Z3637⟩,⟨Z460,(R u63 (R u32 Z1560 32) 63),Z2681,Z3842⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1892,Z2965,Z3958⟩,⟨Z1043,Z2077,Z3328,Z4087⟩⟩,⟨⟨(R Z270 u2 2),(R Z1367 u59 59),(R u112 (R u108 Z2472 108) 112),Z3706⟩,⟨(R u79 Z544 79),(R u34 Z1719 34),(R u125 Z2744 125),Z3877⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R Z3016 u114 114),Z4007⟩,⟨(R (R Z1100 u24 24) u30 30),(R u34 Z2125 34),Z3452,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z345,Z1423,(R (R Z2615 u55 55) u59 59),Z3786⟩,⟨Z626,(R Z1793 u97 97),(R Z2804 u114 114),Z3915⟩,⟨Z948,(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127),Z4031⟩⟩,⟨⟨(R u65 Z127 65),Z1254,Z2289,Z3596⟩,⟨(R u1 Z420 1),(R u125 Z1491 125),Z2655,Z3827⟩,⟨(R (R Z694 u16 16) u30 30),Z1852,Z2922,Z3939⟩,⟨(R u82 Z1000 82),(R u112 Z2045 112),(R u63 Z3265 63),Z4054⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),Z2349,Z3665⟩,⟨(R Z509 u66 66),(R u63 Z1571 63),(R Z2696 u114 114),Z3858⟩,⟨(R u79 Z804 79),(R Z1901 u97 97),Z2971,Z3982⟩,⟨Z1053,Z2089,Z3337,Z4097⟩⟩,⟨⟨Z300,Z1381,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3721⟩,⟨Z554,(R u98 Z1739 98),Z2753,Z3882⟩,⟨(R u82 Z901 82),Z1955,(R (R Z3092 u44 44) u59 59),Z4011⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3491,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1218,(R u112 (R u108 Z2255 108) 112),Z3561⟩,⟨Z360,Z1430,Z2630,Z3792⟩,⟨(R u79 Z645 79),(R Z1798 u97 97),(R (R Z2881 u24 24) u55 55),Z3921⟩,⟨Z961,Z2014,(R Z3198 u61 61),Z4036⟩⟩,⟨⟨Z139,Z1264,(R Z2301 u61 61),Z3616⟩,⟨(R u65 Z443 65),Z1532,Z2665,Z3831⟩,⟨Z720,Z1867,(R (R Z2938 u59 59) u61 61),Z3945⟩,⟨(R u82 Z1011 82),(R u112 Z2054 112),(R u63 (R u32 Z3271 32) 63),Z4060⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),(R u112 Z2367 112),Z3682⟩,⟨Z516,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z2706,Z3862⟩,⟨(R u112 (R u79 Z812 79) 112),(R u34 Z1910 34),Z2978,Z3993⟩,⟨Z1065,Z2103,Z3395,Z4104⟩⟩,⟨⟨Z307,(R (R Z1392 u95 95) u123 123),Z2512,Z3735⟩,⟨Z558,Z1763,Z2761,Z3886⟩,⟨(R u82 Z907 82),Z1976,(R u108 Z3113 108),Z4015⟩,⟨(R u82 Z1120 82),Z2170,Z3503,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1234 u96 96),(R u112 (R u108 Z2262 108) 112),Z3577⟩,⟨(R (R Z379 u16 16) u24 24),(R Z1446 u96 96),(R Z2643 u119 119),Z3805⟩,⟨(R u79 Z657 79),(R u98 Z1826 98),Z2898,Z3928⟩,⟨Z966,Z2021,(R u125 Z3209 125),Z4044⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R u125 Z2319 125),Z3620⟩,⟨(R u65 Z450 65),(R Z1547 u96 96),Z2673,Z3837⟩,⟨(R u79 Z752 79),Z1880,(R u125 Z2956 125),Z3951⟩,⟨Z1032,Z2065,Z3321,Z4064⟩⟩,⟨⟨Z244,Z1349,(R u63 Z2394 63),Z3688⟩,⟨Z532,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z2992,Z3997⟩,⟨Z1074,(R Z2114 u97 97),Z3437,Z4110⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1400 32),(R (R Z2538 u97 97) u114 114),Z3741⟩,⟨(R (R Z590 u16 16) u44 44),Z1768,Z2769,Z3902⟩,⟨Z922,(R Z1983 u55 55),(R u127 (R u125 Z3152 125) 127),Z4020⟩,⟨(R (R Z1154 u24 24) u55 55),(R (R Z2191 u44 44) u59 59),Z3524,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4145,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1176 u95 95),(R u108 Z2198 108),Z3540⟩,⟨Z342,(R u32 Z1412 32),(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z618,Z1790,Z2793,Z3912⟩,⟨Z935,Z1997,(R u127 (R u125 Z3163 125) 127),Z4028⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1247,Z2276,Z3593⟩,⟨Z405,(R u125 Z1480 125),Z2652,Z3817⟩,⟨Z671,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3936⟩,⟨(R u18 Z986 18),Z2040,(R u63 Z3236 63),Z4049⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1308 18),Z2336,Z3639⟩,⟨Z471,(R u63 (R u32 Z1562 32) 63),Z2682,Z3848⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1893,Z2966,Z3959⟩,⟨Z1044,Z2080,Z3331,Z4091⟩⟩,⟨⟨(R Z294 u66 66),Z1369,(R u112 (R u108 Z2474 108) 112),Z3716⟩,⟨(R u79 Z545 79),(R u34 (R Z1729 u2 2) 34),Z2745,Z3879⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R Z3017 u114 114),Z4008⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3456,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1181 u95 95) u119 119),(R u112 (R u108 Z2250 108) 112),Z3555⟩,⟨(R u79 Z346 79),Z1424,(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z627,(R Z1794 u97 97),Z2859,Z3916⟩,⟨Z950,(R (R Z2009 u111 111) u119 119),(R u125 Z3175 125),Z4032⟩⟩,⟨⟨(R u65 Z128 65),Z1256,(R Z2297 u61 61),Z3613⟩,⟨(R u1 Z421 1),(R u125 Z1492 125),Z2656,Z3828⟩,⟨(R (R Z695 u16 16) u30 30),Z1854,(R (R Z2933 u59 59) u61 61),Z3942⟩,⟨(R u82 Z1007 82),(R u112 Z2046 112),(R u63 Z3266 63),Z4055⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1325 82),(R u112 Z2356 112),Z3666⟩,⟨(R Z511 u66 66),(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),(R Z2697 u114 114),Z3859⟩,⟨(R u79 Z805 79),(R Z1903 u97 97),Z2972,Z3984⟩,⟨Z1057,Z2093,Z3339,Z4099⟩⟩,⟨⟨Z303,(R Z1388 u95 95),Z2488,Z3722⟩,⟨(R u79 Z555 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2755,Z3883⟩,⟨(R u82 Z902 82),Z1958,(R (R Z3094 u44 44) u59 59),Z4012⟩,⟨(R u82 Z1114 82),(R u108 (R u98 Z2154 98) 108),Z3495,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4157,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1224,(R u112 (R u108 Z2256 108) 112),Z3572⟩,⟨(R (R Z374 u16 16) u24 24),(R Z1441 u96 96),Z2636,Z3800⟩,⟨(R u79 Z646 79),(R u34 Z1800 34),(R (R Z2883 u24 24) u55 55),Z3922⟩,⟨Z962,Z2015,(R (R Z3199 u30 30) u61 61),Z4038⟩⟩,⟨⟨Z146,Z1265,(R Z2302 u61 61),Z3617⟩,⟨(R u65 Z446 65),Z1534,Z2666,Z3832⟩,⟨Z721,Z1872,(R u125 Z2943 125),Z3947⟩,⟨Z1023,(R u112 Z2055 112),(R u63 (R u32 Z3273 32) 63),Z4061⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),(R u112 Z2368 112),Z3683⟩,⟨Z520,(R u32 (R (R Z1631 u16 16) u24 24) 32),Z2707,Z3864⟩,⟨(R u112 Z816 112),(R u34 Z1922 34),Z2984,Z3994⟩,⟨Z1069,Z2106,Z3399,Z4106⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),Z2513,Z3737⟩,⟨Z562,Z1764,Z2762,Z3899⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),(R u108 Z3117 108),Z4016⟩,⟨Z1129,Z2183,Z3506,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4161,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1235,(R u112 (R u108 Z2266 108) 112),Z3578⟩,⟨Z387,Z1447,(R Z2644 u123 123),Z3806⟩,⟨(R u79 Z658 79),(R u108 (R u98 Z1827 98) 108),Z2904,Z3929⟩,⟨Z967,Z2027,(R u125 Z3211 125),Z4045⟩⟩,⟨⟨(R Z191 u66 66),Z1277,(R u125 Z2321 125),Z3632⟩,⟨(R u65 Z452 65),(R Z1549 u96 96),Z2678,Z3839⟩,⟨(R u79 Z755 79),Z1881,(R u125 Z2957 125),Z3955⟩,⟨Z1037,Z2067,Z3323,Z4079⟩⟩,⟨⟨Z249,(R Z1363 u59 59),(R u63 Z2396 63),Z3690⟩,⟨(R u79 Z539 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z2995,Z3998⟩,⟨Z1076,(R Z2115 u97 97),Z3439,Z4111⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1401 32),(R (R Z2539 u97 97) u114 114),Z3756⟩,⟨(R (R Z591 u16 16) u44 44),Z1777,Z2779,Z3904⟩,⟨Z923,(R Z1984 u55 55),(R u127 (R u125 Z3153 125) 127),Z4022⟩,⟨(R Z1155 u55 55),(R (R Z2193 u44 44) u59 59),Z3528,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
