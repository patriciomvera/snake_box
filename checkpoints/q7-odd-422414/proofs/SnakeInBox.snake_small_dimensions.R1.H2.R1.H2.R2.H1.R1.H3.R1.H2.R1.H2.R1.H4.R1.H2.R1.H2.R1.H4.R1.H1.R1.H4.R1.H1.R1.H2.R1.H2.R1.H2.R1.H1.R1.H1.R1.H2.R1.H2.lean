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
private def s2199549 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12684992669) (lf 3260675) (lf 141838208024582)) (node (lf 12013723795) (lf 132505178579089) (lf 3441003) (lf 12013723795)) (node (lf 1288081172622163990) (lf 121510733389981) (lf 131956831289446) (lf 1288081172622163990)) (node (lf 7583703081) (lf 70926084186217) (lf 7583703081) (lf 7583703081))) (node (node (lf 92368641532038) (lf 127008023109831) (lf 3326245) (lf 92368641532038)) (node (lf 188423) (lf 7852433491) (lf 3449251) (lf 188423)) (node (lf 12081004712) (lf 133606435250403) (lf 12081004712) (lf 12081004712)) (node (lf 16241811602) (lf 134706483716307) (lf 16241811602) (lf 16241811602))) (node (node (lf 7453250302387237781643) (lf 129207314800843) (lf 3506491) (lf 7453250302387237781643)) (node (lf 119309428007049) (lf 12617996332616565440534) (lf 128652524994576) (lf 119309428007049)) (node (lf 15637815465) (lf 66528037642343) (lf 15637815465) (lf 15637815465)) (node (lf 170428060811302) (lf 136905641074869) (lf 170428060811302) (lf 170428060811302))) (node (node (lf 647183) (lf 14832738445) (lf 3391835) (lf 647183)) (node (lf 119857237680274) (lf 1794139) (lf 126457662455886) (lf 119857237680274)) (node (lf 15906218155) (lf 129758144512170) (lf 15906218155) (lf 15906218155)) (node (lf 4093992987) (lf 136904768684216) (lf 4093992987) (lf 4093992987)))) (node (node (node (lf 9799024774) (lf 1515697) (lf 3449251) (lf 9799024774)) (node (lf 14161436819) (lf 63228026216531) (lf 3342701) (lf 14161436819)) (node (lf 1318945) (lf 995415378645057692) (lf 1318945) (lf 1318945)) (node (lf 11879653521) (lf 132507057856689) (lf 11879653521) (lf 11879653521))) (node (node (lf 2885804043) (lf 126457663250566) (lf 3506479) (lf 2885804043)) (node (lf 83573018345606) (lf 16443416787) (lf 3416479) (lf 83573018345606)) (node (lf 843815) (lf 1892455) (lf 843815) (lf 843815)) (node (lf 12416622771) (lf 1099011914909499570) (lf 12416622771) (lf 12416622771))) (node (node (lf 95118293049483) (lf 981897982156300426) (lf 3547567) (lf 95118293049483)) (node (lf 7969822186296669536392) (lf 118211661586583) (lf 117657945423896) (lf 7969822186296669536392)) (node (lf 1400875) (lf 136905372803241) (lf 1400875) (lf 1400875)) (node (lf 1515577) (lf 66528305946681) (lf 1515577) (lf 1515577))) (node (node (lf 113259362508938) (lf 12322848423588720590862) (lf 3539291) (lf 113259362508938)) (node (lf 51131384602653) (lf 121510733439179) (lf 1753174) (lf 51131384602653)) (node (lf 15906349229) (lf 1941613) (lf 15906349229) (lf 15906349229)) (node (lf 172627352436762) (lf 15906611389) (lf 172627352436762) (lf 172627352436762)))) (node (node (node (lf 10134610055) (lf 178126521466952) (lf 3383707) (lf 10134610055)) (node (lf 117108525703317) (lf 133605361361107) (lf 3539313) (lf 117108525703317)) (node (lf 88521223381137) (lf 6376054863) (lf 88521223381137) (lf 88521223381137)) (node (lf 1466419) (lf 132506990543024) (lf 1466419) (lf 1466419))) (node (node (lf 11476770955) (lf 58829979639883) (lf 3424567) (lf 11476770955)) (node (lf 1253401) (lf 16443482325) (lf 3441023) (lf 1253401)) (node (lf 3288670247) (lf 1612345298024710182) (lf 3288670247) (lf 3288670247)) (node (lf 12685090997) (lf 1675403390463148084) (lf 12685090997) (lf 12685090997))) (node (node (lf 112711552868493) (lf 7315497035) (lf 3244363) (lf 112711552868493)) (node (lf 237595) (lf 118211594469526) (lf 136349643374616) (lf 237595)) (node (lf 7181000715) (lf 136355549880488) (lf 7181000715) (lf 7181000715)) (node (lf 11511308765289616048152) (lf 13872528070709319761976) (lf 11511308765289616048152) (lf 11511308765289616048152))) (node (node (lf 7674638247921714299016) (lf 114363102478478) (lf 3342691) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 120960977617050) (lf 131956025983066) (lf 8117288054694580748428)) (node (lf 3288686607) (lf 132507057873069) (lf 3288686607) (lf 3288686607)) (node (lf 4094009373) (lf 15839494332) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 13355901063) (lf 56630151028807) (lf 3490079) (lf 13355901063)) (node (lf 204823) (lf 981902380739747986) (lf 3539315) (lf 204823)) (node (lf 160532187676712) (lf 63229100089443) (lf 160532187676712) (lf 160532187676712)) (node (lf 942131) (lf 1666395641519816786) (lf 942131) (lf 942131))) (node (node (lf 13624270987) (lf 129206509478091) (lf 3309881) (lf 13624270987)) (node (lf 119307280507017) (lf 1761367) (lf 113259361976336) (lf 119307280507017)) (node (lf 11879653543) (lf 1044962122311188646) (lf 11879653543) (lf 11879653543)) (node (lf 16443220149) (lf 16443662549) (lf 16443220149) (lf 16443220149))) (node (node (lf 139279) (lf 14832771277) (lf 3277139) (lf 139279)) (node (lf 745499) (lf 119311441764505) (lf 126454307012636) (lf 745499)) (node (lf 4094042157) (lf 1630362445917470762) (lf 4094042157) (lf 4094042157)) (node (lf 16711622825) (lf 136905574121688) (lf 16711622825) (lf 16711622825))) (node (node (lf 10403094675) (lf 62127843434513) (lf 3506535) (lf 10403094675)) (node (lf 2214813719) (lf 1810525) (lf 1966192) (lf 2214813719)) (node (lf 166029477330958) (lf 16175177901) (lf 166029477330958) (lf 166029477330958)) (node (lf 12684992669) (lf 3162371) (lf 12684992669) (lf 12684992669))))) (node (node (node (node (lf 1138823) (lf 1548473) (lf 3293443) (lf 1138823)) (node (lf 14161207443) (lf 114912791199888) (lf 3457387) (lf 14161207443)) (node (lf 1288081172622163982) (lf 14832853149) (lf 136355146301546) (lf 1288081172622163982)) (node (lf 7583703057) (lf 13577380161132188991536) (lf 7583703057) (lf 7583703057))) (node (node (lf 92369178402950) (lf 118211393151111) (lf 3408175) (lf 92369178402950)) (node (lf 712727) (lf 7852466261) (lf 3539321) (lf 712727)) (node (lf 1368103) (lf 15705358563) (lf 1368103) (lf 1368103)) (node (lf 4094107701) (lf 134156727894226) (lf 4094107701) (lf 4094107701))) (node (node (lf 86321394720907) (lf 120410416439435) (lf 3522875) (lf 86321394720907)) (node (lf 6789122479188201341064) (lf 119311441748167) (lf 131951059927056) (lf 6789122479188201341064)) (node (lf 15637881001) (lf 13282196226605859799080) (lf 15637881001) (lf 15637881001)) (node (lf 170428060811286) (lf 16443416757) (lf 170428060811286) (lf 170428060811286))) (node (node (lf 113809185431691) (lf 15906480269) (lf 3440987) (lf 113809185431691)) (node (lf 119857237680266) (lf 12765570287955625000986) (lf 131955220676686) (lf 119857237680266)) (node (lf 12685025453) (lf 129758144315562) (lf 12685025453) (lf 12685025453)) (node (lf 3422904347) (lf 16443613405) (lf 3422904347) (lf 3422904347)))) (node (node (node (lf 1543626759) (lf 1450145) (lf 3482023) (lf 1543626759)) (node (lf 86321931657363) (lf 12470512453668838203410) (lf 3285391) (lf 86321931657363)) (node (lf 2214830105) (lf 6376087639) (lf 2214830105) (lf 2214830105)) (node (lf 16174686377) (lf 132507057660081) (lf 16174686377) (lf 16174686377))) (node (node (lf 2885902347) (lf 126458200121478) (lf 3522863) (lf 2885902347)) (node (lf 117657945956498) (lf 14295916693) (lf 3359103) (lf 117657945956498)) (node (lf 11275657350) (lf 1612345848116297798) (lf 11275657350) (lf 11275657350)) (node (lf 12685058227) (lf 133605831098546) (lf 12685058227) (lf 12685058227))) (node (node (lf 112710479093899) (lf 1053955576194228362) (lf 3195205) (lf 112710479093899)) (node (lf 7969822190145161576584) (lf 118761685926086) (lf 119856968712216) (lf 7969822190145161576584)) (node (lf 368683) (lf 136355549880550) (lf 368683) (lf 368683)) (node (lf 8120639541) (lf 13872528070710125199448) (lf 8120639541) (lf 8120639541))) (node (node (lf 113259362508934) (lf 12322848423038629232654) (lf 3318163) (lf 113259362508934)) (node (lf 121506572181645) (lf 120410684874907) (lf 136353804124246) (lf 121506572181645)) (node (lf 15906218125) (lf 1639371844329504812) (lf 15906218125) (lf 15906218125)) (node (lf 172626681348122) (lf 16376496348) (lf 172626681348122) (lf 172626681348122)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 3408159) (lf 11208351879)) (node (lf 954862087250813074) (lf 133605361377491) (lf 3391859) (lf 954862087250813074)) (node (lf 10805813401) (lf 778327) (lf 10805813401) (lf 10805813401)) (node (lf 434227) (lf 132506722107568) (lf 434227) (lf 434227))) (node (node (lf 13624254603) (lf 58829174300683) (lf 3473719) (lf 13624254603)) (node (lf 101715094462613) (lf 14832803989) (lf 3473791) (lf 101715094462613)) (node (lf 3825541159) (lf 128108608643271) (lf 3825541159) (lf 3825541159)) (node (lf 12416622741) (lf 16712114419) (lf 12416622741) (lf 12416622741))) (node (node (lf 918828891648401546) (lf 14027432139) (lf 3457359) (lf 918828891648401546)) (node (lf 6107144219) (lf 1777753) (lf 113260167282716) (lf 6107144219)) (node (lf 11544125578) (lf 1925227) (lf 11544125578) (lf 11544125578)) (node (lf 12416622745) (lf 136905641238745) (lf 12416622745) (lf 12416622745))) (node (node (lf 7674638256168252850312) (lf 114363102445710) (lf 3408231) (lf 7674638256168252850312)) (node (lf 8117414157133615939732) (lf 120960977551514) (lf 136354072559706) (lf 8117414157133615939732)) (node (lf 2886000655) (lf 15906726093) (lf 2886000655) (lf 2886000655)) (node (lf 1423171020843745308) (lf 1056863) (lf 1423171020843745308) (lf 1423171020843745308)))) (node (node (node (lf 13356032135) (lf 56630687948871) (lf 3522847) (lf 13356032135)) (node (lf 5838675991) (lf 1089988771796639890) (lf 3309941) (lf 5838675991)) (node (lf 1417385) (lf 194620672491619) (lf 1417385) (lf 1417385)) (node (lf 133602810945683) (lf 1666395641519816754) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 11476885643) (lf 113813212455051) (lf 3391803) (lf 11476885643)) (node (lf 119309428007063) (lf 12617996333166656897094) (lf 119856431841296) (lf 119309428007063)) (node (lf 12416524455) (lf 127558852591782) (lf 12416524455) (lf 12416524455)) (node (lf 16443154581) (lf 16443662517) (lf 16443154581) (lf 16443154581))) (node (node (lf 5301739535) (lf 15906513101) (lf 3408215) (lf 5301739535)) (node (lf 120407060603027) (lf 136903762043033) (lf 128653330300956) (lf 120407060603027)) (node (lf 7315267629) (lf 1630362445917274154) (lf 7315267629) (lf 7315267629)) (node (lf 16711622809) (lf 136905574121656) (lf 16711622809) (lf 16711622809))) (node (node (lf 12013707411) (lf 132505178595533) (lf 3539303) (lf 12013707411)) (node (lf 2214813711) (lf 14832853205) (lf 1982578) (lf 2214813711)) (node (lf 166029074677774) (lf 15906480301) (lf 166029074677774) (lf 166029074677774)) (node (lf 1548461) (lf 3187075) (lf 1548461) (lf 1548461))))) (node (node (node (node (lf 1204359) (lf 1548465) (lf 3326211) (lf 1204359)) (node (lf 12013756563) (lf 131955422757008) (lf 3506539) (lf 12013756563)) (node (lf 1288081172622131214) (lf 14832803997) (lf 136355683172466) (lf 1288081172622131214)) (node (lf 11879686289) (lf 13577380161131920359472) (lf 11879686289) (lf 11879686289))) (node (node (lf 1138699) (lf 127008023044231) (lf 3440943) (lf 1138699)) (node (lf 118207768879251) (lf 14564368595) (lf 3187075) (lf 118207768879251)) (node (lf 335911) (lf 16242229475) (lf 335911) (lf 335911)) (node (lf 7852204085) (lf 134156727894194) (lf 7852204085) (lf 7852204085))) (node (node (lf 95117487743115) (lf 129206509461643) (lf 3309885) (lf 95117487743115)) (node (lf 7969714099905612644488) (lf 119311441748119) (lf 136349106503696) (lf 7969714099905612644488)) (node (lf 15637749897) (lf 132506789404841) (lf 15637749897) (lf 15637749897)) (node (lf 170428060712982) (lf 1117027414004367540) (lf 170428060712982) (lf 170428060712982))) (node (node (lf 113809185431687) (lf 1695823) (lf 3473755) (lf 113809185431687)) (node (lf 119857170497674) (lf 12765570287955624935450) (lf 136353267253326) (lf 119857170497674)) (node (lf 15906250925) (lf 1062978719843958954) (lf 15906250925) (lf 15906250925)) (node (lf 172627352502314) (lf 16443613373) (lf 172627352502314) (lf 172627352502314)))) (node (node (node (lf 2617368583) (lf 103366442483872) (lf 3514795) (lf 2617368583)) (node (lf 117108257235091) (lf 120410953392339) (lf 3375473) (lf 117108257235091)) (node (lf 2214830097) (lf 6376087631) (lf 2214830097) (lf 2214830097)) (node (lf 16174686353) (lf 132506990739664) (lf 16174686353) (lf 16174686353))) (node (node (lf 9597722763) (lf 7047028807) (lf 3359031) (lf 9597722763)) (node (lf 117657945956486) (lf 14832836821) (lf 3383707) (lf 117657945956486)) (node (lf 15436406918) (lf 1612345848116297766) (lf 15436406918) (lf 15436406918)) (node (lf 12148170901) (lf 2007157) (lf 12148170901) (lf 12148170901))) (node (node (lf 95118293082253) (lf 1053962173263995018) (lf 3293509) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 118761685926038) (lf 1245208) (lf 7969822190145161560200)) (node (lf 352267) (lf 131957033582760) (lf 352267) (lf 352267)) (node (lf 8120639529) (lf 13872528070710125199416) (lf 8120639529) (lf 8120639529))) (node (node (lf 97316510998665) (lf 114363102478534) (lf 3514795) (lf 97316510998665)) (node (lf 121508719730837) (lf 120960977617098) (lf 1785946) (lf 121508719730837)) (node (lf 8707709976289488486540) (lf 16175177963) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1548349) (lf 16376496316) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13355835527) (lf 1736908) (lf 3440927) (lf 13355835527)) (node (lf 954862087519248530) (lf 120410953375891) (lf 3424627) (lf 954862087519248530)) (node (lf 10805813393) (lf 778319) (lf 10805813393) (lf 10805813393)) (node (lf 7717953587) (lf 1085497268139327664) (lf 7717953587) (lf 7717953587))) (node (node (lf 10403045515) (lf 12175256455500821782538) (lf 3506487) (lf 10403045515)) (node (lf 119307280507029) (lf 16443416725) (lf 3506559) (lf 119307280507029)) (node (lf 7046832169) (lf 127558852821190) (lf 7046832169) (lf 7046832169)) (node (lf 16443187381) (lf 136905641320661) (lf 16443187381) (lf 16443187381))) (node (node (lf 918828892453707914) (lf 14832738507) (lf 3490127) (lf 918828892453707914)) (node (lf 221203) (lf 66526426882073) (lf 119857237147676) (lf 221203)) (node (lf 1417261) (lf 58830516477995) (lf 1417261) (lf 1417261)) (node (lf 16711622837) (lf 136905641238713) (lf 16711622837) (lf 16711622837))) (node (node (lf 7674638256168252833928) (lf 113813011087502) (lf 3424615) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 990912328639266970) (lf 1884262) (lf 8117414157133615939724)) (node (lf 166029477363750) (lf 15906726061) (lf 166029477363750) (lf 166029477363750)) (node (lf 12685058205) (lf 25636634718) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 84122371432583) (lf 12027664488512367419398) (lf 3178789) (lf 84122371432583)) (node (lf 188435) (lf 1089990970819895442) (lf 3252619) (lf 188435)) (node (lf 1482921) (lf 194621209362531) (lf 1482921) (lf 1482921)) (node (lf 12081062034) (lf 1666395641519685682) (lf 12081062034) (lf 12081062034))) (node (node (lf 13624369291) (lf 129207314784459) (lf 3440955) (lf 13624369291)) (node (lf 101715094446217) (lf 12617996333166656897046) (lf 1179664) (lf 101715094446217)) (node (lf 15637749927) (lf 127008761233574) (lf 15637749927) (lf 15637749927)) (node (lf 3825623063) (lf 16712114389) (lf 3825623063) (lf 3825623063))) (node (node (lf 122891) (lf 14027432077) (lf 3424599) (lf 122891)) (node (lf 120407060603019) (lf 136903762026649) (lf 131951865233436) (lf 120407060603019)) (node (lf 11879686315) (lf 1630361895557480490) (lf 11879686315) (lf 11879686315)) (node (lf 1116994424494424216) (lf 136905573990584) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 14161191059) (lf 114912858316945) (lf 3309929) (lf 14161191059)) (node (lf 2214780943) (lf 121510733455517) (lf 2031736) (lf 2214780943)) (node (lf 1450033) (lf 1080994218401956012) (lf 1450033) (lf 1450033)) (node (lf 1548445) (lf 3195139) (lf 1548445) (lf 1548445))))) (node (node (node (node (lf 1204363) (lf 1548449) (lf 3350935) (lf 1204363)) (node (lf 14161240211) (lf 1728595) (lf 3539307) (lf 14161240211)) (node (lf 1288081172219478030) (lf 14832738461) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 16174686381) (lf 132507057856721) (lf 16174686381) (lf 16174686381))) (node (node (lf 1812062219) (lf 117661570228358) (lf 3457327) (lf 1812062219)) (node (lf 118207768879239) (lf 14832804051) (lf 3219847) (lf 118207768879239)) (node (lf 319495) (lf 16242262243) (lf 319495) (lf 319495)) (node (lf 7852236853) (lf 134156727763122) (lf 7852236853) (lf 7852236853))) (node (node (lf 112709673787531) (lf 129207314768011) (lf 3350935) (lf 112709673787531)) (node (lf 7969822190145161576596) (lf 119311441649815) (lf 113259898847256) (lf 7969822190145161576596)) (node (lf 8560118009301034123400) (lf 136904835915945) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 170427658059798) (lf 2039929) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 79174434898054) (lf 12322848423588720623630) (lf 3490139) (lf 79174434898054)) (node (lf 1286173) (lf 12765570287405265141786) (lf 119861129461846) (lf 1286173)) (node (lf 12684992653) (lf 129207784521898) (lf 12684992653) (lf 12684992653)) (node (lf 172627352502298) (lf 16443482301) (lf 172627352502298) (lf 172627352502298)))) (node (node (node (lf 10134560903) (lf 630857) (lf 3547567) (lf 10134560903)) (node (lf 99516339658901) (lf 133605092925651) (lf 3482023) (lf 99516339658901)) (node (lf 2214797329) (lf 778331) (lf 2214797329) (lf 2214797329)) (node (lf 1080961228892078224) (lf 132506990739632) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 10403029131) (lf 1663051) (lf 3408183) (lf 10403029131)) (node (lf 117657878806662) (lf 16443449557) (lf 3408255) (lf 117657878806662)) (node (lf 1384489) (lf 1612345848116068390) (lf 1384489) (lf 1384489)) (node (lf 16443154611) (lf 66528306159669) (lf 16443154611) (lf 16443154611))) (node (node (lf 112710479126669) (lf 1679437) (lf 3211591) (lf 112710479126669)) (node (lf 1269787) (lf 118761685827734) (lf 128653061865496) (lf 1269787)) (node (lf 876587) (lf 136355080093864) (lf 876587) (lf 876587)) (node (lf 8120639513) (lf 13872528070710125068344) (lf 8120639513) (lf 8120639513))) (node (node (lf 6493974569610265067656) (lf 936862535504150670) (lf 3309923) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 990912328639266970) (lf 126458467762266) (lf 6936696433977169445004)) (node (lf 3288686631) (lf 132507057873101) (lf 3288686631) (lf 3288686631)) (node (lf 4094074909) (lf 16376365244) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 11208417415) (lf 1630279) (lf 3473695) (lf 11208417415)) (node (lf 1237015) (lf 133605092909203) (lf 3506547) (lf 1237015)) (node (lf 10805780625) (lf 1859683) (lf 10805780625) (lf 10805780625)) (node (lf 417811) (lf 1990771) (lf 417811) (lf 417811))) (node (node (lf 11476787339) (lf 120410416455883) (lf 3522871) (lf 11476787339)) (node (lf 101715094462601) (lf 9003002018649834406036) (lf 3539327) (lf 101715094462601)) (node (lf 7046897705) (lf 127558852821158) (lf 7046897705) (lf 7046897705)) (node (lf 12685058197) (lf 136905641320629) (lf 12685058197) (lf 12685058197))) (node (node (lf 1171471) (lf 15906480331) (lf 3539279) (lf 1171471)) (node (lf 221195) (lf 136903762043093) (lf 1277980) (lf 221195)) (node (lf 4094009387) (lf 1630362445917470794) (lf 4094009387) (lf 4094009387)) (node (lf 12416524441) (lf 136905641107641) (lf 12416524441) (lf 12416524441))) (node (node (lf 10134659219) (lf 1712209) (lf 3457383) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 120410617757850) (lf 1917034) (lf 8117414157133615890572)) (node (lf 166029477363726) (lf 16175177933) (lf 166029477363726) (lf 166029477363726)) (node (lf 1548469) (lf 8658034801) (lf 1548469) (lf 1548469)))) (node (node (node (lf 92919001391241) (lf 12027736546106405347334) (lf 3309861) (lf 92919001391241)) (node (lf 5838659603) (lf 5973385299) (lf 3375481) (lf 5838659603)) (node (lf 1482925) (lf 194621209395299) (lf 1482925) (lf 1482925)) (node (lf 16241819827) (lf 1666395090623021106) (lf 16241819827) (lf 16241819827))) (node (node (lf 13624500363) (lf 120410282221707) (lf 3473723) (lf 13624500363)) (node (lf 119309428007061) (lf 12617996333166656798742) (lf 126453501706256) (lf 119309428007061)) (node (lf 11879653513) (lf 1908841) (lf 11879653513) (lf 11879653513)) (node (lf 3422871575) (lf 16712114357) (lf 3422871575) (lf 3422871575))) (node (node (lf 122887) (lf 15906611405) (lf 3490135) (lf 122887)) (node (lf 85772310036618) (lf 119311374647448) (lf 1687630) (lf 85772310036618)) (node (lf 12684992683) (lf 129758144512202) (lf 12684992683) (lf 12684992683)) (node (lf 4094058523) (lf 1121530463204868280) (lf 4094058523) (lf 4094058523))) (node (node (lf 10403111059) (lf 132505178595473) (lf 3391851) (lf 10403111059)) (node (lf 1812127759) (lf 14832853197) (lf 128658296356966) (lf 1812127759)) (node (lf 7583703085) (lf 1974385) (lf 7583703085) (lf 7583703085)) (node (lf 12685058205) (lf 3227907) (lf 12685058205) (lf 12685058205))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1092283c1830979 0x142e23a85098942 0x143627a834109f9 0x19a287c0d90201) (w 0x9f41384511806e 0x14561a083ca8a27 0xfd228bc0d909dd 0x127a208c4110956)) (q (w 0x12b42554519895a 0x11de20584768957 0xfd4255c4ab093d 0x146421645158a2a) (w 0x146e12082ec8a33 0x9ca28ec13d06a1 0x94c10a451f8022 0x852291c2730a43))) (q (q (w 0x8ec10a452584fa 0x14a6207841a8a4f 0xfd2295c12902e9 0x103c25b44b5896a) (w 0x105a20dc41b07ea 0x40a20bc427091e 0x148c13a452d81b2 0x14be01a82f28a47)) (q (w 0x5da298c30f09d9 0x9ec10a4533829e 0x14de0d4819c8a6b 0x3d229cc36d0719) (w 0xa94290453b83fa 0x14fe16d83e08a7b 0xd7a2a0c3b3074d 0x123c229454386da)))) (q (q (q (w 0x1156236845488a7 0x102421845458852 0x151e20684408813 0x104c2a4c4a90875) (w 0x151e2a384668a97 0xfd22a6c22104d9 0x8dc17944b18962 0xb6410a454f85fe)) (q (w 0x102e20584268aa3 0x3822a9c1c90389 0x10b2070c0e3000e 0x128422e40e3895a) (w 0x105222ec415085b 0x103c24844ad8812 0x1fc0574555870a 0x109c24784b28aaf))) (q (q (w 0x15660bc842787ea 0x8522adc40f0855 0x103420c455d85fe 0x106616d83dc881b) (w 0x101e08c84070841 0xf72210c24305e5 0x1524217455f8766 0xe922b0c1c703ce)) (q (w 0x12a423045638766 0x13f222dc45b0acb 0xddc1c8456787ee 0x10c628484308ad3) (w 0x6dc15980ed0129 0x9b401c806681db 0x90c17641b784e6 0x15ae18984e88a13))))) (q (q (q (q (w 0x15b627d831909ed 0x4122b7c1ad0129 0x4122b8c179082e 0x159c27c45738836) (w 0xf41b183268acf 0x15de10982848aeb 0x77608d811f03b9 0x1ba2bcc4a10929)) (q (w 0x13ba018c031006e 0x12a4217457b8252 0x10c40bd457d8926 0x107425283f88aff) (w 0x124a252c1190002 0x15f40e145818952 0x53c0bd457d8736 0x16160e784cc8b07))) (q (q (w 0xfe61fd83f90001 0x9ca1fdc54908e5 0x14641e844738032 0x8ac13a4519838a) (w 0x162625484228b0f 0xdc0a9443b8876 0x16360cc81ea8b17 0x9d2207c40f0885)) (q (w 0xe41b344438482 0xd041e8458f806e 0x164e1b683608b23 0x9042cac31509bd) (w 0xeb41f545978a62 0x166e1b683ea8b33 0xbb42aec2fb0ab9 0x167e0d783ee8b3b)))) (q (q (q (w 0xfba249c5890925 0x123c24145a1875a 0x16341ae843f0b47 0xfaa2c6c4fb029e) (w 0xd6a2d2c3f10372 0x12a423f45a7829e 0xdf22d5c42f0b53 0x1284240438b8716)) (q (w 0x103c0f24495892a 0xce609183388b5b 0x5dc23fc58908fd 0xac41f8458986ba) (w 0x16c619f83d08b5f 0x16422d9c3bd07dd 0xa4c17b459187e6 0x11d625084748b6b))) (q (q (w 0xb42250c22104e9 0x8522dbc0170036 0x16ee16685b9855a 0xd3a29ec53d059d) (w 0x16f61c683910282 0xb422dfc2af0429 0xab417845c18446 0x10c40ba45c3842a)) (q (w 0x171615382148863 0xf641ee81430699 0x10ae2aa842a8b8f 0x15560c981970949) (w 0x172602481f901dd 0xfaa2e5c33f07b5 0x10c40e345cd855e 0x173e01e82748863)))))) (q (q (q (q (q (w 0xe8a2e8c2930599 0xa4417885d38562 0x175e120826c8bab 0x17661ec814307b9) (w 0x176e17b825505e1 0xf3a254c4a90825 0x12ba1e7c3f50956 0xc841d144ab8aca)) (q (w 0xbb401e824a8bbb 0x62c1c7424b85e2 0x118625484608bbf 0x120e241848f08c9) (w 0xb42247c0d10201 0xd413844a98442 0xdcc1af45e1807a 0x70a2f2c2390bc7))) (q (q (w 0x106c28744ad895a 0x12be25783f48837 0x117a2f3c01d0185 0x103c25b445f88da) (w 0x17ae1fa81eb0bd3 0x12dc21bc449086d 0xb32224c3f50386 0x9b22f6c2cb0032)) (q (w 0x9d22f7c271002a 0x170411185f18022 0x17d621b81c68be7 0x8a62f682290595) (w 0x17be13685ef0455 0x4022fbc3730429 0x4ec1f045f98146 0x89a2fdc347066e)))) (q (q (q (w 0x17f619a83370036 0x147619a851d0679 0xfaa2ffc3b30745 0x8bc1b146018766) (w 0x3640f546038292 0x181e06c82e48c0b 0xfd2226c44d0421 0x11b423344b38966)) (q (w 0x11b62f483f488cf 0xada2f4c0a30385 0x11b40f342b78122 0xd7c01f824888db) (w 0x12ac171424986c2 0x57c0a944ab87ea 0x182e11082ca8c13 0x143a2b7c07b0add))) (q (q (w 0x100c000450f861e 0x101620280008807 0x21fec3fd0001 0x100400043ff87fe) (w 0x100620e81188003 0x84208cc41f0231 0x12dc1fa42118896 0xff625383fc87eb)) (q (w 0xffa108c4a70421 0x122c00043ff893a 0x100e23584028003 0x101220ec46b0899) (w 0x96c1c54405888e 0x107e18985f88717 0x9b2223c03b0ae9 0x97c1c8444b842e))))) (q (q (q (q (w 0x11ae21b81c2889b 0x174a245c3770b79 0xaa41d5449d854e 0xe412644a7874a) (w 0xfbc0b4837c896f 0x174e147860a8aeb 0x11c22fcc565095d 0xa1c1d3460d880a)) (q (w 0x1034080460f8322 0x107423e4611896a 0x15d62ba83ea88fb 0x24a0dcc1b90789) (w 0x24e07b80f500f2 0xfc2309c01505a1 0xcda0dcc3eb0372 0xc1c10a46158246))) (q (q (w 0xa3c15b4617860a 0x101c24442b78772 0x122615685cc880f 0xb3c16580830539) (w 0x18661bb82148b9b 0xec230dc32106bd 0xe8a30ec3d1034a 0xf2a30fc3b9051e)) (q (w 0x7f410643cb8c3a 0x18861dd83a48c3b 0x922311c1f50241 0x926190861b04aa) (w 0xa6a312c225059d 0xe7214dc2f3010e 0x1dc04a4627850e 0x85203bc0cb019a)))) (q (q (q (w 0x4aa180c30105fa 0x6e19b83350036 0x852314c2d70429 0x96410a42dd85ba) (w 0xbb2316c2ad0c57 0x17dc1f8429b8536 0x18be0ed83e08bef 0x178a318c1fd07e1)) (q (w 0x15e41cc45e3847a 0x7c06546338962 0x18de1bd83f08c6b 0xfba31cc2770725) (w 0x264080463b82d2 0x97c12b82ec8c7b 0x18fc17f86008c7f 0x1ba31fc2930c52))) (q (q (w 0xde41f64641809a 0x112e117844a8c87 0xcd2322c3ad07b5 0xa9428d46478442) (w 0x192e11b829a8c93 0x54a107c20f043d 0xf041ee421f82c2 0x88c28f82ce8783)) (q (w 0x171e1de85c68a3f 0xfb2326c06304e9 0x84c325464f86ea 0xde01b82708c97) (w 0x1922328c24506ce 0x8442274649855a 0x194e05181048423 0x16e232ac0130255))))))) (q (q (q (q (q (q (w 0x8e4289465784aa 0x17be11c85ee8a27 0x19661b684890429 0x8842a684b704e5) (w 0x196e0d5819c896f 0x171232ec3450bbd 0x107424d465f84aa 0x5460a8835c883b)) (q (w 0x88416780830c15 0x21c03f84a88cc3 0x125e22f84968cc7 0x6e610983770371) (w 0xaf2332c25b0429 0xa2415d46678512 0x151e2a381e88577 0xfb2334c3bf07b9))) (q (q (w 0xeec1f7466b877e 0x19be1dd83ec8cdb 0x7a2338c4550909 0x97c1c64673881e) (w 0x7641f04675842a 0x19e60b283ec8cef 0x147233dc0d305c5 0xc841b3467d8642)) (q (w 0xb3c15285228cff 0x10122e0c5c10446 0x16ca340c0d501ae 0xa042b445b3860a) (w 0xabc15283a28ad3 0xa62342c3210d07 0x21c1764687854a 0x94c126468985e6)))) (q (q (q (w 0xf2e20e83ca8d17 0x3da20ec1f90c45 0xfc203cc0f500f2 0xe42346c16302ca) (w 0x59c029416382c6 0x4820b3c0f101e6 0x1a460e9868f83ae 0x1a22349c54f0429)) (q (w 0x14c42ca82370aba 0x8bc2b6858c8d2b 0xabc34484f7074e 0x1a5410a82ad0c92) (w 0x13d41668085019e 0x14c414a807f0cc6 0x12222c6c56b0b2a 0x19941af448986d2))) (q (q (w 0x16641cc46638bae 0xbbc03f80088b33 0x88c03282728d13 0x1a5e2ae82f08d2b) (w 0x16542b585f30d11 0xd417745f38a62 0x90c13682750c5a 0x17ce31685f285df)) (q (w 0x19421efc3ad07bd 0x88c004821504b6 0x165c2ca835f0ad6 0x175c31682ca8ca3) (w 0x48c28c451b8a36 0x146619a833d067e 0x38c19d849f0b61 0x20400481c30b6e))))) (q (q (q (q (w 0x146419383a70322 0xb5c26684fd039e 0x146c1f982d9055e 0x182c17782d3012e) (w 0x15ac25485310442 0x8dc10a42af8b2a 0x8dc2f9854c8a33 0x182c17782af042a)) (q (w 0x16542b582210952 0x17cc13642af8a62 0x15ac16582ef05a2 0x7122d8c5950a62) (w 0x128c21b85b78252 0x13d41f9833f07a2 0x13d2251c4fd05a6 0x73c04b82af0b6e))) (q (q (w 0x1334168862909fa 0x16542d882370aa2 0x17ce2b582cb0a62 0x10cc2d1848906ad) (w 0x16c411784f70be6 0x14c428d856d0596 0xabc27a856b0b2a 0xda41c684f88913)) (q (w 0x168c24f83570b22 0x14842db843301c6 0x13d42b684a30912 0xb4c28d84f7055e) (w 0x13f40e7822f012e 0x154426682d10c52 0x14c42ca85b1046e 0x22071c56b0596)))) (q (q (q (w 0x148c04083578022 0xbbc07186830756 0x146c16582d10646 0xabc29885950ad6) (w 0xabe2ae853081c7 0x14c4157858d05e1 0x15ac07182230012 0x90c2ce40e38b2a)) (q (w 0x38e2ca853101c6 0xa1c21185810b31 0x14c4071829309f6 0x4a40bc42238ad6) (w 0x198c2b685070446 0x15c1498329064a 0xbac136821504b6 0xa5401a800900ca))) (q (q (w 0xb0c298828d0a46 0x88e2ca80e30ad6 0x12440a4855b02ed 0xcfc193838506c6) (w 0x88c27a833b067a 0x4c032825b0a0e 0xd413b8009042a 0xbac291826d00ae)) (q (w 0xa4c14a859507e6 0x15ac1618531051a 0x165c179422381c6 0x10ac0bc42af8a62) (w 0x9f413b850707e6 0x48c314823704da 0xcd419e851d067e 0xa342ca852300ae)))))) (q (q (q (q (q (w 0x38c2b582c30a62 0x10842ca423786fe 0xa12177c2230a62 0x14c41bf85950a9e) (w 0x53c2c443858446 0x16541c2826d045e 0x13d42b684f70586 0x38c1498327046e)) (q (w 0x88c157856b0a62 0xbbc00480650a0e 0x14c407182950b2a 0x165429180570ad6) (w 0x15ac1618531051a 0xa3428c406581c6 0x38c2b585950a62 0x8de29a826c8447))) (q (q (w 0xb0c03284f90446 0x15ac071828d0b2a 0xd42a740658a62 0xb3c13a80110012) (w 0x15ac29880e3052a 0x7a2157c59500ca 0xe6424c840f029e 0xfac1f883ad03da)) (q (w 0x38c14984fb050e 0xbcc067856b0a62 0xc9432884f70ada 0x96c157822109ea) (w 0x85414982950b2a 0x14c42b580e3051a 0x9c42978008855f 0xa542ca82af0a3e)))) (q (q (q (w 0x1942b5853101c6 0x196298855d0446 0x22071c2530505 0xa9c31542238102) (w 0x672157c2f705e6 0xb0e1d583a3035e 0x9ca177c68b04e5 0xa4c1d543858a7a)) (q (w 0xeaa1ccc4fb071b 0xfce14983a3035e 0xeaa0abc1570949 0xfce14983f3033a) (w 0x4aa210c5db0b85 0x4f619a833d027a 0x13da215c60d063d 0x9fc25e4489829e))) (q (q (w 0x108621082cc8923 0x792251c30309ad 0x87c1af443b8876 0x88419e421f86ce) (w 0x146e10b8330894b 0x4f228ec2af04e1 0x97c18445218442 0xe72297c3ef07da)) (q (w 0x84410e45318332 0x8762ad81748423 0x12a229ec1990381 0xe1611084a1070a) (w 0xc6a2b5c2210675 0x6ac2cf456d8252 0xbcc12f83648b13 0x10ec0bd4365847a))))) (q (q (q (q (w 0x4c00a833c8877 0x164609484f48b1b 0x165610a82910d2d 0x165e1b9865b07d9) (w 0x8522ccc53707b9 0x2242cb85990d06 0x165e1d983a50746 0x95e1b0825706cd)) (q (w 0x12e603080590971 0xaf22ccc0610ae5 0x34426942bd8146 0x167e06884dc89a7) (w 0xcf22d6c5ad07e9 0xc8419b45b18642 0x170e15382988b6f 0xfaa2d7c5af0789))) (q (q (w 0x14403a45f38c76 0x1836238831c80a3 0x18ee0ea81d90241 0x152328c3b307d9) (w 0x976037807304ba 0xfb41f7825f06f9 0x18ae158862a86fb 0x832331c2130505)) (q (w 0xfc2341c13b0272 0x58a315c3ed0c56 0xf406f416386f2 0x1a261b683ec81bf) (w 0xb92345c1d907b5 0x53c1ac46998462 0x46c1a8801a8d37 0x15162a281788d3b)))) (q (q (q (w 0x13a427e82d50999 0x1a7e1df812085ab 0xfc4017826300a5 0x482350c0f301ee) (w 0x482351c18b030e 0x125c1cf46a583aa 0x18f224bc2890cce 0xdcc1f8463d8216)) (q (w 0x6140c481208d4f 0x1aae04780cc8d53 0x16fa356c3c30429 0x18b431583ef04b6) (w 0xe2e0b2838a8b7f 0xaf2303c30f0c0d 0xc2c33342bd8626 0xade16c82b68ccf))) (q (q (w 0x194a187c30f0a59 0xfdc28a43138626 0x1a4001806a87ef 0x2ac00280ac80d3) (w 0x2ae18282b680d7 0x1aa056c30b0575 0x4430942b7822e 0x145618c832c8577)) (q (w 0xcba296c2410a39 0xecc1ed46138436 0xd7c01f81528ca7 0x9e426f46af86c2) (w 0x9142c34279897a 0x1fc05446b18006 0x156131805480ff 0x190a131c48306b9)))))))) (q (q (q (q (q (q (q (w 0x199a241c3790b5e 0xab41ee409b8136 0x6640e145af877a 0xf6c34586a48d67) (w 0x1ad609484e08d17 0xe3a108c2a10421 0xe4a35bc3db07ca 0x62c1a483e10b7e)) (q (w 0x1aee31583908d73 0xef410a86bd86ee 0xddc2d782148d7f 0x1afc2d7c3ed07de) (w 0x1b0606884d48d7f 0xe6a361c103061e 0x66418c869b092a 0xe6c2498174892b))) (q (q (w 0x1ae434f85ae8927 0x19122d7c6bf030e 0x482322c39b067e 0x16bc34fc1f703f6) (w 0xe6c2bc84148d73 0x53c06884da8d7f 0x104c2a481e503ce 0xd2435b46c58d86)) (q (w 0xd2635c818b0b5e 0x16be26f823109d9 0x70235bc0d90d81 0x16ae094869b0b56) (w 0x7540ec83790241 0xc642d546b98692 0xa8423e45ab8332 0x8b409a834304a2)))) (q (q (q (w 0xcc41ae839f0736 0x53c2d58175065a 0x168c23b840b0632 0x70421785810866) (w 0xd221a1c1290332 0xf54321447d8c76 0x7ec0c38349071e 0x13221a4c6b908fa)) (q (w 0x12f223ec0a30132 0x105c187410f821e 0x8bc1ad44c982ee 0x16426445ab86d2) (w 0x87610e83f48993 0x108231dc27f0725 0xa40ab44218526 0x832014c17902ea))) (q (q (w 0x34431e41578392 0x190e0cb81c682eb 0x69609981a50231 0x29435cc0a70011) (w 0x19de1a386768d83 0x14c2363c06109bd 0x4a427f45318512 0x9a2364c1790a66)) (q (w 0x151c17246cb8436 0x1b3603284108a8f 0xfe2367c05704e5 0x19cc1fa46d181ae) (w 0x1b4e11c83628ce7 0x2841fc46d586de 0x1b6600c80ae8daf 0x189a36dc065095d))))) (q (q (q (q (w 0x1941fa4627875a 0x1b761d983ee87eb 0x1b7e1c8825f0429 0x70231dc18d0c75) (w 0x71a370c1cd024a 0x1b42371c17b01fe 0x1b9620086d181aa 0x16b236bc09d0dad)) (q (w 0xc842cb45ad829e 0xc6c1d7839a8dcf 0x1a2a1d7c46f0232 0x15741f7468b868e) (w 0x17c02e84028dd3 0x1bb61dc83ee8dd7 0x852377c36d0721 0xab436f46f18772))) (q (q (w 0x1bce20b81768dbf 0xd9c2c7803b0a39 0x5740b283628b1f 0xa06140821482cb) (w 0xec237ac14f03c9 0xa8e1e683d10546 0xdf21b5c40706d5 0x86419543b1877e)) (q (w 0xcae030830e8433 0x5ea1e6c2310b4d 0x107a1e8c105082e 0xab416f44078a52) (w 0xdcc36942df87ba 0x15660948558882f 0xe7209cc1390035 0xcfc31c45a18b42)))) (q (q (q (w 0x15be15a856e8b4f 0x151609485450d95 0x139a31cc1e102ed 0x5240bd44e78146) (w 0x1bde19383368da7 0x7fe04781ff01e5 0x71a37cc3450725 0x664236457f8afe)) (q (w 0x1bee00f80c288db 0x18aa309c1290c25 0x1bfe37786fd86da 0x1c060cc8289073d) (w 0x18121dbc3b707b5 0x98c3034605829e 0x5740904263829e 0x1c1609485148e07))) (q (q (w 0xdf2241c1fb0905 0x10ea383c11f03ee 0x43426b443b829e 0x1c261b6865c821b) (w 0x832385c0d909e5 0x87a386c115030a 0x47c241470f8482 0x1c461b686ae8907)) (q (w 0x1c32389c2550081 0x36425d41f983f2 0x406082810100b2 0xb3a326c2450c99) (w 0x19e41be470d8442 0x193e0fd864e86fb 0x89a33cc2210a45 0x832113c019058e)))))) (q (q (q (q (q (w 0x135238ac113083a 0x15238bc48f0a1e 0xc44365405582d6 0x120e1a484828623) (w 0x1a6218ac3150b31 0xc2c24b430d861a 0x5860b081208617 0x15741f781b90d59)) (q (w 0x1666085848e892f 0x13e2086c10d0979 0x42c26b46998a0e 0x1b2e14982ec8d5b) (w 0x48238cc1910c09 0x34c186471b8c9e 0x22c08880c28e3b 0x1c7e14783a68187))) (q (q (w 0xbc2390c11101dd 0xfc01b47238606 0xfe2458214806f 0x122e2c9815f0e21) (w 0x1c9601e80350b0d 0x1c9e04280870755 0xbb238fc3b90e3d 0x1984004423f847e)) (q (w 0x8fe11f824a8cc3 0xb3a125c46b090d 0xb8a00ac0150022 0x1332171c06501b2) (w 0x109c0bd446b821e 0x1132213c0650252 0x97c2de444d84b2 0x594226425984b2)))) (q (q (q (w 0xa5c0ce45bd84aa 0x1cae04085368e53 0xc5c20787190749 0x8c4186826308d2) (w 0x754394426381b2 0x1c661ee83a3074a 0x135a195c32b09d9 0x12bc2b2871d8e3a)) (q (w 0x16bc303472980ca 0x2041d5472d89ee 0xc22397c2cd0586 0x924190825f0c3e) (w 0x96415383088e63 0x17e433d47338452 0x137a2fcc06509ae 0x98e27b84ed04c6))) (q (q (w 0x98a39ac1f70419 0x152c0f5426385f2 0x13dc39484de8e6f 0x1a8c22647298ace) (w 0x98c1dd83b9042a 0xbe439484ec84c7 0xe52131c61704c6 0x9243994395830e)) (q (w 0x159c2fc424986da 0x1cc4114828709da 0x185c13182f90492 0x18404c81068453) (w 0x92603284cd01b2 0xb2a131c0d903cd 0x97c1998215054e 0x1a7c32786510646))))) (q (q (q (q (w 0x176438c81d50242 0x8a41d9855f07b2 0x96639882588453 0x159427b871d09bd) (w 0x12be03282f9095e 0x1c6609081870721 0xeec1e6836b025e 0x7bc232852f0b46)) (q (w 0x151c18681ed03e2 0x16bc127825f01a6 0x13dc18484d70912 0xab417c862d09be) (w 0xc36032837f0452 0x137c39684610491 0xdae1bc83948493 0xc1c2a882f90491))) (q (q (w 0x12ba124c229061a 0x92630b82490ace 0x96632c830704b1 0xe8c1e583170431) (w 0xeb4150849f08ea 0xa1c1fb84110962 0x17e427a850d049e 0xe5c17c87310612)) (q (w 0x159c27e82ad05a6 0x92426f825909f2 0x13b430b80650452 0x98c30782e28433) (w 0xcac20985490aca 0x133426b84df0216 0x13b40f682db0766 0xecc15682f90a5e)))) (q (q (q (w 0x42e30b82290432 0x12aa10cc1290a01 0x194082422980ca 0x40e0328102820b) (w 0xb92083c065020d 0x19415f424980ca 0x96603282c0849f 0x99a131c06505cd)) (q (w 0x194134426780ca 0x9ae032826a84d3 0x15c2150c0650ae5 0x19424742bf80ca) (w 0xb9603284488583 0x12c2173c065079d 0x19425a430980ca 0xcae03284b2861b))) (q (q (w 0x18421bfc0650bd5 0x19433d439580ca 0xf3603286328797 0x1b0a1e7c0650c79) (w 0x1940ba43f780ca 0x104603286c482eb 0x872224c0650b59 0x1942ac421d80ca)) (q (w 0x123e032854488cb 0x11b2255c0650ce5 0x1941e8446d80ca 0x12be032871687a3) (w 0x1662080c0650201 0x19420d44b180ca 0xf060ea83c080cb 0xe4220dc1290afd))))))) (q (q (q (q (q (q (w 0x9621b8c37102ca 0x10c078445d88ba 0x12d603182728967 0x412280c0d10205) (w 0x12a2082c0590de6 0x18b40664295852a 0x18b403a454581e2 0x33c0834547818a)) (q (w 0x15c629483f48ab3 0x96c1b14573820e 0x16660a7837e84b7 0x98a177c2ef04e9) (w 0xcc02a446188c2 0x4822d6c27100e2 0x6c4090416382c6 0x16be1ea83ec8363))) (q (q (w 0x17ae1ac831909f5 0x58e1f885a502c5 0x124a2d2c5a50241 0x71a249c1290332) (w 0x85c19c45f98332 0x183e30c83f08673 0x7a2308c0590205 0x57c1f8454b8a96)) (q (w 0x164e1bc85930b7a 0x41a2dec45f04b1 0x9fc1c8461980c2 0xede0ea83b68c67) (w 0xb7a31ec5a30655 0x4b2339c55f05ba 0x1464138467b8026 0x47c1d846c38a4a)))) (q (q (q (w 0x1acc1e485308763 0x11a421b80a3057a 0xa242318579085a 0xbb406f82f0857b) (w 0xbc631e835c81bf 0x2b605684e7049d 0xfd21e4c0d909e1 0x6641bf44638bea)) (q (w 0x96414f828a86ff 0x57c1b0424f849e 0x5ac1f8415f87e2 0xa2e2b8810282d7) (w 0x14e214fc2410b1d 0x31a1b0c6ef0282 0xef410a44698b72 0x16415f44f187b6))) (q (q (w 0x14c608b8074857f 0x96a2b8c62d0dbd 0xaa414e425b84a6 0x17d60a280768b1f) (w 0xafa13cc27909f1 0xafe25e850708d6 0x9ca31ec0030e49 0xdf2129c27504a6)) (q (w 0xbfc32546c58766 0x6e617f81b88c97 0x1a5a36fc3bd0dd1 0xa441d346e9851a) (w 0x12d40db46ef8772 0x6240eb820c8de7 0x142411f4717822e 0x142600186f2847f))))) (q (q (q (q (w 0x1942056c2b90159 0x1a5215cc3ef04be 0x199413846958a4a 0xd6c23f817a8de7) (w 0x19b60fb866c8e4b 0xabe01a8039055d 0x1332394c72b074d 0x162409046ad8d5a)) (q (w 0x132e04c84ca8e57 0x13f40e7809905c9 0xbc07b472d899a 0x82070c0e501c2) (w 0x32606480c7022e 0x1cc60f6811301e5 0xfde35b854b07ed 0xe522a5c03501c9))) (q (q (w 0x12aa399c4cd0132 0xa04141473981b2 0xa0e1c7839306ee 0x5a636e81690c01) (w 0x30a338c67104cd 0x38407940c3814a 0xd7c0b0836681c3 0xd8c1b9862882c3)) (q (w 0xbcc152803b0536 0xd8a123c24705da 0x8f41b983f10c12 0x59211ec2ff048e) (w 0x18b433a41658cae 0x185c3074247855a 0xab604081a08537 0xbb602d8183091d)))) (q (q (q (w 0xa241e5845b04b1 0xd9e118826685ff 0x31606581b30189 0x12aa065c3b30bb1) (w 0x62c37c448f829e 0x98c1aa87008c13 0x15242b2858103d6 0x1adc25782890826)) (q (w 0x98e0cc84db09aa 0x153413980390cc1 0x116c1e540398a3e 0x190a1aac2890cce) (w 0x4cc196409f813e 0xdd40af4133826e 0x157c06581b0826f 0xc84393415f8dba))) (q (q (w 0xa3c16c82cc8363 0xc1618286ec8797 0x14aa22dc4b70215 0x6e432c44b7829e) (w 0x135632482148373 0x19ca0afc16902bd 0x51401041698766 0xa2415e82e28c1f)) (q (w 0x190e3428214857b 0x15d229cc6fd0a71 0x16426145758552 0x13cc04d84d08987) (w 0xae204dc4eb0a0a 0x8e410f42b98766 0x11ce0088472843f 0x1346122803706c5)))))) (q (q (q (q (q (w 0x8ec02380370081 0xe9a01bc0630bc2 0x116a023c65b07ce 0x116e12f838b0aba) (w 0x148432a80170b81 0x195c01c44a5894a 0xe6085822104da 0xe429a862d0ba5)) (q (w 0x1ca41ee40398216 0x9b614783b5059a 0x1b5411c837102a5 0x73c256437184f6) (w 0x1c3a1dac099079e 0xa9c1d343cf853e 0xbe417144ad8562 0x13ce2d884fa89d7))) (q (q (w 0x14ea282c59709f5 0x68c200453b8606 0xafe2c882be8b63 0xafc26182190afd) (w 0xafe08284bc8433 0x12f427c82ed09bd 0x1c1213cc27909ea 0x172c176c52b0a16)) (q (w 0x26423484cc8987 0x82c39583ed06ee 0x6bc04b81870316 0x61c09081a9035a) (w 0x66c36c450b8316 0xcec235832708d2 0xe241bb82bf066e 0x6a4105872b07da)))) (q (q (q (w 0x13d409181ad035e 0x142c0c884310252 0x12240c581870242 0x1bda0cdc17d031a) (w 0x1cac1f6838908b6 0x48c09484f50336 0x4840d7850b0862 0x62c0be81910912)) (q (w 0x9cc25c419b830e 0x1b142b3420b80ae 0x66c1be81af033e 0xd6423e824a8337) (w 0x5a418b81c903b6 0x2241b485bb0746 0x1b7415c86510102 0xec40cf819d0766))) (q (q (w 0x5a627b81910ace 0x42434b8617095d 0x10dc0e181c9041a 0xd6405184870a52) (w 0xda42dd831709d2 0x6441f683ef0746 0x67404480850102 0x122427b819b0de2)) (q (w 0x121c20384e8833b 0xc5c19183590072 0x157430b849d0d6e 0xfb40848369042a) (w 0x6a40d78589041a 0x13dc0cd86bd033a 0x26a01cc48902d2 0xb5420a83b5085a))))) (q (q (q (q (w 0x12bc13186b7099a 0x28c2ae86170192 0x15c42dd810909d2 0x14044820d089a) (w 0x4740d481ad0b12 0x13ec0cf81a1055a 0x12240b483490072 0x82a01cc19b0322)) (q (w 0xfc038861f0456 0xe4c1c8814500aa 0x1c35186f90646 0x196c0cf8121000a) (w 0x6ac0fe81fb0692 0x137a01fc0570072 0xfc03080590922 0x108418984e8807f))) (q (q (w 0x794220840d0822 0x64401c81ed0912 0x4340eb86fa80ab 0x1ec02a81090d5a) (w 0x67c0908081010a 0x6ac0fe81fb0cb6 0x48201fc03f0072 0x17fc02ac3230d16)) (q (w 0x196c0cf80890766 0xfc0d5856703f6 0x1b8c0f540398072 0xfe2ad8437081e) (w 0xfba038c3ab09f5 0x48410a81f70786 0x58c03dc37906ee 0x19b42f540858c12)))) (q (q (q (w 0x61c0b1812106d2 0x112c39240898316 0xe4419f8369065e 0x16a423a80890726) (w 0x4a40bd8423084a 0x13dc244808509ea 0x434189408989be 0x187c1f784e903fa)) (q (w 0x177c2d2409b8772 0xd6419f83690906 0x26c27d83190e0a 0x10a42d48475081a) (w 0x4a40bd8423084a 0x13dc244832309ea 0x169204dc4bd00b2 0x24435040c98cba))) (q (q (w 0x424086846b03fa 0x66430a857e82c7 0xe1c32384e90146 0x13ec19384830192) (w 0x22429a809b0912 0x26e26f84bd00b2 0x7b40fe816307ed 0xee437783ef0be6)) (q (w 0x122404485350136 0x137c25e80590072 0x32603d80c88137 0xeb424a808509e9) (w 0x13dc33683ef09f6 0x634319836904fe 0x21604d81f709be 0x15c03981150b59))))))))) (q (q (q (q (q (q (q (q (w 0x21409081450112 0x18ec319827f06f2 0x1ce26f809b031a 0x66428a83fb03c9) (w 0x2261dd84fa810b 0x12f4382833f0c75 0x106c01f805908f6 0xb8a04dc1990252)) (q (w 0x1814220828908ce 0x58c25284e882c7 0x66417c855d09da 0x8b4128821082c7) (w 0xd641ae839b073e 0x121c24c87050662 0xfc05180a108f6 0x13d409483190136))) (q (q (w 0xc9c26f819902c6 0x1cc27b8489072e 0xe9c1bb85c4807f 0x14d438c409b87da) (w 0x26c1f182b10776 0xe434f803f09f6 0x26a01fc07309be 0x26e32e83e907c6)) (q (w 0xe9429a83e30721 0x62c04d8323095a 0x4a40f680848137 0xe4419f84f50c56) (w 0x2160c585df0cba 0x42427682ff04c5 0x85c30b855d0146 0xcdc19a84e90d06)))) (q (q (q (w 0x58e17c83450c8e 0x18ec0b4c0590979 0x11d40bd8705067e 0xd6424384810ab6) (w 0x58c27a81290632 0x13ec27b836907d2 0x1cc01f809b064e 0x214244803909be)) (q (w 0x1cc01f809b09f6 0xe424484f709be 0x1ce0c586ba807f 0x13a411785b509d9) (w 0xc441338367019e 0x10a42a4845503d2 0x12f402d817b0846 0x129c09482770502))) (q (q (w 0x7b41c8808509f6 0x197419184f500e6 0x13dc01f80390912 0x169c18840738316) (w 0x13b41c684e90c26 0x10a4118847508aa 0x1840bd8725084a 0x13dc01f80390912)) (q (w 0x4a403983690316 0xd6a042c3290646 0x1bbc10a409b8ce2 0x18404d823109da) (w 0x13dc01f80390912 0x9dc039837706d2 0x62c04284f50df2 0x10ec19c8268810b))))) (q (q (q (q (w 0xd1437c827700c2 0x168c1ac831909ea 0x6640f2843f08a6 0xbd20b1c18b03da) (w 0x133415480990ab2 0x115c38b83ef0a52 0xa0c134866305f6 0x66e0c58265042e)) (q (w 0xc640bd847f06b1 0x66c276419d8252 0x9dc04d822f0462 0x13d41a286f9066a) (w 0xc9c0b18061033a 0x1cc1b4808509f6 0x13dc01f84890316 0x18ac2ae807a80e7))) (q (q (w 0x26c11884ed0d3e 0x13dc01f848904ee 0x28c12c408580e6 0x4841dd83a9050e) (w 0x86c309833f06d6 0x11d4276838d09d2 0x13ec2128231085a 0x4a40ce817b0e4a)) (q (w 0xe4244832309ea 0x21403984f7007e 0x9ac10b833c8137 0x1c94242812308aa) (w 0x3220b1c23106b6 0x58c276855d0906 0xfc2448397064e 0x26e04d807309ee)))) (q (q (q (w 0x85409081870d79 0x32634f84a70c42 0x1af403d84ad0429 0x156c0bb817d0722) (w 0x32418b8359090e 0x1224042809b09f6 0x1cc34f84f70072 0xbe430b871c80f7)) (q (w 0x19bc24b84ed07e2 0x61c09084f70692 0x5dc21185650d3e 0x1ec1b4848902fa) (w 0x1aec039803f00c2 0x1a7c030807b06d2 0x79201fc03f00e6 0x7dc1d840738aaa))) (q (q (w 0x7241d684c280f7 0xd641c083430926 0xc6417684230b52 0xcda042c3c70a56) (w 0x18dc090409b8272 0xcdc1a38617042a 0x5a410c83d10246 0x1ec24485b3022a)) (q (w 0x1cda064c109007e 0x32426b817501a2 0xc9c24480b10132 0x1402058c4fb0332) (w 0x135c0b480d10e6e 0x2c42668113022e 0x13ec0cc84890212 0x34425184ec8163)))))) (q (q (q (q (q (w 0x4840f586050d1a 0x26c21183470a92 0x2140b484f502ee 0x1ec244817d0d52) (w 0xfc27d8199064e 0xc0c0b5853a810b 0x181426b80cf09da 0x10342a4817503d6)) (q (w 0x2643598435085e 0x7640ed8121099a 0x2c4042820d0392 0x1ec24484fb0332) (w 0xae42e2407b807e 0xe403d85410dba 0xecc02a407b89ee 0x192c05640558ac6))) (q (q (w 0xcd42fe84e9042e 0xd1c16982db05ba 0x1c12042c4fb0bf6 0x21427a83190c8a) (w 0x117c2bc8175099a 0x110421e8477081a 0xc9c0cc81e5087e 0x135c0ec805509f6)) (q (w 0xe424484f70242 0x7f40fb81fb03da 0xeec383403980f6 0xfc01c856680ab) (w 0x7bc0ca81e68073 0x1ee12a8214807f 0x8340a0870306c6 0xe41df83e307ce)))) (q (q (q (w 0x832042c3dd0562 0xdd41f281210282 0x17d4090409b8072 0x26c1f881fb03fa) (w 0xf7404283bf077a 0x9e204dc1db0c5e 0x18b413085ef0a62 0x5041a3814507d6)) (q (w 0xdcc16d84e907a6 0x13b2056c03905ba 0x13ec11e81990616 0x1abc18b80ad0ca6) (w 0x28c16981db0242 0xb741b982db09d2 0x59410640ad8072 0x19aa058c1fb07e2))) (q (q (w 0xdcc05880ad03ee 0x26c0ed803905ba 0xd54276409b8692 0xae417c855d09f6) (w 0x135c16e80a30d4e 0xe416982db09d2 0x2b604d8113040e 0x52418b82570429)) (q (w 0x15242c081eb0736 0x140427d84130332 0x135c2af83bd01a2 0x45c084803902d2) (w 0xf741d6809b0226 0x15f204dc1db015a 0x6c1d681c9062e 0x2b633b83d907c2))))) (q (q (q (q (w 0x1afa058c2030b5d 0x4241af84af062e 0x21430b855d04aa 0xeb409081fb0d4e) (w 0xdcc05883dd0cd2 0x13ec0cc80ad0cee 0x133404c80390dce 0xf0438d40858136)) (q (w 0x19dc0428215077a 0x176435240858072 0x2b601c864f07ba 0x13b4058c5e30429) (w 0xa1c16584e90512 0x85c2cb84fb073a 0x1604196832f062e 0x71c219842f08ee))) (q (q (w 0x26c26680990072 0x21427a81290b8e 0xcfc1a480ad075a 0xc0c30384ec8193) (w 0x135c117813705f2 0x7640ba81610242 0x10d41f0840d08ce 0xc940cc81c70192)) (q (w 0x2b41df83b309f6 0x26404284f50252 0x21604d84cd0072 0xca4192865702c1) (w 0x7ec01c837507e2 0x43c08040ad8242 0x5d426b81f90606 0xc5c1cd84990a52)))) (q (q (q (w 0x66405684f50036 0xf4c1d983f109f6 0x193c1ba83ad07ae 0x21401c812103f6) (w 0x6e04d84cd0132 0xfb41f783730b71 0x42a056c1f7077e 0xd8c192815309a2)) (q (w 0x195c2ae837306be 0xf6c16f83470c52 0x135a064c62d0236 0x126429481750c2e) (w 0x1abc0cc83170736 0xeb41d983e309f6 0x46c04d84cd0192 0x214056801b03b2))) (q (q (w 0x14a425840c98072 0x7f41cd84d70932 0xe435783f1062e 0x13c2087c1990132) (w 0xecc27d810f06e6 0x26c26683ad07a6 0x2b400d81d90236 0x43e0648039010a)) (q (w 0x6440cc854109f5 0x4a406882a50ac2 0xdcc27a84d7042a 0xfac1a381ed03fa) (w 0x32408783db07de 0x264056801b03b2 0x21404d84cd0072 0x21608586008037))))))) (q (q (q (q (q (q (w 0xd8c08681490991 0x6e414d865709da 0xfc434482b102fa 0x484337818d097a) (w 0x1a7c1b686ff030e 0x6c01c85670e12 0x28c16784e88137 0x5f40868105012e)) (q (w 0x26c37f818d097a 0x14e42a183330536 0x85412a83630292 0x1a7c1f886890562) (w 0x6c2b3836d0e12 0x61c357409b8072 0x159c056c36d0dfe 0xe424580390036))) (q (q (w 0x922064c01b0ace 0x13b406981e90c06 0x103c0f682f90aba 0xcb423c846708f6) (w 0xdb434f85df067e 0xc5c09485670072 0x135c04d84f50192 0xd8a069c01b03fa)) (q (w 0x137c071805b0da6 0xee41408535097a 0x11ec2ad80d30b36 0xd842ef833f065a) (w 0x159c01c836d0d3e 0xc5c00d84f50252 0x16e04d80c9064a 0x16c37f866f0d45)))) (q (q (q (w 0xdb404d80c9064a 0x6e01c801b0ace 0xe600d80610515 0xdfc0cc817308c5) (w 0xa4c27d405b8036 0x3261d284fa8137 0x13ea069c3a709f5 0xe5c1e240e38642)) (q (w 0x43e1cb8326820b 0xa7209cc3a109f5 0xa3c27d4141872e 0x58614884fa82a7) (w 0xe0a0b1c29709f5 0x6c15041658036 0x5ae1cb844682d3 0x13ea0b9c3970649))) (q (q (w 0x6c17241758baa 0x6561cb85cc82f7 0x1b320cdc61f09f5 0x6c173419d8036) (w 0x2ae05584fa833f 0xc220d0c01b07e9 0x6c36d41ab8036 0x6be00d830c835b)) (q (w 0x13ea0dcc01b0655 0x6c1ca41c3894e 0x7ae30d84fa83d3 0x13ea103c63f09f5) (w 0x1a1427d420b8cfa 0x8661f984fa8423 0xf3210dc59509f5 0x158c27d422b8036))))) (q (q (q (q (w 0x8c616184fa845b 0x112211ec42109f5 0x1b9c27d42498036 0x94600d82a28497) (w 0x87212ac67f09f5 0x6c232421d8036 0x96600d831484af 0x11b2130c01b0955)) (q (w 0x177427d42638036 0x99e38f84fa84cb 0x13ea032c01b00c9 0x42c27d42698e4e) (w 0x9ae00d84268217 0x13ea139c72f09f5 0x6c11442778d96 0x9e600d837e8453))) (q (q (w 0x13ea140c5b709f5 0x6c1784283876e 0xa2e00d85728513 0x163a147c6ef09f5) (w 0x19b427d4291872e 0xa5e00d85988527 0x13ea14dc01b0e59 0x6c39940cb8196)) (q (w 0xa8600d8738853b 0x123a151c30509f5 0x6c427d401b8036 0xa9632184fa8363) (w 0x13ea023c04709f5 0x9b427d415f82be 0xab62e884fa84db 0x13ea15cc3cb09f5)))) (q (q (q (w 0x15427d42bf8cde 0x21604284fa80ab 0x39603c80e501e9 0x5ea161c3410a29) (w 0x66414b42cb8332 0xb560ff8120859f 0xace10982b308d1 0x68216ec19101a5)) (q (w 0x61c35d42df8a52 0x95a172c1fb06f2 0x1a4423442e780b2 0xaf615e80d285db) (w 0x13a2178c18d0ad1 0xbb411180a5057a 0xac417d84ed09fa 0x1ab410a808d054e))) (q (q (w 0x434178800505f2 0xd2417280070212 0x7406642238c2e 0x51406642bd8d22) (w 0x7dc2b8838f0242 0x1a4410683e901da 0x4340c682e50d5a 0x3b630b82230212)) (q (w 0xa2a0a2c6830255 0xbb606c822380b6 0x5e2178c4370341 0x1b5c20081250302) (w 0x534111812581fa 0x9e42ad81f103de 0x13e406881a104c6 0x7cc0ac817682f3)))))) (q (q (q (q (q (w 0xe6a0f0c1e10346 0x52c0d2c31b034a 0x11140f081e50492 0x4a4093840308de) (w 0x71c06b80fb01aa 0x156c0cc822302f6 0x15e40d0840f086e 0x15b41cd41e18356)) (q (w 0x11bc0d181a70a7a 0x52c0a68403024a 0x3e414b826304f2 0x15e40f080a1013a) (w 0x6840d5855b086e 0x5e426e80f98332 0x1c20d3c0ed02f3 0x6ec2b7809500fa))) (q (q (w 0x20411e4071856a 0x1f610c839904d2 0x31a04ac3ad05b9 0xbc40e3407180e2) (w 0x7860c182e68377 0x9ba0f7c527046d 0x1182031c0630a4a 0x1640b441f181b2)) (q (w 0x7c60f8850e83e7 0x3c210cc6cf02d1 0x13b2019c033007a 0xb7c080403d83e2) (w 0x9a62de81ae83e3 0x1302088c1110965 0x12f2137c4bf0e0a 0x8320f9c09703e6)))) (q (q (q (w 0x14ec0fe80530d1a 0x42408681670166 0x94c001806b03e6 0x6413a82e905d6) (w 0x14e04180af0022 0x14c13f85750a49 0xba423982530886 0x2bc008801904ea)) (q (w 0xa1423940538106 0x14c14c8213015e 0x93413a41678106 0x166c00880190006) (w 0x84c2e180af02ce 0x20c02982990552 0xadc32782bc82cf 0x84c12682a90556))) (q (q (w 0x6413a80030532 0x1a1c03581670022 0x6604180af00a6 0x149434a84b50011) (w 0x640a982c90106 0x914332836280a7 0x54c03381b70a22 0x6405380530592)) (q (w 0x9d4122800880a7 0xb2404180a700a6 0x4429140538032 0x14c05481530592) (w 0x15da029c0190106 0xa44054851f0b36 0x14c0ca82a70106 0x19e00c82c50592))))) (q (q (q (q (w 0x6da035c11301e1 0x19c053859b0aee 0x65415380830522 0x6416282c900a6) (w 0x6404186b880cf 0x9d4117803c82cf 0x25c0b380a90022 0x641648083050e)) (q (w 0x8140fe825c807b 0x3c008864f07de 0xf435c81090152 0xb240ca82a700ce) (w 0x640298291058a 0xb24033864d0106 0xabc221400f8032 0x110c00880090bae))) (q (q (w 0x641648083001e 0x9d40418356801f 0x131201ec0190592 0xb0c19f822b07be) (w 0x784260826f0632 0x154c09481ab08ea 0x13d40d084370252 0xc031852109f2)) (q (w 0xa1c04b8237007a 0x43c14682c9058a 0x146400780190136 0xbba01ec019051a) (w 0xb2404180090022 0x460078019007a 0x12ba029c40b0371 0x9d2033c1010222)))) (q (q (q (w 0xb60788033005a 0xb435b805b020d 0x173a016c0670212 0x6bc206802d006a) (w 0x20c04b80030152 0xb240ca82a70556 0xb600c803d058a 0xb412685f10011)) (q (w 0xb240ca82130106 0x3c00c803d058a 0xce32f8062805b 0x7c202dc0970431) (w 0x25c02d81530a4a 0x64164802d007a 0x2cc1c5820c80b7 0x4340fe80e107e2))) (q (q (w 0x54c007803d0a4a 0xc0548019005a 0x142402d81090106 0x12ea02dc0190592) (w 0x14cc27b406385c6 0x13e403180590306 0x6bc0d084670ab6 0xa1c02d82f90066)) (q (w 0x54c0f7800f007a 0x4400c82c9005a 0xb1c16c8522801f 0x90c06e82f68023) (w 0xb609485f88033 0xce0d5840909ea 0x102401682ed09dd 0x6430580970356)))))))) (q (q (q (q (q (q (q (w 0x6600180af001e 0x7f430b80ab0bed 0x182c00c82730646 0xc05780a9001e) (w 0x153401980468033 0x44c077806b0a8a 0x42016c04b0476 0x2e42a8802d006a)) (q (w 0x3c00c80b50176 0xc05480af012e 0x185c0fe80e08023 0x3ba00cc11301ba) (w 0x1544025811303fa 0x2a405780b50032 0x4fc30e40198006 0xc05480b70226))) (q (q (w 0xce0a0810a805b 0x3bc0248043031d 0x2dc0168715083a 0xb600180a90226) (w 0xb406685c90d21 0x6400180a90226 0x3d403d80408033 0x1240ae81f900d2)) (q (w 0x3d2016c113041a 0x1c4c07a403d8602 0x5dc0a482150096 0x12e408981a10ab6) (w 0xb4090871700d2 0x44089820d02fa 0x64048808f0166 0x660fe80030152)))) (q (q (q (w 0x1c5c016c4b90515 0x25c1454041819e 0x25c067802c808f 0x1ba016c0110032) (w 0x38202dc0b70412 0x48404780638c2e 0x44c016805b03f2 0x7f4020802f006a)) (q (w 0x2a4008801901ba 0x187200cc0970006 0xb608981d70316 0x3dc0b580dd0215) (w 0xd3c025813d01de 0x1aac11382db0aa2 0x23c001860f0712 0x91c02580f6805f))) (q (q (w 0xc01086ab0aa2 0x61c090802f011e 0x10740898715031a 0x1bc25c80468043) (w 0x12407780cf006a 0x2cc05b8691030e 0x64016841d0042 0x2bc05481130022)) (q (w 0x6635c80118006 0xa72010c2f10389 0x45408b84d701a2 0x53c144402d8212) (w 0x182c007870c805f 0x3ca023c6290083 0x8da024c30101b6 0x90402082210c92))))) (q (q (q (q (w 0x16e07183ce8097 0x1672033c07f0bb5 0x178c1524069851a 0xfc2035c0e3055a) (w 0x1414105836d0916 0x19e4168809b0066 0x1894112858d0422 0x1a72002c0e3000a)) (q (w 0x8e404286af0b26 0x1ac10a837303d6 0x992035c0e30336 0x894279407b8112) (w 0x14ca002c005002e 0x7b40f2401780a6 0x1fe0fe871680a7 0x20e0cf809502f5))) (q (q (w 0x170a008c0070021 0x117420f40338066 0xa9c34940858146 0x25612182f705e6) (w 0x5cc37982fb04ed 0x90c14f83630d62 0x2a604a80350076 0x9c42c380690a69)) (q (w 0x25401a82430006 0x184416784c080d3 0x18f2055c1af081a 0x33c05580af80fa) (w 0x2ae0548323012a 0x2540548323015d 0xd3429f8502815f 0x7b401487170dc2)))) (q (q (q (w 0x98c01f81710392 0x4a413c853d0332 0xb3c27f84db099e 0x28c274809d0132) (w 0x10dc20781030016 0x6840f4840d0ab6 0x33c05580af035e 0x254054806901ba)) (q (w 0x13a405182228017 0xfc09240ab819e 0xb3c36484db02fe 0x156c207822301fa) (w 0x2c27c80af0342 0x33c01280a900d2 0x2aa005c09501ba 0xd4121800b0942))) (q (q (w 0x14dc0694025812a 0x58411f82b10566 0x1c08686ad0d86 0xd4250855701ba) (w 0x90c12a81090006 0x9400580950076 0x214143859c804b 0x9413a8217019e)) (q (w 0xd412184a109d2 0xdc2005c00b012a 0x9613d836f09a2 0x79a01ac23302a1) (w 0x131a015c1e50056 0x8c201dc4e5039e 0x80407b403f81c6 0x740624069809a)))))) (q (q (q (q (q (w 0xb5c1364085814e 0x24c180810a812b 0x7740fc4093812a 0x6d40d480d28153) (w 0x52c0a685548157 0x68420781e704c2 0x13b427580e0815f 0x119c14381630136)) (q (w 0x6cc16581af0156 0x73c09081f5041a 0x133404c84fd0152 0x8340fc86228153) (w 0x149401180748157 0xb2c04980950d2a 0x7541018121009a 0x42405480ab0392))) (q (q (w 0x1ca011c4cd0132 0xd40bb815b03be 0x137c36383590c32 0x49c19b856b062e) (w 0x103c2d181c50b22 0x6e4206855b086e 0x53c14d81af0342 0x76427b84cd0132)) (q (w 0x4bc0e481430276 0xd601181090c3a 0x1872049c5910375 0x164401040958212) (w 0x4ec16582810043 0xd404a81c90286 0x8e26680990046 0xb2c010800500a9)))) (q (q (q (w 0x6140c48121031a 0xa0c002834c806b 0x73c27e83b101f2 0x26427c80e7006a) (w 0x6240c2812103ea 0x162668023031a 0x3e4141824b0699 0x13340e784fd0762)) (q (w 0xb24279403589f2 0x8402a807b00d6 0x1409580350596 0x614090809903ea) (w 0x39c011818d0312 0x1623586ad099a 0x13c10a402180fe 0x24405e806f0047))) (q (q (w 0x48201ac20d01c2 0x3d2027c08b00d2 0xd4048854b0046 0x8340e9804f01c2) (w 0x2fc00a402383fa 0x56026800901ee 0x8340e980210241 0xd6002810903fa)) (q (w 0x7432083010029 0x37401e40158012 0x1401a804d002a 0x5608481fd041a) (w 0x7f400a808b0091 0xb3200ac109000a 0x1c842a380870182 0x22c090804d01ca))))) (q (q (q (q (w 0x1d2003c007014a 0x8c07580330a4a 0x24405f80bd059a 0x8340e9800700c6) (w 0x460088008803b 0x74c00380190039 0x840848005041a 0x179a003c1fd002a)) (q (w 0xc1c03c4015814e 0x30c063806d0aa2 0x3da00cc08f014a 0x6400480430c2e) (w 0x4840e9808f002a 0x6140108109000a 0x142003c1fd000e 0x562a880c10b7e))) (q (q (w 0xb940bc8163059a 0x4240c2820d014a 0xdec10a4019800a 0x2dc022803102da) (w 0x762f682cd0012 0x4dc010c01b09ed 0x8a409c82f901d2 0xa1c04d84ed0a5e)) (q (w 0x5e41338015003a 0x14dc068800505ca 0x640848185041a 0x1400387170242) (w 0x5400384d6802b 0x32a00cc1fb002b 0x23432d401d85b6 0x8e03b80cd04ce)))) (q (q (q (w 0xc6388870902e5 0x13da019c00702f1 0xaac06f86b7059e 0x154403b80cd011a) (w 0xcc0d385690062 0x4840c4801f03ae 0x7ec00380050212 0xc12e4031802a)) (q (w 0xd2c0a3867b025a 0xdcc07186ae8007 0x742a880030042 0x7b4090801f0046) (w 0x1c01884d701a2 0x8141018109000a 0xe00a81fb002a 0x75c2b485510045))) (q (q (w 0x63400c8121003e 0x42400a80310006 0x1cd2001c007000a 0xc0e98109031a) (w 0x42439a4015800a 0x66002800303a6 0x59419f82810a19 0x2140ce8145091a)) (q (w 0x97c20c83690aa2 0xa4c04482bf00aa 0x74c08481f702f2 0x13e40be8003000a) (w 0xe00c8007002a 0x4740c780ed0d41 0x7d4106808f023e 0x140e98003021a))))))) (q (q (q (q (q (q (w 0x29400840078212 0x46001810d000a 0x7f4172868f0419 0x1c351810d0212) (w 0x42003c003000a 0x1aa002c005014e 0x1408680e701f2 0x16001800709f2)) (q (w 0x164008c01709ed 0x12f200ac4bd0a0e 0x5400284f503c2 0xe00384f90006) (w 0x57a002c52504e1 0x36427640078aba 0x5e05185f8802b 0x6bc2068015083d))) (q (q (w 0x1244138401989d2 0x85c127401d845e 0x36401c84de803f 0xdc10f402189da) (w 0x6c401f402384fa 0xc6071817502c2 0x71a019c23d09d1 0x28c019403583c6)) (q (w 0xae410a4033812e 0x1e1038006806f 0x13b201ec48b0159 0xa1c2d0404380ca) (w 0x135c251872303fa 0x18401c8501019e 0x6ac20685790332 0xeba022c021035e)))) (q (q (q (w 0x40c167814b0dd6 0x15e40d7840d04f2 0x6640d584090dc2 0xfbc0ff81048093) (w 0x1ba40fe81130606 0x131c02480cf09a6 0x28c04e809909d2 0x11427280210652)) (q (w 0xc0c38b82d48093 0x10040aa84b903fa 0xec00683f90226 0x35426981cd0396) (w 0x5ec0e38027019e 0x1024024816903d2 0x11427281990356 0x33c01c400d8042))) (q (q (w 0x13a40068021047a 0x96426f80970146 0x189c166400d89be 0x9e0ed82db0832) (w 0x26427484cd0332 0x6ac2bc80970146 0x11612c800d0077 0x2642748027098d)) (q (w 0x9e0cc80970146 0x11401386c702d1 0x11600681ab0af2 0x84051800709d1) (w 0x1840b48045001a 0x54081400789be 0xe1402b81af081a 0x25c05184e9001b))))) (q (q (q (q (w 0x46c2c54021800e 0x175c26a835104b6 0x4c087856b0096 0x2c14a80090b1a) (w 0x10411083850042 0x1c04b80a309d2 0x1cc2009c0430013 0xa6c26b82fd0122)) (q (w 0x66406886c30492 0x33c29684bd09ee 0x5a40f4805700b2 0x260048013000e) (w 0xb6c02b830f0995 0x28c2748041070a 0x1c0218013812e 0x8600481af081a))) (q (q (w 0x19e201dc03b0011 0x1b0a022c04105ae 0x92425e81ed0dbe 0x15c27b819900b2) (w 0x7a402b80cf0a5a 0x24010803b02d2 0xc740174009800e 0x14b4117847109ee)) (q (w 0x17c067851d0d02 0xb7c189841f00ae 0x8600480070652 0x1614041402f89d2) (w 0xb4c00584fd0d82 0x26c25480970082 0x2e01780070012 0xbe27480a30086)))) (q (q (q (w 0xbc02180970019 0x1832005c0070016 0x360a78289080a 0x11425482bb00cd) (w 0x104023809b05b6 0x24003802109d2 0x6600c80098016 0x6bc0b4840d0025)) (q (w 0x884023825300ae 0x1c00580190012 0x26071803c800f 0x2e0078081007d) (w 0x832007c2db0c5d 0x4e0be816f00a6 0x52c20184710349 0xac0f280d50d02))) (q (q (w 0x15e40cc82630dea 0x49c0d0840f0356 0x88c07d86388033 0x72400b80130032) (w 0x5ec204855b081e 0x28c08481ab0342 0x660cc800309d2 0x17a2010c329000e)) (q (w 0x155403986d10b62 0x160c098817f024e 0x102407d80d702ee 0x684207855b0356) (w 0xae0a7800309d2 0x15c0c8828f0d85 0x13dc015828b052e 0x8402d80a309f2)))))) (q (q (q (q (w 0xbe003800309d2 0xee07d86990021 0x1bcc01fc22f0019 0x7f41f882a3032e) (w 0x16426082970606 0xa2c02b805f00ba 0x16c017810d0076 0xc27480a30652)) (q (w 0x17a2017c021000e 0x49c10685550392 0x7f40be818102fe 0x35c1e480110b06) (w 0x6ac204810901f6 0xc27481a10ab6 0xfc002403b89ee 0x1740fe82a3032e))) (q (q (w 0xa2c14b805700be 0x13a405183290076 0x13dc010802f0006 0xda43154005800e) (w 0x8bc18e82710d36 0x174375800d08de 0x65c0f6805700be 0x1adc30282a10516)) (q (w 0x13dc0a7800509da 0x8401780a30652 0x6b42d481a1081e 0x16003800309d2) (w 0x13e201fc0230429 0x7e4357836902ca 0x1c4132404181c6 0x9a402082870d5a)))) (q (w 0xa04279833f042e 0x71c0e481230026 0x70c0c8800b0bd2 0x38c01182a5007e) (w 0x1234204840f000a 0x4240ce81ab0342 0x1c00184e90146 0x58042)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(1,1761313),(2,131956899176593),(3,1892384),(4,132506923622514),(6,34458333921656550453231622),(7,136904768675993),(8,15703867406),(10,1785883),(11,170432020537382),(12,7718354977),(13,7181139994),(14,1085481319179837456),(15,846853148445275145374047322130),(16,1892467),(18,132506923425997),(19,13651712124109699268631),(20,747734221765796387574675292166),(21,62129587888155),(22,1319057),(23,131956899274959),(24,1058472920723660914),(25,120406858940439),(26,1396139526535208982),(27,968386080339574898),(28,5301862426),(29,8855491117550693261339),(30,16175161570),(62,124259512541298),(73,15435448342),(79,170430141087763),(85,6789194545029247639697),(87,32988033400838),(88,129207784661204),(100,134155586650226),(113,129208120270962),(129,157232310468622),(134,10470162465),(140,222104838832168),(153,1612345298024603689),(171,103365905481785),(176,120410819158130),(180,2147663886),(185,15436898419),(206,413),(208,432),(213,420),(214,416),(215,428),(240,7584145425),(244,2147696662),(263,12027736546106740891654),(269,120410214711410),(270,3221569574),(278,136904365719666),(295,846853145309220564801958363154),(296,113652751966364216383176756),(299,6912606222),(300,5301862422),(304,4026875930),(305,7718010906),(309,6912557070),(316,7717863450),(325,1745010702),(331,7181058074),(334,10200809498),(337,117110606110834),(348,968391028141899890),(352,157232310493206),(359,7718395930),(376,311),(393,157236001505294),(434,8670987648569556943002),(484,131956025983003),(510,216055242899462),(511,218254266155014),(512,213308745809960),(516,3449143),(518,3514655),(523,129206509478058),(527,157236001505306),(533,4206335084793312657414),(545,1058466322848465038),(550,132505983885488),(559,3514711),(570,3449191),(603,166033437286448),(613,119856968712215),(627,119861129461783),(632,136904768585912),(649,1058459725644046478),(651,126458467762203),(653,1612398074918617126),(661,166033168400426),(662,1058466322848104590),(670,170432020283430),(679,120410416455834),(680,119311441690777),(682,229707772936142854),(685,3547439),(700,3449203),(701,126458467663911),(705,166033436753934),(712,1884199),(719,131951865233435),(724,3416427),(725,1630433370859986986),(754,129207784562893),(776,157232310468625),(780,157235464585238),(782,101166882226333),(789,15839404220),(792,15839494301),(794,65288783422205408773849233),(797,132506722099345),(832,27447746566),(858,126457662259239),(859,14631010331),(867,1687567),(875,26105536522),(880,170432422887465),(881,11438341440277997469723),(882,234211372563652614),(885,27179237391),(889,1067469673812541582),(901,136354072559643),(907,103365435662481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2199549,get4 s2199549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2199549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x8bc13886f30c55 0x7f40cb800d0546 0xa5c02b805f00ba 0xca427b803b0516) (w 0xbc00184e90146 0x1c002810d0042 0x7f415182148017 0x38c003810d0bca)) (q (w 0x16002800b0042 0xa2a005c02b09f1 0x28c00580138d8e 0xc27484f7000a) (w 0xec35b4023800e 0xc407180b08057 0x4a011c0210046 0x13a4051802f802a))) (q (q (w 0x8c00280070006 0x116400f8274800b 0x65c0068001045e 0xa5c02b805f00ba) (w 0x6bc22f80a30516 0x33c2a7821a803f 0x8419482e1003e 0x1c00184e909ee)) (q (w 0x65c00e800c803f 0x15c02f805d00b2 0x28c194828b052e 0xc274801f002a) (w 0x1c27b80050042 0x5842268214803b 0x3411782f705e6 0x442c1817d024e)))) (q (q (q (w 0x33c07d80d701aa 0x6842ad84f70652 0x1401080a30026 0x74003800309d2) (w 0x13a4051801d005e 0x8400480070006 0xc0c3184005800a 0xb3c2c886e2800f)) (q (w 0x6ac204814f0332 0x1427b81a10ab6 0x6409480168013 0xbca008c00309d2) (w 0x1e18180070b56 0x4e0c0817f0aa9 0x12dc09481c70b3e 0x35c02f800709b2))) (q (q (w 0x107c18982c1019e 0x13a427b814f0146 0x6bc206800900fa 0x6842ad81ab0812) (w 0x1419181ad0b52 0x5f40ab81c48033 0x8d200ec4b70252 0x113c006824f041e)) (q (w 0xff400e845908a2 0x65c0f6800107fe 0xa5c00d805f00ba 0x28c00586190516) (w 0x10242ad80190212 0x6ac0d0840d08be 0xb8403e84e9035e 0x2427b80050646))))) (q (q (q (q (w 0x1b8c02f80128003 0xf2425b812904d6 0x10240a7851701ae 0x2e0d0855b0356) (w 0x13f412881350aa9 0x8b410e849b02b2 0x6fc0de805d0dd6 0x27405081910326)) (q (w 0x7a414b801b0206 0x6bc24f840d0016 0x53c0028323033a 0x2e000800909ee) (w 0x10242ad801d09e9 0x6c0d581a103da 0xc274802b0146 0x14000800b0212))) (q (q (w 0x14b426f400189ee 0x1ad40e3400b80ae 0x5f430e400d84b2 0x132c0e4811704ae) (w 0x71c29e84bb01fe 0xf2435b857b03c2 0x6ac20480d90a2e 0x13c200cc199000a)) (q (w 0x9c0978417069a 0x1400083c703a2 0x14aa00fc1c90132 0x138c010c1e30026) (w 0x17c296800d09c2 0xcc0b4825900ae 0x6ac20480cf01ae 0x3a006c1a10ab6)))) (q (q (q (w 0x72c196870b067e 0x11c40e086e5063e 0x1a040f1814b0302 0x139c265826b04ae) (w 0x11d420480ff0142 0x142bd85170356 0x17c010400f81b2 0x15ec0078169038e)) (q (w 0x36406b85170792 0x6842ad81ab0812 0x18d4055400f800a 0x95c1b2817d0aa2) (w 0x1b8c07f84d70292 0x406780d10032 0x12f401681a10ab6 0x5cc27a84f903c2))) (q (q (w 0x133404b853d0392 0x13a40cc80930132 0x6ac2048591002e 0x1b8427e4017800a) (w 0x1b5c21c801f0802 0x1bac0d181490296 0x40c131827900ba 0x24c04e80170072)) (q (w 0x6bc20681990a7a 0x16440d585790812 0x340074017800a 0x852006c353000a) (w 0x15c27482b90a26 0x107c14e84df012e 0x3401c81e90206 0x13e40f084bd002e)))))) (q (q (q (q (w 0x40d7840d09ea 0xbc4008400d800a 0x4a401a826a801f 0xc27480a301f6) (w 0x10ac28d84428023 0x15c02f805d0d8e 0x16440cb80110516 0x102423a800f0126)) (q (w 0x41a984f50356 0xc27480a3000a 0x3c0064017801a 0x660ac8028801f) (w 0x10ac0a581330aa9 0x4c0cb81c5043a 0x24c2c8805f00ba 0x3c145840908ea))) (q (q (w 0x13d427c80150356 0x140008353002e 0x3400184e90146 0x140b9803c8003) (w 0x1a004c0010012 0x13dc0d685a9029e 0x33c00a80d109ae 0x9640058168800f)) (q (w 0x33c00a8033000e 0xf5410640078012 0xb431d80c9069e 0x7b425e817d0e2e) (w 0x184425b84df0322 0x156c01c82970036 0x6bc0d0829d081a 0x13d4000832309ee)))) (q (q (q (w 0x2e0038009000a 0x28c012803709d1 0xa740f484df012e 0x24003800b0072) (w 0x6405740018002 0x64c09986eb0232 0x27c0e381c50856 0x17c02e84f50252)) (q (w 0xa2c20484750ab6 0x13a405181ab0342 0x7b413040078006 0x156c0a78011003a) (w 0x13dc0d581a10812 0xc27480a30212 0xbc4008400989ea 0x2e002800109ea))) (q (w 0x2c0498199000d 0x13a4051800906a6 0x280010006 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h96 h97 h100 h112 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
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
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have good : Claims4 f s2199549 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u126 Z1546 126),Z3323,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z446 65),Z2053,Z3805,(R u65 Z446 65)⟩,⟨(R (R u15 Z747 15) u31 31),Z2364,Z4154,(R (R u15 Z747 15) u31 31)⟩,⟨(R u23 Z1189 23),Z2870,(R u23 Z1189 23),(R u23 Z1189 23)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1789,Z3496,(R (R Z190 u66 66) u100 100)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u34 Z2125 34),Z3861,(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2525,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2946,(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z244,Z1892,Z3595,Z244⟩,⟨Z611,(R Z2196 u59 59),Z3913,Z611⟩,⟨(R u82 Z1009 82),Z2652,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3007,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R u98 Z1949 98),Z3735,(R u23 (R u15 Z320 15) 23)⟩,⟨(R (R Z667 u79 79) u93 93),Z2276,Z4108,(R (R Z667 u79 79) u93 93)⟩,⟨(R u82 Z1109 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u29 Z1455 29),(R (R Z3122 u123 123) u128 128),(R u29 Z1455 29),(R u29 Z1455 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 (R u95 Z1637 95) 96),Z3333,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),Z2076,Z3817,(R u65 Z452 65)⟩,⟨Z777,(R Z2377 u112 112),Z777,Z777⟩,⟨(R u96 Z1225 96),Z2898,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1795 u97 97) u100 100),Z3542,(R u1 Z206 1)⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z2151 98),Z3875,(R (R Z559 u79 79) u91 91)⟩,⟨(R u27 (R u23 Z935 23) 27),Z2594,(R u27 (R u23 Z935 23) 27),(R u27 (R u23 Z935 23) 27)⟩,⟨(R u82 Z1316 82),(R Z2963 u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z281,(R Z1900 u97 97),Z3620,Z281⟩,⟨Z615,Z2211,Z3929,Z615⟩,⟨Z1023,Z2691,Z1023,Z1023⟩,⟨Z1394,Z3087,Z1394,Z1394⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z1983 u55 55),Z3741,(R (R Z350 u79 79) u87 87)⟩,⟨Z687,Z2307,(R (R Z4115 u48 48) u112 112),Z687⟩,⟨(R u82 Z1120 82),Z2753,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R u126 Z3223 126),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3341,(R u65 Z125 65)⟩,⟨Z498,Z2096,Z3832,Z498⟩,⟨Z814,(R u63 Z2399 63),Z814,Z814⟩,⟨Z1235,(R (R Z2909 u119 119) u128 128),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z226 65),Z1866,Z3575,(R u65 Z226 65)⟩,⟨Z565,(R u98 Z2160 98),Z3883,Z565⟩,⟨(R u18 Z971 18),(R (R Z2620 u55 55) u59 59),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u82 Z1325 82),(R (R Z2990 u50 50) u62 62),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z289,(R u34 Z1911 34),Z3665,Z289⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R Z2222 u111 111) u123 123),Z3938,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u29 Z1043 29),(R (R Z2699 u100 100) u114 114),(R u29 Z1043 29),(R u29 Z1043 29)⟩,⟨(R Z1420 u32 32),(R Z3096 u59 59),(R Z1420 u32 32),(R Z1420 u32 32)⟩⟩,⟨⟨Z402,(R (R Z2008 u111 111) u119 119),Z3774,Z402⟩,⟨Z719,(R (R Z2325 u111 111) u125 125),Z4129,Z719⟩,⟨(R u23 Z1132 23),Z2783,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u29 Z1508 29),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1752,Z3465,(R u65 Z129 65)⟩,⟨(R u27 (R u15 Z518 15) 27),(R Z2112 u97 97),Z3841,(R u27 (R u15 Z518 15) 27)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2499,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R (R Z2933 u59 59) u61 61),(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u65 Z233 65),Z1881,Z3586,(R u65 Z233 65)⟩,⟨Z600,Z2170,Z3906,Z600⟩,⟨(R u82 Z997 82),(R Z2643 u119 119),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R u126 Z2997 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R u98 Z1942 98),Z3703,(R u23 (R u15 Z308 15) 23)⟩,⟨(R u29 (R u15 Z634 15) 29),Z2253,Z3955,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u18 Z1087 18),(R (R Z2722 u55 55) u61 61),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u96 Z1438 96),(R (R Z3118 u123 123) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z437 65),Z2021,Z3791,(R u65 Z437 65)⟩,⟨(R u15 Z725 15),Z2329,(R (R Z4137 u48 48) u112 112),(R u15 Z725 15)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u126 Z2794 126),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u96 Z1540 96),Z3317,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R u95 Z1633 95) 96),Z3325,(R u65 Z24 65)⟩,⟨(R u65 Z447 65),(R (R Z2059 u100 100) u112 112),Z3806,(R u65 Z447 65)⟩,⟨(R (R u15 Z748 15) u31 31),(R u126 Z2365 126),Z4160,(R (R u15 Z748 15) u31 31)⟩,⟨(R u23 Z1192 23),(R Z2881 u55 55),(R u23 Z1192 23),(R u23 Z1192 23)⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),Z1790,Z3538,(R (R Z191 u66 66) u100 100)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u34 Z2131 34),Z3864,(R u27 (R u15 Z531 15) 27)⟩,⟨Z917,(R (R (R Z2537 u81 81) u97 97) u114 114),Z917,Z917⟩,⟨(R u18 Z1299 18),(R (R Z2959 u123 123) u125 125),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z275,Z1893,Z3596,Z275⟩,⟨Z612,Z2198,Z3914,Z612⟩,⟨(R u82 Z1011 82),(R Z2673 u50 50),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R u126 Z3010 126),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨Z330,(R u98 Z1950 98),Z3737,Z330⟩,⟨(R (R Z668 u79 79) u93 93),(R Z2299 u61 61),Z4110,(R (R Z668 u79 79) u93 93)⟩,⟨(R u82 Z1113 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u29 Z1464 29),(R u126 Z3220 126),(R u29 Z1464 29),(R u29 Z1464 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 (R u95 Z1640 95) 96),Z3335,(R u1 Z99 1)⟩,⟨Z486,(R Z2089 u33 33),Z3823,Z486⟩,⟨(R u15 Z778 15),(R u63 Z2394 63),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u96 Z1226 96),Z2901,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1796 u97 97) u100 100),Z3543,(R u1 Z211 1)⟩,⟨(R (R Z561 u79 79) u91 91),(R u98 Z2152 98),Z3880,(R (R Z561 u79 79) u91 91)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R (R Z2615 u55 55) u59 59),(R (R (R Z964 u81 81) u87 87) u91 91),(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u82 Z1319 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z282,(R Z1901 u97 97),Z3633,Z282⟩,⟨Z616,(R (R Z2217 u111 111) u123 123),Z3930,Z616⟩,⟨(R u29 (R u23 Z1025 23) 29),(R (R Z2694 u100 100) u114 114),(R u29 (R u23 Z1025 23) 29),(R u29 (R u23 Z1025 23) 29)⟩,⟨(R u27 Z1398 27),(R Z3092 u59 59),(R u27 Z1398 27),(R u27 Z1398 27)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z1984 u55 55),Z3756,(R (R Z351 u79 79) u87 87)⟩,⟨Z715,Z2320,Z4122,Z715⟩,⟨(R u82 Z1121 82),(R (R Z2779 u50 50) u62 62),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),Z3462,(R u65 Z126 65)⟩,⟨(R Z509 u66 66),Z2102,Z3835,(R Z509 u66 66)⟩,⟨(R u96 Z815 96),(R u63 (R u15 Z2401 15) 63),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R (R Z2910 u119 119) u128 128),(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R u65 Z227 65),Z1868,Z3577,(R u65 Z227 65)⟩,⟨Z594,(R u98 Z2161 98),Z3884,Z594⟩,⟨(R u18 Z972 18),Z2623,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1328 82),(R u126 Z2992 126),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1932 98),Z3684,(R Z296 u66 66)⟩,⟨(R u29 Z628 29),Z2223,Z3949,(R u29 Z628 29)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2700,(R (R (R Z1070 u81 81) u87 87) u93 93),(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R u96 Z1432 96),Z3111,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z404,(R (R Z2009 u111 111) u119 119),Z3786,Z404⟩,⟨Z720,(R (R Z2326 u111 111) u125 125),Z4131,Z720⟩,⟨(R u23 Z1141 23),(R u126 Z2787 126),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R (R Z1526 u32 32) u62 62),(R u63 Z3235 63),(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1763,Z3467,(R u65 Z130 65)⟩,⟨(R u15 Z519 15),(R Z2114 u97 97),Z3848,(R u15 Z519 15)⟩,⟨(R u82 Z906 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1271,(R (R Z2934 u59 59) u61 61),Z1271,Z1271⟩⟩,⟨⟨(R u65 Z237 65),Z1882,Z3591,(R u65 Z237 65)⟩,⟨Z601,(R Z2191 u59 59),Z3908,Z601⟩,⟨(R u82 Z998 82),(R (R Z2645 u119 119) u123 123),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1334 82),(R u126 Z2998 126),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u23 Z310 23),(R u98 Z1943 98),Z3718,(R u23 Z310 23)⟩,⟨Z651,Z2259,Z3956,Z651⟩,⟨(R u18 Z1089 18),(R (R Z2724 u55 55) u61 61),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u96 Z1439 96),(R (R Z3119 u123 123) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R u65 Z440 65),Z2040,Z3792,(R u65 Z440 65)⟩,⟨(R u15 Z726 15),(R u126 Z2361 126),(R (R Z4138 u48 48) u112 112),(R u15 Z726 15)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u126 Z2799 126),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z3318,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u95 Z1634 95) 96),Z3327,(R u65 Z25 65)⟩,⟨(R u65 Z449 65),(R (R Z2063 u100 100) u112 112),Z3808,(R u65 Z449 65)⟩,⟨(R (R u15 Z749 15) u31 31),(R u126 Z2374 126),Z4165,(R (R u15 Z749 15) u31 31)⟩,⟨(R u96 Z1222 96),(R Z2884 u55 55),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z194,Z1792,Z3539,Z194⟩,⟨Z542,(R u98 Z2145 98),Z3866,Z542⟩,⟨(R u27 (R u23 Z922 23) 27),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u27 (R u23 Z922 23) 27),(R u27 (R u23 Z922 23) 27)⟩,⟨(R u18 Z1303 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z276,Z1894,Z3603,Z276⟩,⟨Z613,Z2200,Z3916,Z613⟩,⟨(R u82 Z1012 82),Z2680,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z3015 u114 114),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨Z333,Z1958,Z3738,Z333⟩,⟨(R (R Z670 u79 79) u93 93),(R Z2300 u61 61),Z4112,(R (R Z670 u79 79) u93 93)⟩,⟨(R u82 Z1115 82),(R Z2751 u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R u126 Z3221 126),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u96 Z1658 96) u128 128),Z3337,(R u1 Z100 1)⟩,⟨Z489,Z2091,Z3826,Z489⟩,⟨(R u15 Z779 15),(R u63 Z2396 63),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u96 Z1228 96),(R (R Z2906 u119 119) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1802 34),Z3572,(R u65 Z221 65)⟩,⟨(R (R Z563 u79 79) u91 91),(R u98 Z2154 98),Z3881,(R (R Z563 u79 79) u91 91)⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R (R Z2616 u55 55) u59 59),(R (R (R Z969 u81 81) u87 87) u91 91),(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u82 Z1322 82),Z2965,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z287,(R Z1903 u97 97),Z3639,Z287⟩,⟨Z617,(R (R Z2219 u111 111) u123 123),(R (R Z3931 u48 48) u112 112),Z617⟩,⟨(R u29 (R u23 Z1037 23) 29),(R (R Z2696 u100 100) u114 114),(R u29 (R u23 Z1037 23) 29),(R u29 (R u23 Z1037 23) 29)⟩,⟨(R u27 Z1403 27),(R Z3093 u59 59),(R u27 Z1403 27),(R u27 Z1403 27)⟩⟩,⟨⟨Z391,(R (R Z2005 u111 111) u119 119),Z3763,Z391⟩,⟨Z716,(R (R Z2323 u111 111) u125 125),(R (R Z4124 u48 48) u112 112),Z716⟩,⟨Z1126,(R u126 Z2781 126),Z1126,Z1126⟩,⟨Z1500,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z3463,(R u65 Z127 65)⟩,⟨(R Z510 u66 66),Z2103,Z3837,(R Z510 u66 66)⟩,⟨(R u96 Z817 96),(R u63 (R u15 Z2402 15) 63),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u29 Z1242 29),(R Z2911 u128 128),(R u29 Z1242 29),(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1874 u33 33),Z3578,(R u65 Z231 65)⟩,⟨Z595,(R u98 Z2163 98),Z3885,Z595⟩,⟨(R u18 Z983 18),(R (R Z2641 u119 119) u123 123),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1329 82),Z2994,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1936 98),Z3686,(R Z298 u66 66)⟩,⟨(R u29 (R u15 Z630 15) 29),Z2233,Z3951,(R u29 (R u15 Z630 15) 29)⟩,⟨Z1076,Z2719,Z1076,Z1076⟩,⟨(R u96 Z1433 96),Z3112,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨Z405,(R (R Z2010 u111 111) u119 119),Z3787,Z405⟩,⟨Z721,(R Z2327 u125 125),(R (R Z4135 u48 48) u112 112),Z721⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u126 Z2788 126),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u96 Z1538 96),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨Z172,(R Z1768 u33 33),Z3488,Z172⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z2115 u97 97),Z3854,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u82 Z907 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R Z2935 u59 59) u61 61),(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z238 65),Z1886,Z3593,(R u65 Z238 65)⟩,⟨Z605,(R Z2193 u59 59),(R (R Z3909 u48 48) u112 112),Z605⟩,⟨(R u82 Z1000 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u27 Z1344 27),(R u126 Z3003 126),(R u27 Z1344 27),(R u27 Z1344 27)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u98 Z1944 98),Z3719,(R u23 (R u15 Z314 15) 23)⟩,⟨Z653,Z2265,Z3957,Z653⟩,⟨(R u82 Z1103 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1444 u91 91),(R (R Z3120 u123 123) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨(R u65 Z441 65),Z2041,Z3799,(R u65 Z441 65)⟩,⟨(R u15 Z729 15),Z2362,(R (R Z4139 u48 48) u112 112),(R u15 Z729 15)⟩,⟨Z1182,(R Z2802 u114 114),Z1182,Z1182⟩,⟨(R u126 (R u96 Z1542 96) 126),Z3319,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 (R u95 Z1635 95) 96),Z3328,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z2064,Z3809,(R u65 Z450 65)⟩,⟨(R (R u15 Z750 15) u31 31),(R u126 Z2375 126),(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,⟨(R u96 Z1223 96),Z2897,(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1794 u97 97) u100 100),Z3540,(R u1 Z205 1)⟩,⟨Z547,(R u98 Z2148 98),Z3868,Z547⟩,⟨(R u27 (R u23 Z934 23) 27),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u27 (R u23 Z934 23) 27),(R u27 (R u23 Z934 23) 27)⟩,⟨(R u18 Z1306 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z277,Z1898,Z3613,Z277⟩,⟨Z614,Z2205,Z3928,Z614⟩,⟨Z1021,Z2682,Z1021,Z1021⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z3071,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z1982 u55 55),Z3739,(R (R Z347 u79 79) u87 87)⟩,⟨Z671,(R Z2302 u61 61),Z4114,Z671⟩,⟨(R u82 Z1119 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R u126 Z3222 126),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u34 Z1719 34),Z3339,(R u65 Z116 65)⟩,⟨Z497,Z2093,Z3830,Z497⟩,⟨(R u15 Z782 15),(R u63 (R u15 Z2398 15) 63),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R Z1231 u87 87),(R (R Z2907 u119 119) u128 128),(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩,⟨⟨(R u65 Z225 65),Z1852,Z3574,(R u65 Z225 65)⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z2157 98),Z3882,(R (R Z564 u79 79) u91 91)⟩,⟨Z970,(R (R Z2619 u55 55) u59 59),Z970,Z970⟩,⟨(R u82 Z1323 82),Z2969,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z288,Z1905,Z3644,Z288⟩,⟨Z618,(R (R Z2221 u111 111) u123 123),Z3935,Z618⟩,⟨(R u29 (R u23 Z1038 23) 29),(R (R Z2697 u100 100) u114 114),(R u29 (R u23 Z1038 23) 29),(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u27 Z1404 27),(R Z3094 u59 59),(R u27 Z1404 27),(R u27 Z1404 27)⟩⟩,⟨⟨Z400,(R Z2006 u111 111),Z3773,Z400⟩,⟨Z718,(R Z2324 u111 111),Z4127,Z718⟩,⟨(R u23 Z1130 23),Z2782,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u29 Z1506 29),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1746,Z3464,(R u65 Z128 65)⟩,⟨Z512,Z2106,Z3840,Z512⟩,⟨(R u96 Z820 96),Z2488,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2912,(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u65 Z232 65),Z1880,Z3579,(R u65 Z232 65)⟩,⟨Z599,Z2166,Z3886,Z599⟩,⟨(R u18 Z985 18),(R (R Z2642 u119 119) u123 123),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u82 Z1331 82),Z2995,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z300,(R u98 Z1937 98),Z3688,Z300⟩,⟨(R u29 (R u15 Z632 15) 29),Z2252,(R (R Z3952 u48 48) u112 112),(R u29 (R u15 Z632 15) 29)⟩,⟨(R u18 Z1081 18),(R (R Z2721 u55 55) u61 61),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u96 Z1437 96),Z3113,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z434 65),Z2011,Z3789,(R u65 Z434 65)⟩,⟨Z723,(R (R Z2328 u111 111) u125 125),(R (R Z4136 u48 48) u112 112),Z723⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u126 Z2793 126),(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R u63 Z3269 63),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩⟩⟩,⟨⟨⟨Z184,(R Z1769 u33 33),Z3495,Z184⟩,⟨(R u27 Z528 27),(R u34 Z2119 34),Z3858,(R u27 Z528 27)⟩,⟨(R u82 Z910 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R Z2938 u59 59) u61 61),(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z239 65),Z1887,Z3594,(R u65 Z239 65)⟩,⟨Z607,(R Z2195 u59 59),Z3912,Z607⟩,⟨(R u82 Z1008 82),Z2647,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u27 Z1355 27),(R u126 Z3004 126),(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R u98 Z1948 98),Z3722,(R u23 (R u15 Z317 15) 23)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z2271 u100 100) u112 112),(R (R Z4105 u48 48) u112 112),(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1107 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u29 Z1453 29),(R Z3121 u123 123),(R u29 Z1453 29),(R u29 Z1453 29)⟩⟩,⟨⟨(R u65 Z443 65),Z2047,Z3803,(R u65 Z443 65)⟩,⟨(R u15 Z735 15),(R u126 Z2363 126),Z4153,(R u15 Z735 15)⟩,⟨(R u23 Z1186 23),Z2859,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u126 Z1545 126),Z3321,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
