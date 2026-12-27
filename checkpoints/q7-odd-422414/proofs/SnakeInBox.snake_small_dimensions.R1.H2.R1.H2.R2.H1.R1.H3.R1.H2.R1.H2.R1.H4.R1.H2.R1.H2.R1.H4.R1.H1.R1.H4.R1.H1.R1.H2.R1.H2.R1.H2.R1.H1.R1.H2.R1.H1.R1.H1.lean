import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10603487262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994520700901422022666) (lf 1053955576194228362) (lf 1666395641519816754)) (node (node (lf 113810124972175) (lf 105565599039546) (lf 113810124972175) (lf 113810124972175)) (lf 133602810945683) (lf 133605361361107) (lf 3482023)) (node (lf 31338296188951) (lf 9150449853405433594008) (lf 6241869853) (lf 3162443)) (node (lf 35736342732825) (lf 680003) (lf 136905372803303) (lf 3391859))) (node (node (node (lf 11208302727) (lf 1425443) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 44535523139599) (lf 16712114419)) (node (node (lf 7674638247921714299016) (lf 131954281152576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 93091568025198314593337364) (lf 16443416787) (lf 3473695)) (node (lf 32437673615379) (lf 103916399648923) (lf 6241787937) (lf 3408215)) (node (lf 811043) (lf 56630687883271) (lf 1630362445917470762) (lf 3359103))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 35737416605713) (lf 5436465229) (lf 13872528070710125068344)) (node (node (lf 12013723795) (lf 15704342614) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828630) (lf 5973401685) (lf 3211569)) (node (lf 120409073868947) (lf 12953559221) (lf 827491) (lf 3375457)) (node (lf 10847144904496058220550) (lf 7047094345) (lf 132507057873101) (lf 9664503824))) (node (node (node (lf 95118293082253) (lf 15704899690) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 132505178595473) (lf 25636634718)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 1794139) (lf 3350935)) (node (lf 10551960966121102983190) (lf 1433759) (lf 127558852821190) (lf 3260777)) (node (lf 3288670217) (lf 58829979639883) (lf 13577380161132188991536) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 102265185058846) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 6241755211) (lf 134706483716275)) (node (node (lf 113811198697611) (lf 12483076154) (lf 113811198697611) (lf 113811198697611)) (lf 6863008549520194945170) (lf 119860996235410) (lf 3326217)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 778331) (lf 3408207)) (node (lf 4362346521) (lf 696397) (lf 136904835915945) (lf 3178869))) (node (node (node (lf 13355835527) (lf 12482723875) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 12322848423588720623630) (lf 16443662517)) (node (node (lf 1204243) (lf 16241279043) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 16443416725) (lf 3195173)) (node (lf 50031738740763) (lf 102816351084699) (lf 12987084340327049003040) (lf 3539287)) (node (lf 1859747) (lf 127007486189767) (lf 130307900137643) (lf 3473791))) (node (node (node (lf 2885902347) (lf 16241680498) (lf 2885902347) (lf 2885902347)) (lf 62126769446929) (lf 7583965263) (lf 136905574121688)) (node (node (lf 14161436819) (lf 14630559834) (lf 14161436819) (lf 14161436819)) (lf 12416639143) (lf 5973401625) (lf 3408183)) (node (lf 51131384569883) (lf 12685058205) (lf 1892455) (lf 3514795)) (node (lf 127005875364007) (lf 14564270279) (lf 130307900154029) (lf 133050571571216))) (node (node (node (lf 1171471) (lf 102266795671606) (lf 1171471) (lf 1171471)) (lf 7084346957107568115856) (lf 1080978823225868432) (lf 1056881)) (node (node (lf 30238650327047) (lf 136355146301546) (lf 30238650327047) (lf 30238650327047)) (lf 136902151184567) (lf 12765570287955625001034) (lf 3522881)) (node (lf 10805829775) (lf 35738222010401) (lf 127558852591782) (lf 3391851)) (node (lf 12416524455) (lf 99739700883462732043010058) (lf 132507057856689) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 10603905054) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 7315628109) (lf 134156727763122)) (node (node (lf 82209907429036952849072136) (lf 133053390143546) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1482805) (lf 5973385299) (lf 3162391)) (node (lf 7969822190145161576584) (lf 1414163272303001642) (lf 6376087639) (lf 3178833)) (node (lf 106113677893785) (lf 1745101) (lf 136904835670185) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 13825064995) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702699) (lf 114912858300559) (lf 1117027414004367540)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 48934106488855) (lf 3326245)) (node (lf 87421711769747) (lf 35738222026781) (lf 63229100089443) (lf 3490139)) (node (lf 1417385) (lf 113263121064070) (lf 129207784521898) (lf 86871082516496))) (node (node (node (lf 13624254603) (lf 12483674170) (lf 13624254603) (lf 13624254603)) (lf 132503030849709) (lf 7583965257) (lf 1121530463204868280)) (node (node (lf 99516339658901) (lf 133055537627226) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558569) (lf 8120901705) (lf 3522871)) (node (lf 846763051944411276) (lf 1581239) (lf 1612345848116297798) (lf 3342691)) (node (lf 8486322021408760414342) (lf 15638077641) (lf 15906480301) (lf 100065759117336))) (node (node (node (lf 43432789794827) (lf 12214517814) (lf 43432789794827) (lf 43432789794827)) (lf 63225610018867) (lf 63228026200147) (lf 3187075)) (node (lf 84022336846697872777953286) (lf 136902151184565) (lf 120410684874907) (lf 3227973)) (node (lf 18144022470681) (lf 11806492703664571351072) (lf 62129454243913) (lf 3309933)) (node (lf 11879653513) (lf 129206509478091) (lf 132506990543024) (lf 10469687324)))) (node (node (node (node (lf 4764852231) (lf 128653464518686) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 15906513101) (lf 66528306159669)) (node (node (lf 114908697043081) (lf 119859653066816) (lf 114908697043081) (lf 114908697043081)) (lf 4094107701) (lf 7852466261) (lf 3244315)) (node (lf 17044376608779) (lf 12685107379) (lf 6376054815) (lf 3277139)) (node (lf 864779649745617040) (lf 56630687899719) (lf 1925227) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 14630469667) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 114363102478478) (lf 66528305946681)) (node (node (lf 10403094675) (lf 136353267253326) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 12617996333166656897046) (lf 3309863)) (node (lf 120407060603019) (lf 11658630518499183001628) (lf 133606435250403) (lf 3277149)) (node (lf 1368103) (lf 5436416071) (lf 62129722466349) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 1425494) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 132505178595533) (lf 1999036)) (node (node (lf 1237015) (lf 16107044965) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 136354006204616) (lf 3506491)) (node (lf 18144022454287) (lf 1532079) (lf 128108608643271) (lf 3506535)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 62129722695729) (lf 119856968712216))) (node (node (node (lf 113809185431691) (lf 128655075131446) (lf 113809185431691) (lf 113809185431691)) (lf 63225878470707) (lf 63228026183699) (lf 3293443)) (node (lf 819742003801809042) (lf 136902151184537) (lf 120410617757850) (lf 3162439)) (node (lf 2214846489) (lf 12953526449) (lf 66528037642281) (lf 3457393)) (node (lf 8560118009301034123400) (lf 120410416439435) (lf 64329148555315) (lf 128653330300956))))) (node (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (lf 10994736873683535806474) (lf 1053962173263995018) (lf 1666395641519685682)) (node (node (lf 113811198713999) (lf 113262180548666) (lf 113811198713999) (lf 113811198713999)) (lf 133603213631667) (lf 120410819158163) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 9150449853405433495704) (lf 6241820701) (lf 3195211)) (node (lf 35736342732817) (lf 811075) (lf 132506789404873) (lf 3424627))) (node (node (node (lf 13355786375) (lf 1425571) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 44535523106831) (lf 136905641320661)) (node (node (lf 7674638256168252850316) (lf 133053792796736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 14295916693) (lf 3490079)) (node (lf 50029859659795) (lf 12550824107) (lf 5973352481) (lf 3424599)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 3383707))) (node (node (node (lf 1812062219) (lf 16107044899) (lf 1812062219) (lf 1812062219)) (lf 62126769446957) (lf 62127843434573) (lf 13872528070709319761976)) (node (node (lf 14161207443) (lf 16107044950) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 66526426882133) (lf 3244337)) (node (lf 120409073868939) (lf 106115557073053) (lf 860261) (lf 3440993)) (node (lf 127005338443943) (lf 7047159881) (lf 132507057873069) (lf 126453501706256))) (node (node (node (lf 112710479126669) (lf 16107552880) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607913) (lf 132505178579089) (lf 8658034801)) (node (node (lf 30238650327059) (lf 136354877866086) (lf 30238650327059) (lf 30238650327059)) (lf 94298575369917379513745432) (lf 51133398278219) (lf 3375425)) (node (lf 10551960966121102983182) (lf 864793395251757214) (lf 127558852821158) (lf 3309929)) (node (lf 7046832169) (lf 50033081278475) (lf 13577380161132188794928) (lf 86871887822876)))) (node (node (node (node (lf 1335435) (lf 105563719991326) (lf 1335435) (lf 1335435)) (lf 129205167022219) (lf 7315497035) (lf 134706483585203)) (node (node (lf 113810124955783) (lf 126456320278586) (lf 113810124955783) (lf 113810124955783)) (lf 8929061901273753084066) (lf 133055135768722) (lf 3211535)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 778327) (lf 3440975)) (node (lf 4362346513) (lf 11953940565911115726914) (lf 136905372803273) (lf 3277173))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 12322848423588720590862) (lf 16712114389)) (node (node (lf 1812111379) (lf 13825130574) (lf 1812111379) (lf 1812111379)) (lf 12685090997) (lf 1098997070630109332) (lf 3227941)) (node (lf 50031738707987) (lf 1548349) (lf 12987084340327048937504) (lf 3359067)) (node (lf 434217) (lf 113812943986823) (lf 129758144512202) (lf 3506559))) (node (node (node (lf 5033385995) (lf 16643981347) (lf 5033385995) (lf 5033385995)) (lf 11215908654132547092496) (lf 5436465169) (lf 136905574121656)) (node (node (lf 46732801122323) (lf 126458467762266) (lf 46732801122323) (lf 46732801122323)) (lf 828762948696850582) (lf 66526426882121) (lf 3424567)) (node (lf 720662262378037388) (lf 12684992669) (lf 57731273482311) (lf 3539297)) (node (lf 127005338427527) (lf 15638012103) (lf 16175177933) (lf 136349106503696))) (node (node (node (lf 17043571204107) (lf 105565330604086) (lf 17043571204107) (lf 17043571204107)) (lf 8855301943827363070096) (lf 1728595) (lf 8657969217)) (node (node (lf 47830836371463) (lf 133057014022256) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297257) (lf 12765570287955625000986) (lf 3547567)) (node (lf 10671579279) (lf 35738221944865) (lf 127008761233574) (lf 3457387)) (node (lf 11342766217) (lf 99740291179273090748661770) (lf 132507057660081) (lf 102265050841116)))) (node (node (node (node (lf 1006706695) (lf 119857371365406) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 14027432139) (lf 133605831098546)) (node (node (lf 114908697059469) (lf 136351925076026) (lf 114908697059469) (lf 114908697059469)) (lf 3825639475) (lf 6241820755) (lf 3375385)) (node (lf 7969822190145161560200) (lf 1414163272303001626) (lf 6376087631) (lf 3211601)) (node (lf 106113677893777) (lf 14228750536) (lf 1080992019110232232) (lf 3375481))) (node (node (node (lf 9740205152083657170950) (lf 13825761358) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 97318524510351) (lf 114912858267791) (lf 2039929)) (node (node (lf 3422773267) (lf 128656685744206) (lf 3422773267) (lf 3422773267)) (lf 16443154581) (lf 47834326425623) (lf 3162407)) (node (lf 120407194837147) (lf 35738221977629) (lf 106993846205060452603936802) (lf 3539291)) (node (lf 1482921) (lf 1035941177416278150) (lf 1941613) (lf 10939924496))) (node (node (node (lf 10403045515) (lf 12886327360) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 5436416017) (lf 16443613373)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558553) (lf 8120901657) (lf 3211577)) (node (lf 846764701413179532) (lf 1581231) (lf 1612345848116297766) (lf 3359079)) (node (lf 8486322024707295297670) (lf 15638143177) (lf 1080994218401956012) (lf 102264782405656))) (node (node (node (lf 43432789794823) (lf 119858981978166) (lf 43432789794823) (lf 43432789794823)) (lf 32439150206995) (lf 63228026216531) (lf 3195139)) (node (lf 84023517438318590189256710) (lf 136901614280857) (lf 14698561738) (lf 3260741)) (node (lf 35736342749213) (lf 11806492703664571285536) (lf 66527500755017) (lf 3342701)) (node (lf 15637815465) (lf 129207314784459) (lf 132506722107568) (lf 119857237147676)))) (node (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 15906480269) (lf 66528305913909)) (node (node (lf 114910844690577) (lf 12885729344) (lf 114910844690577) (lf 114910844690577)) (lf 7852204085) (lf 7852499029) (lf 3359007)) (node (lf 32437673631771) (lf 12685107371) (lf 6375989279) (lf 3293523)) (node (lf 319523) (lf 56630687948871) (lf 59930565173323) (lf 3187075))) (node (node (node (lf 900803498022609030) (lf 15435874339) (lf 900803498022609030) (lf 900803498022609030)) (lf 11745452175) (lf 114363102445710) (lf 66527500640313)) (node (node (lf 12013707411) (lf 14630469718) (lf 12013707411) (lf 12013707411)) (lf 31339772698647) (lf 12617996333166656798742) (lf 3162411)) (node (lf 120409073885339) (lf 12685107381) (lf 128658297348258) (lf 3293533)) (node (lf 56628540153895) (lf 5973286983) (lf 13429720636300764741676) (lf 105562780467216))) (node (node (node (lf 13624369291) (lf 14631157850) (lf 13624369291) (lf 13624369291)) (lf 106114751766673) (lf 114912858316945) (lf 1933500)) (node (node (lf 17044108140563) (lf 16241279077) (lf 17044108140563) (lf 17044108140563)) (lf 66524816023605) (lf 119311240331416) (lf 3522875)) (node (lf 18144022421519) (lf 1532063) (lf 128108608643239) (lf 3539303)) (node (lf 2751782921) (lf 1663051) (lf 62129722499121) (lf 126454038577176))) (node (node (node (lf 87420906365063) (lf 131953610063926) (lf 87420906365063) (lf 87420906365063)) (lf 63225878437907) (lf 102157552558725185994768402) (lf 3326211)) (node (lf 819742003801809030) (lf 136901614182553) (lf 120410617757850) (lf 3211591)) (node (lf 35736342749201) (lf 869298094524989600) (lf 108807456308923179341512744) (lf 3482023)) (node (lf 1400875) (lf 129206509461643) (lf 64329148424243) (lf 131951865233436))))) (node (node (node (node (node (lf 1204359) (lf 11678236702) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 1679437) (lf 1666395090623021106)) (node (node (lf 96217938911371) (lf 12482953274) (lf 96217938911371) (lf 96217938911371)) (lf 133602945163411) (lf 133604958691475) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 6241755165) (lf 3244363)) (node (lf 2214830097) (lf 630857) (lf 132506789404841) (lf 3506547))) (node (node (node (lf 10134610055) (lf 12214255651) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 43435743043599) (lf 136905641320629)) (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058227) (lf 16443449557) (lf 3522847)) (node (lf 32437673615371) (lf 12550824091) (lf 12987084340327049003088) (lf 3473751)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 3408255))) (node (node (node (lf 2885804043) (lf 16107462768) (lf 2885804043) (lf 2885804043)) (lf 35737416572945) (lf 5436465225) (lf 136905641238745)) (node (node (lf 12013756563) (lf 16241279062) (lf 12013756563) (lf 12013756563)) (lf 1396146124410372118) (lf 5973401673) (lf 3391797)) (node (lf 6862900449933387776138) (lf 12953559213) (lf 893029) (lf 3473761)) (node (lf 127005875314855) (lf 99135754527527676485877768) (lf 15906726093) (lf 128652524994576))) (node (node (node (lf 918828891648401546) (lf 16241770610) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030800529) (lf 132505178546321) (lf 1056889)) (node (node (lf 47830836371475) (lf 131957099724906) (lf 47830836371475) (lf 47830836371475)) (lf 94300641436780481642561560) (lf 51133398278171) (lf 3440961)) (node (lf 10551960966121102950414) (lf 1581121) (lf 1044962122311188646) (lf 3342697)) (node (lf 7046897705) (lf 58829174300683) (lf 13577380161131920359472) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 10603749406) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 6241787981) (lf 134156727894226)) (node (node (lf 113811198697607) (lf 128655343566906) (lf 113811198697607) (lf 113811198697607)) (lf 8929061900174174208146) (lf 133055538421906) (lf 3244303)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 778319) (lf 3457359)) (node (lf 106113677910161) (lf 1679561) (lf 136905372803241) (lf 3309941))) (node (node (node (lf 13355901063) (lf 12885426211) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 12322848423038629232654) (lf 16712114357)) (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 16443187381) (lf 48934106587207) (lf 3260709)) (node (lf 50031738707979) (lf 35738222026805) (lf 12987084340326780502048) (lf 3391835)) (node (lf 10773348927599370633250) (lf 127007083520135) (lf 129758144512170) (lf 3539327))) (node (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (lf 11216124826914660876304) (lf 62127843434513) (lf 136905573990584)) (node (node (lf 86321931657363) (lf 128657491050586) (lf 86321931657363) (lf 86321931657363)) (lf 1515577) (lf 66526426882073) (lf 3473719)) (node (lf 846764701413228692) (lf 7084401006900703232156) (lf 57731273482279) (lf 3162467)) (node (lf 127005875298439) (lf 13490512009) (lf 16175177901) (lf 86871619387416))) (node (node (node (lf 17043571204103) (lf 12214362166) (lf 17043571204103) (lf 17043571204103)) (lf 1466419) (lf 50033618231379) (lf 1056833)) (node (node (lf 47832447049751) (lf 136355548954736) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 12765570287955624935450) (lf 3178821)) (node (lf 720663361889681550) (lf 35737953509409) (lf 1908841) (lf 3178861)) (node (lf 15637749927) (lf 99740291233316286277107722) (lf 132506990739664) (lf 105563585773596)))) (node (node (node (node (lf 1543626759) (lf 10604027934) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 15906480331) (lf 2007157)) (node (node (lf 114908697059465) (lf 113262583201856) (lf 114908697059465) (lf 114908697059465)) (lf 4094074931) (lf 7852433491) (lf 3490073)) (node (lf 1269787) (lf 1414163272302936090) (lf 6376087583) (lf 3244369)) (node (lf 106113677861009) (lf 1630279) (lf 1117020816129196200) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 704547) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 114363102478534) (lf 66528306077785)) (node (node (lf 5570256915) (lf 131955220676686) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 12617996333166656897094) (lf 3211559)) (node (lf 102814874558611) (lf 35738221912093) (lf 106994141352965631956762658) (lf 3178845)) (node (lf 1482925) (lf 126457260597382) (lf 62129722712141) (lf 11678122000))) (node (node (node (lf 11476787339) (lf 1425475) (lf 11476787339) (lf 11476787339)) (lf 132503030849705) (lf 7583965201) (lf 1999084)) (node (node (lf 954862087250813074) (lf 15435874405) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524816023607) (lf 136903762026649) (lf 3359035)) (node (lf 1302559) (lf 1581215) (lf 1612345848116068390) (lf 3424615)) (node (lf 1384489) (lf 14564270217) (lf 1974385) (lf 105563317338136))) (node (node (node (lf 9961593089371192508422) (lf 12214640694) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225878454323) (lf 50033618214931) (lf 3227907)) (node (lf 87421443301523) (lf 106115288604825) (lf 14698561690) (lf 3293509)) (node (lf 2214846493) (lf 11806492703664302850080) (lf 66527500754985) (lf 3285391)) (node (lf 15637881001) (lf 129206375243915) (lf 1990771) (lf 10469810204)))) (node (node (node (node (lf 4764917767) (lf 133051511095326) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 1695823) (lf 13724904574675183108148)) (node (node (lf 6493974569610265067656) (lf 126456722931776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074901) (lf 6241820693) (lf 3408159)) (node (lf 50029859676187) (lf 12685107355) (lf 6241853521) (lf 3342675)) (node (lf 352291) (lf 47834057990151) (lf 59930565173291) (lf 3219847))) (node (node (node (lf 900812294115631238) (lf 15436374118) (lf 900812294115631238) (lf 900812294115631238)) (lf 792729753094504590) (lf 113813011087502) (lf 13872528070710125199448)) (node (node (lf 14161191059) (lf 827478) (lf 14161191059) (lf 14161191059)) (lf 11437233557518980268054) (lf 12617996332616565440534) (lf 3244331)) (node (lf 120407194820755) (lf 12685107373) (lf 133056343859362) (lf 3342685)) (node (lf 56628540137479) (lf 7047028807) (lf 13429734148748914294828) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 1425509) (lf 13624500363) (lf 13624500363)) (lf 132504104607917) (lf 132505178595529) (lf 16376496316)) (node (node (lf 30238650343447) (lf 16643981413) (lf 30238650343447) (lf 30238650343447)) (lf 35737953443865) (lf 136354006204568) (lf 3178813)) (node (lf 17044242358287) (lf 1499311) (lf 128108608413863) (lf 3178857)) (node (lf 7046766631) (lf 50033081294923) (lf 62129454063665) (lf 128653061865496))) (node (node (node (lf 96216999387271) (lf 133053121708086) (lf 96216999387271) (lf 96216999387271)) (lf 133602945179827) (lf 102158438002440724053245970) (lf 3350935)) (node (lf 819742003734659206) (lf 7084382990303170461848) (lf 6241869909) (lf 3342663)) (node (lf 2214846481) (lf 581699) (lf 108807751456828358694338600) (lf 3506545)) (node (lf 58827831877675) (lf 129207314768011) (lf 63228563054643) (lf 133051376877596))))) (node (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (lf 129204227498123) (lf 5436448843) (lf 134706483716307)) (node (node (lf 113810124955787) (lf 119859250413626) (lf 113810124955787) (lf 113810124955787)) (lf 133603213598867) (lf 133605361344659) (lf 3383707)) (node (lf 101715094446217) (lf 33539064487979) (lf 12839352759550854397980) (lf 3342667)) (node (lf 4362346525) (lf 696393) (lf 136904835915977) (lf 3539315))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 12322848423588720623686) (lf 16443662549)) (node (node (lf 7674638256168252833928) (lf 704579) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170901) (lf 14564368533) (lf 3178789)) (node (lf 50029859659787) (lf 12550758555) (lf 12986931216839938277408) (lf 3490135)) (node (lf 1466531) (lf 98531217821732469624815622) (lf 130307900334283) (lf 3441023))) (node (node (node (lf 5033287691) (lf 16241279011) (lf 5033287691) (lf 5033287691)) (lf 62126769446953) (lf 62127843434569) (lf 136905641238713)) (node (node (lf 14161240211) (lf 16643981398) (lf 14161240211) (lf 14161240211)) (lf 12416639155) (lf 8120901719) (lf 3359031)) (node (lf 1286173) (lf 12953559197) (lf 958565) (lf 3490145)) (node (lf 127004935774343) (lf 14027399367) (lf 15906726061) (lf 131951059927056))) (node (node (node (lf 918828892453707914) (lf 16644423800) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607889) (lf 941365585509941392) (lf 8658034753)) (node (node (lf 47832446984211) (lf 133056611369066) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 51133398212635) (lf 3506497)) (node (lf 10551960965571011592206) (lf 35738222010417) (lf 1044962122311188646) (lf 3359083)) (node (lf 11879653543) (lf 58829979607051) (lf 132507057856721) (lf 11678220316)))) (node (node (node (node (lf 89070240874630) (lf 113260301500446) (lf 89070240874630) (lf 89070240874630)) (lf 8633913991695816810658) (lf 7315529805) (lf 134156727894194)) (node (node (lf 113811198828687) (lf 131953878499386) (lf 113811198828687) (lf 113811198828687)) (lf 8929061901273685835922) (lf 1744981) (lf 3522833)) (node (lf 7969822186296669536392) (lf 11584825526706189451290) (lf 778271) (lf 3490127)) (node (lf 88521223381137) (lf 1745097) (lf 132506789159081) (lf 3342709))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 114912858300615) (lf 16443416757)) (node (node (lf 3422740499) (lf 13825253454) (lf 3422740499) (lf 3422740499)) (lf 12685058197) (lf 48934106587159) (lf 3309861)) (node (lf 85232590957988797898440714) (lf 35738222026797) (lf 1859683) (lf 3440987)) (node (lf 1482915) (lf 127007486173319) (lf 129758144315562) (lf 85771570872336))) (node (node (node (lf 11476770955) (lf 12215238710) (lf 11476770955) (lf 11476770955)) (lf 97318524526737) (lf 7583965261) (lf 136904768684216)) (node (node (lf 117108525670547) (lf 131956025983066) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558581) (lf 8120901717) (lf 3506487)) (node (lf 846764701413228684) (lf 1581243) (lf 57731273252903) (lf 3309923)) (node (lf 6715398561535624495238) (lf 14564335817) (lf 132507057627309) (lf 11678187544))) (node (node (node (lf 43432789811215) (lf 113261912113206) (lf 43432789811215) (lf 43432789811215)) (lf 32439284441139) (lf 63227757764691) (lf 3162371)) (node (node (lf 47832446984199) (lf 136355683172466) (lf 47832446984199) (lf 47832446984199)) (lf 106115288703129) (lf 12765570287405265141786) (lf 3195205)) (node (lf 1318945) (lf 11806208974138999439392) (lf 66528037642343) (lf 3244397)) (node (lf 12416589993) (lf 120410416455883) (lf 132506990739632) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 126454441230366) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 13758980237) (lf 66528306159701)) (node (node (lf 114909770817679) (lf 12885606464) (lf 114909770817679) (lf 114909770817679)) (lf 7852171315) (lf 6241853525) (lf 3522841)) (node (lf 17044376608787) (lf 1414162721943142426) (lf 6376054863) (lf 3162451)) (node (lf 864779649745649808) (lf 47834058006599) (lf 1117024664621220008) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 1335382) (lf 92919001391241) (lf 92919001391241)) (lf 97318524477583) (lf 936862535504150670) (lf 66528306077753)) (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 103366625961301253300994070) (lf 3260711)) (node (lf 120407060603027) (lf 11658617006051033448476) (lf 106994141370980030466244642) (lf 3244381)) (node (lf 98967590600866) (lf 1646665) (lf 62129722712109) (lf 100065222246416))) (node (node (node (lf 13624270987) (lf 13825851470) (lf 13624270987) (lf 13624270987)) (lf 106114751783057) (lf 101553901283135817486237712) (lf 16376496316)) (node (node (lf 954862087519248530) (lf 15704342629) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136297) (lf 136903761928345) (lf 3391803)) (node (lf 18144022454295) (lf 1532087) (lf 1612345298024710182) (lf 3457383)) (node (lf 3288670247) (lf 15638012041) (lf 62129722695761) (lf 10201251864))) (node (node (node (lf 96216999387275) (lf 126456051843126) (lf 96216999387275) (lf 96216999387275)) (lf 32439284424723) (lf 63227757748243) (lf 3260675)) (node (lf 87421443301511) (lf 136902151184553) (lf 14698496154) (lf 3342661)) (node (lf 35736342749209) (lf 12953559225) (lf 66528037642313) (lf 3375473)) (node (lf 15637749897) (lf 129207314800843) (lf 64329148555347) (lf 126454307012636)))) (node (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 44535523139655) (lf 13724918087123332661300)) (node (node (lf 7674566190327676371080) (lf 128655746220096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 14564368595) (lf 3440927)) (node (lf 50031738724379) (lf 103916399648939) (lf 6241853473) (lf 3359063)) (node (lf 417827) (lf 56630151012359) (lf 1630362445917470794) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 15704342563) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 1712209) (lf 13872528070710125199416)) (node (node (lf 10403111059) (lf 15435874390) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828646) (lf 1777753) (lf 3309867)) (node (lf 120407194820747) (lf 12685107357) (lf 133056612294818) (lf 3318163)) (node (lf 10846928731713944436742) (lf 5973352521) (lf 16175177963) (lf 9664380944))) (node (node (node (lf 86321394720907) (lf 15436464230) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 114912858284177) (lf 1056863)) (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023593) (lf 136354006106264) (lf 3277117)) (node (lf 10551681742394114621454) (lf 1499295) (lf 127008828350631) (lf 3211625)) (node (lf 3825606697) (lf 58829979623499) (lf 13577380161132188991568) (lf 133051108442136))) (node (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 133603213615283) (lf 102158438020455122562727954) (lf 3449251)) (node (lf 1253401) (lf 9150449853405433594024) (lf 6241869901) (lf 3424585)) (node (lf 4362346527) (lf 614467) (lf 108807751488355205353373736) (lf 3359091)) (node (lf 58827831861259) (lf 981897982156300426) (lf 1666395641519816786) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a478c5450b75 0x23d63da88f38492 0x112447bc50d084d 0x66c0d0855291f3) (w 0x23f61e7839291f7 0x23fe21e83c70871 0x1d4a480c8f50bc9 0x1e8c34d49038f46)) (q (w 0x1b8a482c6e30d37 0x4a40b049078f46 0x224c284817f1213 0x10e2485c8d3103e) (w 0x243e041890d88b6 0xdd4374c6850dd1 0x244e3cb87949223 0x245e31f89158dca))) (q (q (w 0x1d0a48cc5390ac1 0x14b43cac7950f2e 0x14b248ec6411237 0x18f248fc17f0a1e) (w 0x1a6c3a049218ade 0x1a1c3d086609247 0x24963d187408d0f 0x1d04493c7a30f41)) (q (w 0x24ae29689298cc2 0x1544481c9030f25 0x1b52496c56f1242 0x11543d846d58f46) (w 0x1cfc357492f9036 0x24c61c581ad0dea 0x1d5a499c18b0a59 0x24de2ab89358d02)))) (q (q (q (w 0x1984493c9270f25 0xfdc27949399242 0x24f60f685969277 0x10ec47ec41311f9) (w 0x25063d18776927f 0x117c1c949438f42 0x1a14352494588b6 0x1bc43c8876e928f)) (q (w 0x19822ddc38b0b76 0x1a143d649498f56 0x10f2352c6a50cc2 0xcc43fd494b872a) (w 0x253e1ca843a929b 0x58a4a8c45f0875 0x24fc21e49538252 0x24062b78900927f))) (q (q (w 0x14b44aac63b0bc9 0x1b8c3a0877706ea 0x69c143800e92af 0x256e16a82be92b3) (w 0x25761e5855d0b29 0x1d4e2ef89410ea5 0xf1c1d984590725 0x5e406e81648767)) (q (w 0x257e15182889283 0x258611182250cad 0x17b24b1c6d50dc5 0x7242b149658b7e) (w 0x214c435889d0b02 0x18420e4c8a51142 0x16fc2d549678c42 0x25ae2c5864892d3))))) (q (q (q (q (w 0x25b61aa83531009 0x1d1a4b7c837001d 0x25ce37389718e92 0x1ea4386c77b0e19) (w 0x25de336880a92eb 0x1c3a4bcc66d0fa9 0x19b43f6470f8e92 0x19fe33f86ca92f7)) (q (w 0x1caa365c5111025 0xd1c0a9472b8f46 0x25fe34186d892fb 0x1a7436bc79f0dad) (w 0x25fe4bf87309303 0x22624c1c66d1101 0x20bc00749858cda 0x20ae415800e905f))) (q (q (w 0x13da4c3c7a70cc1 0x25cc1b9498987de 0x203c28c88aa9317 0x146c28b8810931b) (w 0x1e8c363498d931a 0x263e48a86408d8f 0xc4a4c8c6c70dc5 0x1a0c367499384da)) (q (w 0x1c8a4cac6a30586 0x265e34f87238f2e 0x1e8c38f49998976 0x1a7a4cec7931337) (w 0x209c007499f8cfe 0x26863bd87a8904f 0x225c43882d5118d 0x21c4263887e9347)))) (q (q (q (w 0x269e4cd8740934b 0x1aa2351c6830d45 0x26a60d686d30f3a 0x1a0e34187470a55) (w 0xe2a41bc837036d 0x19f435849ab8dda 0x1884326467d835a 0x21c04288568d63)) (q (w 0x26b6310860e810b 0x1cb24d7c5390b59 0x26ce39089b18f3e 0x1a824dac6210c91) (w 0x172c2f849b78e1a 0x19b433288a49373 0x26f62c285689377 0x1e5c38549bf8386))) (q (q (w 0x1b2e36588109383 0x1b2c28c85151175 0x270e1fc84f28d97 0x19841b989070f41) (w 0x27162b78554920f 0x3a4e3c823001d 0x143c40848339066 0x14c440c49c98a16)) (q (w 0x17ca4e6c81d1397 0x7b42f943b38766 0xf442ca49cf83ce 0x1eaa4e8c5f10bde) (w 0x1a940b247ab8e92 0x19a433288ec93a7 0xf3c1e985f293ab 0x1a06340877893af)))))) (q (q (q (q (q (w 0x276642c84c710cd 0x276e22e858307b1 0x2776111822b0b5d 0x277e1c7839108d1) (w 0x10ea3b3c7a30ecd 0x6cc18049e1875e 0x1e5c3c143018606 0x1dfe3d1877e8607)) (q (w 0x1e0e0d881b505fd 0x1b224f1c1ef04d1 0x190a4f2c7810f3e 0x10fc21d49e78f26) (w 0xdc44b1831293d3 0x27b63cd866e93d7 0x27be0d680010d4e 0x19024f8c56d0c7d))) (q (q (w 0x1e7c3c049f389a6 0x27d625380d68f03 0x227a4fbc3d50079 0x24fcc8e905aa) (w 0xed2337c6710cde 0xb421d4671878e 0x10f4338843893f7 0xb4c16a87e08ce3)) (q (w 0x213c16a885293fb 0x280622e839293ff 0x27ca342c6850db5 0x6a429e49f385b2) (w 0x280e1fb843c8a7b 0x17bc2f883d108cd 0x15402b85b0940b 0x282616a8374940f)))) (q (q (q (w 0x1952505c5bf0b59 0xcc44f54a0d8c2a 0xcac32c49eb8cbe 0x1952508c615141f) (w 0x16fc2344a138b7e 0x285e16a880a942b 0x18c250cc6350bfd 0x26441604a1b894a)) (q (w 0x196250ec3711323 0x16cc5064a1f8552 0x185432c4a218bfe 0x1dae3bd876a9447) (w 0x289632d82b10ca9 0x1da2513c2790625 0x128424547698f3e 0x28ae2f585d29453))) (q (q (w 0x17b2516c5b30cb5 0x16cc2cf4a2f8b06 0x28ce2d985ec9463 0x1c5a51ac23f0be5) (w 0x1e6c38047178f36 0x22c04789c68e03 0x28de31586588117 0x218a51cc23f0bc5)) (q (w 0x266c3bb4a3b91ea 0x28fe16c88a4947b 0x9aa520c7970ea9 0x7cc2ca426b836a) (w 0xe4a2cac5ed0be2 0xf241c94a43894a 0x291e152834c948b 0x227a524c4cd0c81))))) (q (q (q (q (w 0x167a525c89d0a62 0x18543244a219442 0xb342b6864e949b 0xbf615182fc949f) (w 0x192432681f50b25 0x29463b585a28b27 0xe2c00089ed0dd9 0x9bc13b89ee8ddb)) (q (w 0x9de2b6864a84df 0x19524f6c32b0cb5 0x127c2794a53894a 0x2164288885a94ab) (w 0x213c16987ce94af 0x296e286885694b3 0x14b252ec3c90761 0x16c21e4a5f88aa))) (q (q (w 0x1df2530c08702da 0xfcc27b4a638e92 0x299e24084f494cb 0x1932534c3f70869) (w 0x174a535c64903ea 0x183420a822b0b4e 0x14a2536c6590caa 0x37c0b04a6f9246)) (q (w 0x157c29e4a718a32 0x29d63cf869c94e7 0x249e33089270c81 0x1e9253bc9290a51) (w 0x19842748a799362 0xf741f186ec94f7 0x29fe29c860c94fb 0x13d4279805b0801)))) (q (q (q (w 0xb044cf81649503 0xaac11581b69507 0x2a163268a6b0caa 0x263e333898f06e1) (w 0x2a1e2d2830d0c09 0x18342b686150c79 0x98c2f74a898ac2 0x2a362c085f29517)) (q (w 0x2a3e25d89a70a59 0x1bb2396ca750e59 0x17ca53ac47508da 0xdd4321823f0ada) (w 0x4742764a9185c2 0x248c2964a9387c2 0x1bc2258163152b 0x2a6608d8160952f))) (q (q (w 0x2a6e02d80530871 0xfac33d86e10e0d 0x17142d54a9d8002 0x1d1a550c3f1153f) (w 0x297c480874794c6 0x214c3da84550316 0x15c422885de9203 0x298e2df88628ae3)) (q (w 0x214a551c99f0581 0x170c0db4aa584ce 0x2aa63318a62954f 0x582555c66914c5) (w 0x11242ef4a95952a 0x2abe2808a76955b 0x3b44ccc99902c1 0x2ace313860c9563))))))) (q (q (q (q (q (q (w 0x11142964ab58a72 0x1d04229852c956f 0x1e8427f87a30716 0x1b8437b866114ee) (w 0x3ac07280010cf6 0x2ae642e882110aa 0x16fc296844910c5 0x19843d087a30e82)) (q (w 0x2af62d38ab29577 0x1eae33087ab0e4d 0x1a944844abf8976 0x1e963d286609583) (w 0x2b0e4028ac110a1 0x1404562c33f0fcd 0x432564c659158f 0xe2a565c7cf01b2))) (q (q (w 0x4343e746f78dee 0x2b0a566c10102de 0x2b3e402851502f2 0x154433089a10ead) (w 0x164a3abc8630ade 0x190a4d0ca6b154e 0x218c2b785511206 0x1d4c2a8490390be)) (q (w 0x29da553c56f0ea7 0x201456781791592 0x20450a4ad181c2 0x12fc26a87cf15a2) (w 0x192250ac6230722 0x28542c98ad38bce 0x2856427862310b2 0x11a42f382c70c95)))) (q (q (q (w 0x2854142800f00f2 0xe4441186230c22 0x28561da8435087a 0xb343bd86cd0581) (w 0x2014084877901da 0x20404b80950bbe 0x217c43184690ade 0x9b42d985bf087e)) (q (w 0x3c04280fc812b 0x1f3a060c8230182 0x256405d8acf012a 0x20140768823001e) (w 0x1ed40be892a8d9b 0x10fc40286cd00f2 0x7e41aa83008d9b 0x17ac04a81b70076))) (q (q (w 0x2ec14085c30bce 0x21c040800f08d2 0x213c0e980c10d9a 0x219c42c841d1046) (w 0x2ae4561403b93b2 0x1e440287b502fa 0xa0c0078041010a 0x208c308803b050a)) (q (w 0x216420e848f0722 0x10d421e89d90c4e 0x216c52b8a15076a 0x1f3c26a85928077) (w 0x164a04acad1010b 0x25604a80c1897e 0x74e0708189151d 0x218c224839b010a))))) (q (q (q (q (w 0x217c2898623109e 0x5544b688530182 0x213c3118513012a 0x13543e740858b7e) (w 0x201455d859302f2 0x249429243018a26 0xd7c18046cd8f42 0x163432540c18182)) (q (w 0x3042e181b7058e 0x188c411808504fa 0x1d4a042c6230c22 0x1c9a060c56f0892) (w 0x30453143018e92 0x1c9e2d9839b0183 0x189c306852f0181 0x2afa060c5b30736))) (q (q (w 0x82c4ac492581da 0x219c06088588417 0x2ae634287ac942b 0x285255dc661062e) (w 0xec42b8859010a 0x2af4279885f10b6 0x21637586d08077 0x1b4633082c10f5a)) (q (w 0x28561ca843f0869 0x2b0e21c80290869 0x135442981d30f9d 0x16fc04a859306aa) (w 0x2545538866812b 0x11a403f843d072a 0xe442d98ac3087e 0x2a9e2df886310be)))) (q (q (q (w 0x1c9c224809510cd 0x213c55388570736 0x2562df886310be 0x1f3c40280df159d) (w 0x208c4d084d506be 0x10f41ca87528e4f 0x2b0c21f846900fe 0x30442b47538ade)) (q (w 0xa0c39388670ea6 0x18441c8809504fa 0x189c306852f10b2 0x217c01d85bf10c6) (w 0x164c4ec403b8b66 0x16fc313803b097e 0x13cc55e885b14ae 0x1d1c292403b957a))) (q (q (w 0xca410640958bbe 0x2aac55a803a8183 0xa0e4b688528077 0xca63da80811009) (w 0x1c9e21a8ac30769 0x5f4295892302c5 0x20143da812908aa 0x1a4007808700f2)) (q (w 0x142441184391586 0xd44429475390a2 0x2a9e22485e29343 0x2aae02a820b0419) (w 0xe4a060c0590181 0xee01d8ab58b8a 0x1f3a55ec17f1009 0x12842c94acf85da)))))) (q (q (q (q (q (w 0x17141c98ad1893e 0x28f425a4ad58076 0x19a4224839b0bbe 0xb3406c8acc947b) (w 0x1d1432184b90a5a 0x1de43bd87990e4a 0x1c9c21f87998bbe 0x21644ec8a3d10ae)) (q (w 0x17141c984a3093e 0x19a456a88670ade 0xec23585b310c6 0x2b362df850910be) (w 0x1872568cad10075 0x14dc49689030536 0x10ec3a7878d072a 0x1ed437a807f0e7e))) (q (q (w 0x114422a844f0716 0x21744108855087e 0x1e64431866910be 0x28f442b83fb001e) (w 0x2b4443389d90ade 0x17d441188630cd2 0x142423585b30b32 0x127c2518485091e)) (q (w 0xec20a839310b2 0x1e6656685bf10be 0x2ad2481c0ed02c1 0xec3cc885b0902) (w 0x24b64a186608f33 0x187437a873f0f19 0x15bc2a849438716 0x158c0f4864e947b)))) (q (q (q (w 0x7142b14acd8b12 0x2a1432c4ad18b12 0x17143108393093e 0x2b3e567884e950b) (w 0x17242d880c109ed 0x14e42408393082a 0x208c542803a8183 0x1bc6378838a95ab)) (q (w 0x2b5e0e2820b0511 0xbc00783fb0761 0x165c2d885610ac6 0x73a56cc1b1044a) (w 0x15842b1827d075e 0x2b5a56dc597036e 0x14e42b08563075e 0x1d042924ad78366))) (q (q (w 0x1c7c3a987a3087e 0xe541d784b50416 0x2b6c56b81ed0ad6 0x16c428488631046) (w 0xbc1d847538a72 0x15b456ec5610ac6 0x215c224809515bf 0x2b861d7856a812b)) (q (w 0x2b8e1fd800f038e 0x16cc04a8adb0ea6 0x2164284886308d6 0x2b64250860f13b2) (w 0x2b5401d8ab5090a 0x25641187990a72 0x52c3a0816f0a59 0x16402787a3087e))))) (q (q (q (q (w 0x2aac007871f0872 0x15ac1ca83af096a 0x14e42d88ad703da 0x1d4e29c8adb15c6) (w 0xe543bd87250969 0x7b42ef856b0ef2 0x112456e856d0b2e 0x14043f3875310ae)) (q (w 0x27643078ad9012a 0x121425184a110b2 0x11ac2d98823156a 0x218c3cc85390076) (w 0x15aa04ac50915aa 0x177a3a9c561127a 0x2b0c56f47798ada 0x16430a800f0c7a))) (q (q (w 0x121c06084f70c1e 0xe4c20a85b10832 0x1e8c3c985390902 0x276428584b50e3e) (w 0x208c04a885b10b2 0xe54433803b08d6 0x1e6429c8ad50ea6 0x3062c08648812b)) (q (w 0x25238fc0270875 0x2a1443340958b7e 0xec41180951552 0x256310860c8077) (w 0xa0a3bdc6210ca9 0x1dea3ccc17d0316 0xfcc279493d8076 0x1ed2554c85b150b)))) (q (q (q (w 0x1e643da4aab8316 0x2b5e09484ec95ab 0x183237ac6f50715 0x2b6e30a8ad98a5e) (w 0x1e4c3aa89210aa2 0x1e843d387a30f2e 0x19823d3c56f0cc6 0x1e9c33047a98f52)) (q (w 0x218c284885f0cc6 0x5f455787e68f4f 0x240432d896d068e 0xfc4393845b0f6a) (w 0x1e9a480c85f0cc6 0x276448088570736 0x219c431885f0076 0x2a1452b885910b6))) (q (q (w 0x16ea3d3c93d0726 0x1e5431e4901843a 0x155c0ee857e8f2b 0x62c1944a578aa2) (w 0x1b34330432982fe 0x27fc0c583708d9b 0x20144b6835f10a6 0x1b8c36d83150252)) (q (w 0x1e843d687a30dd6 0x199419588510cc2 0x196c3da81fb0636 0x104c23185af14b6) (w 0x1dec433859508b2 0xc6e3d383930076 0x4a408e8ac510a1 0xe4c18d8aa88db7)))))))) (q (q (q (q (q (q (q (w 0x1e861b988528637 0x5f442982670f69 0x1d2439847a382fe 0x1e9e1ad88048e63) (w 0x2ae43304a5b90a2 0x2aa607682c0950b 0x217a557c93910c5 0x2abc42f47578eae)) (q (w 0xc6e313831a955f 0x2ae60bc81890505 0x1952542ca850625 0xffa18dc31b0076) (w 0x2b8e2d685ab00ba 0x213a3aac9c10ea9 0x29e427549c181da 0xe6c2134a798cc2))) (q (q (w 0x2b9e1cd88f895cb 0xc7e18f82230419 0x2b744ec856d0c79 0xc7c32d4ae990ce) (w 0x14e430985ab00ba 0x208c01d831b135e 0xc7e2c085ec8637 0x58a411c9750cc1)) (q (w 0xc54428497580de 0x14ee0d4853a95d7 0x73a146c1a70519 0x6a429f41cf8346) (w 0x8360d2820c8a7f 0x842107c1a5041d 0x68c0e84211834a 0xa3e0d3828e83a3)))) (q (q (q (w 0xa22145c1a70515 0x69c4af4289834e 0x28ee1b28a3a92bf 0x80a043c0870115) (w 0x198c490408b833a 0x15ee2a1857a8407 0x247a30ec5470c39 0xdf41d3491f8cda)) (q (w 0xfb61bf83ec874f 0xfa21f5c37f07d5 0x150c2be43e986fe 0x15fe2a1857e8afb) (w 0x6fa30fc5470c3d 0x15142de41bf8336 0x11fe1c0847e8b7b 0x11f223dc38108f5))) (q (q (w 0x674100447d8702 0x7060cd81c08403 0xe8a1d2c37d0749 0x68429a43a386fa) (w 0x14ce0d085328a6b 0x250229bc1a10a6d 0xea44ed49218a1e 0x276e33289f29283)) (q (w 0x297a484c5151211 0xdfc54e49f38cd2 0x2a3e2858a8e94bf 0x2a5a53ec37f14f9) (w 0xe0453a4a978a36 0x2a562878a9494eb 0x255a0e9c4c903a5 0x19e400049578cce))))) (q (q (q (q (w 0x19ee33d80008cf3 0x2339c6730001 0x19dc00046758cea 0x19de35381ac8003) (w 0x6b2353c6a90359 0x1ab40d646a98d56 0x6b635781ac8d57 0xe2a150c6c50541)) (q (w 0x1bcc1c546ad8dde 0xf1637f83c48717 0xa82330c7ad0cc1 0x1e5c1e242a18f3e) (w 0x1a563a48694878b 0x1a5a347c6eb0d1d 0x1e6c3a646978dd6 0x1b163cd86f88d5f))) (q (q (w 0x1aca348c79b0d21 0x1e6c35d46b38f36 0x1bae3ce87028d77 0x1a9a339c79d0ce5) (w 0x1e7435646a78f3a 0x19d63c886748d5b 0x1bc2354c7910d51 0x1dd435b46ef8f22)) (q (w 0x1bc63ba87608d6f 0x1aaa000c7750001 0x1dd41c546ab8eea 0x1bce39f871a8717) (w 0x19e237cc73f0e75 0x1cfc37a46798e7e 0x1a2637086888deb 0x3a33dc6e10cf5)))) (q (q (q (w 0x6bc00741a38346 0x6a60d4800e835f 0x3a0d2c1a5001d 0x200c00741a7834e) (w 0x1bfe41e800e8dc3 0x3a381c849001d 0x2134007471b908a 0x1cfe420800e8e77)) (q (w 0x6da007c7b3001d 0x2c0db4007800e 0x3600681b68017 0x14ca0dbc3830a69) (w 0xe0c29b45338706 0x6de2a081b68a6b 0x14d2299c5410a65 0x7b44ae45358a82))) (q (q (w 0x1d2620c8a2a8a6f 0x2a5a3a6c5191205 0x1464492476182fa 0x132c26186f48eeb) (w 0xe5421a4791896a 0x1e6e1f08ae48f2f 0x69e0058007034d 0x1b8a3cec33106e1)) (q (w 0x1ba41b9479f8d0e 0x1ece49685e28f5b 0x12e2401c35f1009 0x1d3241ec641133a) (w 0x172c2ca4841823a 0x183c2508612908b 0x10b44db81629093 0x240e0b18804909b)))))) (q (q (q (q (q (w 0x10ec21a80570805 0x19bc0958200924b 0x104437a89ab0d7e 0x1141ce83970432) (w 0x167c2d284e909de 0x1dac3988429084e 0x21743d489490e1a 0x24b61f0882110aa)) (q (w 0x19644aec22b0ba5 0x3ac072867a933b 0xe543a949b782ca 0x2a5e31180c09457) (w 0x2a761ce83970dd9 0x167a572c3af138d 0x14bc56f4aed8a5e 0x2bbe064848895bf))) (q (q (w 0xdd2578c1e30cf9 0x24543214af38f3e 0x17b411f856d06ea 0x19ec38e4af58be2) (w 0x3400389c695ef 0x11ac3084af98016 0x4745384afb84da 0x2bfe3b4859e95fb)) (q (w 0x27064b683511381 0x454580c46b09e9 0x252435181609607 0x2c1e23c8a7c960b) (w 0xdc2584c395084d 0x38441e4b0b8dd2 0x1d663988758907b 0x2c3617882f715f1)))) (q (q (q (w 0x10ea3cfc79f06e1 0x15e02b8003076a 0x2c463938b0f8806 0x1d4c3a783950f21) (w 0xc042ff852f0a66 0x15243d289490f02 0x1f9c254814c8f23 0x45436d811d0cb2)) (q (w 0x28e62d98a389627 0x12e258ac75310bd 0x16cc2ef4b1781c2 0x10c2774b198caa) (w 0xb6441e4b1b8852 0xe741cb8a7c85b3 0x2c7630a85fe907b 0x1bd43b14b1f8a5e))) (q (q (w 0x2c8e33d87649643 0x2b7e2ff8adf0c79 0x15ea592c5bf15c5 0x1c92593c6a70ebe) (w 0x14c425a859f0ed6 0x2ca623983e10736 0x253e25d8069129d 0x2c561ca839b1629)) (q (w 0x13c454d8ac3138d 0x2cae1a3814c89e3 0x2cb609f813d138d 0x2be2597c47310b1) (w 0x19642e38b318556 0x18ac535864d0caa 0x19ec37e83a49667 0x2cde4ce8654966b))))) (q (q (q (q (w 0x45427b4b398c56 0x2b3e3a68ace9677 0x13ca59ec62b0ca9 0x2d062358b3f87b6) (w 0x1c8c38784bd084e 0x196a5a1c9871292 0xac43184b458562 0x2d26181872e968f)) (q (w 0x18f45a5c56d0bd9 0x2b7a5a6c72f1226 0x2abc4c383031226 0x2d365a684e895bf) (w 0x2d1e32a8b470cb5 0x195432c803b12b9 0x21944aec3930c4e 0xe740228a74969f))) (q (q (w 0x24b42d288f90852 0x1124410885d07c2 0x252438787a50ed2 0x218429c8ae8925b) (w 0x1bd43a781b7125a 0x18f4292857709fa 0x261c4a4891312e2 0x219c42a885d10b2)) (q (w 0x152442b844910ca 0x10144318867155e 0x10a25a8c85b169e 0x28ec1f080a300d2) (w 0x178c4308853047e 0x106c2e28419068e 0x195432c87e70b66 0x25c43bb85250a02)))) (q (q (q (w 0x11244a486870e1e 0x2d3c5a8861510c6 0xdca51dc85b10ae 0x17b411f84631556) (w 0xd1c4298aab8bde 0x140432d87e70656 0x17b25a7c5cb10b6 0x2d3c2928b51887e)) (q (w 0x25c433086e90b96 0xe6425a4b4f9292 0x1abc23586f5036e 0xb6c33b860d035a) (w 0x167c42981fd0a5e 0x16cc42883470b46 0x195456486590fce 0x215442e84ff0a02))) (q (q (w 0x15ea5a9c8651042 0x18343af853b0a92 0xf04220846b0d5a 0x189c5a9852509d2) (w 0x7945a78393091e 0x1da44b8863d0ada 0x249c39189131362 0xf844c387a51292)) (q (w 0x215c42a885d10c2 0x2d3e2ea886510b6 0x2b1c1a5820d0b59 0x195432d87e70c0e) (w 0x104c5a64b538a02 0x181c32a4b4d87b6 0x2d325aac31b0076 0x2b8c2d583f516a6))))))) (q (q (q (q (q (q (w 0xec18d846b16aa 0x219442d8867169e 0x4ac54e43f590b2 0x9b42358313096a) (w 0x7fc29788490c1a 0xcac2d1859f0726 0x19642d985cb10a2 0x13fc24d86551592)) (q (w 0x1854410885510ba 0x8642de4b4d87c2 0x2d4e2d28b4f8b3e 0x1834377852f0ede) (w 0x11ac23684450882 0x25c45a684e90a4a 0x1a1439189b10ed2 0x19844c387a51292))) (q (q (w 0x175442a885d07c2 0x284c4304b4d8c2a 0x21641fa8615169a 0xfd6432885b10ae) (w 0x24ca5aac5b315d9 0x118c37387b512e2 0x17b421f85ed1556 0xd2c4298af90b0a)) (q (w 0x196c314832b068e 0x14043f385cb0caa 0x2aae2e586549267 0x196a51dc3f51475) (w 0x14e458a4ac7958e 0x11ac25a839b10be 0x283456f4b158636 0x2d5e056867a95bf)))) (q (q (q (w 0xf842d184ef0092 0x29f458d867a96b3 0x2d642998605015e 0x1bdc3a78adf0b66) (w 0xe7427f84fd0dea 0x12e4292839b072e 0x1da43878971096a 0x252439183031362)) (q (w 0x218c22489870f4a 0x215c410885510ba 0x1bda56fc85908e6 0xe5c1ce84ff16b2) (w 0x1da425a84b909d2 0x261c3d287231362 0xe4c430848f07c2 0x21742d985cb0b7e))) (q (q (w 0x12e258dc82110aa 0x1c8c16682e11596 0xd1c4298987124e 0x283432d87e70952) (w 0x17d42808655168e 0x215c43384731636 0x29ee1f08a7a9597 0x12d4274841f0a49)) (q (w 0x252439189b112e2 0x2b2c58dc9870f4a 0x215c42c847315be 0x641d34acb90ce) (w 0x112421488f916b7 0xcac10a831496bb 0x2b2432c81ad10a2 0x208442e86150c32))))) (q (q (q (q (w 0x2d7c27185fe96bf 0x2d741f084e70a66 0x1ab437a86fb0e9e 0x178c2b785790aee) (w 0x13fc42a885d0bbe 0x1984342844909fa 0x252438789870606 0x158a5afc6870eee)) (q (w 0x190c4ad856d0372 0x27fc429885104f2 0xd7c4b6835b109e 0x1cc3764b61900a) (w 0x10b4222804516c7 0x15b42b08395084e 0x13bc23c85f70c7a 0x14c442f8b611626))) (q (q (w 0x172c2cf85a30726 0x208442a885d0b66 0x17d42cc853f07c2 0x2d862df88611627) (w 0x15ea5b2c4490d99 0x249c31e8b6783ca 0x261c48985310bee 0x1d7c3b78b5316d3)) (q (w 0x29ec23886ad0dde 0x1dbe3d2876907c2 0xd7c4288279109d 0x2dae2398b1a96a7) (w 0x28ee42d8acb1475 0x1bf2565c37110a5 0x11e402180190cf6 0x13b447c842916ba)))) (q (q (q (w 0x196a5b6c44909d2 0x1f9c4298b6f868e 0x13a25b8c17502fe 0x11ac2d58b7387b6) (w 0x177a5bac31b0a72 0x167c5ae88f90a96 0x1a1c3b4870f0eee 0x28ea5bbc7a51292)) (q (w 0x19f43b94a3b93b2 0x219c25f8ade96f3 0x19542528b4695bf 0x2df61c884d896f7) (w 0x257656f886512ba 0x1da429284411625 0x1cc44b880851226 0x19844c387a50e1e))) (q (q (w 0xe4c430848f1292 0x219c25f85cb0b7e 0x1f9c1a4865695bf 0x214c31e81870c2a) (w 0x97c133856d15f2 0x1ed42f885ed04ca 0x244c292843f0896 0x25244c38a7712e2)) (q (w 0x12fc4338adf1627 0x1da456c859e95bf 0x14a256cc3e10f4a 0x127c56c4b7f9572) (w 0x172c43083930c4e 0x2be256cc5b30076 0x2e0e1328b8184be 0x2b645c2ca5309b1)))))) (q (q (q (q (q (w 0x257442b8adf10ca 0x2d8256cc85b1476 0x1cc404289130ed2 0x19844c387a50e1e) (w 0x219c2fa8b7b1292 0x12fc1fa4adf897e 0x2b6427f84fd15be 0x216c42b8a3b12ba)) (q (w 0x257654384ee87eb 0x10a421386fb16b5 0x28ee268851d0d5a 0x1dba56cc1890f9d) (w 0x1dbe29284450882 0x28ea56fc18906e1 0x17fc493847309c6 0x6b4299861905b6))) (q (q (w 0x15dc12186f50e9e 0x177c2f1856f0af2 0xc0c4a4870f0892 0x13fc3d48681130e) (w 0x10741fa457789fa 0x23d44ab4a3b89c2 0x1f3c0c8818f10a6 0x14b428084d30fce)) (q (w 0x2d920c8c16f0a56 0x270442948f593b2 0x2d7c2bb84730972 0xc042fa8b470b66) (w 0x25c40c88a3b071e 0x23d422486871292 0x2154410886713b2 0x75c0d6457790ba)))) (q (q (q (w 0x80c2a985e50c32 0x2d742db856f0a62 0x244c520844916ee 0x2d6e3d48681130e) (w 0x12e4277804316ad 0x10a400c8b5b08e6 0x27642bb83e111f2 0x1ab437a86f70df6)) (q (w 0xedc47a84ff09fa 0x1cc44b881911476 0x2524343870f0602 0x208442a885d0892) (w 0x160c2b0419190ce 0x28ee2df8b128aef 0x2182519c56d1465 0x25c44ec8a3b0ede))) (q (q (w 0x219c42a885d1292 0x2d1a3b7c19110c6 0x2a445524a3b871e 0x2d644304a918be2) (w 0x208442a85b30b7e 0x63c54887ce954b 0x14b421f844b0f6a 0x2a9451d83f502de)) (q (w 0x12d41ce83970dee 0x1da442c84730972 0x1cc44b886e91226 0x19844c387a50602) (w 0x107442a885d1292 0x13fc43385f509c2 0x1dbc28087e709fa 0x6464ec819110c6))))) (q (q (q (q (w 0xfd61e583c70bd9 0x1dbe2f883d10bdd 0xe4a51dc2670be5 0x10c2164a918b96) (w 0x6c53e866f09da 0x1d3c29a84bb0aae 0x149422086f51356 0x29044d8870f12e2)) (q (w 0x261c3d289490e46 0xe6c58d846d08ea 0x23d647a8a62954b 0xe7425d80150859) (w 0x11142208a7514c7 0x13b42d185250092 0x26c43b4870f12e2 0x261c3d289490e46))) (q (q (w 0x16cc47a886107c2 0x216458d882110ba 0x14e442f48f593b2 0xe341db8ae3154a) (w 0x215442e85990636 0x2194270841d1042 0x6da552cb1b08d6 0x12421685a50736)) (q (w 0x1d3c531866f0086 0x111422086f51356 0x1c3c4b884ed0a4a 0x252439189b10ed2) (w 0x21841f089870f4a 0x11d423688f5154a 0x215442e88591636 0x23d64ec81911042)))) (q (q (q (w 0x16aa552c91910c1 0xa6c30e4b138a72 0x7142b44b1b8c86 0x2c6e58d863c96af) (w 0x23e25acc34706f5 0x2a925adc4b509c6 0x219442f81b7125a 0x215442e86f50e9e)) (q (w 0x1e2c58d856d0736 0x2d6c1ca83970716 0x252439189130e1e 0x13fc42a885d130e) (w 0x2d34574492d89fa 0x6dc3a786f5076e 0x21841f0859f0a5e 0x215442e85b30b7e))) (q (q (w 0x219427e84ff083a 0x2164496886310be 0x219c0c888f513b2 0x1e943b489871226) (w 0x27fc1fa8b56954b 0x2be449383930b0a 0xd1c1a486150c4e 0x2a9432d86550696)) (q (w 0x219449985010fce 0x2164496886310be 0x219c0c888f513b2 0x16fc2d18860954b) (w 0xcac5754ae98b66 0x114574865b158e 0x109c216844514ea 0x12d427184e514c6))))))))) (q (q (q (q (q (q (q (q (w 0x1a1439187690e1e 0x19844c387a51292 0x24b44318aa50736 0x219c410885d10b2) (w 0x27640c888f509fe 0x23d6314860e8323 0x172c540492d84fa 0x2bae20e8aa58b7e)) (q (w 0x76c00982bb037d 0xf1421585550c86 0x1adc1c584450ae6 0x244c520885510ba) (w 0x11ac575885a83b7 0xe6c4c38723096a 0x103420484268577 0x17bc5c18466878b))) (q (q (w 0x2d1c1c783910bda 0x1854158863d0ada 0x1ade433865b0caa 0x109c02380150cf5) (w 0x17d435b4b4d8856 0x76c38c847f16af 0x124c05882bb078a 0x244c38784b50976)) (q (w 0xe6c4c389490e46 0x21640c88867083a 0x187449341db93b2 0x2c6c2bd81ab03ca) (w 0x1ab437a875f0f1a 0x15820d5c9871226 0x160c1ca841f15da 0x124c1c984b50577)))) (q (q (q (w 0x215442e81ab091e 0x261c391885f0baa 0x6b230ec7a50ed2 0xdd4148833505be) (w 0x9944298af906e6 0x208442e823f04ce 0xc442fc85a095db 0xdcc16f824d042a)) (q (w 0xcec1a0885110a6 0x2be430a86590656 0x15b42c2863d0c86 0x1cdc2838aed0be6) (w 0x1ab437786f50d82 0x1ed42ea885510ba 0x160c1ca856095db 0x123c2498393096a))) (q (q (w 0x17d429f8aed16bb 0x16fc2e588610c3a 0x1a14374885f0b9a 0x261c48987230cc2) (w 0x10fc2d987a50ed2 0x12ec058847e8c3b 0x148430e4aed896a 0x219c22284410896)) (q (w 0x76c4ec88590322 0xe4c2408aea8c3b 0x215442e81ab076e 0x2bae43285cb0baa) (w 0x39c0728803109d 0x167c1f2867916bf 0x15842bd852f0ec6 0x160c00e839503ca))))) (q (q (q (q (w 0x12e425a89270c7a 0xe1c249849b0726 0x208442a8aeb091e 0x244c391885f0baa) (w 0x16cc3d28769130e 0x15ee2df88610b96 0x2bae0ba81870505 0x12d425d84771699)) (q (w 0x1cdc39e86ef072e 0x14fc5ae8b618a0e 0x215442e857b0bea 0x1c8c42f885b1042) (w 0x172c2df870f130e 0x25244b8852d15d6 0x1e242b68b1a8af7 0x217c0db86af0ac2))) (q (q (w 0x2c8c5b44b5d8a5e 0x4cc0b64b2388ee 0x3645b4c15b100a 0x1145ae8b230972) (w 0x2ba42cf839500d2 0x10241e2842914c6 0x1f9c2bd83850712 0x21542df886115d6)) (q (w 0x1c8c2ea885b1042 0x1e943b489871226 0x14b40b785b30e1e 0x1c721c4c94912e2) (w 0x12ec058847f169a 0x2cfc2cf457b896a 0x11ac544853910c2 0x1e943b489871226)))) (q (q (q (w 0x2c8e1ca886510b6 0x644433861d0711 0xe260ed89d910b2 0x187622283970af5) (w 0x3640b7806916d1 0x175442e81aa96d3 0x1c8c4a4870f0c3a 0x2dde42a8821130e)) (q (w 0x2da45ae8b230971 0x1f9c2968429072a 0x10442068409078a 0x217c42d8b770a0a) (w 0x1c3c4c389130e46 0x10745ab894912e2 0x276442c819110ce 0xe244c3891303b6))) (q (q (w 0x15a40f38af89647 0x15b42f7834b0692 0x12d431e865b072a 0x140c249849b0fce) (w 0x1c8c48983891646 0x276442c8867130e 0x24620edc1db10be 0x2be41c9858507ea)) (q (w 0x88c158862707e6 0x196c32a89af1626 0x120418d43898b7e 0x89c2f74b238726) (w 0x18f45b3864096af 0x2dde356875f16cf 0x214a5c1c0c3138d 0x178c11f836d16b2)))))) (q (q (q (q (q (w 0x2bac3f38b610822 0x208442a885d059a 0x2d821b6c16f0892 0x208442a885d15d6) (w 0x2d861a48af896b3 0x185450686590b8e 0xb044278569038a 0xe545b484b90bf6)) (q (w 0x10241e287e70852 0x190c2b68b590a0a 0x21442d836d124e 0x261c48987230cc2) (w 0x14b43d486810e1e 0x2e1e224894912e2 0x40416681110f9d 0xf4c25c864301b2))) (q (q (w 0x1584235856d07ae 0x14e41ca8b151512 0x21545c388650af6 0x261c48987231042) (w 0x25c4296816f0e1e 0x76c43184491292 0x644433885913b2 0x2da42fb84b88203)) (q (w 0x10243f384290b3e 0x249c5ac85050822 0x261c391885b06da 0x1a0438787a50ed2) (w 0x25244b8852d0f52 0x1cdc283436d8892 0x2d742cf47378dde 0x2bac39b84110812)))) (q (q (q (w 0x1832544c85510ba 0xe545444b1588d6 0x21841b6861d0af6 0x208442a885f0202) (w 0x1da44c389130e46 0x25c4296870f0f4a 0x76c43184491292 0x644433885913b2)) (q (w 0x12d42fb857a8203 0x15241cd82030eae 0x219c41088550202 0x11244ec88590322) (w 0x1c3c4c389130e46 0x4060ed88631292 0x80e2ff852f0ac1 0x7344028b2d09ed))) (q (q (w 0x15a442989ff123e 0x15b421483db1382 0x249c31e839516d2 0x1f9c25a84b9155e) (w 0x40428184930936 0x244c38789710a5a 0x11244c389490e46 0x21644ec81db10c6)) (q (w 0x4060c8885b10ce 0x18042ff80b708f5 0x17041f985aa816f 0x109c02383ec83b7) (w 0x1044480436d8856 0x15bc1f6c5df0bca 0x1044204859e8af7 0x24062c28b808c3b))))) (q (q (q (q (w 0x19640ff833f10a1 0x2ddc37b86150cf6 0x2a26410885510ba 0x185c1c985830405) (w 0x168c5af8a89091e 0xe6c1ce841f10be 0x11ac25a84b9072a 0x21845758a810fce)) (q (w 0x1adc2d985bf0b96 0x25c429284450882 0x1c8c18189130ed2 0x261c3d2894914ee) (w 0x64442d8867083a 0x4045b2886310b2 0x19f43b242038bea 0x1e8c40189fe883f))) (q (q (w 0x18f42b685f31476 0x1ade4c38913124e 0x12d41c985b30575 0x185424a8aab0caa) (w 0xe2424788610d6e 0x215442e885f0356 0x261c3918a7710ca 0x111421f87a50ed2)) (q (w 0x149422587b50882 0x2d94431894912e2 0x2da459f842c8357 0x12ec2358aeb0fce) (w 0x29dc0d5839b096a 0x252438789870e46 0x216c43388590406 0x4064ec81010322)))) (q (q (q (w 0x5b20c8c1870fcd 0x1ed407b813300f6 0x61c0c587cf0fce 0x214c402816f1572) (w 0xf2c2b1407b92da 0xd5c42741ab8ad6 0xaee5a585508407 0x25921c4c0710dd9)) (q (w 0xdd235bc3cf07a6 0x31c24548038dc6 0x5cc1b94a8989ee 0xd441af8853100a) (w 0x16762ce8310967f 0x2d2e1ff80090911 0x12d25acc39b0969 0x11ac3014b5d88d6))) (q (q (w 0xf6c27b4b5f89ea 0x31c20084f696d3 0x1006540848b0012 0xdc25c0c33d15f1) (w 0x2e0a508c9271422 0x10a4034816d01ee 0x13d427b83db07fa 0x6243f387cf0266)) (q (w 0x22a07bc16f030e 0x193a354c6a90d7a 0x4cc0f784f711fa 0x18b4113834d15f2) (w 0x196c2f685ef0c56 0xd6c2df8a130b02 0x180c2c38a4c8d7b 0x13d4532846b0726))))))) (q (q (q (q (q (q (w 0xc4c19887e6949b 0x2ccc52681150266 0x1b5c4b8852d097e 0x261c3d289490606) (w 0x9e435e88630892 0xd6c1af8851109e 0x404402896d10a6 0x2a2c11f87a0949b)) (q (w 0xe4c57c858b0ede 0x18b419583f30446 0x196c2d585ad0c56 0x26aa532c5bf1426) (w 0x10245c1c36d0e02 0x112457384c50736 0xcc41894b87892e 0x214c428884f04f2))) (q (q (w 0x2e261aa835b06be 0x14ac2968b8710b1 0x1ba453288630892 0x2524330870d12e2) (w 0x293442f853d0f52 0x216c432885510ba 0x3da526c1010b32 0x1af443184491046)) (q (w 0x404402896d10a6 0x2bac562820c8d7b 0x16ac2d683fd0446 0xa0a411c5bf0cb6) (w 0x208c431844901ee 0x1af429e87a90e1a 0x3de42d8805149a 0x2592341c6831291)))) (q (q (q (w 0x10fc22488630b16 0x2936590857c8d7b 0x273c562c02f039d 0x16042b1856106be) (w 0x18545558a809643 0x2e2e302860108d6 0x28825a9c35b16a5 0x13d427b846b07b6)) (q (w 0xc0c5a98b8a9443 0x2c8442f8531130e 0x107421f844910c6 0x1582590c10110c2) (w 0x1802562c563158a 0x196c30a832b0b3a 0x218c2ef85b30caa 0x2144562856d0b02))) (q (q (w 0xd6c1af8b53159a 0x1a044b8852d097e 0x1ea44a483030dae 0x40443289870f4a) (w 0x2e2e1af884e8b3b 0x4540998b890fcd 0xc0c36b87691442 0x217c29889870f4a)) (q (w 0x14fc4328b210b3a 0x192a2cec85b10c2 0x2be42e9858d05f6 0x19541a4822b082a) (w 0x11ac30186150cb2 0x61c27a84f70fce 0x2d4c4298b2d0f9e 0x20141aa807b1572))))) (q (q (q (q (w 0x219408089870606 0x3dc42d88050b3a 0x167617c87ce81ef 0xb34590c4bf0c99) (w 0x193c1648ac4971b 0x29745c7c563159a 0x2e462b08563005e 0x2e4e23b80e50979)) (q (w 0xe4a5cac5c10b55 0x11041c44b978b16 0x109c216846f088a 0xe6c5318b93096a) (w 0x14b45c3852a8713 0xe6c5a1842b02b6 0x25c43d4870d0b32 0x832531c4491292))) (q (q (w 0x161c2b04b4380b2 0x15841e48adc970f 0x135c26a83929733 0x13040388b629737) (w 0xe6c5c98389085a 0x2d0a1c4c441088a 0x7bc57c4327864e 0x17bc316864f044e)) (q (w 0x16fc50985810cb6 0x2c7e58f86489687 0xe4c25685871722 0x10741ed83f3084e) (w 0x2a2654484f296c7 0x214c0bc859d0c9d 0xe4c48f852d0b0e 0x216454483f316c6)))) (q (q (q (w 0x218c2248b3310ca 0x277432d459d9686 0xbec57c49dd8b8e 0x15b4324864f0c5a) (w 0x132426287cf07da 0x2174295852d092e 0x25c42ce4b6390aa 0x1ea44a483030e1a)) (q (w 0x196a2cec101130e 0xd1c26b84d5156a 0x5d40bc87e70f9e 0x25c448f852d10a6) (w 0x12fc08084491292 0x1d2c3d688529723 0x10fc57c852d1516 0x2dc4195823f044e))) (q (q (w 0x196c2f785ed0c5a 0x12fc2df8a130b02 0x1eb45c888628f5b 0x29922cec1010b3a) (w 0xc9c2d848239046 0x2162193c4f713ba 0x218c42a885d14c6 0x216c33086e91046)) (q (w 0xbe432748238202 0x217c29e882294c7 0x167642d80f70b3a 0xf0c411c1e31499) (w 0x13d2526c5df0bc6 0x15b45cc4a65826e 0x107434387770bbe 0x16045c74b9d8892)))))) (q (q (q (q (q (w 0x1c3c1c48426973f 0x2b3a1c4c39b0602 0xf6c27c811514e2 0x18542ff846b0712) (w 0x15442b6864f0c92 0x208442a885d0736 0x252408088590d46 0x14c44c383031482)) (q (w 0xd1c17c837a959f 0x1e8c3f387cf10a6 0x5bc0ba817902fe 0x4045cf885f159e) (w 0x21442588a98973f 0x2be41ed833d11f2 0x1cdc315862d1512 0x16cc2da86550cb6))) (q (q (w 0x21742b685890bbe 0x125c224885b10aa 0xdc25d0c859098a 0x214c20085d113da) (w 0xbe417d862b15f2 0x193c32482cd055a 0x218407b841d1742 0x13243e7810110b6)) (q (w 0x1a8c3bb86e310b2 0x14b429589490e1e 0x14fc5cf88630892 0x1d04432885b01ee) (w 0x17462ce88610d0e 0x196c32785b30ef1 0x1f3c429834705f2 0x5d40bc817f0fce)))) (q (q (q (w 0x1a1c3bb81010ba2 0x14fc5cf88630892 0x216c07b859d10c2 0x28e41bd45d190ca) (w 0x214c1a382f90cb6 0x5e40bf87e70f9e 0x217c567816f02ea 0x2e7c43184490ba2)) (q (w 0x3dc43286870eee 0x4042ce88610a7e 0x16045cc45d190b6 0x1f9c2d98b6e8ef3) (w 0x247c0ba8b9d10a6 0x28e622484bf0a5a 0x2b3e2b686451631 0x2c6631682e70c95))) (q (q (w 0x1de443189291471 0x1ae251cc101083a 0x77400d81bf0cf2 0x2e4c3ba84bb07ca) (w 0xe6c1c485510aae 0x14c4410885510ba 0x124c37b41dd8602 0x29040ee88588713)) (q (w 0x28e442f8949130e 0x3dc43285d1097e 0x3de2ce88610a7e 0x19620eec3f3153d) (w 0x213a19dc62d0676 0xbac42987cf03a6 0x74e57c8b0d05f6 0x1c4039867b0e0d))))) (q (q (q (q (w 0xe6c5c9842b06da 0x80635d820086db 0xc0c2ff459d8cee 0x15b42b045d1930e) (w 0x11245a684bc8d77 0x30453e8863073a 0x17fc30286150166 0x11cc41085490a66)) (q (w 0xf7437a874f0dee 0x2be2383c85510ba 0xd2c32d4a39959a 0x14cc58e4a9f8b8e) (w 0x1bd42b6874f0c92 0x147c5ad839707da 0x14043f38a9f16c6 0x215442e84ff09fa))) (q (q (w 0x112423985490b32 0x1c1a1f6cb4310c6 0x13ac27484c50982 0x1cc418183ed16d6) (w 0x1d043bb870f0602 0x11cc3438949130e 0x166443280f70202 0x19645358b6087db)) (q (w 0xfb61f688588e0f 0x1c1a58ec2eb0c9d 0x2d3405786030c2a 0x12f428e84c50dee) (w 0x2174239839b096a 0x13f427f882110aa 0x193a5adc5010fce 0x16fc2c685ef03de)))) (q (q (q (w 0xbec01b811096c3 0x2a7c5ad885896df 0x1c3c08085010fce 0x261c18189490602) (w 0xfb442f886501ee 0x218c2b6896496b7 0x6c21f84490aaa 0xf7437b8a7d169a)) (q (w 0x12f426284c1015a 0xe6c5b584eb09d2 0x208442a885d08e6 0x252439883010e1e) (w 0x219407b89871482 0x2e763168af88aab 0x2be442982fb15b1 0x1924327862d161a))) (q (q (w 0x16cc2e385df0ada 0x2b6656c8852973f 0x21625d0ca9f0fcd 0xfb442f8b5b0aaa) (w 0x1f3c070884e87db 0x2be22aac2eb05f6 0x196c5adc3490696 0x2db25d1c5010fce)) (q (w 0x29ec5b284730776 0x23e42ef85b31746 0x16042c488630892 0x40441088550a92) (w 0x1a1c3bb856d07c2 0x21844a487310e1e 0x2db643280f707da 0x25740ff84790cf5)))))))) (q (q (q (q (q (q (q (w 0x13f456386f710a2 0x208442a885d09fe 0x25762cf85b30b4a 0x14c42a8839b10b1) (w 0x261c5208b6d10be 0x15b41f6886110ca 0x28e62e68a3896db 0x178c2ef83bd1045)) (q (w 0x28e4431844911f2 0x18cc42a885d0b66 0x10fc58448238a92 0x159a51cc5ed0ac2) (w 0x23e41ca8ba303d2 0x18b44118a3910c6 0x13f427f86490c9e 0x1f3c56f88528acf))) (q (q (w 0x9e442782ed05d2 0x18541668601060e 0x2b1c42886490c9e 0x14c42cf85a50b66) (w 0xc0c3b4856710be 0x1e9437187770e1e 0x21943438949130e 0xfb443083e10a7e)) (q (w 0x159e5b6810101ee 0x21844328b2f14f5 0xfb62b380f707da 0x19622b3c471160d) (w 0x208e28087e716b6 0x197251cc5011741 0x16cc3f38b0796b6 0x11245b285df0a02)))) (q (q (q (w 0x162434388630eee 0x3dc2b686450b02 0x2c2608083ed097e 0x218a597cb9107d9) (w 0xfb40808b2f0f5a 0xe5c09686ec8f5b 0x12d427780ad01de 0x1e1418087310972)) (q (w 0x14bc27f84fd0c0a 0x21645cc847316d6 0x2d4c1ad884f10a2 0x21743d6880506be) (w 0x3dc20e882110aa 0x2c241f684bf10ca 0xfb420e8b98965f 0x2cbe597853f1612))) (q (q (w 0x1e925b5c43f0be5 0x14bc3028b6d8f02 0x2d4c42c8b9908e6 0xf8443087ad100a) (w 0x219407b841d165e 0x19523d6cb0907da 0x11cc5ac4b098b8a 0x25241808859165f)) (q (w 0x3dc25f87ad10be 0x2dfa07bc3ed10ca 0x2cba1f6c6870e82 0x14e45cc47ad8f56) (w 0x1e8c21f85f096b3 0x2b125c8c5290a4a 0x161c49e4ba1959a 0x2e9611586589747))))) (q (q (q (q (w 0x214a5d3c5b30cad 0x2be43f38345030e 0xa225d4c2ab16b6 0xa8c06282c7064a) (w 0x582192c64b0c22 0x10542794bab81ba 0x2ebe0c4852c975b 0x1df457589710a59)) (q (w 0x2d6c2248acf0fce 0x12fc2c0858910c6 0x214c2648bae8efb 0xba617682e90f9e) (w 0x19642e382ab03a5 0x2d6442f839b0ef6 0x24f41e986bd0c96 0x404310841d10b2))) (q (q (w 0x2bec25c41d381ee 0x1b8c363899b0582 0x1f3c427818906e2 0x214c17d855505d6) (w 0xb341558b0d15f2 0xcac115877d0c96 0x188425f877b0cb2 0x155608080f710b2)) (q (w 0x11ac35ec7ab0969 0x217c29d839b0c1a 0x18840e988590aaa 0x74e08080f7097e) (w 0x2be458682f315b1 0x276030809c8aab 0x2e9a3bec17f0f4d 0x1ddc29585df1752)))) (q (q (q (w 0x173432b47a78e82 0x2b3e2aa8ba90f57 0x1dea56cc2ab1701 0x120457dc3930b96) (w 0x19641158b3096b3 0x1884535864d0ef6 0x3de08080f703a6 0x4063068aef0c1d)) (q (w 0x8320e9c3db0f2d 0x254c428479780aa 0x240a577c34f12da 0x11ac27d811502d6) (w 0x1d044a3899b096a 0x2cc603485290e96 0x2e0621a83c90e4d 0xfb25d3c49f1275))) (q (q (w 0x74a1f6c7cf097e 0x149425a84e9087e 0x25243a083010e62 0x2ebe07b88570d0e) (w 0x219442c8bb188e6 0x21c4814bb3897e 0xfbc5444bb580d2 0x135c26a8393176f)) (q (w 0x215c5d9885b07da 0x2cb448143ed81ee 0x12d423584fb022a 0x10e4561839500d2) (w 0x8941064903886a 0x93435386c09767 0x1b063158592849b 0x1b025dccb330725)))))) (q (q (q (q (q (w 0x12841c946c1871e 0x1fc03c89c69777 0x26ac38083ea977b 0x55c19482828e03) (w 0x10d421c8395097a 0x16ac2b68b1e8507 0x16aa58fcb9f0bbe 0x218c5a185bf0a7a)) (q (w 0x102c203852b163e 0x215442e85990e02 0x12c1ed886508e6 0x19bc0778b8a8e03) (w 0x12f44db80ad100a 0x10e4141839500d2 0x215c4108855086a 0xe842a840ad81ee))) (q (q (w 0x2cc324866f0ada 0x14c42ff86050c2a 0x181414b861e8507 0x18ac1c949b78bfe) (w 0x1164060845d163f 0x26dc2cd8a4d10c6 0x2b421f828310be 0x26ac37b838b0f16)) (q (w 0x2174380886107be 0x3dc42b882110aa 0x1d0426084c50c66 0xc0435186870eee) (w 0x2ec44c383031482 0x13a4275804b07b6 0x219423989490e62 0x9e40bf8a5a815b)))) (q (q (q (w 0xbe442788530507 0x181430a864d05d2 0x171c32b47018bfe 0x15562aa8ba9149b) (w 0x26da52dc4c916fd 0x1bd43c5874f0a66 0x2b442c4b438716 0x2ccc54440ad87da)) (q (w 0x2e2e250893a96ff 0x2c5a5bfc3f716fd 0xb240e74b178992 0x3dc5bf88568593) (w 0x2dfe1f680ad10b6 0x2e7e32782ed1741 0x2a2427984831779 0x2ce41c94ba18872))) (q (q (w 0x2ede1c88bb6977f 0x2e3c2c38581177e 0x215c5bf8b8f8a7e 0x2b442d83ed01ee) (w 0x2f061fb832696ff 0x2cf41c94bc38a7a 0xcac5d487a0967b 0x1e9c32b82f90bb6)) (q (w 0x2f162d986e30c9a 0x19ec402804902cd 0x11dc2598b530dee 0x18542ff860108de) (w 0x164443185b5178a 0x16942d98b3d0b16 0xf6c1f780690b3e 0xe841cc84350876))))) (q (q (q (q (w 0x21742b68551072a 0x3dc42b882110aa 0x29044a486a30a62 0x1e943b489870606) (w 0x1a1c3a08a5b0f9e 0x6ec02189ee8743 0x2c1416189d3037a 0x9c440280ed02fe)) (q (w 0x213c23b8b530426 0x214c2ff860115f2 0x18b416682ed05f6 0x19243278a630c2a) (w 0x217452d87cf0742 0x1d04298882110aa 0x261c181867f0d0e 0x29da1d0c86510c2))) (q (q (w 0x195c3e78ba90992 0x16cc343864d178a 0x21645e183a096a7 0x3dc42b885b10be) (w 0x1804141884e8743 0x298c30a82e910a6 0x15442b686490c9e 0x2ae43e78701095a)) (q (w 0xe8421f852b0a4a 0x261c3a08a410606 0x2f0c43085310d0e 0x216c5bf885f10b2) (w 0x219407b8857015a 0x741d240ad87da 0x2ec2141c4b9096a 0x2194056885913b2)))) (q (q (q (w 0xe4c2e28b4685d3 0xba6174885a8743 0x11641c984a51425 0x15421c43ed879e) (w 0x1c061fd85b100ab 0x298e2df86b71709 0x1ed2193c53d064d 0xe5459887991742)) (q (w 0x3dc42b84350872 0x2ef44a54b7f90b2 0x11ac06389df096a 0xfdc49d84f70742) (w 0x5940b58804970b 0x1a423584b309f6 0xb8416f803289f7 0x1bf41ba80910d12))) (q (q (w 0x27041d2885311e6 0x2cc427d84b9003a 0x10f43da80690f32 0x2e141db83a908be) (w 0x1ba44a3868f1336 0x10fc292874b0e82 0x2164431854916fe 0x3dc42b83f713b2)) (q (w 0xfdc19380ad10ce 0xce07b885705d2 0x11741c98b8b1425 0xfdc5bf809188b2) (w 0xcc4ec80f710ae 0x2e52019c0ad05d2 0x31c27842e987e2 0xfdc49d84f7064f))))))) (q (q (q (w 0x12d45da894a89e3 0x13dc2358115018e 0x216a27dc3f71276 0x21645bf86899762) (w 0x26840e7468f90ca 0x10ec0f680270652 0x642479c56b0ac2 0x270427a8853026e)) (q (w 0x12d425d89c708d6 0xc044798395075e 0x3dc42b8a771292 0x215c34783f90d12) (w 0x14fc42c868901ee 0x283431e419190ca 0x1b32344c56d0bce 0x2b44ec8191087e))) (q (w 0x8542d041918066 0x7640d685b70bc2 0x186432185530dea 0x15bc228844f0c2e) (w 0x215442e8863155e 0x1e4c3bb85311042 0x1da44c38a410d0e 0x347c85f0f4a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(25,8929282573253957369948),(29,1094505017351143598),(42,936862535503929483),(43,8486439136441965019275),(61,986383984965722142),(66,3547447),(67,113810124980367),(69,1342130966025822218),(72,1085496717511106767),(74,136905506963666),(78,53199119357155448965939336),(86,9187568515483282686044),(91,916177787583101432530488442964),(96,1121530463808970968),(123,95666102321231),(128,1099011914909565140),(200,8929264558855447887964),(209,91819019944070),(210,94018043199622),(211,810746350761476242),(212,124804368777350),(213,127008761258150),(214,14905419600110310195234),(215,99515601338502),(219,194621209362531),(223,1324087979945549830),(224,1324114368224616454),(228,68311392898444387619962934),(231,819750800968704134),(232,1035927981128999046),(233,114363101438023),(237,1085496717980950733),(238,129207784661197),(256,1751932143837470730),(257,12550783030),(261,8966176068551625236614),(262,837765199746654346),(263,1053944579064430763),(264,1053944578930204810),(294,277328793864097631546246447120),(309,8855301946026721869968),(311,16616688732438838669006218255830958086),(315,136905573728361),(321,6937391252185562137352696987500616),(324,837769598330101906),(325,1089973376620331187),(326,1089973376486105234),(327,1089973376620322962),(336,126034796609696959604080660),(349,108207753249116707321823302),(356,833261599850815622),(364,2596448045819238029366478682644505),(372,1085496717980852429),(382,7084382990303103352984),(384,3514711),(385,3449203),(397,1094503916161794222),(399,1121528814205984976),(402,9187577560622668857499),(403,8080624278169261031579),(404,932340789974409249),(413,16711639221),(438,255945292832306852942358054504686526229012144997023775),(452,123314123368387317909225538),(453,14794739153262386675778),(464,1117025764267163848),(465,12027664488512367419398),(466,12027736546106405347334),(467,12027736550504451858438),(473,72846340956976084891861126),(482,12322848430735546228806),(500,12175256455500821782538),(501,12175328513094859710474),(502,1085496717376889039),(506,132506990485703),(512,8929278094398979686604),(527,13318999609771288756258),(573,12470404365078758055954),(574,12470512451469814947858),(575,12470512453668838203410),(632,1058466322915647662),(637,56830298170849812734867355424625713184),(665,194620672491619),(666,194621209395299),(667,136355079839911),(669,15705358563),(670,16242229475),(671,16242262243),(682,75264635340566265322602529),(691,2332724719933924086383570313297926),(696,13577380161132188983369),(699,1085494518957547718),(701,4103511361208363789542352484517682080536657986),(702,13282196222757367775272),(703,13282196226605859799080),(713,9187577558973267247304),(714,9150670557827942711496),(718,247605539200120032794440384522),(733,269902968788159846498022473772),(734,1639371844329504812),(744,4722888963654916227154),(782,1630361895557636173),(783,1675405039931916340),(816,28992077918),(823,14351864145614343323654),(824,1035941727305842822),(825,14499438098204019736582),(826,14647012050793696149510),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,3449143),(832,3481969),(833,576512435524599840),(834,3547451),(835,27717009502),(836,113647919423872291159613528),(839,39881505258598139833481762099732086865),(840,3186967),(842,3514649),(843,3547417),(845,3383583),(849,3514655),(850,19261292638),(851,14499591230488700059682),(852,262473513392650549699564290058),(853,14794739135668052885538),(854,14499591248083033849922),(855,3187043),(856,136905506881720),(857,3186983),(859,132506923507913),(861,127008761233513),(862,4722789869618968805446),(864,1121528264047395029),(866,3187015),(867,3383607),(869,14631026783),(872,4722789852024635015190),(874,3383611),(875,3416379),(877,851275993191800859),(880,711649014735487006),(884,3547457),(885,3219787),(886,2028448957264014187361744988487686),(887,14647165200672710262850),(888,3285353),(889,3318099),(890,14942313105852063088706),(891,15052993570294320398402),(892,3318109),(895,1035908187906162790),(896,1058470171206344843),(897,1089951383434608754),(899,9187577545775369257117),(902,3481935),(903,3514703),(907,3187027),(909,1080944184179867760),(911,936862535235461255),(913,3449175),(915,1035942277397692616),(917,3383643),(918,2842911),(920,3514715),(923,247616118703174372530829410332),(925,1116972981198831736),(927,1053922586415644778),(931,3023201),(932,1067481768574460076),(934,10551929453568162258970),(937,9150666051479267770566),(938,2941263),(939,594280738511653838059383537734),(940,2941275),(944,4722762843069643702289),(947,3383659),(948,3416427),(949,3481963),(951,132506990485680),(954,4722762847470307696671),(956,9187564043226314383566),(957,16712098028),(958,102816014671905),(959,3383667),(960,3416435),(961,1116998273120780461),(968,1520415186962817106571511853606216649854713179204422828098),(970,13023977843319485825112),(971,837765199746654351),(972,11677212689),(973,826976288808761382545797021775),(974,96718788228419618752167965),(975,4722789856972772933664),(976,96721149902591346377883680),(977,1085464828652560415),(978,27918336094),(979,560825885892254658310602559190032735502416),(980,28455207006),(981,134156593365165),(982,316947410474823938545774420047),(985,4722875449007474868272),(1025,15200693613226860347424),(1041,1098973977865068635),(1043,819735405792378934),(1045,837749804301860922),(1047,864771402066083904),(1049,927821796849270862),(1051,98967590600790),(1054,2028466291749552967052931537059858),(1056,86441553801710807428620317),(1058,9150670554527931408584),(1060,133605831123122),(1062,232756606401022273084432007182),(1144,1639370194860736556),(1145,69823804947928686792130593),(1146,133605830860978),(1147,1504246261309063238),(1148,1504264403250921542),(1149,196819561537571),(1150,119311240405195),(1151,113813011112078),(1152,72846377854950238275879057),(1153,465553802291055877585775748448726568067104),(1154,2629919),(1155,4722789856972772868128),(1156,10551947470165694996502),(1157,708176663915671796788658446358),(1158,932357836364718222),(1159,932357836364963985),(1160,15975456864322661515296),(1161,3449209),(1162,3088705),(1163,11843386222602074521656),(1164,1094503917638443206),(1165,13909421544012258082848),(1166,316949224343168704756180254752),(1167,1585315452715278367),(1168,1288059732078305294),(1169,2892063),(1170,8634058125577939419334),(1171,4722911482202540408888),(1172,23690477662),(1173,576512435256164384),(1174,133605830877365),(1175,1080950781651853342),(1176,2028448957264014187371642338213922),(1177,40380189004671561710169697578690240600),(1178,3481959),(1179,1914086473058533414),(1180,38690090862213657397018712),(1181,129207314825423),(1182,1121529913650249902),(1183,977397681265098894),(1184,8892371093803075444872),(1185,289712427268365160154757873716),(1186,116562259992721),(1187,3547423),(1188,28723642462),(1190,8855139778499468304443),(1191,846813858651195502013163159567),(1192,932355637073027214),(1193,86441664500191847218667534),(1194,911162559004888571988586995760),(1195,1020099166546584232057572294688),(1196,1094477525801844870),(1197,11437526296992653131814),(1198,33801262269137772886478038285617666133936902307846),(1199,837771247731761298),(1200,16375980203),(1201,2629947),(1202,132506923630800),(1203,136905506832562),(1204,132506923581642),(1205,1121530463808848073),(1206,1581086),(1207,80273610948694),(1208,3514721),(1209,2892097),(1210,86441664446133808216096785),(1211,105563720523806),(1212,105563317870616),(1213,105563586306076),(1214,869282699550032012),(1215,2842939),(1216,2580767),(1217,105565599572026),(1218,119859653386330),(1219,28186771550),(1220,120410416455834),(1221,13023977812529401692192),(1222,13825720415),(1223,36574286084320138514333728),(1224,1445686270402904086),(1225,1414228693312036890),(1226,1292563883072208918),(1227,2810143),(1228,232759326963731751916523438102),(1229,3383639),(1230,1099010266380452044),(1231,2547999),(1233,1116998272918667321),(1234,136351656386614),(1235,2892119),(1236,11548112178695171801122),(1237,14315123807345938333762),(1238,136905506963634),(1239,1094504467595583658),(1240,3416411),(1241,2842967),(1242,136905507012824),(1243,112443752355270242096283730),(1244,132505111470256),(1245,16644571265),(1246,1085494517078237350),(1247,1085494517078286505),(1248,106114549735447),(1249,120410617798795),(1250,13208413754460270542886),(1251,95667310641286),(1252,1294431),(1253,8633787858466026315806),(1254,8929278060856559296542),(1255,132505111175335),(1256,9150670557827942449320),(1257,4722789838828884639758),(1258,16644964481),(1259,132505715417264),(1260,16644423769),(1261,1693419988129865753),(1262,15772237997),(1263,131955691233424),(1264,1040445877024571527),(1265,7084382987553988771984),(1266,3039543),(1267,15200693644016407478328),(1268,113812742193233),(1269,235228254685759019721720832026),(1270,1933373),(1271,2028404384168011861222355525255174),(1272,13873000952519625441336),(1273,12987016786332369551377),(1274,977380085656101010),(1275,977373487780929670),(1276,9150639008432972570679),(1277,936862532081139847),(1278,1116976274834137143),(1279,864791195691196473),(1280,1085484072456282316),(1281,1058466322848465038),(1282,8892393606303452627088),(1283,129207784038539),(1284,96718788480624496352821280),(1285,132506923581610),(1286,1933429),(1287,1998909),(1288,792320315233406496654588575776),(1289,16376537323),(1290,113813010128967),(1291,7084261359569871495198),(1292,111830102944390724457275474),(1293,1117027414004408500),(1294,316932297315487608762469187606),(1295,12617949363),(1296,111838994743435552883564642),(1297,1540213),(1298,1933493),(1299,11585073225236054728730),(1300,134706416476306),(1301,9150666051479267770439),(1302,1540205),(1303,1085497268072218825),(1304,1630433364417462346),(1305,132505110683753),(1306,132506722107441),(1307,16711852220),(1308,1058441581554278491),(1309,1085495067505336465),(1310,13208413754460270772294),(1311,9150449786876590481433),(1312,3449191),(1313,134704738697416),(1314,119311240364231),(1315,7084401006900636123292),(1316,113643749955257344492765209),(1317,8634112159971199967296),(1318,134156190711981),(1319,136903694032953),(1320,1914089222441615402),(1321,15839469781),(1322,120411087610058),(1323,7302553858654636807934968194465862),(1324,819750799894126649),(1325,106391892169537453822763033),(1326,119310837670022),(1327,262466865186225991416331452422),(1328,7637843847213575487627),(1329,136355617005785),(1330,120410617389203),(1331,133605361361050),(1332,1058466322915647686),(1333,136905573990569),(1334,1099011915849023691),(1335,10589007610744807292960),(1336,10551929440923711389721),(1337,133056142303399),(1338,2028466291749516060052333485178886),(1339,576512435524665376),(1340,4722789871818260496410),(1341,38689574254288856049926223),(1342,2028466290842674116885172300431366),(1343,1099011915513651410),(1344,1053962723422486732),(1345,232749654376493142173167042574),(1346,4722789854223926706202),(1347,7505387856700126030729720984199195),(1348,133055605539018),(1349,1085497268139204777),(1350,1121528813870252208),(1351,38688873246482259215908886),(1352,132507057684680),(1353,856686849419560108616812060701),(1354,38688873214930670927953942),(1355,9187573055923462799573),(1356,86441664356061815668711446),(1357,114363102093451),(1358,16617114724944771795730637837180223498),(1359,15772000413),(1360,129207784562893),(1361,1292563883072307222),(1362,1085497817022742734),(1363,13577380161132188786736),(1364,11437373169657520209951),(1365,16376537293),(1366,13577380161132188991567),(1367,594280738511653838060591497304),(1368,232759326963731764560974307354),(1369,133605831123154),(1370,130307900211400),(1371,106390194915956985806004256),(1372,11677212697),(1373,4722789853673566847002),(1374,95668115349537),(1375,4722789869618968707094),(1376,38689094625413994817773590),(1377,114363102478471),(1378,8560329705972183711912),(1379,1062952328074338395),(1380,1098981125093302363),(1381,96721149902591346377949216),(1382,1121523315976634537),(1383,75264635367587863086825505),(1384,1121523315976364201),(1385,9187577559523492823249),(1386,11678122017),(1387,104575551798932479471476767),(1388,851283146326786216),(1389,133604756594787),(1390,1044962122311254216),(1391,11806492703664571351065),(1392,1040455772629418119),(1393,8707921672962785788108),(1394,8523328116589763641482),(1395,12322934004626561294410),(1396,13356528207179717099562),(1397,11677212701),(1398,6937420966373282454330931436748870),(1399,86445317329336456194555918),(1400,123616539322239865447612450),(1401,4722789856972504432672),(1402,4888645085047460803088564462485536),(1403,12507189738243388162054),(1404,98967724851368),(1405,1121529914053001416),(1406,86441553801698162977775641),(1407,1878060425422848074),(1408,14698102867),(1409,14697521179),(1410,4722789838828884672534),(1411,1099008063128797341),(1412,16376488141),(1413,15975456864322930016288),(1414,1121502422503899308),(1415,579425459663903088503338655944),(1416,70730646931628794983317704),(1417,1094504467595583690),(1418,134156727894099),(1419,12617996332616565317657),(1420,136904768413877),(1421,931043344366741608341088960596),(1422,1121523865061089449),(1423,136905641001160),(1424,136905573728345),(1425,8966176086145489240238),(1426,8892389113699881304268),(1427,2271889873848535090615370251567138),(1428,2332744531810993868252225357930575),(1429,869282699550081172),(1430,986383986577334406),(1431,846785747288966696202599587919),(1433,1121525514328776878),(1434,2068998919981883390543564107759622),(1435,134156526633164),(1436,1121528264315805900),(1437,14698496027),(1438,136905037021384),(1439,96720817861198019605954589),(1440,14697521227),(1441,503637843795665278203456702812373312405570),(1442,16443605173),(1443,136355684122836),(1444,3039579),(1445,8043735295270669877451),(1446,67963555842068352477073370509482319890),(1447,901329760518984575619112189995),(1448,132506990739537),(1449,2776774928699862858511844133188682560914030679),(1450,1630433372470599754),(1451,1085497268139172013),(1452,9187573055922657452232),(1453,103915527143581),(1454,12618523257621661278278),(1455,13651576987533643243570),(1456,1121528814138753193),(1457,33618462928722838647063724875680501199802567622688),(1458,4722875441310759321679),(1459,7627077366491404415415201427030088),(1460,14698102859),(1461,132506721845329),(1462,24898437214),(1463,75263602025646816876478609),(1464,129754049290271),(1465,12766061181414587195474),(1466,57494040027610030316901101398695575643),(1467,4192714342002547144192284552566689011404963906),(1468,13466573562360965169186),(1469,136355684122841),(1470,136354006147272),(1472,1035947225267167434),(1473,3724368744495445259213762556098501381221564482),(1475,1121523315976511686),(1476,11585338992043653046298),(1477,1103511116020621519),(1478,136905572950073),(1479,616567288210322740385846780078),(1480,7140004938917366943235141586845727),(1481,103367400751573946060759059),(1483,1121528814004502732),(1484,1044962122311344334),(1485,136903761952921),(1486,1121531009068007592),(1487,75264192600716640590872729),(1489,9187573052625062256814),(1490,16376504493),(1491,1058466323519676623),(1493,86441664338047417159204889),(1494,130306826453197),(1495,430841822765942270855284973650),(1497,1067455377946534026),(1498,708164270802527116120000036890),(1499,133055605498061),(1500,9187537013380736417966),(1501,134704336044232),(1502,932340790176391311),(1503,1121528264315732168),(1504,1058470171944542382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214c2d98b9112d9 0x10ec1ed83290b3e 0x149421f8861086a 0x101c02686ec8d9b) (w 0x17b42d9859f0b42 0x11dc00d856d0ae6 0x12d425d855108de 0x1a3c36683950aae)) (q (w 0x276453b8525087e 0x208442a885d10b2 0x1d0429880f710ae 0x29044a483010d0e) (w 0x217c3d28769130e 0x1a3e432886110ce 0x1a3a366c6ad0df5 0xce05680330322))) (q (q (w 0x2b61a2834115f1 0x64612182470cf9 0x1a3e2ba81bb0aa5 0x252e402811502c5) (w 0x5924d0c5fb0581 0xd1c32c4b3181da 0x2b432c4b7f8fce 0x2dd601d8b74970b)) (q (w 0xe4a5c8c3a90635 0x271c18d8b95890a 0x214a5d0c3af0752 0x2af61a8835f157a) (w 0x15525d4c3ab138d 0x24f22aac64d14d6 0x2ae43e7855509ae 0x24f631089290a52)))) (q (q (q (w 0x214a5d8c419064d 0xe923bec34f0efa 0x1dd409481670032 0x2f0e4a486a301da) (w 0x20140408a6d0871 0x11b435686fb1786 0x215442e8baf08d6 0x1144227843f0c42)) (q (w 0x1ed455e884f0a92 0x2144431852508aa 0x14a407b88570efa 0x2dfc1b14bc39252) (w 0x2efa5bfc15502ea 0x2cb421d89890752 0x2dfc402807b0102 0x2af43be8bc310b6))) (q (q (w 0x24f431080f710ae 0x11543da843f0a52 0x2f0e43189290a4a 0x10ec35ec3950d79) (w 0x1dea5e2c0f710ae 0x267631083ef133a 0x11ac0648bbd1789 0x2f0c29d860d0c1e)) (q (w 0x149421f84550f6a 0x188449e88591252 0xcc07b885710ce 0x3ac402493d90c6) (w 0x2f0e1ca80810976 0x11ac1c78a2b0969 0x2dd2515c60d0202 0x18f42b689190752))))) (q (q (q (q (w 0x1cac4898a2b0c2a 0x215c3a087431336 0x1384319885901ee 0xfc42d5472b8a72) (w 0x23cc1d48ba10076 0x14a4292843f0e02 0x3dc42b85390e56 0x10e45e18a748e57)) (q (w 0x167c1ed83e7086a 0x1e2c0db8b1b0bae 0x1ed44d5838b0d5e 0x10fc22a844f08a2) (w 0x1e4c18087690a4a 0x25243d2846d0e82 0x1cac4308baf0d0e 0x17d4410885510ba))) (q (q (w 0x3dc42b854910c6 0xf4421a438b90b2 0x77459183a91232 0x1f9a395c53907ee) (w 0x121c402817514ca 0x13d2479cbbd0102 0x189c2408611018a 0xfe41f78393138e)) (q (w 0x10ec21c83af0752 0x10fc22a87b511e6 0x216c49485290a4a 0x218c07b88570716) (w 0x13b21c5c033127a 0x214409489490e62 0x2044298805069e 0x10d421d83db0652)))) (q (q (q (w 0x1d5a515c0f710ae 0x11ac56dcaaf15b6 0x1ed45158395175e 0x14a4292843f08aa) (w 0x28ae42c88631252 0x252456d830116b9 0x1ed4479843b072a 0x14a4292843f08aa)) (q (w 0x218c07b88571252 0xe2c515885b10b2 0xafa1c5c033127a 0xfec21c493d859a) (w 0x10ec1d58bbd138e 0x2c8a515cbbd08be 0x2ef4515843908b6 0xa141b14a2b87ee))) (q (q (w 0x1fc040861112b2 0x13a43da846b177a 0x1a8c398845515de 0x215c34389490f4e) (w 0xfec42d806901ee 0x10d421d83db07ee 0x2e8c2c983cb07a2 0x218c07b88570aaa)) (q (w 0x19242b68a6b0c9a 0xe2c25f80330c42 0x3bc0e0428590ce 0x1ae414a82c1057e) (w 0xdc437a86f70cfa 0x1784291844f048e 0x1b8c3bb87a70cfe 0x2174343898716a6)))))) (q (q (q (q (q (w 0x15b4166882110aa 0x214c26084c50c92 0x84c176884f05f2 0x13243e782f315f2) (w 0x216425f8a6b0c9a 0x18841c588630a92 0x216a176c8670066 0x10dc1ed899d09d2)) (q (w 0x1cc422a87b5177a 0x215c34389490f4e 0x11ac310886301ee 0xf44306860f0192) (w 0xbb42c9853b0796 0x1924535856d050a 0xcc43386210c9a 0x2432142c38b097e))) (q (q (w 0x18cc4ec42ed87e2 0x2802142c38b050a 0xfc4393438b88b2 0x294c1c94523871a) (w 0x1d2a2aac5bf0d6e 0x2ae452d88531222 0x8fc3e782cd06f2 0x162c4eb84d70c96)) (q (w 0x164e0f785f286f3 0x14ec57c85810c96 0x184430685cd054a 0xe4c24f8a530cb2) (w 0x1e9e3108aab0aaa 0x192c16683771595 0x1e642f3832b0dd2 0x1ed43bd86590e96)))) (q (q (q (w 0x1e9c21f84610a4a 0x188425f885906f2 0x1dea1bbc0f710ae 0x29da1bcc62115a6) (w 0x18843268a6b159e 0x89c32b47a786ee 0x2be42e6890d8be2 0x216426487cf05e6)) (q (w 0x193453583790f4e 0xcc433862106ee 0x9c2b54377850a 0xe345be4379938e) (w 0x244607689088f4f 0x2b5226cc3d309b1 0x10ec19488531476 0x10ea4acc3c907a6))) (q (q (w 0xe4c5d0848506f2 0xc6c29c82e90e02 0xde6152828885d3 0x216a380c3db0879) (w 0x244425c81151602 0x25b44e0874d10a2 0x26761a8884f069e 0x25b44e0894f02c9)) (q (w 0x80e1018850929f 0x59442d812901da 0x10d403483f702c6 0xba42ca4a018876) (w 0x276453b42e98b7e 0x172c5b84a5b8c66 0x23cc0408925100a 0x2402565c4610876))))) (q (q (q (q (w 0x17b42f885950c52 0x240623085cb1556 0x99457c82a50cb1 0x15642f685f30b9a) (w 0x2b3e31386110c1a 0x1c8421c89b116e5 0x120425a8bbd10b6 0x14ea390c46b090a)) (q (w 0x189c390860d159e 0x2b2c1ca89010726 0x1184174885913b2 0x18cc52d87990f6a) (w 0x1842174c0f710ae 0x2be44e386290502 0x15a42e689cf004e 0x1dba390c5830bda))) (q (q (w 0x249413389018b7e 0x10ec19488f310a6 0x2f12133c45d071a 0x2be41948629162a) (w 0x173429d826510a6 0x27644b283b31476 0xf2c1d583f510b2 0x1ed401c894104ce)) (q (w 0x2ae44ac87990f9e 0xba41c7845d14b6 0x215c14283770c66 0x1e32019c03301ee) (w 0x1d1c29640398dea 0xebc21e42678bbe 0x251c4cd84fa850b 0x10fc296874b0e82)))) (q (q (q (w 0xba607b885709e2 0xdde31e83c116ed 0xece3a087930a5a 0x271c08a848309e9) (w 0x1a4013839302c6 0x158421d856b0b06 0x25060ff85a489f7 0x15a24acc48714c9)) (q (w 0xebc22e85830e3e 0xfbc24089c70726 0x1c7e27b84f507f2 0x80e4a989210405) (w 0x1b6c066818f0299 0x201410181630f9e 0x832101c0690102 0x2b1c2d585ad07f6))) (q (q (w 0x208a36dc5bf1472 0x1e1a490c5890c8a 0x214c2ff8a591616 0x2d6c1a38615038a) (w 0x169c32d86550656 0x24842b085690a5e 0x248628087e71736 0xf6457c81eb0ad1)) (q (w 0x1c1c1c9862d0b0e 0x1f9c51c89211666 0x1e4c31e41eb8a02 0xa0c411899b0c2a) (w 0x1584362856d03da 0xedc2d389ab0ad6 0x215442e83a1168e 0x219423984fd09fe))))))) (q (q (q (q (q (q (w 0x1e421ecc8670a92 0xe3c3a985a7141a 0x13fc42a885d07b2 0x219442c84730066) (w 0x219c07b859910b6 0x10d41f881eb07b3 0x216423980f710ae 0x7ae019886510b6)) (q (w 0x16ba383c7950a59 0x1e4651c8ac70f2e 0x2ccc253894b0295 0xe4c04b80930102) (w 0x1a43c885c508d2 0x25e28087e7087a 0x25c20989211771 0x21743198b43076e))) (q (q (w 0xcc27e84ff10aa 0x152407b88570b32 0x2044a58202812f 0xa0a101c069177a) (w 0x10f23c8c9ab0d8a 0xe844ef820307b2 0xedc42b85010fce 0x13f42a4899b0f22)) (q (w 0x215407b803309fe 0x1d043bf809710ba 0x2164239874b128e 0x10fc296886510b6) (w 0xd1c3d0409783d6 0x1af404b41eb8656 0x216c432885908e6 0xe8611f81ea812f)))) (q (q (q (w 0x16143c385ef0dd2 0x196c30a8b5b0bfe 0x1b6c2df8a130a5e 0xcc28087e7012e) (w 0x216c432885908e6 0x10ea04bc0f710ae 0x10fc3da83950406 0xc0429689f3096a)) (q (w 0x1a1c4a487410d46 0x25c29e86db10c6 0x14043f380f710ae 0x219442c84730066) (w 0x11443c8409790b6 0x25243a083010a5a 0x215442e88630d0e 0x2c640e743d981ee))) (q (q (w 0x17b40f3822915f2 0x1d0c296843f0be6 0xe541d784b50e46 0x1dfe2c085610ac6) (w 0x1e561c885cb168d 0x208c0f585851469 0x1ba41d986150cb2 0xe5425a87291336)) (q (w 0x215442e8795124a 0x219c2ea85010fce 0x13f42a483d90efe 0x25c29f803309fe) (w 0x2164432885b08e6 0x2c1a3cbc0f710ae 0x15ac2b081c50bce 0x18f430a89c113fe))))) (q (q (q (q (w 0x1e441ca83bd0c86 0x266c48984b9096a 0x10fc29687410e86 0x219c2a4885510ba) (w 0x2be23a1c8570efe 0xe4c32d862f0b9a 0x16142c18b5b1046 0x1e5a3bfc5010fce)) (q (w 0x3dc2a483d90e86 0x14043f384fd09fe 0x219442c84730066 0xf6604b853f10b6) (w 0x1bdc4ae83e70cf5 0x181400e8399015e 0x1da43c084b9096a 0x25243d283010e62))) (q (q (w 0x21841ec885f0a62 0x208442a885d012e 0x11cc01984fd09fe 0x25e42d886510b2) (w 0x2be2c482fb0c9d 0xf6651c8b9d1045 0x1a1c3bb8a2d0bbd 0x2e7c2c0856d10c6)) (q (w 0x2bc5ad83d90a7e 0xf6601985010fce 0x1a1c3a0877716c5 0x166451c86db10c6) (w 0x1d0e01980f710ae 0x14c43d28781136d 0x217c29e874310c2 0x1bd43e7878d07b2)))) (q (q (q (w 0x131c4ec84c50992 0x11cc04b84bf0a3a 0x216c27f84fd10b2 0x2194019885510ba) (w 0x12fc59989d8812f 0x215c1fb82e91512 0xf6642c809701ee 0xb223a1c3a9170d)) (q (w 0x192c1d7842f139e 0x160431585610ac6 0xb263a18bbf0726 0x21440ff83310629) (w 0x213c07583570cf6 0x2e24402874d02c2 0x253c37b873710a6 0x14b421f840d08a2))) (q (q (w 0x1d0435183010dae 0x218c34389490f4a 0x1384410885510ba 0x11dc23783d910c2) (w 0x13d408a886510b2 0x3dc42b803308d6 0x17ec1894797812e 0xcc428286d70766)) (q (w 0x21443f3869d0d36 0xd5c09b816310a6 0x73c4e3880506a2 0x2174034802702d6) (w 0x2164237854910aa 0x13d408a89c310ca 0x13cc1f782c910ce 0x1e5c2ea803308d6)))))) (q (q (q (q (q (w 0x15842b581ed012e 0xf6429f80f710ae 0x10fc48d86888f43 0x219c2b087a10876) (w 0x11ac27983ef0592 0x25c3cb83d90a7e 0x27ba344c0f710ae 0x77c149821503fe)) (q (w 0xdcc1b88313062a 0x58442980eb0662 0x251c342899b129e 0x21743a587410dd2) (w 0x3dc42b882110aa 0xb342fd898e8527 0xd8c19882cb0626 0x1b544cd894f10a6))) (q (q (w 0xd8a3d0c8510d36 0xb3432c82cb015a 0x1e4c1d986430c2a 0x21742b685370f42) (w 0x2164237854910aa 0xb24433811510ca 0x17541ec853f07de 0x2cb4279842f0f2e)) (q (w 0x141406280bf0282 0xebc4e381370fce 0x11ac27a89c30d12 0xcc04b80f710ae) (w 0xc4c2fd8376817f 0x1b8c37286d51226 0xd444298331167e 0x2fc2f98ac5047e)))) (q (q (q (w 0x11bc2a4885510ba 0x14fc1f782c910ce 0x14b428287970baa 0x1f9c0a088510526) (w 0x20144e189c7026e 0x1a2421783af165a 0x11ac27a811509e6 0xf6443084770066)) (q (w 0x215c04b885910ca 0x273c2b140bf81ee 0x1a2421780bf0b0a 0x13cc1ec853f0f2e) (w 0x25c07b885708d6 0x58c09e8804817f 0xa4e0348115176a 0x18f42e9822b1445))) (q (q (w 0x1a1c1c78793168e 0xb2e2b0856d0ea6 0x14b41dc840d0f21 0x1c8c3a0848f096a) (w 0x160c34f869b0726 0xd7c40282cb09f6 0x7b40138867039e 0x21742b585610592)) (q (w 0x21642a4803310aa 0x10ec05f83d90a7e 0x215c21a83ef07f2 0x73a164c09701ee) (w 0x1af416442cb83ce 0x24aa05fc0bf10b2 0x2fe05f82c9887e 0x2fc25f8b8f13b1))))) (q (q (q (q (w 0x3dc42b809707b2 0x175c2f68862817f 0x16cc1ca85510ada 0xa4c2cf843f0876) (w 0x1a8c3b48a410a5a 0x25243d289870e82 0xf6c43085310d0e 0x215c27984f51276)) (q (w 0x2fc42f809701ee 0x10fc193437790ca 0x1da43c0852d1442 0x14c434387a50e82) (w 0x215c04b8bc110c2 0x2fc42f853d01ee 0xe4a1bbc37710ca 0x12bc58243b38832))) (q (q (w 0x1e345c489b7100a 0x131c26286f50e6e 0x138442a885d10b2 0x187436b8377092e) (w 0x14c43b48a21022a 0x218401987a50f02 0x219405f885f07b2 0x2e4421d4097812e)) (q (w 0x1ed43c8820308d6 0x14b44f9843f08a2 0x25243a086a30602 0x13fc42a885d0d0e) (w 0x152428087e709fa 0x25c29c86db10c6 0x2fe07b88570066 0xaa42b081ed15f1)))) (q (q (q (w 0x184c30683a90356 0x21621bbc5390636 0x219a05fc85b017e 0x29b41ca862115b6) (w 0x1ed410184390876 0x3dc42b886313e6 0xcc28087e7012e 0x2d6a1ecc52d087e)) (q (w 0x16fc32d85ed0b1e 0x1f9c04b831b07b2 0x14b421f80330a02 0x21c05e814a885f) (w 0x2014032816b02d2 0x10d4500820307f6 0x11ac25a83950876 0x10fc42c8523085e))) (q (q (w 0x1d0435183010a5a 0x3dc42b86871292 0xcc51c85010fce 0x163c22e8964810f) (w 0x196c3038b5b0636 0x1f9c36d85bf1426 0x2fc04341698a02 0x7ac32d408790b6)) (q (w 0xf6c2cf85b30bb6 0x80c3578439036e 0x10fc22887b51356 0x1b8c3b4852d13e6) (w 0x1a1c3d286a312e2 0x215442e88631292 0x25c2fa80f710ae 0x14043f384fd09fe)))))))) (q (q (q (q (q (q (q (w 0x184205fc8610066 0x12d423584e51326 0x214437186d51336 0x1964564832b03d6) (w 0xea411f83930c4e 0x215c49285f3072a 0x1dfc28087e701ee 0x21c2a480bf1266)) (q (w 0x2164019885b012e 0x394035866e836f 0x2014484895301d6 0xb6c4ff867706be) (w 0x904166864b10ce 0x21744ce885306e2 0x21444a3882110aa 0x2b2419581eb03aa))) (q (q (w 0x1ba44cd86591046 0xe4c3a587410c4e 0x118422e852d0f6a 0x1dfc42c81b7087e) (w 0x215c2a480bf1266 0x14043f3809701ee 0x2fe043803310b6 0x10ec1ca84b510b1)) (q (w 0x27cc23587b50406 0x14043f3886307b2 0x10fc07b88570066 0x1dec2ca41b78a5a) (w 0x100a0f5c3930b96 0x1c9c0f580570722 0xa6410b867c8407 0x8fc49381d506e6)))) (q (q (q (w 0x219c57c84e30b46 0x12d42d985cd0be6 0xf2c30a86210c52 0x40437b839507ea) (w 0xe341c783b7124a 0x21644a788530406 0x1da4296843f036e 0x1a8c18089710dc6)) (q (w 0x14ec4a486870f4a 0x208442a885d017e 0x13fc04b80f710ae 0x21c430803309fa) (w 0x2abc433408790b6 0x208a05fc6150c42 0x25c4ec862114d6 0x21c25f803310b6))) (q (q (w 0x190c2ee8374810f 0x25c448986e30a5a 0x6de4a489870d0e 0xc6e4c48bb11759) (w 0xd7e32c822b0ba6 0xf6639586210ef6 0xd7e395835f0ca9 0xfbc4c4832709e5)) (q (w 0x13d43528292885f 0x27cc3da8bbd090e 0xe4c1d4843b1252 0x215c0438097085e) (w 0xd7c31382c901ee 0x215c043809710c6 0x7344de429381ee 0x271c1448af9075e))))) (q (q (q (q (w 0x184418e80c5054a 0xc9a1afc9c309ea 0x121c1c9871f08ba 0x17342e5835f0902) (w 0x1c82193c6550cb2 0x10ec2b083f90c0e 0xe4c1d48583086a 0x189c1c58627085e)) (q (w 0x215c0438293064e 0xf62149c09701ee 0x12fc4ec86210182 0x25c07b88570526) (w 0x1b8c1d04293810e 0x163c343834d0be6 0xe4c1448af906a2 0x12042438319054a))) (q (q (w 0xc6c2e9860d0c1e 0x196411580f710ae 0xba429d82c90caa 0xa4c0438859012e) (w 0xb2414980be8593 0xe2425a431b812e 0x167c0fe854b0cfa 0x15b42f685b315d2)) (q (w 0x14b431e83db081a 0x1da416f82db1206 0x1a8c18089711226 0x25244c387a5124e) (w 0xd5c1a8885110a6 0x215c410885510ba 0x2164174886101ee 0x219c30a885f010e)))) (q (q (q (w 0x189c0f583b70c42 0x25c149831b0592 0x253c4ff40878066 0x252449386a30602) (w 0x216404380f710ae 0xb2431088670c2a 0x189c18d838b012e 0x25c07b88570592)) (q (w 0x27cc3a385e4810f 0xeac21d41eb88aa 0x2b64115834c8527 0x19645ad82f305f2) (w 0x1dec535864d0f9e 0x12fc4ec84c90c42 0x2a1442842c990b2 0x174c4c481150642))) (q (q (w 0x183c195822b04da 0x3dc42b86550cb2 0x25c164808685d3 0xe4c2418a64810f) (w 0x10ec1fc8ae4812f 0x11cc25c42c98872 0x59c4e088588637 0x6e4042893c8643)) (q (w 0xd401887330212 0xf6c08a89c709de 0x36421e816d14c2 0xc625a84b9072a) (w 0x27041b1813102d9 0x7c45ad413181b2 0x17c0a780a3013e 0x11cc25a409f9536)))))) (q (q (q (q (q (w 0x10ec1ca885903e3 0x20140948320864f 0x1a4194808110a6 0x147c3be8851064e) (w 0x3dc42b80870066 0xc864a483010d46 0x2704098803106c5 0x34c42c84730972)) (q (w 0x213c3e7885104f2 0x5bc55e8ab90efa 0x252418080870a3e 0xc8422d845f0726) (w 0x219401985010fce 0xc607b885710b6 0x24c42980cf12f9 0xe4c0188329177a))) (q (q (w 0x5bc190845b08be 0x14043f38865010e 0x3dc42b803310b6 0x24e0438ad50063) (w 0xebc4e38131157d 0x5bc21d809f072a 0x216455e877d0a3e 0x3dc42b8033010e)) (q (w 0xec1a585d2819f 0xe4c31386550cb2 0x174a01dc45b08be 0x31c20d822d06ee) (w 0xd1c32d814d02a6 0xca45de8853019a 0x5bc55c87cf019e 0x14043f3803b010e)))) (q (q (q (w 0x33e07b88570066 0x214c11f83290149 0x16cc1a380370bc6 0x195432c88230eee) (w 0x2ae43e780bf0d0e 0x147c0b7803b019e 0xcc28087e70a42 0x218c07b8857010e)) (q (w 0x216c043809315aa 0xe3449982028127 0x100a067c85b02d2 0x80a098c439013e) (w 0x214c51d83cb0efe 0x33c49281310652 0x1ed4230803102d2 0x14043f380930f32))) (q (q (w 0x5bc07b885710b6 0xc601980870a3e 0x10ec1d480970591 0x2efc09b8ba88127) (w 0xc0c3b488671442 0x14c44c387a50eae 0x21841ca809310be 0x13c4217843b013e)) (q (w 0x3dc42b808702de 0x8b42e940978062 0x2dc45bf81531716 0x2af40b7896d068e) (w 0x2ae43e7839301a6 0x3d41fc89c6819f 0x4cc0b6807b09ee 0x33c429836302fe))))) (q (q (q (q (w 0x5bc04b845b08be 0x2ae43e7877d157a 0x21c01880f710ae 0x4dc0668b2a812f) (w 0x33e1948bbd10a6 0x2ae43e7816f012e 0x3dc42b8031010e 0x14ec05f82e8812f)) (q (w 0x23cc01d82c91456 0x147c04b886512b2 0x2bac3f380f710ae 0xce01980870062) (w 0x1da42a88a330b3d 0x14c44c387a51482 0x24c1ed839510be 0x13c443084390876))) (q (q (w 0x33a01dc0f710ae 0x1f9c55c87cf02de 0x1e8c052409395d6 0x25644e3803500f6) (w 0x24c04f803b10ca 0x5bc0198461085e 0x3dc42b8ab90f9e 0x21c0188aeb0fce)) (q (w 0x2492018c08715aa 0xce1c683c90d6e 0x2e1201dc62d0c99 0x196203dc58d0c8a) (w 0x2be405680878c5a 0x17b42f985cd04c6 0x219c336885300f6 0x1ee33488630cca)))) (q (q (q (w 0x196c32c85cb163d 0x162c2c680ad0127 0x2be43168650812f 0x17cc2e68263161a) (w 0x9745ce409f8bda 0x1ec04b809e817f 0x1994433866d10a6 0x2b203dc66910c6)) (q (w 0x192a04fc65b1516 0xe4c58680cf894a 0x25c04f85cb0b9a 0x219c3368853079e) (w 0x1ec33488630cca 0x2be4316865680f7 0x17bc545825d015a 0x1734586864e813f))) (q (q (w 0x214c03d8097013e 0x218c33288670cda 0x374541407b8cd2 0x27e3428314812f) (w 0x2a02018c07b0061 0x193a03dc393093e 0x19142f640ad85ee 0x13aa07ac5cb0caa)) (q (w 0x30c0d140f7823e 0xcfc3f441318056 0xb8443f41698a02 0x80e29c85b082db) (w 0xb2609081250cf5 0xba609181270cf1 0x26e2190c40f0b79 0x2c413432788c6))))))) (q (q (q (q (q (q (w 0x8d42b44329801a 0x9c11b82ca86bf 0xdde11c85f08597 0x1832194c0070651) (w 0x213a1c4c4a5093e 0x14e41c443a186c2 0x14fc19284f48757 0x10f2192c5810ac2)) (q (w 0x127c24443d98112 0x13c64d3891e885f 0x29ca27dc04714bd 0x31c27945218bea) (w 0xd2432c453789ee 0x175e1aa88068ba7 0x70c2b1460790d6 0x23e047843a8d13))) (q (q (w 0x12d2352c4130805 0x137a35bc4ef1366 0x2c6a26ec4dd071e 0x4d40a640398072) (w 0x19b44a44135867e 0x53c05c815289bf 0x89c114865a8173 0x7460f681d08d7b)) (q (w 0x17c236dc3d30725 0xea41c9471f844e 0xaea395c9890e43 0x9444e842bb926a) (w 0x104c23347478362 0x197c1698a1c8eaf 0x183415482888efb 0x1a9421d477f8c26)))) (q (q (q (w 0x1e461b089c88d4b 0x15842b581ed039d 0x16c45d985aa839f 0x1e661e985688f2f) (w 0x1e46285879110b1 0xe8a3d0c2790c05 0x180a366c37d0d9a 0x9e415f47a38f02)) (q (w 0xe0c2a089ee8f6b 0x1f9e1528a1e8707 0xe4a410c7810c09 0x16042b1482394ce) (w 0x216e29888cc90a3 0xed242ec3cb0769 0x14c430043b58792 0x21862c585ec90bf))) (q (q (w 0xc8c2d685c7034d 0x1934535895f0546 0x183c18c865890c7 0x1b6c32548f38c42) (w 0x32443188f312be 0x1b6e310860f0c1a 0x69c2e3833d0cad 0x1934535895f0546)) (q (w 0x218c1c486da90c7 0x183c30680c91612 0x10542d846db8c42 0x112413348638b5a) (w 0x3b425c42678cd2 0x202c0be87ba91e7 0x206c08d87fa9207 0x170c2d6491b911e))))) (q (q (q (q (w 0x24a60768a829243 0x2ab2499c4490851 0x1c381493d8cd2 0x1c41547038016) (w 0x1b82415c00d0016 0x252e00680070016 0x1c005800d105d 0x25760d583b0929f)) (q (w 0x225a4b6c5390ad5 0x158a4bec89d0736 0x2e9432a498f8a72 0x267628087ea9327) (w 0x109a4d9c5bf0bdd 0x188432b442787c2 0x26f61cd886e9373 0x4224e0c53110ed))) (q (q (w 0x29d24e1c11113ea 0x252a1eec3e307ba 0x24824e3c25504a2 0x4e427b4921840a) (w 0xe4423349c987fa 0x277e1cd8a5693b3 0x17824fac4490a55 0x9944a549ff8ade)) (q (w 0x1b1433b4a0184be 0x16fc5a28a12943b 0x28862c085ee943f 0x2012515c5cd0e3d) (w 0x28ce2e6876f04a2 0xf416981130f99 0x5141ae8003100e 0x6d427b853701ae)))) (q (q (q (w 0x140440982cd0362 0x25c425f83710a56 0x19844a4892b0dd2 0x65c3ab866d0722) (w 0x10fc402879108ce 0x1ec40c1833d0656 0xd14405834b0fc6 0x35e2e68a330cb6)) (q (w 0x51640884c70e0d 0x2cf432a881f0c2a 0x15b43c88459087e 0x60c06b866d0bde) (w 0xd2c3f182270f62 0x28cc32d83451016 0x15b40a240d78b9a 0x195430a881f0bde))) (q (q (w 0x1e440c3866d167a 0x1f8c40580d708c6 0x196c1a58227068a 0x35e2e6843f1466) (w 0x14b20a2c58d0b25 0xdc4373897116d6 0x202c3e6866d0312 0xbdc17d81ef0656)) (q (w 0x16343258659059a 0x24c20c1c791097e 0x86c24e829d081a 0xdd4081852d0a52) (w 0x1b8c349874106e2 0xb4c07081890d0e 0xe4c40887cd076e 0x203440085cb1736)))))) (q (q (q (q (q (w 0x19b43c884bf102a 0x2d44296449d900e 0x164e3c886e712e2 0x164c1b9823f0bdd) (w 0xcac19f87e3030e 0x19b425f849d0cb6 0x164e5b68600893b 0x16340ea83570939)) (q (w 0x202a0c1c1830c56 0x20420c1c183069e 0x17cc21f892b0992 0x1f343c8866d0312) (w 0xbdc17d81ef1016 0x252c2c681830c9e 0x27342c941838676 0x158c403881704f2))) (q (q (w 0x193c29f81e905d6 0x207430a858d16c2 0x7560c188090c42 0x75433680ad1015) (w 0x2b653587910b1a 0x18b40eac2ab0cb1 0x12762df865686af 0xd5e31683570c99)) (q (w 0x24c2056c0ad1296 0x15440fe82dd0732 0x1b8c49a85a106e2 0x1ea453b840d0ed2) (w 0x19b449587a50d0e 0x27343f1880b0302 0xe2419583490682 0x20443e6848f0cb2)))) (q (q (q (w 0x16cc2e58b9b0726 0x205440688010caa 0x1e44148856d097e 0x284c40c853b0b16) (w 0x252c2c088170c8a 0x2b40c188090b1a 0x60e4e388048303 0x262c29642dd8be6)) (q (w 0xcac3c8818b0cda 0x202c21f84bf0cb6 0x280413185eb0f62 0x192a2c9c2dd047e) (w 0x1d2c3748371059a 0x1a4e33681890a5a 0x1a4c40582f70c95 0x1e4431586590656))) (q (q (w 0x172c5cd83930f9a 0x10fc25f85930bde 0x2b44a582dd079e 0x18b432a40ad8302) (w 0x1964155864a85bb 0x60405685938c5a 0x6061f084ec815b 0x13d2349c4650725)) (q (w 0x1d542a849318276 0xf4c1e489188eab 0x1ea438688f89317 0x2c4c40983db0a26) (w 0x207c33185c503ba 0x243cb49c78a72 0x252c0e281c30512 0x183430986250416))))) (q (q (q (q (w 0x17145894a338a72 0xeac1c98a3987e2 0x2b344a54a3b8752 0x252a52cc5390c4a) (w 0x183c36d827d15a2 0x28ee29c8a3b14b2 0x2c4c37083f11729 0xebc51d8225040e)) (q (w 0x12143704a3b8752 0x16c443183fb0726 0xea41d785391476 0x29662c485629477) (w 0x2c4c2e48a331296 0x18941c9886307e2 0x14e451d860d0c46 0x5422e4c3a9075e))) (q (q (w 0x47c18887e30656 0x198c3d28abb0dae 0x13c40485bf1036 0x16c40fd820b00b2) (w 0x1b2c37083fb1626 0x120425184851026 0x2acc29c884904da 0x172440f8a390726)) (q (w 0x82e29c83af0752 0xe5427089c707fd 0x204a242c20b101e 0x161440d848509ea) (w 0x252c10681c30ac6 0x196a242c05d0a72 0xa0406284850446 0x252a242c5a90192)))) (q (q (q (w 0x161432d85f1044e 0x6c41ae820c8b93 0x18a414485c90b2e 0xffc1c884130202) (w 0x1b841d68add0b52 0x14e4105805d090a 0x271e2408ab28b93 0x17241f98a338726)) (q (w 0x14e424286e1075a 0x1222191c32300ba 0xe4c1f983b1000a 0x2b8c24386e0890b) (w 0x2124242838d075a 0x16a402e83230c26 0x1b82191c20b0a72 0x2d2c1fec48707fa))) (q (q (w 0x252c0e18804890b 0x183430982a90b8e 0xe3c1d681ab090a 0xc8c43185ad0416) (w 0x218c51984858a72 0xec22e4c5390646 0x12142e483ff0006 0x82c29c832310c6)) (q (w 0x111c22180388647 0x266c34087930bbe 0x1f3426684b50e4a 0x7d423584a3021e) (w 0x206c2cb860d0cc6 0x123c1d585bf0c4e 0x15b4011802d156a 0x144c4088add0762))))))))) (q (q (q (q (q (q (q (q (w 0x17d440a880d1026 0x82c40783950a72 0xc8c58985b3103e 0x2c4c4e38ab48047) (w 0x8e01185390646 0xc8c2d882091009 0x31427c43ff8a72 0xb62221c4870c26)) (q (w 0x2f408787cd099a 0xa1c309846b0262 0x7140e188070f2e 0x206c4a5866303d2) (w 0x2c4c11285bf0c52 0x40430a85390b62 0x26341ff86e10886 0xeb41e681ab1022))) (q (q (w 0xc8c011838f0792 0x8e1058539103e 0x252c2e38961135d 0x1b6c307827d15a2) (w 0x8c087c5390c42 0x73c496894a8047 0x7b40018209040e 0x8c48c85390ad6)) (q (w 0x1b840e5820c838b 0x183430780c904fe 0x14e42b581b50c52 0x17c20e2c1c50046) (w 0x81440240d781ae 0x15ac0f681c51296 0x71601189190a72 0x8fc22680a10f61)))) (q (q (q (w 0x1a1c3bb85e10bbe 0x144409880f0a26 0x1b841fe8a0707f6 0x18a430688050396) (w 0x252c33183d107ae 0x171c40f881b0b2e 0x7b42b6810f0b7e 0x16c401189190ad6)) (q (w 0x14e40e285ad0b66 0x81e2e3894a821f 0x24642b581ed0502 0x14e40e285ad0046) (w 0x18a4103410f821e 0x7142d6810f0c1e 0x8c48c856b03da 0xfdc21c40238a72))) (q (q (w 0x2bf44918526821f 0x716264865f0a02 0x2bca103c34b0cb9 0x82e0c4866d05a6) (w 0x9f629889370f51 0x1f8213fc3d10b2d 0x1f5a143c4c70992 0x32414642d989a6)) (q (w 0x231a146c2a90c16 0x1f7a16cc28705b2 0x106c03243238992 0x8e011881c80cb) (w 0xeb633582490f65 0x1ec21e6c1711755 0x174a1fec17f0316 0xd4c42743ff8c52))))) (q (q (q (q (w 0x21ec224886e8887 0x11360688112888f 0x290a242c62f0725 0xf3c32d86590832) (w 0x2e6c179844c899b 0xe341c884da8a4f 0x182e11487488b93 0x240a221c3510885)) (q (w 0x189c32a462f87fa 0x1d2628a8ad68cbf 0x21820d3c00d034d 0x146447947b388ba) (w 0xc6e288831a8fc3 0x1e6a402c5131525 0x146c4ba479b8a26 0x240e28a895291e7))) (q (q (w 0x2e4a491c513165d 0xf3c019492d8a32 0x24de28c8b308067 0x99a26fc50f09bd) (w 0x6841c142678a1a 0x254e33489f48707 0x1eb24b0c66d15bd 0x5c40e247ad8a26)) (q (w 0x716331893882e3 0x1ada49cc66916c9 0x199438346b78a22 0x25d63338af48e0f) (w 0x3ea1b6c51b06d9 0x15c207cc0f9000a 0x142c58b40fb8cd2 0x7c628881f08ae3)))) (q (q (q (w 0x254a288c50d1265 0x143449c49338a1a 0x254e2898a7a9273 0x15ea4cdc5171651) (w 0xcc4483457b8cc6 0x6340ca80f8935f 0x19d43468074831b 0x271e29885528d1b)) (q (w 0x7424fac3f709ed 0x842017c02f0aba 0x7462d4805d044a 0x192a29ac7510a69) (w 0x174338455d8c42 0xe541ed86b6940f 0x1b4c17146b78872 0x17410642e38d4e))) (q (q (w 0x15f2369c5ad0b56 0x3439d441f883e 0x15aa2bec0070016 0xf842d2495d92ba) (w 0x35e2e680d69467 0x282033c41b00cd 0x11cc2ff40a18106 0x28e62e6865a8837)) (q (w 0x1c005800d0351 0x290e00681a29477 0x18fa36fc6ab0dbd 0x2341424a5b8ade) (w 0x46408b867a850b 0x297e09d84f6822f 0x193a530c1910ded 0x1802532c3d1079e)))))) (q (q (q (q (q (w 0xe6c4074a678f02 0x29ce13c82c094db 0x29ee17382eb1475 0x2a0e4a4870f0859) (w 0x3400580070e7d 0x3400381a49517 0x2c00388329527 0x194c2f74833801a)) (q (w 0x13342f94a9b8c96 0x98c2c684cd8c9e 0xe4c2e5865a955b 0x13342c58092955f) (w 0x195c2f4864a8127 0x17a608d87f2899b 0x24a559c1631206 0x160456244cd899a))) (q (q (w 0xd4c05f84cc956b 0x2be2049c093155a 0xd041a280bf86a6 0x163454d43418126) (w 0x24e1a082630126 0x2fa131c1290bd1 0x24c17b82f10b9a 0xbdc17880be8683)) (q (w 0x191c3d540bf8126 0xd1412e80930bde 0x1f5a049c341017e 0x1a0a05fc0ed01ba) (w 0x1994495425d8cca 0x47c09487e285e3 0x1f4406f887085ef 0x1c37f40bf817e)))) (q (q (q (w 0x1c0a1a0c00b001a 0x11842f944cd801a 0x146e28d884c8bd3 0xf3237fc0ed0585) (w 0x5dc1b843cd8236 0xa6c0d6417785a6 0x26ea381c54703b2 0x11cc3d0484d8c5a)) (q (w 0x2a6e30a8b208f43 0x20ca556c2d515e5 0x10aa55cc2f305f6 0x1e443434abd8736) (w 0x2ada563c6e3157f 0x72c5704ab789a2 0x2b2e4d183709593 0x245a567c01b0381))) (q (q (w 0x20c08749178c2a 0x1fe03f89e095a3 0x278633b86b30381 0x16822ddc4110b75) (w 0xfdc29b4ad58ed6 0x133c26886cc95af 0x2b6e1fb8ac295b3 0x1e603c83f90871)) (q (w 0x192a56fc1250cdd 0x70c52c4ae18b02 0x27e04f866094b3 0x143e287817f0f3d) (w 0x1704572c3f10b5d 0x1b8c0ab837095d3 0x55e3438a850da2 0x22ec36581291509))))) (q (q (q (q (w 0x212424446cb9022 0x3a43374aeb8c26 0x2bce0fd823c95df 0xc4457ac0690372) (w 0x1b1c36a8165057a 0x20da15ec6e30d36 0x26ca57ec3490696 0x188432c4b078b0a)) (q (w 0x268c30a89f09613 0x1dec32a85ef118e 0x2c2e4d1850e93e3 0x3f2586c8970cd6) (w 0x113c5304b13819a 0xcc43108b0a94c3 0x225c33588850fe2 0x1ba43108aca8cd7))) (q (q (w 0x19b43c886610cb2 0x284c29d4acb912e 0x157431089ad0b02 0x231a585c2cd1346) (w 0x276e30a862113b6 0x188446382d9124d 0x1b4258ac7910c2a 0x258258bcb050612)) (q (w 0xb4c3c883cd120a 0x1a457943cd8662 0x169c2cf88c0920b 0x169e2d9852f07b6) (w 0x45409484f71175 0x1e44336879e92c3 0x2c8644b832b1637 0x2e6c591c5c50a75)))) (q (q (q (w 0x1574326877b0b12 0xb344d18621135a 0x18fa590cafd1642 0x1a1c33b879303c6) (w 0xcbc092866f155a 0x2c5c07480e3065a 0x13fc2754b298cce 0x6b438c86f508fa)) (q (w 0x133c31f81e30d56 0x249c3c989b109a2 0x199c55686870f4a 0xe4c22f82929657) (w 0x10144b787bf1156 0x1bd4020806b00e2 0x1a433b81ad0cde 0x133c31f816303c6))) (q (q (w 0x249c3c9894709a2 0x229c55686870cc2 0x25643338835117a 0x3a45948b2b1176) (w 0x229c3c88b1701c6 0x199c2fa8835117a 0x268c565832d065e 0x18543108627118e)) (q (w 0x204444b88710cb2 0x195258bc8851642 0x25844ed860f0b4e 0x1a6c3b3891302c2) (w 0x169e3c886e30dca 0x5dc1958b150cb1 0xb4c05f866d0b4e 0x221440888710fae))))))) (q (q (q (q (q (q (w 0x241a2d3c897162e 0x276e3c887678cda 0x22143f888970662 0x2c862d3823f162f) (w 0x1e7a594c50101ed 0x225c33687911616 0x105448788aa8f3f 0x15b425f8b9b04ce)) (q (w 0x9242ae864d0f7e 0xaac3cf88c3161a 0x16cc115834d162e 0x225c1988acb0caa) (w 0x27c23cfc8850fe2 0x268c4618371122a 0x1e7c310866b0ca6 0x225c1988acb0cda))) (q (q (w 0x169c59088850fe2 0xf343eb466b9022 0x22142d387f10cd6 0xf36408889710e2) (w 0x19da2d3c4950c3d 0x114337466b8d66 0x240c55d80e301d2 0xeb2359c1291212)) (q (w 0x94c46187bf08aa 0x16cc114883704aa 0x231c32c862d0cb6 0x21c43c8866d155a) (w 0xeb644b832b047e 0x1e4444b823f0ece 0x193420a8b9a8ecf 0x2a1416689a312c2)))) (q (q (q (w 0x231413c889702ae 0x225c32a866d10e2 0x1e0408a8b5e8f3f 0x19b436587a5150a) (w 0x204444b879f0c2a 0x221443888c504f2 0x6e415f46cb8f22 0x1a40fd82d1047a)) (q (w 0x1acc4818abb0cee 0x2144a486a30252 0xb443da46b38cc2 0x11411e83830372) (w 0x38c07481fb00d2 0x4545828abb02c6 0x11ac35988bb09ea 0x1a8c04286010c06))) (q (q (w 0x1e944a486610f02 0x9e441a88bd114e 0x196430a866d118a 0x1b2c195832f065a) (w 0x21c444287910ece 0x1ace1e68811112e 0x1b5c3cfc7910f49 0x204408d87bf8626)) (q (w 0xcc443888c504f2 0x46c1894835912e 0x22144d18156906f 0x55e136889710e2) (w 0x2e6c30685891645 0xbec53580c90aba 0x19641a48afd0512 0x1b2c0ab86210ef6))))) (q (q (q (q (w 0x55e35988110f22 0x58c4ad8af5061d 0x1b8c34d86c70daa 0x231c4d1837113d6) (w 0xc3e08d889710e2 0x1dec32c822b148d 0x1fc441a830f0c42 0x1d9c136881102ae)) (q (w 0x225c33688850d66 0x19740c7806482af 0x6d4154814d02a2 0xa2c00480c50176) (w 0x8b4032428b851e 0x2ec0a68151031e 0xa343bf8009018a 0xa2c32c865b0c12))) (q (q (w 0x55c19583310fe2 0x19644b88850d66 0x9b413c83cd1189 0xdba05dc871110a) (w 0x204405f823f1322 0x55e43887d705a6 0x1df416982bd02ed 0x19b43eb8871017e)) (q (w 0xeb40abc81102ae 0x199c58a4177912e 0xb4c32c8621118e 0x55c19588710fae) (w 0x221405d8065112e 0x22fc0e5823c8517 0x25bc298806903f6 0x4dc460815f062e)))) (q (q (q (w 0x13cc1fc83f7022a 0x242445d898d09ea 0x19b4368415f9022 0x1804301846b02be) (w 0x1b5c3c086590c2a 0x29cc36786c90d46 0x1fc40bb828b118a 0xb4c0ab832b0662)) (q (w 0x221403287d7017e 0x2ec408889710e2 0x19644b881102fe 0x284a05dc7910cc1) (w 0x2b1c1b841578c2a 0x5de336889682bf 0x1961a9836100c9 0x154c2ab83bd0afd))) (q (q (w 0xa2e0908ade8397 0x38c577428d8cee 0xaf6379847a851f 0x1812187c62b0715) (w 0x14cc1b7c6010b4e 0x19dc33e86af0f1e 0xef629c86da875b 0x1802032c06510b1)) (q (w 0x1d3c0d685330c32 0x15fe0648288879b 0x17c22d3c6270cb1 0x2fc40846098b7e) (w 0x16c402c84f68cc3 0x88411485ae8d5f 0x17cc2e78b968d67 0x118c34945cf8be2)))))) (q (q (q (q (q (w 0x195a2e7c5cf0d27 0x1812364c2ad0556 0x76c59e46cb8a62 0x1941ae88588db7) (w 0x1e4419589068e9f 0x119451747678cda 0x1f5e3c889068efb 0x16f23f8cb790b79)) (q (w 0x11942f9440b8816 0xf6c21b48358b06 0x1e943b485a4886f 0xcc58748718a62) (w 0x231e16a87e88067 0x17a2483c06f126d 0x1a6409749618b0a 0x163443d412f8cea))) (q (q (w 0xe0425e46998652 0x9141ba496f86fa 0x1d324c8c2d1131b 0xcda4d1c0ed1546) (w 0x1b7e14a83378dbe 0x4ba4f5c2cf0ced 0x193a097c07100e6 0x28822c8c3930b22)) (q (w 0x2a3a4f8c22b044e 0x28be1cb84c5088a 0x291e43b858110f5 0x14a422a84c711d9) (w 0x16242b44aa38a56 0x2b2e03789d2958f 0x11842c682650be5 0x27f40b687d095bf)))) (q (q (q (w 0x27f451f87d482db 0x2fc07087cc93fb 0x2a4e0058a92947f 0x2bbe31682f30c99) (w 0x2b9257ac6210201 0x14045374ae58b8a 0x12bc27548419082 0x79c5624a6f8e62)) (q (w 0x2b161ca81f083cf 0x29dc4a48a6f1609 0xc0427284b894df 0x13964a48a77160a) (w 0x2bf63e582d50f6d 0x2c1a585c56d16d5 0x19bc3b64b0d84ca 0x141428186f6961f))) (q (q (w 0x29be0948a6e962b 0x2c5e2a385430c79 0x21ca590c5810c9d 0x158a591c8bb01da) (w 0x101c2764b2b8a7e 0x13fc3d286831362 0x2cb6030814e8f4b 0x69a09ac0cd0269)) (q (w 0x4a443442a98552 0x2cb61a58b2c965f 0x17ca598c0d30295 0xd2c4dc4b338b0a) (w 0x3440864b3f8b8e 0xdf41bf851a9687 0x25861328960968b 0x163e132858f0bd1))))) (q (q (q (q (w 0x1eba542c2791509 0x13aa3d7c1870316 0x19322b3c4ed0ace 0x190a5a5c2f30c4a) (w 0x2d4633682d5098e 0x196a2abc39b0aad 0x11433c4b538b7e 0x231e46387fe96b7)) (q (w 0x2d7643782d51171 0x2d7e19482d50af9 0x2d8e17d85890c95 0x2d961a583491055) (w 0x18125b5c1870fdd 0x26ba5b6c27908e6 0x8ba4d7c66d030e 0x4b433c422f80c2))) (q (q (w 0x2d565aa85ee96e3 0x2dc25b9c2ff0221 0x1aec49e4b718256 0xbec51d46bb872a) (w 0xb964d482e496eb 0x1bb227cc46b09f1 0x5d43f649a988de 0x2de628087ec96ef)) (q (w 0xc7a5bec4bf1589 0x14044024b7f8b96 0x49c1f384ee900b 0x7cc1108a9287cf) (w 0x223440287ea83e7 0x20161a28a388443 0x222c4478a5b1125 0x2bae0d38aea94b7)))) (q (q (q (w 0x1f52420c1751081 0x1f325c2c17f02f2 0x13925c3c17f0312 0x253a272c4c901be) (w 0x28ec5754b898692 0x96c1bd4aeb801a 0xfdc3cb41938326 0x2e3e0d389ac8f2f)) (q (w 0x1b4a5c8c49b0071 0x265c48446d38b7e 0x11244954b938636 0x64e1a18192972b) (w 0xd0e00580071485 0x29324f3c68713cd 0x15bc4f34a43868a 0x26764ce8886949b))) (q (q (w 0x1e4c22784511721 0x1a1c1788a77038a 0x4744434b918ade 0x2e760d285b0972f) (w 0x2e7e3e984c91109 0x1c0a033c22d00cd 0xad451f422d8336 0x28fe19f8b648e07)) (q (w 0x109a28bc5171579 0x142459444278a26 0xf9e28a83e6957b 0x27fa286c50d156d) (w 0x150c20f45158cc6 0x16760ce859c883f 0x16ea494c5191251 0x146455845bb8a8a)))))))) (q (q (q (q (q (q (q (w 0x142628488408a33 0x24723f8c5450fe1 0x19a40f548418cca 0x143e336850e83d7) (w 0x2a8a137c19f04dd 0x144c541450b8a16 0xe658b8038923b 0x602286c6650a19)) (q (w 0x199c55641818a26 0x173e12f85ce93ff 0x159a541c34b1471 0x112c28b45138a26) (w 0x27661c789d88acf 0x2a8e32c87950909 0x145a536ca6d102d 0x25bc4534aad8e1a))) (q (q (w 0x340d1895c92df 0x232a0d1c0070016 0x2212558c7f7023e 0x7c3664885898e) (w 0x8cc21c4ab78aa6 0x131c46142338b5e 0x22144494b2991da 0x2e8628088d296cb)) (q (w 0x145a5d1c17d13e5 0x2e1c4054ba58892 0x6243e94ba9970a 0x63c0844bab9102) (w 0xd240064baf819a 0x33401b8b2d029a 0x2ece263874e9763 0x2cb25bbcb771015)))) (q (q (q (w 0x2de444c4bb5831e 0x2ee61ae803096f3 0x2ef60c3817f0fc5 0x5fc4074b7796ee) (w 0x5fc40b4bc1912a 0x27dc0844bc3913a 0x5fc3704109821a 0x545ad46e1905e)) (q (w 0xa9c0a8482f835a 0xa9e197867c82a3 0x219a4fbc07314f9 0x6843024b5b86ba) (w 0x17402a419f833e 0x17623986ca80ab 0x28e2365c2df1319 0x1b4c4c6ca0b0446))) (q (q (w 0x6a40d28a0a8da7 0x29261708a48834b 0x28423a3c5c30e8d 0x2252343c6870dc6) (w 0xd84018497d92fa 0x16c02986709423 0x3140638612978b 0x2f1e0bf894e8c27)) (q (w 0x1eea5e4c49f0725 0x6163d787ed030a 0x1e23d7c4771351 0x1054544407988c2) (w 0x1c0c33049a98722 0x9e01385688cc3 0x2f2e1c884811501 0x183a5e6c0030805))))) (q (q (q (q (w 0xbf63268a6b05fa 0x227a4fec9fd10d5 0x5fc44c4bcf82fe 0x22540c587bc97a3) (w 0x2f4e5e888128f7b 0x6025e7cbcf1031 0xd4c0184bd58e5a 0x2c762c68b1c97af)) (q (w 0x233a5ecc037014d 0x28425edc8ad0892 0x26540b04a118f22 0x96441a49958f22) (w 0x203c224881a906b 0x2f7e16d867697bb 0x228203bc0770dc1 0x2f5a5f0c6690cda))) (q (q (w 0x257c2264bd78f22 0xbdc189444d8512 0x2dae5b5889497c7 0x58a4a6c94d1141) (w 0x20aa5eac79117aa 0x2b1a5f2c25f04ca 0xd6442b4ac78386 0x2fa61ac884e97cf)) (q (w 0x2fae3c883590061 0x201a5f6c17f103d 0x1e4453c4bef82fe 0x2e3e51d8b8e94f3) (w 0x2ee25f8c58d0bd9 0x6e411e4bb98f22 0x594161823f00d2 0x1ba44a3808506ea)))) (q (q (q (w 0x1e440b042c38f22 0x5963c8816482c3 0x14b225ac7910969 0x1e44294452d8f22) (w 0x58e3c881628a53 0x13b20b3c79102cd 0x1e4427544ed8f22 0x13a63c884e889d7)) (q (w 0x1492295c7910a55 0x1e4425d45258f22 0x12f63c884bc8977 0x13ba25cc7910971) (w 0x1e4425b44ef8f22 0x255e3c88956896f 0x10aa214c7910851 0x1e44216442b8f22))) (q (q (w 0x274e3c889d2885b 0x27ca53bc79114ed 0x1e4454c49f38f22 0x1b463c886d09533) (w 0x261a493c791124d 0x1e444a449878f22 0x1ea63c887a89293 0x2aea5a6c7911699)) (q (w 0x1e445764abb8f22 0x2c163c88b0495db 0x2e0a1e2c7910789 0x1e440184b838f22) (w 0xa0e3c882828063 0x3da495c7911255 0x1e4413e40f78f22 0x17463c885d084fb)))))) (q (q (q (q (q (w 0x2102383c7910e0d 0x1e4410548418f22 0x1a0e3c886828417 0x2aca0e2c7910389) (w 0x1e440f54ab38f22 0x27fe3c889fe83d7 0x972178c79105e1 0x1e44438425d8f22)) (q (w 0x29be3c88a6e90e3 0x27a3d2c7910f49 0x1e44565409f8f22 0x26be3c889ae9597) (w 0x25a272c79109c9 0x1e4454240978f22 0x2e463c88b90950b 0x279a526c7911499))) (q (q (w 0x1e444b749e78f22 0x2e563c88b9492df 0x26620dbc791036d 0x1e4456049998f22) (w 0x2e8e3c88ba29583 0x228a343c7910d0d 0x37c4cc47918cda 0x2fd618084ba97e7)) (q (w 0x198605f8661100d 0x2bea163c2c712bd 0x10b24b5c62112d6 0x17c23aac39b0eaa) (w 0x12f22e1c5c30d66 0x24a443b46b3932e 0x59245fc8bf102e 0x8f4018492980de)))) (q (q (q (w 0x2fde02f814a95f7 0x178a5fcc62b0181 0x1d043bb852b0822 0x162c5dd4bfb889e) (w 0x14aa5ddc64f0c9a 0x7aa5fec44109fe 0x46c0b141eb8ada 0x300612c87c897ff)) (q (w 0x300e34d87410a59 0x301624980b50dd9 0x8a618f82291519 0x58220fc1e5083d) (w 0x2ae06d81030156 0x5fc40e836110c9 0x25244b8852481b7 0x228a603c665098e))) (q (q (w 0x36c604c86506a6 0x302e4a380ba81b7 0x135c06a4c0d82ce 0x592159c2b30c62) (w 0xf5401f44d7928e 0x12f4260847e807f 0x33c1c943d58976 0x16242b1874303d2)) (q (w 0x16fc1f6831e819f 0xf3c1e48a6887db 0x303e18d88988b13 0x13ba352c6a50879) (w 0x29e25a4c6051692 0x1acc0b34a7988e6 0x11942318b3c9823 0x9e408d89a288cb))))) (q (q (q (q (w 0x305613c89a29827 0x207a60bc47309dd 0x1cb42774c19815a 0x2c3e58785bc8e5b) (w 0x253a050c2590141 0x9440184c1b8cda 0x16344268c1b183b 0x306a60fc64f0c9a)) (q (w 0x162c2e68649109a 0x1b2460d47b38f66 0x7bc3d983930b96 0x191c48689bb183e) (w 0x1ecc1c985cb0bda 0x26ec60f838b03de 0x17c42c58a908c8f 0x26ec1c586470be6))) (q (q (w 0x173432a464797c2 0x29ac1558c1b0f67 0x2f844dd862b0c9a 0x26ec31586590c8e) (w 0x22450346478c8e 0x83e10782110006 0x2a4a486c66d1139 0x227a503c2fb05e6)) (q (w 0x30544354c1f8cda 0x2c4260ac66d1146 0x2a342f985cb0b16 0x306a588c6090be2) (w 0x3052610ca2b0556 0x21343244c158252 0x3096336886a9847 0x196c5128a2b1835)))) (q (q (q (w 0x30a62f6858d184f 0x1d32615c279111d 0xbcc3284c2d9302 0x8e40184c2f909a) (w 0xe3c5f0893f13ae 0x3082618c6470792 0x2bea619c9bb028a 0x306c2f5843103d2)) (q (w 0xc741558c33041e 0x196452985cd0c96 0x129424f832509ea 0x30c41f783930c8e) (w 0x58c4bb431d87ee 0x10ec034816b0c5e 0x454529831d0bce 0xe4c323849f09ea))) (q (q (w 0x1e420b5cc3107de 0x1da42cf85310712 0x14ec486816b0d3a 0xfdc1ed8325183e) (w 0x294c2d9849f094a 0x191c61883ef0726 0x2fcc4bc416b9376 0x5dc508862f12ee)) (q (w 0x5ac1ca89bb1736 0xe4c24f84f5022a 0xfbc6188647097e 0x2d64245416b97c2) (w 0x191c2798537093e 0x26ec5f0816b1862 0x2c2411b8b2a82d7 0x12945708c3313c6))))))) (q (q (q (w 0xc7c11485cb0726 0x10e4588858107da 0x30c44dd816b0e4e 0xa9457542378c8e) (w 0x7a4584861113e2 0x16042b085690a7e 0x84457d41e995c2 0xc642af82c70012)) (q (w 0x184430689f10bd6 0xc765708b090ef6 0x260c3da866d0391 0x152431985d50676) (w 0x27c432e41c9859a 0x2140e48c1b0b9a 0x158c0f881b90e52 0xc7429f8791019e))) (w 0x2b840f483950866 0x26140bb84bf0b02 0x129422c855502d6 0x33e323838b093e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(17,1058472916629209118),(19,1044962120431689863),(23,128106460790951),(24,174),(25,4888640139939716515792737502068939),(28,62476312249936261170533370821792563266),(29,136903694680245),(31,977373488317800582),(42,114363102224523),(43,8486439136441965019275),(46,111829881547431942942285874),(50,12483739734),(51,130302598029450),(59,475421871420022898149662179361),(60,1085487920612253835),(61,8634062634125302005960),(63,1040445877024596103),(66,3547447),(67,16711647413),(69,1342130966025822218),(71,936862535235526815),(72,1085496717511106767),(73,16712081601),(74,136905506963666),(75,16926990841650492131713038),(78,53199119357155448965939336),(79,576493741612023834),(80,72845455409657410814574728),(85,708186330525489717430808944659),(86,1121528809910419486),(87,1121523315305160857),(91,916177787583101432530488442964),(92,846764701413171340),(93,3539072),(95,100065758928919),(96,1121530463808970968),(103,616566985868088286495812747393),(107,1085464278830661662),(109,16241279009),(122,1121528812930728141),(123,12765561280206010277917),(124,100066162573463),(125,1657386792527913033),(128,1099011914909565140),(132,455612715245090992391564951686),(135,1058466322915647630),(139,123615100178952994481725446),(151,14955417426364607916704153666395979791),(152,116009685147786),(154,842261101785850003),(162,1121528812326559913),(168,6936791021664173506700),(171,16175161461),(175,576496490458316832),(176,1288047087694594070),(177,1288047087694594062),(178,1288047087694561294),(179,1288046537603203086),(180,6973711533054328791094),(181,986402130733695105),(182,1116992773347090489),(184,38991215381850356149624857),(187,12885958742),(192,12765628834750780792858),(193,1085466478122352670),(194,105563586428961),(198,869294794446397585),(200,123616834470152191827386402),(201,869295894763380881),(207,203417369329699),(209,8523413688831377244328),(210,1085496712611577990),(211,98968060395688),(212,124804368777350),(213,127008761258150),(214,14905419600110310195234),(215,99515601338502),(219,38690090848689112069111840),(223,1324087979945549830),(224,1324114368224616454),(226,544999334170386520),(229,891425031574052344718489354278),(231,8523413684433464967302),(232,130305752514731),(233,114363101438023),(234,16376078517),(237,1085496717980950733),(238,129207784661197),(243,70126220951324129169359015),(244,616567892931500482128453976262),(245,8596691693488277028881),(248,12618090910408166268998),(249,128105185681579),(256,1751932143837470730),(257,1094503917571096746),(259,134156257697949),(261,35737819283481),(262,837765199746654346),(263,8634112168222302503083),(264,1053944578930204810),(272,856725236208822013031818412063),(276,1121528813870252205),(278,1819518574713471015),(279,71333560125763489681875089),(281,71335294263840300300902575),(283,72845455409672257375699073),(294,277328793864097631546246447120),(302,66526628151328),(305,981870484633411611),(307,4169450606598625550368),(309,8855301946026721869968),(311,2028404386284037923462673126735878),(315,136905573728361),(318,4722884455657577693222),(319,1117024664621293736),(321,846849518089030855946956030024),(322,1040445326933483655),(323,136349643120727),(324,837769598330101906),(325,117570471193471488694116358),(326,16616688732437931716369072554770653190),(327,117570471175457090184601610),(329,936862535436583047),(336,126034796609696959604080660),(339,1012665177679282912195445588002),(340,134702188298408),(345,74055635652925393235779730),(349,128457260727661745998151750),(350,14942268070955837972498),(353,71948015114477512044828670906033496086),(355,102266997989522),(356,123615100291544634567647238),(357,100067437764751),(364,16644243545),(366,16712040629),(369,2028399433919380983149711151349784),(370,2434136759790973803798492227059736),(372,122407096840658888262115334),(374,1058459725644046478),(376,66526359715872),(379,711654509138894875),(382,616567893005251421378190950552),(384,3514711),(385,3449203),(391,1121531013564604623),(397,12618090910408166268950),(398,41377170878460503059157706362030973070),(399,1121528814205984976),(400,1639371844329545772),(401,1089954680358510679),(403,132504909906065),(404,819754099772031030),(411,247606446115881701997610811420),(413,16711639221),(416,1035926881885814886),(417,98967590600871),(427,16711876789),(431,1044962120431968431),(438,31243321878943707634555287773012210295862385197087),(439,112443752355270242096021554),(443,1085497266528444559),(444,851282596369686674),(449,29922832695026112912244742),(452,133605831155925),(453,132505379938511),(464,12215115830),(465,12027664488512367419398),(466,12027736546106405347334),(467,12027736550504451858438),(469,1094503917571219669),(470,503637843795665278203456558679590902759458),(473,130306356682952),(474,126458401448070),(478,1121529913650503862),(482,1504253408134668358),(486,549957784193497929607120731413282958934050),(490,846853145309220564801958363154),(492,932356186829086859),(494,2028466291749516073564784185065478),(499,12765628834200420605963),(500,12175256455500821782538),(501,12175328513094859710474),(506,132506990485703),(510,86871082803233),(511,16308936861),(512,8929278094398979686604),(517,1639371844329496620),(525,13651113095330339184727),(527,297137347494716231541116469282),(531,12322906976431257542726),(532,1504246261309063182),(533,1504246261309030414),(534,1504245711217672206),(535,119861331779730),(539,936862535235256395),(545,1581110),(547,1080977172481056822),(550,4381461043096104420541146531512456),(562,1121528814205804689),(573,12470404365078758055954),(574,12470512451469814947858),(575,12470512453668838203410),(578,134703866249397),(590,134156593750204),(602,1540279456911474758),(603,12617969311018801217558),(604,1540279456911474710),(605,1540279456911376406),(606,1540278906820018198),(614,1089970077414260850),(619,1950076232918024206),(620,136355079987412),(622,16644776088),(623,28723126303),(626,4722776358266639474713),(628,1558296054712647754),(629,1558296054712647706),(630,1558296054712582170),(631,1558295504352788506),(632,1544783056068943903),(636,120410080493651),(637,262466865186225991416331493382),(644,38688983931454148384645149),(645,871584749912737487254077046801),(646,1585333594590093344),(647,35738154893343),(648,1504264403250921486),(649,57491443542417847953778846112267059206),(650,13577348635934797389872),(651,12322888959833724805134),(652,26599578080272879938953242),(653,23879015370781403396653070),(656,124807925784691),(657,1058472370229600461),(658,1585337443753328720),(659,75263159357832243644145800),(660,1585337443753328672),(661,1585337443753263136),(662,1585337443484827680),(665,194620672491619),(666,224308023345251),(667,14698496147),(669,15705358563),(670,16242229475),(671,16242262243),(682,132506923507916),(683,13208332681419566997542),(686,136905507012792),(691,12322888959833657188366),(696,1540278906819895321),(699,1085494518957547718),(701,500915750973232424705161973518060919259202),(702,1116991675178483832),(703,950361788171845811),(708,1058466323519627465),(711,1085481323140030609),(712,9187451442788792991913),(713,16712007861),(714,9150670557827942711496),(718,30225285546889652440727562),(723,16309199036),(733,32947139713123221101887532),(734,1639371844329504812),(737,1085496716772851885),(740,14564303000),(743,1121528812594897041),(744,576524531696156754),(745,16376045725),(747,106115086336030),(756,1085495067438088337),(771,100059853537310),(772,132506923434160),(773,130307833077937),(777,133605830647955),(782,1630361895557636173),(783,1675405039931916340),(791,105563720646689),(803,118761148907649),(815,16309387477),(816,100066162573335),(821,10884029392041627942946),(823,14351864145614343323654),(824,1035941727305842822),(825,14499438098204019736582),(826,14647012050793696149510),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,3449143),(832,3481969),(833,70374918848544),(834,3547451),(835,4722911466807431200800),(836,1044962122311000233),(838,193138594659002634868287946758),(839,13208413748962376736809),(840,3186967),(841,132505379938449),(842,3514649),(843,3547417),(844,75264229273503114548084790),(845,3383583),(849,3514655),(850,8634058125027579117706),(851,14499591230488700059682),(852,262473513392650549699564290058),(853,14794739135668052885538),(854,14499591248083033849922),(855,1058470171944501387),(856,136905506881720),(857,1292580927314640918),(859,4219253764885110406635521900691482),(861,111229698818183583326920775),(862,1450157),(864,1121528264047395029),(866,3187015),(867,3383607),(868,15839207605),(869,96718788480624495413166097),(870,247614002861602096447494873094),(872,576491542320398358),(873,1085496717980680366),(874,3383611),(875,3416379),(877,75264524664632913973436616),(879,247606446115877198397983440924),(880,7084261373319203307553),(884,3547457),(885,3219787),(886,2028448957264014187361744988487686),(887,14647165200672710262850),(888,3285353),(889,3318099),(890,14942313105852063088706),(891,15052993570294320398402),(892,3318109),(895,11437373169657520111647),(896,113812742193227),(897,711652309847171095),(899,4464634540574997348384),(902,3481935),(903,3514703),(907,3187027),(909,1080944184179867760),(911,1085497266528559277),(912,1040448076048335047),(913,3449175),(915,1035942277397692616),(917,8523382166934332694682),(918,1292583126337929242),(920,3514715),(923,247616118703174372530829410332),(925,1116972981198831736),(927,1053922586415644778),(929,1121523315976560841),(931,9150670557278186627245),(932,12765561280205473407007),(934,10551929453568162258970),(935,1523798),(937,9150666051479267770566),(938,31435871780660140250316814),(939,941365585442832528),(940,2941275),(944,4722762843069643702289),(947,103908211294240),(948,3416427),(949,3481963),(951,132506990485680),(954,4722762847470307696671),(956,9187564043226314383566),(957,16712098028),(958,1085497268072161425),(959,8966135548799832473746),(960,3416435),(961,1116998273120780461),(968,133053792919666),(970,136355684163789),(971,71032730817082911062605962),(972,1040450824424702118),(973,100949254004974105169363023),(974,96718788228419618752167965),(975,3408000),(976,111829918476942290041921591),(977,1878064824006098994),(978,576510785250131994),(979,16644776141),(980,3473536),(981,134156593365165),(982,38689869442725882091987023),(983,19109680895795185690677187267669344262),(985,16376537261),(986,11437499272096421175334),(990,927847086018904097),(991,576493741612089370),(1003,576496490458251296),(1008,12617969311018801094687),(1011,1482931),(1016,33853944681719847509622818),(1025,15200693613226860347424),(1026,16174817453),(1040,1878064273109434418),(1041,1094495119666118810),(1043,819735405792378934),(1045,837768498281513018),(1047,16616688715104353277841031299877453839),(1049,927840490828922958),(1050,1085494517279613073),(1051,11584825526706189361181),(1054,2028466291749552967052931537059858),(1056,4464634531778367258656),(1058,9150670554527931408584),(1060,133605831123122),(1062,134703060787329),(1064,1121528813870399654),(1069,8634058074443668545626),(1070,128108541304966),(1071,13651113095330943262770),(1072,1121528814205796553),(1073,129207784546474),(1080,4722884455657577725994),(1090,102262702284858),(1119,569507430025697917324937658382),(1123,9150404801458388541468),(1144,1639370194860736556),(1145,10551893412126692425745),(1146,133605830860978),(1147,1504246261309063238),(1148,1504264403250921542),(1149,196819561537571),(1150,119311240405195),(1151,113813011112078),(1152,132506923376816),(1153,10551947470165694996494),(1154,792729752825061391),(1155,86441406191729420733243409),(1156,10551947470165694996502),(1157,708176663915671796788658446358),(1158,126456723152998),(1159,932357836364963985),(1160,86441553801713007995387935),(1161,3449209),(1162,3088705),(1163,11843913147607103111224),(1164,1094503917638443206),(1165,8855274911783164182555),(1166,4722776353871411855374),(1167,1585315452715278367),(1168,1085496717980590253),(1169,103367400792108542938767439),(1170,8634058125577939419334),(1171,576527280542253112),(1172,10551893412126692392977),(1173,70374650413088),(1174,12618090908207934595091),(1175,1080950781651853342),(1176,120410617634973),(1177,1585329197416046624),(1178,3481959),(1179,10551929453568162258958),(1180,62128581705807),(1181,129207314825423),(1182,1657386792527921231),(1183,977397681265098894),(1184,13355924648406880313355),(1185,289712427268365160154757873716),(1186,116562259992721),(1187,3547423),(1188,3506304),(1189,810742502202261534),(1190,8855301932278463569979),(1191,864790096045736000),(1192,932355637073027214),(1193,4722848418613416312911),(1194,911162559004888571988586995760),(1195,124523824041323385426673696),(1196,133605360902291),(1197,11437526296992653131814),(1198,1040455772562309254),(1199,837771247731761298),(1200,1085494517682217105),(1201,2629947),(1202,132506923630800),(1203,136905506832562),(1204,132506923581642),(1205,1121529914053034196),(1206,1094503917571063974),(1207,22951780374),(1208,3514721),(1209,2892097),(1210,596758433233301074223644999712),(1211,105563720523806),(1212,105563317870616),(1213,105563586306076),(1214,1035941176878358592),(1215,2842939),(1216,2580767),(1217,105565599572026),(1218,119859653386330),(1219,3440768),(1220,120410416455834),(1221,1094503917571219657),(1222,132506923581613),(1223,1094503917638443174),(1224,96718788228417418722279441),(1225,1999021),(1226,16926990787607296603275286),(1227,2810143),(1228,26599578080260235488083990),(1229,284758853980834210783664201807),(1230,981886983817895994),(1231,2547999),(1232,93696068076206599713513494),(1233,26296202859679909463449626),(1234,136351656386614),(1235,2892119),(1236,133056813555917),(1237,14315123807345938333762),(1238,136905506963634),(1239,35738087718941),(1240,3416411),(1241,132506923630768),(1242,136905507012824),(1243,112443752355270242096283730),(1244,136905507045564),(1245,16644571265),(1246,7600878270131204579382),(1247,1085494517078286505),(1248,8486321992267675230262),(1249,455616342022563348727372857480),(1250,13208413754460270542886),(1251,13208386729564038815782),(1252,129207314391179),(1253,8633787858466026315806),(1254,8929278060856559296542),(1255,132505111175335),(1256,9150670557827942449320),(1257,576478346570022926),(1258,16644964481),(1259,132505715417264),(1260,117112015798416),(1261,35738154827808),(1262,15772237997),(1263,59822521210098784730603259450071048264),(1264,252569993078367505851036745734),(1265,7084382987553988771984),(1266,3039543),(1267,576527279736946744),(1268,113812742193233),(1269,960671696029278924051612762146),(1270,1933373),(1271,2028404384168011861222355525255174),(1272,1121528813870096557),(1273,1585329197147226129),(1274,129207314800794),(1275,16617195854583186365523331486006263823),(1276,9150639008432972570679),(1277,936862532081139847),(1278,9150449851754151936057),(1279,544971292731113504),(1280,8892141388778314014750),(1281,1058466322848465038),(1282,8892393606303452627088),(1283,1121498023584948377),(1284,96718788480624496352821280),(1285,132506923581610),(1286,1933429),(1287,1998909),(1288,159),(1289,16376537323),(1290,113813010128967),(1291,7084261359569871495198),(1292,111830102944390724457275474),(1293,1117027414004408500),(1294,12064621012759039246370),(1295,16175161525),(1296,1121528814205984944),(1297,1540213),(1298,1933493),(1299,11585073225236054728730),(1300,134706416476306),(1301,132505111339181),(1302,1540205),(1303,4722758339472834953238),(1304,1630433364417462346),(1305,13355924648408021327914),(1306,132506722107441),(1307,16711852220),(1308,16174776493),(1309,124806650757288),(1310,13208413754460270772294),(1311,103915124400186),(1312,3449191),(1313,134156190752941),(1314,119311240364231),(1315,9187527987483609186358),(1316,113643749955257344492838937),(1317,8634112159971199967296),(1318,4722911480553876947000),(1319,136903694032953),(1320,1914089222441615402),(1321,15839469781),(1322,120411087610058),(1323,7302553858654636807934968194465862),(1324,1121523315976298665),(1325,7626800101776549144912080545464376),(1326,119310837670022),(1327,120410080764061),(1328,18777373889420711876228171802628988962),(1329,136355617005785),(1330,136903225057464),(1331,1878064824006230066),(1332,1058466322915647686),(1333,136905573990569),(1334,8486430102296889712670),(1335,38689020838453094954303519),(1336,10551929440923711389721),(1337,11437499272096421175318),(1338,2028466291749516060052333485178886),(1339,70374918914080),(1340,4722884447410435317786),(1341,1121521114201645228),(1342,2028466290842674116885172300431366),(1343,1099011915513651410),(1344,1053962723422486732),(1345,16174653597),(1346,4722884429816101527578),(1347,7505387856700126030729720984199195),(1348,133055605539018),(1349,1053941280395296874),(1350,1121528813870252208),(1351,38688873246482259215908886),(1352,132507057684680),(1353,98967590625448),(1354,38688873214930670927953942),(1355,9187573055923462799573),(1356,10551803340134145040406),(1357,136901546647641),(1358,16617114724944771795730637837180223498),(1359,15772000413),(1360,129207784562893),(1361,9150675064174335721653),(1362,1085497817022742734),(1363,13577380161132188786736),(1364,11437373169657520209951),(1365,16376537293),(1366,15680196381248863199246),(1367,132505379864764),(1368,8486484144393913065499),(1369,86446239585456102966550542),(1370,75264524642109965081100456),(1371,487301631484064890391735115939970007236679),(1372,9187406391946964574286),(1373,576493191252230170),(1374,1558295504352665629),(1375,3383424),(1376,4722776342873476685846),(1377,114363102478471),(1378,12618469225971206258775),(1379,1121523314097250473),(1380,1040455772629491847),(1381,4722722284834474082321),(1382,1121523315976634537),(1383,1324114368224616471),(1384,8670956117324985655441),(1385,9187577559523492823249),(1386,1914089222441812010),(1387,129207314800787),(1388,299611715936460189829264105478),(1389,1058466322915647623),(1390,1044962122311254216),(1391,1121528812259319953),(1392,1121530463808970936),(1393,8707921672962785788108),(1394,129206509478058),(1395,12322934004626561294410),(1396,1085496716705767594),(1397,1094494568299462824),(1398,846853145309220565352855535686),(1399,136903694655641),(1400,123616539322239865447612450),(1401,792729752825872427),(1402,1121529913046417620),(1403,12507189738243388162054),(1404,98967724851368),(1405,96768433111182),(1406,9150404794861318774800),(1407,1878060425422848074),(1408,14698102867),(1409,14697521179),(1410,576478346570055702),(1411,1085496718316142761),(1412,16712097980),(1413,132502963167313),(1414,1085496718316085393),(1415,2271899769509577041454780643360774),(1417,55011954670742183938793606),(1418,15052993575241854238749),(1419,1693423836756484184),(1420,136904768413877),(1421,35738154893344),(1422,1121528812863414441),(1423,136905641001160),(1424,1121528813870317752),(1425,981884780364947479),(1426,8892389113699881304268),(1427,2271889873848535090615370251567138),(1428,136355548889177),(1430,779210707002671249),(1431,6863008500583537827867),(1432,7859033637662647066764),(1433,1085494517749383337),(1434,2068998919981883390543564107759622),(1435,134156526633164),(1436,1121528264315805900),(1437,14698496027),(1438,136905037021384),(1439,1121529913650028701),(1440,14697521227),(1441,65288783476248604570755222),(1442,2914887322415409610766),(1443,136355684122836),(1444,34760233285631686878838810),(1445,1121529912375025817),(1446,8296332496021207130562548075782162),(1447,901329760518984575619112189995),(1448,13872496536164938293303),(1449,16175161532),(1450,109416679050727388246532170),(1451,1085497268139172013),(1452,9187573055922657452232),(1453,16644497528),(1454,9150512902143969075257),(1455,74960116241692341310070841),(1456,1121528814138753193),(1457,1121530463137374361),(1458,136351924822074),(1459,7627077366491404415415201427030088),(1460,14698102859),(1461,927847086824210465),(1462,111829881506892948957519927),(1463,75263602025646816876478609),(1464,122407096840672632358789126),(1465,41210449345230768672792641907717226632),(1466,9187500967539676381337),(1467,105563720744993),(1468,981890282352779328),(1469,136355684122841),(1470,12618550336945597931607),(1471,1121528813870252237),(1472,1035947225267167434),(1473,454634856505781752285016908601761049657410),(1474,105563317084191),(1475,86871619674145),(1476,7084400999203316408384),(1477,1103511116020621519),(1478,136905572950073),(1479,1121529909959033000),(1480,2596448045215476163395106697134112),(1481,284753715345052498618726211606),(1482,576522880616620064),(1483,8043618117555973234715),(1484,1044962122311344334),(1485,136903761952921),(1486,8670987639219748421766),(1487,102264782659642),(1488,1117012562409136157),(1489,1585329197147217937),(1490,12322934004626561294350),(1491,1058466323519676623),(1492,105563720712225),(1493,864793393237540897),(1494,130306826453197),(1495,55616380669045303061651592),(1496,48362825755862776908226697),(1497,12483240025),(1498,779209057533894801),(1499,133055605498061),(1500,183),(1501,9187564034978970435768),(1502,86871888109601),(1503,1121528264315732168),(1504,927847086958428193),(1505,1035933478015516705),(1506,1035941724151701638),(1507,7084360466806669058079),(1508,119311173255368),(1509,1094503367010066638),(1510,1053962173263995015),(1511,1053947876525031457),(1512,981890277923102751),(1513,981890282486972449),(1514,264946977058585738679398121486),(1515,193),(1516,62870636635070971071570060),(1517,1080983771161509969),(1518,1080977170870444062),(1519,960678044181140015910979174434),(1520,16107700353),(1521,94906506713487256108621874),(1522,8892168412026620747834),(1523,13825957966),(1524,12550848566),(1525,187),(1526,1116979577060073505),(1527,819741997962543137),(1528,1121528814205796521),(1530,1932092624492609558),(1531,5903665253400882323595),(1532,1121528813870317781),(1533,15200693639616548700192),(1534,12987084338676909056032),(1535,10551803340134145040398),(1536,8929309596504143314960),(1537,1292603467705745440),(1538,16617236416925606785221221818539524102),(1539,66526628208720),(1540,16241279040),(1541,2351232),(1542,576477796478664718),(1543,846816880412436791966988501014),(1544,26297162157915291007500302),(1545,284752505349182113926925770781),(1546,40213041545786771791321820321963835423),(1547,12765664862997775466522),(1548,1085462078800461854),(1549,864790096045736065),(1550,16174686381),(1551,128655746408554),(1552,72845455342111115669995649),(1553,9187523502581048844417),(1554,105565331136566),(1555,8892393607402158882945),(1556,9187564045973885288577),(1557,8855274888140710928435),(1558,11621840609843316252698),(1559,75264192533143952133660801),(1560,113812943929473),(1561,8892267497816298299521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72632385cd14a5 0x16342f38a251835 0x30544c143258c96 0xd841ac862f12ee) (w 0xaac60d82eb0062 0xc9432c82cd02ee 0x12940b589850392 0x26ec32382370716)) (q (w 0x127c067853b0c1a 0x11641c58555094a 0x2f8432389bb046e 0xfc42aa8be08393) (w 0x100a11bc1c90c8e 0x7240b5805701ea 0x2f8411b8c310c8e 0x5c40a587ec864b))) (q (q (w 0xd843ea89770332 0x100c0018051178a 0x23f422c84a709aa 0x225c5f08325087e) (w 0x191c0e4816b1132 0x19b44dd82370062 0x2b84619865882d7 0xc7c2e58393094a)) (q (w 0x191c4dd8be1019e 0xc2067c16b1862 0x19e03c80670142 0x8404182590479) (w 0xcc0338031007e 0x172c5cd8b81041e 0x2b842df83490676 0x306c42686591866)))) (q (q (q (w 0x2f8456f8c270b9a 0x30cc32689bb019e 0x173460d884d0cb2 0x26ec5f08adf184e) (w 0x11845f04021819e 0x9640184033819e 0x860198020807f 0x24941da8bcd1701)) (q (w 0x8433688948067 0x16cc15d872480cf 0x14c41cd899b1246 0x11e413d8b488143) (w 0x7fc0fe8b0e819f 0x33e09580ce82d7 0x2f8425f80a102ed 0xe2408040a180ce))) (q (q (w 0x261405087910c42 0xf4c32540a19376 0x18345ac80c9058e 0x1ea080c621135a) (w 0xe3c200407b81ea 0x284080807b071a 0x26ec0108c1f0a76 0x1ee182890d17c2)) (q (w 0x1ec050c0f50aa9 0x100203dcbe11376 0x2fac4c141018c42 0x308432c407b80f6) (w 0x14fc310855d03de 0x160454689651732 0x2f844dd802100f6 0x306c175895e80f7))))) (q (q (q (q (w 0x26b430682a30192 0x1de448641719376 0x19c25f85b31336 0x2a044c28c1f02ee) (w 0x1e4401084630aaa 0x1a4c24f84a50c1a 0x294c4dd8be100f6 0x6665f0807b0d26)) (q (w 0x7a41d880290639 0x155429f853b1502 0x118c0cc84a5093e 0xf3c4dd80210d26) (w 0x306a014cbe100f6 0x26ec128825505ba 0x1914555419997c2 0x119c20c81990bde))) (q (q (w 0x1ec1e780310052 0xa601089bb17c2 0x1ee3ea80e110d5 0x66610f82190629) (w 0xb120e4c16d13f9 0x2d5c32d420f84f2 0xa40b886b0846f 0x104c61441719376)) (q (w 0x26ec01085ab164a 0x15443ac84ee8547 0x13bc0ae84bc8577 0x1c2438589b10e46) (w 0xb1e1f0839b0f36 0xaea182c66d0f75 0x4a43c884730a62 0x18ac19d898302e2)))) (q (q (q (w 0xe6c1c98c1b07c2 0x17342e58c1f0a76 0x24342b6858b0b1a 0x2a342f985f10c12) (w 0x28444bb89bb17c2 0x11cc30687908577 0x307c29d82c708d6 0x18ac5fc8a13121a)) (q (w 0x96415d843f0d26 0x26140378031060a 0x28445f0802912ee 0x2b4c32a42bb9376) (w 0xc76349862b058f 0x2eea15dc2bb02ed 0xe4c60d84a103aa 0x162c2c685cd154a))) (q (q (w 0xc9c01085f30be2 0xc4037830504b2 0xa44dd82bb12ee 0xc1418e8be11422) (w 0x28444dd897700de 0x24020eac02917c2 0x2c642008c1b0d7a 0xe341c7858b12d6)) (q (w 0xa44dd8b1d0042 0x173411b42bb97c2 0x26ec58e8b191836 0x28a211bcbe10052) (w 0x14dc27980c10c42 0x10a428b83db121a 0x309449b86a10e1a 0x2f84014843f1772)))))) (q (q (q (q (q (w 0x28444bb81d51376 0x25942e58100860b 0x3045fc8581063e 0x12f45a0842c8203) (w 0x1a7c35087230e1a 0x146a18ec93701da 0x13cc27a83db022a 0xec62df86da864b)) (q (w 0x13dc4a3811502c5 0x1d542a883db0eb6 0x14f41d88c1f0a62 0x15b41928b590f22) (w 0xc7461282bb046e 0xc14080890d0736 0x26ec5f080290042 0x5dc508897703aa))) (q (q (w 0x4440158b128043 0xbec01b81f90226 0x4062c68b1d04ca 0x40460d884d0ba5) (w 0x18bc5bb8a831752 0x2f84014802102de 0x3092010c9bb1422 0xa458e81d5126e)) (q (w 0x2f8450881b1015a 0xf8460f41119376 0x10b421f8965130a 0x444350870d0a2e) (w 0x163401081d50736 0x14fa088c9bb17c2 0x16344da8acd16c2 0x5dc088890c83f3)))) (q (q (q (w 0xa45f089bb03f2 0x2ddc0808ba88223 0x28445f080290c5e 0x406088816f1376) (w 0x306a088ca831835 0x2ddc5d48a8315de 0x26ec5088be10052 0x14c457f42378202)) (q (w 0x240c3c885b30d3a 0x260c584865d07c2 0x287c19d8349183e 0x2a0c4868c1b109a) (w 0x7544dd8be10b02 0x28444bb82370202 0x308a15dc021130a 0x2f8415d81110052))) (q (q (w 0x5aa088c1011376 0x167c2d2861d11f6 0x1da4520839f019e 0x2d145ea851b0a62) (w 0x4a43c8869d0d3e 0x260c1f081711566 0x287c19d8c1f0a76 0x7542ea81b5109a)) (q (w 0x26145088977046e 0x24342b681110042 0x33e4dd8be10b02 0xf84298875502ed) (w 0x1e4429e82a3183e 0x33c60d85cd0ef6 0x2f842b68581121a 0x261408081d51376))))) (q (q (q (q (w 0x4744bd40cf8042 0x11cc0bb4171930a 0x26d43c8898509de 0x26c44dd8029019e) (w 0x4440b881630d3a 0x25dc11b81d50042 0x277460f41119422 0x261408883db07c2)) (q (w 0x9e404b40218042 0x25e46128983059a 0x30bc58c833b0ca2 0x1e440108c1b109a) (w 0x26ec01480cf136a 0x25dc11b810103aa 0x1cb448140219422 0x8403340298252))) (q (q (w 0x288412888568043 0x18b40fc88330b9a 0x1d0c1c940678182 0x8a418f8a3b0b96) (w 0x7e431680670716 0x200a033c0c117f2 0x33e0c58097957e 0x253c57c8259001e)) (q (w 0x18b4006800b000e 0x8fc2e682cd028a 0x17cc2f6864f0c92 0x74c2cf41018042) (w 0x1e7c52087690aa2 0x26b42668531130e 0x28ec0d38a8b0682 0x842d985cd0b7e)))) (q (q (q (w 0x446080858d0ada 0xdd4047817b0159 0x154430082b7072a 0x1b8c52083030aa6) (w 0xd7434c8abf130e 0x15b4010864d0c2a 0x26b42668531129e 0x1c39f8af9034e)) (q (w 0x345498a3b1416 0x23e2ea858d0016 0x3c04782cd019d 0x253c1a08af904b2) (w 0x84006800b000e 0x17c411f81010b1a 0x30742f8400b8222 0x2e1ab81110016))) (q (q (w 0x12f2007c9810629 0x120c255408f88e6 0x2a067c2af035e 0xc3c163400b80ce) (w 0x104c571400b8016 0xd7442b41018b56 0xc0c4c341118016 0x12cc45541458c02)) (q (w 0x15b416685510da2 0x261c52086490c9a 0x5de552865482e3 0x1804302861502e1) (w 0x261c18188b104f2 0x2c033811110de 0x2f9c44141718042 0x5c600588b702e2))))))) (q (q (q (q (q (q (w 0x3243d5833d0511 0x18343078aef1572 0x444358862105fa 0x14c40b840c98016) (w 0x166429d80c9116e 0x326033800b1162 0x2c0648a131165 0x8fc3de87d68223)) (q (w 0x16345f889b30d26 0x196c19582231066 0x282c088862d0c56 0x22cc2df8021112a) (w 0x2daa088c00b0192 0xcac1b88a3b040e 0x18844dc82cd0d92 0x44429e8b610d62))) (q (q (w 0x1b8c06488b30b7e 0x19c0058895157e 0xf1c2b040678042 0x1a043d440c995ba) (w 0x5c61cc85508223 0x25520c5cb5d1129 0x6be3d480970d02 0x1e7a0e9c3010979)) (q (w 0x6842d241d58f46 0x109425e41f9833a 0x17c20b3c4ef02ce 0xd4052423788c2) (w 0xd6c40840a580fa 0x192151c17f0e9e 0xa8c44b834f06a2 0xabe52887a88547)))) (q (q (q (w 0xaee0318463014d 0x1ac2163c76b0f51 0xfbc39042fb9736 0xbf64a284390876) (w 0x14b2182c4550a55 0x17f4277430f8892 0xc96298836e863b 0x196032835910b1)) (q (w 0x72a19dc1e3164d 0x1c3c4a44341856e 0x1594165843a86af 0x206040843a8597) (w 0x13ba157c3e1055d 0x21e423983b587c2 0x1e821e3c87310de 0x3b43f08a730c72))) (q (q (w 0xc0c3918733010a 0x1bb21e9c4730e5e 0x1d240588491008e 0x5439887a501ee) (w 0x2c144a486a302c6 0x1a0c53b83bf0236 0xfb651e889c81ef 0x11400a81fd13dd)) (q (w 0x1a8c5828163062a 0x10963cf86d71292 0x144402180190cf1 0x131437b443191f2) (w 0xd5c3cd44798982 0x12ce5fa89488957 0xa744f744d58736 0x40c0f080130436))))) (q (q (q (q (w 0x59408283750156 0x9041228bde8027 0x12d2055c37306e2 0x5cc3ce410394ea) (w 0x4e0098370820b 0x16920f0c0210f3d 0x2c8c4094245858e 0x220214ec1f10976)) (q (w 0x202a163c89305aa 0x24da288c021012e 0x146e43e881d01b6 0x157e4678129111d) (w 0x27422b0c0470cdd 0x2aea2b4c1b10b9a 0x155403345a584f2 0x18365dc887c8bcf))) (q (q (w 0x15411285a90421 0x2c0425e4225847a 0x2444076811511a2 0xd8443e881d0e9a) (w 0x10ec1ca80db06ba 0x196c11185ac8b53 0x196c2d98aa68c8b 0x1acc0b046478656)) (q (w 0x10f408a846b072a 0x16a2328c4f709e6 0xb344778bbf14ca 0x25c4ff89470602) (w 0x19441fb80bb1292 0x36c1ae887d01da 0xd940108a11103a 0x22440188bb70baa)))) (q (q (q (w 0x21f407689d28ca3 0x1944034886506ba 0x84508881d01b6 0x1ddc323465186ca) (w 0x36c45b8abf0fae 0x231432883650042 0x23143a6860c8c8f 0x234409480bb128e)) (q (w 0x284440e80db0c8e 0x18361b280211122 0x18453585270999 0x2cc447784a10132) (w 0xc8c26384f5031e 0x4543fe891f097e 0x251422d88d11532 0x2444076874d087e))) (q (q (w 0x36c04188c50b52 0xd7443e8a11103a 0x19dc1678aa88133 0x1c4039828b04de) (w 0x236c454851b0e9a 0x284440e80db108e 0x10c40d6432390fa 0x211c46d88a9059e)) (q (w 0x19dc14786d08863 0x10c41b8832d0612 0x49409084f707b6 0x211c46d88a9022a) (w 0x1b8c508881d01b6 0x844a4870f157e 0xcb40d6443186ca 0x9bc33c831308b7)))))) (q (q (q (q (q (w 0x58c07180e900e2 0x2ec3428947160a 0x2342266c3650042 0x22dc26681290862) (w 0x1d044a383010132 0x22a455f80bb1292 0x207406d884711b6 0x21f41b280211422)) (q (w 0x90c43287c906ba 0x224430682470492 0x10ec01782248133 0x20c2f482370872) (w 0xbe230835d04b2 0xc2112cc0b1205 0x10c604c88eb005e 0xb44197828d02c5))) (q (q (w 0x1f5c4a380e9059e 0x8405d89d3012e 0x2e6c590428d86ca 0xb4c16a87df11de) (w 0x3b446244cd859a 0x284440e80db13a6 0x19da28dc3650042 0x5741478313065a)) (q (w 0x1b4414589ea8a4f 0x1a141378527160a 0x9be1b280210176 0x9bc120832f0fad) (w 0x8455f86e31322 0x146c035806d06ca 0x36c42388db1152 0xd7443e8a11103a)))) (q (q (q (w 0x10c43e488910062 0xfec10485b080db 0x90648b8a128413 0x1334510837111de) (w 0x104c5a9853d0656 0x182450585af0ada 0x8e411d85bf1366 0x21f41b2802101b6)) (q (w 0x23cc600423986ba 0x13d42b681151366 0x284c30a84a10c7e 0x1a6c508881d01b6) (w 0x10c637289130dc6 0x10c446889111189 0x294c2668bf911de 0x284440e80db0722))) (q (q (w 0xd7443e83650042 0x1a6c2df8a0b0a7a 0xc7c5a344318dc6 0x16bc21883930826) (w 0x10c6505853d0b7e 0xfd4480858306bd 0x13341ba435f8b7e 0x26cc4b2823f0826)) (q (w 0x13361b2802101b6 0x8f4477823f1411 0x10c4266855b0b02 0x282c2d7853d06be) (w 0x21f41b2802101b6 0x4021afc5bf06ba 0x16fc510853d0762 0xdc21d8c6091202))))) (q (q (q (q (w 0xec447782d50482 0x26cc2b68b530656 0x8406d835f0462 0xd7443e88b706ca) (w 0x8e601888eb0472 0x251c45b83231189 0xd9401080bb010a 0x4545b488d08483)) (q (w 0x87418a82af0b46 0x2ec342821b042a 0x2312157c79f0ed2 0x9040eb81df0dfe) (w 0x22dc508881d055e 0x8405d808511ce 0x9ba120c87d06ca 0xcbc168807100e6))) (q (q (w 0x1b8c1b98375051a 0xa361b28021157e 0x207445b887d0482 0x236c42380db1422) (w 0x8e4432835d1152 0x3024448806d0132 0x2661fb86ae80db 0x193a06dc3f711fd)) (q (w 0x8e6325862b148a 0x12e20a2c5310289 0x9064c387231602 0x23a157c67b08f1) (w 0x303c44b408f8736 0xd7e42f88cc8647 0x205c4e68a6703c1 0x189457043b1903a)))) (q (q (q (w 0x275c26d443185ce 0x13365708b21094a 0x136e21e84130875 0x12d228dc0830875) (w 0x514451452788d6 0x516010889f113a 0x149a2d4c4c70a51 0x16342f9460d8736)) (q (w 0x189c24086108b1b 0x98417a837a8c4b 0x19e049806684c3 0x982323c0ff1709) (w 0x129c1594195832a 0xace334830484c3 0x2fea182c669061d 0x199c365430f8cd2))) (q (q (w 0x15e02b8726894f 0xcea328c19d0d51 0x24c2f3433b8a86 0x13960bc84e48bcf) (w 0x3012067c2b1019d 0xe043d742b18702 0x6de33681b68d33 0x1a1a0b5c19d02d5)) (q (w 0x841b946678cce 0x198c526437386ca 0x19a63348b948cc7 0x1920f4ca1303d1) (w 0xbbc003466d8e9a 0x285c40342f585ea 0x1a764df80308d0f 0xece47f83b30871)))))))) (q (q (q (q (q (q (q (w 0x17b2354c263172d 0x170408085f103e6 0x21ca080cb2510c6 0x220a06ec7d901ba) (w 0x7ce40788ad0252 0x1a0a1dac1290769 0x22922f6c17d0896 0x1a1c40f46af97da)) (q (w 0xb1e16388688d67 0x21ec45082d511d9 0x3de28080f68d7b 0x1dea364c66911d9) (w 0x1ec2115cb090456 0x202c365c81b0492 0x1c2660181628db7 0x12d2385c1971385))) (q (q (w 0x1b143ae47218736 0x25fc18b47258506 0x1c9e239827909de 0x1cb643b80ed102d) (w 0x12e443b80e10fb5 0x3b43a7472f8e42 0x1d56224888e8e67 0x2e0a2c6c2550b19)) (q (w 0xdfe47b840906fe 0x31606380c512cd 0x18a43f38bc90c21 0x28ec4248392818f) (w 0x1cb2063c0c7034e 0x12e425a87e1137a 0x19420d3c4b514da 0xc4c1888049042a)))) (q (q (q (w 0x1f8c1988be28eb3 0x93c129894a8eb7 0x1f401a809c8f23 0x1e8e36587d68f37) (w 0x221c08e82f70fd5 0x1884535411d84c6 0x1fbc198889484c7 0x21bc47987b685ef)) (q (w 0x2c144a480ed0d46 0x1ebe59788728f57 0x2c1a3d8c263171d 0x1e8c40547bd84aa) (w 0x29243ec47a38042 0x8445d889911a6 0x206c0b987fa8f93 0x1f6655b855082e7))) (q (q (w 0x2c52364c6c91171 0x1f6e295891f098a 0x103e203840f0b3d 0x7960f281d90aa5) (w 0x2e3a322c5c70c89 0x2c2435882630556 0x184e29c861284c7 0x1f7e44685311115)) (q (w 0x24aa3f7c9c110f1 0x2ab435047fd898e 0x1a86494844b00de 0x16265d385890725) (w 0xc2216c70f0859 0xd744354803811a 0x98e1158262903b 0xeae1d5898b0725))))) (q (q (q (q (w 0x2cda419c4811275 0x4a427748478942 0x4442f2484d88e6 0x42e24f810a8223) (w 0x232446d841b1179 0x206220dc5470a82 0x215e40b881300ba 0x27ea42cc17f1035)) (q (w 0x27cc450485f804a 0x128c08548638f76 0x19644c9834c8217 0xfec02a85ae90fb) (w 0x9ae0d9826a80ab 0x7de1eb81f70b2d 0xd0e1a18a3b10a1 0x170c2f882330419))) (q (q (w 0x116457483f10b82 0xa241bc8150841b 0x684519883e82a3 0xd8440f43d7833a) (w 0xd6403643fb90ce 0x170e04c879680db 0x13ba3cbc33d1471 0x1cc40918b050162)) (q (w 0x1b4432483f9292 0x11d4072816680db 0x1124258842a82cf 0x160406448518cd2) (w 0xf0419d48658452 0x57c18486d08677 0x219e1b28021160a 0x57a1c6c38d1089)))) (q (q (q (w 0x57e1b280210c6e 0xd461a8835d10a5 0x2a1a1b2c11f0fd9 0x11ac27b884587b6) (w 0x109a429c11509ea 0x1e344db435786ae 0x224612c85e8884f 0x13aa451c96d00d9)) (q (w 0x26aa275c51f095e 0x1f3a454c4fd09fe 0x14923e7cb8706c2 0x1b2455c4ff0882) (w 0x2c0c0ea48b79612 0x21ba45dc2790b4a 0x22e245ec7b700de 0x1f2a462c7cb00de))) (q (q (w 0x14b2285c9d50a16 0x18a403646658cca 0x79e0f385628c53 0x1b2468c0ed00c9) (w 0x2f5c01048db92ce 0xfec08d87fe8043 0x202c365851091cf 0x1f5a365c6b30a23)) (q (w 0x223c450894d02e6 0x7d408947d78042 0x7de0fb859703eb 0x57408b8a2f1629) (w 0x1ea08bc02100e6 0x1f5203dc0e10f9e 0x2f1c3c845978f9e 0x442127c24f04a6)))))) (q (q (q (q (q (w 0x48c0b341118042 0x94e1f688a082cf 0xfb64478a3d1115 0x1d623e7c83d0851) (w 0x1d660ef8279059e 0x1b2140c28100d9 0x1844036460f8c1e 0x14e629c806c8c23)) (q (w 0x14fa318c5f50c61 0x841ba453f8bea 0x14b6010852c86eb 0x1b2294c0210a51) (w 0x189c03646218c42 0x190601086408c4f 0x18f2321c0210c85 0x8431f463d8042))) (q (q (w 0x1206240806c8c7f 0x1232245c5f50915 0x121c036448d8bea 0x178e01085e2890f) (w 0x17822efc0210bbd 0x8429545e18042 0x149601085248a57 0xdc2311c62300d9)) (q (w 0x842f243718042 0x20f601089d28bcb 0x14f2475c5f51451 0x17d450d453d8bea) (w 0x23f60108a8e91df 0x1d82486c02114ed 0x8436847618042 0x1dee3bd806c8da3)))) (q (q (q (w 0x1dd248bc0211529 0x17d45a347758042 0x255654b806c9253 0x2afa48cc91900d9) (w 0x84493495f8042 0x259e0108b66924f 0x261a05dc0210175 0x843cf496b8042)) (q (w 0x252601089488f3f 0x254a3d4c0210f51 0x8455d49538042 0x2126424806c92db) (w 0x2c1232fc65f00d9 0x17d420049778042 0x25e62fa8a888803 0x1eb24bdcb5900d9))) (q (q (w 0x17d45bd47ad8042 0x1e562fa879492ff 0x1b21c4c38900d9 0x84495495992b2) (w 0x208e411806c9257 0x9f201cc0210071 0x842e8427d8042 0x26064d6806c8ba3)) (q (w 0x1b2341c0210d05 0x157403648f591ea 0x1dfe3bf806c8abb 0x24723dfc0210f7d) (w 0x1ac4036491d8042 0xef61de806c8d63 0x21c2101c20300d9 0x8453748718042))))) (q (q (q (q (w 0x142601085089307 0x1e924c2c021162d 0x8404f47a58042 0x261e0108990813f) (w 0x13924c5c0211595 0x8452d44e58042 0x266e0108a849323 0x1b24d6c0211721)) (q (w 0x17d455149b994fe 0x26f601089e69377 0x26a24e0c0211581 0x2f2c03649a98bea) (w 0xb0e01082c29387 0x2ff24e6cb3f00d9 0x8453c49d18042 0x9862fa826093a7))) (q (q (w 0x25a4eacaeb00d9 0x2bd403640978042 0x25604a806c93bb 0x4124dac9b500d9) (w 0xbec03641058042 0x169601085a485f7 0x1e72212c0210849 0x84009479d8042)) (q (w 0x263e4c7806c8027 0x2aa0d7c021035d 0x8426a40ab8042 0x916010824489ab) (w 0x2eda07bc02101ed 0x8425549e78bea 0x16a601085a88957 0x3032120c0210481)))) (q (q (q (w 0x8425949eb8042 0x10c6218806c8967 0xec20a2c5f50289 0x840ea43b18bea) (w 0x1896312806c83ab 0x1b2384c0210e11 0x314036422b8456 0x1eae01087aa818b)) (q (w 0x1b24f7cb8f00d9 0xffc03647b18f62 0x896010822487ff 0x1b23edc0210fb5) (w 0x169c03640c7818e 0x184e309806c8b4f 0x17b21d5c3ab00d9 0x17d420d45ed8042))) (q (q (w 0x98e131806c8837 0x20fa2fac83300d9 0x843fe48338042 0xd5e01083568ffb) (w 0x22ea41fc0211155 0x2d2c03640218042 0x1eee57e87ba80db 0x28ca455c94d111d)) (q (w 0xb4c58d48bb8a62 0x19642e58484929b 0x14c456a44858cb6 0x131c46949f38f52) (w 0x206c49785e293f7 0x27f62b789c6925f 0x29824f4c06913d1 0x9e40a24a0988a2))))))) (q (q (q (q (q (q (w 0x26744864a1790d6 0x223c33488829437 0x28be13c86d09453 0x29163fc81751031) (w 0x181e0ba81870c0d 0x2c6a524c34f10d5 0x19a443d4a4d830e 0x5d42eb4a5190de)) (q (w 0x295652a89788baf 0x296e540849f0801 0x18f41dc85f70969 0x17cc33e856d162a) (w 0x168c2cf823f042a 0x13cc19583db06e6 0x10fc252849f0cb2 0x2524180895f0f26))) (q (q (w 0xb6c16f87a90ed6 0x1fba252c4bf0cce 0xf244eb859f0596 0x25e41c984d907b6) (w 0x1ba43b58a5b094a 0x21e429f80bb0f52 0x1e9c4bf8a630b66 0x21b4412887510fe)) (q (w 0x1fa4280887300ca 0x21ac25f852d087e 0x1fbc51842cb97ae 0xe4c1ed874310c2) (w 0x14fc43c89e712f2 0x8fc26687ee894b 0xdcc1ed859f059a 0xcac27985b31636)))) (q (q (q (w 0x129451b849f14a6 0x257c3d486e30ed6 0x279c2c48b9b10f2 0x21dc3f789de894b) (w 0x25ac4d48a41063e 0x21ec032887514b6 0x1bd43b1886f0c66 0x21d4252886f088a)) (q (w 0x21ac281850510da 0x21ec16580a117ae 0x21cc25f852d087e 0x196a050c7e90a02) (w 0x167c2d985db0ece 0x1d0c4bc87ef07b6 0x279c2ea8bbf071e 0x1ea43b5853f10f2))) (q (q (w 0x19f419a89da8597 0x6dc16f82db1412 0x279c2c482cb10fe 0xc14228886f162a) (w 0x14b45eb886b0142 0x12fc436882510ea 0x1fa428088730a06 0x2844af87408143)) (q (w 0x2432050c7e90c0e 0x2843f484bf0bae 0xe441f989788597 0x21ac0c3890c863f) (w 0x28425f87e90596 0xb2e391896a8143 0x174c06a43358636 0x105c05e839304c2))))) (q (q (q (q (w 0x28409d814f029a 0x297c498833f093e 0x4d424540bd8142 0x3560508931093e) (w 0x2f209ac17f1491 0x171443c40bd81aa 0x5a4337865b07ce 0x247c48683b91152)) (q (w 0x2e6c1a7886b02fe 0x12fc436882510ea 0x2524398895f0e82 0x5360238c168277) (w 0x22a4337812702c6 0x3ac178890d0772 0x1cc4351833501ca 0x21fc09a81699292))) (q (q (w 0x394180829d0276 0x11cc19a894901d6 0x21b4412887500ca 0x4d64398807097e) (w 0x21cc3e884e500c9 0x201c05e8135017a 0x4d6221886a817b 0x1bdc24982830e9d)) (q (w 0xcbc353867d0df6 0x71418285dd06e6 0x21b4412887510f6 0x257c3a086e310d2) (w 0x243420689490602 0xb7c16d83c1097e 0xdca09dc87f0c6e 0x114450486f7054e)))) (q (q (q (w 0x17e4429887284c3 0xcbc04f83110252 0xa743a7433f83fa 0x1bdc28383b909c2) (w 0xcfc355867d0e72 0x98443d8a1310f2 0xb6c16f86150c2e 0x209443a86430c7a)) (q (w 0x21a4050814710da 0xc043c986e310fe 0x1a144b583031292 0x10343d4876b0176) (w 0x1d0425f891f121a 0xcfe403817f12be 0x1bdc1978af1012d 0x185c30c815f0c6e))) (q (q (w 0x17444b287ee82bf 0x1bdc4b384930a92 0x21d4353867d0ebe 0x1e4c25f886d104a) (w 0xdca1a7c5d512be 0x4ec1a7832f146a 0x57c49382db05be 0x103419f856d0782)) (q (w 0x5fc48f890d087e 0x257c3718741026a 0x21b4412887510fe 0x2f44348807097e) (w 0xe845f78134817b 0x201c33089c0826b 0xc64144433f826a 0x1b8a18cc7e70cb2)))))) (q (q (q (q (q (w 0x10fc603434f92be 0x1d3450880d687e7 0x2a0c0c284f7022a 0x1a4c3ab8065068a) (w 0x1dbc15a8a2b0716 0x173432f865b044e 0x180220bc0bb128e 0x1f7c4e38b1b056e)) (q (w 0x29044458881111a 0x13e215bc96b0606 0x9e44cd8603022a 0x12940c282b6894b) (w 0x2a0c51585cf0826 0x20144b583030c2a 0x282c2c58b3d0ada 0xcac4f882230a7a))) (q (q (w 0x105c3cb85cd0cb6 0x89c2f789930c56 0x293215bc5cd0cb6 0x104e44087eb058e) (w 0x192252c36116ed 0x13d408a8a27185a 0x12941b080d7056a 0x129630a863e81af)) (q (w 0x264c25080d70061 0xcac3ca88050726 0x89c2e6876f0696 0x104c20b82b71472) (w 0xcf41958805056a 0x35e15b8a390696 0x9e44498885124d 0x43406c82b78da2)))) (q (q (q (w 0x6c415a81b505fe 0x1e4c18d87c885ff 0x29cc36786c70602 0xbfc5d582d900f6) (w 0x35c15a806502de 0x1734494407b900a 0x97c2f842d9871e 0xe4c103818508c6)) (q (w 0x20142e681b50c62 0x22940c387fe84bf 0x12bc13c81d4830f 0x61c49382b7110a) (w 0xb6412f84a9040e 0xad403285cd00f6 0x18544c9407b900a 0x23bc4c9407b80f6))) (q (q (w 0x196a03dc1b500f6 0x173403d81b5867a 0x1c7c32f869280f7 0x28e41a58345030a) (w 0xfca03dc5cd00f6 0x61c16a871f16f2 0xd141a580d70b9a 0xad451c806500f6)) (q (w 0x24c5088b7680f7 0x2ad203dca8300f6 0x6160d88a2104a2 0x1ea20c3c3f50aed) (w 0x14244044207926a 0x1943f58887110a 0x1ed4404425f856a 0xd041b742b78dfe))))) (q (q (q (q (w 0x1aac33e878b0eca 0x2c6a16cc2cf05a2 0x20a417fc2d913da 0x173410985d51112) (w 0x25ac1818a4100f6 0x1e5c3ef433d97d6 0x14f44c68633067a 0xcf45f58880867b)) (q (w 0x2c6c440433d900a 0x28e40da82c70656 0x6d444543418b9a 0x173415a8341067a) (w 0x266a19ec80500f6 0x2ac43fb889d0662 0x282c42d82d88683 0x47c0ce81fb1192))) (q (q (w 0x1e74513831105aa 0x1ec10985d50662 0x1a1437482790a7a 0x25ac1818a410176) (w 0x2a0c402833d0682 0x185450b434581ae 0x7ec1958a0b0cae 0x226408f85a51336)) (q (w 0x20142e682b5068a 0x47e19e853d01ae 0xb5416c85310ff1 0xcac1118b1b1416) (w 0x1f943f687f51472 0x29041818341023e 0x175429e833d12d6 0x2014541807b0426)))) (q (q (q (w 0x8fc510411f81ae 0x84e58d89db118e 0x18fc16a83651131 0x15b447389930c2a) (w 0x27c41138a270bde 0x2a0c2e68a390656 0x244c05d8685023e 0x88e40280d712d6)) (q (w 0x6144f88b530a7d 0x283431f41858b9a 0x22041b886e51226 0x17bc2b68893058e) (w 0x18fc48a8370867b 0x89c111833c8683 0x61451c81b50656 0x1ec2e682b5023e))) (q (q (w 0xb541a0411f900a 0x6145d08212830b 0x35c15a868316f2 0x15b44028a8300f6) (w 0x15a42f8843f0bde 0x307408f822b0b9a 0x1ec30a87b280f7 0x149203dc5cd13da)) (q (w 0x2b3c15f411f889e 0x89440341b58582 0x44a109c86910e6 0x18ba111c2f5006a) (w 0x131c3314227807e 0xbd61e48798857f 0x23411e81d10879 0xcf61d0880683a3))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c38783c51705 0x24ac26084c51292 0x138409a886d10ea 0xd062cc844900ca) (w 0x1c4576899702c5 0x26ac164867b0e2e 0xd1607280eb0dee 0x16fc32f81870725)) (q (w 0xd120c3c53903b6 0x26943fe850d0882 0x21b4412887510fe 0x25c403284e1026a) (w 0x124c39043459292 0x21fc4d283450b52 0x25c41808065026a 0x16fc3bd43459292))) (q (q (w 0x61c43b834506cb 0xd06434834110f6 0x121c1a2c3790cb9 0x16cc30a89b90c1e) (w 0x21fc22482670e0e 0x12c409a887b077a 0x21dc48c856d0a72 0xd041ca80650736)) (q (w 0x1449081ce84cf 0x21244dc877f0552 0x76c2c183930902 0x228c48c81ed04ce) (w 0xe541cd88770a72 0x24aa0e7c0650682 0x7b625f8135087e 0x1cbc491846f0e6d)))) (q (q (q (w 0x1de4436887510ee 0x111443d85550a7e 0x51c25f841d0892 0x1945cd840d0142) (w 0xb343168ae084cf 0x79c34483750652 0x1604435853f047e 0x24c2aa8a8d0452)) (q (w 0x4d44af86e303da 0x14fc3a18bbe8127 0x201c1ca808083cf 0x162443984e503e2) (w 0x11543db81e70103 0x1940f6809310f6 0x99c4378b9b0fa2 0x2434495896b0e46))) (q (q (w 0x202049c135097e 0x2e6c3e8806503da 0x25ac391826710de 0x4d425f890d1256) (w 0xce27080328103 0x79e237849b0ba1 0x1cdc37a8473084d 0x1edc04087ef03ce)) (q (w 0x21b443a845108aa 0x243420680a1028e 0xc0c25f81351256 0x24c032863312d6) (w 0x5c61e081708103 0xaa63f781e70e6e 0x20443d85550066 0x99c437809310ee))))) (q (q (q (q (w 0x51c436887500ca 0x243420681ed0142 0x1c8c25f81351256 0x21da019c96b1482) (w 0x51c43688750552 0x24ac486840d0142 0x25ac52084bf026a 0x24e23982828103)) (q (w 0x1e520f6c54900ca 0x21ec495843f01ea 0x3d625f81350cd2 0x99e439841d14b6) (w 0x126c249872512cd 0x26ac36281ec8507 0x103403282830e6e 0x25ac49589130e46))) (q (q (w 0x21d42a484bf121a 0x2840a3813510da 0x18f20f6c87f0baa 0x1cdc06a849b0276) (w 0x51c436887510e6 0x1144206896b1226 0x63c221886b036e 0x24ac22a87b709ba)) (q (w 0x21ec43f890d0142 0x24a06ac4bf026a 0x19406a88a90d8a 0x1c8c486886d10ea) (w 0x4d4495845112d6 0x1524019887b097e 0xca41a489ba81ab 0x114c54187b712c2)))) (q (q (q (w 0xcc06a81ed076e 0x4d425f886f1256 0x155413380d58142 0x4ac18b413b89c2) (w 0x6b407881fd04f6 0x21e445486f50d22 0x7c42aa801d0772 0x984032887b066a)) (q (w 0x21d417082df05b6 0x13f4495886d104a 0x1b5c4b5872309fe 0x21fc4af86e30f3e) (w 0xcc1ad886902aa 0x21cc09a84bf121a 0xf040af40f190d6 0x21ac07889bd124e))) (q (q (w 0x24ac436882510ea 0xd6c434887f09fe 0x4d425f890d0066 0xa72078c44310e6) (w 0x3c4403806502d2 0x25ac019872310fe 0x209443a84bf10e6 0x2f2078c13510da)) (q (w 0x162404040bd8066 0x112c437808181aa 0x137405e818f0f6e 0x3c427080a100ca) (w 0xcc25f81351256 0x138420e80808067 0x183427a408181e2 0x19a443d813b10ee)))))) (q (q (q (q (q (w 0x12fc032808110de 0x4cc4b58723026a 0xce07880330142 0xcc4f380f510dd) (w 0x26ac2b08c168103 0x4a41dc801d01ca 0xa7419a822509fa 0x1c8c4d8808110e6)) (q (w 0x24344b5879f1256 0x209443a84bf00ca 0xcc202813510da 0xd845f48869100e) (w 0x4d4528401d909e 0x2062628a7c8067 0x28a2050c30312d5 0xab41a140bd973e))) (q (q (w 0x9541288b210182 0x2f65d580bc8183 0x3563e884c90065 0xbac1738a7b0345) (w 0x3d616a837081e3 0x6da095c47303a9 0x1a0a099c2d5098e 0x9242f1413b9412)) (q (w 0xb2c25c415f88aa 0x98c408881f098e 0x14402d814a82d3 0x52e0e9894880a3) (w 0x11a20d1c18f17ed 0x2e6c42f841d00ce 0xb401284db01f2 0x122c1c78bb901fa)))) (q (q (q (w 0x11845df41d38186 0x280c245838f03a6 0xb401284db10be 0x74e5dc80c301fa) (w 0x98a0a4c1490e6d 0x136c07c8b9b03a6 0x30c07e8025005a 0x1ff445241d39772)) (q (w 0xc3c0a489da83db 0x237428582490982 0x2ca40f684c70f96 0x25c44bb84b912de) (w 0x25244af86cb0602 0xe2c1db862f00ca 0x11ac06c84810726 0x217c21f84db09c2))) (q (q (w 0x30c07e8025005a 0x7420a4c1d31772 0x1954305803106b2 0x280c015814911d6) (w 0x3f4012802d10be 0xae5eb8bb90186 0xac23088471289 0xb442f84db1406)) (q (w 0x2ee406180fd004a 0x3f4234885e8057 0x12241c8838f1772 0x22920a4c0c30056) (w 0x100c21e41d19216 0x284c012802d0006 0xe445dc80fd0292 0x30c01584890942))))) (q (q (q (q (w 0x5a606c81688293 0x74e26384f10971 0x48c42588dd055d 0x13bc26384ff024e) (w 0x1cc425c896f09d2 0x4406c89490602 0xb421e83db02d2 0x2ee407e8065004a)) (q (w 0x10bc246826308d6 0x88a130c0c30056 0x22620c6c18d1486 0x63413088d303a6) (w 0x128425180d904c6 0x12241c8840302d2 0x94016843d0006 0x3e40a4885f087e))) (q (q (w 0x194015842f091a 0x11ac5dc80c301fa 0xae16a8866804b 0x12da016c391108d) (w 0x9207cc52d134e 0x12fc13140259422 0x5a63f382888293 0x124405a8af708fd)) (q (w 0x1cc1cd84d50296 0x2d641e89770086 0x9b425c846b11b5 0x3844a486d10602) (w 0x6363e7842a81c3 0x3d40e9c32b16a5 0xcac0ab81848447 0x16fc2f78b530ada)))) (q (q (q (w 0x616076814a82af 0x2152130c56d0949 0x614406426786c2 0xe041be88a704ce) (w 0x6141ae886c830b 0x99e410879e830b 0x2152141c331106d 0x49c0b14185830a)) (q (w 0x18545c6428980e2 0x7560ea86d1066a 0xaa62cc8a4b0489 0x25a156c6930be1) (w 0x14aa0bdc24902f6 0x3c0b042af8882 0xb2e15884b8801f 0x2772007c129001d))) (q (q (w 0xdac09d42e18712 0xcdc280813b830a 0x250a173c243048e 0xbae0c284ff09fa) (w 0xd061ca877500c9 0x10da130c2610c1d 0x4aa1adc4ed087e 0x2cd2095c295053e)) (q (w 0x131402181230032 0xcd441e89770296 0x18f21bcc18508e6 0xdf62b985510776) (w 0x16cc32982771279 0x10c1e286ec84ef 0x29f448e84e909de 0x61423984cb0986))))))) (q (q (q (q (q (q (w 0x8be1a5822e8703 0x66c0d085571075 0xe2626386648343 0x22a21d0c4c90a59) (w 0x1a8c2228289051e 0x6144a4892b121a 0x22a41dd83568793 0x4021f9c1850a3a)) (q (w 0x61454e4101943e 0xb044cf816087eb 0x105e42c88a08827 0x206a213c2571141) (w 0x2c6a217c7fb02ea 0x2ffa21bc8a11156 0x9d410a81df105e 0x27c21b87d70d46))) (q (q (w 0x210c4a489770f7e 0x1fec447881b11b2 0x61445081731156 0x10dc15c87be82e7) (w 0x21ec455888f12ee 0x4545eb803106ba 0x4dc217881b0282 0x121c27a813d827a)) (q (w 0x12cc211892a8283 0x8b40de867883bf 0x6140768aa9058a 0x5ce48d8172845b) (w 0x6e41e8856511c1 0x1814162843b0a62 0x52c3c0867f072a 0x11ac076879f12d6)))) (q (q (q (w 0x23941b0881b1186 0x50409e89f50a7e 0x10be1ae887a87a3 0x120c1f7839307a2) (w 0x9e41ac888e87a3 0xf441ae887b086f 0x4f427b814100d2 0x4f41e884f68887)) (q (w 0xf4421b814087a3 0x5f441e43d1885e 0xf4404187c70886 0x206c1ae887b01da) (w 0x13d401888c306c2 0xf14341413d827a 0x11e40e084410736 0x77c33c867b0d72))) (q (q (w 0x25dc41e812500e6 0x77e0c289490e1e 0x77c0bf8bd71141 0x1b4433f82c503b2) (w 0x236442180a912d6 0x223c13c813d116a 0x230c076814117d6 0x2ee443d40a99036)) (q (w 0x632054ca110152 0x104a0a0c9490e1e 0x636447855f04f2 0xf461f08b4f1465) (w 0x14a414b83c105d5 0x244c3a086410c86 0x245c209869f0d36 0x1ac22b416182c2))))) (q (q (q (q (w 0x1bbc14787150512 0xa5e0c284fd1152 0x2175c1850ce9 0x61433c4001830a) (w 0x10be0c2867a8783 0x1cda21bc1850af5 0x6143774443830a 0x11a60c286f488c7)) (q (w 0x1bda23fc1851355 0x6143564483830a 0x122e0c2866e8913 0x2d32246c1850ce5) (w 0x6141b64491830a 0xba60c282e886db 0xe2164c1850591 0x6141474039830a))) (q (q (w 0xa2e0c2828a851f 0x2c52252c1850b75 0x61409744a9830a 0x12be0c28b70825f) (w 0x5aa25bc1851359 0x614212416b830a 0x9be0c2826e884b 0xa32009c1850025)) (q (w 0x61423c428d830a 0x3de0c280f688f3 0x2822261c1850d19 0x6143ed44c9830a) (w 0x13660c288a8899b 0x2d208bc185022d 0x22438d40b5830a 0xbe1ac802e830b)))) (q (q (q (w 0x4721acc1470d51 0x5d407b411d82aa 0x22044cd886a81ef 0x2fc143899889bb) (w 0x295400540bf8e16 0x1dea272c41d12f6 0x13945df841913ce 0x22421c88ff09e6)) (q (w 0x2fa272c35307f2 0xd340d88783007a 0x2514512865b0d96 0x3f421c88ff0766) (w 0x3e2016c02d00ca 0x6cc0848661050e 0x128c32c887d0556 0x1e41c581970942))) (q (q (w 0xe54279846b005a 0x22421c843f07b2 0x3f40a1811507f2 0xd4c5bb80030012) (w 0x1942728139027e 0xa1c47e402d9772 0x9ac04d810d0cc2 0x196443e84a30556)) (q (w 0x2e2c2f5864909e6 0x10641d9823d0b12 0x16bc10185590a42 0xd4c5bb802d0132) (w 0x10e421f83d9072a 0xfe4044867100ca 0x3f40a1813900b2 0x2ee40018009027e)))))) (q (q (q (q (q (w 0x1eda001c3f909ee 0xc2016c87b0566 0x2b5c5ce40038006 0x14dc00181a90006) (w 0x13142608442807b 0x1c34341891f078a 0x1e64af87410f52 0x11fa044c4230975)) (q (w 0x81c4e340998916 0x170402a820c8137 0xf1423c405588b2 0x2fe07384b10922) (w 0x4261dc840d0561 0x4fe16a89a10c81 0x23c1cd892d025d 0x50e1f28940825f))) (q (q (w 0x186c06582730541 0x1224353832d05b6 0x32e0df86b5091a 0x19dc14783611035) (w 0x210c46c888f065a 0xc440248312832f 0x1efc15c89768093 0x6c64d1874e8353)) (q (w 0x6ce2af888f04f2 0x1c4c035807108ad 0x13fc26c84890916 0xfdc01e41bf89fa) (w 0x964213420395b6 0x83629c877e840f 0x202203bc07d00ed 0x54a03ec88102fe)))) (q (q (q (w 0x1b82135c0610696 0x5bc05180a500be 0x18bc03b8b771752 0x15540fa89b280bf) (w 0x2ddc15d80d300ef 0x5bc5d4862f006e 0x1a4c02f40a384aa 0x33403b405f8c5e)) (q (w 0xdc15d80a300be 0x9543178ba916ee 0x10b44a4403782de 0x30ac43d405f8736) (w 0xa641e1841e80ef 0x1d041b98375060a 0x258c07a40a38dc6 0x134404c40a5944e))) (q (q (w 0x14ac203804708e2 0x58c3a48abd0a52 0x1404351873112e2 0x9ce1a4848483eb) (w 0x110421484090d05 0x2cca143c9490e1e 0x1cc28942a184ca 0x4a444042ab82c6)) (q (w 0xa5c15542b19132 0x136214bc97702c6 0x10a400c83bb0916 0xa2409184e711ee) (w 0xf24267847e8557 0x25243518289051e 0x111422482968573 0x252439886a30882))))) (q (q (q (q (w 0xcbc0eb824c852f 0x3d44ff895b065a 0xaee0698392849b 0x95e1bd82570061) (w 0x36066826b0019 0x28ba066c9450871 0x68a135c99b06d2 0x2ee409a41a381a6)) (q (w 0xd361a884dc8627 0xc21a9c0830061 0x93c0184361805e 0xdee2e2877a849f) (w 0xd1c1d9ca11179d 0x2a2c1778256868f 0xd1c0ca816f00c2 0x3440a940618766))) (q (q (w 0x6540b781931516 0x34603083b3068e 0xd1c030816f02a5 0xe54013873e82a7) (w 0x1c3c0a7842b00a6 0x9fc15f894911be 0x251434988b311ca 0x2740538069087e)) (q (w 0x96c0a980d3020e 0xbe417788e91516 0xa8c0b780d1059a 0x1841d98347032a) (w 0x5bc1a380610172 0x14e1aa8818804f 0xecc01387dd02f2 0x1f140be8052804f)))) (q (q (q (w 0x2912013c3b3004e 0x9e1d9802706aa 0x22a029c4d1086d 0xae2030c3c10d7e) (w 0x257c3a089c113a2 0x27608a82408117 0x26f2053c0730591 0x3d205cc92b1616)) (q (w 0x185437486590656 0x10fc29688410e96 0x1ed42a6853281a3 0x12a427f8337016e) (w 0x19f437984690ea2 0x131c46040b7835a 0x5c00c827c820f 0x54e1c283e8829f))) (q (q (w 0x22620bccac70061 0x234a0bec2b113a6 0x1a5c00941938636 0x1d2c09286e9128e) (w 0x25d20cac3a1122e 0xcbc1b94257887e 0x9f629c810084b7 0x1a7c0b089131309)) (q (w 0x2220b0c9090252 0x24ac4a4883d0602 0x10bc29a81708113 0x4fc25c417187ba) (w 0x4fe489867f0e46 0xb2a13fc1ff0915 0xee400c8043081a 0x25dc41e890d0602)))))))) (q (q (q (q (q (q (q (w 0x232449589490966 0x422165c3351072 0x243449588af1062 0x20f402180190112) (w 0x252418084b912ee 0x49c00941098966 0x251c34b82d314e2 0x220441488890dd2)) (q (w 0xc6c5c9872910d2 0x1b8c009412781be 0x1b1c09286950d46 0x9e453984130d9e) (w 0x2264439888705a6 0x37c09388391192 0x24c36284d88027 0x24ac18081f10772))) (q (q (w 0x2a32049c949121a 0x12ca06fc8a1040e 0xc2093c10914da 0xf9c24541f18b1a) (w 0x58c025805e85df 0x1114390869900e2 0x251c391870d078a 0x1ea4486892b01d6)) (q (w 0xe6c26a80bb12d6 0x7041e086b88097 0x9e4239888685f3 0x305c27d81628637) (w 0x252439886a30f4a 0xd561ef84e8868f 0x29cc1b3c3670eb1 0x1c409289ea86e7)))) (q (q (q (w 0xb5c0e086b5091a 0x21413c8a73058a 0xbcc5a142d78176 0x147c1aa84788743) (w 0x6b419780aa86ab 0x59407583c10916 0x1d2c3748947094e 0x1d843328121024a)) (q (w 0x21d445e87b70896 0x64a1d9c86f104a 0x1c8c1918723027e 0xc8e50f894a8327) (w 0x83a1ddc5811121 0xf141b6420f81da 0xdb649984490736 0xf0e43b89070f85))) (q (q (w 0xf663db88bd0acd 0x1a840dd87c103bd 0xf0c1ec80ed041e 0x1c3c0428a410342) (w 0x2ec4b581210d46 0x2e21e1c7ab1292 0x6dc40d43d9847e 0xf76405881f0d66)) (q (w 0x122c26184d90565 0xf7e0768b928567 0x11e407280eb085d 0xf9604983790f4a) (w 0x3b4412804b10dd 0x23821f4c0ed10ea 0xbba1fcc8b10cd2 0x260c26c80e501d6))))) (q (q (q (q (w 0x207c474884b08e6 0x131c5b289fb03a2 0x5ea0e8c74f098a 0xfa409342ef859a) (w 0x49c1f483f8880f 0xdac0ac880a824f 0x56613c85a50622 0x1ebc1f2814d0449)) (q (w 0x67c4a4873110d2 0x536239879f0f02 0x67c0a680ed06f1 0x11cc3cf87810836) (w 0x2694019414d80ca 0x1e003895c86d7 0x1fa21e3c74d078d 0x21d4412886901ee))) (q (q (w 0x1d3c4bb80ed1646 0x131c25b43e5823a 0x21d425b887e87d3 0xd2424e43f990ee) (w 0xecc43f441f8c52 0x1d3c4358869134a 0x3b40e7886e8767 0x109e33581b4839f)) (q (w 0x21ca214c98511b9 0x209443487e901ee 0x108427640f790ea 0x9343ff44218d06) (w 0x140413c87e50fea 0x1ba42108b79133a 0x292215c0bb010a 0x226446987f30662)))) (q (q (q (w 0xd7407b842b110e 0x26c4351816311e6 0x17540f089490062 0x10ae08e815516ee) (w 0x140423e83b50ff1 0x108438c899d09fa 0xf5c0b182890002 0x38c4d887690d46)) (q (w 0x7844a480ed01d2 0x4740aa8b7712ee 0xcc407a442d81ee 0x226446987f30dd2) (w 0x9f421680bb110e 0x5545bb841d01ee 0x262215cbb90856 0x2e441e84cf00e6))) (q (q (w 0x25c286823f0572 0x222441482c71126 0x4a409187af13a2 0x1a8c14489710562) (w 0x289451d442d9292 0x16fc08087bd1506 0x21a428682b8888b 0x25c44e888891126)) (q (w 0xa3c1f9444b9292 0x237443f88e90792 0xfce4a486a30512 0x1db42a083d111ad) (w 0xf1e1e3874e88e3 0x26c420e842d088a 0xd744a486a303c2 0x2c8c517447d8856)))))) (q (q (q (q (q (w 0x2264469887305aa 0x11f61ae847d110e 0x11cc1da8445179d 0x11f41518bd300fa) (w 0x7844d8842b083a 0x122a1dac03102aa 0x21e423f83e11066 0x2524351828910ea)) (q (w 0x22c1478470888b 0xfcc27e850d088a 0xf5c4b889d10842 0x58c03989770512) (w 0x112c1f9c9490d46 0x17541ae842d12ee 0x7843b483d71362 0xc420e83b504fa))) (q (q (w 0xc45aa86888843 0x27541f0858504ca 0x9f41ff8a83179e 0x7843b4862f083a) (w 0xed4215842102aa 0xb54591886684cb 0x221c5dc827d90e6 0x2f4c1dac89911a6)) (q (w 0x3f2132c26502aa 0x44c08680350186 0x3f62a4814c8187 0x9ba086cbb904ca) (w 0x3a419781d703fe 0x2944ff85a50f6a 0x21bc0c589c1044a 0x220c0f988b91166)))) (q (q (q (w 0x55444a88af1062 0x10d2089c0bb010a 0xf6c21f8723158a 0x240c01487090d3e) (w 0x10ea014c4730252 0xcbc22d44218d6e 0x122c1e080ab094e 0x1d2c03586e90857)) (q (w 0x10fc23083890f6e 0x3ac01480690842 0x2e4c43a882501ca 0x11cc09484c707be) (w 0xf7e39988668053 0x22545dc886f0316 0x20aa210c2651106 0x342216ca8307fe))) (q (q (w 0x161412a85f316ca 0x97c4348893085a 0x2ee41b18869058e 0x4340aa88811126) (w 0x69414088f481a3 0x24841048ac913aa 0xdda0d2c5390f7a 0x97e492843b0b96)) (q (w 0xf92140c2551665 0x2a0c4ea43779772 0xea4140837704e6 0x5541b181a504be) (w 0x97e08684211772 0x184418089a50a4d 0x240a886d901da 0x1640278315001e))))) (q (q (q (q (w 0x10cc11e81fb0422 0x182c0e189bf072a 0x169c32a89d50656 0x189c1f282731506) (w 0x4a412f845d0716 0xd8c0d2874f01a2 0x4342108bb902aa 0x5545e04009876a)) (q (w 0x13e0bf8008801f 0x25841ff8a83129d 0x3042068c04f00b3 0x10e421a8069072a) (w 0x22941e98c1707b6 0x11cc02782b11102 0x994007846117a2 0x4d407681550c5e))) (q (q (w 0x13e00482a31772 0x3c02780d116ed 0x55413280090c5e 0x1b4413882e68013) (w 0x133c4ff844b1636 0x224c43482c7111e 0x22244148a291106 0x13e1478676801f)) (q (w 0xcbc1968045048e 0x25b414682251382 0x21fc47682790f7e 0x34609488dd1096) (w 0x22e04584d10791 0x210c46c86bd031a 0x43600480d110f6 0x11240a8c7fd0e9d)))) (q (q (q (w 0x24068810d034b 0x70e099874e821b 0x22d445c821190de 0x245dc800f021a) (w 0x4360e18872801f 0x3c11ec8d3119e 0x255a007c0091772 0x6ca12fc24908aa)) (q (w 0x6da0d9c87b0d7a 0x3f2132c893058e 0x2ee400780fd883a 0xc565b28264801f) (w 0x2ee4004800f0479 0x22c435400f82fe 0x20b444a89c11772 0x8f644088991136))) (q (q (w 0x8f444c8bb901f9 0x8f6007835081fb 0x3b415184c70669 0x3f4151823d026a) (w 0x3e0078899114a 0x21ec045c08b1381 0x210c44788b51772 0x2447688cf11b2)) (q (w 0x112405185e481fb 0x133c14a82e68147 0x112c4ff8b1b0da2 0x224c41488890cd2) (w 0x21fa11ec2c710d2 0x11240a883358e66 0x3f45dc823d1382 0x8f639989c082a3))))))) (q (q (w 0x2ee40a8886f1106 0x54408688d282a3 0x223a07ec0fd1772 0x2ee4004810d862a) (w 0x1ccc594816082a3 0x24476887b0d7a 0x5860a8800f1772 0x2ee418ac23d10fd)) (w 0x37782a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,69823804938906642385535142),(4,74962293187201910412099615),(5,9187564034978701901902),(6,54407860709329341582041233),(7,74961924193759347010854943),(9,36225357568351563639451569706118668313),(14,119309226369078),(16,8080196385067437056042),(17,1058472916629209118),(18,14161666199),(19,15704342561),(20,328066599177873777590990599947744211894303),(21,36572404385814731508932630),(22,106394327382977051152007200),(23,132505044115601),(24,174),(25,1080977172481114166),(27,72846451466283398330564641),(28,930967483754975380807849967688),(29,136903694680245),(30,1058466322848497798),(31,16174686353),(36,1414163272303001611),(37,2332732150294427396269865938714655),(39,2028377149487147582856308617043978),(40,914318695823736971),(41,61146942257474661218891842470801997904),(42,1085496716705767610),(43,1035942277397676171),(44,596756922039452861301821161536),(46,111829881547431942942285874),(47,463918595677175822),(48,32038157726939636452900870),(50,1491030),(51,136905372663886),(54,1121515066619011186),(59,8855274924974552252467),(60,16617175579601525328585055278362517532),(61,16174653495),(62,864793393640194081),(63,1040445877024596103),(64,16617195866965004942089304557700136966),(66,3547447),(67,16711647413),(68,3247018813573319352342),(69,2454419177555686444891673930760223),(71,103367400792108542871592982),(72,1085496717511106767),(73,284757040333796326963105349664),(74,136904365981810),(75,35737886392352),(76,247613398103517339262421909510),(77,517972787999858726),(78,986336702744453142),(79,32989308600346),(80,371),(81,560846487607681651635397153485181340106784),(82,299616248522722925113529073690),(83,123615579906890551015989263),(84,131956093378672),(85,7870367244415686452791706793541649),(86,1121528809910419486),(87,1121523315305160857),(90,2312449737668424247267662166745110),(91,1247025065784764921687463596482370022770754152382856347098208820068386),(92,8892123343588780605472),(93,432),(94,8855365002469422858298),(95,55497297295264351977437296352259489815),(96,9187564043225642967215),(97,4381522940702642279827198088216721),(98,136899600736370),(99,8006805772276635861106),(100,1044962122311278798),(101,312047499297970129331924029042210458677167662586478598),(102,954876934013198478),(103,66196658576711426468036742),(104,337599988517140191465862210370610561024031),(106,8855364996969582485558),(107,132505849405495),(109,1058466322848489614),(110,8043600154838469697559),(111,616563962704912443743230885952),(112,75259838525024071626186777),(120,9187518993483393589420),(122,11806461178467179749408),(123,8043618185734082969631),(124,26599578134329821912891414),(125,1657386792527913033),(126,5030609575897822203174967469932575),(128,1085496717980942542),(129,465522895143708307142464802077541291606022),(130,11806208973589243486237),(131,128650981490777),(132,7600454922966447415318),(133,7859263322892843270280),(134,614090802119112987995527397408),(135,1058466322915647630),(136,62129386946608),(137,2765610945138876804894737416507941126517555231),(139,16617236426830032391763301351223943183),(142,981886983817388059),(143,1585329197416120397),(147,39881505337842624211369948195810705439),(149,517963990765641781),(151,3813583975953095399874167421898407295639011343),(152,116009685147786),(153,4464621020428722692128),(154,12214255649),(157,2292159901028889030869387816869922),(158,1080984320984899696),(159,1042382087327481035551121268758),(160,2028466291749552971558727704526862),(161,13355924648407215857675),(162,70730646814484620961644594),(164,16711041113),(165,47834259308566),(166,4422025862301046316902538906173471),(167,517972787932028935),(168,5030609575897305667252784915021855),(169,12175256455500754657290),(171,72846451394196110498521120),(172,52176093448425660340653438063232688143),(175,1657386792527601681),(176,41210753645750728026346501350501908511),(177,1288047087694594062),(178,1288047087694561294),(179,856757880895007686586643243027),(180,102266796662930),(181,277331515976455218006417620998),(182,1116992773347090489),(184,2194618929131117547133707317349356692469336431889643290630),(185,594269254159224484082668666898),(187,1099010814928109774),(188,136904701427881),(189,508942495779119121),(190,539799892430474062016878739487),(192,12765628834750780792858),(193,1085466478122352670),(194,72543186917134474973069424),(195,1085496718316494962),(197,9150512907648506642489),(198,39881261899389527615064919489227513878),(200,123616834470152191827386402),(201,8539508527290380033782078744485910),(202,1115157053776664535295216102084279372641148950),(203,326701980344701923074022205257883479891978),(204,1414190210337841178),(207,203417369329699),(208,1612415116274950179),(209,7859020125214430339211),(210,837736058728341536),(211,846820507706706249576388157522),(212,18136064266755552825303066),(213,127008761258150),(214,14905419600110310195234),(215,36574175408367542557081632),(216,56217116895141981537427482),(217,41210936187437160891695582046973067295),(218,93702598165047054264844328),(219,4464621020978478514208),(223,152463117617017165790162741837097605390342),(224,1324114368224616454),(225,6862733793101634527264),(226,544999334170386520),(228,1116998272919207993),(229,891425031574052344718489354278),(231,4766908536861892264854642502131735),(232,3858418243584369850067420343284020454972137504),(233,16175161405),(234,616528899539132577154924429334),(237,1085496717980950733),(238,129207784661197),(239,136127403725285994049282505562781470867474),(240,3408064),(242,1612345298024603689),(243,517967839459205205),(244,75264635367613154807398598),(245,8596691693488277028881),(246,9150449799522517778464),(248,136905372598441),(249,8043708259925788049435),(250,39187862002565851576460728263712332121499156758534),(251,614090803631881119930512515220),(252,199018785882147),(256,1751932143837470730),(257,129207314809039),(259,797233351043711040),(260,1058470171138973835),(261,35737819283481),(262,71032915243979706371031154),(263,93695994163116321102151711),(264,510087517951348594027893628960),(265,65893320177534707198853134),(272,856725236208822013031818412063),(273,96722957958226299228446752),(274,409860003831472142),(275,1085473075192119329),(276,1121528813870252205),(277,16711524466),(278,421969577030705656456758333513648002187274),(279,8707655931444491165841),(281,71335294263840300300902575),(283,1085497266461343889),(284,1121523864255914168),(286,6862598655425328185375),(288,986372986695770134),(290,58830449360938),(294,3568541202006726980070526151502835983642263568),(295,7084360469554777956385),(297,886437612163876186140134916160),(299,596758430023418982762189094944),(301,11806208973588706730016),(302,66526628151328),(303,15200662114418351669265),(304,113647624244424871515144248),(305,16711876722),(306,5030513006902465587042707250298912),(307,63228495937586),(309,34759015656392787813941270),(311,1115125743146102711470055765401584230054576134),(313,132504574402717),(315,111230362950551619314262095),(318,539796867717735691025729716255),(319,117571983826490480880926726),(320,1085494517749375145),(321,11584848044704326213661),(322,1040445326933483655),(323,43435876941838),(324,10551947481160811274251),(325,14351832620417824284678),(326,2028436574538595664740951072702495),(327,14351814606019314769930),(329,936862535436583047),(331,19109680905698101652654307808546906138),(334,846816880043695580120248672326),(336,1085494517749325969),(337,704545),(339,1012665177679282912195445588002),(340,69520318695538267999698986),(341,3724613747799608054975243769990684050920300571),(342,1085497266796888209),(343,1585317651671523360),(344,8043645209524696244251),(345,3925084979188433776821560622409946544000286726),(347,767579045237236939775961128998),(348,164713282785576419195440857789105092943895),(349,918844285683703957),(350,14942268070955837972498),(351,544997684231725112),(353,8782716688776668839248514517295126),(355,9150449853955188408377),(356,15089702383366206349318),(357,65890700316498841330507798),(363,164715775311175016414308909852840652062726),(364,33801217360022313011377338762068873468206637219874),(366,16712040629),(368,1121520566660702322),(369,2028399433919380983149711151349784),(370,2434136759790973803798492227059736),(371,18777373906752778862311267744736485410),(372,14942272545964605792262),(373,1787947744971800582),(374,1058459725644046478),(375,833228057832841233),(376,66526359715872),(378,127008157278374),(379,7600923335263932358715),(380,30829084315358019092299782),(381,1121508469750571122),(382,8523382166934332252302),(383,276899573906752815849960767651231372273272173514473504),(384,3514711),(385,3449203),(386,1585329197147611168),(391,1855545174051389472),(393,442401),(394,614074481251316021423889448991),(396,134152633868434),(397,65893319875754501448589363),(398,104576326593708772664172570),(399,129207314784371),(400,1639371844329545772),(401,8892389084009711517726),(402,921139219294373828201833463858),(403,132504909906065),(404,819754099772031030),(410,9150422830154239959063),(411,247606446115881701997610811420),(413,277330306866190676790396420130),(414,12214255646),(415,6715326495140392427574),(416,896316387310886943),(417,9187564043223227007144),(418,9003074059749117288594),(419,156547502900490542402913964823707813822470),(422,7084387457061372788762),(423,321),(424,1499200),(425,13892722831),(426,8276079805139522449503281249665057),(427,481935193277063238),(428,981886975428763675),(429,856717076402198422209696505882),(431,916146359274931756155043266610),(432,16174932113),(434,136905372819570),(435,6368961373795884011951493940174897),(437,1117024662809133110),(438,32156849903345165088026223914452236448469449179167),(439,112443752355270242096021554),(440,1441187618913452064),(441,52178486666293329288804682820804288534),(442,1441187618644951072),(443,41210753645750728026382530147520872479),(444,2332729671694228797331117286088726),(445,136904969920626),(446,113652235457531251960594505),(447,55497419007054343473973257905663180870),(448,31608697296444705490859237808514012121835503763462),(449,29922832695026112912244742),(452,1585333595127021600),(453,132505379938511),(454,1117025214175772877),(464,75263602079690012673384598),(465,12027664488512367419398),(466,12027736546106405347334),(467,12027736550504451858438),(469,1058472920589369458),(470,503637843795665278203456558679590902759458),(472,579425458704447166655320440862),(473,41210246521135941155586848687265153055),(477,9187564043225038971025),(478,1121525515335155826),(480,1823976541990764550),(481,38219483505848383462619326385842552863),(482,1504253408134668358),(483,470998320466051795553928791458663744397338),(486,549957784193497929607120731413282958934050),(488,901329760518984575620118863948),(490,846853145309220564801958363154),(491,1630431714076123171),(492,8891875627465185828896),(494,614090802119094960404421672990),(495,56217448954553006897233951),(498,8043618185734082789407),(499,12765628834200420605963),(500,36574212409954727765925920),(501,12175328513094859710474),(502,886437612163849164542370693178),(505,4036905872940675771275072449194129428893130778),(506,2028456387322359838346022978994186),(508,614087779435304772843621236768),(509,16643981342),(510,86871082803233),(511,12147990642),(512,8634062631376522936435),(515,38219483505852614703060040131673325599),(517,1639371844329496620),(519,1630361895557537869),(521,16926990841650492131721238),(523,1080969474289303585),(525,203424281813093),(527,1085496714960543858),(530,145657469609199642671983077534381105168402),(531,51509653890049997393332488773183012898),(532,206724829847640),(533,435581536260639390488881671462789463490566),(535,1841990940500246534),(536,9187564043223428407410),(539,61146942257474661218891842470466420808),(545,30226576990133590396829724),(547,1080977172481056822),(549,41209840848156351547838317052777717783),(550,4381461043096104420541146531512456),(561,1787984033285242952),(562,1121528814205804689),(564,1824012830304206920),(572,1837523629521952844),(573,12470404365078758055954),(575,1747451636638908488),(576,120410819158130),(577,1837523629186318408),(578,132504574460085),(579,120410684416114),(581,1751918947952836614),(582,1769933346462318598),(594,4021867640762111950892),(596,1837523629790265373),(597,3948067152569081397327),(599,14942272559708702466054),(602,1540279456911474758),(605,1540279456911376406),(606,1540278906820018198),(609,23575307942155871548686342),(612,279804675123404139547209375778),(614,8276094658303894024842268803063837),(618,463919145969901590),(619,1950076232918024206),(620,1747451637243011144),(621,113813212414094),(622,58035302350015978734583834),(623,28723126303),(629,104575441104955036557066263),(631,1558295504352788506),(637,262466865186225991416331493382),(646,1585333594590093344),(647,35738154893343),(648,72542633438249964670287902),(650,13577348635934797389872),(651,12322888959833724805134),(652,26599578080272879938953242),(653,936862535235526801),(657,1058472370229600461),(658,193520221225040),(659,1540347076943732806),(662,193519952724000),(665,194620672491619),(667,14698496147),(668,129208120270962),(669,15705358563),(670,15436898419),(671,15705333875),(686,136904768422002),(687,8855419042361449373723),(696,1540278906819895321),(702,1116991675178483832),(703,950361788171845811),(708,1058466323519627468),(711,1085481323140030609),(712,9187451442788792991913),(713,16712007861),(714,9150670557827942711496),(715,105563317084184),(718,30225285546889652440727562),(722,517946396431958042),(724,1585333595462623264),(734,1639371844329504812),(737,8670987648569691291822),(740,14564303000),(744,63779392733266),(745,16376045725),(751,1657386792527921232),(752,1657386792527921200),(753,1657386792527724592),(755,1121528814138654798),(756,1085495067438088337),(758,50582836731921),(762,1058466323251191922),(772,132506923434160),(777,1058472916428152946),(782,1630361895557636173),(783,1675405039931916340),(784,16712114290),(785,136905641074802),(786,120410818887794),(787,16443416690),(788,16443154546),(791,105563720646689),(798,1693419988130267224),(799,1693419988130267192),(801,1693419987324829752),(802,15772434605),(803,105555331112985),(808,32040223802813787805122570),(816,100066162573335),(817,544997684231733304),(819,544983937785987104),(820,62128313196576),(822,10552357295532762456090),(827,14315123789751604543522),(830,15089887040847405711394),(831,3449143),(832,3481969),(833,6174670880),(834,3547451),(835,7084369466306188484638),(836,1044962122311000233),(839,13208413748962376736809),(840,3186967),(841,132505379938449),(844,2332724718724998253256490438705158),(846,132506654916777),(849,3514655),(850,8634058125027579117706),(851,14499591230488700059682),(853,14794739135668052885538),(855,1116998271308333089),(856,136903694680178),(857,9150449851754554531870),(861,111229698818183583326920775),(862,9150666030035837517881),(864,1121528264047395029),(867,3383607),(868,9150666037728257966112),(870,247614002861602096447494873094),(872,30790016974870),(873,1085496717980680366),(874,3383611),(875,3416379),(877,8855301933380122583070),(879,247606446115877198397983440924),(880,7084261373319203307553),(884,3547457),(885,3219787),(888,3285353),(892,3318109),(896,113812742193227),(897,711652309847171095),(899,4464634540574997348384),(900,3246987262537337356302),(903,3514703),(909,1080944184179867760),(912,12618036865563303231567),(915,284753715308100463677694885914),(917,8523382166934332694682),(918,8486322015906839584791),(920,3514715),(921,102258272624663),(925,1116972981198831736),(929,1121523315976560841),(931,9150670557278186627245),(932,12765561280205473407007),(934,10551929453568162258970),(935,1523798),(937,9150666051479267770566),(938,1080966170586767418),(941,777474102996887604790609461278),(948,3416427),(954,396364600662482975),(956,9187564043226314383566),(957,16712040562),(958,1085497268072161425),(960,3416435),(968,6641625099887354978334),(970,136355616759923),(973,435807790716356108556700885127),(974,11806208973589243494429),(975,416),(976,111829918476942290041921591),(977,72542633438249964938723358),(978,50032946708506),(982,4243215057748501389391),(983,8043618185727237677083),(984,1121515066552057970),(986,11437499272096421175334),(989,9150449851753615007760),(990,1085496718316134569),(991,32989308665882),(1004,59485062437019639940397353020015870024),(1007,8634112156672665083962),(1008,12617969311018801094687),(1015,8634112154473641828406),(1016,33853944681719847509622818),(1022,66526292607008),(1025,13892706439),(1038,105564860842038),(1041,986400482003206258),(1043,819735405792378934),(1045,837768498281513018),(1049,409868250168680467),(1050,1085494517279613073),(1054,17594266599438),(1055,1585317102519705677),(1058,7505387883296789250697935456788507),(1062,104576326557677776622018591),(1064,100949475293838794884833294),(1067,7505070978810781734718419558088734),(1070,128108541304966),(1073,106394327428013047157358624),(1074,9187564043226314293421),(1075,19647221536770239666315286),(1080,517972787932512298),(1115,16711647346),(1117,109412029908202684592807978),(1119,569507430025697917324937658382),(1122,9150512881256066441231),(1123,9150404801458388541468),(1128,100059249369111),(1133,136903291977842),(1144,1639370194860736556),(1145,10551893412126692425745),(1146,124256962101362),(1148,1504264403250921542),(1149,196819561537571),(1151,113813011112078),(1152,132506923376816),(1154,792729752825061391),(1157,708176663915671796788658446358),(1158,6174736416),(1159,932357836364963985),(1160,86441553801713007995387935),(1161,3449209),(1163,3246987262537337356310),(1165,8855274911783164182555),(1171,66528238829624),(1172,136355281272947),(1173,5906235424),(1174,12618090908207934595091),(1175,111230030553349177867632670),(1177,1585329197416046624),(1179,10551929453568162258958),(1180,62128581705807),(1181,129207314825423),(1182,1657386792527921231),(1183,977397681265098894),(1186,116562259992721),(1187,3547423),(1188,428),(1189,810742502202261534),(1190,292766964819165209),(1191,864790096045736000),(1192,932355637073027214),(1193,481935743771099215),(1194,9187564043225643262066),(1196,120407060537458),(1197,11437526296992653131814),(1199,413),(1202,132506923630800),(1203,931039717331005828323848421448),(1204,132506923581642),(1205,420),(1206,32438948806682),(1208,3514721),(1209,2892097),(1211,17594266632214),(1212,120410751975539),(1213,9187564036628237844594),(1214,1035941176878358592),(1216,136904365719666),(1217,3394610784961363705887),(1219,11806208971389213605905),(1220,120410416455834),(1221,355801964828868625),(1223,1058473471284396146),(1224,931005871798895159290219675704),(1225,1999021),(1226,16926990787607296603275286),(1229,517946946456313882),(1233,26296202859679909463449626),(1234,136351656386614),(1239,35738087718941),(1241,132506923630768),(1242,136904768684146),(1243,112443752355270242096283730),(1246,66527433523256),(1248,409860003831472150),(1249,1053962723623813234),(1250,13208413754460270542886),(1252,129207314391179),(1253,8633787858466026315806),(1254,1121525511442636914),(1255,132505111175335),(1256,1585317101915709472),(1257,517964540790104090),(1258,981883686357368946),(1260,117112015798416),(1261,35738154827808),(1264,252569993078367505851036745734),(1265,7084382987553988771984),(1266,3039543),(1267,120410416455795),(1268,113812741693455),(1269,17044175241230),(1271,1121495274805854322),(1273,517973337956999210),(1274,129207314800794),(1275,16617195854583186365523331486006263823),(1276,9150639008432972570679),(1278,108203325485551235583762470),(1279,544971292731113504),(1280,8892141388778314014750),(1281,1058466322848465038),(1282,8892393606303452627088),(1283,1121498023584948377),(1285,132506923581610),(1287,1998909),(1288,159),(1289,16376537323),(1290,113813010128967),(1291,579425458704555253046377447483),(1292,111830102944390724457275474),(1293,8043618171435868438560),(1294,12064621012759039246370),(1295,16175161525),(1297,1540213),(1299,11585073225236054728730),(1300,8855364999164310536224),(1302,1540205),(1307,16711852220),(1308,16174776493),(1309,124806650757288),(1310,13208413754460270772294),(1311,103915124400186),(1312,3449191),(1315,9187527987483609186358),(1317,8634112159971199967296),(1319,136903694032953),(1323,7302553858654636807934968194465862),(1324,1121523315976298665),(1326,119310837670022),(1330,136903225057464),(1332,1058466322915647686),(1337,11437499272096421175318),(1338,2028466291749516060052333485178886),(1344,1053962723422486732),(1345,16174653597),(1350,1121528813870252208),(1352,132507057684680),(1356,10551803340134145040406),(1357,136901546647641),(1359,15772000413),(1360,129207784562893),(1364,11437373169657520209951),(1365,16376537293),(1367,132505379864764),(1370,75264524642109965081100456),(1377,114363102478471),(1380,1040455772629491847),(1384,8670956117324985655441),(1388,299611715936460189829264105478),(1392,1121530463808970936),(1394,129206509478058),(1395,12322934004626561294410),(1399,136903694655641),(1401,792729752825872427),(1405,96768433111182),(1411,1085496718316142761),(1414,1085496718316085393),(1420,136904768413877),(1421,35738154893344),(1423,136905641001160),(1424,1121528813870317752),(1425,981884780364947479),(1428,136355548889177),(1430,779210707002671249),(1433,1085494517749383337),(1435,134156526633164),(1436,1121528264315805900),(1437,14698496027),(1438,136905037021384),(1448,13872496536164938293303),(1449,16175161532),(1453,16644497528),(1455,74960116241692341310070841),(1457,1121530463137374361),(1458,136351924822074),(1460,14698102859),(1462,111829881506892948957519927),(1463,75263602025646816876478609),(1465,41210449345230768672792641907717226632),(1466,9187500967539676381337),(1467,105563720744993),(1470,12618550336945597931607),(1471,1121528813870252237),(1474,105563317084191),(1476,7084400999203316408384),(1485,136903761952921),(1489,1585329197147217937),(1490,12322934004626561294350),(1492,105563720712225),(1494,130306826453197),(1495,55616380669045303061651592),(1496,48362825755862776908226697),(1497,12483240025),(1498,779209057533894801),(1500,183),(1502,86871888109601),(1503,1121528264315732168),(1504,927847086958428193),(1505,1035933478015516705),(1511,1053947876525031457),(1513,981890282486972449),(1515,193),(1516,62870636635070971071570060),(1517,1080983771161509969),(1518,1080977170870444062),(1522,8892168412026620747834),(1525,187),(1535,10551803340134145040398),(1539,66526628208720),(1545,284752505349182113926925770781),(1547,12765664862997775466522),(1548,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec5d7818f1761 0x270407b825f01b2 0x5b416a82cd12be 0x2ee416a88270c26) (w 0x2b241bb816102a2 0x3c29c80fd0412 0x8264d281b681fb 0x9b44c7891304c1)) (q (w 0x24444d181b90d3e 0x14e41048733132a 0xc2130c74f0252 0x5841bb826101fa) (w 0x3f65dc800f02a2 0x39424182a70849 0x27043d284fd08a2 0x209443c89830ffa))) (q (q (w 0xb5416d82df10ea 0x3b44e042618252 0xc543a782610412 0x54407e8bb902c2) (w 0x236046818481fb 0x3f4443827d11a5 0x5461a880fd9772 0x22040a8823d10d5)) (q (w 0x5fc07ec0fd1132 0x6ac15d81f682a3 0x5861d58539131e 0x56c03883f50975) (w 0x20fc29284fd0282 0x257c3a08449098e 0x2524180873102ce 0x225415180bb128e)))) (q (q (q (w 0x228444c889b105a 0x3f40a888a50012 0x1a44a887528283 0x3b40c2c9eb0682) (w 0x18bc2638bb9026a 0xac400781550a72 0xa8c0a888a50012 0x142004c14101fa)) (q (w 0x136c4a2840301a6 0xd04034843b087a 0xd4409a80ed13d6 0x5bc5d4862f098e) (w 0x24151815516ee 0x54415888a50282 0x128427a400981fa 0x1e5448083931426))) (q (q (w 0x25c50f8b5e801f 0x8fc5dc87bd04a2 0xd8c3ca85bf140a 0x6d2028cbb902aa) (w 0x34e35c83cd13ca 0x287c5f28b071055 0x2ee4004886901ae 0x1ef42be40fd80a2)) (q (w 0x35e43f80d70062 0x10fc2b689a50e0d 0xc412c86091366 0x13d408a80d7014a) (w 0x196c30a84a10656 0x1df41c98a13143e 0x14407e87950b7e 0xaf2028c0091772))))) (q (q (q (q (w 0x180c16080d30162 0x24f431a80b7052a 0x1e041218247094a 0x13442678777010a) (w 0x9743fe89ff1636 0x9944af80bb03c2 0x112444988291112 0x15245dc82c710d2)) (q (w 0x220c2cc800909c2 0x28a052c051111e 0xcb458d40a38eee 0x1a143c08367075a) (w 0x2ec0f08243048e 0x21fc4768279051a 0x99a05bc8dd1096 0x4416487510a66))) (q (q (w 0x13d44e4846b0e36 0x16640aa81151236 0x1af40d880a91086 0x1524004807710f6) (w 0x8441286a68153 0x1cc1d386510df6 0x110c14383c500e2 0x18d458d8105065a)) (q (w 0x129449e85430c76 0x1ddc3878243048e 0x134426781af0dc6 0x1a0c4af89490ffa) (w 0x2dc05484490cd2 0x166427085491772 0x29605280510012 0x2a6018835d0421)))) (q (q (q (w 0x14405288b51172 0xcb4123842680a3 0x61c00440a5865e 0x24aa069c051016f) (w 0x34c447844916ca 0x1c4039826e81af 0xa3441e8243048e 0x1b8c12d80a281fb)) (q (w 0x21fc07e88ec8147 0x2220a0c8dd1096 0x73c3a78141098e 0x240698bb90e9e) (w 0x22d2044c0d700a2 0x22445c80b70152 0x244101405180a2 0xc4142803c8113))) (q (q (w 0x3b409f409187ee 0x2404880508153 0x2de2df892880a3 0x1d3c26380ed0211) (w 0x22941a880d390d6 0x285428c40d780a2 0x3b427b8115122e 0x2ee4435874f098e)) (q (w 0x35c1fb8051114a 0xb3404b40518012 0x4fe0bf805081af 0x25e401280350215) (w 0xf61fb893b007a 0x14e40e681dd02c1 0x71c47a8b728217 0xeac0b0844d0262)))))) (q (q (q (q (q (w 0x42c106853903ba 0x2a0c586894e8217 0x5545bb862f143e 0xb5a098c051027e) (w 0x1dd43f0839d08ee 0xd4409a814181da 0x152444a89490602 0xa8c2638881105a)) (q (w 0xf4028813f114a 0x18bc5d4816f0012 0x42a01ec15500a2 0x256437080350262) (w 0x2ddc0b780091392 0x1440aa862f1752 0x112412e4035807a 0xf64418893111e))) (q (q (w 0x21fc3ff82790505 0x108c5ff40519126 0x12d40c582c7118e 0x1d3c3fe84c70cce) (w 0x1443ca8a8108d6 0x252418086a30012 0xd45dc80bb0d0a 0x119c0c780c28217)) (q (w 0x5b45af823f1666 0xcac58d89db059a 0x127c25082730cb2 0x2a04200838f0946) (w 0x2ee408587951506 0x30e01a800902aa 0x42e476873301f9 0x212c45c889310fe)))) (q (q (q (w 0x2d94514413191ba 0xcb40eb8426827f 0x27fc07a87b5065e 0x236443d86bd00ee) (w 0x19fc4af86e31086 0x1aec1e2415192d6 0x151449e41618822 0x6940a8416d8a86)) (q (w 0x9e405241878a92 0x62c437850f06ea 0x1b8c0c388af1062 0x5444b5867f12be) (w 0x29407a41518a92 0x4c40a8813e814b 0x30e0bf80c31772 0x1d3c23584c70fc1))) (q (q (w 0xc0400487951502 0x22941a8886b1292 0x1c41474131806a 0x110c23f8bff1532) (w 0x24cc267816102a3 0x21ac09888a10cd2 0x24270850d06a2 0x220444d882d0a7e)) (q (w 0x1ddc3a08895114a 0x252438786a312be 0x502098c0350186 0x50615189490602) (w 0x131c0a083510269 0x229444a81310546 0x1524061882d1102 0x4c60fe83108187))))) (q (q (q (q (w 0x5c168826f065e 0x1d3449b8aa9024a 0x19fc342874f041e 0x25ac05d82790d46) (w 0x23a45dc887f1292 0xd446e884b1126 0x86c30c833a826b 0x27fc07a8927137a)) (q (w 0x2d9443482c71256 0x259a0a0c5491052 0x18543af8273076e 0x196435387e916be) (w 0xcac19783311472 0xb7c41284290baa 0x2b24067418785b6 0x160c5af8393090a))) (q (q (w 0x8fc2f885f30b9a 0x1524140818713b6 0x257c3c980030a7e 0xc43338795003a) (w 0x131c05487fd087e 0x2ee40a0896b0e9e 0x175409a80bb0dd2 0x33e06180350012)) (q (w 0x110c1ca846f0969 0x10fc22884290876 0x1ff42d484c7061e 0xc044af87930e82) (w 0xe9425e41359292 0x90437e846b098a 0x5c08a82c909ea 0x3b4107874d126e)))) (q (q (q (w 0xc04351884b10fe 0x5064b5867f1292 0x123c26489af0269 0x131c21484e105fa) (w 0xd4c3fe895f0f26 0x82412f82db0f6e 0x131c054882510f6 0x4340a0895f12d6)) (q (w 0x1524067874f1772 0x5fc061841d0012 0x83c0dc856a8153 0x2145dc886b0682) (w 0x22943a780bb098e 0xd429f80a91102 0xcc40d481048153 0x30e4af86e30236))) (q (q (w 0xc441a83271045 0x1d3449b8115118a 0xa34351823f0e9e 0x237405480091292) (w 0x224c0aa86af1096 0x42c45c8bb910fe 0x1abc42588dd1172 0x2ee443f889302aa)) (q (w 0x416061887e819f 0x1c7426283a507a9 0x48416482410dfa 0x3b43a68011022a) (w 0xc044ac874f0e76 0x4143ff89490d46 0x21fc067841d0006 0x212c35788931772))))))) (q (q (q (q (q (q (w 0x2a4270854902aa 0xc9c54040cf8012 0x42e0748164820b 0x96441a83270725) (w 0x199c16a82db0766 0x2ee43a784c71386 0x2405480cf006a 0xae076802a821b)) (q (w 0x2ee40aa810d06c5 0xdaa09ac13f021b 0x33c09a874f0056 0x4360bf810d1772) (w 0x199a04ec09d12ed 0x33c09acb65058e 0x18a45af413f9772 0x50632d86590b9a))) (q (q (w 0xcac212828b0155 0xb7c16d82810282 0x10fc41288790f6e 0x199c21480e501d6) (w 0x131c04e87fd0056 0x257c37187930e9e 0xd41b1813f005e 0x2ee408680cf02aa)) (q (w 0x2aba015c0090152 0xbe19586590c4e 0x1fa424784c9135d 0x209c041895905fa) (w 0x10fc3db807f0062 0x824178825f05b6 0x21d4412887b12be 0x131c015800310d2)))) (q (q (q (w 0x2a40868bb90e9e 0x272015c0cf0012 0xac03fc0ed098e 0x5fc00480cf0e9e) (w 0x412067c3510057 0x25da082c36304b2 0x10ba053c83d014e 0x43605380e901c6)) (q (w 0x1f8423581050c5d 0x131c4a4830110d6 0x55406780d30546 0xac4528009006a) (w 0x2a042028442827f 0x4fc45089390926 0x1f843ba846b072e 0x34c1518175098e))) (q (q (w 0x138444a89490602 0xd4452889b0012 0x34e01580cf10d6 0x21ac452807f0e9d) (w 0x1fe004802b019e 0x189431385b30689 0x1a429782fd0b3e 0x13cc4f5818507b6)) (q (w 0x2427a8115026e 0x7843b480ed113e 0x252418087e108d6 0x229415184c700b2) (w 0x1fc5bb862f10d6 0x2a401580cf01a6 0x130a004c155006a 0x220a015c0430166))))) (q (q (q (q (w 0x21a202cc8870442 0x1ebc1f9407f9772 0x1fc5dc887310de 0x25240f087310ed2) (w 0x1754004853d0202 0x2ce1ae88688153 0x33e29e835d0da5 0xcac27a8115013d)) (q (w 0x2dc509865b0942 0x1b4c50581fb0166 0x2a4004853d0b7e 0xb7c18684248167) (w 0xcac2d9850f13e6 0x9d430a86590caa 0x11ac30285ff04f6 0x209443c87ef1502))) (q (q (w 0x2ee443b887510fe 0x2cc4b5830300fe 0x1fe00480a90f2a 0x1fc449834f0445) (w 0x284c30a80208153 0x282c08081fb0152 0x8603f80090a7a 0x6743f987f50115)) (q (w 0x289c2d280c305ee 0xad408e805900a2 0x2ec34289490e62 0x1b4410a86de80a3) (w 0x27fc07a88bb0d1e 0xb1c44587df0896 0x20a44418893111a 0x1b8c15a88871112)))) (q (q (q (w 0x1da44b58a4112be 0x1440a3800903c2 0x1cc409483f280a3 0xa1c0a840599292) (w 0x143430b806f0bda 0x234c465835f049a 0xad402c88391192 0x1a8c4af87410dc6)) (q (w 0x25ac181867f1292 0x44c456405984f2 0xad4028805900df 0x16600481e10ed2) (w 0x19f423484a9055d 0x1802045c333035a 0x22c19b8619052a 0x199c347821b099e))) (q (q (w 0x1f7c4ff80f50a1a 0x220c44982c71116 0x1b8c15a88891052 0xc0c520895f0e82) (w 0x14c447140a992d6 0xcac58d80f513f2 0x181430186150cb2 0x257c3718a8108d6)) (q (w 0x2a413c896b0606 0x1fc01080590f2a 0x55a010c5d50012 0x33c434807f8462) (w 0x14f43698a0b1126 0xa43a740a98012 0x25a41fb887f10e6 0x1d3a014c0cf0a7a)))))) (q (q (q (q (q (w 0x282c0fd81290e4e 0x2ce29e896907b6 0xa4059807f11a5 0x282c4b483f70152) (w 0x84004853d0da6 0x224c5dc81348053 0x167c419816a80ff 0x27041128015048a)) (q (w 0x10fc0e8892a8153 0x1da405483db0872 0x1e9403486a30e62 0x8944a4853103c2) (w 0x234c47188e90252 0x1754004815511ba 0x15442718a188167 0x10fc1ca825d05e2))) (q (q (w 0x2a41ed8439087a 0x1e9452083030ed2 0x84c034896b03c2 0x21cc3d788790fde) (w 0x5540598bb910ee 0xa401085d50012 0x2bcc01840a980fe 0xf7a05bc5a500d2)) (q (w 0xa401080b305aa 0x295a054c07f0152 0x1d74382839502a6 0x11c24582eb087a) (w 0x58c07580e500d2 0xf6c3a78b3b12ee 0x2374270841d0baa 0x29044a486a31096)))) (q (q (q (w 0xbfc43f40b392d6 0x167c5ad81fd0b66 0xc0c3b480b3048a 0x14c44b581e11482) (w 0x237442588e311d2 0x21e2059c5d50012 0x21c41d240cf9772 0x141c0fe84b5070e)) (q (w 0x1cd433b86fd08d6 0x46c14582c909ea 0x168a069c4e1022a 0xcbc3f8867704fe) (w 0x3ac07280d3084a 0x199c04e82db05be 0x131c2d4840d0852 0x17540fc874f0ffa))) (q (q (w 0x257c3c98741083a 0x33e06789490602 0x2b0c29b8bb9104d 0xf6c3a787fd087e) (w 0x1d3a067c003019e 0x9e416a80d39552 0x78433f8769019e 0x1fc05480b312d6)) (q (w 0x2112010c0210052 0x1864173402988d6 0x27fc07a8991099e 0x2a643482c704ca) (w 0x257c37187931772 0x20a4449888f110e 0x2ce01080091112 0x10da067cbb910fd))))) (q (q (q (q (w 0x24cc28684cf0892 0x21bc43a803310f6 0x33c018835d10ee 0x257c3bb87410042) (w 0x34445c40cf8012 0x5b433b40d191a6 0x5540f9855f0516 0x58c48285a48227)) (q (w 0x66c00d81d70226 0x219c196832f0372 0xb5407a895b047e 0x9e401880d113fe) (w 0x1b8c01080cf056a 0x2524351895f0eee 0xd1a067c96b0cfe 0xcbc030411381ca))) (q (q (w 0x16944cd80e3008a 0x89400a8bb910fe 0x212c469890b0252 0x4764a486a302aa) (w 0x17f42fd837d0fb1 0x1d24277896d09fa 0x257c3c98047008a 0x25ac52089490e62)) (q (w 0x1a2c37583ea826b 0x4d426180751066 0x1e9412f80150226 0x21ec2b782251382) (w 0x21d441288730f5e 0x1d6004895f10ee 0x4a414588c90ced 0x44c05b81628227)))) (q (q (q (w 0x6e40cd801b03ae 0x8fc433832d065e 0x27fc16a80f512b6 0x4745dc807504f2) (w 0x2524351895f0dc6 0x1d620e896b0cfe 0x2134072840909f5 0x33a05bc01513a6)) (q (w 0x2cc2cc802100ea 0xa2c038816280eb 0x2c6c1968677051e 0xd9c121824701d2) (w 0xd7443f828d01fa 0x212c46e88b90062 0x252435188ed1126 0x21fa059c0bb0d0a))) (q (q (w 0x2cec0fd85a506ba 0x2cc2e183f70b62 0x2ce2cc853d1126 0x19a43bb84cf00a5) (w 0x1124444895f007a 0x2cc2cc888f1106 0x24445802100ea 0x1ee421f8ad080a7)) (q (w 0x257c3bb825f0bbe 0x170c1fb85ab0b66 0x223c445856f00a6 0x8403a80b30a7a) (w 0x4940cb40538012 0x93419781bb11e6 0xc407a88670f6a 0x2ee443d86bd00ee)))))))) (q (q (q (q (q (q (q (w 0x22d442188d911c2 0x2524351895f0dc6 0x476004896b0cfe 0x91c074832d13c1) (w 0x3f407a895b0486 0x20ec43b827913fe 0x257c37188b111aa 0x10da09ac96b0cfe)) (q (w 0x19a4499850d099e 0x10da09bc16d0892 0x133c268813b0992 0x27fc07a81b7065a) (w 0x4dc457886f0316 0xd7409a856f11f6 0x2cc2cc811d0062 0x1d04371802100ea))) (q (q (w 0x25ac520895f0eee 0x149a08ec00900a6 0x13cc1ca874f1652 0xfdc09e808d1406) (w 0x14f41ae85c2811b 0x4f608a89f48277 0x80a09fc8770b4a 0x4fc2b785df087e)) (q (w 0x16cc0fd808d0276 0x170c1fb85ab0b62 0x25243bb8301023a 0x2cc29e805312be) (w 0x14e004802100ea 0x21a203ac0d11125 0x21ea028c05300a2 0x166029802100b2)))) (q (q (q (w 0x120c065828f014d 0x154430e839f08fe 0x66c12182470286 0x6bc267856f0a62) (w 0x19a4499813513fa 0x33c02c816d0892 0x1bc03a850d00a2 0x257c3bb87411772)) (q (w 0x7843b4896b1482 0x146004802100a6 0x224c44780a9110d 0x1e4c37188891052) (w 0x261c137405992be 0x16940fe81ff0986 0x4a411280e901c6 0x234c474890b10fe))) (q (q (w 0x1b8c0aa88dd1096 0x1be4a486a312be 0x1041ed88330985 0x1a420e86a5087a) (w 0x84c51e814f072a 0x21dc41288730fde 0x25ac520815510f2 0x16403781b304be)) (q (w 0x257c028841d1772 0x106010800900a6 0x16940b181ff0985 0x3a407181070226) (w 0x91c0db832d0336 0x3d44ad82c10486 0x10413c89ff05aa 0x16403781b304be))))) (q (q (q (q (w 0x1b8c028841d1772 0x19fc4a486a312be 0x24010805312d6 0x90c04584428083) (w 0x27fc07a868f099e 0x21a4514850d0c3a 0x222c3ef8883007a 0x20a4449888d111e)) (q (w 0x257c3a086e31112 0x1cf201ec96b1482 0x50c30e8507021a 0x14c449984970186) (w 0x23b445c86c910fe 0x1d0442588e311d2 0xcbc0cb405192be 0x219c58d868f0286))) (q (q (w 0x239435e887b0a62 0x25ac52088b511c2 0x2401881e10ed2 0x91c00f80ca80b3) (w 0x28f40a1861d0486 0x143422489330222 0x21bc43a87ef13fa 0x1da44af874110f2)) (q (w 0x25ac520856f11f6 0x14402c81350386 0x7843b48bb9007a 0x1384004802100a6) (w 0x28741d1403d8082 0x134400f8243053e 0x27fc07a81331322 0x9941f689fd0d1e)))) (q (q (q (w 0x222c3ef8869058e 0x20a4449888d111e 0x257c3c986e31112 0x2cda028c96b1482) (w 0x185423584f307de 0x14c413c86010c0a 0xc0c47188e910fe 0xb54052405992d6)) (q (w 0x20ec43b827913fe 0x257c37188e111aa 0x21ea037c96b0cfe 0x19fc35e807701a6) (w 0x1874366407592d6 0x1ff412e848f09a2 0x107421f89451256 0x22e28d803080ef))) (q (q (w 0x28f41ca801f00ee 0x21d43db87ef13fa 0x97c0f0876910f2 0x25ac520806f12be) (w 0x16403a81c30012 0xf420e8bb900a2 0x104004802100a6 0xf614586768043)) (q (w 0xc1c2d0840b0489 0x19f43b9878f06de 0x25ac181832d065e 0x7f410e85a08083) (w 0x78c0eb809a80a3 0x14c458d80970082 0x5402383c080a7 0xc1c4bb8163048a)))))) (q (q (q (q (q (w 0x1e3c1b7827b0612 0xcb4197867d035a 0x25ac18189490d46 0x1660358162808f) (w 0x1be20785b50bbd 0x3c3f682551711 0x27c08a82b10236 0x1d1c0fd8b530656)) (q (w 0x220429e86d31416 0x72203ac0090042 0x13c17140779772 0x134185821712ee) (w 0x29040f2859f13e6 0x972027c29912d6 0x87c3f8840f0822 0xa6403b80ff009e))) (q (q (w 0x2294440889b105a 0x29040f281e10ed2 0x24010889d12d6 0x4545b482b0809f) (w 0xd7450b40778552 0x236440890d0c72 0x26e08a84f70561 0xf6c04d835d09b9)) (q (w 0x7843b4859f0062 0xc2052c89f1496 0x1dc0cc408d811a 0x51203bc8810432) (w 0x1dc3f8861904ea 0x13c052808d0c3a 0x1d4525889f03ca 0x22744528881105a)))) (q (q (q (w 0x1a144b58a410baa 0x840f087690176 0x2ecc321404f8012 0x2c41e081ad0aea) (w 0x51430280150c32 0x85c183897702c6 0x167c4f9804d0616 0x2274440889b105a)) (q (w 0x2524351895f0f26 0x7843b4896b0606 0x1dc2026c89f1496 0xefc19084cf08d2) (w 0x236341890d081e 0x1361958a2d0099 0x46c283848f1251 0x5aa054c8810252))) (q (q (w 0x1efc0b1801504f6 0x1be40548977013e 0x23430e85bd0ee2 0x13405285b300ee) (w 0x175445288811136 0x2ec34289490d46 0x292c02781e10ed2 0x8403a889f0012)) (q (w 0x1a41128898809b 0x2b62027c43b14d2 0x97417885df0822 0x7c027843f03da) (w 0x226c1298553072a 0x227445288a10ade 0x25ac520895f0eee 0x27d41584075912a))))) (q (q (q (q (w 0x13f42314077822a 0xf6c44c86c30e92 0x1a421c810f0496 0x27140eb807702c6) (w 0x113c22a804f072a 0x14542ef821b087e 0x15bc440889b01f6 0xac418e896c809f)) (q (w 0xf6c1fb81fb1132 0x1cc444085ab0b5a 0x1dc1a6408d9292 0x1d404685b3009e) (w 0x220429e8137112a 0x1d0444e88a51142 0x1cc4351895f0eee 0x1344b58a411292))) (q (q (w 0x13e01085990012 0xac427a80290135 0x25ac1818881022a 0xc2014c1e10ed2) (w 0x143415c8075903a 0x1d0444d882d112a 0x13445d1408d92be 0x7fc24584d90986)) (q (w 0x20b415488330e92 0x1cc44af87411136 0x23420e87011292 0x1da444f806f1102) (w 0xe544af877703c2 0x15bc5258553003e 0x1a44b58a41113a 0x133c0a8886a803f)))) (q (q (q (w 0x24cc286803106ba 0x226c41688950cd2 0x288c0a2408d9102 0x26e1958881060e) (w 0x29603487010551 0x234052809b0699 0x1da40378741003e 0xe544af877703c2)) (q (w 0x2274450856f04a6 0x58c4bb896b1482 0x1a8c525889f0052 0x2294026804f1292) (w 0x24ca00fc0090042 0x1eba010c4490556 0x6ec4ad404d9772 0xcb418480e90226))) (q (q (w 0xb5407a88670436 0x1b8c094883913fe 0x1344b5867f12be 0x1fc09488d31196) (w 0xe2c21d404d8012 0x52c03483951172 0x21fc0768937016a 0x212c270803106ba)) (q (w 0x13e4a486a311c6 0x11e42618249061d 0xd7443f87e1126e 0x1cec00882c90062) (w 0x49457388b90006 0xf6c42588dd0242 0xc0438786a312be 0x1d3c02788ed1292))))))) (q (q (q (q (q (q (w 0x13d44ac846b0902 0x4544718b3b0ffe 0x57445f40118236 0xb5407a88670612) (w 0x257c371815510ee 0xe640558456809f 0x19dc39084b5065e 0x2094145846b0e22)) (q (w 0x3ac16d82df09ea 0x199c214840d01da 0x131c3fe85a90482 0x4545dc804f0e9e) (w 0x257c3c987410dc6 0x13e2ea89490602 0x13a037c0ed10cd 0x13403f80110012))) (q (q (w 0x1af2027c009003e 0x249c018835d07f2 0x12d41dc84430936 0x103407684f508d6) (w 0x1ff42d484290482 0x46c270874f098e 0xc044af87930e82 0x45403f80111292)) (q (w 0x13c004801f009a 0x13616683708023 0x21a4027c74d0e9d 0x2524351803106ba) (w 0x90c137407f8022 0x2361468071048e 0x2ee443f873312ed 0xf2c2ca409b8022)))) (q (q (q (w 0x1e942868102814b 0x21bc1cd8071134a 0x1d343968875104a 0x1d040aa874f1646) (w 0x58c00a830112be 0x2ee44bb89490d46 0x1ac21540a98012 0x16fc052896480d7)) (q (w 0x15c1db81be814b 0xe3420185a90712 0x118421c843b014a 0x21d4412806b0f6e) (w 0x1d3c591874d01ca 0x58c03480150152 0x25dc37187410d46 0x17545dc895f1292))) (q (q (w 0xfe443d40578012 0x7c3a7874d098e 0x4403f809b00ae 0x245dc89490d46) (w 0x1fe399886880af 0x1c428684930131 0x16a40aa818b034e 0xbc2c781408133)) (q (w 0x43c43c84250656 0x103416d82df0132 0x1ff42d48667087e 0x209403587b7134a) (w 0x1d3c3a680e510ea 0x5403483010e82 0xcd44a486a302c6 0x25dc4af86e300fe))))) (q (q (q (q (w 0x7c02b8bb90022 0xfa443d402f8012 0x1d3c3a6872d10ea 0x7c0aa8335005e) (w 0x2ee44bb89490d46 0x284a008c0110012 0x96411b401f8c4e 0x2ee4399886a805f)) (q (w 0x4444088991382 0x274076807480af 0x15c452874f098e 0x3ac1c040118022) (w 0x1eb41cd8167011e 0x1cc4180870f0d46 0x132c53a40579292 0x56c039807109aa))) (q (q (w 0x17e15184ef00be 0xe6c0c083e1078a 0x103421b406b8546 0x10342ef4075870a) (w 0x5fc008407f8b6a 0x3ac0b885168133 0x1ac26a83e302b6 0x2524398870f0342)) (q (w 0xa8c23a896b1482 0x15c41f872100be 0x257c3a082a3098e 0x15e4a487310602) (w 0x17ca02fc35b180d 0x105c0188461040e 0x13fc01c856d0ade 0xe541cc846d00be)))) (q (q (q (w 0x27ac3ba87e100d2 0x2ee443580ed0326 0xc0439880571782 0x257c4a4896b0f26) (w 0x226c41688990562 0x5543178009113a 0xa8c04c88a5098e 0x1dd418940578022)) (q (w 0x25f415188a5098e 0x17e00880990012 0x136c5018461166d 0xc430a80830a36) (w 0x2204107854f0c7a 0x131c0aa862f113a 0x2ee443582a3114a 0xe5404c80090022))) (q (q (w 0x20e230808a80d7 0x24ec08f807f113d 0x15bc0e284950072 0x11ac03580831142) (w 0x19fc1ca83990fc2 0x1d043bb87930602 0x257c4a4896b0eea 0x131c0aa862f113a)) (q (w 0x21ac02b82a3114a 0x24008805f1772 0x74c4ed40118132 0x442c089b3047e) (w 0x2c8406089e28073 0x3244328779151a 0x8d413440578b02 0x17e1148a8d139e)))))) (q (q (q (q (q (w 0x4401c853f00ad 0x96458c8ab480af 0x8a454682a10686 0x15c2c080c90b02) (w 0xe600880390a7e 0x17c0f782f5018d 0x26d41148a8d16fe 0x2a4202bc5810aba)) (q (w 0x15c4ec8655079e 0x17e2c08621136a 0xd8a035c0110072 0xa8412c83430862) (w 0xe40aa8229151a 0x297203fc06b0022 0x7a40788319000a 0x1604325899311b6))) (q (q (w 0x1a4c3118955093e 0x4401c806b00fe 0x1ae25f892a800b 0x22d442188d9052d) (w 0x111c2248bdb0abe 0x2f6c018835d029a 0x141a03fc0050a92 0x125c0ae873d050e)) (q (w 0x24ac34180fd021a 0x49409488391192 0x1d32041c3590f5e 0x221c44788690042) (w 0x27dc112408b9052 0x21cc4128167109a 0x252439883010d46 0x1d34041855e8133)))) (q (q (q (w 0x257c3a0808b0132 0x13044a4870f0d46 0x22b2045c92b098a 0xc0c20d808b029a) (w 0x1fc5dc874f12d6 0xdd203fc0050a92 0x1d54441408b848e 0x2662238bdb047a)) (q (w 0x2ee404c806b04c5 0x22e168808a80d7 0x1aa04cc0730215 0x16008800500fe) (w 0xf4410c82010ed9 0x1da44e882890b3e 0x7843a086a3048a 0x22344af894907c2))) (q (q (w 0x98a035c8830fbe 0x14f4080409b85c2 0x28a4010804e814b 0x221c441888f10d2) (w 0x257c3a088891052 0x864a4870f0d46 0x264046808302c5 0x2f6c4568873119e)) (q (w 0x252435188391192 0x67c040886e809f 0x305c09384c101ca 0x1d3c20d847301da) (w 0x27041128129002a 0xc0c0528021009e 0x5544a4896b0e62 0x42040cbb9000a))))) (q (q (q (q (w 0x19a2041c08106ca 0x220c447808d8292 0x3b40a48032814b 0x2a6052874f1382) (w 0x21cc4678b2301f9 0x2a441c88c9115a 0x440408083014a 0x1ac44340819772)) (q (w 0x4a41e3406b8baa 0x20e4a487310d46 0x11dc11640a580d6 0x1441af86050e9e) (w 0xa3413c85310286 0x23244568873119a 0x1ac05288cb1072 0x1da44b583030cfe))) (q (q (w 0x20c027405183c2 0x2ee400280510042 0x14ec04d40218102 0x1400880810042) (w 0x8623c804a800b 0x252438788511079 0xb2446c80208097 0x20f40b1804b01d6)) (q (w 0x13e4a486a3050e 0x840a3844100f1 0x24b40aa88d902e6 0x864a483010736) (w 0x11240b684cd00f1 0x257c3bb87410042 0x1cc038842f0736 0xc041cd892d009e)))) (q (q (q (w 0x13044db40219292 0x13d4084878908d6 0x220c08a815d0516 0x13e4b583031062) (w 0xb241fa847901f1 0x1c4039812102ba 0x16fc232860880a3 0x1a6422084cc80d7)) (q (w 0x52c038812f085e 0x1d3404c84c5125a 0x101c1cd80ed126e 0x20a4445888310d2) (w 0x257c3a081551112 0x1c64a483010d46 0xe6c0298a4f0aa1 0x21d400e88790fde))) (q (q (w 0x29040d0863310ee 0x15041b7407392d6 0x764167878f03be 0x83c55480a70242) (w 0x1a8c13c80ed0e9a 0x25ac181867f1292 0x964035807300f3 0x175431981a10786)) (q (w 0x101a035c96b1482 0x5544588067097e 0x1cc035803080e7 0x7843b4874f00e2) (w 0xe60088bb90072 0x582035c62d0ba5 0x25dc02885ff0a5e 0xf6c47c84b1095a))))))))) (q (q (q (q (q (q (q (w 0x264c30a862b12f2 0x24cc0578aef0652 0x111c06a84c10096 0x209400e803310f6) (w 0x1d04437887510d2 0x2524387895f0eee 0xce3a7896b0606 0x45c4158bb50fd5)) (q (w 0x24cc0578aef0f72 0x220c44780bd1316 0x257c3a088891052 0x4408484bf022a) (w 0x5c17c404b8e9e 0x219c090819b03b2 0x1d34021804b041e 0x19fc01980ed126e))) (q (q (w 0x1d3c4a4896b0d46 0x2ee400280110a92 0x2eb432a40338072 0x181430a846b166e) (w 0x2094010404b8c02 0x1782010c87710de 0xe0c23c83730b72 0x22bc45a85310a9a)) (q (w 0x10bc03c804f1162 0x66c0ec8017059e 0x83c43380430242 0x8407689370e9a) (w 0x1a143a7812700e2 0x2ec3bb86a30cfe 0xcc4af894912d6 0x1384008863302aa)))) (q (q (q (w 0x8601c8bb9000a 0x17c082883512f5 0x2ee40aa836306ca 0xce0088021000a) (w 0x1dec195804d04ed 0x1d143748681116e 0x98c25f83050e96 0x27201cc86f10f6)) (q (w 0xcc01c80ed0292 0x845dc80050e9e 0x121c0b440338022 0x73c29d80951302) (w 0x21bc412874f016a 0xbe201cc4e110ee 0x48416281d90336 0x5c026c27914e6))) (q (q (w 0x27a4495404f8086 0x17e1a08051907a 0x142038c14d10e5 0x37426b4051872a) (w 0x1c2429681290e96 0x180424a847a80e7 0xdbc19c81f50c0a 0xa7c36e87890e32)) (q (w 0x180414780010a8e 0x14c410b819d03fe 0xc0c4cd82790b4a 0x2524351874d12d6) (w 0x64bb80e901c6 0x1d622780750d05 0x674022821700c1 0x544cd85a501c6))))) (q (q (q (q (w 0x36c2fa8392802b 0x186195809e808b 0x1d64af877700e9 0xdfa02cc11900b1) (w 0x1124499839b02da 0x1a6203cc4c50982 0x1d3c5d284c5029e 0x272c0a1861d0c0a)) (q (w 0x206c13c86691266 0x2004404880f102e 0x25244b8870f102a 0x1e7c3b4896b0606) (w 0x26042bf80948103 0x25610280308107 0xc204cc23b0061 0x243c018409b8462))) (q (q (w 0x2961198030813f 0xc2053c2c30061 0x1a2401840a994b2 0x2ce3cd80308157) (w 0xc205ac7910061 0x37c01840bd8776 0xde01b80308183 0xc2061c7bd0061)) (q (w 0x11cc0ea402f805e 0x161c58f864c8063 0x1e51d8006818f 0x3262978b6d0a71) (w 0x11a4121829f0359 0x22c31f80f500ea 0xa8c26784d106ea 0xafc33186e30f26)))) (q (q (q (w 0x202c40a880112be 0x1acc40d856f17ae 0x4440f8817056a 0x6b203ac59917ae) (w 0x6f40dd832f095e 0x1ed418883170522 0x55c36386d50306 0x204c31782230dc6)) (q (w 0x20544008089005e 0xbe13c85bf1016 0x4541118227001d 0x4044af85a50dc6) (w 0x14f42d681fb005e 0x202c40b881f1012 0xad45eb80110d66 0xab2007c0750b7e))) (q (q (w 0x2ef4317841f1402 0x88c00f85bf1016 0x1d4007895f0dc6 0x2f5c008880b103e) (w 0x95c1c4400f9422 0x540b1401f898e 0x2f5c03b874c805f 0x2ec4a3880b112e)) (q (w 0x24441b6407597ae 0x1d444a808d00ca 0x202c4408599056a 0x1d04450889d105a) (w 0x1c3c05d894712be 0x3c5eb89490602 0x273403687b080eb 0x85c14c82e480db)))))) (q (q (q (q (q (w 0x1dc0ec84dd0b4a 0x2e6c0368a73041e 0x18cc15a835305da 0x2f5c44d882d1102) (w 0x3b400780bb010a 0x1b4279817c80ef 0xf6c25f851f08d6 0x25f457384d50296)) (q (w 0x2ddc07680771782 0xa8c3178b850c8e 0x22844a4870f00ea 0x3c5eb880b113a) (w 0x2aa40de802a80eb 0x223c0bd874d126e 0x2144a388091116 0x1642015c19b0176))) (q (q (w 0x2bec51b894b140e 0x63c5cd83530742 0x1f8c06c87030db6 0x9e43ce8a731552) (w 0x8fc15b81b90056 0x2f5c58d80970656 0x2ec042895f0dc6 0x64159402b883a)) (q (w 0x131409184730296 0x10c4fa82cb110e 0x1d3449b80ed022a 0x20a44448809111e) (w 0x2ec4a3895f0e82 0x6615a8065083a 0x157c23c85b902bd 0x130c20d82cb0226)))) (q (q (q (w 0x66c00b89f50592 0x83c08a80430242 0x10743a6893701da 0xa7203bc2b500ca) (w 0x10fc1a9854b021e 0x23c4296892f0bc2 0x1e2c3b9847906de 0x276c19786ab0cfa)) (q (w 0x205c40d8367061e 0x9e403b8801102a 0xac16882cf0032 0x14f43228aa100ca) (w 0x1d43198599056a 0x2f5c0f087810dae 0x251c4af87770e82 0x252418080bb010a))) (q (q (w 0xcac45b4019801e 0x1dd2044cb1b0057 0x148a028c0ed00a2 0x1f342968b9b087e) (w 0xb4c35884bf00a2 0x640328089059a 0x257c3a08075056a 0x844044019801e)) (q (w 0x82044cbd700a3 0x2fc04740cb97ae 0x2f74334893300f2 0x205440b881b101e) (w 0xad403280cb1002 0x1ddc3a080750b32 0x2524180870f12be 0x52408440798032))))) (q (q (q (q (w 0x234407408f81da 0x194047881b017f 0x3c15a801900f2 0xe845b7894a8033) (w 0x13d40188bd280f3 0x364012826b022a 0xd4c1768b9b00f2 0x191413c82a302de)) (q (w 0x16cc0ac85e2804b 0xf6c2d885ab03f6 0x203c5ee8ae7174a 0x1d429e817f004a) (w 0x1f45d4862f0546 0x1ddc0f086d716ee 0x105c4a4870f12be 0x3c5eb80191786))) (q (q (w 0x1b41bd8b9a804b 0x645d48b77004a 0x66508800f17ae 0x962a385410c01) (w 0x2e6c16680e10b2d 0xa8c4da855d097e 0x1b65cd806c80eb 0x1d3400b819b0079)) (q (w 0xba01ec937041e 0xcb407486770516 0x143c04b88670436 0xc0c01280bb128e) (w 0x1d32017c27912d6 0x1542f34079827a 0x15620e8019001e 0x11641f880a50be1)))) (q (q (q (w 0x26c480408f8b82 0x76c2df8a0b167a 0x40400c853d001e 0xd9429e80550032) (w 0x2022007c00f0032 0x284440540199422 0x207c26383dc80ab 0xd40328a110137)) (q (w 0x2965eb82b5001e 0xcb40eb819b084d 0x2c6c04b87b5065e 0xc0c01280bb010a) (w 0x122067c27912d6 0x1ad424686a7065e 0x15e430c82b70382 0x1b5c04280ef01ce))) (q (q (w 0x2ec36889bd124e 0x131c13c8bd703c2 0x29415185490093 0x206c15a881f0d0e) (w 0x2054400880b1012 0x28445eb800f006a 0x88c4b9801e814b 0x207c34380650b7e)) (q (w 0xc8a00fc80b056a 0xd400f803700f6 0x28440528bd7001e 0xd45088022803f) (w 0x7e00f800f17ae 0x19460985d30fd9 0x18b45eb8881056a 0x4c3ea4023803e))))))) (q (q (q (q (q (q (w 0x2a845cd858900ca 0xec25f8669112a 0x19144a78023059a 0x7c15a8bd70152) (w 0x45427a4013801e 0x181423580651346 0x220413c82b50142 0x892011c52f17ae)) (q (w 0x22641588413002a 0x220413c85990046 0x19a444a401597ae 0xc7c32684bf0b12) (w 0x7c05086010c2a 0x14bc5eb888104f2 0x19407680308047 0x5416680231132))) (q (q (w 0x202c45082790026 0xad45eb801f1102 0x32c35180788027 0x2e6c577401589be) (w 0x19400a80128047 0x33c4044035856a 0x4c2a48035006f 0x13041734079801e)) (q (w 0x20a444488870256 0x33c28780970596 0x194076800f0a92 0x194076818d056a) (w 0x1e401b8097856a 0xde00780130a92 0x544a580230f99 0x191405481dd00ca)))) (q (q (q (w 0x5615a801f001e 0xc0c0a68077110d 0x1a8c20e8777010a 0x1fc4af80bb12d6) (w 0x152415a8bd709be 0x1de16782d1001e 0x12fc5508669101d 0x252c3e6803b0046)) (q (w 0xb4c00a80771036 0x2a43228037059a 0x56009801f001e 0xde2c385c71679) (w 0x28ea01dc549019d 0x2e6c057864f006e 0xb3416987cd0046 0xc7c01a88090076))) (q (q (w 0x54009801f001e 0x2e6c063864e806b 0x4c03b8096806f 0x171432b403b806a) (w 0x8e31683490046 0x1de0bc8b7d015d 0x8c03b8a9f1475 0xc043ad85710f9a)) (q (w 0x11cc3c387850d0a 0x204c13c80650192 0x5401a803b1012 0xad400f800f0026) (w 0x30c16e83428027 0x7c009807b0b7e 0x252a009ca11001e 0x2ddc011894f02fe))))) (q (q (q (q (w 0x284405486451752 0x4c007801f17ae 0xdc54f8b74802b 0x8ba01ac023063e) (w 0x1dc51d85c7012a 0x2f4c06487850602 0x2ddc011824f006a 0x284403e862f1752)) (q (w 0xa8c007801f17ae 0x1742009c0150026 0x25ac18186010636 0x8e0c88478802b) (w 0xd65eb80511101 0x1f201dcbd700fa 0x2202028cbd71422 0x7a03bcbd70066))) (q (q (w 0x4c15a800f077a 0x4404d8064801f 0x12a009c2b517ae 0x205c4b583031396) (w 0x3c0408818803f 0x29c167859c80f3 0x9142cf81fb0b6e 0x45402184f707b6)) (q (w 0x22c07689370e9a 0x2234440888f1012 0x1b8c5eb88890fbe 0x1da405d894712be) (w 0xad4032800f0f3e 0xb3455485108087 0x2ec042845f14ca 0x1fe401829280fb)))) (q (q (q (w 0xb3421d885d0471 0x19449b8aa900d2 0x1f403f801f056a 0x2f5c4f38b390726) (w 0x3c05d8085128e 0x9e415a80650026 0x1e24192401f8086 0xa2c092804d059e)) (q (w 0x251c076874d1552 0xc0c13c80bb010a 0xa4000404392d6 0x2f5c44e889f1496) (w 0x1e40108001801e 0x7e00f803b17ae 0x53c174878d0c3d 0x1d3413887e10932))) (q (q (w 0x1742398015126e 0x2ec4a382b500ca 0x25ac18189490602 0x1f7c44588290c66) (w 0x2024443800f111a 0x233200ac01f0026 0x244400b819b0086 0x40328937041e)) (q (w 0x2ec0428947056a 0x19200bc633001e 0x4c15a801710ae 0xc0c00a8279003e) (w 0x2f4a00ac00f12d6 0x14c413c8b6d0096 0xa8c5e78bc300a2 0x25ac1818bd7002a)))))) (q (q (q (q (q (w 0x19200aca11001e 0x3d41fd4017807a 0x15200fc95f0dc6 0x13c3a640298012) (w 0xee10780ed126e 0x152415a806500aa 0x5405d8085128e 0xa201ecbd71102)) (q (w 0x279c01b402997ae 0x2aa401882cd1132 0x2144058ba901da 0x9e450882a30176) (w 0x24f42cd88f88087 0x22642b683950096 0x6e401885630ad6 0x14fc405820f01da))) (q (q (w 0x2144af877704f2 0xc0c4a4870f0176 0xa8c450889f12d6 0xa402188951422) (w 0x3c5eb8881007a 0x2400c4029802a 0x2efa01ec01517ae 0xde4443804393ce)) (q (w 0xd4076841d0e86 0x1524007853f1012 0xad40328829002a 0x1aca01ec03d1422) (w 0xad45eb80091422 0x24a025c549019e 0x279c40987a11536 0xc0c13c8025083a)))) (q (q (q (w 0x13615a806512d6 0x203c18280230145 0x1f3401b8405009a 0x19401d88011036) (w 0x251c4af8741056a 0x9e401280bb010a 0xb54166896b0606 0x152406782d3059e)) (q (w 0x54014803d0096 0x12440d40239422 0x2435786b31002 0x542a482b517ae) (w 0x9e401282a30052 0x25ac181802300a2 0x13ac096842e8013 0x251201ec2a306aa))) (q (q (w 0x10ec352805b0346 0xf414e8395087a 0xc40cf80ef01ce 0x1d0c0218bd308e6) (w 0x2ddc5d483530012 0xad45eb802707fa 0xa8c01480150a7e 0x944a487310602)) (q (w 0xc0c011805104f2 0x1b8201ec00f12d6 0x2d459680b30272 0x1ac006817f1296) (w 0x2ddc1fe816f17a6 0x5841fa400d9752 0x305c24d812d11f2 0xf5c1f0895301ce))))) (q (q (q (q (w 0x3423987a10062 0x245e080a9082e 0x5429f8bd7004e 0x257c3bb82a30052) (w 0x1da44a487310e1e 0x14413c80250f3e 0x3c4b583030046 0x62004ca11007a)) (q (w 0x21a006cbd70022 0x564c08083054a 0xf92011c009056a 0x2d8c45b8989147e) (w 0x253416687d3006e 0x2f5c44082b51636 0x45433640298c42 0x2ec4a382b50052))) (q (q (w 0x14ec3108077141e 0x24007800d0046 0x15200cc0510032 0x4a014cbd70022) (w 0x105404f40139422 0x2f62018cb370caa 0x18c20c894b049e 0x2cdc4c9865507fe)) (q (w 0x131c493861502de 0x18bc5d486af0d66 0x284415182b516ee 0x4400780130012) (w 0x524431401397ae 0xc40468894806f 0x18844af8741006e 0x4c007800917ae)))) (q (q (q (w 0xf60378064806f 0x2e8a00cc019056a 0x1b9c4b88263097e 0x2f5c019404986ea) (w 0x12fc468805e809b 0x6416686b1009f 0x13400cc009056a 0x4c00780230a76)) (q (w 0xac3d14037806e 0x2fc31080308057 0x2f5c01b8a110056 0xae0098009001e) (w 0x206c5eb80191141 0x206c5eb88a1009a 0x8c29d802b1422 0x1a00cc013001e))) (q (w 0x22dc2ad834b0692 0x8ac4f740078aba 0xc45b1800705e6 0x645bb862f1752) (w 0x243108bd71422 0x3c00980230a76 0xf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,569508637364926406478853832735),(1,14698537099),(2,65894058092349045755609119),(3,16107651127),(5,9187564034978701901902),(6,16644522042),(7,15772106807),(8,136352328269855),(10,1121520564512931954),(11,3457004819042273769357336025763192772302733343),(14,119309226369078),(15,9149877827524756766750),(16,62266764097610463937036319),(18,203417369485362),(19,15704342561),(20,16644522048),(22,106394327382977051152007200),(23,19109802535776191579278972644869013535),(25,69823067006096590573404191),(26,7600896314768162766880),(28,41376886865294350178043729655256842271),(29,6288255113594869910498122584555551),(30,55008523134938377722527775),(31,16174686353),(32,4036598235580089173313597255656979784693776418),(33,75264487762128769931346035),(34,8670956116775028244594),(35,1338201259581073947424846211080917427526303775),(36,5050602275792775735336368557252625),(37,614088081814338106299993481248),(39,8006819273172060471327),(40,12482723873),(41,4036598235580089173314504023808665951700008992),(43,75264524642100070147293298),(44,10551681742394315907083),(48,103907808591898),(50,1491030),(51,136905372663886),(54,9187537006780512149618),(56,4422025862301046316895390469980191),(57,4422015949712792163473853511884814),(58,75264192479100752108118049),(61,16174653495),(63,114363102470279),(65,9187496464489939107954),(66,3547447),(67,16711647413),(68,62266542610580789856256032),(71,132506923425997),(72,129208120205519),(76,1400975),(78,8080070268882895757334),(84,136904701657257),(85,127558852821161),(86,1121528809910419486),(91,3858185466848698294028083097479201133080797199),(92,8892123343588780605472),(93,432),(94,1121528813870243985),(96,75264155603627005279338560),(98,136899600736370),(102,954876934013198478),(103,34760380742478040651980832),(107,101709188038688),(123,8043618185734082969631),(152,11585037196439035723821),(162,70730646814484620961644594),(167,517972787932028935),(175,1657386792527601681),(177,1288047087694594062),(187,1099010814928109774),(202,1115157053776664535295216102084279372641148950),(229,891425031574052344718489354278),(242,1612345298024603689),(243,517967839459205205),(245,8596691693488277028881),(248,136905372598441),(261,35737819283481),(265,65893320177534707198853134),(277,16711524466),(284,1121523864255914168),(305,16711876722),(325,14351832620417824284678),(327,14351814606019314769930),(337,704545),(364,33801217360022313011377338762068873468206637219874),(375,833228057832841233),(381,1121508469750571122),(385,3449203),(393,442401),(414,12214255646),(415,6715326495140392427574),(417,9187564043223227007144),(425,13892722831),(427,481935193277063238),(432,16174932113),(435,6368961373795884011951493940174897),(439,112443752355270242096021554),(445,136904969920626),(472,579425458704447166655320440862),(478,1121525515335155826),(492,8891875627465185828896),(499,12765628834200420605963),(511,12147990642),(519,1630361895557537869),(535,1841990940500246534),(575,1747451636638908488),(597,3948067152569081397327),(623,28723126303),(669,15705358563),(670,15436898419),(671,15705333875),(686,136904768422002),(708,1058466323519627468),(713,16712007861),(740,14564303000),(755,1121528814138654798),(756,1085495067438088337),(782,1630361895557636173),(784,16712114290),(791,105563720646689),(816,100066162573335),(819,544983937785987104),(827,14315123789751604543522),(834,3547451),(840,3186967),(841,132505379938449),(846,132506654916777),(849,3514655),(853,14794739135668052885538),(856,136903694680178),(857,9150449851754554531870),(864,1121528264047395029),(872,30790016974870),(888,3285353),(917,8523382166934332694682),(920,3514715),(929,1121523315976560841),(935,1523798),(948,3416427),(975,416),(983,8043618185727237677083),(986,11437499272096421175334),(1007,8634112156672665083962),(1015,8634112154473641828406),(1043,819735405792378934),(1045,837768498281513018),(1054,17594266599438),(1067,7505070978810781734718419558088734),(1070,128108541304966),(1115,16711647346),(1151,113813011112078),(1158,6174736416),(1173,5906235424),(1183,977397681265098894),(1187,3547423),(1188,428),(1189,810742502202261534),(1197,11437526296992653131814),(1199,413),(1205,420),(1208,3514721),(1211,17594266632214),(1217,3394610784961363705887),(1242,136904768684146),(1243,112443752355270242096283730),(1246,66527433523256),(1248,409860003831472150),(1249,1053962723623813234),(1258,981883686357368946),(1261,35738154827808),(1267,120410416455795),(1273,517973337956999210),(1274,129207314800794),(1279,544971292731113504),(1288,159),(1293,8043618171435868438560),(1307,16711852220),(1311,103915124400186),(1312,3449191),(1315,9187527987483609186358),(1317,8634112159971199967296),(1330,136903225057464),(1364,11437373169657520209951),(1365,16376537293),(1392,1121530463808970936),(1394,129206509478058),(1435,134156526633164),(1436,1121528264315805900),(1448,13872496536164938293303),(1457,1121530463137374361),(1467,105563720744993),(1485,136903761952921),(1500,183),(1504,927847086958428193),(1505,1035933478015516705),(1513,981890282486972449),(1515,193),(1525,187),(1548,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3ca004c56d0ac5 0x19dc05c8691098e 0x7c4ff832f047e 0x256c00d8bd70022) (w 0x9e436880bb010a 0x17a40bb4013800e 0x2d4442b803f0ada 0x2c400982a30c5e)) (q (w 0x14c40dd860508d6 0xec440b86150c32 0x1b4440a88011032 0x257c3c982b50d66) (w 0x2144ad896b0606 0x207c00780070176 0x9e40148bd70022 0x245a84013801a))) (q (q (w 0x1e4c29f804b0546 0x2144ad81b912be 0x4440f800f0176 0xf62004c27917ae) (w 0x4c0c4820b09a6 0x3400380290012 0x4440f82b50d66 0x192004ca1117ae)) (q (w 0x207c15a8667098e 0x2f5c00882b50d66 0x1a72006ca110052 0x12ac1ab8bc3072a) (w 0x10fc34989c317a6 0x252c4de856d0be6 0xfc1b083ff1782 0x207c5bb862f098e)))) (q (q (q (w 0x284401382a30d66 0x1ec00782b5001a 0x240038bd70022 0x20ac51f80868013) (w 0x12fc495843f03e2 0x1ec5eb841d0016 0x20a006c0070012 0xad4006803507fe)) (q (w 0x2844007853b0012 0x1074027800a801b 0x1c15a88090066 0x28445eb88810012) (w 0x192006c00d0027 0x140c23f828f013a 0x243402c840f08a6 0x12fc3dc8a1b1256))) (q (q (w 0x22420e800b06c2 0x222441482b50fbe 0x2f5c440800f111a 0x251c00687eb000e) (w 0x243cf87690176 0x14ec00a8a111012 0x4c004800f056a 0x4e50880ac801b)) (q (w 0x34004807b0002 0x14c0174001800e 0x1ed4067819b0376 0x1e7c3b480bb010a) (w 0x25ac1818279004a 0x276c19780168033 0x2144a382b506ce 0x9e401280bb0d0a))))) (q (q (q (q (w 0xb44167896b0606 0x3403d8c190032 0x1c2ea80090c66 0x6e09882d8802f) (w 0x2ec3428531008e 0xc0c13c80251482 0x19200fc2d112d6 0x2144a382b50076)) (q (w 0x3403d8c190176 0x8e00380090c66 0x66c3c586f10395 0x8c298801f06de) (w 0x6416782d1002e 0x18cc03d85d51832 0x1c4b583031482 0x400682790012))) (q (q (w 0x14c4020801a8003 0x1da452080bb0d0a 0xc0c13c80250f3e 0x200bc2d112d6) (w 0xad429d80151422 0x2b82000c009001e 0x6e431687b5059a 0x14fc05485630686)) (q (w 0x15a00cc58100f6 0x1754495843f0182 0xf42c089b5097e 0x157450882cd1832) (w 0x2f5c00085810032 0x18cc03d800f056a 0x1c00680bb010a 0x164c1a140018012)))) (q (q (q (w 0x1ec007853f0156 0x3600380090b02 0x7f44f9821f0621 0xdbc0f2878b0d56) (w 0x51444e8a4b0536 0x2ec342882d113e 0x25ac18180251482 0x6e02880008033)) (q (w 0x6c13c8aa90025 0x415180bb010a 0x4e003800900f6 0x28440ce80171785) (w 0x4c00c83690622 0x2ec342801b04f2 0x18cc00385d517ae 0x400780270012))) (q (q (w 0x3c15a853b002a 0x36006800f8012 0x343108aab00e9 0x24000800f0b02) (w 0x201a000c00717ae 0x2f5c00880011772 0x45403040079422 0xd4c06689f5146e)) (q (w 0x16cc0fd815f0f6e 0x21ec1fb85ab0b62 0x58c05b80648013 0x243d7887312ee) (w 0x257c35187310eee 0x21a4412880709be 0x10740008bd710d6 0x2ee42cc853d000e)))))) (q (q (q (q (q (w 0x79c23f40099422 0xb4075828b0c3a 0x1a41a9883d02c6 0x8e42ec80d6801b) (w 0x29041ca885d0aa2 0xbbc3db400f92d6 0x10ea009c45f14ca 0x23fc1ed859f001e)) (q (w 0x1fc006879f0ed2 0x279c1c983b70026 0x2f5c43586c100ca 0x21ec43a882510d2) (w 0x1a8c3f78879003a 0x443b894912e2 0x1c004879f0ed2 0x26dc217878e801b))) (q (q (w 0x11cc07284fd07ce 0x27044b583031306 0x84c439814f00ca 0x20944348633001a) (w 0x252439887ef10f2 0x201c004800710ee 0x265dc8a110002 0x21cc07b806d067d)) (q (w 0x201c434837b008a 0x400480150a76 0x1624039400d800e 0xb3435882fb097e) (w 0x2b9412484550092 0x1a41a980990f6e 0x2400a853b001a 0x21a45eb886b000e)))) (q (q (q (w 0x2ee4000880710f6 0x1d0c02140099422 0x1c2006c0910a7e 0x1c403800d083a) (w 0x2ee400080090a92 0xe4459c400d9422 0x1cac0628826801f 0xc007893f075e)) (q (w 0x2d8c2e4400384c6 0x2cdc3f4834913aa 0x140445b82630456 0x1d3c00188731306) (w 0xe310800110d2 0x1ac42ae84bf03d5 0x1edc1248049059a 0x2f5c435800306a6))) (q (q (w 0x2400683bd10f6 0x419e8001000e 0x418940039772 0x41898002800f) (w 0x107404785e68007 0xc5eb88070022 0xcf2004ca110002 0x74033400d8022)) (q (w 0x2f5c0088001001f 0xc20e8011002a 0xcf4004853b17ae 0x3c00640098002) (w 0x45eb841d0006 0x1f443308194801b 0x2aac5cd843f059a 0x188402b855d097e))))) (q (q (w 0x21a4435841d0016 0x291c0068875104a 0x1d3c05e85490baa 0x2f5c00088070022) (w 0x2ee450880090006 0x201a001c0010626 0x2f5c5dc886b0042 0xe2004c0030002)) (q (w 0x201c00880050066 0xc0008bd710d6 0x1c50880091772 0x17d6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h97 h107 h110 h112 h114 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3961,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1044 u23 23),(R Z1901 u97 97),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z335,Z4050,Z335,Z335⟩,Z1271,Z2096,Z3335⟩,⟨Z571,Z1443,(R u48 Z2333 48),Z3661⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2678,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3981 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),Z1962,(R u126 Z2992 126)⟩,⟨⟨Z402,Z4075,Z402,Z402⟩,Z1311,(R u98 Z2151 98),Z3464⟩,⟨Z630,Z1479,(R u48 Z2450 48),Z3718⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,(R (R Z2722 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,Z1196,(R u48 Z2013 48),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z446 65),(R Z4119 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2224 48),Z3546⟩,⟨Z663,(R u126 Z1539 126),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R Z940 u23 23),(R u34 Z1811 34),Z2782,Z3910⟩⟩,⟨⟨⟨Z287,(R Z4029 u23 23),Z287,Z287⟩,Z1225,Z2047,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,Z1413,Z2276,Z3613⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1599 95) 127),(R (R Z2641 u119 119) u123 123),Z3797⟩,⟨(R u18 Z982 18),Z1866,(R Z2881 u55 55),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3965,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,(R u34 Z1910 34),Z2947⟩,⟨⟨Z342,Z4057,Z342,Z342⟩,Z1282,(R (R Z2112 u97 97) u107 107),Z3359⟩,⟨Z612,Z1453,(R u63 (R u48 Z2385 48) 63),Z3682⟩,⟨(R u48 Z796 48),(R u34 Z1723 34),Z2682,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),(R Z1982 u55 55),(R u126 Z2998 126)⟩,⟨⟨Z406,Z4097,Z406,Z406⟩,(R u82 Z1323 82),(R u98 Z2163 98),Z3489⟩,⟨Z634,Z1490,(R u48 Z2458 48),Z3724⟩,⟨(R u82 (R u65 Z866 65) 82),Z1778,Z2736,Z3884⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4012,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1202,(R u48 Z2019 48),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4125,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u95 Z1372 95),(R u48 Z2230 48),Z3574⟩,⟨Z681,(R u126 Z1545 126),Z2594,Z3763⟩,⟨Z961,(R u98 Z1827 98),Z2789,Z3915⟩⟩,⟨⟨⟨Z300,Z4034,Z300,Z300⟩,Z1229,(R Z2063 u112 112),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,Z1427,(R Z2297 u61 61),Z3619⟩,⟨(R u95 Z758 95),Z1618,(R (R Z2645 u119 119) u123 123),Z3803⟩,⟨(R u82 Z998 82),Z1874,Z2898,Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3970 u107 107),Z88,Z88⟩,Z1074,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z378,Z4062,Z378,Z378⟩,Z1288,(R u34 Z2119 34),Z3422⟩,⟨Z616,(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3689⟩,⟨Z815,(R u98 Z1739 98),Z2693,Z3854⟩⟩,⟨⟨⟨Z139,Z3993,Z139,Z139⟩,(R u95 Z1157 95),Z1988,(R Z3015 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),Z2179,Z3496⟩,⟨Z645,Z1503,Z2499,Z3739⟩,⟨(R u82 Z906 82),(R (R Z1794 u97 97) u107 107),(R (R Z2752 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4018 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1212,(R u48 Z2028 48),(R Z3123 u128 128)⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,Z1399,(R u48 Z2240 48),Z3579⟩,⟨(R Z722 u110 110),(R u127 (R u95 Z1586 95) 127),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z967,(R u98 Z1837 98),(R u126 Z2799 126),Z3923⟩⟩,⟨⟨⟨Z315,(R Z4039 u107 107),Z315,Z315⟩,Z1239,Z2070,Z3318⟩,⟨Z533,Z1433,Z2320,Z3635⟩,⟨Z778,(R Z1629 u31 31),Z2653,Z3816⟩,⟨(R u82 Z1008 82),Z1881,(R (R Z2909 u119 119) u128 128),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R u98 Z1943 98),Z2969⟩,⟨⟨Z392,Z4069,Z392,Z392⟩,(R u18 Z1299 18),(R u34 Z2131 34),Z3445⟩,⟨Z620,(R u95 Z1474 95),(R u63 Z2401 63),Z3703⟩,⟨(R Z828 u112 112),Z1754,Z2700,Z3862⟩⟩,⟨⟨⟨Z185,Z3997,Z185,Z185⟩,(R u95 Z1163 95),(R (R Z2008 u111 111) u119 119),Z3087⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1344,(R Z2193 u59 59),Z3505⟩,⟨Z653,(R Z1526 u62 62),Z2525,Z3746⟩,⟨Z917,(R u34 Z1800 34),Z2769,Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4023 u23 23) u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,Z2040,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,Z1404,(R (R Z2270 u107 107) u112 112),Z3595⟩,⟨Z726,(R u127 (R u95 Z1594 95) 127),Z2623,Z3791⟩,⟨(R u18 Z972 18),Z1850,Z2872,Z3930⟩⟩,⟨⟨⟨Z330,Z4045,Z330,Z330⟩,Z1248,Z2083,Z3325⟩,⟨(R Z561 u107 107),Z1439,(R (R Z2327 u110 110) u125 125),Z3642⟩,⟨(R u48 Z784 48),(R u95 Z1637 95),Z2665,Z3829⟩,⟨Z1021,Z1893,Z2921,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3962,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1046 u23 23),(R Z1903 u97 97),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z336,Z4053,Z336,Z336⟩,Z1274,Z2097,Z3337⟩,⟨Z588,Z1445,(R u48 Z2342 48),Z3663⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),Z2679,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),Z1965,Z2994⟩,⟨⟨Z403,Z4076,Z403,Z403⟩,(R u82 Z1316 82),(R u98 Z2152 98),Z3465⟩,⟨Z631,(R u95 Z1484 95),(R u48 Z2453 48),Z3719⟩,⟨(R u82 (R u65 Z859 65) 82),Z1768,(R (R Z2724 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4009,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1197,Z2014,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z447 65),(R Z4120 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1366 u31 31) u59 59),Z2226,Z3547⟩,⟨Z664,Z1540,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨Z950,(R u34 Z1813 34),Z2783,Z3912⟩⟩,⟨⟨⟨Z288,(R Z4030 u23 23),Z288,Z288⟩,Z1226,Z2053,(R u63 Z3269 63)⟩,⟨⟨Z524,Z4156,Z524,Z524⟩,Z1415,Z2281,Z3614⟩,⟨(R Z748 u31 31),(R u95 Z1600 95),(R (R Z2642 u119 119) u123 123),Z3799⟩,⟨(R u18 Z983 18),Z1867,(R Z2883 u55 55),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3966,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1069,(R u34 Z1911 34),Z2948⟩,⟨⟨Z344,Z4059,Z344,Z344⟩,Z1283,(R (R Z2114 u97 97) u107 107),Z3384⟩,⟨Z613,Z1455,(R u63 (R u48 Z2388 48) 63),Z3683⟩,⟨(R u48 Z797 48),(R u34 (R Z1729 u2 2) 34),Z2690,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),(R Z1983 u55 55),(R u126 Z3003 126)⟩,⟨⟨(R u1 Z411 1),(R Z4103 u107 107),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1325 82),(R Z2166 u110 110),Z3491⟩,⟨Z637,Z1500,(R u48 Z2459 48),Z3733⟩,⟨(R u18 Z891 18),Z1779,(R (R Z2747 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4013,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1203 u23 23),(R u48 Z2020 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z469,Z4127,Z469,Z469⟩,(R Z1391 u123 123),Z2231,Z3575⟩,⟨(R Z719 u110 110),(R u126 Z1546 126),Z2597,Z3764⟩,⟨Z962,(R u98 Z1828 98),(R u126 Z2793 126),Z3916⟩⟩,⟨⟨⟨Z302,Z4035,Z302,Z302⟩,Z1234,Z2064,(R u63 Z3273 63)⟩,⟨⟨Z530,Z4162,Z530,Z530⟩,Z1429,(R Z2299 u61 61),Z3620⟩,⟨(R u95 Z764 95),Z1620,(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨(R u82 Z999 82),Z1875,Z2901,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3971,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z383,Z4063,Z383,Z383⟩,(R u18 Z1290 18),(R u34 Z2122 34),Z3432⟩,⟨Z617,(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3690⟩,⟨Z817,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2696 u114 114),Z3858⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3994,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1158,Z1991,Z3071⟩,⟨⟨(R u1 Z423 1),Z4109,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1334 82),Z2185,Z3498⟩,⟨Z648,Z1512,Z2511,Z3741⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),Z2753,Z3899⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4019 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,(R u48 Z2029 48),(R u126 Z3221 126)⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,Z1400,(R u48 Z2242 48),Z3582⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1588 95) 127),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z969,(R u98 Z1839 98),(R Z2802 u114 114),Z3924⟩⟩,⟨⟨⟨Z318,Z4040,Z318,Z318⟩,Z1241,Z2076,Z3319⟩,⟨Z534,Z1436,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3637⟩,⟨Z780,(R Z1630 u31 31),Z2655,Z3817⟩,⟨(R u82 Z1009 82),Z1886,(R (R Z2910 u119 119) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R u98 Z1950 98),Z2981⟩,⟨⟨Z399,Z4071,Z399,Z399⟩,(R u18 Z1303 18),(R u34 Z2134 34),Z3460⟩,⟨Z621,(R u95 Z1475 95),(R u63 Z2402 63),Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,Z2706,Z3866⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4005,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u95 Z1169 95),(R (R Z2009 u111 111) u119 119),Z3091⟩,⟨⟨(R u65 Z440 65),(R Z4114 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1349,(R Z2195 u59 59),Z3517⟩,⟨Z654,(R u126 Z1533 126),(R (R Z2537 u97 97) u114 114),Z3747⟩,⟨Z926,(R u34 Z1801 34),(R Z2778 u62 62),Z3903⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4024 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1222,Z2041,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z513,Z4147,Z513,Z513⟩,Z1407,(R (R Z2271 u107 107) u112 112),Z3596⟩,⟨Z729,(R u127 (R u95 Z1595 95) 127),Z2624,Z3792⟩,⟨(R u18 Z973 18),Z1852,Z2875,Z3934⟩⟩,⟨⟨⟨Z331,Z4046,Z331,Z331⟩,Z1254,Z2086,Z3327⟩,⟨(R Z563 u107 107),Z1440,(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z785,(R Z1658 u128 128),Z2670,Z3830⟩,⟨Z1023,Z1894,Z2922,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3963 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z1905,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z340,(R Z4054 u107 107),Z340,Z340⟩,Z1277,Z2100,Z3339⟩,⟨Z590,Z1447,(R u48 Z2344 48),Z3665⟩,⟨(R u48 Z792 48),(R u34 Z1719 34),Z2680,Z3840⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z1971,Z2995⟩,⟨⟨Z404,Z4077,Z404,Z404⟩,(R u82 Z1319 82),(R u98 Z2157 98),Z3467⟩,⟨Z632,(R u95 Z1485 95),(R u48 Z2456 48),Z3721⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,(R (R Z2726 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4010,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1199,(R u48 Z2016 48),Z3111⟩,⟨⟨(R u65 Z449 65),(R Z4121 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2228 48),Z3564⟩,⟨Z665,(R u126 Z1541 126),(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨Z952,Z1824,(R u126 Z2787 126),Z3913⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4031 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1227,Z2056,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,Z1420,Z2283,Z3616⟩,⟨(R Z749 u31 31),Z1606,(R Z2643 u119 119),Z3800⟩,⟨(R u18 Z985 18),Z1868,(R Z2884 u55 55),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z345,Z4060,Z345,Z345⟩,Z1286,(R (R Z2116 u97 97) u107 107),Z3385⟩,⟨Z614,Z1464,(R u63 (R u48 Z2390 48) 63),Z3684⟩,⟨Z811,(R u98 Z1735 98),Z2691,Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3987,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),(R Z1984 u55 55),(R u126 Z3004 126)⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1329 82),Z2172,Z3493⟩,⟨Z638,Z1501,(R u48 Z2460 48),Z3735⟩,⟨(R u18 (R Z900 u2 2) 18),Z1782,(R (R Z2748 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4014,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1205 u23 23),Z2021,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,Z1394,Z2233,Z3577⟩,⟨(R Z720 u110 110),Z1547,Z2598,Z3765⟩,⟨Z963,(R u98 Z1829 98),(R u126 Z2794 126),Z3919⟩⟩,⟨⟨⟨Z305,Z4036,Z305,Z305⟩,Z1235,Z2065,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z531,Z4163,Z531,Z531⟩,Z1430,(R Z2300 u61 61),Z3632⟩,⟨(R Z772 u111 111),Z1623,Z2647,Z3810⟩,⟨(R u82 Z1000 82),Z1877,(R (R Z2906 u119 119) u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3973,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u98 Z1937 98),Z2965⟩,⟨⟨Z386,Z4067,Z386,Z386⟩,(R u18 Z1293 18),(R u34 Z2125 34),Z3437⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3691⟩,⟨Z820,Z1746,(R Z2697 u114 114),Z3860⟩⟩,⟨⟨⟨Z172,(R Z3995 u107 107),Z172,Z172⟩,(R u95 Z1160 95),(R (R Z2005 u111 111) u119 119),Z3085⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R Z2191 u59 59),Z3500⟩,⟨Z650,Z1514,Z2512,Z3742⟩,⟨(R u82 Z910 82),(R (R Z1796 u97 97) u107 107),Z2756,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4020 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1215,(R u48 Z2031 48),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4141,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1401,Z2265,Z3589⟩,⟨Z724,(R u127 (R u95 Z1589 95) 127),(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨Z970,(R u98 Z1840 98),Z2859,Z3925⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4042,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1242,Z2077,Z3321⟩,⟨Z539,Z1437,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3639⟩,⟨(R u48 Z781 48),(R Z1631 u31 31),Z2656,Z3823⟩,⟨(R u82 Z1011 82),Z1888,Z2912,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),Z1958,(R Z2990 u62 62)⟩,⟨⟨Z400,Z4073,Z400,Z400⟩,(R u18 Z1305 18),(R u34 Z2135 34),Z3462⟩,⟨Z622,(R u95 Z1476 95),(R u48 Z2446 48),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,Z2707,Z3868⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1178 u119 119),(R (R Z2010 u111 111) u119 119),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z441 65),(R Z4116 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1362 u31 31),(R Z2196 u59 59),Z3521⟩,⟨Z657,(R u126 Z1535 126),(R (R Z2538 u97 97) u114 114),Z3749⟩,⟨Z937,(R u34 Z1802 34),(R Z2779 u62 62),Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4026 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1223,Z2043,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,Z1411,(R (R Z2272 u107 107) u112 112),Z3598⟩,⟨Z735,(R u127 (R u95 Z1597 95) 127),Z2630,Z3793⟩,⟨(R u18 Z974 18),Z1854,Z2878,Z3935⟩⟩,⟨⟨⟨Z332,Z4047,Z332,Z332⟩,Z1265,Z2088,Z3328⟩,⟨(R Z564 u107 107),Z1441,(R u48 Z2330 48),Z3651⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1663 1) 34),Z2671,Z3831⟩,⟨Z1032,Z1898,Z2932,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1059,(R u34 Z1906 34),Z2946⟩,⟨⟨Z341,Z4055,Z341,Z341⟩,Z1280,Z2109,Z3341⟩,⟨Z605,Z1452,(R Z2354 u62 62),Z3670⟩,⟨(R u48 Z793 48),(R u34 Z1720 34),Z2681,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),(R Z1979 u55 55),(R u126 Z2997 126)⟩,⟨⟨Z405,(R Z4081 u107 107),Z405,Z405⟩,(R u82 Z1322 82),(R u98 Z2158 98),Z3488⟩,⟨Z633,(R u95 Z1487 95),(R u48 Z2457 48),Z3722⟩,⟨(R u82 (R u65 Z864 65) 82),Z1770,Z2732,Z3883⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1200,Z2017,Z3112⟩,⟨⟨(R u65 Z450 65),(R Z4122 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u95 Z1368 95),(R u48 Z2229 48),Z3572⟩,⟨Z671,(R u126 Z1542 126),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨Z953,(R u98 Z1826 98),(R u126 Z2788 126),Z3914⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4032 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1228,(R Z2059 u112 112),(R u63 Z3271 63)⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,Z1424,Z2285,Z3618⟩,⟨(R Z750 u31 31),Z1617,(R Z2644 u123 123),Z3801⟩,⟨(R u82 Z997 82),Z1872,Z2897,(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3969,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1071,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z346,Z4061,Z346,Z346⟩,Z1287,Z2117,Z3399⟩,⟨Z615,(R Z1468 u31 31),(R u63 (R u48 Z2392 48) 63),Z3686⟩,⟨Z814,(R u98 Z1736 98),Z2692,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3988,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,Z1985,(R u126 Z3010 126)⟩,⟨⟨(R u1 Z420 1),Z4106,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1331 82),Z2174,Z3495⟩,⟨Z643,Z1502,Z2488,Z3737⟩,⟨(R u82 Z903 82),Z1791,(R (R Z2750 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4017 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1211,(R u48 Z2025 48),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z492,Z4129,Z492,Z492⟩,Z1395,(R u48 Z2235 48),Z3578⟩,⟨(R Z721 u110 110),(R u127 (R u95 Z1583 95) 127),Z2604,Z3773⟩,⟨Z964,(R u98 Z1836 98),Z2795,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z309,Z4038,Z309,Z309⟩,Z1236,Z2067,Z3317⟩,⟨⟨Z532,Z4165,Z532,Z532⟩,Z1432,(R Z2302 u61 61),Z3633⟩,⟨Z777,(R Z1627 u31 31),Z2652,Z3813⟩,⟨(R u82 Z1007 82),Z1880,(R (R Z2907 u119 119) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R u98 Z1938 98),Z2968⟩,⟨⟨Z388,(R Z4068 u107 107),Z388,Z388⟩,(R u18 Z1297 18),(R u34 Z2128 34),Z3439⟩,⟨Z619,(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3697⟩,⟨(R Z827 u112 112),Z1751,(R Z2699 u114 114),Z3861⟩⟩,⟨⟨⟨Z184,(R Z3996 u107 107),Z184,Z184⟩,Z1161,(R Z2006 u111 111),Z3086⟩,⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,Z2192,Z3503⟩,⟨Z651,(R Z1525 u62 62),Z2513,Z3745⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1799,Z2757,Z3901⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4022 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1216,Z2034,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4143,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1403,Z2269,Z3591⟩,⟨Z725,(R u127 (R u95 Z1592 95) 127),(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2871,(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z329,Z4044,Z329,Z329⟩,Z1247,Z2080,Z3323⟩,⟨Z543,Z1438,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3641⟩,⟨Z783,(R u95 Z1633 95),Z2664,Z3826⟩,⟨(R u82 Z1012 82),Z1892,Z2920,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3979,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),Z1959,(R Z2991 u62 62)⟩,⟨⟨Z401,Z4074,Z401,Z401⟩,(R u18 Z1306 18),(R u98 Z2145 98),Z3463⟩,⟨Z628,Z1478,(R u48 Z2448 48),Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,(R (R Z2721 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4007,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,Z2011,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z443 65),(R Z4118 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3524⟩,⟨Z659,(R u126 Z1536 126),(R (R Z2539 u97 97) u114 114),Z3756⟩,⟨(R Z938 u23 23),(R u34 Z1810 34),(R u126 Z2781 126),(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z275,(R Z4028 u23 23),Z275,Z275⟩,Z1224,Z2044,(R u63 Z3235 63)⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,Z1412,(R (R Z2274 u107 107) u112 112),Z3602⟩,⟨(R Z745 u31 31),(R u127 (R u95 Z1598 95) 127),Z2636,Z3794⟩,⟨(R u18 Z981 18),Z1860,(R Z2880 u55 55),Z3937⟩⟩,⟨⟨⟨Z333,Z4048,Z333,Z333⟩,Z1268,Z2089,Z3333⟩,⟨Z565,Z1442,(R u48 Z2331 48),Z3654⟩,⟨(R u48 Z787 48),(R u34 (R u1 Z1666 1) 34),Z2673,Z3833⟩,⟨Z1043,(R Z1900 u97 97),(R (R Z2933 u59 59) u61 61),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
