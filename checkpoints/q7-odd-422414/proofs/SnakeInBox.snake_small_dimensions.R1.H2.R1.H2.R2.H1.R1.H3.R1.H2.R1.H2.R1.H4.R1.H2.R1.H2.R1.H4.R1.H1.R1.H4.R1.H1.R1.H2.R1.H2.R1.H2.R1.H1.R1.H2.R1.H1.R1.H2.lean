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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 7047094345) (lf 59930564993069)) (node (node (lf 96216999387275) (lf 128653464518686) (lf 96216999387275) (lf 96216999387275)) (lf 35737416572945) (lf 936862535504150670) (lf 66528305946681)) (node (node (lf 87421443301511) (lf 12885729344) (lf 87421443301511) (lf 87421443301511)) (lf 1396146674501828630) (lf 118761350283414) (lf 3162407)) (node (lf 103914386186389) (lf 12685107381) (lf 133056612294818) (lf 3490139))) (node (node (node (lf 4764917767) (lf 9664503824) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 58829174317131) (lf 62129454063665)) (node (node (lf 79724190736521) (lf 14630469667) (lf 79724190736521) (lf 79724190736521)) (lf 132503030800529) (lf 132505178595533) (lf 1999084)) (node (node (lf 84122774184073) (lf 128656685744206) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023605) (lf 136903761928345) (lf 3473719)) (node (lf 10805829783) (lf 1532063) (lf 127558852821158) (lf 3342691))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 129206509461643) (lf 64329148555315)) (node (node (lf 3422773267) (lf 13825851470) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 16309199059) (lf 3195139)) (node (node (lf 50029859676187) (lf 133056342933606) (lf 50029859676187) (lf 50029859676187)) (lf 9150449853405433594024) (lf 120410617757850) (lf 3547567)) (node (lf 2214797329) (lf 581699) (lf 132506789404873) (lf 3178861))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 15906513101) (lf 66528305913909)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (lf 4094074901) (lf 7852499029) (lf 3490073)) (node (lf 102814874558603) (lf 103916399583387) (lf 6241853473) (lf 3408207)) (node (lf 1466531) (lf 12027628456416746422278) (lf 58830516477995) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 14564270279) (lf 132507057873101)) (node (node (lf 113809185431687) (lf 1425443) (lf 113809185431687) (lf 113809185431687)) (lf 11216124826914660876304) (lf 1712209) (lf 13872528070710125068344)) (node (node (lf 10268893319) (lf 133053792796736) (lf 10268893319) (lf 10268893319)) (lf 12416639127) (lf 8120901717) (lf 3195179)) (node (lf 846764701413228692) (lf 12953559221) (lf 958565) (lf 3277149))) (node (node (node (lf 13355786375) (lf 133050571571216) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 58829979607051) (lf 13577380161131920359472)) (node (node (lf 114910844559497) (lf 15704342563) (lf 114910844559497) (lf 114910844559497)) (lf 8855301943827363070096) (lf 132505178595473) (lf 16376496316)) (node (node (lf 119307280507017) (lf 14630559834) (lf 119307280507017) (lf 119307280507017)) (lf 136901614297269) (lf 51133398278171) (lf 3359035)) (node (lf 1318945) (lf 864793395251757214) (lf 127008761233574) (lf 3457383))) (node (node (node (lf 5033287691) (lf 136349643374616) (lf 5033287691) (lf 5033287691)) (lf 6862972516324592599178) (lf 1053962173263995018) (lf 1666395641519816754)) (node (node (lf 12013707411) (lf 15704899690) (lf 12013707411) (lf 12013707411)) (lf 133602810945683) (lf 133604958691475) (lf 3326211)) (node (node (lf 32437673615371) (lf 136355146301546) (lf 32437673615371) (lf 32437673615371)) (lf 33539064487963) (lf 6241869853) (lf 3260741)) (node (lf 88521357631633) (lf 598083) (lf 136905372803273) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 1695823) (lf 136905641320661)) (node (node (lf 954862087250813074) (lf 12482797626) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 14295916693) (lf 3359007)) (node (lf 120407194820747) (lf 846779546229620890) (lf 12987084340327049003088) (lf 3211601)) (node (lf 1384611) (lf 113812943986823) (lf 1630361895557480490) (lf 3342709)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 15638077641) (lf 16175177933)) (node (node (lf 113810124955787) (lf 12482723875) (lf 113810124955787) (lf 113810124955787)) (lf 97318524493969) (lf 5436465169) (lf 136905641238713)) (node (node (lf 10671546503) (lf 15435874371) (lf 10671546503) (lf 10671546503)) (lf 1515577) (lf 8120901657) (lf 3211569)) (node (lf 1302559) (lf 12684992669) (lf 1612345848116297798) (lf 3375457))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 120410416455883) (lf 132506789224625)) (node (node (lf 7674638247921714299016) (lf 16241279011) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439150206995) (lf 941365585509941392) (lf 8658034801)) (node (node (lf 7969714099905612644488) (lf 133055537627226) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 12765570287955625000986) (lf 3277117)) (node (lf 35736342749209) (lf 35738221944865) (lf 66527500755017) (lf 3309929))) (node (node (node (lf 9597722763) (lf 11678220316) (lf 9597722763) (lf 9597722763)) (lf 4094009387) (lf 6241755211) (lf 134706483585203)) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 133605361344659) (lf 3514795)) (node (lf 50031738707979) (lf 1414163272303001642) (lf 6376087631) (lf 3211591)) (node (lf 106113677893777) (lf 11953940565911115726914) (lf 1117024664621465768) (lf 3482023))) (node (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 12322848423588720623686) (lf 16712114389)) (node (node (lf 17044108140551) (lf 126456320278586) (lf 17044108140551) (lf 17044108140551)) (lf 12416622741) (lf 1098997070630109332) (lf 3490079)) (node (lf 6862900449933387776138) (lf 35738222026781) (lf 1859683) (lf 3293523)) (node (lf 1482921) (lf 13893165191) (lf 129758144512202) (lf 3449251)))) (node (node (node (node (lf 1543626759) (lf 105562780467216) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 15638012041) (lf 1080994218401956012)) (node (node (lf 113811198828687) (lf 548899) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 7583965257) (lf 136905573990584)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 16711885001) (lf 3391797)) (node (lf 10551960966121102983182) (lf 1581231) (lf 128108608643271) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 105563317338136) (lf 84122371432583) (lf 84122371432583)) (lf 10994520700901422022666) (lf 120410282221707) (lf 132506722107568)) (node (node (lf 1204243) (lf 12215238710) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 63228026183699) (lf 8657969217)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 14698561738) (lf 3440961)) (node (lf 4362346527) (lf 11806492703664571285536) (lf 108807456308923179341512744) (lf 3441003))) (node (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 7315628109) (lf 133605831098546)) (node (node (lf 7748434236364146507923) (lf 119858981978166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 6241820755) (lf 3244303)) (node (lf 87421711769739) (lf 12685107379) (lf 6376087631) (lf 3195211)) (node (lf 417827) (lf 14228750536) (lf 1925227) (lf 3424627))) (node (node (node (lf 43432789794827) (lf 113260301500446) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 114912858300615) (lf 1117027414004367540)) (node (node (lf 10256524826167014998022) (lf 136351925076026) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1499191) (lf 14161600663) (lf 3227941)) (node (lf 1286173) (lf 11658617006051033448476) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 56628540153895) (lf 1646665) (lf 129207784521898) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (lf 127005875314855) (lf 5436416009) (lf 13429720636300764741676)) (node (node (lf 113809185431691) (lf 131951999451166) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446953) (lf 114363102478478) (lf 66527500640313)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (lf 1396146674501730326) (lf 14497136790) (lf 3211559)) (node (lf 103914386186381) (lf 103916399599773) (lf 827491) (lf 3539291))) (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 58829979639883) (lf 13577380161132188991568)) (node (node (lf 114908697059469) (lf 14631067738) (lf 114908697059469) (lf 114908697059469)) (lf 132504104607889) (lf 114912858316945) (lf 16376496316)) (node (node (lf 101715094462613) (lf 131955220676686) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023593) (lf 1117012018828214424) (lf 3506487)) (node (lf 10805829775) (lf 1499311) (lf 1044962122311188646) (lf 3359079))) (node (node (node (lf 1138699) (lf 128653061865496) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 129207314768011) (lf 64329148424243)) (node (node (lf 5570256915) (lf 14631157850) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 14295916691) (lf 3227907)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405433594008) (lf 120410617757850) (lf 3178821)) (node (lf 4362346521) (lf 614467) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 7453250302387237781643) (lf 128653330300956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 14027432077) (lf 13724904574675183108148)) (node (node (lf 117108525670547) (lf 133053121708086) (lf 117108525670547) (lf 117108525670547)) (lf 7852236853) (lf 6241820693) (lf 3244315)) (node (lf 120407060603019) (lf 12550824107) (lf 8657805393) (lf 3457359)) (node (lf 1859747) (lf 12027736542807803314182) (lf 1630362445917470794) (lf 3228021)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 15638012103) (lf 132507057873069)) (node (node (lf 96217938927759) (lf 1425571) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783085) (lf 5436465229) (lf 13872528070709319761976)) (node (node (lf 12282175639) (lf 136352327729216) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 5973385241) (lf 3244331)) (node (lf 846764701413228684) (lf 12953559213) (lf 1892455) (lf 3293533))) (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 99739700883462732043010058) (lf 132507057856721)) (node (node (lf 114910844690577) (lf 15704809578) (lf 114910844690577) (lf 114910844690577)) (lf 1466419) (lf 132505178579089) (lf 16376496316)) (node (node (lf 119307817394325) (lf 126458467762266) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184567) (lf 51133398212635) (lf 3391803)) (node (lf 18144022470681) (lf 1581121) (lf 1908841) (lf 3506535))) (node (node (node (lf 2885902347) (lf 86871887822876) (lf 2885902347) (lf 2885902347)) (lf 8633913990596238000266) (lf 1053962173398212746) (lf 1666395641519685682)) (node (node (lf 14161191059) (lf 16107552880) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 16309248211) (lf 3350935)) (node (node (lf 50029859659787) (lf 133057014022256) (lf 50029859659787) (lf 50029859659787)) (lf 33539064422427) (lf 6241820701) (lf 3293509)) (node (lf 88521357598865) (lf 630857) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 11879702699) (lf 44535523139655) (lf 136905641320629)) (node (node (lf 954862087519248530) (lf 113262180548666) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 16443449557) (lf 3408159)) (node (lf 120409073901723) (lf 1548349) (lf 12987084340327049003040) (lf 3244369)) (node (lf 1417379) (lf 15503794375) (lf 130307900334283) (lf 3252619)))) (node (node (node (node (lf 89070240874630) (lf 11678122000) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 14027399305) (lf 16175177901)) (node (node (lf 113811198697611) (lf 12483584058) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849705) (lf 62127843434513) (lf 136905641107641)) (node (node (lf 12282224791) (lf 15704342595) (lf 12282224791) (lf 12282224791)) (lf 35737953558581) (lf 12691900403601361141784) (lf 3244337)) (node (lf 18144022454287) (lf 7084401006900703232156) (lf 1612345848116297766) (lf 3440993))) (node (node (node (lf 13355901063) (lf 11678187544) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 129206509478091) (lf 132506990739664)) (node (node (lf 7674638256168252850316) (lf 16241680498) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878454323) (lf 1080978823225868432) (lf 1056889)) (node (node (lf 7969822190145161576596) (lf 136354072559706) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 12765570287955624935450) (lf 3350935)) (node (lf 2214846489) (lf 35737953509409) (lf 66527500754985) (lf 3342697))) (node (node (node (lf 10403029131) (lf 100066027552796) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 7315497035) (lf 134156727894226)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 1089990970819895442) (lf 3547567)) (node (lf 85231410240267290920763402) (lf 1414163272303001626) (lf 778331) (lf 3293511)) (node (lf 864779649745617040) (lf 1679561) (lf 1080992019110232232) (lf 3506545))) (node (node (node (lf 17043571204107) (lf 102265185058846) (lf 17043571204107) (lf 17043571204107)) (lf 11879702671) (lf 12322848423588720623630) (lf 16712114357)) (node (node (lf 30238650343447) (lf 128655343566906) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 14564352199) (lf 3522847)) (node (lf 8043618172539944263826) (lf 33539064438813) (lf 63229100089443) (lf 3342675)) (node (lf 1482925) (lf 127007486173319) (lf 129758144512170) (lf 3539321)))) (node (node (node (node (lf 2617368583) (lf 9664225296) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 8560262142083443769480) (lf 1974385)) (node (node (lf 6420178585566483398790) (lf 1335363) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132504104607917) (lf 5436416017) (lf 136904768684216)) (node (node (lf 31337759301653) (lf 119860592590926) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136297) (lf 14564270233) (lf 3359031)) (node (lf 10551960966121102950414) (lf 1581215) (lf 128108608643239) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 10201096216) (lf 92918464454791) (lf 92918464454791)) (lf 10994736873683535806474) (lf 129206375243915) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 12483674170) (lf 1812111379) (lf 1812111379)) (lf 63225878437907) (lf 12470404363979179180050) (lf 1056833)) (node (node (lf 17044376608787) (lf 16241279077) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184537) (lf 120410617757850) (lf 3473729)) (node (lf 2214830105) (lf 11806492703664302850080) (lf 108807751456828358694338600) (lf 3457387))) (node (node (node (lf 13624270987) (lf 113260167282716) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 14027432139) (lf 2007157)) (node (node (lf 46732801122323) (lf 12214640694) (lf 46732801122323) (lf 46732801122323)) (lf 7852171315) (lf 7852433491) (lf 3326223)) (node (lf 120407194837147) (lf 12685107371) (lf 6376087583) (lf 3244363)) (node (lf 811043) (lf 1630279) (lf 59930565173323) (lf 3473779))) (node (node (node (lf 43432789794823) (lf 119857371365406) (lf 43432789794823) (lf 43432789794823)) (lf 1450033) (lf 114912858300559) (lf 2039929)) (node (node (lf 10256632912558071889926) (lf 12885450816) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 31339772796967) (lf 14497235142) (lf 3260709)) (node (lf 85837127663781805736280084) (lf 11658630518499183001628) (lf 133606435250403) (lf 3391835)) (node (lf 56628540137479) (lf 5973286983) (lf 1941613) (lf 3359103))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506559) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127004935774343) (lf 7047159881) (lf 13429734148748914294828)) (node (node (lf 87420906365063) (lf 133051511095326) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 114363102445710) (lf 13872528070710125199448)) (node (node (lf 10671562903) (lf 128655746220096) (lf 10671562903) (lf 10671562903)) (lf 1396146124410372118) (lf 14094483606) (lf 3309863)) (node (lf 6936696433977169445004) (lf 12685107373) (lf 860261) (lf 3178845))) (node (node (node (lf 10134560903) (lf 128652524994576) (lf 10134560903) (lf 10134560903)) (lf 15637749927) (lf 50033081278475) (lf 13577380161132188991536)) (node (node (lf 114908697043081) (lf 15435874339) (lf 114908697043081) (lf 114908697043081)) (lf 7084346957107568115856) (lf 132505178595529) (lf 1999036)) (node (node (lf 119307280507029) (lf 133054732320846) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023577) (lf 1794139) (lf 3522871)) (node (lf 10671546511) (lf 1499295) (lf 1044962122311188646) (lf 3408231))) (node (node (node (lf 1812062219) (lf 131951596797976) (lf 1812062219) (lf 1812062219)) (lf 129205167055019) (lf 981897982156300426) (lf 63228563054643)) (node (node (lf 5570453523) (lf 1425509) (lf 5570453523) (lf 5570453523)) (lf 102816485367955) (lf 133605361361107) (lf 3260675)) (node (node (lf 32437673615379) (lf 131957099724906) (lf 32437673615379) (lf 32437673615379)) (lf 9150449853405433495704) (lf 6241869909) (lf 3195205)) (node (lf 4362346513) (lf 680003) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 15906480269) (lf 13724918087123332661300)) (node (node (lf 99516339658901) (lf 136351656640566) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025198314593337364) (lf 14564368595) (lf 3293467)) (node (lf 120409073885339) (lf 12550824091) (lf 6241787937) (lf 3490127)) (node (lf 434221) (lf 13893181639) (lf 1630362445917470762) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 86871082516496) (lf 1204363) (lf 1204363)) (lf 8486322021408760414342) (lf 13490512009) (lf 15906726093)) (node (node (lf 113810124972175) (lf 12214255651) (lf 113810124972175) (lf 113810124972175)) (lf 97318524526737) (lf 5436465225) (lf 113643749955257345633878072)) (node (node (lf 10671546515) (lf 13825065027) (lf 10671546515) (lf 10671546515)) (lf 12282388631) (lf 8120901705) (lf 3309867)) (node (lf 846763051944411276) (lf 12953559197) (lf 57731273482311) (lf 3342685))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 99740291179273090748661770) (lf 132507057856689)) (node (node (lf 6493974569610265067656) (lf 16107044899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284441139) (lf 132505178546321) (lf 1056863)) (node (node (lf 119307280490633) (lf 128657491050586) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 50033349713947) (lf 3522875)) (node (lf 35736342749213) (lf 35738222010417) (lf 66528037642343) (lf 3211625))) (node (node (node (lf 5033385995) (lf 10469269532) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 1679437) (lf 1666395090623021106)) (node (node (lf 10403111059) (lf 16241770610) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 14698569875) (lf 3449251)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (lf 32439015923739) (lf 6241755165) (lf 3342661)) (node (lf 88521223381137) (lf 696393) (lf 132506789159081) (lf 3441009))) (node (node (node (lf 918828891648401546) (lf 10940039198) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510351) (lf 44535523139599) (lf 16443662549)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 14564368533) (lf 3440927)) (node (lf 120409073868947) (lf 35738222026805) (lf 12987084340327048937504) (lf 3162451)) (node (lf 1482915) (lf 13490512007) (lf 130307900137643) (lf 3375481)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 15638143177) (lf 132507057627309)) (node (node (lf 113810124955783) (lf 12885426211) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783057) (lf 7583965261) (lf 136905574121688)) (node (node (lf 12282159239) (lf 16107044931) (lf 12282159239) (lf 12282159239)) (lf 35737953558569) (lf 16711885013) (lf 3162419)) (node (lf 17044242358287) (lf 1581243) (lf 1612345848116068390) (lf 3473761))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 58827831877675) (lf 113813212455051) (lf 132506990739632)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284424723) (lf 1728595) (lf 8658034753)) (node (node (lf 7969822190145161576584) (lf 15435874405) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 12765570287405265141786) (lf 3375425)) (node (lf 35736342749201) (lf 11806492703664571351088) (lf 66528037642313) (lf 3359083))) (node (node (node (lf 13624254603) (lf 102265050841116) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 6241787981) (lf 134156727894194)) (node (node (lf 14161240211) (lf 12214362166) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 1744981) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 778319) (lf 3342663)) (node (lf 319523) (lf 1745097) (lf 1117020816129196200) (lf 3359091))) (node (node (node (lf 17043571204103) (lf 105563719991326) (lf 17043571204103) (lf 17043571204103)) (lf 11745452175) (lf 12322848423588720590862) (lf 136905641074869)) (node (node (lf 30238650327059) (lf 131953878499386) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 14564352151) (lf 3178789)) (node (lf 8043618172539944263818) (lf 35738221977629) (lf 106993846205060452603936802) (lf 3178841)) (node (lf 98967590600866) (lf 15503777927) (lf 1062978719843958954) (lf 3187075)))) (node (node (node (node (lf 4764852231) (lf 113259361976336) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 1663051) (lf 62129722695761)) (node (node (lf 7600842271574514024582) (lf 13825064995) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030833297) (lf 7583965201) (lf 1121530463204868280)) (node (node (lf 84628054252200188107210772) (lf 13825253454) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136281) (lf 16711884953) (lf 3408183)) (node (lf 10551960965571011592206) (lf 1532087) (lf 128108608413863) (lf 3162467))) (node (node (node (lf 110510650499207) (lf 113259898847256) (lf 110510650499207) (lf 110510650499207)) (lf 129204361732267) (lf 129207314800843) (lf 1990771)) (node (node (lf 3422740499) (lf 12886327360) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 12470512450370236071954) (lf 3162371)) (node (node (lf 17044376608779) (lf 16643981413) (lf 17044376608779) (lf 17044376608779)) (lf 136901614182553) (lf 14698561690) (lf 3506497)) (node (lf 2214830097) (lf 12953559217) (lf 108807751488355205353373736) (lf 3506539))) (node (node (node (lf 11476885643) (lf 119857237147676) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 15906480331) (lf 66528306159701)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 6241853525) (lf 3162391)) (node (lf 102814874558611) (lf 103916399648939) (lf 6375989279) (lf 3342667)) (node (lf 1368227) (lf 56630151028807) (lf 59930565173291) (lf 3506547))) (node (node (node (lf 9961593089371192508422) (lf 10604027934) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 35737416605713) (lf 113813078204559) (lf 66528306077785)) (node (node (lf 87421443301523) (lf 113262583201856) (lf 87421443301523) (lf 87421443301523)) (lf 31339772796951) (lf 118761350283414) (lf 3309861)) (node (lf 103914654638235) (lf 12953559227) (lf 128658297348258) (lf 3440987)) (node (lf 10846928731713944436742) (lf 7047028807) (lf 62129722712141) (lf 3383707))))) (node (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 14027399367) (lf 16175177963)) (node (node (lf 96216999387271) (lf 136350046027806) (lf 96216999387271) (lf 96216999387271)) (lf 11215908654132547092496) (lf 113813011087502) (lf 13872528070710125199416)) (node (node (lf 100615582834823) (lf 131954281152576) (lf 100615582834823) (lf 100615582834823)) (lf 12416639143) (lf 1777753) (lf 3162411)) (node (lf 720662262378037388) (lf 12685107357) (lf 893029) (lf 3244381))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 58829174300683) (lf 13577380161132188794928)) (node (node (lf 114910844559501) (lf 15436374118) (lf 114910844559501) (lf 114910844559501)) (lf 8855301943827497320616) (lf 114912858284177) (lf 1933500)) (node (node (lf 119307817394327) (lf 136353267253326) (lf 119307817394327) (lf 119307817394327)) (lf 94298575369917379513745432) (lf 51133398278219) (lf 3211577)) (node (lf 720663361889681550) (lf 1433759) (lf 127558852591782) (lf 3424615))) (node (node (node (lf 2885804043) (lf 133051108442136) (lf 2885804043) (lf 2885804043)) (lf 129204361715851) (lf 1053955576194228362) (lf 1666395641519816786)) (node (node (lf 10403094675) (lf 15436464230) (lf 10403094675) (lf 10403094675)) (lf 133603213615283) (lf 120410819158163) (lf 3293443)) (node (node (lf 50029859659795) (lf 133056611369066) (lf 50029859659795) (lf 50029859659795)) (lf 33539064487979) (lf 6241869901) (lf 3227973)) (node (lf 88521357631641) (lf 811075) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 112709673787531) (lf 133051376877596) (lf 112709673787531) (lf 112709673787531)) (lf 15906349229) (lf 1062963875027697804) (lf 16712114419)) (node (node (lf 117108525703317) (lf 105565599039546) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 16443416787) (lf 3522845)) (node (lf 120407194820755) (lf 12550758555) (lf 5973352481) (lf 3539279)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 1630362445917274154) (lf 3309941)))) (node (node (node (node (lf 1335435) (lf 9663963152) (lf 1335435) (lf 1335435)) (lf 8486322024707295297670) (lf 14564335817) (lf 15906726061)) (node (node (lf 113811198713999) (lf 12215148598) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849709) (lf 7583965263) (lf 136905641238745)) (node (node (lf 12282159251) (lf 14630469699) (lf 12282159251) (lf 12282159251)) (lf 12282290327) (lf 5973286937) (lf 3326251)) (node (lf 846764701413179532) (lf 12685058205) (lf 57731273482279) (lf 3318163))) (node (node (node (lf 13355835527) (lf 86871619387416) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 99740291233316286277107722) (lf 132507057660081)) (node (node (lf 7674566190327676371080) (lf 16107462768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225610018867) (lf 1080978823360118984) (lf 25636634718)) (node (node (lf 6789122479188201341064) (lf 131956025983066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 12765570287955625001034) (lf 3178813)) (node (lf 2214846493) (lf 35738222010401) (lf 62129454243913) (lf 3260777))) (node (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (lf 3288703019) (lf 5436448843) (lf 134706483716307)) (node (node (lf 12013723795) (lf 16644423800) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 16309182611) (lf 3482023)) (node (node (lf 50031738707987) (lf 136355683172466) (lf 50031738707987) (lf 50031738707987)) (lf 11584825526706189451290) (lf 12839352759550854397980) (lf 3162439)) (node (lf 106113677893785) (lf 696397) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 918828892453707914) (lf 11678236702) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879702695) (lf 43435743043599) (lf 16443662517)) (node (node (lf 17044108140563) (lf 12483076154) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 16443416725) (lf 3473695)) (node (lf 120409073868939) (lf 35738222026797) (lf 12987084340326780502048) (lf 3277139)) (node (lf 1417385) (lf 15503843527) (lf 129207851638955) (lf 3424633)))) (node (node (node (node (lf 1006706695) (lf 102264245534736) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 14564270217) (lf 15906480301)) (node (node (lf 113811198697607) (lf 12886237248) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607919) (lf 5436448785) (lf 136905574121656)) (node (node (lf 6715326495144419672198) (lf 16241279043) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 14564368537) (lf 3277107)) (node (lf 10551960966121102983190) (lf 1581239) (lf 1612345298024710182) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 102264782405656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831861259) (lf 129207314784459) (lf 132506990543024)) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 63228026200147) (lf 1056881)) (node (node (lf 7969822190145161560200) (lf 15704342629) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 120410684874907) (lf 3408193)) (node (lf 2214846481) (lf 11806492703664571351072) (lf 66528037642281) (lf 3391851))) (node (node (node (lf 10403045515) (lf 105563585773596) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 7315529805) (lf 134156727763122)) (node (node (lf 14161436819) (lf 113261912113206) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 5973385299) (lf 3211535)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 778271) (lf 3162443)) (node (lf 352291) (lf 1745101) (lf 1117024664621220008) (lf 3391859))) (node (node (node (lf 43432789811215) (lf 10603749406) (lf 43432789811215) (lf 43432789811215)) (lf 11745419407) (lf 12322848423038629232654) (lf 16443416757)) (node (node (lf 30238650327047) (lf 133053390143546) (lf 30238650327047) (lf 30238650327047)) (lf 16443154581) (lf 14564253847) (lf 3195173)) (node (lf 8043618172539877081226) (lf 35738221912093) (lf 106994141352965631956762658) (lf 3211609)) (node (lf 1368103) (lf 1035941177416278150) (lf 129758144315562) (lf 3219847)))) (node (node (node (node (lf 2617434119) (lf 119856431841296) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 50033081294923) (lf 62129722499121)) (node (node (lf 1187857) (lf 13825761358) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 16443613373)) (node (node (lf 84628054252200188107210760) (lf 126457662455886) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542169) (lf 136903762026649) (lf 3424567)) (node (lf 10805829787) (lf 1532079) (lf 127558852821190) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 119856968712216) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431499) (lf 120410416439435) (lf 64329148555347)) (node (node (lf 5570224147) (lf 1425475) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 14698586323) (lf 3187075)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 7084382990303170461848) (lf 14698496154) (lf 3522881)) (node (lf 4362346525) (lf 869298094524989600) (lf 136905372803303) (lf 3539307))) (node (node (node (lf 13624369291) (lf 10469810204) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 13758980237) (lf 66528306159669)) (node (node (lf 117108257235091) (lf 128655075131446) (lf 117108257235091) (lf 117108257235091)) (lf 7852204085) (lf 7852466261) (lf 3211543)) (node (lf 120407060603027) (lf 103916399648923) (lf 6241853521) (lf 3359055)) (node (lf 1400995) (lf 56630151012359) (lf 59930564976683) (lf 3539315))) (node (node (node (lf 87420906365067) (lf 126454441230366) (lf 87420906365067) (lf 87420906365067)) (lf 62126769446957) (lf 114363102478534) (lf 66528306077753)) (node (node (lf 10268893331) (lf 119859653066816) (lf 10268893331) (lf 10268893331)) (lf 1396146674501828646) (lf 14497235094) (lf 3326245)) (node (lf 86322065875085) (lf 103916399665309) (lf 133056343859362) (lf 3473755)) (node (lf 10847144904496058220550) (lf 5973352521) (lf 62129722712109) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180a4a8c4cb09f5 0xa1445e49538b0e 0x123c23849559026 0x253449989270aa2) (w 0x255e2aa84708aa3 0xf1c2c84959891e 0x76c2c9495b8782 0x103c1ec495d83aa)) (q (w 0x121c203848292bf 0x258e3fe87a292c3 0x1cd4374c7fd0dd1 0x1cd24b3c19712cb) (w 0x144442249698ffa 0x5340cb496b929a 0x23e42a981b912db 0x26a4b7c933110e))) (q (q (w 0x128c241497180b2 0x1cfa4bac08f12e7 0x1b4439e473f8da6 0x1fba4bbc6f10776) (w 0x25ee39c89798fe2 0x1fc43e6497d8d0e 0xa141dd47cd8fde 0x2606207852292ff)) (q (w 0xf624c1c57b0b3d 0x1ba43f649858a36 0x1fbc3f88792930f 0x155c2b747ef8ade) (w 0x16b434249898372 0x24ac0a688f09317 0x263e3748790931b 0x1fec35749918336)))) (q (q (q (w 0x1ff43f649938daa 0x265e3fe8790932b 0x1e444ccc7fd0ff5 0x26762b7899b8d5e) (w 0x1ca24cfc9630fd9 0x1e3c37e47298ffa 0x26861e881e70e96 0x1ea24d1c1c50add)) (q (w 0x269e2cb89a58d9e 0x1abc4ccc9990fd9 0x265438d49a99316 0x26ae21e8538932b) (w 0x12124d6c2250bad 0x116c4af49af8056 0x4a4d8c48512bf 0xf941f883d9086a))) (q (q (w 0x26d63fe87ca9367 0x26de25184a707b1 0x1bca4dcc43507b1 0x1fac3e149bb8da6) (w 0x180e1e886030e8e 0x26f6497854910c9 0x201a402c8050d5d 0x1bce37986af0da6)) (q (w 0x21724dfc37110c9 0x15ba4e0c3b706e2 0x140a4e1c49d0382 0x5340cc49c58212) (w 0x121a4e4c1b9138f 0x155c43d49b19362 0x1a0c31449cb8aa6 0x1f2c1dd856f139b))))) (q (q (q (q (w 0x4a4e7c7350f22 0x1c524e8c1e1059e 0xc6417f47158fea 0x101c207850293a7) (w 0x188c4da87a293ab 0xfdc25083d8936b 0x3cc0cd49d7880e 0xb9c16849d98366)) (q (w 0x97412f86a293b7 0x277e394873493bb 0x257a4f0c6070c65 0x147434d49e389ca) (w 0x279e333865693cb 0x21ba4f4c6070be1 0x1e5a4f5c39b0732 0x27be39e89ed8f32))) (q (q (w 0x200c3b1c7d10ec5 0x27ce35d887493e3 0x1d924fac6bb1071 0x1aec42b47658f32) (w 0x1b36366871e93ef 0x1c7e0af81630025 0x1e443bcc7fd0ef1 0x27ee1c6818e93f3)) (q (w 0x239a395c7f90e55 0x1aec47f49fd8d76 0x224c38f88ec93ff 0x228e45180128e3f) (w 0x1c7c0b2815d02c2 0x280644b80128e3f 0x11fa449c8930025 0x20043574a0387de)))) (q (q (q (w 0x281621f88fc9003 0x2612503c4310a7d 0x27bc1dc49858a2e 0x5d400681729413) (w 0x59c0b4801282e7 0x282e3fe871a82eb 0x1bc418186d10e45 0x283636686ec8e47)) (q (w 0x200a447c88f0025 0x1b443784a0f8fa2 0x284e28e86989423 0x1b4636887970ad9) (w 0x1bfa50ac74307a1 0x14f2365c1e70d96 0x199c34c46ff81a2 0x286627c8486942f))) (q (q (w 0x286e47e80911401 0x17ca50ec6670ca9 0x1ff43af4a1f8af6 0x1dea510c7910ebf) (w 0xf942424a238ff2 0x289e3338694944b 0x18da377c7630ddd 0x1acc4854a298c22)) (q (w 0x170c2d34a2b8d76 0x16c04d4a2d8402 0x14e2517c48508fe 0x25a43fd4a31887e) (w 0x23da519c6af0772 0x1652433c86706e2 0x25dc0cd4a358b5a 0x28de445801292ef)))))) (q (q (q (q (q (w 0x220244fc89f0025 0x28ee4428a398ae6 0x155c4364a3d8aae 0x275e4eb8638947f) (w 0x290628b84c309fd 0x290e11082250c71 0x18dc31a84110ba9 0x291e379819a948b)) (q (w 0x292620784150c71 0x17da525c6cf0f9d 0x12ca526c25d04ce 0x1a2a527c3d507ae) (w 0x12123e6c6230f9a 0x7c41a14a5187e6 0x1fc43ec4343868a 0x1f563fe87d4868b))) (q (q (w 0x1ed2529c3f10909 0xda3dac3b712d2 0x1fe438e496987e2 0xfc42434a558fae) (w 0x2966116841a94af 0x4a52dc7ed0d15 0x121252ec111021a 0x277c1a94a5f8912)) (q (w 0x1fd435e4a61876e 0x79c00286f514c7 0x299e32e868894cb 0x1f5a534c5110d11) (w 0xc6448247d78ff2 0x1af40024a6b9292 0x1c6c18046bd8d7e 0x1afe3f682ab0daa)))) (q (q (q (w 0x212236ac0330909 0x22f238dc3170632 0xf62536c8b90632 0x1b4c3964a6f894a) (w 0x29a618e8a688da7 0x17e22bfc1e30afd 0xbfa538c05d00be 0x10f42434a738b1e)) (q (w 0x18dc20884b094eb 0x16c2fc4a778c6a 0xc641dd4a7980b2 0x29f62d6868a94f7) (w 0x1cea53fc6070be5 0x155c43c46cf8d9e 0x272c21e873b8aaa 0x2a0e32d86a09503))) (q (q (w 0x2986356837114c1 0x1a92367c6cf0f9d 0x2a1632d87cf86d6 0x2982543c6070d41) (w 0x155c4174a61856e 0x2a2e18c88749513 0x1932546c55710e1 0x19f43234a8f856e)) (q (w 0x28fe51f80129523 0x1a92549c4eb0cf1 0x17ec5414a9585da 0x155c4374a978c8e) (w 0x2a6e32d86a49533 0x220254ec16d0a79 0x1f443dd4a9f8aae 0x1a9c17a86a09543))))) (q (q (q (q (w 0x2a9615b83529547 0x12123dbc7f90f6d 0x18bc30c4aa7894a 0x2aae2fd86a69553) (w 0x178c3ec87f10f71 0x170431947d98c8e 0x2abe2fd8632955b 0x1db2558c27b0c71)) (q (w 0x2ace3a1876d8fea 0x28da3abc7f50ead 0x25fa55ac0950132 0x19c4352497f8d5a) (w 0x2ae613d8626956f 0x280255dc9551195 0x14e429f80d502d2 0x2afe18e890a957b))) (q (q (w 0x23f2560c3e50a05 0x132c2a14ac38aaa 0x1e9e3f887a6958b 0x23fa3f8c3ef090d) (w 0xf941ec4ac78aa6 0x2b2e2ab88749593 0xd42824acd874a 0x5d42a14acf8062)) (q (w 0x155c47f8875159e 0x11fa568c8970aa6 0x25450d4ad387ca 0xd4243409591fa) (w 0x1554266809511fa 0x154c47f855710ea 0x23fc43a8abd15a2 0x2b2a50dc5530aae)))) (q (q (q (w 0x225c1f7820f074e 0x2af65618035159a 0x1334282810d1595 0x4c55e855311fe) (w 0x281447f4acd912e 0xaa2502c5530aaa 0x28145664ad183e6 0x278c2814acd9436)) (q (w 0x2af450d8acf13c7 0x2af42428acd0062 0x286e5618acd005a 0x18cc31b822b0ba9) (w 0x2af627583d88bab 0x5d4566c3f10a09 0x2b1c29b8acb112e 0x105c4b44acb9586))) (q (q (w 0x26cc1ec8a010a06 0x10fc44b84bf099a 0x2b2c50d853d0862 0x105e563855511fa) (w 0x23fc43a84cd0129 0x11f428285530aae 0x105e561841708d2 0x23f443a8095090d)) (q (w 0x14142aa8557099a 0x14fa04acac7082e 0x23f443a83f102ea 0x154c2aa855711fe) (w 0x25644b8417012a 0x297450280911431 0x23f42ab8875112e 0x5a42a180950aaa))))))) (q (q (q (q (q (q (w 0x155c43a8a5d140a 0x241204ac095112e 0x178a0bac9030ae6 0x196c34a4417952e) (w 0xcfa44bc5ab0a87 0x8b42e9433f85ce 0x2b1a4b4c6950d32 0x2a842f34095812a)) (q (w 0x20c641880129367 0xf440028a630e85 0xab415a8a648e87 0x7a60f48012856b) (w 0x1a9a502c27b0c75 0x13ac3504a1986d6 0x22e418b88329437 0x2a5e2aa88c094c7))) (q (q (w 0x15ba561ca090ad5 0x1e643e94ac7893a 0x2b2e26584fe8fa7 0x271256ac4370a7d) (w 0x10f423f49c5930a 0x1a54116869895af 0x141420484fe95b3 0x99c2f5861895b7)) (q (w 0x1a94350865308ba 0x65c4c7856a95bb 0x2b86265853895bf 0x1a22571c7f90dd5) (w 0x15aa4ccc6af1332 0x288c3ff4ae59336 0x2ba6357852f15cf 0x2bae20f84250e85)))) (q (q (q (w 0x2bb620884070b4d 0x111a577c57b0ca5 0x2bc629e853900be 0x2bce1808a0d0335) (w 0x2bd62f4834d0c99 0x2bde27c84f709e1 0x15a257cc29f0c69 0x2bee24784731442)) (q (w 0x1dea57ec5bf0c71 0x16ac31c477b95c6 0xc941dd868b04f6 0x108c0a0853295c7) (w 0x1eec3e8877e95ff 0x1dfe21185e90a5e 0x65a3ddc98f0add 0x1fbc34547d1827e))) (q (q (w 0x11123f7c5ad0a22 0x14124c7c3d9097e 0x15c2414b0187de 0x27e42b54b0380be) (w 0x1e643ee4b058a62 0x1d72583c7810c8e 0x1421686c90e66 0x2c2e30685f09613)) (q (w 0x1f4c3cb4b0d8866 0x16bc24c86228f2f 0x1f4e26588c28b5f 0x11c2587c1a9076d) (w 0x232a510c56f1442 0x2c4e2d68b118c0e 0x7d258ac2a31179 0x1adc5884b178c16))))) (q (q (q (q (w 0x1eee3dd81969633 0x164258dc48f0c45 0x194a589c7ab1626 0x2c7e2bd8b1d8cda) (w 0x232a590c48d0add 0x20ca591c56f091e 0x17ac58e4b258366 0x2ca6379896c964f)) (q (w 0x22ea3ffc7ff0d5d 0x2142595c86f1652 0x2cbe2a48b2d870e 0x1d341e84b318d4a) (w 0x2cce09988328e9b 0x145432b830d09fd 0x6cc5954b358cd2 0x2c4a595c86f0ab6))) (q (q (w 0x2c2429a87810f32 0x1dcc25e8b050a8e 0x3bc00286c90e66 0x20cc59581b301e2) (w 0x141427f83db0a2e 0x13542ec8889117e 0x21bc0a68553118e 0x2cac4194b059176)) (q (w 0xe9458280ed0216 0x1ea2582c04308d2 0x16443d4c6af141e 0x20ca507c8cb0b5a) (w 0x144427f8b098216 0xb2c0098b050a0e 0x194c32b8571059a 0x222c59a88cf0cda)))) (q (q (q (w 0x2c5c4b44b058c7a 0x1a6258bc2c715b2 0x13fc0678b1713b6 0x2c5e33485150cae) (w 0x16b42c8899f0d15 0x181c4cfc8c71196 0x2cd618e850507b6 0x4c08b8091090d)) (q (w 0x20cc59a80cf09ee 0x22e444585070a2e 0x19b432985710cae 0x267c1ca8a6c966b) (w 0xbac278499f8c0e 0xf6c445899f05a2 0xbae27f80cf09f6 0x159c24180710335))) (q (q (w 0x1ff43e586230912 0x16443cc87a30de2 0x17ec46585ad1626 0x15b2378c553118e) (w 0x181c37847a38912 0x1444419810510de 0x13fc1ed80ed05d6 0x194c2b88b3509f6)) (q (w 0x2c5c467866d0cae 0xbae4618b051116 0x1a52378c9b50b21 0x123c3e6499f8c56) (w 0xc7458887cd8b5a 0x26d641985fb1172 0x26d416581131655 0x145432b8833119e)))))) (q (q (q (q (q (w 0x3b428384eb0a2e 0xb2e463850509f6 0x265e3fd89970ad1 0x1bc62d6848f0de1) (w 0xd5c4dac6d3100d 0xfdc1654b058d5e 0x14e446182eb1182 0x1d0439242cb964e)) (q (w 0x1abc180880705d7 0x2c4657188bc8e4b 0xce27d803309fd 0x2b92589c48908fd) (w 0xbc23f4b178386 0xac2434b2b8906 0x2cde56683f1166b 0xf6c45c81150a09))) (q (q (w 0x233c3e686f1063a 0x145c28a88c11066 0x15c40198b370a0e 0x181c33688cb0ca6) (w 0x2c9c16588c70bf6 0x188c3cb85688597 0x2c6458f82ca8de3 0xcc1fb84fa8597)) (q (w 0x2c664f588bc8f9b 0x2c7e409808d10dd 0xf62593c48f0c4d 0xb2e1658b398c1a) (w 0xf6259dc1b910dd 0xb2e165860d0982 0x1f9a59ec1b710dd 0xf44331874b0f1e)))) (q (q (q (w 0x1a2c24a82df167f 0x1fb42d786230d0a 0x2d062d686b70f96 0x1a6a5a1c5ad0b21) (w 0x2d162e385a10446 0x2d1e2e382030b41 0x16a23a3c74707a1 0x26b42d44b4987e6)) (q (w 0x16fc34a49ad8b3e 0x2d3633386529697 0x21ba5a7c6670d41 0x297407f8b25964a) (w 0x2c6252ec88b0026 0x2d3a5a8c1b7038a 0x10dc29c4b538596 0x14025abc8c316ab))) (q (q (w 0x7144094b5987b6 0x2d765a8881296b7 0x148a5afc14d0a65 0x2d8627d85050216) (w 0x194a3a5c74b07a1 0x2d9632d8b638ae2 0x26a401c8030d5d 0x148c2518059020a)) (q (w 0x13ec282847f090e 0x15c43d4859107b6 0x10cc59b85f70be2 0x1ea62a983d90596) (w 0x1ac43f68a831315 0x1ea43e685071326 0x16b435882cb0aa6 0x231c4658b53119e))))) (q (q (q (q (w 0x1ea61ec8b551186 0x16f25b3c2570c05 0x2da62c88597042e 0x2c7e0dc81c5163d) (w 0x144427f80ff1065 0x265c3574b6b8a0e 0x29b40e283b6932f 0x21bc4f583a5117a)) (q (w 0x1cd43968355029a 0x1fec40387fd0e82 0x1acc1b588bb0d5e 0x1a9c409823306b6) (w 0x116c25585f7152e 0x2d3c46785d50942 0x1cb63d483d90596 0x5340a08b2d1175))) (q (q (w 0x1fee55983d08f53 0x1cb61ec872d16ad 0x204a3fec3b91179 0x6e40db88bd0546) (w 0x1e063cc87809567 0x22ec5abc3a110dd 0x26d64da86ae96db 0x232a5b7c5ab0b21)) (q (w 0x283c4634b719352 0x2dc65b888c6941f 0x2c62396c66d0e59 0x2db25b9c1b30386) (w 0x13c25b6c1410286 0x26d41a94b7581ce 0x1cb416586a0936b 0x17c403084448e5b)))) (q (q (q (w 0x2d0c4654b778be6 0xc945844b79918e 0x14c2584c8bd14da 0x922573c6af15ce) (w 0x13ea1aec35d04ba 0xd743534b7b87de 0x15ec32c85f100c2 0x222c165872d143e)) (q (w 0x1cb62df863286bb 0x662445c9f10d5d 0x78c2be49f180ee 0x82e0ee820a8afb) (w 0x1602107c1dd041d 0x784169458183c6 0x9260ef824885a7 0x832125c1df0495))) (q (q (w 0x784168420d83ba 0x276e0f089da85a3 0x2ad255dc3ab1575 0x75c11d40918122) (w 0x262e358898a8477 0x198a2dcc5850b71 0x1aec4c446638b12 0xf8e1e083e29313)) (q (w 0x10b2217c3c3085d 0xf0c215442d8786 0x16ee2c285ba8857 0x19922dec5850b79) (w 0x76416046658b12 0xafe0ec82be8583 0x7f215ec1d90579 0x161c30241fd83aa)))))))) (q (q (q (q (q (q (q (w 0x12ee1e284ba8c0b 0x8e225ec3c50979 0x7540ff423983ae 0xf861e083e083ff) (w 0x15d22bbc1db0aed 0x76c2bc457583b6 0x27662ab89d88af3 0x29a2520c0ff1481)) (q (w 0x156c4b64a698d66 0x270e35b89c292db 0x272255ac6b7158d 0x1adc57d49c98aae) (w 0x2bae1e18aea958f 0x2882561c6bb1585 0x155c3dd4a218aaa 0x1bc635b86f08f77))) (q (q (w 0x273a3f7c6b30fdd 0x1b1c00249cf8d6a 0x1b2636480048d8f 0x12360c6c10009) (w 0x1b1400246c38d86 0x1b1637a81e6800b 0x79a37ac6f703cd 0x1bec0f346f78df2)) (q (w 0x79e37e81e68df3 0xf42172c71905c9 0x1d241e846fb8e8a 0x1abe40386ae87a3) (w 0x1b82172c7f905c9 0x1d0437346e18f32 0x1bf63fa879c8dcf 0x1b7238cc7f50e9d)))) (q (q (q (w 0x1fd438046dd8fea 0x1c1e3fa87068e03 0x1d62384c7f70e11 0x1fdc36047418fee) (w 0x1bd63fb86f48d83 0x1f8a37dc7f70df5 0x1fac36147458fd6 0x1bde3f586f68d87)) (q (w 0x1eba3a3c7eb0e8d 0x1f2400247498f92 0x1be63e486f8800b 0x1b921e8c7c907a1) (w 0x1e3c3a946e58f1e 0x1d4e3c787708e9f 0x1b1a3acc78f0f15 0x1e3c3a546c78f1e))) (q (q (w 0x1b6e39986da8e97 0x1b22387c7330e1d 0x77400946c98e66 0x7b60f6801283bb) (w 0x4a0f1c1e30025 0x78400941df83be 0x7ae0f5801283c3 0x4a399c89b0025)) (q (w 0x229c009477190da 0x1e3e45980128f17 0x4a3ccc8af0025 0x22dc009479d909e) (w 0x1f2645580128f5f 0x7d2009c8110025 0x3c0fa400b8016 0x4600881f4801f))))) (q (q (q (q (w 0x15d20fac3c70aed 0xf1c2bc4575878e 0x7d62c181f48aef 0x15da2bac5830ae9) (w 0x118455445778b06 0x1f8e2aa8ac68af3 0x1fae2418059146d 0x7823fac3db08fd)) (q (w 0xeda3fbc00f0016 0x16cc4d047f986e2 0x264c39a48078b62 0x213e39f83b89023) (w 0x21ba436c34b0bcd 0x10d451b489b874a 0x22ae1758300914f 0x1962457c6110ba9))) (q (q (w 0x662459c65509ce 0x21ba45bc4770dde 0x16c2244aa98332 0x2bee242847f158f) (w 0x1a945bec2670c31 0x2e061ed89ac96ff 0x2dea334c6691695 0xfcc51b4b838982)) (q (w 0x2e1e2b885e2970b 0x1b2a5c4c4b51601 0x20441dd4b8b843a 0x108c50188c0971b) (w 0x1b243b94b8f883a 0x440058a369723 0x7dc2d34b93801e 0x1edc2f14b958b56)))) (q (q (q (w 0x43c08a8a36972f 0x2e6e1fa8a369733 0x12d429e4b9d8a0a 0x28440cb4b9f8272) (w 0x12e45754ba1900a 0x156429885331747 0x2e9e1ed8470974b 0x2e4a5d4c73f076d)) (q (w 0xeda5d5c3350672 0x13bc0c44bad9022 0x1ea40a086a510a2 0x17ec55c4baf8272) (w 0x2ec627386a49573 0x2cca5d9c19710dd 0x22f41888b09064a 0x2ed607685029667))) (q (q (w 0x1ec25dbc65b0c8d 0x181c5bb4bb98e96 0x2ef63a587c49777 0x2efe37a87ad0b71) (w 0x28da5e0c05b146d 0x2f0e27f8033019a 0x4c25e2cba110dd 0xadc01c88b9020e)) (q (w 0x5940b188bb146e 0x33402f8a36820f 0x13fc01985390a7a 0x28da5e4c4bf178f) (w 0x2f2e29b8b031656 0x21445e6c38d0311 0x5a40b38a36979f 0x2f4e1778b9297a3)))))) (q (q (q (q (q (w 0x1a6435086a50c1e 0x1a825eac67115b2 0x2f663388bd796fe 0x14fa5edc3951175) (w 0x19c43504bdd8272 0x2f8620e853897bf 0x13fa1b0c3610491 0x1b3c3144be3896a)) (q (w 0xbd435346cf8776 0x2f9e17a867897cb 0x14ba5f4c3450ef9 0x31c0744b07960e) (w 0x14125f5c18f0316 0x16ac3194bed805e 0x1df44bc8bef8d0a 0x2f9c353477d8a5e))) (q (q (w 0xb2c5be4be78d42 0xf6433686a10d4a 0xf8a5f8c8cd16fb 0x16d400e86fb0ea2) (w 0x1d94342895908e6 0x123c400880512f2 0x26244fc853497e7 0x22ec45e886f029a)) (q (w 0x27e61ce8397074a 0x22fc462854517e5 0x2dc42c5844d1196 0x2fd64618423119e) (w 0x1dcc1f183cd0979 0x11406186c90eaa 0x25642978533003a 0x1f8c3c8875f0ef2)))) (q (q (q (w 0x22fc2118bf50ad2 0x2fc4465848f1112 0x233c5b8858b1186 0x26b421d8b9a879b) (w 0xd742bd84cf0be2 0x2dc41e688c90596 0x23045f888cd119e 0x2cc0388472879b)) (q (w 0x22f413d8abb0846 0x11841c686271192 0x21442fd84650c1a 0x15a42a486a10d4a) (w 0x264c3b289ed0f96 0x1f8e465848f100a 0xf6c5cdc4b509f5 0x2fde4ac8bf58a5e))) (q (q (w 0x2fc41e6865b0fc5 0xee21e6c8c31182 0x18cc13d84ab16b6 0xe3445e8b5b8c6a) (w 0x1c423b4bf186d6 0x2fee244863297f3 0x2cbc1c882490be5 0x1a8435388510c9e)) (q (w 0x116c3be4bfd8a92 0x94c302477d883a 0x30062f48bff8bc6 0x21443088bf10d4d) (w 0x17ec5c34bf18a92 0x19b426086a10ca6 0x2c725c3cbf107b2 0x18442f183d90ae2))))) (q (q (q (q (w 0x12d424486330bf6 0x16ac5c3852f0ad2 0x288c3db89ed0d0a 0x1ffc402873f12f2) (w 0x2c7621186af1002 0x1cf440989ed1345 0x12243198b5b0956 0x22f45c985c30c66)) (q (w 0x19bc1b5838d0722 0x214430886a10d4e 0xc945d449a38a92 0x22f441987bf0386) (w 0xe342b880e70bc6 0x194c27885fb06d6 0x19b426086a10d4a 0x152442889a307b2))) (q (q (w 0x2ea630886a0970f 0x1d7c3bc8bf508e1 0x2e4a5fac5690f22 0x18cc31b85c304c2) (w 0x2fd63518bf50912 0x122c3fdc7fb0979 0x14cc2b480c3091a 0x1ef43c089ed0a5e)) (q (w 0x2332601c5fb0bc6 0x10ec2f84b1d963a 0x2ff63508bfd0c9e 0x17c2602c64f150d) (w 0xf645fe8c050efa 0xb2c1ae84b50982 0x23344678b1d1192 0x2e1c2be8652963b)))) (q (q (q (w 0x23241ec84230982 0x301e3508a870c22 0x300c35182e917e9 0x23242b8857d0846) (w 0x13041ae86530cae 0x301c5d483d909aa 0x23141e68b1d0cb6 0x230c46088cf117e)) (q (w 0x2cbc35343cd919a 0x2ba62118ae8963b 0x25645fac01d07c5 0xd52601c48f08e6) (w 0x79c45d836b049e 0x196c32f8b310d4a 0x191a603c889118a 0x14ac2ba8c070a4e))) (q (q (w 0x1d443cf8c030846 0x16dc2da86fb0e96 0x231431186270b5a 0x123c2a28547117e) (w 0x20041a286af0da6 0x264c3e588050eca 0x26641c68b32980f 0x2f9c54186a709de)) (q (w 0x301c2fd8c098d42 0x152442888cf0c7a 0x16ac0fb85a09817 0x22ec15b868b13a6) (w 0xe8445c8a6d117a 0x303643783a513d6 0x1234023807b0e85 0x167c1ed847108ee))))))) (q (q (q (q (q (q (w 0x12e431f86850b56 0x231c6068baf0a6a 0x178c2f383d90ae6 0x22fc46285fb0c22) (w 0x17642c084231112 0x18f46044c0f8c7a 0x30262a48851119e 0x30463038c0f1191)) (q (w 0x288c3db87651812 0x1ffc40282eb12f2 0x151c46786af1002 0x230460588cb0a8a) (w 0x265e24789969813 0x1a142dcc21f0b71 0x25e42b9863f1332 0x1eb43e18c011002))) (q (q (w 0x2ba425b86fb0e8e 0x18fe3ff87b70846 0x1a2c2cc8b090a05 0x2acc15185ab181a) (w 0x181c31b86330baa 0x1244409863f1192 0x15a4244848d0916 0x2b94175897913da)) (q (w 0x23143578801100a 0x233c4cb88cb117e 0x22ec15b88b89817 0x30246054c13874a) (w 0x15cc2f14c099182 0x17ec30388c90846 0x230c60483cc9817 0x30261db88bc879b)))) (q (q (q (w 0x13bc1b5838d1666 0x233c3508be70d4e 0x2fd2277c54910a2 0x178c23984710ae6) (w 0x232c30388c90846 0x1d9427785fb180e 0x1ffc402873f0f6e 0x1d44467863d0d5e)) (q (w 0x151c2b0855f0df6 0x142428688bf118a 0x1b243aa4c15919e 0x12e40258c17803a) (w 0x14cc4ac84731806 0x288c2118ae90bce 0x20143b287ff0f6e 0x11460b4c19891e))) (q (q (w 0x25642398c030972 0x305e247852f0a66 0x67260dc10509fd 0x21bc03d84750042) (w 0x12e42968aeb1836 0x1e7c2ba8647096a 0x306460b841f0e96 0x2314311867d0b5a)) (q (w 0x14242868889117e 0x1abc4dd85111066 0x1ffc5118801068a 0x264c3e588050eca) (w 0xe343534021891e 0x6bc0dc8851117a 0x4e403881a69833 0x12d41ed853108ea))))) (q (q (q (q (w 0x21bc0828c1b0a06 0x842fd8c1d9832 0x1444419848f0ada 0x27b43b287ff1446) (w 0x2ebc4374c1f900a 0x2ba429984b51836 0x181c1ec88c90846 0xbdc3514c218c22)) (q (w 0xee41dd836b1666 0xa8c14e8b93117a 0x18dc409827b0542 0x2cce2b684890922) (w 0x2ccc60ec5671839 0x230460f88cb1842 0x1abc39f85111066 0x27b43b287ff1446))) (q (q (w 0x1ea43534c1f900a 0x308e2b8864c9843 0x230c4608c15183d 0x64c4374c15919e) (w 0x11cc2b681939836 0x1d944f684b50a66 0x1ffc4028ae91446 0xb2c4648c1f8846)) (q (w 0x309624785111066 0x1d944f68c1d0ad9 0x30763ff88051446 0x12d42f8841d0a5d) (w 0x3072613c35d0af6 0x20cc461848f184a 0x2ebc2994c298a22 0x21bc2f187bd0f02)))) (q (q (q (w 0x13043298c1b0ae2 0x23241ec84230cda 0x2ebe2fd82cb0c22 0x1cfc4f685671665) (w 0x2ebc3578805183a 0x232c46085111066 0x233c46188c11852 0x188a599cc15119a)) (q (w 0x178c60189590b1a 0x264c3db87650f96 0x108c5d7c7ff100a 0x14342fd82cb1192) (w 0x2df45fe835c9807 0xc840f34bfd919a 0x2ebc39f85ff076e 0x2ff446484230d5e))) (q (q (w 0xe445c988bd0422 0x1a9c337836b071a 0x22244658c030d42 0x21442af8561119a) (w 0x1d2c37d87510a92 0x142445f88c50a8e 0x13045ba4baf8a1a 0x8bc09a4bfd8cda)) (q (w 0xedc1888bf11612 0x1a843378b9306d6 0x1a9c1c688bd0722 0x20442a488510c22) (w 0x21445d78bfd07b2 0x233459985610a92 0xf342888833182a 0xf3646188c1119e)))))) (q (q (q (q (q (w 0x265a408c4b50a09 0x1f1a599c8cb0a0e 0x301c4674baf8d96 0x2f9a5f8c8c11196) (w 0x17ec60ac6a109d6 0x2fca5f8c63d17e2 0x264c3f18b410cb6 0x108c46588bf118a)) (q (w 0x233c2fd82cb1192 0x8cc50f4b41919a 0x108c29588c906aa 0x23143578bf30da6) (w 0x162c2a28547117e 0x22ec32d836b16e2 0x2d0458e86a10d4e 0x15145f888cd16fa))) (q (q (w 0x233c4658b330a8e 0x303a599c5071182 0x25e43db85690916 0x1d943c089ed05d6) (w 0x201435788010ffe 0x181c1ec88c909aa 0x2d0646785070c22 0x196c428838f0d45)) (q (w 0x2e4c45e8685037e 0xa8414e82a30b56 0x124440986370c66 0x27b44bc85690912) (w 0x2df6402880115ca 0x2d0628388cf1682 0x1ffc3db8b630bc5 0x2dcc2b54b638846)))) (q (q (q (w 0x19b42728b6297e3 0xb2c30888c907b2 0x309c2ea4b638bf6 0x69c1ed8bf897e7) (w 0x14cc25a81390a0a 0x2fcc464842315d2 0x15a44378489020a 0x288c3b289ed1832)) (q (w 0x2fe63ff880515ca 0x303e150829d1725 0x148c5b1850717f1 0x2d044668b631436) (w 0x230c1e68b331182 0x25e43db8c109683 0x1ffc3b2878105d6 0x305440286af1002))) (q (q (w 0x2d8e28388cf0c7a 0x70c19287b50bc5 0x261432988330ae2 0x1a941b5838d117a) (w 0xf64211866d09ca 0x17ec16586111192 0x233446188c1119e 0x1a142d58b5a8f6b)) (q (w 0x1abc400873f12f2 0xf641b5838d117a 0x1a8450d86a70cb6 0x15244288b630f6a) (w 0x2ccc5a085470a8a 0x230446783cd0a0e 0x2bd429a43cd9186 0x11c43a88bf48f6b))))) (q (q (q (q (w 0x14342af86fb08e6 0x2d060e188329667 0x15a4246848b0c7d 0x2d6e0e183b68c7f) (w 0x2d8e29284690799 0x73445e8955139d 0x14444288833039e 0x6a42b6856f0a92)) (q (w 0x86283802092ab 0x15d41f58b9b0c8d 0x18a42d6867d118e 0x1f0c3cf895304ae) (w 0x22fc46287470e96 0x2fda5fcc50707f2 0x141c2478bf9083e 0x1d9460f88cf0a12))) (q (q (w 0x2d8c40083450f02 0x20144f6899312aa 0x14444198507091e 0x200c52589970042) (w 0x17ec6034021919e 0x2d8c1ea863d17ce 0x264c40289ed12aa 0x864678021091e)) (q (w 0x134a20fc21303cd 0x2d8e28184fb01a2 0x2ddc2bf8bf987d6 0xf3430383d307aa) (w 0x232c234863d0a0e 0x645d24c079192 0x21bc0a08ba10332 0x204c0e681cb10a2)))) (q (q (q (w 0x23140d4856d0922 0x17042cf4ba59112 0x3002613c3eb1823 0xf3461388c70ae6) (w 0x16043ff87b71196 0x1494234863d0bb2 0x122c3a387c30846 0x20cc5d28c07183e)) (q (w 0x141c28685090a22 0x8429288bf118a 0x20144f687811422 0x181c5be4ba5919e) (w 0x2abe2d58aae96fb 0x2e945be863f1191 0x22fc462880513da 0x18fe01088cb119e))) (q (q (w 0x82a5bec3d517f1 0x2fe60188ba58216 0x302c46484231665 0x151c45f88c50c0e) (w 0x1dc4e44c078a8a 0x22ec409886f117a 0x2c740e681c7039e 0x141c2a4885109de)) (q (w 0x233c28888330ac2 0x1d9439f87b7180e 0x201435787ff1422 0x232c31f88cf0c7a) (w 0x2c4441944ef8042 0x124440981cd03a2 0xf340d4856f0912 0x302c2c088c7184e))))))))) (q (q (q (q (q (q (q (q (w 0x18f429284690c0e 0x2c46467880513da 0x301e1e683d517cd 0x7346034c0b8352) (w 0x302c2b784911026 0x2b8c58a4c0788d2 0x122424888130c6e 0x301c4198b730ade)) (q (w 0x27b431e85251622 0x25e43db88cf100a 0x1abc40087ff0e7e 0x232c31f854910a2) (w 0x167a010c4ef0042 0x18fe2bd84ef87d6 0x188c2d585ad118e 0x200c60f8a4b1192))) (q (q (w 0x42c2814ae3891e 0x17ec5718c249623 0x2b8e28888330a0e 0x14c435187a910dd) (w 0x140c25a864f020a 0x283c1ed8b1589f6 0x1ffc51185710af6 0x232c2478c1f1192)) (q (w 0x23241e683d316ee 0x264c60f89ed12aa 0x141c2928469100a 0x2b8c24785111066) (w 0x233c01088cd1196 0x301e1f5850295c7 0x2322605c3d316ed 0x1dbc25e4c258846)))) (q (q (q (w 0x14cc1e8886f028e 0x12d4511848b1836 0x108c57487ff183e 0x309a60fc8bf118a) (w 0x181c4644c298af6 0x14242888833183e 0x18ca615c5070a1a 0x2c54616c40b080e)) (q (w 0x6a41e683d316ee 0x19bc3504b158a4a 0x204c115829d1726 0x122424886370c66) (w 0x288c4f68b150ada 0x233423487ff100a 0x14444198c1f1192 0x30ac283850d0a12))) (q (q (w 0x2b8e467802115c6 0x13041ec84ab16b9 0x18d258ac35d17e6 0x140a60fc6370822) (w 0x2acc4378c2b820a 0x2c5658a8c2d183e 0x1e7a614cc290595 0x30be0fa84bd0ea6)) (q (w 0x2fd62398bf508e1 0x18e2618cae3132d 0x18441ec4c338546 0x64a61bc4d5186b) (w 0x163441984770a36 0x1a1461388c716e6 0x122c3fd84db186e 0x15a40618571091a))))) (q (q (q (q (w 0x1d944f685330bc6 0x12d44bc8a230f6e 0x20043ff880515ca 0x181c464842315d2) (w 0x64e45f88c50bf6 0x27b42b4848917e5 0x64c3ff88051446 0x8446688cf15c6)) (q (w 0x298a5f9cc311196 0x22f43458b15074a 0xa8c2d5841510de 0x233c60f86331566) (w 0x15a424484911026 0x2b944bc8a2313da 0x2fcc40087ff100a 0x30c44658193119a))) (q (q (w 0x298e467802115c6 0x122c3fd84db17dd 0x15a40618489091a 0x25e451189ed0a66) (w 0x2ba440087ff100a 0x64c53188c90846 0x8446788bf118a 0x30e61888cb15c6)) (q (w 0xfac21189831191 0x16ac2d688c71666 0x200c3b28a4b0c46 0x1d442af8c03100a) (w 0x22fc462850d0df6 0x64e2fd85450a8e 0x14a405f8c1b1789 0x4140d34a63896a)))) (q (q (q (w 0x51c43781c715c7 0x1b2453185350272 0x11cc1ef8071008e 0x1d942f38b3308e2) (w 0x1ffc4028a230f6e 0x232c30388c90846 0x214444485fb0326 0x157c2b085070a92)) (q (w 0x22fc462850d0e9a 0x144441985450a8e 0x71e2bd85f08327 0xd541a8814f057d) (w 0xc8418c81e7049e 0x1cfc36983b70772 0x22f45c982110d5e 0xe441c6838f1176))) (q (q (w 0x64c3538b1d06d6 0x15842a488511112 0x1c5c3a58021119a 0x2314467850d07a2) (w 0x30c2a28547117e 0x232431f82ca8327 0x1bec3a88bf50846 0x17ec31185ab0b6a)) (q (w 0xafe46388bf118a 0x10741e98b8112b1 0x11a42bd85f116ee 0x231c15f8bf5184a) (w 0x232c2478525119e 0x22fc46286fb0ea2 0x1a2c16f8662857f 0xafc2d6898b0c7f)))))) (q (q (q (q (q (w 0xf341fc83d10fca 0x1d944f68a4b12aa 0x2014401899312f2 0x2314465848f1002) (w 0x14944678469117e 0x233406185450a8e 0x194a15fc1930042 0x298e27589558982)) (q (w 0x15c46138b8707b2 0x30a446484230bc6 0x169a58ac9a30bf6 0x170c53683eb0406) (w 0x19b45c9899907b2 0xe441c6838f0cb6 0x1edc58a86a70d42 0x268c2a488510ffe))) (q (q (w 0x64c01088cd119e 0x2552101c0c3057e 0x18fc34249558cda 0xb8c1c68c088c7f) (w 0x266432d86630d4a 0x4d258ac6af0e7e 0x20cc28d81cd0082 0xc4445e8b09064a)) (q (w 0x2e061c683be9613 0xc4458481d10546 0x12442b28813162a 0x1f9431f858d08e2) (w 0x25541ec83f907a2 0x23242be84230bc6 0x23142fd86070c22 0x15142a388cd117e)))) (q (q (q (w 0x20044bc854910a2 0x20143b287ff0f6e 0x2c244094b15918e 0x233c0d481c5079a) (w 0x122450243cd917a 0x16ac1e6856f0772 0x196c45e89990d0a 0x1a9c350836b071a)) (q (w 0x1cfc4bc89ed162a 0x80c3578801100a 0x14944678469057e 0x84061854910a2) (w 0xfac2d340218326 0x64e33786548187 0x184457842038586 0x11c21e6c607057f))) (q (q (w 0x12c2502c45508a2 0xf5c3198635181e 0x1a142d58be707aa 0x1a9c350865b05ea) (w 0x643644b09919e 0x2c5623a84710092 0xb541bb832303cd 0x22f45c983b90776)) (q (w 0x231413d82a30542 0x6fc58c43779112 0x13141ae4b87835e 0xa741bb44c587b2) (w 0x1a142dc868886ef 0x2f160688a368b73 0x9ec1d98b811179 0x2e0622c83b38c4e))))) (q (q (q (q (w 0x153a5f7c38f1725 0x194a3c3c7470f0e 0x31425d4bf3896a 0x2f0a601c6490c8e) (w 0x14f42218437130a 0x10dc2f84c098a72 0x13ac5e44c0f8c12 0x30963038a8717ce)) (q (w 0x14fc2668163146d 0x1242174c298a72 0x2ba618c47508e2 0xf401b4c3788be) (w 0x2f44088808507da 0x165c0cc81f710de 0x1244235846d1026 0x1e1c09c8b870ade))) (q (q (w 0x197420e84210a7e 0x231c2b986470bc6 0x12fc1ec83f9184e 0x23242c08af1096a) (w 0x2c242fd86070c22 0x233c23488bf118a 0xd143d386af1376 0x1ffc3db880112f2)) (q (w 0x84461880513da 0x2e043c340378c7a 0xc442da8b8710a2 0x22fc46289990d0a) (w 0x200c525880112f2 0x20144f6856f0352 0x16b43a78bf4807b 0x114445e827f03ce)))) (q (q (q (w 0x2e1c4288787071a 0x188c31385b70b6a 0x197c54186a50bf6 0x22fc462803d0cb6) (w 0x200c52587651112 0x20144f6848f0ade 0xc442fd83b2807b 0x152c5338be710a2)) (q (w 0x15bc0d4803d09aa 0x18f401b88cb091e 0x27b44008979119e 0x844018a4b100a) (w 0x18441bb863a806f 0x18fc2d589e115e2 0x23143c3874b0fce 0x2ba01ec8c3117e))) (q (q (w 0x14142918029039a 0x1c407683d308be 0x27840cc819715e2 0x56c2d58a3710de) (w 0x1384428868502be 0x204c01e84d50a96 0x122c24885651196 0x11a4244848d091e)) (q (w 0x17c5e18139119e 0x2334265853d0a72 0x42459240299186 0x141401eca5d0222) (w 0xa42b7847107b6 0x14e429e841d00be 0x27b401b88cd0996 0x1cfc4dd89790eca))))))) (q (q (q (q (q (q (w 0x230c3578801100a 0xfac4e240298042 0x10dc22183d9146e 0xdde2668a36806f) (w 0x110c21b8c09138a 0x184461383d88767 0x16d66128be70b02 0x10bc618800107c5)) (q (w 0x1d1c59987510eb6 0x157c284850d0df6 0xf6c4e28c288003 0x11342a68a0510a2) (w 0x302426680370002 0x20cc45f88c50bb2 0x141c4638bc90a22 0x4145d940019186))) (q (q (w 0x1784582463b81da 0x2e8458a82bb0c9a 0x2f440b7886f1176 0x140c1ed83f5146e) (w 0x12d426681390c76 0x2ccc20e85390a7e 0x222445f88c50e9a 0x1584284850d0a0e)) (q (w 0x26ec28888330abe 0x1d9440083450d5e 0x8e22f0c8c7100a 0x192c38481e70566) (w 0x1d443a78047049e 0x179c25a867d0b6e 0x188c313847317ea 0x113422c845115e2)))) (q (q (q (w 0x232c00088c90bc2 0x23144638bc90b6a 0x143428384691112 0x1edc40083450abe) (w 0x292c40287650ffe 0x18f446780291006 0x2d9a000c0211186 0x16de311862908b2)) (q (w 0xd8429e45e18b5a 0x17cc273825d0886 0x2a1c5f386a70be2 0x17642f088cb0c0e) (w 0x15fc46788bf118a 0xf6c28143618b16 0x19f431d85910e13 0x12d429f86470272))) (q (q (w 0x18442f18af1083a 0x233c5e48be70bf6 0x23242b9863d0a0e 0x116422885e28e9f) (w 0x26ec3a788c294bb 0x20041a287a70d5e 0x107a3a7c7ff0f6e 0x232c31186290bfe)) (q (w 0x197c33e85930e9e 0x1d2c50a876d1806 0xd84464857314ba 0xd143db8a4b0002) (w 0x20043ff88030f4e 0x222445f88c50c7a 0x143401088c308d2 0x20cc2af85610a12))))) (q (q (q (q (w 0x646780290a22 0x23321b0c4cb178d 0xa428383610002 0x2142000c0211186) (w 0x1b2c3d94029970e 0x2acc44d8a6c883f 0x1a142d586391866 0x1d3e40089791332)) (q (w 0x10e4069803d1739 0x226e57885390a7a 0x20cc2da85171791 0xafc5844b1596e6) (w 0x15cc32384b5057f 0x1a142d589e11192 0x20044bc8345119e 0x2c9631e8b15118e))) (q (q (w 0x214429f8181020d 0x2e1c4c2864d083a 0x184425a84cd0bc6 0x2c2415f86a50bf6) (w 0x18f45b988330352 0x2a1c46485731192 0x2c544638b250cb6 0x20044bc83450c7a)) (q (w 0x15f2083c7ff0f6e 0x2a1c32986571136 0x2334265874f0cb6 0x12242488813020e) (w 0x201457289ed0ad2 0x233c23489971196 0x41e01088c30002 0xfac4c1841509f5)))) (q (q (q (w 0x97412442bf86ba 0x16d65e485b48e9f 0x192460180c51721 0x10c33e81fb0c8e) (w 0x28dc45c85910b2e 0x13ec019810b07b6 0x222445f8b6b09fe 0x144441985090a0e)) (q (w 0x108430085e2818b 0x1b2435e874d0d8a 0x28dc15c81f90086 0x140c08581091172) (w 0x16442c983db07be 0x191c326867d0cbe 0x231406284b5099a 0x14342838889117e))) (q (q (w 0x144441988c30a12 0x16d4300c8c70ae6 0x1ffc3d383450f6e 0x233461288c91002) (w 0x230c46781070a0e 0x230c28383610042 0x13ba2dac1070042 0x183431183d90b56)) (q (w 0x2f9a44dc5f10bf6 0x191c33e86230bf6 0x12fc01b889b0ae2 0x20cc60484b5099a) (w 0xde46688cf0a22 0x110c4ac803d0e11 0x188c2fd85f1083a 0xdc463857f0b5a)))))) (q (q (q (q (q (w 0x41c01088c30a0e 0x1d944008345119e 0x27b42b688031496 0x232c2478001100a) (w 0x2f844ac40378b6a 0x62a384c4fb07b6 0x5bc1be8b0980ca 0x22ec45e88511026)) (q (w 0xadc0dc81af036e 0x41401e88b910de 0xa21bec1a90216 0xfd44ac841d1852) (w 0x1a04325402987b6 0x42c1be88b90e4a 0x12d4014850301da 0x8446185070e12))) (q (q (w 0xd1408385111066 0x27b42b687651002 0x232c466848f100a 0x180446780010b6a) (w 0x8446680371192 0xd143d388cf020e 0xa63ff87b71002 0x107442881631589)) (q (w 0xf6c4378959035e 0x13fc27d8c1b007a 0x27b42b680290996 0x232c24788050eca) (w 0x230c28380010b6a 0x41c28888330042 0x2140d34001919e 0x2144409810102b6)))) (q (q (q (w 0x2dcc0df81c51066 0x27ac45e886f0352 0x6bc5e788bc8043 0xa62b789890352) (w 0xde2d4840b0b41 0x140a083c39d1171 0x278446545b587ea 0x30b427d4601891e)) (q (w 0x254c1e7863e958b 0xb7c36587c70fd2 0x262c34582570432 0x1e4c52589790c52) (w 0x16b42b486f10f2a 0x103c20a89e085bf 0x1bc63038ac5079f 0x1e5645c831d0601))) (q (q (w 0xeea562c3870315 0x3fc51b4b158e6a 0x17741a84b258212 0xf542038b629667) (w 0x2e060768be296cf 0x14fa5c8c4b50c95 0x2a141db4b9d883a 0x2e042984a859332)) (q (w 0x69c0808bc4978f 0x1074221847300e2 0x20cc0ad853d0a7e 0x6a40df81c310a2) (w 0x1bdc385823a978b 0xfb408885028def 0x1c2e221898f146e 0x89c29f895f0d35))))) (q (q (q (q (w 0x9841c98b9302b6 0x18cc31a86710ce6 0x181c54385bf0d4e 0x17142a14bcf8742) (w 0x2b5425a83d90c96 0xdc442845438a7a 0x150c09c815b06a6 0x27b42b7850717aa)) (q (w 0x1ffc40283450e56 0x2f3c465848f1002 0xe9445d88b9056e 0x21bc4f588bd0742) (w 0x9ec3fe45438002 0x2e4c2e48c1f15f2 0xdac21b825d07b2 0x17c42f986710ce6))) (q (q (w 0x2f863038a870d4e 0x14fc56a84cd0e15 0xdc41a9470b8a7a 0x22f445d88b9056e) (w 0x30261cd83a1074a 0x1b0c612c2bb0c95 0x25a4024875b0cb6 0xfb44ac84751862)) (q (w 0x22ec28184b507b6 0x5ac08880330a9a 0x2f440ad801510a2 0x15b42b785070e16) (w 0x1cfc5f088cb091e 0x1abc1a2876313da 0x15fc4008803100a 0x11a444488bf0a86)))) (q (q (q (w 0x1764461886f119a 0x222c5e2416b8002 0x22f45e788cb091e 0x150e000886f13d6) (w 0x9745c38b2d0491 0x1a9c2f885f30886 0x2f1458c470b8c0e 0x1d8c38588cb091e)) (q (w 0x5ac2a1857f1006 0x20120b5c8c310de 0x2ee42dd45438da2 0x1d6e279853a8da3) (w 0x290c01ac0350415 0x16fc2d0859f074a 0x196c5d48af09117 0x2c663268649096a))) (q (q (w 0x105a596c3a11825 0x14f429f84b5083a 0xd145968b18882f 0x222c46385731002) (w 0x11a4244848f1196 0x167a445c0011192 0x192201ac5a1006a 0x1a9c32d836b1666)) (q (w 0x232c31185fb0d42 0x22ec01a85ab0b7e 0xe841d28b2d168a 0x268620289a09633) (w 0x27b42b785071631 0x20141a2872b1496 0x233440087ff1006 0x141c2b74b198002)))))))) (q (q (q (q (q (q (q (w 0x56c60488509773 0x1cac3db84170272 0x15cc40087ff068a 0x23344458b19118e) (w 0x222e46188c90b02 0x18642e5833d0d2d 0xe3c133845d1726 0x192c32d86a50d42)) (q (w 0x14f429f8851096a 0x22f45e88833037e 0xe6c0108b73165a 0x4400834510de) (w 0x230c437888b119a 0x10245a2416b82d6 0x17141d2859f006a 0x22f419d88329117))) (q (q (w 0x141c0df81bb0d36 0x20144f689970ada 0x140a58cc48f0002 0x28da5e2c3eb0a32) (w 0xc1c01a4bcf821a 0xc1e2d08b450d36 0xf625e8c6090be1 0x14541ec4c098b92)) (q (w 0x1741244c138a32 0x30c62e2859e9853 0x13ea277c5c509dd 0xf6451b83eb099a) (w 0xf6261cc4370886 0x30a261dc5210a3e 0x4fc1aa436786ce 0x30f61138b929853)))) (q (q (q (w 0x18d4339869b04c2 0x181c54385bf0d4e 0x171401885a6987f 0x30e41ec85b507ea) (w 0x29345e94c39886e 0x196c352869915b2 0x30e444d85710c8e 0x2f544668709096a)) (q (w 0x226e61f88cb091e 0x29363078a4d0d4d 0xd143b18a4b1135 0x226e00088011006) (w 0x148428f8b390d4d 0x6cc4288833071a 0x26242b788bd035e 0x4247880513da))) (q (q (w 0x213c45e451f8a0e 0x2e4c2b78af90f36 0xdac13d82610912 0x18d431986731832) (w 0x181c54385bf0d4e 0x147c465484f8a0e 0x213e000889b109e 0x1a52385c70b17c1)) (q (w 0x16dc2d5858d176e 0xf42b7856d0a16 0x13ec2818833096a 0x11c41ed83dd0766) (w 0x22fc462841d0886 0x17e21d9c48f0bb2 0xd9e29f8a4d06ce 0x1d8c40083450766))))) (q (q (q (q (w 0x20144f688031496 0x1abc39f870b1196 0x1a6a1d9c0011186 0x147c1d9489b8676) (w 0x1abc39f870b1196 0x442788c70afe 0xece461816b119a 0x1b421bbc37709f5)) (q (w 0x57c29e451f843a 0x1c2e28e88328da3 0xc1a427c0010366 0x225c2c84be18b7e) (w 0x140c25a83db0c8e 0x4e45d080ed09fe 0xd143d38001082e 0x15cc3ff87b71002))) (q (q (w 0xe3419d83be912f 0x2acc4288833117a 0x6a40d781b30372 0x45f088c7112e) (w 0x310650c83b69873 0xe144288c291175 0x191c5c985dd0722 0x1a9c32d867306d6)) (q (w 0x171c31185fb0d42 0x1c2425a83070b56 0x20143b289930f96 0x1ffc3958801068a) (w 0x160461c88cb091e 0x230c0b583b31192 0xefa183c001119a 0xe3419d86a71572)))) (q (q (q (w 0x6e44288833117a 0x225c0d481af0366 0x232c2478307118e 0x23344c987cb1872) (w 0xecc464858102d6 0x2f0a183c8c30002 0x177629c853d0872 0x14e4308895f0c65)) (q (w 0x167c2798c130a2a 0x213c2b747098b7e 0x1a5a427c48f0a0e 0x213a44bc6730652) (w 0x438488cb1336 0x1b2426c874c8e13 0x3bc03c8647091a 0x196c2b78ae501e2))) (q (q (w 0x1a8460c8ba10332 0x1e4444488bf118a 0xd144028a111326 0x1844591484f9002) (w 0x20cc09c884f0366 0x304c28e8417089a 0x1ffc3c883450f6e 0x231c2b989931002)) (q (w 0x418385070e12 0x16040b588c3119a 0x2c2a0b5c3b31192 0xe043524307886e) (w 0x1c1c11c43818ce6 0x20041a286468767 0x213e2d5859e8e13 0x2e4a55ccbc7032d)))))) (q (q (q (q (q (w 0x222c59c4b23968a 0x193432d85710d42 0x1a9a445cb2d0c96 0x25e3c60f0722) (w 0x2b645f74c29987e 0x18346204bef8d4a 0xfac4c983d90e6a 0x22f441985a70386)) (q (w 0xc445d5833d0446 0x19cc5c985c70d36 0x2f544288bc717de 0x19c434a4c398a92) (w 0x183431183d90b56 0x2dcc4198c1d0bf6 0x1f2c4cb852516fa 0x264c3c8856d0352))) (q (q (w 0x123c000816b1872 0x2e4a614cc291196 0x16ac34d8897065e 0x30e62fd860f0c46) (w 0x1a6a61fc32f0d35 0x181c2e58635044e 0xb6453986489883 0x70c13f83b703ce)) (q (w 0xcf419c8833117a 0x1d2c2d5869b0622 0x16bc31386231172 0x22fc46285fb1872) (w 0x310446582111112 0x1c1c11d835494e7 0x25643e084250a56 0x16dc31183dd12a6)))) (q (q (q (w 0xc4413f869b0b56 0x22fc46283b70772 0x109624785450a8e 0xcf42dbc03f0269) (w 0x21bc4198813020a 0x6a40dc81c3038a 0xdac1c688bd084a 0x29cc58e86a71176)) (q (w 0x2e4c62088cb091e 0x2f1c5f7865b0ce6 0x151c2a2854910a2 0x1f2c39a80010bb2) (w 0x1b3440287651326 0x1ffc3958801068a 0x30a446388cd02d6 0x1c1e3398b92884b))) (q (q (w 0x116c31b8a8704b6 0x31042f88b770be6 0xcf45a04a738c0e 0x2eac5c98bef917a) (w 0x16ac34a869b0ce6 0x30e62fd860f0c46 0x254c285850f1779 0xf6412b8833089a)) (q (w 0x173c3148623183a 0x1f2c45f88c50b56 0x15b40d489970002 0x5ac4c98791091e) (w 0x2d065a088bc92a7 0x254c34d8bab17dd 0x1e44247856d1726 0x433986711326))))) (q (q (q (q (w 0x15fc60585d292a7 0x2fbe5e38850977b 0x254c0f78bbd1632 0x1e442b68c390bb2) (w 0x15fc53988cb091e 0x1f2c21284690a4a 0x4614816b1326 0x1a5456c8bbc92a7)) (q (w 0x123c2b68c3912a6 0x1f2c2128a731196 0x30a42bf89930f22 0x5ac292800108d2) (w 0xe3c1c88b92884b 0x152442886a712a7 0x265c1fd8c1694e7 0x256431185fb14e6))) (q (q (w 0x16fc2e388cb091e 0x444488bf0b16 0x264c3e585ab0846 0x232440287810eca) (w 0x2c66466816b084a 0x1ed411b84b90d91 0x151458e874d1176 0x222445f88c50a8e)) (q (w 0x2ef62f185fb0bd2 0xf745de8b9b15d1 0x15cc2c883db07be 0xd143db8b19118e) (w 0x20043ff87810f4e 0x232421188cd100a 0x2c662d5816b084a 0x21ba605cc2110dd)))) (q (q (q (w 0x184c5914c179832 0x188c1fe851e9647 0x232c24789590c4e 0x22fc46285fb1646) (w 0x2e9a28fc58b0cf6 0x2c8e319859f0912 0xf6c53982230b49 0x147c59188cb12b2)) (q (w 0x151c34a869b0ce6 0x2d6c45e4a738a8a 0x22e4198832b1066 0xc443248347056e) (w 0x22ec34a869b0cb6 0x178c2f485fb163a 0x1edc53988c70ae6 0x1cd43e58765068a))) (q (q (w 0x264c40288010ffe 0x23242118581119a 0x2c64000816b084a 0xcc659188ca8657) (w 0xf64226851f17ee 0x1d943c084b716fa 0x264c4028ae90f96 0x108c2c088cd0a4a)) (q (w 0xcac0b584251192 0x2c6434a86730ce2 0x2db40a9451f8002 0x1c341b486e50f52) (w 0xaac1a688bb0472 0x12c34a865b0c92 0x17a409c823304a6 0x1edc25c85330bc6))))))) (q (w 0x1ffc5748781068a 0x231c2b988051002 0x458c832b0a3e 0x10944648423119a) (w 0x12dc5d1415382d6 0x657 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116988373690204239),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,986383984965722142),(20,7139839030168164169486573857538079),(25,14497235079),(26,8560329705972183711912),(27,127008761258150),(30,95667646185505),(72,113810124980367),(74,12885680192),(97,127558852616358),(98,61484056427677875657455837906943557721),(131,12550783030),(169,8929197004861037330511),(181,8929007828385638596687),(185,981886983952629915),(186,8634112159971199967296),(201,133605830860978),(227,1094504467595583690),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(250,194621209362531),(254,1324087979945549830),(255,1324114368224616454),(257,133605830877365),(261,819750800968704134),(262,1035927981128999046),(263,1035927981531652230),(284,1342104577746755594),(285,1342130966025822218),(292,837765199746654346),(293,1053944578930204810),(346,16616688732438838669006218255830958086),(350,11289668611578937106450),(351,1094503917571162286),(352,11289920815357093109778),(357,1094505017351143598),(360,837769598330101906),(361,1089971177462849682),(367,1427412408315340729969287928524547430774603810),(370,126034796609696959604080660),(373,3547447),(387,129207784661197),(405,2332724719933924086383570313297926),(408,55500056047160701521165197936880640074),(415,7084382990303103352984),(417,1116998273120780440),(418,3449203),(430,1094503916161794222),(432,133605361385646),(435,1058470171944501422),(443,8080646790667624857734),(446,66195108779972362072645665),(448,16711639221),(473,1751932143837470730),(486,1085497817022742734),(487,132506923507913),(488,14794739153262386675778),(496,1468216364308684806),(497,1468229558448218118),(523,111838994743435552883564642),(527,13318999609771288756258),(533,12175256455500821782538),(534,12175328513094859710474),(535,12175328519691929477130),(605,1522266157712302098),(606,1522279351851835410),(610,8966176086145489240238),(631,136904701657289),(673,576512435524599840),(680,827018908498869183998549639238),(698,194620672491619),(699,194621209395299),(700,1067481768574460076),(702,15705358563),(703,16242229475),(704,16242262243),(727,13577380161132188983369),(730,127008089751687),(731,65288783422205408773849233),(732,7627077366491404415415201427030088),(733,13282196222757367775272),(734,13282196226605859799080),(746,9150670557827942711496),(750,986407079744479406),(752,4103511361208363789542352484517682080536657986),(768,8671014664117926109263),(769,269902968788159846498022473772),(770,1639371844329504812),(797,86444616258517399339532314),(799,931043344366741608341088960596),(817,1675403390463148084),(818,1675405039931916340),(820,9187573055923462799573),(855,28992077918),(862,14351864145614343323654),(863,1697955469567909910),(864,14499438098204019736582),(865,14647012050793696149510),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3449143),(871,316946806048744554688024018976),(872,120410617389203),(873,3547451),(874,936862532081139847),(877,3350799),(878,3186967),(880,3514649),(883,3547421),(884,3383583),(887,2744607),(888,132506923450569),(889,19261292638),(890,14499591230488700059682),(891,262473513392650549699564290058),(892,14794739135668052885538),(893,14499591248083033849922),(894,3187043),(895,120406859243667),(896,3186983),(899,1121531009068007592),(900,4722888963654916227154),(901,136903761707032),(903,3350827),(906,3186995),(908,3187015),(909,1116976274834137143),(911,707150362641645626),(913,1292563883072208918),(914,4722789852024635015190),(916,3383611),(917,3416379),(918,1121528814205984976),(921,80273610948675),(925,13825720415),(927,3547457),(928,3219787),(929,2028448957264014187361744988487686),(930,3252597),(931,14647165200672710262850),(932,3285353),(933,14942313105852063088706),(934,15052993570294320398402),(935,851282595832750218),(937,3318099),(939,3187019),(940,3318109),(941,986407628963373210),(943,3383631),(945,3481935),(946,3514703),(950,3187027),(952,711649014735487006),(956,3383643),(957,2842911),(958,2687561057042898492551798352908367318299115602),(959,264948790558054204299589312554),(960,3514715),(963,247616118703174372530829410332),(965,1035908187906162790),(967,1089951383434608754),(970,93698466418669450288111638),(971,3023201),(972,1080944184179867760),(974,702641815480746012),(977,12987449150588697935904),(979,3449191),(980,851275993191800859),(983,1116972981198831736),(986,503678057627796674783938580335646133010491),(987,3416427),(989,38688873214930670927953942),(996,1053922586415644778),(998,1035946675645563080),(999,1998909),(1000,86441664356061815668711446),(1001,133604824170586),(1002,3383667),(1003,3416435),(1004,35063092006408789468790858),(1009,40546322157352820808161627779113877583),(1013,62871780481830026556358790),(1015,299615645461918801333137440793),(1016,127007486197902),(1018,114363102478407),(1019,810746350761476242),(1020,96718788228419618752167965),(1021,282280555201983913344918634514),(1022,96721149902591346377883680),(1023,27918336094),(1024,28186771550),(1025,28455207006),(1026,28723642462),(1027,20106703344301110340738612848971055138),(1032,13288783955),(1048,684627416971264024),(1063,127008761233513),(1075,8929061886975671803965),(1078,109411771653769707727052827),(1093,7505108118523597429217689751937106),(1095,819735405792378934),(1097,837749804301860922),(1099,136904768413877),(1101,1121523865061171353),(1103,927821796849270862),(1105,981864992377716826),(1107,7637875396051473678470),(1109,1950089428668399638),(1111,9150670554527931408584),(1113,133605831123122),(1115,232756606401022273084432007182),(1192,133605361385670),(1193,103915527143581),(1194,16309305557),(1195,1504246261309063238),(1196,1504264403250921542),(1197,196819561537603),(1198,196819561537571),(1199,119311240405195),(1200,113813011112078),(1201,3383655),(1202,2629919),(1203,11843233051280771596310),(1204,9187577558973267247304),(1205,1117024659184681049),(1206,10551947470165694996502),(1207,708176663915671796788658446358),(1208,6420237140058287759494),(1209,932357836364718222),(1210,932357836364963985),(1211,2596381181641910286021285139103758),(1212,3449209),(1213,3088705),(1214,11843386222602074521656),(1215,96718234961208694821617681),(1216,1117012018828288152),(1217,1094503917638443206),(1218,14564294809),(1219,3088671),(1220,1585315452715278367),(1221,13872496542763753201752),(1222,8486484160886587252763),(1223,7785453852792479875210),(1224,13023824671998182866958),(1225,27717009502),(1226,3088695),(1227,4722875441310759321679),(1228,4722911482202540408888),(1229,23690477662),(1230,576512435256164384),(1231,9187577559523492823249),(1232,17448145906016103238116823905534804002),(1233,40380189004671561710169697578690240600),(1234,3481959),(1235,1914086473058533414),(1236,38690090862213657397018712),(1237,129207314825423),(1238,9150666051479267770566),(1239,936862535235330183),(1240,977397681265098894),(1241,1914089222441615402),(1242,4722789854223926706202),(1243,116562259992721),(1244,954876934080757899),(1245,3547423),(1246,1080983767806247005),(1247,8855139778499468304443),(1248,6490910862178492698276088439570464),(1249,12987016786332369494033),(1250,112163474841735),(1251,86441664500191847218667534),(1252,10551947473466041819150),(1253,14631026783),(1254,911162559004888571988586995760),(1255,1020099166546584232057572294688),(1256,1094477525801844870),(1257,11437526296992653131814),(1258,14027399318),(1259,72846340956976084891861126),(1260,1288059732078305294),(1261,837771247731761298),(1262,16375980203),(1263,2629947),(1264,132506923630800),(1265,950374433964998806),(1266,136904768422041),(1267,136905506832562),(1268,132506923581642),(1269,1581086),(1270,3514721),(1271,2892097),(1272,86441664446133808216096785),(1273,105563720523806),(1274,105563317870616),(1275,105563586306076),(1276,453138646120000178789680808010),(1277,869282699550032012),(1278,105565599572026),(1279,119859653386330),(1280,864771402066083904),(1281,127007553347786),(1282,12322848430735546228806),(1283,120410416455834),(1284,13023977812529401692192),(1285,3383607),(1286,2547999),(1287,594280738511653838059383537734),(1288,3514655),(1289,136905573728409),(1290,14315123807345938333762),(1291,136905506881720),(1292,1933373),(1293,15839469781),(1294,136905506963634),(1295,1094504467595583658),(1296,38688873214956512337248288),(1297,3416411),(1298,114363102470286),(1299,136905507012824),(1300,132505111470256),(1301,16644571265),(1302,1085494517078286505),(1303,62871780463815627174445190),(1304,120410617798795),(1305,4722789856972772868128),(1306,13208413754460270542886),(1307,95667310641286),(1308,8633787858466026315806),(1309,8929278060856559296542),(1310,8929278060856559296607),(1311,711649014735487071),(1312,14295441555),(1313,132505111175335),(1314,9150670557827942449320),(1315,4722789838828884639758),(1316,132505715417264),(1317,3481969),(1318,15772237997),(1319,131955691233424),(1320,1040445877024571527),(1321,114363101986951),(1322,3039543),(1323,113813010628743),(1324,65289669010057027776749704),(1325,15200693644016407478328),(1326,1630361895557636173),(1327,113812742193233),(1328,2332712332674627857776404397793306),(1329,133605831155925),(1330,2028404384168011861222355525255174),(1331,113643749955256794804297784),(1332,1693419988129865753),(1333,9150639008432972570679),(1334,864791195691196473),(1335,1085484072456282316),(1336,129207784136843),(1338,1058466322848465038),(1339,8892393606303452627088),(1340,129207784038539),(1341,96718788480624496352821280),(1342,113643749955255696299327544),(1343,132506923581610),(1344,129206240657503),(1345,1933429),(1346,792320315233406496654588575776),(1347,16376537323),(1348,86871619919896),(1349,7084261359569871495198),(1350,100066162106422),(1351,13651108582383788974135),(1352,111830102944390724457275474),(1353,1117027414004408500),(1354,12617949363),(1355,13825851487),(1356,11678236767),(1357,1540213),(1358,120410617634963),(1359,128653464518751),(1360,3481963),(1361,1933493),(1362,11585073225236054728730),(1363,1085481323140268174),(1364,86444616281004057234194446),(1365,1540205),(1366,1085497268072218825),(1367,132505110683753),(1368,132506722107441),(1369,1085464828652560415),(1370,12987016786332369551377),(1371,16711852220),(1372,7018421889851411865660019718742042),(1373,1080959577744744497),(1374,134704738697416),(1375,9150449786876590481433),(1376,118761148981398),(1377,28413151358205853526523936),(1378,842261101785858188),(1379,1053962173263995023),(1380,116562125750471),(1381,133605361385622),(1382,115462613680263),(1383,14094229639),(1384,8855301946026721869968),(1385,114363102478537),(1386,129207314784410),(1387,1058466322915647686),(1388,136905573990569),(1389,14094508182),(1390,1099011915849023691),(1391,316941063208415538083814129686),(1392,16309248202),(1393,720663361889706126),(1394,576512435524665376),(1395,4722789871818260496410),(1396,38689574254288856049926223),(1397,2028466290842674116885172300431366),(1398,127007620407462),(1399,1099011915513651410),(1400,1053962723422486732),(1401,232749654376493142173167042574),(1402,7505387856700126030729720984199195),(1403,1098995420422660244),(1404,1085497268139204777),(1405,8634058125577939419334),(1406,1121528813870252208),(1407,856686849419560108616812060701),(1408,127007687565462),(1409,114363102093451),(1410,4722789853673566847002),(1411,287236849347507371761057022026),(1412,6936696433977169420427),(1413,129207784546506),(1414,129207784562893),(1415,11806641357087226429496),(1416,118760544854169),(1417,113813011087441),(1418,15200693613226860347424),(1419,4722789871818059030553),(1421,13577380161132188991567),(1422,1062952328074338395),(1423,932340789974409249),(1424,106390194915956985806004256),(1426,95667780509834),(1427,13577380161132188786736),(1428,38689094625413994817773590),(1429,114363102478471),(1430,95668182868019),(1431,851283145587925083),(1432,1098981125093302363),(1433,94904698711896048877920306),(1434,932356186828890247),(1435,115462614106247),(1436,130307900211400),(1437,95668115349537),(1438,95668115087377),(1439,289712427268365160154757873716),(1440,105564794454049),(1441,13208413754460270772294),(1442,1121523315976634537),(1443,1121523315976364201),(1444,1040455772629418119),(1445,1121530463808970968),(1446,136905506963666),(1447,16712098028),(1448,11677212689),(1449,1121529913650249902),(1450,129207314825421),(1451,12550783006),(1452,118761349890119),(1453,11806492703664571351065),(1454,11678122017),(1455,104575551798932479471476767),(1456,9150539939143084458167),(1457,1089990971088339142),(1458,133604756594787),(1459,1089990971088314569),(1460,7302553858654636807934968194465862),(1461,945851589125415001),(1463,1612416766616289350),(1464,594280738511653838060591497304),(1465,11677212697),(1466,9002984002601855721625),(1467,8707921672962785788108),(1468,108207716328588271648784454),(1469,127008090243279),(1470,1089998118048170185),(1471,1099010266380452044),(1472,14496194583),(1473,1094501717541298383),(1474,8523328116589763641482),(1475,11677212701),(1476,127007485771859),(1477,123616539322239865447612450),(1478,4722789856972504432672),(1479,8523332606440998920267),(1480,1666447868389384242),(1481,98967724851368),(1482,127006881423399),(1483,1878060425422848074),(1484,100616992120970),(1485,14497136723),(1486,14698102859),(1487,14697521179),(1488,4722789838828884672534),(1490,6420223634207812018310),(1492,16376537293),(1493,1121502422503899308),(1494,4722789856972772933664),(1495,13466573562360965169186),(1496,14295916732),(1497,86444616281004057234194454),(1498,14497136663),(1499,1666466560019808338),(1500,12987485179385716801568),(1501,8892389113699881304268),(1502,33801262269137772886478038285617666133936902307846),(1503,2271889873848535090615370251567138),(1504,914326391666892934),(1505,972892979911155850),(1506,136904701452438),(1507,15772000413),(1508,120411020501166),(1509,66196474086762586370695314),(1510,869282699550081172),(1511,783713756471443590),(1512,1085496717980836042),(1513,851282046076944552),(1514,1121525514328776878),(1515,134156526633164),(1516,1121528264315805900),(1517,12953436218),(1518,14698496027),(1519,16712040661),(1520,9187564043226314375342),(1521,14496743507),(1522,16443605173),(1523,136355684122836),(1524,3039579),(1525,64080005226082965445083276),(1526,115458788417671),(1527,129204294623260),(1528,106391892169537453822771225),(1529,134156727894099),(1530,827042477460491789297842208840),(1532,783718705347633303),(1533,132506990739537),(1534,1094493471002304665),(1535,901329760518984575619112189995),(1536,110025605532102609328504906),(1537,111838108835827811588194388),(1538,1094507216374620371),(1539,127008090169494),(1540,1121528814004502732),(1541,1062945180174999579),(1542,62480003920864786923007733964240257054),(1543,1085496717980950733),(1544,1085494518957547718),(1545,16711885004),(1546,136355684122841),(1547,129754050314273),(1548,129754049290271),(1549,118761349963929),(1551,132506990485680),(1552,1062945175678214171),(1553,1666456664415027250),(1554,13651113095329265180691),(1555,132506655146185),(1557,118760544657561),(1558,132506990485703),(1559,4206317070399232958482),(1560,1121523315976511686),(1561,1085495067505336465),(1562,132507057684680),(1563,62871706699349633019265160),(1565,136903761952921),(1566,833264898989736108),(1567,1121523865061089449),(1568,1121528814138753193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109607681131765 0x152442889530d49 0x1b962a48bee8a3f 0x2144539c9530d55) (w 0x265c31185490bf6 0x264c46587cb091e 0x16ac34785bf0b8e 0x40a9850702d6)) (q (w 0x180624486009633 0x14744198b731339 0x180400081530a0e 0xcc2591cb190c03) (w 0xf6c5c989590c2e 0x304c44b859f168e 0x1d9458c81530002 0x122431c4331900a))) (q (q (w 0x256423888cb16db 0x168401a83db0442 0x20143b283310b3e 0xcc658c8b230b02) (w 0x2322591c7d70ffd 0x5ac19884230c02 0x183435043319632 0x54c3478c131633)) (q (w 0x2ef45f84ba38002 0x15cc2c883df07ba 0x16ac5d188c90846 0x1e9c3c089930f22) (w 0x1ffc3db8801068a 0x231c402851d1066 0x23340b585070662 0x180630081530002)))) (q (q (q (w 0x20cc4c9879117e1 0x54c5d1c5070a3a 0xf745de41538002 0x2e9e2b9842307be) (w 0x165c246801b1779 0x54c5d3847108ee 0x180446484230ae6 0x1e043d383450f6e)) (q (w 0x201440087ff0eca 0x23340b58331118e 0x5ae244863682a7 0x27e2198c5c516a5) (w 0x99c3524601891e 0x2e9e2fd86a293f3 0x21441c581bf1179 0x2ece17789531726))) (q (q (w 0x14e25f7c0f3032d 0x304c5a78bf188ba 0x18345a74bf78996 0x30760a980011826) (w 0x171c465851f132d 0x433385070b7e 0x2ea44654c2982a6 0x43338507132e)) (q (w 0x2c3c45e499782a6 0x1a9419c87e306d6 0xc444cb851f1346 0x199c2838c290d2e) (w 0x264c39a81530002 0x232c30082d08fc7 0x2cc428f861103e2 0x12d42678ae90d42))))) (q (q (q (q (w 0x1f8c2be86530caa 0x433385071826 0x3074464842302a6 0x18045fb88c28c03) (w 0x2d02300c00102a6 0x1f8e5c98bab066e 0x30f24cbc1b916ad 0x2ba631986390c16)) (q (w 0x15b43118bb3174d 0x1a8a587c7910f96 0x1f8c5d98b418c26 0x1a941338bd296af) (w 0x199c56c8699169e 0x600081530c02 0x1fd20a9c57b09dd 0x271c45d4601883a))) (q (q (w 0x167a3fac39513d6 0x13944d54ba787de 0x1c40488aa897a7 0x307612f82489553) (w 0x17e42f8839500b2 0x280c58f857f117a 0x15cc2c84c298906 0x280c61cc3db118e)) (q (w 0x30e427d4c3d88fe 0x21ba61cc4b516f6 0x1bd43884bcf979e 0x26bc28142898512) (w 0x19c44b4471187e2 0x181c621c3d9135f 0xf942bf85f10c1a 0xf62622c47f1406)))) (q (q (q (w 0x12d427d83e517aa 0x311420e84330a5e 0x107461c852e988f 0x9544d04c39987a) (w 0x6e41db83bb15ca 0xabc45d8395117a 0xc2443788b9056e 0x12dc22684ff165a)) (q (w 0x19241ec8217096a 0xf6c1f285970c8e 0xc444638b630ae6 0x1a6c5d3865b0ce2) (w 0x160461c85ab0d2a 0x22fc4628c471192 0x149400088c11112 0x20143c089930e6a))) (q (q (w 0x233440083450f4e 0xc261ea89ae842f 0x121a4d0c1fb1171 0x139c1ec49af8106) (w 0x1c643ba8512988f 0xfec5b183e109aa 0x164c2c8802307b6 0xfbc5ea8b628eeb)) (q (w 0xf6423c8b0a9893 0x2d5a585cb6716c6 0x19c4184869915b2 0x2d5e624857f1616) (w 0x171c2818bf90b51 0x21ba5b3c3ef174e 0x22f432481b9165a 0x16ac34a889b0cb6)))))) (q (q (q (q (q (w 0x2d9c46385730eea 0x23345ab88c90b02 0x23045b988330cf6 0x1e9c1a285690ada) (w 0x12244c988010f22 0x2e8c0008525042e 0x2240418a36842f 0xac04889708eeb)) (q (w 0x14bc20e84870bea 0x13ec28184b50986 0x28543ab842c8beb 0x193416d86649137) (w 0x19c41ec4b2d8c8e 0x2fe630786a296af 0x15b2625c7e31766 0x204c43781b71322))) (q (q (w 0x12240388775034a 0x230421e847f090e 0x30f24c8c0ed0002 0x1e9c5b984310f46) (w 0x20cc1ec85ab0f22 0x13bc5d389931002 0x2644464858116ce 0xfbc26684bf0a06)) (q (w 0x446088cd16f6 0x2d9e27389aa8f47 0x1e8a626cbd907b1 0x1e8e10b88c31746) (w 0xdda627c43d06cd 0x30f42c8843f07b6 0xf621bbc7110ae6 0x12d427d83e50bba)))) (q (q (q (w 0x1a5432d86710c8e 0x23242b983770b56 0xae436445dd919a 0x1d5432688b90086) (w 0xf8425a810b007a 0xfec01184fb0a06 0x22fc2c8859307b6 0xdf45f147559112)) (q (w 0x1a5432d86470c92 0x2dcc41987550b56 0x2b921bec56d0ad2 0x12242ee4be3807a) (w 0x1e443d3834506fa 0x23242b989931002 0x230c00088c1189e 0x2f7c1ec437d919a))) (q (q (w 0x231c2bf837c8bbb 0x85e5d182170f46 0x280c3888bc10909 0x13444d437d87de) (w 0x226e0cd886e8f47 0x2f3a5d1c1391551 0x1414076802b0336 0x26ec3bc852f096a)) (q (w 0x2dcc2b5879b0f22 0x110403889851066 0x280c242841d0866 0x141c00088c107de) (w 0xdf406885029783 0x2f041becb7b07de 0x226a5e7c0011182 0x226e03880ed034a))))) (q (q (q (q (w 0x2f7e1ec860d17cd 0x17ac5b9889b090d 0x26b428b88330a0a 0x2f7c50d84e507de) (w 0x103c2b4879b1376 0x122400088c10a0e 0x17ac5418b06987b 0x15c43ba8487083a)) (q (w 0x2d8c4d68a4f0986 0x2dec1f78b7d096a 0x2f3c61e88c3119a 0x230c10b80011182) (w 0x26142198c28960f 0x2b942448b731066 0x446085070ad2 0x2ce25e7c80513da))) (q (q (w 0x226c51b84ff0986 0x17e461483e500b2 0x1c4423f84830be2 0x2f8a614c0011182) (w 0x28dc25a84ff16d6 0x30a420e84410a5e 0x284400088c10e22 0x140a5b5c8050f02)) (q (w 0x11e42208be3807a 0x15b431185fb0be2 0x44608b6b0912 0x200c525880513da) (w 0x231c2bf85ad179e 0x85c46788cb160e 0x13ac5434b079186 0x2dae20784a107b2)))) (q (q (q (w 0x2f0600088c11782 0x2d8c5e7c4e7150d 0x23041f78bc116f6 0x17525e0c8c30002) (w 0x23045b58607079e 0xf945b14b6b8002 0x1642414c2987aa 0x314622085f9187b)) (q (w 0x17d2629c6070ba9 0x1de430385f108f2 0xf645a8856d0f22 0x122425484a11026) (w 0x15fc5b58c2918a6 0x230c00088c11782 0x26422fac217160e 0xfbc5bd8503099a))) (q (q (w 0x2f7a4c8c0011182 0x2c1e20789ab09ca 0x280c1b3c57f06cd 0x26441b34b6b887a) (w 0x230421e8b6b160e 0xd9e2fa82170002 0x12941ec8b67150d 0x1dd452745f58942)) (q (w 0xfbc5bd8b630986 0x2c04076819a9323 0x2341ec84c310de 0x2c1e03884a30eea) (w 0x14442818b251065 0x10cc5e84b6b8a0e 0x31443888a369783 0x14fc2668ba297a3))))))) (q (q (q (q (q (q (w 0x2f2a629c43d1356 0x26ac29f8bcb81aa 0x2a0c3be4c55887a 0xf5c22e8b61096a) (w 0xb44d684490416 0x1214283841500b6 0x85c467837d1406 0x2e9c1f785a9044a)) (q (w 0x446083670b02 0x308455c477d9186 0x25e46068a1b16a2 0x1e4c4dd82eb0ef2) (w 0x233c2b4879b0f22 0x18ac24488c3119a 0x12841ec84a91026 0x104410b83ef135a))) (q (q (w 0xd9c2c08ba70efa 0x2e923bec0011182 0x2dac2818833000e 0x2c0255cc5070a22) (w 0x28dc10584bf021e 0x10c421f802d07b2 0xdf45018485082a 0x2dea5d2c22507de)) (q (w 0x12841ec84bf1436 0x2e9420889ad0c56 0x16a41128ab90efa 0x85c46783ef174e) (w 0x446083670b02 0x37e06f80d88efb 0xf82606c4790a71 0x164c37d80230ea2)))) (q (q (q (w 0x16b424c84950cba 0x23144658a0f16e2 0x1e9c4638001117e 0xf44084c579002) (w 0x121420e805b0a5e 0x2345ae403d88fe 0x2acc20e886f0906 0x16ac2fd86390bc6)) (q (w 0xf6c1f285910baa 0x3166463803d1023 0x2304572856918ae 0x264c3c885730002) (w 0x20043d388050f02 0x233c46387ff0f6e 0x232c2d68c3898b7 0x20143c080011182))) (q (q (w 0x233446388010f4e 0x13fa62ec5071186 0x178c25a852d0c76 0x175433e85fb0c8e) (w 0x20cc62e8c591872 0x316c28385111852 0x15cc00088c11186 0x1e9c40287811422)) (q (w 0x1ffc3db8801068a 0x30e646688cf118e 0x10c421f898517c5 0x2f8e5b9883308fe) (w 0x2b942b48c571022 0x1e442b980011182 0x1edc40087a71326 0x204646788c70ffe))))) (q (q (q (q (w 0x12d4323867d06ed 0x14944088507018a 0x15cc00088c11872 0x231c40083450f4e) (w 0x2cf2062c8cd119e 0x12a425a88131836 0x16b433e88cb0c8e 0x141c28888330eaa)) (q (w 0x31424485690ada 0x1e442b980011182 0x20041a287a71326 0x31646688cf118e) (w 0x17fc312824f0bc9 0x164c3a5821503ce 0x125432e865f0d16 0x232c5b885ad0932))) (q (q (w 0x15cc44488bf118a 0x1e9c4c987ed0f96 0x231c3ff87b71002 0x31606288c886ef) (w 0x3123aac6fb0ea1 0x31610b83670efa 0x85e1c583891725 0xd9e13f82830d95)) (q (w 0x1df62d981f90b25 0x204643781390331 0x214459ec38d0d49 0x316610b86a49873) (w 0x120a62dc48913c1 0xf941ae4c5d883a 0xd7426483d898bf 0x31861f983e7146e)))) (q (q (q (w 0xe5c1d28b3b1179 0x318e1f48a369677 0xdf2632c02d0415 0x71a385cb730e16) (w 0x255416583d90866 0x312a0a9c57b02a6 0x2d4a625c69915b2 0x2dcc4198c4b0a42)) (q (w 0x2d4e333899b0ad6 0x2e3c44d8b890a5d 0x1de43cd89bb090a 0x26c25c4c3ef0f22) (w 0x2c0428a8b8f9136 0x3082633c3ef16f6 0x2754259886f08c2 0x121c44d87750122))) (q (q (w 0x2e242978531083a 0x1e443bc879b1376 0x12d426787d307de 0x12ce3cd89bb18ce) (w 0x129c28e8b8307b1 0x1c2c40988330946 0x12cc3e9cb5116e6 0x1dd413480ae8967)) (q (w 0x2ecc20c84cf0d46 0x2b644b486530fc6 0x14742be86990d2a 0x1274419870b1026) (w 0x15a40d48b730912 0x4460899b0ad6 0x233c5a986671196 0x265c45e470b818a)))))) (q (q (q (q (q (w 0x30e41d447e3872a 0x2d3a4cbc191035e 0x2d4e333843116fe 0x1e042b484890079) (w 0x10fc5704b7f8f22 0x2e0e00088c11732 0x2e265f184890ad1 0x133c208841517a1)) (q (w 0x15ec15f8983135a 0x2dfc57242bf87de 0x23041f78993100a 0x2e242b54b7f8002) (w 0xfbc5bf88c31336 0x1a2a5bfc0011182 0x1b444284b89972a 0x234268886f035e))) (q (q (w 0x2fcc2984b958eea 0x27ac507814d0ae2 0x1a2c01e8a6d07b6 0x201432d87ed0f02) (w 0x1f8c45d8b711326 0x15ac2b484891676 0x16b400088c11336 0xb7a01ec8cb118e)) (q (w 0x176421e83db1626 0x194c2b8857d16f2 0x258c4bc898b0cb6 0x222446287910f26) (w 0xb7e46388cb0c7a 0x120c1b084311309 0x12744198813172a 0x15ac2b48b730912)))) (q (q (q (w 0x230c26588cb05be 0xf600088c1007a 0xb7e5b88b65141d 0x3143858b7f0079) (w 0x12243e9856c807b 0x1104241456986fa 0x1f4e3ba8a370e17 0x122424e87111026)) (q (w 0x266e62f84fa9317 0x129c24283e90fa5 0x128c2624b138eea 0x10f43ba8b130906) (w 0x274416683a8898b 0x1dd4044808d0cae 0x1fd42978813096a 0x2c3c5088781093a))) (q (q (w 0x44608993100a 0x10f422088c300e2 0x104423f8485083a 0x312c19889690816) (w 0x1a6446580011182 0x199c34a85ab15b2 0x233c01e8507018a 0x230425985688663)) (q (w 0x233c01e85070002 0x12ce19888c9018a 0x10745a9852f1185 0x127440987750902) (w 0x264c4028b0f0f02 0x199c46580011182 0x194c32a80d7096a 0x25a42be840b0822))))) (q (q (q (q (w 0x2b642d583310966 0x233c33386990d2a 0xcc601e8507018a 0x6e40a68bdb1179) (w 0x1e443c0856d0a62 0x4144378993100a 0x140c25a84891186 0xfbc5bd837d12a2)) (q (w 0x230428385111066 0x114c3d144b38002 0x1e0431185310a5e 0x15a64c988050f96) (w 0x15a23d1c43312e5 0x132c26788c31316 0x23142ec899b096a 0x16b400088c1117e))) (q (q (w 0x1fd660d8c168ad3 0x25ce2c9802307c1 0x12d429785db141e 0x17f437d87510fea) (w 0x23142b686230bf6 0x232c46385ad117e 0x1e044c987cb0f22 0x440087a7100a)) (q (w 0x66c0fd807c8feb 0x21bc45c80430b2a 0x3b40858b2507b6 0x165627f84fb1836) (w 0x133c297877518b9 0x1d3436d8595096a 0x159c24e84951026 0x22fc46287f50912)))) (q (q (q (w 0x231c2b488c90b5a 0x2844465850d0a12 0x20043d388050f02 0x230428385111066) (w 0xd8446184b30002 0x31401e85070662 0x280c22e8632807b 0x11fa198c4a10b7e)) (q (w 0x128453744b38866 0x128438887ea8acf 0x130416583d90bee 0x2b4a2b4c99b099e) (w 0x19ac5744595894a 0x15a236dc6950d36 0x1b6c51b85c90882 0x159c4cd84cf0e22))) (q (q (w 0x22f22b4c99b0982 0x9ec1b583bd1586 0x18445b986370d46 0x147460988330942) (w 0x286c1ec46db8a0e 0x18e23f5c607079e 0x199c36d47f5844e 0x2d3a36dc0011182)) (q (w 0x1a8a4c5c667133e 0x2e4c537c63704c2 0x19541ec82e70c22 0x1a642b4857d12aa) (w 0x1a542e48b4b15b2 0x233c36d898b0cce 0x4460803d018a 0x28dc01685a88ad3)))))))) (q (q (q (q (q (q (q (w 0x280c56384848db7 0x13041ae498b87de 0x2e241814ac387b2 0x21bc08988b9063a) (w 0xfbc58080ed12da 0xdf426085668227 0xf9457d4ac796f6 0x1212574c3d315a7)) (q (w 0xf6463084c90db6 0xd742bd8bc118a2 0x1b6e17482d08993 0x22ea587c41d090d) (w 0x18446054107820e 0xf6446180911552 0x141426084cb099e 0x15ac3cd89bb1136))) (q (q (w 0x121423f805b16d6 0xf62589c0011182 0x18442be8b2592aa 0xfbc2ea82cb16a7) (w 0x19ec00088c11626 0xc343ca88329627 0x2dec580898501da 0xbac32b857d0556)) (q (w 0x1e6c33684c112aa 0x12842b683d91586 0x44608b130912 0x181c26485d48f2b) (w 0x133c07f85048993 0x1752561c4850eea 0x132456183ef16a6 0x2d4441988130952)))) (q (q (q (w 0x230433d879516e6 0x132c57d44c98002 0x226c2818adb0fd6 0x2dac2b5879b1376) (w 0xf94242847f00b6 0x230426484a507a6 0x181c60f47958002 0x22f457d82a31137)) (q (w 0xf4c2428b1f172a 0x2d4440983e5094a 0xf42b484c90f2a 0xf606280011182) (w 0x1f9a062c7170579 0x16fc5d342bd8e96 0x141423e853a8993 0x16a42e18ab888fb))) (q (q (w 0x121a2b4c3ef174e 0x15a446743f387e6 0x8dc2f445698992 0x1e5626886d08e2f) (w 0x2c0455cc4e509a5 0x121402d8a370056 0x2c4e1f78a0306fa 0x3124633851509a5)) (q (w 0x62c095852296a7 0x103c3d48a4f031a 0x2644554877500a2 0xfbc4618441090e) (w 0x2cbc45d412b9626 0x13ac2f581130d52 0x103c4d889ad09ca 0x25e43cd82eb1376))))) (q (q (q (q (w 0xfbc24388cf0f26 0x65c3d486a8965f 0x26b407684e70bd6 0x30a4281803316c6) (w 0x10cc4e28833165e 0x26ec5a98b13090e 0x230c01e83ef0f36 0x2cda5b2c0011182)) (q (w 0x1dd423d8a4f09a6 0x2c4c0958a3716ca 0x21443cd89bb16a6 0x2304461803d0a92) (w 0x13944c0412b8002 0x4444e28b010b6a 0x121c2198441146e 0x2d4c095886f0122))) (q (q (w 0x446083ef1626 0x41a095c79b1376 0x2f9a083c9c713b2 0xf6420a8ba70bd6) (w 0x21bc0868b0109ca 0x1c46098833020e 0xdf42428433130a 0x446083ef1406)) (q (w 0x128c445809a9303 0x145460984b51362 0xfbc4668c4918ce 0x2cbc4c288329117) (w 0x2cbe1f784870866 0xfbc28180d116f5 0x2c1c5278bde966f 0x222c59b840f165e)))) (q (q (q (w 0x4ac004800d1302 0x1e6c3c889bb0faa 0x230c00088c1007a 0x22f41cb88b88257) (w 0x41a445c325063a 0x21bc4c288330de6 0x1214046843300e2 0x12244098a0306fa)) (q (w 0x232c095856f156a 0x230c00088c107de 0x262c22e86a68257 0x254c2b784891406) (w 0x167c4c982250f22 0x214409585810b52 0xfbc01e88c30a92 0x169a095c0011182))) (q (q (w 0x254c2e186350442 0x2d82379c6070d4e 0xf5c0c6820b0196 0x262c589845f005a) (w 0x16a41128a03090a 0x6361f785810b3e 0x1aac27384eb16f5 0x634250862b07b2)) (q (w 0x1324613822512a6 0x1bcc2c085a90b3e 0x230c2a488510256 0x446083ef007a) (w 0x3540668b008257 0x304c3798b2e831b 0x12d422d844916f6 0x121c20e805f0a6a)))))) (q (q (q (q (q (w 0x1e444dd87791552 0x2c4c244856f0f36 0xfbc0958139031a 0xf4461854910a2) (w 0x294a095c0011182 0x622264c7d30eea 0x20cc3d480dd039a 0x23443781070332)) (q (w 0x14545ea410780e2 0x261444588328f53 0x16b432d868b09e2 0x38c3d488cf16e2) (w 0x10cc1f283d90986 0x13240838483090a 0x230401e854910a2 0x28443f688c70002))) (q (q (w 0x204c2b78489100a 0x232c4c98791156a 0x164c01185908fa7 0x149c2f18bbd0c3a) (w 0x231c2b98377165a 0x1f5c3db88050f02 0x1f9c40087a70ffe 0x231446584990e96)) (q (w 0xf42a38545117e 0x191462b88ce86ef 0x14d41ec83570f52 0x107421983e5008e) (w 0x6424184850d92 0x21bc0cc896d00e2 0x5740ab81391176 0x232426487d30172)))) (q (q (q (w 0x1264409874d06ee 0x1cac2b78ab50912 0x1ffc3c88a110f02 0x23144658993100a) (w 0x15142a38889117e 0x230401e854910a2 0x110412443778002 0x1b9458e85f10be6)) (q (w 0x8c36446e58c0e 0x164c2c887c70972 0x16ac30287b5046e 0x2c7431982531176) (w 0x107430885e30bd2 0x222445f847f15f6 0x15cc30d88c30a8e 0x55c06c47b59192))) (q (q (w 0x196c155809b15ee 0x193400684c301c6 0x27c2418aa90c8e 0x127c20e852b0a4e) (w 0x18443b485e307b2 0x100431986fb0bf6 0xf941f885910b56 0x15bc24487b507b6)) (q (w 0x1e043db87d70f4e 0x1ffc40087911422 0x23242b98993100a 0x15fc1bb861b0dca) (w 0x22fc462812b118e 0x214446685450a8e 0x230401e88c30a92 0x11045b5409f8002))))) (q (q (q (q (w 0x26443d48487119e 0xfbc1be8b630de6 0x14342f040e38a0e 0x10cc622412b8abe) (w 0x1ea461483d91616 0x264c3e5812b119e 0x231c2bf86e51196 0x22fc46285d901c6)) (q (w 0x230c2a488510a8a 0x141c00088c1007a 0x82c185869881c7 0x139c4d682250062) (w 0x167c2b48b630a06 0xfbc5bd8b7d0b52 0x10944d0430b8a0e 0x149c29484ff177a))) (q (q (w 0x1a5432d8647096a 0x165c46785ab080a 0x141c01e8a0f0b22 0x20143c08a110ae6) (w 0x1e9c3ff87d70f6e 0x2cb21bbc8c71002 0x8c2c985ad1736 0x1d2c38c87e707c2)) (q (w 0xddc1ed83fb142a 0x151c45f88c51196 0x141c000803d0a8a 0x1e9c3ff87d70ae6) (w 0x29ca1bbc8c71002 0x15a63388ad9133e 0x14ac0cd80751779 0x3b4082863b10de)))) (q (q (q (w 0x143428888330a06 0x204c1ec8569119e 0x1ed425484a1094a 0x141c461854910a2) (w 0x30022b4c8c90ae6 0x2da433e86470a4e 0x10143a587b10f8a 0x186c2b483db0b22)) (q (w 0x1edc3eb87a706ee 0x1ffc4008a110f02 0xc2c4638573100a 0x27c07188c90b02) (w 0x446088bf118a 0x230c46685450a8e 0x10544d6409f807a 0x204408340e38b3e))) (q (q (w 0x41e0388775011a 0xc2e1b5838d0ff9 0xdde1eb861117cd 0x1a9c33b86131725) (w 0x17044a9851f07b2 0x15a62a488510b86 0x18ee2e3833d0d35 0xac3c88bb90b69)) (q (w 0x15c6298a370dd2 0x1224266853f090e 0xfbc62a89ab087a 0x82a33bc0011182) (w 0x2c045678139084a 0x2e8c24344258a7a 0x13341ec8431140e 0x10961f78425097e))))))) (q (q (q (q (q (q (w 0x281c51b8057090d 0x140c1ec80310862 0x15bc2838bc9166e 0x104421286e90f22) (w 0x16a45d282250912 0xfbc33b8581174e 0x109600088c1013e 0x21ba33bc3e71861)) (q (w 0x4e4554819902ce 0x88410546f380e2 0x187431988ca8ed3 0x17ec1ed85910b56) (w 0x1bcc2f18489090a 0x28443db87a70ade 0x20143ff88010f22 0x107446485731326))) (q (q (w 0x230429c853d1356 0x1094463809f0002 0x12245e5461d919a 0x1edc3eb856f082e) (w 0x15cc4c987ff0f22 0x230404f8c4f1192 0x1094463857f0002 0x230230ec61d119a)) (q (w 0x15fc04f8001189e 0x2c0c5e147a9884a 0x2f0a3d8c5071796 0x11841ec47b59462) (w 0x196c20386a10fa7 0x12d429b8647090e 0x141c3d88bc90f6a 0x1edc20b86f30c3a)))) (q (q (q (w 0x28443ff87d70ae6 0x231c3d488c9100a 0x230404f88cd084a 0x54c15f409f8002) (w 0xf945c78ada82a7 0xafe1ae899b07aa 0x12744658c050dc9 0xafc26784c91026)) (q (w 0xb7c46742bf8912 0x121456e83db0cce 0x2ad440981070906 0x27c00088c11196) (w 0x122401e854910a2 0xafc2b742df8ade 0x264c40287911422 0x27c01e80011182))) (q (q (w 0x173425289e0857f 0x1a9c327895306ba 0x21443728607150e 0xafc461435d8a92) (w 0x187c18586a6857f 0x7d420e85e30bf6 0x285408386fd0906 0x2ad424484991026)) (q (w 0x27b439a87b70ade 0x20144c987ff1422 0x230445f88c51196 0x151c04f863d0002) (w 0xf42a488510a8a 0x44c45d41f59192 0x26ec17589791662 0x1e6c3c9866d0982))))) (q (q (q (q (w 0x15bc1ec8833119e 0x122425289851826 0x4460898b158e 0xafc2c581f51346) (w 0x44e461809f007a 0xf941f888a707b1 0x12142418955099e 0xb7c55a8813020e)) (q (w 0x27c2a488511196 0x122400088c1007a 0x2d3c2ea41078ade 0x255457483d90c22) (w 0x122408381f58afa 0x201450889ed0ade 0x446081130afa 0x41e46182bf013e))) (q (q (w 0x196c3338b71119d 0x1a840f786188227 0x2e9c187864f0416 0xf64003841115da) (w 0xafe260845b0892 0x1c40d28a4710dd 0x140c07682bf090e 0x141c1f7837d16f6)) (q (w 0x230404f810702a6 0x2b6428f41538002 0x2b1c0a942bf8cce 0x2304083809f0a0e) (w 0x25cc2c841538002 0x4ac2bb87cb12c6 0x1b2a095c5ad0a1a 0x84445e86870642)))) (q (q (q (w 0x1a844a9838d0cb6 0x188c2fd85ff0d4e 0x20044c989790f96 0x222446585ad0256) (w 0x214404f863d0002 0x231c3a6855f0a92 0x143450a87190dfa 0x151c2a288c5117e)) (q (w 0x159c0fa412b807a 0x20cc5fe812b06ba 0xafc467851102a6 0x214404f80011182) (w 0x141c01e88c30a92 0x18841dd4107820e 0x25e439a856f0d16 0x2014400899313da))) (q (q (w 0x121424487ba8257 0x28dc088802b10de 0xfbc580818d01da 0x261c53441538272) (w 0x2e0c43788b9032e 0x28dc282811101da 0x148c32d80d307ca 0x15f44aa86530cb2)) (q (w 0x4e44c2883302a6 0x14f44d588cf0862 0x141c5fb85391462 0x41c04f83610996) (w 0x14e204fc0011182 0x41e2188a071796 0x127455a87970c51 0xd7c4da88ba82a7)))))) (q (q (q (q (q (w 0xaac30c8a070272 0x1a9432a836b04ce 0x84600088c10d42 0xafe1ec84c70da1) (w 0x120c242843f1709 0xc2e1f7848485bf 0xc3e0008b131181 0x20cc06e818d0051)) (q (w 0xc2c046886f0366 0x15942b0880513da 0x27c01e854910a2 0x230c18780011182) (w 0x5da185c09f16ba 0xe340c4818f00ca 0x6e441988bd01ce 0xc3e0d481910366))) (q (q (w 0x21bc1f789851855 0x2dcc3f18833061e 0xc2c25184a707b2 0xf4461854910a2) (w 0xd7e00088c1013e 0xd7c5b98a411065 0xc2c25184a707b2 0x2d7400088c1013e)) (q (w 0x8a44a9430b813e 0x62c1afc0b3015e 0x1a9a1b0cb0300ca 0xf6422e845f06be) (w 0xf941f88a371482 0xd7e241848506c2 0x2dc4098851d119d 0x63c066865b0142)))) (q (q (q (w 0x21bc1c680290d4a 0x1dd404688bd01ba 0x2dcc419835f163e 0x21442b285610352) (w 0x230404f803d0a92 0xa640289ed0002 0x27ac4678a6d14f9 0x29044c2830f0612)) (q (w 0x20cc59d88c71196 0x27c2b087e316e6 0x129c1ec880112f2 0x214418580290946) (w 0x2304461803d0a92 0xa604f8b5d0002 0x129c4c28bfd07b1 0x20cc1f78ac30946))) (q (q (w 0x4460809f16e6 0xb2c1c886188617 0xf6433686a10d4a 0x2142165c4a3094e) (w 0xc2e01e85490616 0x22f413d8b1f0169 0x17ec1c6803f0c4e 0x1a84352851f0f96)) (q (w 0x2dcc41981131326 0x15840d482cb0616 0xf42a488510aca 0x232c00088c1013e) (w 0x230c04f802916ba 0x20cc0d4835e8053 0x214401484a916e6 0x230401e88c30a92))))) (q (q (q (q (w 0x4c2185c09f0002 0x33419d83331526 0x63c0c483bf0142 0x3741c682a30d4a) (w 0xc2c58f8775117a 0x21440d480011182 0x20cc01e88c30a92 0x286014809f16e6)) (q (w 0x230c1ae89a303e9 0x120c1b084488547 0x30cc2b481f48617 0xa8c1858b1f117a) (w 0x204c25480a106ba 0x1524428802916a2 0x6a400088c11186 0xa601e809f0ac2))) (q (q (w 0x12141f382bf05bd 0x31340af8c628143 0xd143db88cf082e 0x15cc40087ff141e) (w 0x23241ed80a1118e 0x3154083848506c2 0x4460809f0352 0x9a430c41f58052)) (q (w 0x30644cb818f16ce 0x2cec0d489eb071a 0x2dcc41983d901ce 0xa8e21f8a3684d3) (w 0x69c010853f01fa 0x22f41d481b902b6 0x7d425184a704d2 0x20cc3f18b3b0352)))) (q (q (q (w 0xa400088c116e6 0x3745e641f5813e 0x2c7c3ba88bd02be 0x20cc0d481f504d3) (w 0x2304014809f16e6 0x44c10841f58002 0xb2c16f84c50afa 0x7d44668795172a)) (q (w 0x214400088c10ac2 0xf404f8029170e 0x164455785e2807b 0x20043ff87a70f6e) (w 0x10741ed88c70ae6 0x232424184850142 0x28600088c118aa 0x2dcc41981a904d1))) (q (q (w 0x2d2089cb8710a2 0x28dc01c80211566 0xd8405088cd0f2a 0xf425481070226) (w 0x23045b988330352 0xa45c388510002 0x604f8b5d013e 0xf4c20483cf15f5)) (q (w 0xa638a82c08043 0x316201ec6730d31 0x1a9204fc5cb0d1e 0x2e4c10b80a18ce6) (w 0x18cc31c8613053e 0x233c35d88bd013e 0x27e35b88cb0d66 0x1a9c352861116ad))))))))) (q (q (q (q (q (q (q (q (w 0x17242e58217020f 0x2e4c339869c8227 0x18e4309829f1756 0xa6c38341f58c66) (w 0x27c08981f48423 0x1acc46786bb117a 0x85a04fc6b71196 0x1a5a0fac6a715f2)) (q (w 0x184c1ec8bab09d6 0x103c08981f50c22 0x1acc46786bb117a 0x27e04f86b71196) (w 0x85c5c986730d45 0x7d631a8af90536 0x7d43098bab0d35 0x1aec45e809f0226))) (q (q (w 0x1adc46586b3119e 0x44e0798af2813f 0xd520fac66f0d45 0x27c00042178da6) (w 0xf642728af08003 0x9a619c869a813f 0x1844350868f0c65 0xb060a18530857f)) (q (w 0x772165c57b1359 0x214a16fc03101a2 0x223a185c549070e 0x133423e415782ae) (w 0xcce19288e4861f 0x2b341f88537090d 0x140c27289b08677 0x55a1aecacd07e2)))) (q (q (q (w 0x524364415782b2 0x115c302435f828a 0xdf62558a2886c3 0xf3e008800f111d) (w 0x1da2212c26f0b4d 0xf3a016c02d04e2 0xe9c43842718016 0x13161b586aa879f)) (q (w 0x298a264c3a71171 0x24c243451f8af6 0x15a63f588e08ac3 0x173629f80d50a71) (w 0x21c230cc38f0d49 0x17ec0b5461d8736 0x187e04c848482d7 0x18fa372c45b0891))) (q (q (w 0x5740c442bd857a 0x31c0c740e181c2 0x98c35340c78316 0x894106463f84c2) (w 0x224041888e8de7 0x1c5620a83d88e0f 0x1b23b4c2610c6d 0x9960c3818904ca)) (q (w 0x1e5e0a0855b0331 0xf9e50383e707b1 0x6ec53089eb0129 0x286a3d4c5570272) (w 0x2a842f189b10bf6 0x3b401583010e42 0x57c51f83f1159a 0x107415b87a91096))))) (q (q (q (q (w 0x221c18e8537087e 0x10c44c28a891826 0x15cc2ab89cb0e76 0x2a62390ca81153e) (w 0x155c3908873073e 0x1fcc07688aa8e43 0x196c51f8a69159a 0x196432982ab01a6)) (q (w 0x162c2be8721110a 0xc7429b843f1502 0x26145448c13110e 0x155c4e5873b0862) (w 0x1a2c35f86568e43 0x26c42c085ab09d6 0x2b3c01585a90b4e 0x6341f780ed147e))) (q (q (w 0xc74390887f1602 0x304c4c288871512 0x2a04218843f0a6e 0x155c4e5873b0d5a) (w 0x25c54c46ad8a0e 0x121c02b8a3f0d7f 0x1c8639d818d07de 0x2b5c2f889d50fa5)) (q (w 0xfc435f84868f53 0x6f442546bf8e76 0x1ed660685048f63 0x1f8e1ec84bf0a71) (w 0x45454647fd9396 0x204606686ad147e 0x10fc23c84fb0a7a 0x12fc39d87b50ffa)))) (q (q (q (w 0x128c25389cb07b2 0x33451f44a78e76 0x1ff629c89ca8f6b 0x129c39d80830905) (w 0xfc404484809027 0x272c26687fc90a3 0x1ff44098a3e8ffb 0x1ff6253873b10a2)) (q (w 0x204e1f880890909 0x129c242808f1531 0x45451f44a78e76 0xf94253410f821e) (w 0x1f5c20b41158e76 0x204428244178f6e 0x1cec4e5843f09f6 0x2a341d18a98894f))) (q (q (w 0x28fc06684ff0d5a 0x12fc29e84a707e2 0x10fc218811507b2 0x45639d89cb0ffa) (w 0x10fc24380570a75 0xf642308c508ffb 0x17c41f883e5147e 0x28fa408ca810e76)) (q (w 0x1ea4243802b00b2 0x12fc2bf85f91022 0x2a044d584cd0996 0x2a6202cc9cb0e76) (w 0x121c35f8a3f0126 0x272c266873b0d7f 0x191c52a83028f53 0x1a5434d865b0622)))))) (q (q (q (q (q (w 0x98410682789023 0x19cc428c39303de 0x2f9c35383a30732 0x2a6458184610d42) (w 0x17402b816f02c6 0xf9451f83d90a7e 0x162c39d87a907e2 0x272c25f84cb099a)) (q (w 0x25418b897e82df 0x2a3420b83990e6e 0x12944ea8883021e 0x221454f8097090a) (w 0x162c02c84cb147a 0x271454481c10a6e 0xf94266843f147e 0x5bc21884bf07b2))) (q (q (w 0x45440689cb0e76 0x1ed427f40599532 0x14f425386ad07e2 0x272c39d8a310a72) (w 0x2a641d18115951a 0x43c08a405980b2 0x21fc1f78b010ffa 0x43e4e5873b00b2)) (q (w 0x304c1ec8c2701c5 0xfbc54084310b02 0x132c39d805910fe 0x14fa08ac9cb097e) (w 0x16443f81150e42 0x1afa08ac10f1396 0x1cec02c887f07de 0x5be4e5810f099a)))) (q (q (q (w 0x16041ec82df006d 0x5bc5408431087e 0x132c25f81150a06 0x21fc1f789cb021e) (w 0x140a02cc73b00b2 0x162087c4fb05be 0xa3c52240598aae 0x116c258411583de)) (q (w 0x105e06781e082df 0x194c253c2ed05a1 0x1b9424245378cb2 0x1afe4f184848d5b) (w 0x141427f840907ed 0x1c8626586588dcb 0x132c32982ed0cb1 0xbb4168865885db))) (q (q (w 0xe9c02c42ed8996 0x16a4112820a8e6f 0x1cdc461473b8b3e 0x306c27481328f53) (w 0x1ea62a987a88f6b 0x22262fc8c1d0be1 0x2302445c4150b4d 0x224a453c5550e6e)) (q (w 0xfbc2d448ab856e 0x24604880589177 0x229a0d2c1a500b1 0x59c18740918122) (w 0x16445387a90122 0x12fc0754091834a 0x1ebc28e8c1b0266 0xc4418b83191062))))) (q (q (q (q (w 0x3ac0df8a6081d7 0x78c0f682ed0f1e 0x3ae44788930f3a 0x1cdc075833b1181) (w 0x4e41d083a50aaa 0x1ea40d3816902b6 0x164048839b012a 0x10fc0b4853e812b)) (q (w 0x2544608111146e 0x15543d4873700b2 0x59c08681a6812b 0x1ea402c8091012a) (w 0x2561f7873a8123 0x3ae048819f00b1 0xf820adc5730c8d 0x192a0b4c3c10eaa))) (q (q (w 0x684048419f8fae 0xadc17f41a180b2 0x14fc26682a2834b 0x154c1ae88c30a7a) (w 0x3ae07587370342 0xc4418e869b1285 0x1fc435f8b008343 0x13cc4d842a387de)) (q (w 0x160c532430f89ca 0x102c281433b878e 0x3ac54b43a5882a 0xba454a40eb8e6e) (w 0x1640d180ea8d7f 0x275456940598122 0x1f5c326409187a6 0x68e1f48aa681d7)))) (q (q (q (w 0x1a521f4c5bf0b41 0x15cc496473796de 0x1ea62b986488eab 0x1fda418c5c90c65) (w 0xb9c1b185f30c1e 0x229e34c8ad913b6 0x199c32a83590d49 0x276c38a869686b3)) (q (w 0x194c06b88a706b2 0x1a8a1acc6670caa 0xb9c3fb860f070a 0x1c5634c8ad913b6) (w 0x2c6438a8a6306b1 0x199c32a865301ae 0x17cc22e85f886b3 0x229e24986288e2b))) (q (q (w 0x230e43a81b71031 0x23d4441813f10c9 0x231e2478472918b 0x1c32464c6b71635) (w 0x1e3a11cc2390d8e 0x224a465c00f0016 0x254e008800f0016 0x44005800f0ee1)) (q (w 0x3c0088a0092e7 0x15ec2d4497f8016 0x261e2bd85a09303 0x17ca4c8c9f90d41) (w 0x248a4cbc23d0c1e 0x20fa4cdc491093a 0x21524d0c9330a22 0x181c31a49a38a92))))))) (q (q (q (q (q (q (w 0x11c621184709397 0x1a8a4f1c4cf0dc9 0x15cc46e49f98cce 0x2d4231806e941f) (w 0xcc08b406f815a 0xa3c4b94a2989fe 0x58c29f4a378526 0x12c251fc443147b)) (q (w 0x123c2b64a5387ae 0x29a62d6862494c3 0x29b614e82a112e5 0x1b12539c0410261) (w 0x2f945434a7d8e32 0x16fc31a4a818c0e 0x2a3630987689513 0x14e429e805f02e1))) (q (q (w 0x2a5e1a2864c952b 0x2a6602c86bb162d 0x304a3fac5cb0fe9 0x2fec2b74a9f8c22) (w 0x2a9e02c873d13da 0x2a9c1dc827b0c69 0xdac1c3884b037e 0x1aec2838a9f0d4e)) (q (w 0x2aa65918648954f 0x21d2553c5cb154d 0x1c22553caa7072a 0xf6451d84071736) (w 0x18e42d0861110fe 0x21d402c86bb0c6a 0xce411388850b02 0x196c33386710446)))) (q (q (q (w 0x2a9c6208ad90d36 0x2a9e1c089730b96 0x21fc15b8a3b1551 0x88c19785a110e2) (w 0x172c620869b0b02 0x21cc33388850cb6 0x9a443a4223954e 0x1642e582230d76)) (q (w 0xbbc352422395b2 0x1a8a553c67304d3 0x2a9c34c4aa98c0e 0x88c4b98aa78ce6) (w 0x2ace54f86a08447 0x21ba561c2230d1e 0x2b1e31c8a37946e 0x71435d8a090add))) (q (q (w 0x141c353836b00b2 0x18bc40688750912 0x2b1c13d8a6d053e 0xedc18886968c5f) (w 0x70c2b7879b0e7e 0xce434b4a098d76 0x1a941b58a0910ea 0xf6441780590ce2)) (q (w 0x18bc31a86111876 0x2b1c20784890a0e 0x88e561822312e6 0x1a5a317c6730d41) (w 0x88c33986a505de 0x108c43d42239586 0x2b0e21185329413 0x14f2563c4ad07b1))))) (q (q (q (q (w 0x241fb4acf82ca 0x260a569c4d316c6 0x256256ec4150812 0x15644018ae98ec6) (w 0xc1c0e3887b083a 0x15ec44386b10c1a 0x2be62e385a095ef 0x7bc11e85d70069)) (q (w 0x149457b8444960f 0x11161f7887907b6 0x220c222853d10f5 0x92410085a10b86) (w 0x1116030857b12e6 0x34c222825d0d4d 0x11162f680d70592 0x18422283f50ee1))) (q (q (w 0x133c3b8436386c6 0x1841b1865907ea 0x110c3b843638af6 0xfac592444589a2) (w 0xd8e2bd83630e2a 0x71c59c857b12a9 0x287a1b1c3eb06c6 0x2d1c4b9860f13ba)) (q (w 0x199c1ac86550586 0xd8e1b182c38af6 0x90439d820312e5 0x16a41128007048e) (w 0x80e1b189830af6 0xb1c3b882070491 0x19bc329865501ae 0xd8c2bd85a903e6)))) (q (q (q (w 0x8f443742038406 0x16a4112820312e6 0x80e1b189830af6 0x2032120c7e90cc5) (w 0x188c13d84930162 0x15644c987cb0c4a 0x110402a887b10f2 0x81c3b8844514f2)) (q (w 0x1064337865310de 0x175c4b986b10822 0x181c30788871106 0x16a411285ab0586) (w 0x17ec2fc83631306 0xb0e2bd82030be6 0xb24163c60f12e5 0xd8c4c185a9044a))) (q (q (w 0xb0c2bd82030be6 0x195433782c68587 0x89410185f30586 0x15ec1b189830b52) (w 0xb0e02f81768407 0x221a163c43d0905 0xe4435543638d36 0x1aec18b8b8c8833)) (q (w 0x269c40144458386 0x10442eb44938ae6 0x21be288882e89a3 0x1f324c1c0d509fd) (w 0x129a205c4fb0816 0x13fc32980cf061a 0xc364598a630982 0x2fba101c2031109)))))) (q (q (q (q (q (w 0x1c3c3ae41ab8356 0x6e40e2880c894f 0x269e30686a68e1f 0x235a4eec3991171) (w 0x1a9a531c8e1091e 0x4fc4294a7988c2 0x2c2e072813695ef 0x1a9c35284611579)) (q (w 0x4044474abd881e 0x98c2bc40fd81fa 0x15e61cb89dc8203 0x230a3bac08f0ee9) (w 0x40c07e470f8e1e 0x40e33686a081fb 0x382461c55b16bd 0x443fb40e186fe))) (q (q (w 0x129625288308fef 0x2ff2418c55915fd 0x15744f849dd8a2e 0x271e2ad89c693e3) (w 0xcea010c40f0041 0x1adc530433b83b6 0x2bfe35d8b5a94c3 0x8e23fdc3c50ff5)) (q (w 0x1ac44d4423983ae 0x1dfe2ac877e9353 0x16ba403c585100d 0x146461445af8d6e) (w 0x231e2aa88c69627 0x1782530c55514c1 0xdc451945e18d62 0x1b0c36c807c962f)))) (q (q (q (w 0x2c660158bec8db3 0x14fa58dc5730b25 0x97c1254b1d887a 0x140a58fc5ed00c2) (w 0x199c34b4b2387ee 0x2cbe0dd8856964b 0x175e2d080370bad 0xc9e37a8727064d)) (q (w 0x17cc2f880610491 0x107e20f85ba8e4f 0x16ee04b80930ee1 0x2c00780110f5d) (w 0x2ce621185349663 0x13fa59dc4230bd1 0x184c3534b4789ce 0x3c00881e296a3))) (q (q (w 0x440ee4b538016 0x1cc637c873083bb 0xfca5abc5ad0d0d 0x132c32943f3812e) (w 0x2d76265803296b7 0x4ee09e813b0d91 0x14fa09ec0f10d91 0xd9c3a64b5f82ca)) (q (w 0x2d9e3eb864896cb 0x1f225b4c2b70601 0x2dae008800f0016 0x2dbe008800b03bd) (w 0x44007800b113d 0x1a5c34f863496e3 0x1a6c55e86388d3f 0x2de614f85cb16e7))))) (q (q (q (q (w 0xf645bfc6110d4d 0x2dcc2e481069707 0x1a8c3168696820f 0x2dce09f885c8c5b) (w 0x41a5c2c199138e 0x16fc01a462d8c5a 0xe64108862c806b 0x2e4a083c10716f2)) (q (w 0xe241c582118732 0x172c34f462d820e 0x41e316829f020e 0x842316c14d16e5) (w 0x41c19c83350c26 0xce419a82108d3f 0x1a445a04211820e 0xe2c14d81070c6a))) (q (q (w 0x150a083c69f0422 0x14c03642118d66 0x2672036c18f0312 0x534425429b8d66) (w 0x3c00943358286 0x44005878a8673 0x44465469f801e 0x2dce265853c9197)) (q (w 0x2546203840f12a1 0xeda2aec55d116d 0x77a45bc3170362 0x45a5bcc0ff0212) (w 0x3400383370652 0x2e263398a2a970f 0xa9a5c7c227054d 0x8a605980af0452)))) (q (q (q (w 0x2dc2153c3191719 0x2bfa5c6c337067a 0x1644c94325864a 0x17e25cac73515ff) (w 0x14345904b998886 0x2d261038b489643 0x25f25cdc01f03fd 0x23c163497d8cb6)) (q (w 0x2260448a509747 0x2e96362870103fd 0x1792301c4590c05 0x10f42e64bab9542) (w 0x142428681689767 0x2ef621f82de9773 0x1af2595c43d1655 0x16fc34b4bc38292))) (q (q (w 0x2be61008af88d2f 0x2eb210bc2170d5d 0x17da5e4c5570372 0x2f363048bcb8866) (w 0x2f4630484370bed 0x1642453c285114d 0x3dc35e446b88d6 0x2f6e119827897ab)) (q (w 0x1a925efc5c31395 0x19bc3524be38cce 0x2fb624a8b6497cb 0x2eb25f7c07117b5) (w 0xdac5f9c0590d76 0x16435d8a3297f7 0x30062a482c097fb 0x1b12602c4db0cc9)))))))) (q (q (q (q (q (q (q (w 0x172c34e4c0b8e02 0x1643ff4c0d867a 0x30661a9872b182f 0x2e4260dc13f06a5) (w 0x1643574b918cb6 0x307632d8a868d5f 0x2d5a610cb95076d 0x15242a14c2b8d62)) (q (w 0x165c1fe85bc9863 0x5145e143fd8b26 0x2f522dec6c50b2f 0x1d4c25d4bc381ea) (w 0x30ce338856697ab 0x30163248c050c99 0x1b2c37e87e90aea 0x15ec1ac4c398d8a))) (q (q (w 0x15d432f8648988b 0x1a92624c79f03ce 0x181c31b4c4b8cda 0x1b2c26f8240989f) (w 0x17e402e853e8483 0x1bec3bb851298a3 0x96c13185f68a27 0x18e430a8c088eef)) (q (w 0x12ac56346158c6e 0x1a8a30ac615158f 0x1772604c2f305de 0x12b45564c53981e) (w 0x28ce02c8a3298ab 0x1a1c34584df0cc5 0x198e5d7860489bf 0x214a229c4530c09)))) (q (q (q (w 0x1b8c0aa4baf8632 0x172c47041558d86 0xa041dd46c384e2 0xde262bc3150dc7) (w 0x1cc616c83798e62 0x55262cc3130d89 0x1a6a62ec07900f6 0x2a222e7c3d90b9e)) (q (w 0x209a62fc26704c2 0x266e4cd881d091e 0x169a56fc14115bd 0xccc41a4c618b8e) (w 0x2afc41c43338e36 0x3c5b7471b8e36 0x19cc19b8698957f 0x2f2e3068bca96df))) (q (q (w 0x2db256fc54915bd 0x110c2fb4b6d8b56 0x319e35e87c098c7 0x1d32634c9290f0d) (w 0x2eb2635c54d0a96 0x2eb644388710632 0x1e5a636c5bf0d35 0x113c29947979422)) (q (w 0x151c3ff85431446 0x31be034818a8fff 0xce600580110671 0x61a638c14d11a1) (w 0xe446374c7380d6 0x119c06382c298df 0x3941c781888587 0x58c0af889e98eb))))) (q (q (q (q (w 0x31de2e18638913f 0xde2196c32d0b6d 0x1b7c07d45b785c6 0xf041e1855c81f7) (w 0x31e603280ae8dbf 0x26d2161c2c30315 0x7144054c7b856e 0xcac2984c7d837e)) (q (w 0x181c353432b8a66 0x2ebe5d7886898ff 0x320646b8319124d 0x320e13883191661) (w 0x32161c8838f12a5 0x3c00580110f31 0x32260df885a990f 0x2c5e35d81bf162d))) (q (q (w 0x322e0a781510d8d 0x213e1ed884f1191 0x15022e7c3090b9d 0x6bc42b4541896a) (w 0x323e2a48856991b 0x20c2648c6110e59 0x10a429a48318a92 0x96c55f4c938296)) (q (w 0x20c442a425b8456 0xe2c5a8483191e6 0x325e296864c992b 0x23c447a8b5711f1) (w 0x6bc0db880a9933 0x202c3d8880c9017 0x202e0d787d08f63 0x326e0dc81b31071)))) (q (q (q (w 0x32760dc81c3105d 0x23e264fc38f12fd 0x20ba650c8370a22 0x20220e0c1b70382) (w 0x7060e0880d0366 0x2872444c43d1111 0x138415e4ca38fee 0x32963038726857b)) (q (w 0x18da653c48f1339 0x262c5018ca988ba 0x32ae07185029317 0x32aa656c3d70a45) (w 0x11044d74cab87de 0x2df45de8a02935f 0x38c4d684d116f6 0x38e2eb83ef174e))) (q (q (w 0x772268c3ef0a05 0x296a0eec00f0016 0x13d432945d79326 0x2fe24d6c667142e) (w 0x10242914a5b8716 0x175a291c4ff0a0a 0x268c4764bbd8b5a 0x32be20d83d897f3)) (q (w 0x2d1e5498b470cf1 0x1fb424a84990579 0x264c14d8ae51352 0x123c41e42bd8b5a) (w 0x32ce0a088ec9963 0x16ea65ac1df0bf1 0xe1c64245bb8132 0x11c62ac8470990b)))))) (q (q (q (q (q (w 0x3002453c6b9114d 0x155c4054c018aa6 0x156e2ad8c928aaf 0x29a22aac5551641) (w 0x161420f480b8d62 0x180e2c38602883f 0x198a534c90f18d1 0x1adc0a946638b0e)) (q (w 0x2c8635d8bc882a7 0x2b7a15ac1d90569 0x1acc2aa45538aa6 0x1ace2ac8ac28aab) (w 0x1852153c6b5054d 0x6bc2a94615853a 0x2b0e1c88b508aa7 0x294a195c5590655))) (q (q (w 0x50c495455987aa 0x140624a5390c2 0x164c0118168818b 0x2f261ed8bb495bf) (w 0x9b62fb826d0905 0x22ec655822501c5 0x152449940e3974e 0xcd4316887a98d3)) (q (w 0x32ae0db8ab49927 0x32de64d8c9d10e9 0x281e1f28a0707b1 0x42385c0830e15) (w 0x31bc0c48cb9871e 0x13fa65dc0dd007e 0x323443a4cbd8a0e 0x2e661238b98991b)))) (q (q (q (w 0x2647cc8f11fd 0x6e44254cbf8746 0x32366468cc1837e 0x330e47e81b910f1) (w 0x331648181b910fd 0x241447f8b3911f9 0x28040dc87709673 0x332602080ae998f)) (q (w 0x126426b82d716c9 0xedc57287ff136a 0x2c5c0a18c311802 0x264c39a83710a92) (w 0x1b2a4dac8050f02 0xe8c4674b6586de 0xf542728b229863 0x76c3264b2389a6))) (q (q (w 0x18461e4ccb83b2 0x2c8e59186e4987b 0xf62371c3230dc5 0x9745a84ccd915e) (w 0x33466528ccf94fe 0x334e0f181df14fd 0x11fc1e9845d0ba9 0x182c08a4cd595f6)) (q (w 0x264c39a8a84822b 0x29fc12e8ca49327 0x32962b3847e950b 0x1b266bc3a70001) (w 0xbbc1c94cd983a6 0x34c06a86588727 0x33760dc897e99b7 0x206266fc4e507b1))))) (q (q (q (q (w 0x6f663e8857037a 0x196263ec05b0909 0x14e2166c2cd099e 0x78c45d4ce18872) (w 0x2cde1f78b37021e 0x82a670cce115e1 0x106c521826f004e 0x9e2e086390b4e)) (q (w 0x1a6456c833f0ca9 0x205445388e08417 0x1c6c469433f91ae 0xbc01585028e37) (w 0x1640a68530805f 0x229e0dc89048a63 0x2072671c1b911fd 0x21ea672c8fd038a))) (q (q (w 0x229c4404ce399c6 0x21ec0d6885c914f 0x22dc079896699cf 0x1dec35948b780b2) (w 0x33a61cc800092cf 0x24ba61fc5cb187d 0x2712675c91b091e 0x16466b4ced87da)) (q (w 0x14dc067865899af 0x1c8c0cb4cef89fe 0x3fc098472380b2 0x123c4414cf181ba) (w 0xc843624cf390f2 0x33de0408cc699eb 0x33e635b86bb120d 0x23f2674c05919d1)))) (q (q (q (w 0x26fc4834c899912 0x33ee19983ba937f 0x66267ec1090b69 0x254a4b3c05912ce) (w 0x2d6214ec29d0542 0x8046304b59896a 0xfd410385a898c3 0x16a61cf88c0840f)) (q (w 0x267fc39f1171 0x221a680c059073e 0x6e44384d038372 0x2b9e02c8ae69a0b) (w 0x328a504ca091101 0x172c3194ca396a6 0x32fe02c8cbe9a0f 0x9ec03881f704f1))) (q (q (w 0xbac1dd819b0606 0x342602c873f1376 0x66a0cbc059032d 0x1642b7419b80b2) (w 0x15ae02c856a8adf 0x6720ccc0590331 0x1644e1419d80b2 0x14ce02c85329387)) (q (w 0x15b2297c0590a5d 0x16429a456d80b2 0x273e02c89ce8a6b 0x11d2239c05908e5) (w 0x16423b447580b2 0x291e02c8a4688ef 0x2bca4bbc05912ed 0x1645724af380b2))))))) (q (q (q (w 0x2ad602c8ab495cb 0x1fba3e8c0590fa1 0x16439247ef80b2 0x266602c89988e4b) (w 0x2012400c0591001 0x164401480580b2 0x2fd602c8bf49007 0x2e82582c0591609)) (q (w 0x1645024ba180b2 0x602c8000940b 0xb024cec0591339 0x16424942c180b2) (w 0x1c2602c87088927 0x150a222c0590889 0x1644d4454380b2 0x6ae02c81aa9353))) (q (q (w 0x54a5c2c0591709 0x164153415380b2 0xa6e02c829a854f 0x2eb2108c0590421) (w 0x1643ff4bad80b2 0x85e02c82168fff 0x44a58bc059162d 0x16463d411380b2)) (w 0x18f7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,1085487371528036553),(19,72846304000435343800713398),(20,14352080331592878678034),(22,100067437764751),(23,14496686215),(25,14497235079),(26,75264524642109965081100456),(27,127008761258150),(30,136903694680245),(44,95),(54,61662153550824910076674192),(55,435806883542358030672054009992),(68,1040445877024596103),(72,1053962173465305238),(74,8523413689381267292294),(79,8634062634125302005960),(80,16711647413),(97,127558852616358),(98,1338782651207984607975840436797446),(99,846764701413171340),(111,64383048328715367900954771),(112,842272646859301011),(113,9150675063626660593871),(117,1878064273109434418),(125,14462490561363849658374),(126,716156463526002742),(128,130307833077937),(129,16309387477),(131,16712081601),(135,118760544723082),(137,16926990841650492131713038),(138,9150670557278186627245),(149,316949224232488240312916312096),(157,123615100178952994481725446),(158,1012654900665982928595003260938),(169,4169432583401338306577),(170,1825580289944514897476308764278790),(171,6715331001493094449206),(173,13651113095330943262802),(180,30226244894692669781499910),(181,132502963200081),(183,941365585442832528),(185,981886983952629915),(186,8634112159971199967296),(198,127007485812883),(201,133605830860978),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,1288046537603203086),(207,1878064824006098994),(208,70126184012755996957401113),(209,1085481323139809415),(210,11437499272096421175334),(213,10551785325185745502233),(222,105563586428961),(224,86871620321313),(227,1094504467595583690),(238,98967590600871),(239,94018043199622),(240,98416089710726),(241,124804368777350),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(250,133606502006965),(254,1324087979945549830),(255,1324114368224616454),(257,1058472916629209118),(259,127008761045127),(261,616567893005251421378190950552),(262,1035927981128999046),(263,1035927981531652230),(264,66526628151328),(267,576493741612023834),(273,1121528809910419486),(276,4868293345967603203088656224075916),(284,19949416044135956002979846),(285,1342130966025822218),(288,289712427268387664956875931682),(292,837765199746654346),(293,1053944578930204810),(301,128105185681579),(306,61661120465599488792330378),(308,16376078517),(310,71335294263840300300902575),(312,819754099772031030),(324,277328793864097631546246447120),(333,66526359715872),(334,8892168412026620747834),(337,127007485771918),(339,544971292731113504),(346,2028404386284037923462673126735878),(350,21270102386405180730532717362934202400),(351,1121528812930728141),(352,12765561280206010277917),(353,39216647955993635042601702099306913932),(355,1058466322915647630),(357,74962367014719950362837190),(358,133605830877331),(360,837769598330101906),(361,1089971177462849682),(367,116009685147786),(370,126034796609696959604080660),(373,3547447),(374,8966135553747634798738),(387,129207784661197),(388,1121528264047395029),(389,6973711533054328791094),(390,133605831123130),(391,119311173279886),(402,1441218405574606873),(403,2028399433919380983149711151349784),(405,57491443542417847953778846112267059206),(406,65288746528717261354746001),(408,1121528813870244045),(409,1116992773347090489),(410,711654509138894875),(412,810742502202146832),(413,29922832695026112912244742),(415,911196412064095052748571549750),(417,1116998273120780440),(418,3449203),(428,1121529913650462902),(430,113809520967815),(431,123615100291544634567647238),(432,1639371844329545772),(433,8560262128886417915934),(435,123616834470152191827386402),(443,136355684163789),(444,247606446115881701997610811420),(446,132504909906065),(448,16711639221),(457,7084401006901038776476),(466,15638012054),(473,1751932143837470730),(486,1085497817022742734),(487,100067302621214),(488,14794739153262386675778),(496,1468216364308684806),(497,1468229558448218118),(499,8523382166934332694682),(500,1121528813870399654),(505,1040445326933483655),(510,891425031574052344718489354278),(517,1049465171511754958),(523,98416425255046),(524,134156257697949),(527,297137347494716228791800496162),(530,1044962120431968431),(533,12175256455500821782538),(534,12175328513094859710474),(535,12175328519691929477130),(546,35737819283481),(553,1639371844329496620),(565,108202698242201285848326219),(568,12322906976431257542726),(569,1504246261309063182),(570,1504246261309030414),(571,1504245711217672206),(574,8080619774016320880783),(585,4722884455657577693222),(594,1121528814205788361),(595,2711851),(601,1058460275534569670),(605,1522266157712302098),(606,1522279351851835410),(610,16376496189),(612,12215115830),(616,127008090218646),(623,931043344366741608341088698420),(631,136904701657289),(649,297135835857880420980431011864),(655,1094503917571219669),(657,1117009269914534038),(663,1558296054712647754),(664,12765561280206010277919),(665,1558296054712582170),(666,1558295504352788506),(667,8966135548799832473746),(672,120410080493651),(673,70374918848544),(680,827018908498869183998549639238),(681,4722776358816328163350),(682,1585333594590093344),(683,1288061931101593622),(684,117112015798416),(685,12765628834200420605963),(686,23879015370781403396653070),(688,932356186829086859),(691,132505379938511),(692,8670947107925029421110),(693,1585337443753328672),(694,1585337443753263136),(695,1585337443484827680),(698,194620672491619),(699,194621209395299),(700,1581110),(702,15705358563),(703,16242229475),(704,16242262243),(714,132505044336841),(715,117570471193471488694116358),(724,13825957966),(727,1657386792527913033),(730,127008089751687),(731,289708194589033360018655952924),(732,7627077366491404415415201427030088),(733,932341339932188702),(734,16616688732437931716369072554770653190),(742,14698496147),(743,75264487744112721952964777),(746,9150670557827942711496),(747,4722911475605470642232),(750,136905037021384),(752,500915750973232424705161973518060919259202),(762,1085496717511106767),(768,114363101438023),(769,32947139713123221101887532),(770,1639371844329504812),(778,1121528812594897041),(780,16376045725),(782,106115086336030),(783,936862535235526815),(790,981870484633411611),(791,16712040629),(797,1121523315305160857),(799,1450157),(817,33853944681719847509622818),(818,1675405039931916340),(820,9187573055923462799573),(827,1121523315976560841),(843,1121530463808970936),(847,1035926881885814886),(854,70730204160228680669446282),(855,3539072),(857,12765628834750780792858),(862,14351864145614343323654),(863,1482931),(864,14499438098204019736582),(865,75264229273503114548084790),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3449143),(871,316946806048744554688024018976),(872,120410617389203),(873,3547451),(874,936862532081139847),(876,193138594659002634868287946758),(877,851282596369686674),(878,3186967),(879,2914887322415409610766),(880,3514649),(881,96718788480624495413166097),(882,1035943376841785478),(883,3547421),(884,3383583),(887,2744607),(888,132506923450569),(889,1049465169229701254),(890,14499591230488700059682),(891,262473513392650549699564290058),(892,14794739135668052885538),(893,14499591248083033849922),(894,3187043),(895,120406859243667),(896,3186983),(899,7637771781922016583734),(900,576524531696156754),(901,1058460275534078091),(903,105563720646689),(904,118761216139399),(906,129207784546474),(907,13355924648406880313355),(908,3187015),(909,9150449851754151936057),(911,707150362641645626),(912,133605831172274),(913,16926990787607296603275286),(914,576491542320398358),(915,8707921672960638042284),(916,3383611),(917,3416379),(918,1121528814205984976),(920,247606446115877198397983440924),(921,80273610948675),(923,108208048433055081740124230),(925,8523413684433464967302),(927,3547457),(928,3219787),(929,2028448957264014187361744988487686),(930,3252597),(931,14647165200672710262850),(932,3285353),(933,14942313105852063088706),(934,15052993570294320398402),(935,851282595832750218),(937,3318099),(938,8634058074443668545626),(939,3187019),(940,3318109),(941,986407628963373210),(943,3383631),(945,3481935),(946,3514703),(948,1085497266528559277),(950,3187027),(952,711649014735487006),(954,113809252556943),(955,129206173704365),(956,3383643),(957,2842911),(958,13208413748962376736809),(959,32342381650910976496230442),(960,3514715),(963,247616118703174372530829410332),(965,1035908187906162790),(967,1089951383434608754),(970,133605360902291),(971,15827716260403152658446),(972,1080944184179867760),(974,702641815480746012),(977,1058459725644046478),(979,3449191),(980,13651113095330943262770),(983,1116972981198831736),(984,86871888756769),(986,65289853400915678741078166),(987,3416427),(989,38688873214930670927953942),(996,1053922586415644778),(998,1035946675645563080),(999,1998909),(1000,10551803340134145040406),(1001,130306356682952),(1002,3383667),(1003,3416435),(1004,35063092006408789468790858),(1009,120410215104712),(1013,132506923507916),(1015,36574175471417936736157721),(1016,127007486197902),(1018,1121528812326559913),(1019,98968060395688),(1020,96718788228419618752167965),(1021,34458075586179676921987090),(1022,986403781008212107),(1023,576510785250131994),(1024,3440768),(1025,3473536),(1026,3506304),(1027,2454431560583041301546289728946210),(1029,13577348635934797389872),(1032,5050894460773731803735194545209366),(1033,114363102011527),(1048,856725236208822013031818412063),(1063,111229698818183583326920775),(1064,313091682872998208164800610350533086134406),(1075,8929061886975671803965),(1078,109411771653769707727052827),(1079,711652312129151006),(1092,71032730817082911062605962),(1093,1040450824424702118),(1095,819735405792378934),(1097,837749804301860922),(1099,136904768413877),(1101,132506923376816),(1103,8080601732130087682126),(1105,981864992377716826),(1107,1053947876525031457),(1109,56220437682920203387068467),(1111,9150670554527931408584),(1113,133605831123122),(1115,316932297315483092517182980121),(1117,127008761307302),(1121,12765561280205473407007),(1122,8855274911783164182555),(1123,1504264403250921486),(1124,1657386792527921231),(1125,1089970077414260850),(1192,133605361328329),(1193,837768498281513018),(1194,16309305557),(1195,1504246261309063238),(1196,1504264403250921542),(1197,196819561537603),(1198,196819561537571),(1199,119311240405195),(1200,113813011112078),(1201,3383655),(1202,2629919),(1203,264946977058585738679398121486),(1204,9187577558973267247304),(1205,1117024659184681049),(1206,10551947470165694996502),(1207,708176663915671796788658446358),(1208,6420237140058287759494),(1209,810742502202261534),(1210,932357836364963985),(1211,316932297167877614730114940942),(1212,3449209),(1213,3088705),(1214,11843913147607103111224),(1215,864790096045736000),(1216,1094503917571063974),(1217,118757658902675),(1218,14564294809),(1219,1094503917638443174),(1220,1585315452715278367),(1221,72846414748459278496555184),(1222,8486484160886587252763),(1223,7785453852792479875210),(1224,1999021),(1225,38690090763120719149072416),(1226,3088695),(1227,129207784300717),(1228,576527280542253112),(1229,131955220938833),(1230,70374650413088),(1231,9187577559523492823249),(1232,1117012564556595289),(1233,837755298839748666),(1234,3481959),(1235,15772262588),(1236,544999334170386520),(1237,129207314825423),(1238,1121529913046139031),(1239,1058459725174284427),(1240,977397681265098894),(1241,1914089222441615402),(1242,174243349237434675828002918383154987532317),(1243,116562259992721),(1244,954876934080757899),(1245,3547423),(1246,1080983767806247005),(1247,8855301932278463569979),(1248,6490910862178492698276088439570464),(1249,1585329197147168785),(1250,112163474841735),(1251,10551947470165694996494),(1252,10551947473466041819150),(1253,132506923630768),(1254,911162559004888571988586995760),(1255,124523824041323385426673696),(1256,1094477525801844870),(1257,11437526296992653131814),(1258,14027399318),(1259,72846340956976084891861126),(1260,1288059732078305294),(1261,837771247731761298),(1262,133604958249113),(1263,2629947),(1264,132506923630800),(1265,8966153560996902494342),(1266,136904768422041),(1267,136905506832562),(1268,132506923581642),(1269,1581086),(1270,3514721),(1271,2892097),(1272,10551893412126692425745),(1273,105563720523806),(1274,105563317870616),(1275,105563586306076),(1276,136905507045564),(1277,869282699550032012),(1278,105565599572026),(1279,119859653386330),(1280,864771402066083904),(1281,127007553347786),(1282,1504253408134668358),(1283,986404880519848090),(1284,8634058098081557733406),(1285,3383607),(1286,2547999),(1287,8486321992267675230262),(1288,3514655),(1289,136905573728409),(1290,14315123807345938333762),(1291,136905506881720),(1292,1933373),(1293,15839469781),(1294,136905506963634),(1295,1094504467595583658),(1296,38688873214956512337248288),(1297,3416411),(1298,114363102470286),(1299,136905507012824),(1300,7969939295830436675730),(1301,16644571265),(1302,1085494517078286505),(1303,62871780463815627174445190),(1304,120410617798795),(1305,576496490458251296),(1306,13208413754460270542886),(1307,1085466478122352670),(1308,8633787858466026315806),(1309,8929278060856559296542),(1310,120410080518283),(1311,129207314391179),(1312,14295441555),(1313,132505111175335),(1314,9150670557827942449320),(1315,576478346570022926),(1316,132505715417264),(1317,3481969),(1318,15772237997),(1319,131955691233424),(1320,1040445877024571527),(1321,8486484144393913065499),(1322,3039543),(1323,113813010628743),(1324,65289669010057027776749704),(1325,134156190752941),(1326,1630361895557636173),(1327,113812742193233),(1328,1585329197416046624),(1329,1080977172481056822),(1330,2028404384168011861222355525255174),(1331,113643749955256794804297784),(1332,65889888668765151050661916),(1333,9150639008432972570679),(1334,8892141388778314014750),(1335,1099010816068944045),(1336,129207784136843),(1337,65289410570967669760229521),(1338,1058466322848465038),(1339,8892393606303452627088),(1340,14027432124),(1341,96718788480624496352821280),(1342,12064621012759039246370),(1343,132506923581610),(1344,16175161525),(1345,1933429),(1346,8892389113697934983342),(1347,16376537323),(1348,1121528814205984944),(1349,7084261359569871495198),(1350,132505111339181),(1351,13651108582383788974135),(1352,111830102944390724457275474),(1353,1117027414004408500),(1354,8080619762471717273746),(1355,1896078671618916402),(1356,50583440990233),(1357,1540213),(1358,120410617634963),(1359,136905372836057),(1360,3481963),(1361,1933493),(1362,11585073225236054728730),(1363,16711876789),(1364,134156593750204),(1365,1540205),(1366,1085497268072218825),(1367,132505110683753),(1368,132506722107441),(1369,136905574195417),(1370,1585329197147226129),(1371,16711852220),(1372,1089990971155439762),(1373,1080959577744744497),(1374,14564335804),(1375,98967590625448),(1376,118761148981398),(1377,16174653597),(1378,842261101785858188),(1379,132505379938449),(1380,116562125750471),(1381,133605361385622),(1382,115462613680263),(1383,120410617634973),(1384,8855301946026721869968),(1385,599232500292505204447992463560),(1386,129207314784410),(1387,1058466322915647686),(1388,136905573990569),(1389,14094508182),(1390,1094503917571219657),(1391,59485062437019639940388342522091995207),(1392,16309248202),(1393,720663361889706126),(1394,70374918914080),(1395,576511335945879578),(1396,1914091969341636678),(1397,2028466290842674116885172300431366),(1398,127007620407462),(1399,1099011915513651410),(1400,1053962723422486732),(1401,16926990841650492131688462),(1402,7505387856700126030729720984199195),(1403,6715317436811363737627),(1404,1121523315976298665),(1405,8634058125577939419334),(1406,1121528813870252208),(1407,3383424),(1408,127007687565462),(1409,114363102093451),(1410,576493191252230170),(1411,5030631863957386563715866889134251),(1412,6936696433977169420427),(1413,65288783476248604570755208),(1414,129207784562893),(1415,113812742193227),(1416,118760544854169),(1417,1121529362753642697),(1418,15200693613226860347424),(1419,35738087718941),(1420,14094033031),(1421,13208386729564038815782),(1422,129207314800794),(1423,130305752514731),(1424,35738154893343),(1425,73148498570856949995421830),(1426,136905507012792),(1427,13577380161132188786736),(1428,38689094625413994817773590),(1429,1058466322915647623),(1430,112443752355270242096283730),(1431,864776894657339417),(1432,1116991675178483832),(1433,94904698711896048877920306),(1434,932356186828890247),(1435,1040450275071049862),(1436,7018293144695921616952871096942618),(1437,13355924648408021327914),(1438,16376144029),(1439,289712427268365160154757873716),(1440,134156593365165),(1441,13208413754460270772294),(1442,1121523315976634537),(1443,1117027414004105366),(1444,1040455772629491847),(1445,1121530463808970968),(1446,136905506963666),(1447,16712098028),(1448,16174776493),(1449,124806650757288),(1450,129207314825421),(1451,113643749955257346237980728),(1452,118757322809415),(1453,134156727894235),(1454,133605361385607),(1455,120410080764061),(1456,9150539939143084458167),(1457,1089990971088339142),(1458,1012665177679282912195445588002),(1459,1878064824006230066),(1460,11437499272096421175318),(1461,1053941280395296874),(1462,132502963167313),(1463,136903694655641),(1464,927840490828922958),(1465,16309248154),(1466,9002984002601855721625),(1467,8707921672962785788108),(1468,94018513068170),(1469,127008090243279),(1470,1089998118048170185),(1471,16174915772),(1472,14496194583),(1473,132505379864764),(1474,86446239585456102966550542),(1475,9187311814154826997899),(1476,134703060787329),(1477,123616539322239865447612450),(1478,9187406391946964574286),(1479,8855301948225745174700),(1480,1666466566462398514),(1481,98967724851368),(1482,2629760),(1483,1878060425422848074),(1484,1058470171944280203),(1485,1324114368224616471),(1486,14698102859),(1487,14697521179),(1488,576478346570055702),(1489,8670956117324985655441),(1490,252569993078367505851036745734),(1491,127558852821199),(1492,16376537293),(1493,1914089222441812010),(1494,614073271440088705760091176990),(1495,9150404801458388541468),(1496,14295916732),(1497,129207314800787),(1498,14497136663),(1499,1666466560019808338),(1500,36573695793020527335497734),(1501,8892389113699881304268),(1502,38690090848697360352739384),(1503,2271889873848535090615370251567138),(1504,1085496717980852429),(1505,117570471175457090184601610),(1506,136904701452438),(1507,15772000413),(1508,14496096279),(1509,129206509478058),(1510,1085496716705767594),(1511,132506923475155),(1512,1085496717511073962),(1513,1058466323519676623),(1514,1824007332746125330),(1515,134156526633164),(1516,1121528264315805900),(1517,792729752825872427),(1518,14698496027),(1519,1085496718316142761),(1520,9187564043226314375342),(1521,16712097980),(1522,16308994229),(1523,136355684122836),(1524,3039579),(1525,64080005226082965445083276),(1526,18777373889420711876228171802628988962),(1527,792729752825061391),(1528,130306826453197),(1529,35738154893344),(1530,100957333674368742474727496),(1531,136905506906329),(1532,981886983817895994),(1533,103908211359776),(1534,35738154827808),(1535,901329760518984575619112189995),(1536,1558295504352665629),(1537,111838108835827811588194388),(1538,112443752355270242096021554),(1539,127008090169494),(1540,15839207605),(1541,10884029392041627942946),(1542,9187577559522083152025),(1543,1085496717980950733),(1544,1085494518957547718),(1545,16711885004),(1546,136355684122841),(1547,3408000),(1548,576493741612089370),(1549,11584825526706189361181),(1550,16175161461),(1551,132506990485680),(1552,576496490458316832),(1553,1666456664415027250),(1554,13651113095329265180691),(1555,132506655146185),(1556,1089990971088298185),(1557,13872496542763753201720),(1558,132506990485703),(1559,4206317070399232958482),(1560,16644497528),(1561,1121531013564604623),(1562,132507057684680),(1563,62871706699349633019265160),(1564,503637843795665278203456558679590902759458),(1565,136903761952921),(1566,114363102224523),(1567,1121528812863414441),(1568,1121528814138753193),(1569,9187559539076260004040),(1570,1121529913650503862),(1571,134704336044232),(1572,549957784193497929607120731413282958934050),(1573,16309199036),(1574,1121528264315732168),(1575,132506923434160),(1576,1058470171944501387),(1577,75264524664632913973436616),(1578,1085497268072161425),(1579,96718788228417418722279441),(1580,960671696029278924051612762146),(1581,132506923630673),(1582,14955417426364607916704153666395979791),(1583,1121528813870096557),(1584,1121523314097250473),(1585,1062978719373934731),(1586,819750800968704143),(1587,13466420430076284846086),(1588,1117012562409136157),(1589,15052993575241854238749),(1590,1121528813870317752),(1591,779210707002671249),(1592,6863008500583537827867),(1593,7563885732483294199953),(1594,815239504021635225),(1595,1085494517749383337),(1596,62870046285209169762017416),(1597,4722884429816101527578),(1598,936862535571259531),(1599,16175161532),(1600,9150512902143969075257),(1601,74960116241692341310070841),(1602,103915124400186),(1603,1080962878159519856),(1604,927847086824210465),(1605,122407096840672632358789126),(1606,105563720744993),(1607,981890282352779328),(1608,1121528813870252237),(1609,981871590654828571),(1610,16174817453),(1611,111829881506892948152139803),(1612,7626800101776549144912080545464376),(1613,105563317084191),(1614,86871619674145),(1615,7084400999203316408384),(1616,1116994972370542650),(1617,1121529909959033000),(1618,1085484072322023622),(1619,4722875441310490812448),(1620,1085481873164558512),(1621,12987016786332369543185),(1622,1117012018358452376),(1623,70125667485965818562920584),(1624,927825093705998360),(1625,8043618117555973234715),(1626,8670987639219748421766),(1627,105563720712225),(1628,851274898848587923),(1629,48362825755862776908226697),(1630,14094090329),(1631,183),(1632,86871888109601),(1633,927847086958428193),(1634,1035933478015516705),(1635,7084261373319203307553),(1636,62871558931738411075223692),(1637,203417369329699),(1638,9150670554528199868616),(1639,132506923581613),(1640,1085496717980680366),(1641,1085496712611577990),(1642,614091105900292572028834799814),(1643,159),(1644,4138086984945886266014790812074128),(1645,133605830647955),(1646,7084360466806669058079),(1647,119311173255368),(1648,1053962723422486667),(1649,981890282486972449),(1650,927847086018904097),(1651,8043492070646436339745),(1652,193),(1653,1080983771161509969),(1654,112163676168327),(1655,8966135552099978002614),(1656,7969714102104837218440),(1657,1080977170870444062),(1658,960678044181140015910979174434),(1659,475421871420022898149662179361),(1660,16107700353),(1661,792356585258758943291015036960),(1662,127008089776263),(1663,12550848566),(1664,187),(1665,1116979577060073505),(1666,819741997962543137),(1667,1121528814205796521),(1668,71948015114477512044828670906033496086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef215ec0590579 0x1642eb4bbd80b2 0x2ce602c8b388baf 0x4aa653c059194d) (w 0x164594412b80b2 0x32ae02c8caa9653 0x264a4dac0591369 0x1e5c402405980b2)) (q (w 0x264e35d89088f2f 0x1dde30587770c6d 0x280a685c0770335 0x43c45d4d0d8862) (w 0x10c421e8c130b02 0x9e40004d0f87de 0x343e21f8d0e9a23 0x11d2689c02f166d))) (q (q (w 0x1940c34bc99792 0x345e5c085349a2b 0x1d3268cc6711695 0x2a22285c50b0a1e) (w 0x20c242450f8c22 0x347621f878e9a37 0x311a68fc3a311c5 0x311e34d86990b92)) (q (w 0x348624585470ad9 0x174a0a9c5ab02a5 0x4fc0cc45d3874a 0x349607786c89a47) (w 0x15ba693c2991051 0x1d0a694c6e90f22 0x2c02271c4e30176 0x172431c4d2b899a)))) (q (q (q (w 0x1cb41318afc9a5b 0x107e10f841e9a5f 0x3bc08e80bb032d 0x22141d388cc8177) (w 0x2422699c1b91a63 0x34cc69ac8cd0732 0x29e053818e9a67 0x67469bc9bb0d5d)) (q (w 0x34ee0a689309a73 0x31e269ec4610bed 0x4b405b4c798106 0x61a69fc06b030e) (w 0x3a26a0c06502b2 0x148617b86790a42 0x2b5a6a1c60d08cd 0x121a6a2c40f0812))) (q (q (w 0x2fa429a46ad8d5a 0x11745f34be98c9a 0x352611188869a8f 0x18123bdc77b0a69) (w 0x26ec0cc4c6798ce 0x1aec4bf47678ece 0x353614780009a97 0x1a642e58b891a96)) (q (w 0x2e246a54d4f8d36 0x12942e486130d2a 0x18446048d4a894b 0x353c11384a507b2) (w 0x18cc3488a6f1456 0x89c25283d90c22 0x12965158d4f0ace 0x18e431b85c91869))))) (q (q (q (q (w 0x33e45158567094a 0x29be30986a0894b 0x1a6456c82ef1a96 0x129467c8a2b0ce2) (w 0x129451586710d4a 0x1a3c5d48cf8894b 0x145460985670c66 0x304c30884a519f2)) (q (w 0x129651584a519f2 0x24126a7c6bb1205 0xbbc6a54d518d76 0x35565c486949aa7) (w 0x23d26abc6bb11a5 0x26446a94d59856e 0x354e3528ad90d32 0x356e5c483370d39))) (q (q (w 0x23f26aec2990001 0x1aca6afc4a50d76 0xb54602834d0ac6 0x1f0c14787451a96) (w 0x2cec11a86050002 0x1e043db87d708e2 0x16443d587a50eca 0x33e430d8a2b0cf6)) (q (w 0x14d22b1c5731abe 0x1f1435e8c8b0972 0x8dc11a86050f82 0x1e043db8b3b03ae) (w 0x1ace21187ab0f4a 0x1d1625c82bb17d1 0x1e9611b823518cd 0x1b4c262c4c506a9)))) (q (q (q (w 0x1d143d28b3b0f7e 0x138432347ab8846 0x12dc3dc877f068a 0x1af43d28a151676) (w 0x25743d58151029e 0xf041ee83df0d66 0x33e430d85870ac6 0x1f622b1c5731abe)) (q (w 0xd142948b2d09c2 0x2402294c5e30f72 0x8dc26246b38d76 0x53c3a2415182a2) (w 0x14d4294852e829f 0x1b243f4874d096e 0x8c1ee8151029e 0x256c4ae85930b22))) (q (q (w 0x1ef436987a70f02 0x158c2f187bf0f72 0x18cc2d5868f0b96 0x304c22686110c6e) (w 0x28ac33d8cf90ae6 0x5466af84230d66 0x5444c986671565 0x54667c8a2b13fe)) (q (w 0x54428c82bf013d 0x33e451584a51aa2 0xafc3f5409f9a9e 0x27e67c8a2b013e) (w 0x27e04f8d0113f9 0x28ac04f8a9f0e59 0xcbc4ed409f99f2 0x194c17380d71a96)))))) (q (q (q (q (q (w 0x2b1a0a8ca2b143a 0x28ac67c809f0a2a 0xa4c3178d4a85cf 0xcbe67c8a2b051e) (w 0xcbc31a868f1751 0x417384b108c2 0x28ac67c809f081e 0x94c1aa409f894a)) (q (w 0xccc38d42e784b2 0xcce2058694865f 0x15cc3ec44c59696 0x309c34a8d4f0cb6) (w 0x16044c98d510bf6 0x1074515809f144e 0x19c456945198c0e 0x54450b45298d42))) (q (q (w 0x322a0a8ca2b013e 0x25744ad853507be 0x1e9c3c087e70b22 0x1f643dc87bd0cca) (w 0x5444c985730bc6 0x19c416a838113fa 0x352c6a7857d09aa 0x17242e585bf07b2)) (q (w 0x28ac33d8cf90b56 0x27c22b1cd510846 0x13ea332c4730dde 0x1d9c239468f979e) (w 0x1c6e35d88188d67 0x19c43a2c99f0d41 0x28ac04f8767958e 0x12d42b1477f99f2)))) (q (q (q (w 0x102c2fd86130c22 0x2bf431c8637189e 0x28ac67c809f094a 0x438d82990efe) (w 0x33e44f989ff00ee 0x9a4623456399ae 0xf341ec8d4b09ce 0x18dc2e485cb0c26)) (q (w 0xa641be84a50c72 0x27cc00080770e36 0x335c04f8a2b0ac6 0x1dc38d876719f2) (w 0x33e466b8a2b13e6 0x181c6294269813e 0xf6c20e84768ac7 0x3b409c85030a7e))) (q (q (w 0x26ec3b1819b0332 0x354238dc7df0fb6 0x2f846a7857313d2 0x15c415b89fd073e) (w 0x33e404f86470c96 0x27c6a947679456 0x31042b98d508eff 0xe145f08d4b1a9e)) (q (w 0x28ac67c809f073e 0x2e0432547ab8ae2 0x28a23decaf30f73 0x191c19e84b5153a) (w 0x27f41c287ab1a96 0x355c18887bd056e 0x335c4f9871b197e 0x19cc32d809f04d2))))) (q (q (q (q (w 0x28ac3bf86671326 0x12d40ad8d508f57 0x102c6a7857f0ac6 0x129434d8c6d0b92) (w 0x335c4f9871b19f2 0x264c32d809f04d2 0x56e515877f0cce 0xf6425a85190ecd)) (q (w 0x1eac3538611079a 0x199c4c9815b0d22 0x1c6c3bf865b0ce2 0x27c2528cbf1aae) (w 0x27cc1348a2b19f2 0xcf44f2415b99ae 0x2e2430c45198b96 0x2b0c65b85191a96))) (q (q (w 0x335c67c815b191a 0x31042c0415b9456 0x1a462e58a27168a 0x108c0cd86ef08ed) (w 0x27fc6ab8d5101e6 0xcf45b189f507b6 0x310456c869b0ce2 0x88c61f815b04d2)) (q (w 0x172c5138cd703de 0x1bbe515809f19f2 0x335c67c8519196d 0x352a377c6ef1456) (w 0x2dbc6a5471b9586 0x27c6468cb71586 0x1bbc5158cd719f2 0x1bac2b98b968ecf)))) (q (q (q (w 0x108c4e389930bf6 0x35444fe8be30d56 0x2e245408381071e 0x16fc5618d4f1a96) (w 0x1bbc1348a2b19f2 0x27fc66b89f30ece 0x27c6aa477f82b6 0x28ac67c877f0e36)) (q (w 0x25743d2471b8dde 0x53c2f185e914ba 0x15cc3db87a707be 0x1bb436f89670aba) (w 0x2e140a689930dd6 0x15f44fe842302a2 0x2e2454083811aa2 0x1d9c134861b03e6))) (q (q (w 0x56c4ff8cd713e6 0x16fc6a785ab0e36 0x1f320a7ca2b19f2 0x352c3098b4f0a52) (w 0x12942e485bf029e 0x1bbc5158cf9013e 0x5044fb414f82b6 0xf6c5b1415193fe)) (q (w 0x27c0a78a270aba 0x56c38d81511456 0x335c4f9876704d2 0x108c5268d5082a3) (w 0x1a543388151083a 0x56c4ff8a2b013e 0xadc0894151829e 0x27d46ab89fd0622))))))) (q (q (q (q (q (q (w 0x356c44b83810d3a 0x264c0a88d4b1712 0x28ac04f814f144e 0x27cc3b386ef04d2) (w 0x1dec4e3409f99ae 0x27c6af414f829a 0x2a2414788c0813f 0x19cc3488b710c26)) (q (w 0x19dc1ec41519696 0x34bc3968b530c22 0x1a4433981510ace 0x2c520a8cb4b1a32) (w 0x9a60e2815b95fe 0x25fc5c982990026 0x19cc008800f0016 0x9ec30983110fea))) (q (q (w 0x18e4319869b0d2a 0x18042f144a5813e 0x305c3d387b70b22 0x287446585731002) (w 0x2d4c3fb8b6b0d3e 0x27c2fd86130c0e 0x14a625285cb0b56 0xeec30f81b50445)) (q (w 0x164432482fb07b6 0x1cd43d383450b26 0xe8c3618aff1002 0x16ac04f86990cb6) (w 0x2874465857312fe 0x2c3e48b930fee 0x4455f8b5314fe 0x157630d85cb001e)))) (q (q (q (w 0x4c2ae831104d1 0x25fc34f8b930532 0x27c008800f0016 0x18dc13d84a50b96) (w 0x353431b42698a52 0x544553852904d2 0x9a4619874484d3 0x17c422d8b7684d3)) (q (w 0x9a41d188c0894b 0x19241a288008a53 0xf6c07685008abb 0x16ac18885910e4a) (w 0x20043d386950d32 0x1924326865b096a 0x20041a2891f056e 0x9a40a8852911ae))) (q (q (w 0x16a44754501813e 0x140613489250a02 0x35c5a0838505a1 0x194c32a8b6f171a) (w 0x14a450b86670416 0x15cc28040d784d2 0x17642be80d7124a 0x35e0a88269123e)) (q (w 0x9a406b8a871241 0x9ec6728a328417 0x172c68389cb158e 0x1a9c1b5825d16e2) (w 0x29fc10586730ce2 0x2484303809f11fa 0x3222105c26901ae 0xdac1db8b530832))))) (q (q (q (q (w 0x199c4fc83111812 0x82c2bf8c41142e 0x1cd406b89210c0e 0x54413488fd15fe) (w 0x6c445b40d7813e 0x82e525880282a3 0x273220ccc8111f9 0x1406401815b1496)) (q (w 0x114421684a70475 0x14c429a8251009e 0x1b4c3c0835706a6 0x53432687df0fba) (w 0x67e0cf8c16894f 0x14a60eb81db0bd1 0x2d2298c4a90c6d 0x200a2d4c0870072))) (q (q (w 0xbcc1a045cb9366 0x12ac05b46018d26 0x3740c3461f80d6 0x1a462cc86948ca7) (w 0x15b2349caa11005 0x123c2b7469d893a 0x1b7e32285348d87 0x2efa122c24514fd)) (q (w 0xbec1fe46ef843a 0x1d163b288048e37 0x168c016c02d0909 0x1d9e3d388008b47) (w 0x172a046c08d0909 0xd9429e45cb8846 0xcfc46943658ca2 0x19462118534867f)))) (q (q (q (w 0x1dfe04f89c111fd 0x2fc26b80490e85 0x1e043ff82c11186 0x201450881990032) (w 0x2b941ff813f1742 0x113c21542c18a86 0x135e5a189028857 0x11c00c823514c9)) (q (w 0x28445d0819906aa 0x1d0e60b872b100a 0x231c022801d0d8d 0x1dc33247ab92b2) (w 0x9541708a648ccb 0x2ec08e821b002e 0x2ee0cd811f0776 0xedc13e828119e9))) (q (q (w 0x126c50a421b8772 0x108c3324281892e 0x209c4a289231336 0x6b60d687f885c3) (w 0x305a05dc0bb076d 0x339c47f4497813e 0x1a4e34985e88ccb 0x1ef647c831911cd)) (q (w 0x1efe04f815b10e9 0x199647686650efd 0x1dfe497814d11e9 0x1f0e0f786131489) (w 0x35a3ecc2b71609 0x178c48947db8fd6 0x238a3eec3c3078e 0x1f7e4a081fb197e)))))) (q (q (q (q (q (w 0x2c843f3c36d06cd 0x242447b8319054e 0xe9c4428399073e 0x24ec48b84950e9a) (w 0x14344718d331162 0xf623fac94f0a12 0xf943c78a411a8e 0x225e2418485187a)) (q (w 0xad429f8d3b1609 0x1e3c021806100ba 0x8cc44b89b71482 0x9ec13f884704f2) (w 0x24ec48b86cf0fde 0xe7c47b808f1a66 0x242418c83a7110a 0x1f7c0fb894f0b5a))) (q (q (w 0x7e41cc809f0b16 0x4aa3efc3a311c6 0x253c18c8d330fea 0x27c1d187df11c6) (w 0x211a3efc3991212 0xd7424481090fde 0x14fa3facd331026 0x1c8c4988139087e)) (q (w 0xdb459047239652 0x10c3918bc30d8a 0x245c4db8a410f1e 0x27c69988b11276) (w 0xe8c47183991212 0xe9c442839f11ee 0xf6c3b38a348e47 0x211c3918767890a)))) (q (q (q (w 0x9fc04787df0fde 0x238c18c86cf0506 0x16b404f8d330746 0x1c8e1cc8909129e) (w 0x1f7c39184890ecd 0x253c1cc809f011e 0x253c18c808f0fea 0xe6448483a311c6)) (q (w 0x141c25a8b7a8e47 0x1e0c0a6812b0a6a 0x3b421e8d091262 0xa8c2c0841d0bde) (w 0x1c8c4a080e30fe2 0x23c699894f0632 0x238c1cc8909013e 0x22141cf88f70746))) (q (q (w 0x14d22f7c61b074e 0x1bac5bd8a23096a 0x128c4b6814d1826 0x343c07684851262) (w 0x1fc415183ef083a 0xe7c47b808f1a66 0xc22391c3a7110a 0x1d9e25189b71826)) (q (w 0x1e0e4b6814d1a2d 0x1e0c49884311885 0x120c20e861b1a66 0x24c23c7c48507ca) (w 0x211c21880f31652 0x26ec3c7851d1826 0x120c60b86af1446 0x186c2f787230ece))))) (q (q (q (q (w 0xe6404f808f1a66 0xe7c47b83a311c6 0x92a2f7c3a7110a 0x9e461e825f0bda) (w 0x18e431b83ef0de6 0x92e4098483090a 0x17bc4a584a90532 0x97e04783a3073e)) (q (w 0x1e3c69845ed8002 0x267451189bb0a0e 0x1adc24e8c170d5e 0x17b441488f71a66) (w 0x347a2f7c48507de 0x242414288cd054e 0x20a42f7894f19d2 0x17ca2f6cd330bda))) (q (q (w 0x2c9a2f7c6a704ba 0x1f2c1b586a70bf6 0x34cc4928aff1466 0x238a379c3ab013e) (w 0x23340a483a31786 0x1b140388a470332 0x1894244821f0bda 0xdb435385fb0c4e)) (q (w 0x1f2c4dd836b06de 0x2bfc357815b1466 0x34cc458893b122e 0x27c47b8cd7110a) (w 0x79a2f6c6f30756 0x24ec48b83130f56 0x2f0c39246f39162 0xedc1b683490d8a)))) (q (q (q (w 0x51429f841d0de6 0x24ec48b81390292 0x335c4428d331162 0x20143b28aff0e6a) (w 0x79a379c3ab013e 0x1b1c1a9872386da 0x3d407b8079056a 0x1b4c4dd8ba10332)) (q (w 0x1d9e1d5809f0d5e 0x1d9c0a686f31261 0x24ec48b825f124a 0x335c4428d331162) (w 0x233441483a311c6 0x17b4141828504fe 0x23c125425f91ee 0x92e25483a30532))) (q (q (w 0x22f6cd37138d 0x1bce12f894b0496 0xdbc2dec5bd0331 0x26ec07b8313062a) (w 0x1abc523815b1466 0x31b23c7c3ab013e 0xc64423894f1876 0x34723d5c311062e)) (q (w 0x14f41ae853f099a 0x271c0cc89310272 0x1abc52389bb01da 0x27c66b88851a66) (w 0xdb436247df8756 0x1fbe0ca8bc306a6 0x2e84392859718b1 0x1abc36982b50fde)))))))) (q (q (q (q (q (q (q (w 0x28ca3f7c3ab013e 0x315c3f7827d06de 0xeac04f8aff0e6a 0x245c3ef807300ea) (w 0x221469988b11276 0x165c0cc407599ae 0x1abc52389bb01ee 0xedc13e836d0d8a)) (q (w 0x22c449d89170776 0x34cc62b8cd7110a 0x16f23efc3ab013e 0x1e3c4dd80f704fa) (w 0x245c18986af148e 0x221469988b11276 0x1f7c1d5809f19ae 0xeac04f8d3318ae))) (q (q (w 0x1c45ca83a311c6 0x41d188e300ea 0x20a41d5809f11ee 0x91c2fc40758de6) (w 0x25f454345bd8882 0x2a241db894f0de7 0x31fc2bf836b0f56 0x29fc2fb85ab08b6)) (q (w 0x9d430389cb189e 0xeac04f8d3304e6 0x349a3efc3a311c6 0x16ac09c89cb13e2) (w 0x196c27386870a7a 0x335c4428d33150e 0x1ce44bc87350dd2 0x1fd43c189308feb)))) (q (q (q (w 0x286c3d58d19129e 0x335c4428d3307ae 0xe8c47183ab013e 0x17dc20e8a7f0afe) (w 0x1cd43bc86e90c0e 0x116c3968be68ef3 0x181c2fb877907b2 0x10923bcca7f0afe)) (q (w 0x181c616889b0b82 0x116c3d583ba884b 0x34cc4e589e104f6 0x29ea3d5c3ab013e) (w 0x16fc13c894f04f6 0x10943bc87ab0b36 0x34cc53f85f70afe 0xe8c47183ab013e))) (q (q (w 0x158c25244258c0e 0x226c3038a890afe 0x1bcc1db4563989e 0xdac2b1894f0632) (w 0x9ac4e585ab18fe 0xeac04f8d33084a 0x1f7c1d188e3124a 0x2bc2212c0011296)) (q (w 0x1d9c0a68931097e 0x34cc458893b122e 0x238c4928cd7110a 0x2e74498456387ae) (w 0xd542e585e70272 0x1b4c12a824f04ae 0xd5660b87b70d5e 0x3b41b58bb109fd))))) (q (q (q (q (w 0x84c10c8303076e 0x249469983550ac6 0xbac57f8735128e 0x238c1d5809f0d5e) (w 0x1e403d87ee8b37 0xeec3c7836f062a 0x27c57f87350772 0x9543a145cb8756)) (q (w 0x3d42e5876703ca 0x27c35789bb032e 0x166c2e541e58756 0x335c442892511c6) (w 0x245c49d88b11a66 0x27c41be88288b37 0xeac04f86af1376 0x335c44285cb04f6))) (q (q (w 0x245c49d88b11a66 0x14fc22d8ca88de7 0x1bcc09c814d1262 0x335c44285cb04f6) (w 0x245c49d88b11a66 0x253c28e88468de7 0x8644b6868b01e6 0x2bc42b18931043a)) (q (w 0x166c28384e506aa 0x26ec57f87ed128e 0x172c1d5809f0d5e 0x335c442892511c6) (w 0x245c49d88b11a66 0x34cc21187828ac7 0xeda2cdccd7110a 0x84c10c82ff068e)))) (q (q (q (w 0x253a3b3c3ab013e 0x1de61888319188e 0x201c0f2842110d9 0x16434385090b66) (w 0xdb460b87b70fda 0xedc1b586a50cb6 0xeac04f8aff0e6a 0xcf40748cd883cb)) (q (w 0x19cc31c88cb095a 0x7944a785c9188e 0xdac4338ac30d4a 0x13344a08779076e) (w 0x16041aa8af1184e 0x307c2fd8aff0e6a 0xf64524859b1262 0x9ec4a586f30ac6))) (q (q (w 0x23341d188e30b96 0x22c46998cd7110a 0x20143c089171276 0xeac04f86af1376) (w 0x249412f8425128e 0x1d669a88f700ea 0x30da0f2c43d18a1 0x33437f425f88b6)) (q (w 0x10860798b2886ab 0x12ba212c1cd14e5 0x10f44b044ad950e 0x166e1e98cec8ac7) (w 0x25da379cca10d85 0x44a37fc31701e6 0x612089c3170362 0x1224528477982ba)))))) (q (q (q (q (q (w 0x29e05580a68f07 0x34f2055c5730ab9 0x1ea4496455d88b6 0x1ea627384d28f1f) (w 0x1c3a3d5cab90d32 0x16023efc1a9015a 0x1fd645d87f10882 0x21fc51d8b67092d)) (q (w 0x19ac34b4829910a 0x116c24243298652 0x4e40c3466b890e 0x219e0478484908f) (w 0x241448180ab1211 0x10c424340ab813e 0x18e2436c09707e2 0x12fc29e48858532))) (q (q (w 0x22c668d8a2e912f 0x326a06bc10701ad 0x13b429048b78232 0x7260e48d408a43) (w 0x1b0a34ec6b70d39 0x28c467046c38d6e 0x1bfe0d886fe9183 0x1bda371c6b50dc5)) (q (w 0x161437746f783ae 0x1f6e08387da8ddf 0x1b3a458c0071161 0x73469f46b98d72) (w 0x232e1ea84ae8d9f 0x1e92095c6bb0255 0x6fc4da47a583ae 0x16635a805891c7)))) (q (q (q (w 0xee61d5809f0771 0x329a358c6b11779 0xf5c46546b58d6e 0x1aee35d88e28d6f) (w 0x204a465ca8b10e1 0x1f4c24148e3936e 0x4e40c548f792c2 0x18b465949098a6a)) (q (w 0x24962348268922f 0x18ca08dc11b02f5 0x1824252863704b6 0x23620bdcbbb0e2a) (w 0x63a12dc83f01e6 0x14e0bb817300a6 0x21e448d814d11d5 0x24c60a6865082e7))) (q (q (w 0xb3e26782cf0cb1 0x112a49dc05702ed 0x12442a1494180b6 0x62c6464947836e) (w 0x340c485494b8352 0x256e4658886929f 0x25323dec7bd11a1 0x258647089070632)) (q (w 0x259e43f8b57110d 0x12c2160c5490581 0x18e43088ac7080e 0x1ad44a649778c6a) (w 0x2f8c1338b4e92fb 0x220c142880c9327 0x267e6948198901b 0x33c24d9c1cd19e1))))) (q (q (q (q (w 0x1c44ec49b5930a 0x36607f80d89383 0x304a029c0530311 0x14fc02e85f70c1a) (w 0x1d3c2fb49cd8886 0x273421b860d0d4e 0x241c24788fc8e9f 0x276e24788f4939b)) (q (w 0x19624f9c3990e1d 0x14f420b80cd03c6 0x132c019844309fe 0x72c098441795c2) (w 0x337c32b41cb8072 0xf6235fc66f0d7e 0x1afc3fb8b531166 0x12c12786f68d7f))) (q (q (w 0x1652025c35306a2 0x1fde1f2856718fa 0x25ca459c50716b9 0x1de24fac28d0522) (w 0x2034519477981ba 0x237c53d894893ef 0x2d5c48549f9920a 0x1fb40ad89071206)) (q (w 0x4c24fec09f15fe 0x2152178c13505e2 0x18b44768141066a 0x18b63098aac866b) (w 0x23f24ffc66715b1 0x31da514c85b06e2 0xc5c47f429f853e 0x31c446c4a2b907e)))) (q (q (q (w 0x28ce1498bde9463 0x27de04f89f710e9 0x280c242805b166d 0x2b7c2c84a3b8e22) (w 0x25f64be8926948b 0x178a4f1c00913c5 0x164a22bc44f08ae 0x17ba10fc21f042a)) (q (w 0xbbc65145ef8c1e 0x29265f18a1713fe 0x13fa525c57b19b5 0xda532c4c10a2e) (w 0x15ec1f58add021e 0x290c5f28b52806f 0x1704613862d0b4e 0x2af45bf83d907d6))) (q (q (w 0x29ce54c8b2e8c5b 0x29ee41681bf1071 0x29ec53981c3191d 0x23cc2b988f094e7) (w 0x283e50788de94f7 0xf62545c3770fd5 0x239a54ccbd31a8a 0x26ec4b68a9d873e)) (q (w 0x3cc45b809f0d5e 0x15ba54fc83911a6 0x22dc288809f18b6 0xbac5b48a9c955b) (w 0x17343ba4a9d81e6 0x270c21e82c71032 0x16ac5568907139a 0x1fcc2b7868b0912))))))) (q (q (q (q (q (q (w 0x2a7c47f8a9d0f36 0x234c4858511013e 0x1dd641c88b7065e 0x2201c40309c5) (w 0x42450044e38eea 0x1d9423b477581fe 0x22de2658b188fe7 0x29224e1c3a311a5)) (q (w 0x11042b04a499326 0x2a7e59b83ef153b 0x147e28f8add07b1 0x2544265816f0a71) (w 0x2ace0a68534955b 0x220a105c20b0c51 0xac36a4add8372 0x2b7e2b38cd48dab))) (q (q (w 0x2bce40c8ab5120d 0x2c562208c3d0bed 0x10d40338c3d00c5 0x2b42031c0831606) (w 0xa14482406783e2 0x304c51341f1904a 0xfa2568c5bf0a1e 0xb2581c1dd16a6)) (q (w 0xfbc5d388bb0c62 0x3194018835c805b 0xf6258cc8bb012a 0x9b41244b278cd6) (w 0x10cc30487770c6e 0x1b6a124c4a1179a 0x199c5a68655099e 0x1dde079896c8db7)))) (q (q (q (w 0x2c9a36dc6db17c5 0x2dec2608b2787de 0x1a4634884fa965f 0x22a2557c489155d) (w 0x2d060eb81db1676 0x233e46783a7110d 0x222203ac39f00e9 0xe145a841e583ca)) (q (w 0x1514246874c9113 0x34842858ae5133a 0x14d25a2c80513da 0x1e040a38ba1017e) (w 0xd241804b4d900a 0x1abc17580f31742 0x1d603a88cc96af 0x18624380610d59))) (q (q (w 0x1bba285cd250a15 0xd2439248cd8802 0xeac04f8ba11842 0x22be1e988ae96cf) (w 0xeac04f867f1841 0xe5c1d188bc96d7 0x22f60a18856872f 0x14fc5c2c41d15e9)) (q (w 0x2e2609c853d096a 0x28ea3fbc3d50fed 0x1d142384b8d87de 0x1dc5e48d0a8e8b) (w 0x26064c080749727 0x15964ab85650a65 0x2e562a285471429 0x20ce64e83a71065))))) (q (q (q (q (w 0x1d25cbcbe300e9 0x1c8403a435986b2 0x1f645cf819e8e43 0x1dc46b419f856e) (w 0x1dc4934b9f902a 0x196403a4ba99056 0x19be33780748cb3 0x1d22d1c5a30c71)) (q (w 0x304c2e749e793ce 0x2ec6609803c8b9f 0x21a204fcce9013d 0x1d25dec8cf027e) (w 0x20343df49e393c6 0x8b409b47bf90ea 0x20364198838826f 0xa341488cdd13e9))) (q (q (w 0x82e04f820a9067 0x23c226bc4d7120d 0x12a4fac8f51686 0x12e10c82b70626) (w 0x221a50fca1f00e9 0x132c03a486f90de 0xb2616480748997 0x1d232ac65500e9)) (q (w 0x15ec03a46578cae 0x19e631e86788af7 0x16024e8c9d100e9 0x193c03a45818c7a) (w 0xeee04f83ba8c9f 0xb4a1dac09f0769 0x18f426942d38c7a 0x15be04f856e89a7)))) (q (q (q (w 0x1d22b5c09f0ad5 0x19b403a46678cce 0x1a2604f86888cdb 0x1a12345c09f0d15) (w 0x27c3434685813e 0x1a3604f868c8d0f 0x1d2260c4c100e9 0x27c31344cf899e)) (q (w 0x188e04f86228c4f 0x15b2312c09f0c49 0x27c1db456d813e 0x18a604f8628876f) (w 0x15fa523c09f148d 0x18f4549457f8c7a 0x299e04f8a669527 0x2882572c09f15c9))) (q (q (w 0x27c3924a21813e 0x2d3e5a780748e4b 0x2f9a3ddc09f0f75 0x18f45b14bbf8c7a) (w 0x19a6334807496c7 0x2bfa4aac95500e9 0x27c4cc4aff813e 0x16e604f85b89333)) (q (w 0x1aba4eec9dd00e9 0x27c40046af813e 0x2f2604f8c169003 0x200a402c09f1009) (w 0x27c5824803813e 0x40e0818074960b 0x1d25d0c09f1741 0x18f45be41c7838e)))))) (q (q (q (q (q (w 0x2f365fb807496fb 0x30525e7c63d1851 0x18f41bb4be18c7a 0xb2e165807486ef) (w 0x1d2589c63d1625 0xbb403a47958f2a 0x267604f899c85db 0x1c22249c09f0925)) (q (w 0x287403a4709813e 0x2d765ae8074943b 0x150a5adcb5b00e9 0xc3403a4543813e) (w 0x64e0c98074861b 0x1d2592cb2500e9 0x27c60c45378a6e 0x2dce5b9807497c7))) (q (q (w 0x1d24a8c95100e9 0x311403a4a17942e 0x137e04f84de97cb 0x154a5d6c09f1759) (w 0x27c3ff4553813e 0x85e04f82168fff 0x32625f3c09f18ad 0x27c63d4be9813e)) (q (w 0xaf604f82bc97ef 0x2d1a071c63d01c5 0x2bbc03a4b478c7a 0x26b64d6807495df) (w 0x1d22ebc09f0bad 0x27c59442cd859a 0x2c8e31e8b229653 0x542604ccdb00e9)))) (q (q (q (w 0x27c67d4151813e 0x305e6778074982b 0x3422570cae100e9 0x27c5734c19813e) (w 0x308604f8d2095cf 0x56a290c63d0a41 0x18f4569415b813e 0x289e513807495a7)) (q (w 0x1f620d6c09f0359 0x27c3a147d9813e 0x108604f84208e87 0x1fe237fc09f0dfd) (w 0x27c05d47f9813e 0x261e4c380748177 0x1402379c09f0de5 0x27c10d4501813e))) (q (q (w 0x1e5e04f87968437 0x1d2349c09f0d25 0x27c160436586ca 0x30a604f8d388583) (w 0x1eaa194c32900e9 0x18f405547ab8c7a 0x2ae631e8ab88157 0x1fd2414c63d1051)) (q (w 0x18f43d447f58c7a 0x267e04f899e8f53 0x1d24c9c99300e9 0x105c03a4c339946) (w 0x259e04f8966882f 0x1d22f6c09f0bd9 0x22cc03a49ff93fe 0xb3e16780749167))))) (q (q (q (q (w 0x27e235fc6bf00e9 0x18b403a49f9813e 0x1b6e36d80748c5b 0x1d261bcc4b00e9) (w 0x292c03a4037806e 0x147e28f80749497 0x2d124a3c09f128d 0x2cbc03a4b45813e)) (q (w 0x29265248074965f 0x1d2565cacb00e9 0x2ab403a4a6594ca 0x2b465688074955b) (w 0x2d5a31ec63d1515 0x22dc03a4a8b813e 0x2d3604f8b4c916f 0x67a3a2c09f0e89))) (q (q (w 0x7d403a409f813e 0xd3c12783b880eb 0xc4c17e86c506de 0x67e369873f062a) (w 0x2cea0fac9bf11e9 0xc5c5f9434f8ae6 0xa44146800e96af 0x1cd45058b688523)) (q (w 0x200c2b98baa987f 0x310625a89309757 0x5de06381770315 0x2fb2622c5ad1635) (w 0xdb42a28bed8932 0x56c5f9899d15ca 0x234c15b80aa9897 0x31462478a20989f)))) (q (q (q (w 0x314e47a86b511d5 0x67262bc2b70e49 0xe54469419d80f6 0xfd410285a698b3) (w 0xfbc383848498b7 0x1ad424e88d7102a 0xddc4704c658912 0x2674190854b17da)) (q (w 0x23945f98b1715ca 0x141c46a888d11b6 0x214c0df88d106e2 0x122415f88e098cf) (w 0x2c5c4ce831f17da 0x235444688db17e6 0x152c0df83710a0e 0x147441a885311a2))) (q (q (w 0x155a18fcd0118ce 0xedc1e7813f0236 0x1e6c39f89bb0dce 0x147441a831f0ad6) (w 0xdc428381bf18ce 0x468088d110a6 0xcbc0df8bf28237 0xdc41d58c13130a)) (q (w 0x46c68088d110a6 0xc7e1e98cac8237 0x197c215880708d5 0x300c2f18237046a) (w 0x223446e8a0f1756 0x2a8440083450f4e 0x1d5c1e8876f1006 0x176446a88db142a))))))))) (q (q (q (q (q (q (q (q (w 0x235c35a88e0879f 0xf3c5d38c270857 0x141c4ce85d90b02 0x10aa20ac41507f2) (w 0x105446f87eb15ae 0x141c4ce84890812 0x1fac215441591b2 0x283a235c50717a6)) (q (w 0x237c5eb85e3053e 0xe2420e827108d6 0x12fc35289910a72 0xc7c20a83d909d6) (w 0x122446c8be10bf6 0x2a842a4854d0a96 0x23944018ae5133a 0x234c68088d10a0e))) (q (q (w 0x214c0dd81190236 0x283c25a8b2c853f 0x1f9450185390e9e 0x20541e8843112ea) (w 0x1ad455a849911ae 0x122408388d911c2 0x1e441a285490a96 0x2bfc4008ae5133a)) (q (w 0x340428388d511b6 0x214c0dd811b11a6 0xa7c609844d0cf6 0xa7e0d7861c8377) (w 0x12641e743898ad6 0x173414f899d18ca 0x17ec306845d11be 0x23641bb88e117c2)))) (q (q (q (w 0x1e441c485490a96 0x147422688e515fe 0x234c0dd8835130a 0x141c68088d10236) (w 0x2bfc3c8411b90a6 0xee01d80ac8377 0xf64290861901d1 0x62c0c4845f0196)) (q (w 0xe1c272811b02ca 0x32e08d8b5f159e 0x261429f845f1589 0x32e065811b02ca) (w 0x2ba074c1b918b1 0x63c3838165825a 0x235c40a806b018e 0xddc47086c31956))) (q (q (w 0xa6c57284890616 0x239440289ed01d2 0x46c28389850a3a 0x2faa063c8d910e2) (w 0xf5c18f806b0702 0x148430c40e9870e 0x2e840768522853f 0x2ae414f81890272)) (q (w 0x6cc065838701c2 0x46c07483d9106a 0xe1c35284eb1526 0x3a460940e18236) (w 0x2faa070c11b01c2 0x1454353838108ca 0x1b2074c3871826 0x1a9454982f703e6))))) (q (q (q (q (w 0xe1c07080e9063e 0x21c406580c70236 0x31e2bc88d280db 0x1364384857101c5) (w 0xee41b786cb0e9a 0x1b0c31088dd11ae 0x223446d88e11352 0x1e4439a88d111aa)) (q (w 0x141c572845515fe 0x19fc19183210802 0x2d941dc40cb91ca 0x38624c8bed0e9a) (w 0x5343208b8911b1 0x8d41b7821706a2 0xa8c457898481d3 0x2ca446b807101da))) (q (q (w 0x1d342a7848d1392 0x3a437c86cb0f12 0x3844708a8711be 0xc84191865b0cba) (w 0x236c3458685065e 0x46c0bc88d5111a 0x1fb439a88e511a2 0x20041a288051422)) (q (w 0x200c55086af0da6 0x2b9422a84890756 0x2bfc3c885071312 0x56a070c8710372) (w 0x19fc3a6836f1716 0x3a632e865f16d6 0x162c38489e1141d 0x1eb43a685b909b2)))) (q (q (q (w 0x223446d86f50d96 0x2bfc3f6850711aa 0x2ac41dc41898c36 0xc8c065818906de) (w 0x100407489990642 0x122422a80e10b56 0x31c0dc898915ca 0x239457f87350f22)) (q (w 0x141c46a888d11b6 0x1b603688d110e2 0x122435a863711c1 0x12ba065c507133a) (w 0x116c57884170fd6 0x38657089510996 0x3f2063cd05018d 0x6260d380af00ca))) (q (q (w 0x223a063c4c9018d 0x1fc04281570ca6 0x216571807f8146 0x2af431f8b8f0269) (w 0x5640c080fd074e 0xe6c0738ac7010a 0x9c4113812e810b 0x7241c7839101fa)) (q (w 0x1fc0568085031e 0x60c55e81ca810b 0x3f40d3815702fe 0x1fe03f808500ca) (w 0x4bc35282270c01 0x5fc0c180fd0396 0x2bc0c4806502ae 0x1fe03f839b016a)))))) (q (q (q (q (q (w 0x1fe03f808b1171 0x55c6378c7504e1 0x1fe03f8039007e 0x34b2042c2ef0681) (w 0x1c4523408b8532 0x3f64dd86ae8147 0x55e374875f1725 0x5662d585bf067d)) (q (w 0x1f0a0bfcaff0e69 0x5bc570418984c2 0x307c5468567158e 0x184c08186a704c2) (w 0x2fcc17d864882df 0x239c4798a7b1636 0x20041a287a711e2 0x72609c8540834f))) (q (q (w 0x72e15b8bf70c96 0x116c0e581bd034d 0x196c5618a8d0c2a 0x16ac64a8801068a) (w 0x15fc53f85c90bba 0x1a9c1b58c5f04ba 0x19c40b788890c26 0x1a9c13086351322)) (q (w 0x6245a841a78c26 0x6345784189834e 0x41d3853d152a 0xddc1ec899109ce) (w 0x62460f8391070a 0x69c5a882610c26 0x139c27d41cb82de 0x18f42cc8a8707b2)))) (q (q (q (w 0x307c31a81cb0be6 0x2d44130825d0312 0x184c0b781a706ee 0x242c0df886882df) (w 0x69e1c286a68313 0x6fe406851114e5 0x4140d489850f69 0x12ac0c481bf158e)) (q (w 0x184c0de8c8d0ed2 0x7cc1c583410722 0x2d440b782f903de 0x41c66b8c8c820b) (w 0xd2082cac3020a 0xd60f78a89051e 0x200a083cc2d1821 0x1c6c6024189934a))) (q (q (w 0x1be436587e50f66 0x2fca0dec313062a 0x22440dfc1bd1432 0x184c126861b11de) (w 0x20041a287a7020a 0x222453d41cb9a02 0x15fc667867b0396 0x72c68088e68397)) (q (w 0x2fcc47341cb992a 0x69c3de836b03df 0x23c214fc61316a2 0xbe414f81cb034e) (w 0x72e64a81050c26 0x2184481837117ed 0x1d540de429f94a6 0x75c119892914fe))))) (q (q (q (q (w 0x2a941a883190286 0x93430d83710ff2 0x1cfc15b857f020a 0xd143d386af0da6) (w 0x32540e5829f1002 0x313a177c16f1586 0xdac53f86a30cb6 0x50c3ec8bf70466)) (q (w 0x184c17c82ef11fe 0x72c2bf816f192a 0x6f42b988628287 0x9745f98a7f0632) (w 0x215c42f8b5106d6 0xd1414f8143109a 0x15fc0e588010f4e 0x2b0c082824d0c36))) (q (q (w 0x2a220a1c16f192a 0x2fcc5fe8baf04f6 0xc6445e88fe8397 0x2ef44c8865b0d0e) (w 0x98455286350b56 0x184c5a8836b18be 0x1abc36981431586 0x32540b7880112f2)) (q (w 0x317c63f8580849b 0x1a1a01ac613006a 0xedc39c89791506 0x16ac47c87bd11ce) (w 0x25ec1db425d8c6a 0x93412e429f8d0e 0x2d440d3836b04c2 0x184c17c8143006a)))) (q (q (q (w 0xa7a01acc95020a 0x31a40e541438632 0xbe42a18c8f0286 0x3254561810502de) (w 0x18dc24486350b56 0xd44c986130f86 0x196c53740359a9a 0xd63098a19006a)) (q (w 0x4161808b9b05fd 0x234446c85ed10e1 0x72e0d7879c834f 0x1c3a009c1b70025) (w 0x1024445424d9aba 0xa7e6748cb684bb 0xbb61768c0916e5 0xbb4390836516b5))) (q (q (w 0x294424487ba85df 0x14f409c857b15e2 0x2884247856885ef 0xfd446b857d086e) (w 0x31c2828acd07b6 0x2b8420e82ef0996 0x15a217fcb5d0a0e 0x10f421b88d70d86)) (q (w 0x1e445ae850715c2 0x44443881970dd2 0x4e417f80ed018e 0x2382185c4cb0a7a) (w 0xc7c46b872d0d86 0x15f417b8a5117e2 0x1e443dd84890616 0x44443881970dd2))))))) (q (q (q (q (q (q (w 0x141c17f80ed0212 0xbbc06388b716ba 0x446265853d0272 0x16643198c5111c1) (w 0x2fc421888d707ee 0x141c275895f07b2 0x2b2c32b83db0812 0x223c06680d30a0a)) (q (w 0x14f420e805f0222 0xbbc26580c715c2 0x34e2648870819b 0x181c081810707b1) (w 0x2d3a083c57b181e 0x12244ce41118c0e 0xbde28380c705df 0x121411282771631))) (q (q (w 0xbdc1f78ba71176 0x89646b87eb0b02 0x3c40a586bd1729 0x2a64523819911b2) (w 0x160405c807110e2 0x3194242808d106a 0x20541f7898501c6 0x304c508849d0932)) (q (w 0x2b94402899d05ee 0x235444688db0a0e 0x89447088d7018e 0x100407485b6811b) (w 0x175c4cc821d04aa 0x20d41978c15064a 0x23942bc88d3130a 0x267460985470e6a)))) (q (q (q (w 0x141c46c8ae515fe 0x31c46a888d11b6 0x1e1a074c11b02f2 0xcbc53385d70802) (w 0x46c0bc88d511b6 0x267422a880112f2 0x2394063850715ca 0x138426c8708844b)) (q (w 0x23454c8a0f0f0e 0x2054248849b11ae 0x2614036822503a2 0x46c0bc88d511b6) (w 0x115460980e90a4a 0x31c2838ae5133a 0x26141cd8224811b 0x3a42928c13011a))) (q (q (w 0x73403f806c811b 0x1fe046831f0236 0xe3c13882a10195 0x238456186110d4e) (w 0x23408d80c7091e 0x57c0b1888e8197 0x73436785a901d3 0x124447088150532)) (q (w 0x31c4ce84890d6a 0x1a4c46f41d18a0e 0xd5c29a87a30c8a 0x11c024881511ae) (w 0x1cac0a6807300f2 0x17b40388bc91446 0xa0436c4225818e 0x89436486bd168a))))) (q (q (q (q (w 0x2ca42a280f101de 0x236c572899d0bda 0x141c06388d5111a 0x33fc4688871011a) (w 0x2e7a078c51d106a 0x66443688d70196 0x23408d813901d2 0x3c446c88711172)) (q (w 0x284428380c7133a 0x117429f40cb900a 0x25d213bc2990c6e 0x238435a88d70862) (w 0x11fa13bc0c704ee 0x124446b84310eb6 0x12240658277102a 0x141c07888d9133a))) (q (q (w 0x32e45c808d018e 0x120c07484f308f9 0x49c218886d08fe 0x46c0e8806d11ae) (w 0x1224046831f1172 0x141c06380cb133a 0x1fc2418b9e80db 0x17b4038899d0912)) (q (w 0x236467f88d110e2 0x31c28380cb00da 0xa045a686bc81d3 0x1fc0748815083a) (w 0x2ca411285450032 0x267403688d90bda 0x33fc46880cb15ca 0x223446d850710e2)))) (q (q (q (w 0xe9c04680c711aa 0x122415f406d9172 0x236063842a80ff 0x321a065c3451001) (w 0x288c5e440e98b8e 0x2d2c1798b0281e3 0x46e149828f18da 0xed2093c319076d)) (q (w 0xeea0e8c6af0e7e 0x2fb42a1422593de 0xa062dd800084ef 0xbce3fb89b91949) (w 0xbde04189b70901 0x2cba17fc14d0ef5 0x25b2185c7f515da 0x17c0c342ff85fe))) (q (q (w 0x1584000432580aa 0xd0619a8ba0867f 0x1a821b2c1cd1a29 0x30cc2e843818bf6) (w 0xf64020841b14fe 0x7a40f181eb03da 0x346c259811703be 0x3444db88e3171a)) (q (w 0x130427c84f5197e 0x174423d8cae870b 0x78c66985f90e2a 0x21c4c1df03d2) (w 0x13041c4838b8126 0x2a7c2bd873a8713 0x104c3e985f68737 0x26c51789710882)))))) (q (q (q (q (q (w 0xe7c5948892876b 0x16ec04988a30026 0xe221dbc0d101da 0x130406883b7076a) (w 0x13e4084839b070a 0x289a1c4ccbf09ea 0x17dc23083d90822 0x26c51789710882)) (q (w 0x7ac619409b8982 0xe2404d809303d2 0xe1427c84f501a2 0xe2c0f6409b8212) (w 0x26e08480d10136 0x4c5948d011125 0x121c22087711146 0x34407681090136))) (q (q (w 0x1a8204dc38509f2 0xe2e32783898bd6 0xb4432a865b13f9 0xcbc13c827b00ce) (w 0x64c174807480cf 0x2c7c1358231157e 0xd0c1c5899700ce 0x1c442b38a270732)) (q (w 0x941c281c10982 0x104424380311302 0x13e4015866b07b2 0xe7c27a87110982) (w 0x32fc04d81170002 0x2a1c527406781a2 0x1ea465f81170e22 0x13e40338b6301a2)))) (q (q (q (w 0x73c0c3407589ea 0x1104243805700a2 0x144009877080a3 0x16ea028c70f0f62) (w 0x12145178071148e 0x4240288a87149e 0x3443d480ed00ea 0x13e40338b6309d2)) (q (w 0x297c311405189ea 0x17ec2d687cb00e2 0x17cc3d78aff148e 0x78c54383090f32) (w 0x7ac0f68b370d3e 0x4245bc877103d2 0x2d8c06887a901da 0x15e27a84f900ce))) (q (q (w 0x1d618483891175 0x21d204dc9a11339 0x2da4438419389c6 0xe64650832f1652) (w 0xbac00080ed073e 0x1d404d899d0d5e 0xac24484a9090e 0x32fc02b81171026)) (q (w 0x19c5b180d10f52 0xb7c02884f509f2 0xef41c6806e80af 0x940158a5b0d4a) (w 0x960d48117196e 0x1dc40e58b3d198d 0x14402b80250212 0x34465f80670f52))))) (q (q (q (q (w 0x9627c8051135e 0x17e2028ca9d0001 0xac02881df03c6 0x3440128a75087a) (w 0xe54455402589f2 0x66c2b98cc70c9a 0x1f243b8888f0f16 0x12d407680710056)) (q (w 0xd14243805181a2 0x22ec40288011422 0x132c2c08cbf05be 0x13e419f84f9004a) (w 0xb6c06080c480af 0x1c243268af5008a 0x283c00a8a471742 0x235444780c711be))) (q (q (w 0x1edc4008345111a 0xe7c47440679792 0x178c129823900df 0x31ac34e40758bd2) (w 0x20944a281550d92 0xae415b80751226 0x1c24326858903b2 0x20041a28aff0f22)) (q (w 0x2d9a03acbc90f6e 0x1a6c48288f30622 0x14444a48399073e 0x6845b4409b9086) (w 0x15cc420839f14f6 0x11403a856f0136 0x4240e08a471742 0x2bfc3c880ed002a)))) (q (q (q (w 0x160445d86af05d6 0xe64154827880eb 0x1d40ef81e903d6 0x1214244841100ce) (w 0x28441a280510002 0x12d407688051002 0x149427c84f501a2 0x10c41ec83f9083a)) (q (w 0x10fc16f88bb097e 0x32fc012858100ae 0x4c05140678996 0x19c2b386d5090a) (w 0x12fc27c80d101da 0x1212033c057087e 0x2004508834500a2 0x13e403389b7100a))) (q (q (w 0x10fc16f88bb097e 0x32fc012858100ae 0x196c5eb40518996 0xac51c81a30e12) (w 0x22ec028877110fe 0x10c421f83d905be 0x132c25f858100ae 0xae01280d1096a)) (q (w 0x221c4b389eb1195 0x2bfc3f6857d143a 0xe644ad40519106 0xc041888001135a) (w 0x3b402880578556 0x21c435782eb0afa 0x1952028ccbf004a 0x196c43880ed00ae)))))))) (q (q (q (q (q (q (w 0x1abc175857d00a2 0x21ca028c025197e 0x28e432682b71a02 0x20041a284b500a2) (w 0x9465f887110fe 0x1edc1c085e280a3 0xa0424340579792 0x1ea451c8057083a)) (q (w 0x1c443b840579102 0x15c26082f30ace 0x13d4068887f00a2 0x146015802509f2) (w 0xb7c6898aed164d 0x15e27c84f51476 0x2e5416b834d0051 0x14bc18183050182))) (q (q (w 0x1a4c3c082eb0a6a 0x2e9c2b888050d5e 0x7dc20e83f90822 0x12d418587f1164e) (w 0x130443d887710fa 0x3b426080570502 0x32fc438802b01a2 0x13d451d80251102)) (q (w 0x38a014c05109f2 0xf5c2c08bcf189a 0x19e31586a080af 0x1ea42c0859f00ae) (w 0x14451d802916c6 0x9427c84f501a2 0xbfc46840298056 0x19c2cf405191b2)))) (q (q (q (w 0xc645b340578b02 0x19e17f893311fe 0x1ef44738c190d5d 0x27cc028c05100ce) (w 0x184606841d0732 0x8341cf80930ac2 0x43c2548057041e 0x15e5b183d715f6)) (q (w 0xe7c033c095041d 0xe6464640758062 0xd9403380750682 0x293c041848700be) (w 0xc408b8afb00ae 0x32fc25a80ed021e 0x160406887a90052 0x2d8c27483d7004a))) (q (q (w 0xc601584f509f2 0x15e0d483251919 0x14434a863112d1 0xe6457d841d00ae) (w 0x24c2b0806104f2 0xa425a80ed0002 0xf5c06887a9179e 0x13d427c8b6309d2)) (q (w 0x160401888bb0056 0x2a5a02fccbf004a 0x224c2b98801056e 0x223c033c7c90f16) (w 0x12d402f8449166a 0x13e45b183d701a2 0xc445d802b09ea 0x340465f80250b02))))) (q (q (q (q (w 0xe6452480508063 0x42b08061083a 0x340425a8a4700e2 0x9401584f501da) (w 0x32fc27c80310052 0x48c08083be80a3 0x1ec41c680530d4e 0x9401589b70e1e)) (q (w 0x1c08b80310982 0x32fc02881a901a2 0x1c3c1cc88b080bf 0x15466483d880c3) (w 0x15604182f7086a 0xc4260805f00c2 0x344003811709f2 0x17e65f80510352))) (q (q (w 0x152030c3950e1d 0x18402f4055936e 0x45c02881a900aa 0x13e465f80d1000e) (w 0x702018c0310982 0x1ab2009c0130212 0x3b40098a4700e2 0x9401584f901a2)) (q (w 0x1ab2009c0310052 0xc40098001011e 0x335c27c80250056 0x962838a488027) (w 0xa627b85171361 0x47a015c01309f5 0xc622a811d0806 0x1465bd801309a1)))) (q (q (q (w 0x1edc4ab816b0fb9 0xf044028bc90eca 0x1fca02ac5d90786 0xe9c43b880500ee) (w 0xa6440d83c30782 0xe8443b405580aa 0x243402a800080bf 0x186609805080ab)) (q (w 0xe9c43b40758662 0x1c40a7890e8107 0x128433581b91a1a 0xfbc1e283c3130a) (w 0x1a2c48c409580a2 0x1bb456886ef12f2 0xab415b827b04fa 0x44c37f89d91036))) (q (q (w 0xf2444c8071011e 0x141c000858b0c36 0x25441d831700a2 0x23ec02a8d0111d2) (w 0x99442c409b99d2 0x1eec0e98139027e 0x1ff427684890952 0xc3c4d8866b090a)) (q (w 0x14428383ef0136 0x3cc17f890f0322 0x20ec0d883c50786 0x15468088e9012a) (w 0x40418ce911f6 0x157412e84b080ab 0xa64135826f0236 0x2563038a890e5a)))))) (q (q (q (q (q (w 0x49c04dc36b18fd 0xdac60e81428147 0x181c31a8c7f0b56 0x9ac5478a1e818b) (w 0x28c39a87d5018a 0xe6447d80951232 0xf1c1cf88e90c0e 0x11a402a8913078a)) (q (w 0x6e41cc88fa812b 0x2f0428f4095812a 0x2f4c65240d18af6 0x129c48783ef087a) (w 0xf1c02880d1056e 0x243402a8913078a 0x2a3a037c06f012a 0x2aca04ac3c5078e))) (q (q (w 0x252080c3c50786 0x1bc45f40958196 0x1c9a02fc05f00df 0xe9c02f857b006a) (w 0x1bc43b80551226 0x15602a89130c0e 0x181c3f5833117c1 0x25402a406f80a2)) (q (w 0x15402f88e880ab 0x17e26589aa80ab 0x1dc24488851035 0x17c486847712ae) (w 0x20143c08101121e 0xf0c1e088030ec6 0xe7c47483a710ee 0x6242c8410f8b56)))) (q (q (q (w 0x24441e383c1021e 0x44e04a810f80aa 0x15fc089824511d1 0x23a2087c055021e) (w 0x43c45f4095812a 0x16442d589e4821f 0x246441d88010f4e 0xf1c1e08319062e)) (q (w 0x44e18880551222 0x16444ab8aaf0bc5 0x200c3d387631542 0xf1c1e183c11002) (w 0x43c48980551222 0x44c0e283ba822f 0x18d413d86af0e7e 0x16ac31984a91036))) (q (q (w 0xf0440087a70b22 0x200c55085e30bf6 0x24440878913078e 0x45c48683c300aa) (w 0x44c14b88fa8227 0x178c2d585fb0c6a 0x200c3d38aa10b22 0xf1c1e183c11002)) (q (w 0x154488810f1226 0x2ba44014055917e 0x402087c3c30782 0x17c080c90f01e2) (w 0x44e45f839f11d2 0x40208bc39f117d 0x15f408b88e905da 0xd72080c2f90226))))) (q (q (q (q (w 0x4040414113812e 0x45c04a4083917e 0x2432041c083012b 0x15448a8083021e) (w 0x6e450c81268107 0xe6447d83a710ee 0x2d3c48c4101917e 0x2a843ee85fb0202)) (q (w 0x40635788030e7e 0x23a443b81b30eed 0xe7c086883b121e 0x22fc151802914ea) (w 0xfbc02888051422 0x32ac40d410d8106 0x43404c808f10ee 0x27b445f8055122a))) (q (q (w 0x20c0288507100a 0x4364ac890c8133 0x2642de8b490e65 0x20c04a857b117e) (w 0x24541e183c1021a 0x404402876500aa 0xe7c1764055812a 0xe8c46a40838af6)) (q (w 0x3ac5e4405580aa 0x2661b88c1a812b 0x14f202ac055117d 0x662075c437131e) (w 0x4f2080c0790296 0x1a4a077c05501de 0x18da086c5d902ea 0x13ac354410f958e)))) (q (w 0xa140da815a822f 0x16445ac864c8237 0x6644b283ba823b 0x1a2432f86ee8247) (w 0x17042d3413d8d16 0xfd42da82df131e 0x338066 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,14161666199),(16,1085487371528036553),(18,16711041113),(19,72846304000435343800713398),(20,977394928861765774),(21,118761148956823),(22,8892371099300633428145),(23,14496686215),(24,209530010150096005081521412084636491548285924710367238),(25,596756922371557330865792041095),(26,16174653495),(27,1058472919515086962),(29,53198971783196262018416775),(30,136903694680245),(37,52174531574135881825911143057186021425),(40,15503917263),(41,539798683504857145659517730962),(42,67),(43,7490242871925884936225),(44,544983937785987104),(47,129207314800754),(48,136904701501644),(49,936862535705043083),(51,4746653355892999837050313785360439),(54,119309226369078),(55,1085496718316396659),(58,136905372786895),(63,1121528812930703441),(65,8671010166566150332530),(66,9150449855604658192552),(68,1040445877024596103),(69,9187564030580252598417),(70,1080977172481114166),(72,1053962173465305238),(74,63228495937586),(76,11584848044704326213661),(77,16175161405),(79,8080196385067437056042),(80,16711647413),(81,96722957958226299228446752),(83,7711585796857854591121),(85,70730646814484620961644594),(93,239478555724302879372056982676053456799775627191435274),(97,127558852616358),(98,72846451394196110498521120),(99,12214255649),(101,371),(102,120408737988662),(104,8892389116448593272946),(105,12214255646),(107,136905372663886),(108,7748434236364347834515),(111,64383048328715367900954771),(112,120410550681714),(113,9150666051479267827827),(116,75264487757631765561573488),(117,71032472504116885889171594),(119,15089589791725851959306),(120,347),(125,14462490561363849658374),(126,287),(128,10551947481160811274251),(129,15839436914),(130,93702598165047054264844328),(131,1085496718316494962),(134,69520318695538267999698986),(135,1085497266796888209),(136,136905372819570),(137,113811198754951),(138,9150670557278186627245),(139,129756936446140),(141,508942495779119121),(142,7505377983706775189520537713655858),(145,19647110820264355939172366),(147,11806461178467179749408),(149,4464621020978478514208),(155,70427898747188300177637512),(157,123615100178952994481725446),(158,511804786755282129721090455014657052999714),(168,2398346975798534291481),(169,8596691693488277028881),(171,124829560228981707861385233),(172,7464543298711831151550780046180406),(173,35737886392352),(178,537328847096122236276697055372),(180,30226244894692669781499910),(183,132505849405495),(185,8043708259925788049435),(186,8634112159971199967296),(187,539798683504857145659517665418),(189,8892389113699881304244),(191,321),(196,359),(198,127007485812883),(201,614089290961820442122248937536),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,10551893411576601034759),(207,589433529093262897542433812401564720250903),(210,11437499272096421175334),(211,65893320177534707198853134),(213,10551785325185745502233),(214,11806208973589243486237),(221,353),(222,33801217360022313011377338762068873468206637219874),(223,276899573906752815849960767651231372273272173514473504),(227,1062978720179503218),(228,120410079911963),(232,35738154893360),(238,98967590600871),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,8670987648569691291822),(243,14905419600110310195234),(247,7084387426824400338976),(248,8633940996796946661425),(250,8855301948774091194429),(254,1324087979945549830),(255,1324114368224616454),(257,1058472916629209118),(259,127008761045127),(261,62129386946608),(262,1035927981128999046),(264,66526628151328),(267,32989308600346),(269,7870367244415686452791706793541649),(271,1612345298024603689),(273,1121528809910419486),(274,1589806406348177440),(276,4868293345967603203088656224075916),(285,1342130966025822218),(288,289712427268387664956875931682),(292,8892389103253648261258),(293,1085481322133446801),(294,1085473075192119329),(301,8043600154838469697559),(302,127008157278374),(303,7564079388915934544008),(308,9187564034978701901902),(310,71335294263840300300902575),(312,819754099772031030),(315,18777373909228658977793527541726986272),(324,277328793864097631546246447120),(328,810745251450986635),(333,66526359715872),(334,8892168412026620747834),(335,10604445729),(337,127007485771918),(339,544971292731113504),(346,2028404386284037923462673126735878),(350,299615948062349129858532524064),(351,1121528812930728141),(352,247615513354708236595070492701),(353,39216647955993635042601702099306913932),(355,1058466322915647630),(356,99517816004722),(357,74962256311735308865028210),(358,124257096065138),(359,124257364500594),(361,819754100241612915),(368,4868357723079779336615812139311130),(370,126034796609696959604080660),(371,1414190210337841178),(373,3547447),(374,1017933924792713330),(375,14026473504),(376,7969808679346279465096),(387,129207784661197),(388,1121528264047395029),(390,124259109650546),(391,119311173279886),(399,136354006147224),(403,2028399433919380983149711151349784),(404,9187564043223428407410),(405,57491443542417847953778846112267059206),(406,65288746528717261354746001),(407,1116998272919207993),(409,9187577553474769535182),(410,8043618172539943247899),(412,810742502202146832),(413,29922832695026112912244742),(418,3449203),(423,109412029908202684592807978),(426,14698078355),(428,1121525514999611506),(430,113809520967815),(431,123615100291544634567647238),(432,1639371844329545772),(433,8560262128886417915934),(435,123616834470152191827386402),(443,136355616759923),(444,247606446115881701997610811420),(446,132504909906065),(457,7084401006901038776476),(459,1499200),(466,15638012054),(473,1751932143837470730),(476,1441187618913386528),(477,1441187618644951072),(486,1085497817022742734),(496,1468216364308684806),(497,1468229558448218118),(499,8523382166934332694682),(500,1121528813870399654),(505,1040445326933483655),(510,891425031574052344718489354278),(517,1049465171511754958),(523,129207314874482),(524,9150512907648506642489),(527,297137347494716231541116469282),(528,3357573164031870754841),(530,65289410557456870878118033),(534,12175328513094859710474),(535,12175328519691929477130),(546,35737819283481),(553,1639371844329496620),(555,1630361895557537869),(568,12322906976431257542726),(569,1504246261309063182),(570,1504246261309030414),(585,517972787932479526),(587,3408064),(594,8707921672962785812686),(598,9003069568795484455112),(605,1522266157712302098),(606,1522279351851835410),(608,14295916658),(610,9187577559522083487950),(613,14698569842),(615,14161174642),(617,981901281160478835),(619,886437612163876186140134916160),(623,113652751966364216383176756),(631,136904701657289),(640,36574175408367542557081632),(645,16617155269953007911884985071055224838),(647,1121528813870227632),(649,297135835857880420980431011864),(652,136905372278937),(655,1058472920589369458),(660,199018785882147),(664,1085497266461343889),(665,1558296054712582170),(666,1558295504352788506),(667,8338874179505261527154),(673,6174670880),(680,827018908498869183998549639238),(681,409875946682949654),(682,1585333594590093344),(683,1288061931101593622),(684,117112015798416),(685,12765628834200420605963),(686,129206643695786),(689,1058466322848489614),(690,856755455849084218238610710554),(691,132505379938511),(693,193520221224992),(694,193520221159456),(695,193519952724000),(698,194620672491619),(699,194621209395299),(701,129208120270962),(702,15705358563),(703,15436898419),(704,15705333875),(714,132505044336841),(715,117570471193471488694116358),(717,13490135175),(721,596757225156504630926211858614),(724,62870636662092568835793031),(727,1657386792527913033),(730,127008089751687),(741,16616952421097869300463539164922773535),(742,14698496147),(743,9187559539075454533801),(745,1080992019109970070),(746,9150670557827942711496),(747,66527433523256),(750,136905037021384),(752,500915750973232424705161973518060919259202),(758,409860003831472142),(759,15772434605),(762,1085496717511106767),(769,32947139713123221101887532),(770,1639371844329504812),(780,16376045725),(783,72845344589573134576918664),(785,1657386792527921232),(786,1657386792527921200),(787,1657386792527724592),(788,1657386792259289136),(790,8892371094353166696562),(791,16712040629),(797,1121523315305160857),(798,1117025214511390835),(807,134705409843314),(808,12765628834200420999194),(809,5903665253401217884300),(811,134154512908402),(812,124258908258418),(817,33853944681719847509622818),(818,792347518684199853932508037176),(819,16712114290),(820,9187564043225643262066),(822,16443416690),(823,16443154546),(827,1121523315976560841),(828,1117027411990839411),(834,1693419988130267224),(835,1693419988130267192),(836,1693419988130136120),(837,1693419987324829752),(838,13872496542763149099064),(839,1085496717309812934),(840,9187577554025263595730),(841,58830449360938),(843,1121530463808970936),(846,1585329197415661585),(854,8634058125027579117706),(855,432),(856,544997684231733304),(857,24181431311140196295327758),(858,62128313196576),(859,131955691233486),(860,34155991687204313848217632),(861,279804675381591002585202180125),(862,14351864145614343323654),(863,8006805772276635861106),(864,14499438098204019736582),(865,1585329197147611168),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3449143),(871,537328848756432790100636803217),(872,120410617389203),(873,3547451),(874,114363102060679),(876,193138594659002634868287946758),(877,1121520564512931954),(878,3186967),(879,104576326593708772664172570),(880,3514649),(881,11806461178465904492561),(882,1035943376841785478),(884,3383583),(888,132506923450569),(889,871584747920597225228837797920),(890,14499591230488700059682),(891,32040223802813787805122570),(893,14499591248083033849922),(894,3187043),(896,3186983),(900,63779392733266),(901,1058460275534078091),(903,105563720646689),(906,129207784546474),(907,13355924648406880313355),(908,3187015),(911,707150362641645626),(912,124259512238194),(913,1000285777286429109445917474850),(914,30790016974870),(915,8707921672960638042284),(916,3383611),(917,3416379),(920,247606446115877198397983440924),(923,108208048433055081740124230),(927,3547457),(928,3219787),(929,1193225992035504769351963476334033625973735442),(930,481935193277063238),(931,14647165200672710262850),(932,3285353),(933,14942313105852063088706),(934,15052993570294320398402),(937,3318099),(940,3318109),(943,3383631),(946,3514703),(947,6491138615640113003696900110884896),(950,3187027),(952,711649014735487006),(954,864775251229229120),(956,56826413324833400894414988),(958,13208413748962376736809),(959,8855419042361449373723),(960,3514715),(961,1040445322906624081),(963,247616118703174372530829410332),(967,916146359274931756155043266610),(970,120407060537458),(971,409845160357371918),(972,1080944184179867760),(977,1058459725644046478),(978,2271899778879121177442568313651206),(979,3449191),(980,1103501769634365555),(981,9187460449436949430387),(983,1116972981198831736),(987,3416427),(988,13651563455843972562967),(989,3246987262537337356310),(990,9150449853955188408377),(991,72542633438249964670287902),(998,1035946675645563080),(999,1998909),(1000,10551803340134145040406),(1003,3416435),(1004,517946396431958042),(1005,1121528814138654798),(1007,58034933307062961994530849),(1009,120410215104712),(1011,1012669107979486760398422941730),(1013,132506923507916),(1015,9135121246392914320891094153031535434934031302662),(1016,127007486197902),(1020,11806208973589243494429),(1021,34458075586179676921987090),(1023,50032946708506),(1024,420),(1025,424),(1026,428),(1029,13577348635934797389872),(1032,5050894460773731803735194545209366),(1044,579425458704447166655320440862),(1048,856725236208822013031818412063),(1049,58035080966602087740874785),(1059,720662261975318555),(1063,111229698818183583326920775),(1064,313091682872998208164800610350533086134406),(1075,936862535235526801),(1078,986402131606364295),(1079,1116979579207753758),(1095,819735405792378934),(1097,837749804301860922),(1099,14698586266),(1101,132506923376816),(1103,8080601732130087682126),(1105,981864992377716826),(1107,1053947876525031457),(1113,120405583872089),(1115,120406120915058),(1117,127008761307302),(1120,128657559011467),(1121,12765561280205473407007),(1122,8855274911783164182555),(1123,1504264403250921486),(1124,1657386792527921231),(1125,7084369466306188484638),(1126,277330306866190676790396420130),(1127,16643981342),(1137,116562125267079),(1147,1067469673812541582),(1156,856711332602670283501880361034),(1163,8043618171432042995739),(1170,1121528812863611072),(1176,104576031409769848825667615),(1181,8043618172539877081231),(1184,1053962173398212751),(1187,50582836731921),(1189,7084396487906167980065),(1191,1116998271308333089),(1193,837768498281513018),(1194,15168348274),(1195,1504246261309063238),(1196,1504264403250921542),(1197,9150449851754554531870),(1198,196819561537571),(1200,9150666030035837517881),(1201,3383655),(1204,9187577558973267247304),(1205,1117024659184681049),(1206,10551947470165694996502),(1207,708176663915671796788658446358),(1209,810742502202261534),(1210,932357836364963985),(1211,8892375595203612434608),(1212,3449209),(1214,9150666037728257966112),(1215,864790096045736000),(1216,1058472919313989746),(1217,118757658902675),(1218,14564294809),(1219,1058473471284396146),(1220,1585315452715278367),(1221,72846414748459278496555184),(1222,8486484160886587252763),(1226,3088695),(1227,129207784300717),(1228,66528238829624),(1229,131955220938833),(1230,5906235424),(1231,3246987262537337356302),(1232,1117012564556595289),(1233,837755298839748666),(1234,3481959),(1235,15772262588),(1236,544999334170386520),(1241,7969700589106529181832),(1242,7526992244335807979656),(1243,116562259992721),(1245,3547423),(1246,1080983767806247005),(1247,8855301932278463569979),(1248,1288108112200589337),(1249,105564860842038),(1250,112163474841735),(1251,10551947470165694996494),(1252,10551947473466041819150),(1253,132506923630768),(1254,1080977173152145472),(1255,124523824041323385426673696),(1256,842271545871089778),(1257,11437526296992653131814),(1258,14027399318),(1259,72846340956976084891861126),(1260,1288059732078305294),(1261,1080966170586767418),(1262,117108525703282),(1263,2629947),(1264,132506923630800),(1265,1035941174060408946),(1266,136904768422041),(1267,136903291977842),(1268,132506923581642),(1270,3514721),(1272,10551893412126692425745),(1274,886437612163849164542370693178),(1275,72542633438249964938723358),(1276,792356587177400500631468638240),(1277,869282699550032012),(1279,136903694557298),(1280,864771402066083904),(1281,127007553347786),(1282,1504253408134668358),(1283,986404880519848090),(1284,8634058098081557733406),(1285,3383607),(1286,2547999),(1287,8634112154473641828406),(1288,3514655),(1289,136905573728409),(1290,14315123807345938333762),(1291,136903694680178),(1293,15839469781),(1295,1062978720179241074),(1297,3416411),(1298,114363102470286),(1299,136904768684146),(1300,7600923335263932358715),(1301,8043645190834743615543),(1302,1085494517078286505),(1304,8043618185727237677083),(1305,1085496718316134569),(1306,13208413754460270542886),(1307,1085466478122352670),(1308,8633787858466026315806),(1310,120410080518283),(1311,129207314391179),(1312,14295441555),(1313,132505111175335),(1314,7261360160768999016160686343028808),(1315,17594266599438),(1316,16711876722),(1317,1058472916428152946),(1318,15772237997),(1322,3039543),(1323,113813010628743),(1324,65289669010057027776749704),(1326,1630361895557636173),(1328,1585329197416046624),(1329,1080977172481056822),(1330,117108257243250),(1332,65889888668765151050661916),(1333,9150639008432972570679),(1334,8892141388778314014750),(1336,129207784136843),(1339,8892393606303452627088),(1340,14027432124),(1341,8634112156672665083962),(1342,12064621012759039246370),(1343,132506923581610),(1344,16175161525),(1345,1933429),(1346,8892389113697934983342),(1347,16376537323),(1349,18438295717155610491609113),(1352,111830102944390724457275474),(1354,8080619762471717273746),(1357,1540213),(1361,1933493),(1362,11585073225236054728730),(1363,16711876789),(1364,134156593750204),(1365,1540205),(1366,986403231184846962),(1370,1585329197147226129),(1371,16711852220),(1372,981904029939548275),(1373,1080959577744744497),(1374,14564335804),(1375,98967590625448),(1376,118761148981398),(1377,16174653597),(1379,132505379938449),(1380,116562125750471),(1381,120411019985010),(1384,1121528813869990002),(1385,569518312498392242719450267763),(1386,129207314784410),(1387,1058466322915647686),(1388,136905573990569),(1389,14094508182),(1390,1080950779504238625),(1391,614091105900292572029103235270),(1392,14698496114),(1394,6174736416),(1395,50583642456090),(1397,2028466290842674116885172300431366),(1399,1099007517198532722),(1400,1053962723422486732),(1401,106394327428013047157358624),(1402,7505387856700126030729720984199195),(1403,6715317436811363737627),(1404,1121523315976298665),(1406,1121528813870252208),(1407,413),(1408,127007687565462),(1409,9187564043223227007144),(1410,32438948806682),(1411,5030631863957386563715866889134251),(1412,6936696433977169420427),(1413,65288783476248604570755208),(1414,129207784562893),(1415,113812742193227),(1416,118760544854169),(1417,1121516167875862643),(1418,1062978718636040331),(1420,8523413689381267292328),(1421,13208386729564038815782),(1422,129207314800794),(1424,35738154893343),(1425,69521278336081311319507059),(1426,136904768422002),(1427,1040448076048302222),(1428,409860003831472150),(1429,1058466322915647623),(1432,1116991675178483832),(1433,94904698711896048877920306),(1436,856725237389638869256136818714),(1437,13355924648408021327914),(1439,289712427268365160154757873716),(1440,1630431714076123171),(1441,13208413754460270772294),(1443,1117027409843110003),(1444,1040455772629491847),(1445,1121530463808970968),(1446,409868250168680467),(1447,16712040562),(1449,124806650757288),(1450,129207314825421),(1451,292766964819165209),(1456,9150539939143084458167),(1457,981903480251269235),(1459,19647221536770239666315286),(1460,11437499272096421175318),(1462,132502963167313),(1463,136903694655641),(1464,927840490828922958),(1465,14698102898),(1466,9002984002601855721625),(1467,8707921672962785788108),(1468,94018513068170),(1470,1040451375187173491),(1471,16174915772),(1472,14496194583),(1473,132505379864764),(1474,7505387883296789250697935456788507),(1475,9187311814154826997899),(1480,1666466566462398514),(1481,827030392408090240864179445777),(1482,14315123812294747291714),(1483,16711647346),(1484,1058470171944280203),(1486,14698102859),(1487,7600878292668978028559),(1488,17594266632214),(1489,8670956117324985655441),(1490,252569993078367505851036745734),(1491,127558852821199),(1492,9150512881256066441231),(1493,517973337956999210),(1494,74960116142554318387806238),(1496,136902889373877),(1497,129207314800787),(1498,14497136663),(1499,1666466560019808338),(1500,36573695793020527335497734),(1501,8892389113699881304268),(1503,136355281272947),(1504,1085496717980852429),(1505,117570471175457090184601610),(1506,136904701452438),(1507,15772000413),(1508,416),(1509,129206509478058),(1510,136903896277106),(1511,981903479915749491),(1512,1085496717511073962),(1514,1824007332746125330),(1515,134156526633164),(1516,1121528264315805900),(1517,792729752825872427),(1518,14698496027),(1519,1085496718316142761),(1520,136355281313907),(1521,32989308665882),(1522,1121525515335155826),(1523,11806208971389213605905),(1524,931005871798895159290219675704),(1526,2292159898610926715681485860773922),(1527,792729752825061391),(1528,130306826453197),(1529,35738154893344),(1530,100957333674368742474727496),(1531,517946946456313882),(1532,981886983817895994),(1533,103908211359776),(1534,35738154827808),(1535,901329760518984575619112189995),(1536,1558295504352665629),(1537,111838108835827811588194388),(1538,112443752355270242096021554),(1539,127008090169494),(1540,124255217016946),(1541,10884029392041627942946),(1543,1085496717980950733),(1545,16711885004),(1547,8338901214297434013810),(1552,1585317101915709472),(1553,1666456664415027250),(1554,13651113095329265180691),(1555,132506655146185),(1556,17044175241230),(1557,13872496542763753201720),(1559,4206317070399232958482),(1560,16644497528),(1562,132507057684680),(1563,14295728242),(1564,503637843795665278203456558679590902759458),(1565,136903761952921),(1566,114363102224523),(1567,11843327641718031310870),(1568,104579868404599722252656671),(1569,9187559539076260004040),(1570,108203325485551235583762470),(1571,9187564034978970435768),(1572,549957784193497929607120731413282958934050),(1573,18777373906753987825042385469863903264),(1574,1121528264315732168),(1575,579425458704555253046377447483),(1577,8855364999164310536224),(1578,1085497268072161425),(1579,517946396499173398),(1581,127558852354183),(1582,14955417426364607916704153666395979791),(1584,1121523314097250473),(1585,1062978719373934731),(1589,15052993575241854238749),(1591,779210707002671249),(1593,7563885732483294199953),(1595,1085494517749383337),(1596,62871780292669494613074056),(1599,16175161532),(1601,74960116241692341310070841),(1602,103915124400186),(1603,1080962878159519856),(1605,122407096840672632358789126),(1606,105563720744993),(1607,981890282352779328),(1608,1121528813870252237),(1609,981871590654828571),(1611,111829881506892948152139803),(1615,7084400999203316408384),(1616,1116994972370542650),(1621,1585329197147217937),(1624,927825093705998360),(1626,8670987639219748421766),(1627,105563720712225),(1628,851274898848587923),(1629,48362825755862776908226697),(1630,14094090329),(1631,183),(1632,86871888109601),(1633,927847086958428193),(1634,1035933478015516705),(1635,7084261373319203307553),(1637,203417369329699),(1638,9150670554528199868616),(1639,132506923581613),(1640,1085496717980680366),(1643,159),(1649,981890282486972449),(1652,193),(1653,1080983771161509969),(1656,7969714102104837218440),(1657,1080977170870444062),(1659,475421871420022898149662179361),(1662,127008089776263),(1664,187),(1670,1040451924406165709),(1672,96768433111182),(1676,1121528813870317781),(1681,10551803340134145040398),(1685,1040451924338589843),(1687,1121528813870252205),(1697,1058460275400327308),(1700,1085462078800461854),(1702,16174686381),(1708,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf620a1c48b0ad9 0x17340b8414f897e 0x25541ec41558a7e 0x68626781de82d7) (w 0x1a7206fc4c301bd 0x9da0d1c1c5044a 0x15240d8c0550762 0x6d613f828306f2)) (q (w 0x1542a38545167d 0x2b2c183851e8383 0x147c60341c58af6 0x16d40d041cb87b2) (w 0xd6c54241a189fe 0xd6416586070d4e 0x147c4c087150412 0x16d41fa8207006e))) (q (q (w 0x2afa01bc57b000e 0x278458387270402 0x1ef434641d38b3a 0x1d7c4bc83510aa2) (w 0x1e6c3c887930da6 0x269c4cd836b0ade 0x2c638a82330162 0x7661e98ccf160d)) (q (w 0x4bc0d482750161 0x170c117822b045a 0x7643938abf0732 0x196c0e989870b56) (w 0xaac16480c907b6 0xb3432c850515de 0xc7c28384cf059e 0x10ec5a781a103be)))) (q (q (q (w 0x107422d843308be 0xf4c38a860d038e 0x15ec4aa81c50396 0x130427f4037806e) (w 0x32607682a28163 0x16c42c883fb0d09 0x4045e18b94825f 0x26745728a11091a)) (q (w 0x1d120d0c055100a 0x1542af8b9507f6 0x5ee540817a838b 0x65a0e5cb9712c1) (w 0x30a0e9c301141a 0x26dc38540c3874a 0x77e56e890683b3 0x7a6028851d01c5))) (q (q (w 0x316a0f5c295120d 0x6bc44141ed8b8e 0x2d54609420990ca 0x241c0fa8bf2841f) (w 0x89417e8be2844b 0x8960fa88f51742 0x33a400083a311c2 0x824441816d0272)) (q (w 0x279a0b3c16702be 0x133429e40cf819e 0x30fc3fc416782ce 0x82665d89b282db) (w 0x23d43bf82b703a5 0x108c5ff8b3a8457 0xb6c20081c0845b 0x1e44344868b0ad6))))) (q (q (q (q (w 0x74c37686e912f2 0x23d2117c1970f76 0xaac4e882e306a6 0x196c20086570382) (w 0x1e44344868b0ade 0x1bb4374872b12f2 0x24e400680090dd6 0x59c497894d099e)) (q (w 0x404039849e8013 0x2e543a38bc30ed6 0x175a0e0c0550a8a 0x22b42b781c10802) (w 0x6ec226892f1272 0x13fc4c280090332 0x3cc42284cf01da 0x59c497894d045e))) (q (q (w 0x238466b88831272 0x11944c24009997e 0x3fc0e784ff02ee 0xe343538845072a) (w 0x26f40048961063a 0x335c0b3800d15ca 0x32fc4a684cf11c2 0x209c03589fa8013)) (q (w 0x3fc27f8985036e 0x6cc42280dd099e 0x6e448381af10ca 0x240d48cd71106) (w 0x6de07f84fe8013 0x133c004850712d6 0x141c06784fe8013 0x241a067c009099e)))) (q (q (q (w 0x2e5c1b5838d02a2 0x6ee079855310ca 0x6ec422851d036d 0x23842678009019e) (w 0x220c0b3892f197e 0x133c06c400999ae 0x1602a8004819f 0x1b2206cc0550d8d)) (q (w 0x1542f041cf80aa 0x8c602a8786845f 0x1d2a11cc0550e8d 0x15450a424580aa) (w 0x9de02a874c84cb 0x1af213ec0550df5 0x154360428180aa 0xa5e02a835e852b))) (q (q (w 0x2f0a09dc0550275 0x15415a42a980aa 0xab602a85968557 0x31aa15ac0550c05) (w 0x15462e42b980aa 0xb3602a8c8a8593 0x1aea15ec0550579 0x1543d242cf80aa)) (q (w 0xb5e02a874285a3 0x2ea16dc0550fdd 0x1542e540bb80aa 0xba602a851285bf) (w 0x1b62160c0550581 0x1545f642f380aa 0xbfe02a8b9485ef 0x312a185c0550a15)))))) (q (q (q (q (q (w 0x154018431f80aa 0x15604987988063 0x245a125c39f0495 0x64419a432582f2) (w 0x6be0d782c08663 0x1a9a160c13f042d 0x12fc47b8aa310a2 0xe640b1839f0a72)) (q (w 0x10fc3f88cbf00ba 0x234a003c093000e 0x14fa049c8e717ee 0x1e000843f000e) (w 0x78c0038bb31969 0x99219ac5cd000e 0x62458d433f8502 0x182458a82488313))) (q (q (w 0x109c38b42498942 0x36c15882e48683 0x1bd41b683210cc2 0x7f4381829504fa) (w 0xaa41d3888281b7 0x24e447a836d0d8a 0xe43cc41fd915a 0x734099813501ba)) (q (w 0x2f8c17e8ba08563 0x26941a281bc85cb 0x20040ad857306de 0x25141538bfd1006) (w 0x8aa190c8ad1272 0x8aa1a1c31701e6 0x11c37b43538192 0x2f8c3ec85ed06de)))) (q (q (q (w 0xd661898315056e 0xbac11b876705b5 0x1abc3ec85ed0e6a 0x24fc190835b95fe) (w 0xd7e4a288ad1272 0x7a4491835b05bd 0x2514456893906be 0xdbc5f9435b8b02)) (q (w 0xd0c422892f06b6 0x23d43bf822b01ee 0x1dfc5fb88f486b7 0x1cc158882686cb) (w 0x3b4154851d0086 0x3f44568199032e 0xc544b086c501fb 0xbe445689390622))) (q (q (w 0xdb41a188450efe 0xd941d581f506de 0x1dfc07e42b191ea 0x7d449c88ad0d8a) (w 0xe065e3835a81fb 0xcdc19e8c87172e 0x241c0fa836b01fa 0x21141a18b9681fb)) (q (w 0x3f61b5890701fa 0x15bc00b814b0061 0x47c0cb89d90ad6 0x6cc3708a1113da) (w 0x27fc2e9401781e6 0xa043624031944e 0x2cac21e8334823f 0x6ce14c81ea8297))))) (q (q (q (q (w 0x21ca0f5c08719ed 0x272a19bc8e70372 0xe3c05343858532 0x331a053cc8d1066) (w 0x6a405985a900ca 0x1c3c0f58c8d196e 0x146433a8b0283d7 0x4dc4e543899696)) (q (w 0x187c07381378fd6 0x32dc387803f191a 0x7aa1c5c2930352 0x4da0f5c70f158e) (w 0x187c1c581eb01ba 0x1c3c65b8c8d007e 0x318a09bc1a90526 0x356447041eb848e))) (q (q (w 0x141c2d583628717 0x1ad410589cf0622 0x107a1b1caff02b6 0xeec36182dd080a) (w 0xe3639a87910772 0xc7618e80f303a5 0xc721cac04705e5 0x277c093431d856e)) (q (w 0xaa417f4399954a 0x12dc286833e8737 0x15ac2b6844f0092 0x27b40cc88c31802) (w 0xe7e2a48a110f02 0x12e413b8429039d 0x2b9c3ff85330032 0x1e040a087971742)))) (q (q (q (w 0xd9c13b4141900a 0x11cc2288542874f 0xeae40287650916 0xcaa1d8c2a118ed) (w 0xe32195c19900f6 0xed6314862704b2 0xede47f814d11cd 0x2e840cc81c10655)) (q (w 0xfec14082fe8383 0x14ac4ab8473003a 0x3ea195c101028e 0x142413240fb852a) (w 0x284408082a90342 0x123c0e043bd900a 0x1e04508848b091a 0x84c14441c1900a))) (q (q (w 0xa9c4e9836d06de 0xa2c3874289824e 0xe4178428b851a 0x3fc54a428d8212) (w 0x2dba1dfc4cb1596 0xa402843c18a3a 0x10e429f40298546 0xf1657f87ca8787)) (q (w 0x2d605a84630159 0x2962078c0f11671 0x1a41ec800b07da 0xbc05743c780d6) (w 0x33a438781a90072 0x335c6748cb719ae 0xa7e66b829e8793 0x4d409880e7078d))))))) (q (q (q (q (q (q (w 0x4243878039051a 0x33a40d483c9053e 0x335c6748c8d19ae 0x2bc0438000878f) (w 0x261403581a90072 0xf1c674870f191a 0x335c6748cb719ae 0xf1e674870e810f)) (q (w 0xe465b43c999ae 0xe666b8ce90792 0x89c005826114f1 0xf6405a828d026a) (w 0x4c4073802f0b36 0x323465b80390212 0x6a4674870f010e 0x1184350402f99ae))) (q (q (w 0x21c65b802f130a 0x1a1201ccce919ae 0x16942d58aff0fda 0x14744a78507040a) (w 0x335c6748cb7005e 0x33141fa85050c9e 0x19e41c8800b1352 0x323401c865b05ea)) (q (w 0x14744a785070212 0xbc28b8ac703be 0x335c043870f196e 0x21c4c28a7919d2) (w 0x33a466b8cb7005e 0x13340af853a8017 0x323426686d0805f 0x28f4663403999d2)))) (q (q (q (w 0x33a4646800b0072 0x2d61488000810f 0x39c1ec8041015a 0x15c02d843901ca) (w 0x6a401c8cc700ca 0x1c3c6468cb70016 0xe666b808719d2 0x8a202bc9b70905)) (q (w 0x141c028405b8c22 0x42656d83d8810f 0x4cc098803f0109 0x2fdc1d78c56810b) (w 0x1ea41eb84ac8263 0x35465d413389a6 0x4cc01b420599e2 0xe441c7800e8267))) (q (q (w 0x1d8451189090453 0x4cc45384710846 0xcb41028cc700ca 0x12240d484b509e6) (w 0xe4671870f191a 0x2c1fb83db1986 0x335c65b810b080e 0x12243a2413399d2)) (q (w 0xf6c661803919c6 0xda130ccd719d2 0x118413088a717c2 0x4cc27f89850a3a) (w 0x335c6748cb70216 0x4ce203800b07ee 0xf64257860b0711 0x2d4c252426188c2))))) (q (q (q (q (w 0x2dbc1308bc70c76 0xea41c286b684c3 0x12942bd8599177e 0xf6c3a288a704c2) (w 0xfdc6718cc30912 0x323438784070016 0xe466b8ce9196e 0x118430384ae84c3)) (q (w 0x1d144538261051b 0x330c24483db0266 0x33a466b803919c6 0x325c4ab4261880e) (w 0x20043ec8765068a 0x26142ae8233100a 0x15c42bd82b704c2 0x1d14453828d094a))) (q (q (w 0x101c1fb8133018e 0x32dc244800b07b6 0x330c01c8ce3066e 0x2662099ccd719d2) (w 0x31a130c3191506 0x141c130828d997e 0x2614230851d129e 0x98666b8ce9196e)) (q (w 0x4c217ac4c109f5 0x6a428180ed108e 0x3442098c0e705ea 0x24ec02e81d104f6) (w 0xbd6029818706d6 0x2d405680810751 0x6a417a80e50242 0x1c3c6468065196e)))) (q (q (q (w 0x253c18c830303ee 0x1abc17580c701da 0x2a45c38b0a85eb 0x287c45340a98522) (w 0x14d413c8423041a 0x61c230813900ba 0xfc0208121095e 0x6a404080a9015a)) (q (w 0x32340328cc3196e 0x292417a40a98e1e 0x2c6638cb71622 0x335c1308b630a06) (w 0x4c401c813319d2 0x32340058cc700ca 0x2c4406383370e1e 0x335c65b813304c2))) (q (q (w 0x3fc28140ad99d2 0x32dc0998261015a 0x61a056cce919ae 0x6a467880a51306) (w 0x24a098c0dd01fe 0x1d144534133872e 0xfdc0998a4b041b 0x338c244800b07b6)) (q (w 0x21d401c83b71986 0xdac0c3851b015a 0x6a44c28463031e 0x33a46468cb701ba) (w 0x61c06a850519ae 0x374098898508c6 0x323465b81a901fe 0x4c666b8ce90e1e)))))) (q (q (q (q (q (w 0x14c35580e50cf1 0x2ae45b0809306d6 0xe41db8c8d0352 0x32dc28e851b10ea) (w 0x1f7a130cce919ae 0x394096893b016a 0x32dc0d480531296 0x4b63878c8d00ca)) (q (w 0xaaa078c2cb01e1 0xbf4508824f033a 0x2f8c10b820b0432 0x16b435880c7100a) (w 0x6764a78cc5197e 0x403880a70fbd 0x3b409481251852 0x67407884b50a0a))) (q (q (w 0x1224130812d06d6 0xe41db8901066e 0x2b4563890710ea 0x331c03280431986) (w 0x1c3c646800b0262 0x118428e851b0a0e 0x33a466b8cb7130a 0x3c60e3820c814f)) (q (w 0x229c00082470ab9 0x261405383db0e8a 0xe46718cb70912 0x335c0988cc71986) (w 0xc12053cce90016 0xb7417586f7042a 0x315c12886af0e8a 0x31c04982b70fb2)))) (q (q (q (w 0x134c27f80ed0216 0x21d401c83b71202 0x11840788ce919ae 0x101c1fb83d908b6) (w 0xcdc65b848907b6 0x2b401c8cc319c6 0x335c0988cc70086 0x3c60538ce90016)) (q (w 0x15ec123841d0bf1 0x1e0459c85350002 0xe41db8ce3100a 0x4c466380ad10ea) (w 0x12d46748cd70016 0x49607880a709f6 0x17e44a7857109ad 0x91c20e846f0152))) (q (q (w 0x1e9c59c85350002 0x20144008c290f02 0x13ec07684b5024a 0xe41db8ce30a06) (w 0x2b43878ac710ea 0x2c0988cc71986 0x32dc05380f11622 0x3c45b18ce919ae)) (q (w 0x1f7a053c039014e 0x24ec114803f0542 0x32dc0d48053030e 0x2c66380650072) (w 0x33a466b870f191a 0x323465b80e71482 0xf5c2578cd719d2 0x3232053c0a707aa))))) (q (q (q (q (w 0x1c3c65b89b713ba 0x2a667480a719ae 0x14c0c780a51369 0x2a465f809306d6) (w 0xe40d48875076e 0x128c64689b701ce 0x335c0538cb70e1e 0x4c04240a599d2)) (q (w 0x17ec32d86ab16ea 0x1f2c3f686231856 0x32fc4ad85ad15fe 0x39c38781a9129e) (w 0x77c0dc8c8d196e 0x33a40288309198a 0x12a44db8985014a 0x33a465b870f0946))) (q (q (w 0x216053848919ae 0xf62052c08f0001 0x331c0598a4100d6 0x2c0d48c3d04d6) (w 0xf1c0478ce9191a 0x133c0318cc6814f 0x15cc1868c1707b2 0x18942fd85f3114e)) (q (w 0xe8c053827904f6 0x28d45a181f70ae2 0xf6c12581df0b5a 0x1f2c005808f090a) (w 0xf1c40087a715fe 0x335c662894f010a 0x32fc1d440a799d2 0x29e0538ce919ae)))) (q (q (q (w 0x10463c89b5198d 0x6a464680a707a6 0x2141e3800b19d2 0x32e40bb40a799ae) (w 0x2bc059803f0516 0x18c6638001011e 0x1ac01c800b0352 0xf1c28d851707b2)) (q (w 0x33a40538c8d010a 0x335c6748cb719ae 0x1974365827680c7 0xadc3be86490cbe) (w 0xf6c1ee8b11018e 0x15cc2fe85ff1686 0x20043d385ad12ba 0x81427e40a78b0e))) (q (q (w 0xf4c6638b7907ee 0x17c45bb85f30876 0x1c3c646800b0352 0x29c2f140a999d2) (w 0x2322053c5730846 0x29c45380a90bf6 0x253c671857f0b5a 0x1f5c3db8aff0f96)) (q (w 0xcdc6618cc5092e 0x335c031829f19d2 0x335c67481df0072 0x2efc1ea85d4814f) (w 0x15cc21185e30bf6 0x15fc1bb8bbb114e 0x331424b87b719c6 0xa4405940a99986)))))))) (q (q (q (q (q (q (q (w 0x119c1c789410896 0x178c2fd80010586 0x6a445385730846 0x1c3c0358cc319c6) (w 0x18345df40ad991a 0x29c28b8985015a 0x331424b87b70152 0x21466b803919d2)) (q (w 0x278a053c29f00c6 0x10ec6a140a981fe 0x256c13d81d0815b 0xdac09c8cbf0d9e) (w 0x24c4484853510ea 0x261405688a70846 0x19440287810352 0x3a056cce90e1e))) (q (q (w 0xbc4113893b18de 0x103409a80b7015e 0x12d4056850307ee 0xcdc04281a90dca) (w 0x194661803919c6 0x18c14f80a9198e 0x1c3c0538c8d0016 0x2da056cce919ae)) (q (w 0x39405ac121016a 0xfc11440f180ca 0x63c49d8125815e 0x2b40788129830e) (w 0x6a43878cc700ca 0x33a464680850016 0x29c054803919ae 0x2792031c063053e)))) (q (q (q (w 0x315c18887ab0816 0x2c8c076810b018e 0x2b4a053c51d0016 0x37452086e5084a) (w 0x323400580a701fe 0x33a465b851d0e1e 0xf6406a8c72814f 0x3fc06e8a4109fe)) (q (w 0x1ea41ed87368153 0x14a056c4ff0a06 0x1e9c05681210452 0x229c01f85731002) (w 0x2a4663870b18f2 0x323400580a71626 0x32dc28e8cc50e1e 0x18c67481a9066e))) (q (q (w 0x292401c8cd7010a 0x33a466b8cb70a3a 0x146c212406380c6 0x178c26c8c2e814f) (w 0x1e043db85330a6a 0x119c2fd8805092e 0x292c453844b0846 0x4e405c800d0b16)) (q (w 0x16a056ccc319c6 0x2fdc06383a3013a 0xdac00581a904ce 0x1e042b2405b99d2) (w 0x119c20e88050eca 0x330c1ed80ad00b6 0x63419b8ce30a0a 0x61c0c7813901aa))))) (q (q (q (q (w 0x6a405383d900d6 0x21466b803919d2 0x18c52080ff001a 0x335c674870f01ba) (w 0x16e66b8ce9191a 0xe404281a90251 0x2c02d8cc700ca 0x33a466b870f191a)) (q (w 0x2140d480b480c7 0x2c02d8cc700ca 0x323403180e50e1e 0x4d204eccd719d2) (w 0x8a401f80b7044e 0x19404281a9013a 0x1c3c005805b198e 0x27666b8ce9191a))) (q (q (w 0x3c1ec82630585 0x2bc059803f0082 0x39c04e894b1276 0x331c032806301ca) (w 0x33a40d48c8d0e1e 0x21466b80390016 0x24ec0b2404180b6 0x32340d4894b031e)) (q (w 0x19401c80850e1e 0x3234005805b198e 0x33a466b80410e1e 0x331c04080008073) (w 0x335c387800b00b6 0x19401c812519d2 0x16c646870f198e 0x335c0058ce90352)))) (q (q (q (w 0x33a466b8cb7010a 0x6a40b08b088073 0x37406740418072 0x2c66389d102ba) (w 0x33a46468cb70072 0x1c3c1c3804080b7 0xe46748c8d00b6 0x3941bf81848083)) (q (w 0xe74169836880b7 0x331c0b0823f00c7 0x7cc03483830ef2 0x32dc01c800b0352) (w 0x104674870f191a 0xe402d806280d3 0x3402083870352 0x33a465b8c8d02c2))) (q (q (w 0x90c000400d8072 0x194a006c039001a 0x6a40068cc702ba 0x323465b80390016) (w 0xb1406f400d99d2 0x109401f83d90022 0x26d40ae80ff01ba 0x1940358cc7130a)) (q (w 0x32343878069001a 0x2c67481a9196e 0x2e01c83a10072 0x141c41e86b51089) (w 0xc44005869b13ca 0x463068b4e801b 0xfe281830f0a09 0x2b9a020c50d045d)))))) (q (q (q (q (q (w 0x8ea02dcba11702 0xdcc031c0d90e1a 0x3d43ec8bf7008e 0x155c691813f01ee) (w 0x2ca461083bc80d3 0x2e82035caff0f22 0x1d942a3832b077a 0x201428682111422)) (q (w 0x22a449086b5091e 0x2064a2800b126e 0x175a042c07b052d 0x15d204ec99d16da) (w 0xde460181a50b1e 0x9143d082b90a8e 0x29e0f386cb0ea6 0x29c15787b90601))) (q (q (w 0x22a454d8687043a 0x1f5c57f87ed126e 0x141c35782eb1792 0x9541b585090a1a) (w 0x188431c8944815b 0x122413d86870b56 0xdac05685431536 0x33a448289f917e6)) (q (w 0x2bfc3f6873505f2 0x7424940ad8cf6 0x3184000401b8036 0x11602280ba803b) (w 0x5ea057c36f0771 0x1cd402240b38af6 0x291c51586e11422 0x23644028aff1742)))) (q (q (q (w 0x116450892911fe 0x2d648381b315f9 0x2da4025c3ad0095 0x1e40a48c28816f) (w 0xc6c0ff8703052a 0xbac15b8b69060a 0x2a044b940bb8d5e 0x1a2c4ca81a4818f)) (q (w 0x9ec04e40cf8b56 0x256c095888281ab 0x267206ec875110e 0xb3c42540df8932) (w 0x19bc1c78aa881cb 0x3c614c810e81cf 0x236207fcc0b0209 0x22344688853035e))) (q (q (w 0x11b4299410b91b6 0xa2443441218a86 0x152415b884d10be 0x1cfc0908c8f17f2) (w 0xe62092c6af05d6 0x23fc499885d06e2 0xe8c085812511da 0x288c508819913e2)) (q (w 0x186c24b88050002 0x4961988191191a 0x152425e893110c5 0x4843b78bf90a8a) (w 0x2d040cc8101000a 0x3d451187b71422 0x2e8424b880501ee 0x42c1988191191a))))) (q (q (q (q (w 0x1cfc1b881268253 0x23b447f893310ba 0x42c05981290d5e 0x4940c88c8d08d2) (w 0x1ec19f410b997e 0xef404e8a470a12 0x23e40ad855504f6 0x308447788910f7a)) (q (w 0xedc0a681471462 0x2014508810113da 0x2b0c5518b52824b 0x4a6303817b1466) (w 0x23e446885550779 0x20144f68c2111de 0x68415481c4825b 0x40449e88e51292))) (q (q (w 0x13fa098c8051422 0x4d603688df1882 0x1f042c1822d126d 0x4d415483bd028f) (w 0x48409681310aaa 0x66408089ed1842 0x2e8407688051422 0x186c09281291682)) (q (w 0x125c3db8a2308d2 0x2e4a085c10b0746 0x4f424881298a0e 0xadc09382550512) (w 0x236416f83190aaa 0x24a447688ff1266 0x162c1d1810b1142 0x27b43b28a110c36)))) (q (q (q (w 0x1abc175873f100a 0x40058aff0fda 0x108c5a682808217 0x40446d88df04ca) (w 0x51a09ec8051422 0x155409e806b0552 0x308409081310a8a 0x2e840808b4113da)) (q (w 0x2014508819900f6 0x4945d0812d028f 0x2d04511861b0746 0x42c05984970f6e) (w 0x2ce005800108d2 0x30dc28183eb1705 0x2741b580ed0a0e 0xc64093827b16ce))) (q (q (w 0x1abc39f88d9054e 0x23fc49988ed197e 0x2cc0c88ce302bb 0x3b401b40b38216) (w 0x32603880c88217 0x23f449380a311ad 0x1abc39f80b300de 0x8dc16d406f997e)) (q (w 0x69407b836f0426 0x17b41cc82a70fb2 0x248446b84191652 0x22744758173124e) (w 0xbac0c888fd123a 0xbbc4c541618d5e 0x1604028802d0a0e 0x2cc65f806f02c2))))))) (q (q (q (q (q (q (w 0x2ca406485ec805b 0x1b8c1b787228193 0x59614080d90436 0x18b44ea83eb004d) (w 0xdac0768c371706 0x235c20c8bf316ce 0x23ac47e802d197e 0x99c50d40278166)) (q (w 0x12842b38abd0d7e 0x1214139898a82ef 0x840688a2d02ee 0x6441d4805107de) (w 0x860168027197e 0x2e9c28381f7019d 0x1604013c0511176 0xc64059891b00de))) (q (q (w 0x32fc46c88ff1266 0x572016c02111da 0x86005802d0042 0x2fcc39282af0369) (w 0x23d428482a7025a 0x23ac47c88d10f7a 0xb6477889118a6 0xa0c037c2a90d89)) (q (w 0x2ca41b7836d008e 0x2f8c58282df0bda 0x22d4472894d056e 0x682059c14d127a) (w 0x14a035c06b0a1a 0x2df405484d309d2 0x8aa029c1cd09fe 0x22b449c896100d6)))) (q (q (q (w 0x2a601080b311c2 0x161433e8c2515d5 0x256466582b51192 0x13fc1ed84b50e8a) (w 0x1ec076827f0a06 0x14043b287cb0fae 0x150c283850d0a12 0x2bfc24b85ed1652)) (q (w 0x2a424786b5100a 0xe6a054c0210166 0xa1409181a300e6 0x14340768053103a) (w 0x20f41b58a290a0e 0xc741cc812b03a6 0x249c46b8419056e 0x2a4491891d113a))) (q (q (w 0x32fc016814d0322 0xdac029402d8042 0x199440f80ed0153 0x141c4d0872517e6) (w 0xadc18c873f050a 0x236435782a70d6a 0x246c4768933125e 0x840c88cbf005a)) (q (w 0xa1424e89ce805b 0x346038899e819f 0x25841a980710bd9 0xb401088e111ea) (w 0x1ef40954123997e 0x141c064815d91f2 0x48c65f802d00a2 0x5de043815c8247))))) (q (q (q (q (w 0x236418c80870255 0x840918933125e 0xb60dc8cbf005a 0x2ca465f806b11a5) (w 0x48e480889511fa 0xa20c2c8e711fe 0x3420c3c5ed00e2 0xa602880290a0e)) (q (w 0x234c18e81871071 0x239c1db88ff197e 0xb4485800b030a 0x3460358b28805b) (w 0x23d44918cbf11c2 0x25344978939115a 0xe3431441878042 0x1f9c13b418f891e))) (q (q (w 0x142416c81b4833b 0x4b41538bf30e4a 0x23e444888ef0d6a 0x4c20d1c7bd11a2) (w 0x202098c8b50216 0x2d0425a813d1262 0x4c42aa803709fe 0x1ffc530850709ba)) (q (w 0x17b403d814d0d6a 0x2bfc3c88b2901da 0x125c3db88050f02 0xb40c38cbf0346) (w 0x156c17940378042 0x3d43fd87811242 0x201408d80190216 0x24742f68b290ffe)))) (q (q (q (w 0x143428488eb113a 0x249c46b84190256 0x32fc0c8803702e6 0x2812016c02d030e) (w 0xdc42818a6907b6 0x141c286850901da 0x150c5b38bf30eca 0xc6447688050d6a)) (q (w 0x24cc46c8ceb006f 0x8465f802d1236 0x5dc47a402d830e 0x20665f802d0042) (w 0x20604080c90059 0xa8a02ac09700a9 0x4076881f011e 0x236418c8b670236))) (q (q (w 0x2044768933125e 0x86010802d197e 0x32401081851215 0x2c01088ff11ce) (w 0x2a1c273853c8043 0xb61bb889b07b2 0xa3c0ad8a811905 0x29dc13d8cbf1466)) (q (w 0x6441d483770c0e 0x1d940944081997e 0x1abc402899d1376 0x312452a8104811f) (w 0x28fc44740c98e0a 0x42e2da84ff099a 0x2a0414e8bdf12a5 0x32fc01088d102de)))))) (q (q (q (q (q (w 0x28cc59841298102 0x4c6472816f0002 0x9c44cb859909f5 0x414c8a331396) (w 0x14f409c81310732 0x2a0435384e706d6 0x18f462a83d9150e 0x14fa098c3770c0e)) (q (w 0x4a2075ca3f01d6 0x8465f80810262 0x32405f8bd48103 0x29c16c864b0602) (w 0xa0c15a88c90cfa 0x1f2c17587d704fe 0xa9c5f9850d0a12 0x2bfc35784970422))) (q (q (w 0x23e444888ef02ba 0x32fc3de88d1091e 0x176401085250b16 0x29e04088f511d6) (w 0x2fca064c7cb031d 0x1f5c0258c3906da 0x125c13f82830da6 0x253415b82df0d5e)) (q (w 0x4a649e88b511ca 0xa5c3d085750129 0x28fc25a8799002a 0x64409c88c50a7a) (w 0x560b388ad0bb2 0x1e641fa89a71389 0xdac4df8845147e 0x238400a8399063a)))) (q (q (q (w 0x4a401081670716 0x1bd200ac58b0bb2 0x1bdc3a8809f111a 0x281403c807b07c6) (w 0x6b41b682310756 0x1614341867d17e6 0x9fc14182b51192 0x140439a87cb0eca)) (q (w 0x2bfc402850d0a12 0x5424786b50a86 0x14942c58cbf0252 0x29c04080210bb2) (w 0x30c44f80ea802b 0x7dc076885b0b6a 0x1ca40d28b690132 0x300a04ac2b71416))) (q (q (w 0x41438e87d71536 0x1bf4380876d0aea 0xa0c1b5836d0d8a 0x1cd41dd812704fe) (w 0x4ac2838509012a 0xe8c46b8419056e 0x247444e89270002 0x14942c580151246)) (q (w 0x29c04080210bb2 0xdb414180fe802b 0xe8c041408186de 0x54041c0210002) (w 0x1e403d82da802b 0xb7c523827f0506 0x1cd405780c8812b 0x2be65f82ec814f))))) (q (q (q (q (w 0xcd2064c5f50295 0x5421e800107e6 0x181c5df40158042 0x8429c84bf01d7) (w 0x4c62668a008253 0x26143ba803309fe 0x10dc22183970326 0x5401081910252)) (q (w 0x4c2019c021020e 0x28fc3ba84ff0b6a 0xe5c469806910ae 0x141c2888a111072) (w 0x176401086b5100a 0x241c48588e7112a 0x20c00a88fd0066 0x122409c80288067))) (q (q (w 0x64c21e8a03163a 0xcc00a8191197e 0x292c50040298042 0x15ec0f2853f07e6) (w 0xcc21e80070052 0x2ea00ac021002a 0x52014c14500f6 0x123c10840158016)) (q (w 0xce47588f911ea 0x21a442d802910a5 0x155c5d08a471996 0x140c27d80ed096a) (w 0x20041a288051422 0x14f41e1814e8053 0xadc04c406982c6 0x20e47c88e510d2)))) (q (q (q (w 0x309c1bb814f15e1 0x2ee00a80210b02 0x1eba083c491011d 0x140c26683eb00d2) (w 0x141c076820709fe 0x44be8083012a 0x249c47c88e5129a 0x1b4c2c0893d116a)) (q (w 0xdd41b340698d5e 0x19422341298572 0x1c7c226818b0a7e 0x4a442a8231039a) (w 0x440b836b040e 0x33c153812709ba 0x314c01985550de6 0x224447588f511a2))) (q (q (w 0x1cd42c0852511de 0x3fa032caff0f22 0x6941b7836d0426 0x25841c582a7024e) (w 0x1cd4456893911c2 0x4c640086cd15fe 0x232416a8585074d 0x8042fd8617001e)) (q (w 0x9e466583d9177e 0x14e402e84b5097e 0x107403881550a7e 0xfac4ac8475140a) (w 0x162c0c8802907b6 0xd1440287650f96 0x298426e848f1002 0x141c13d8aff0f22))))))))) (q (q (q (q (q (q (q (q (w 0x213c502400f8d6a 0x161c464402988b2 0x5e4118405d8b0a 0x298426e8525001e) (w 0x1f2c02e86b50f22 0x273c000802915fe 0x842aa8a61091e 0x2bfc3e587910b02)) (q (w 0x5409888050eca 0xadc040400f8b16 0x106446b8b210776 0x1cd4007891d113a) (w 0x4c440086cd15fe 0x204093400f8b16 0x1a400780648103 0x5401080bb197e))) (q (q (w 0x1e4154400f8372 0x8c41328d230fa2 0x2984284802900cb 0x234c05d89070d6a) (w 0x842928555072e 0x239c48088950b02 0x1f2c3c888fd1216 0x20143b28a1115fe)) (q (w 0x3e0058015001e 0x2d240768d2b0f5d 0x170c0fb8b19060a 0x23940038ba71176) (w 0x2ee11a835080d3 0x200415b86cd00d1 0x8447c8cbf11ca 0x2332034c0150b02)))) (q (q (q (w 0x26642eb82550cbe 0x1ef44ce82a7024e 0x162c448808711a2 0x1b418c80268263) (w 0x32fc098858100a2 0x186c03486af0e7e 0x1604071800f002a 0x168a034c00f002a)) (q (w 0x159c1ec83e70b82 0x4c60af853d098e 0x3432034c1b900d1 0xcbc4ce89850912) (w 0x8402880270a0e 0x239c00780150b02 0x9e03488d31216 0x9a098c3770261))) (q (q (w 0x4c2013c069072e 0x12a40448cc7072e 0x6440138c8d0e1e 0x8400780070b02) (w 0x3c0718069002a 0x6b2007c0150b02 0x1cd409f837105ca 0x38431b402795fe)) (q (w 0x9ec034c4cb079a 0x24f445a82df0113 0x253c0078021124e 0x32fc47288f90322) (w 0x141c0768aca81c3 0x3844a6897d012a 0x24f40078021124e 0x23e40c8894f116a))))) (q (q (q (q (w 0x2dca070ccbf11ca 0x4c65d080e38272 0x1e0a09ec02711c9 0x4e43d787bb116e) (w 0x141c003853d0f2a 0x132c58080ed00a2 0x32fc070813d10d2 0x3c0c8894f11f2)) (q (w 0x78c39040e18042 0x132c3ca88c103c2 0x5161be8af0827b 0x2260668089054d) (w 0x2220a7c0f70335 0x8400780e1197e 0x57e09e83be8113 0x57428388b31942))) (q (q (w 0x54010819111ea 0x5be0448cbf001e 0xfd4095813d0449 0x2dcc28285070272) (w 0x132c5b380ed1596 0x840b780cd0632 0x22465f80e1001e 0x1b52044c1b9002a)) (q (w 0x6343dd81e30912 0x3b402885070272 0xbb42658b0116e6 0x3c65f8089000e) (w 0xe5c044c1b90042 0xea414c814481c3 0x291c0428ba0827b 0x3dc07a81ce810b)))) (q (q (q (w 0x29740324145810a 0x241c35a8a610a12 0x41c2b88819027a 0x225429282ed0996) (w 0x234c48288e71202 0x125c3db88051422 0x1e4447e85550322 0x84007800b15fe)) (q (w 0x22407080151216 0x141407681308113 0x22400783ef0996 0x23aa007c00b0042) (w 0x2342010c8ed1062 0x28c40a34089997e 0x22465f88d911ae 0x201424b87810f6e))) (q (q (w 0x186c007857f02f6 0x4c61d188d081c3 0x85a09ec3710581 0x139c1b5853d0272) (w 0x4c40758a870d4e 0x181c6688a7f0466 0x3ae070800f0afe 0x2eac191834d05ad)) (q (w 0x1a841b585fb1642 0xaec159865b0d4a 0x2bc425a864d0c8e 0x239444688df141e) (w 0x22465f88dd11b6 0xddc0758801068a 0x28a070c00f01c2 0x3ae07088f902fe)))))) (q (q (q (q (q (w 0x3ac543865b013d 0x15fc53f817b0466 0x34204fc0e1001e 0x28a40eb885d10be) (w 0x20c55287d9004e 0x1e0417c83310042 0x8635786d3100a 0x1df4392824f0e61)) (q (w 0x4b41538127069e 0x23cc3de88f114f6 0x23bc44888eb11f2 0x2bfc39a82f911da) (w 0x125c3db88010f4e 0x860108179001e 0x20143c0814d028d 0x251c1d580648107))) (q (q (w 0xa242aa865d00ee 0x24a4499892b0f1e 0x1cd417c80831142 0x20145088aff0f22) (w 0xadc40083450d9a 0x20e0b0891a80ef 0x1edc17c802100ee 0x50a03bc00f092e)) (q (w 0x79c36582450572 0xb6432440eb86ea 0x3ac096c3790cbe 0x1643be82550a12) (w 0x29ec15381270aaa 0x23ac47c87bd11e2 0x1cd417c88ef1122 0xd143d38aff0f22)))) (q (q (q (w 0x15cc4a141319002 0xdac5f9812714d6 0x1934325865b0d4a 0x2bfc39a8af1096a) (w 0x4c415b8801068a 0x38404f807706ee 0x1a3a04fc61b001e 0x2f3c2ea83d908f2)) (q (w 0x181c3f589e9087a 0x27c007857f1782 0x2fe40a0885481c3 0x4c6476889111de) (w 0x143409881790259 0x9ec12a809d0a12 0x1ef4153877d024e 0x22444778cbf11a2))) (q (q (w 0x1cfc53d88f111e6 0xd143d388f90d5e 0x4b600780e11002 0x1074098c5950fc5) (w 0x1a9c2fd85e30283 0x32fc468812706d6 0x1cfc3db812d06ee 0x23cc53d86af092e)) (q (w 0x38404f800f11f2 0x178c5a682d0825b 0x2ca42f680190d26 0xc2c20282e88287) (w 0xf6c4ce84d50b22 0x120c24384890ace 0x1edc0a1841d0852 0x1ffc03880190f4e))))) (q (q (q (q (w 0x2ca42b98801092e 0x250c4a4814d0bda 0x3c49e88b51266 0x149c54841618c36) (w 0xf6c108829b0b22 0x107424184870912 0x1e9c1a287b70286 0x1c440084970ffe)) (q (w 0x28c446f8a0f034e 0x58465f88dd11b2 0x27c30d800f0322 0x20a1c12d01c2) (w 0x5be3ec807117b6 0x4720bbc14d0bda 0x24ac3c785730cfa 0x7dc28380ad02ee))) (q (q (w 0x9ec07689d3013a 0x2d9c36687a7068a 0xc6415b8801054e 0x38404f800f02c2) (w 0x239204ec12d0286 0x30c411a85fb037e 0x1edc0a086930bc6 0x200424b87a7068a)) (q (w 0x22d44a189490ae6 0xddc30d800f127a 0x58665f88de8287 0x283c27e84b515e9) (w 0x66c0768cbf00da 0x159c503848500e2 0x20145088139112e 0x2d1a0bbc801068a)))) (q (q (q (w 0x178c2fd86a11546 0x2e840768cbf141e 0xddc0a0816102ee 0x179c11b833a8283) (w 0x17ec098841d0bc6 0x84c35380ad01ea 0xdbc02c8b67003e 0xc644e9836b06da)) (q (w 0x50415b82a7024e 0x125c39a86cd0f6e 0xddc0078aff1002 0x384096809d0286) (w 0x12d45c2409d813e 0x142432f81b4813f 0x574153812717d2 0x32fc070c8d10f7a))) (q (q (w 0x23b457f87350fda 0x23bc44888f911ea 0x2392096c09d001e 0x123c1174131997e) (w 0x238453085550a12 0x237446b88db011a 0x27409880010746 0x3c57f87cb0f22)) (q (w 0x24cc05989268263 0xab402e86c48167 0x5060c881730efe 0x5040cc8bef0fb1) (w 0x7dc0ea801f0426 0x9ec5b3836d06de 0xa9c18c812713a6 0xbe415b80010166))))))) (q (q (q (q (q (q (w 0x1f2c39a809d0262 0x1b344028a1115fe 0xdbc03141319002 0x1f645fb80f5008e) (w 0x17b400c8cbf11ca 0x22d4499896f029a 0x5064028a110322 0x1914321812f1489)) (q (w 0x230c29a8b050a8a 0x2bfc3f68049008e 0x20043d388050f02 0x1b5c3a0842c825f) (w 0x4bc179807d169a 0x2ca43ff80cf0032 0x28c447085ad0bda 0x237446d888d11b2))) (q (q (w 0x1b12097c00f15fe 0x50e0a682ad1252 0x84c0a1816f0331 0xdbc0fb81d5003e) (w 0x274c13d8b6706da 0xadc1538319024e 0x1cd40a08cbf025e 0x1b344028a1115fe)) (q (w 0x27409884691002 0x662096c12d0bb2 0x1b1415482ad00f2 0xa0c07b8bf306da) (w 0xb7c04a804b04fe 0x249c00083a311ca 0x253447c88b5127a 0x1abc36988051422)))) (q (q (q (w 0x1f641d188e4825f 0x10f42fc8bdd0466 0x15fc47c812f03ca 0x1424020412f8bb2) (w 0xcc35a80418f96 0x23ac24788ef15fe 0x4b409785d911ea 0x50600788f1013a)) (q (w 0x188c40b84891745 0x17ec57f87cb019e 0x5040f2843d0be2 0x15fc47a88f10b5a) (w 0x3c04e812d025e 0x27c40a481fc8283 0x694144836f03f2 0xe2c000812716ce))) (q (q (w 0x24fc65f88e112c2 0x1cd449188ad1272 0x1b344028a1115fe 0x2e920b0c00f1002) (w 0x9fc14180f706da 0xa9c04a812713a6 0x24d445288dd056e 0x1b3457f8735123e)) (q (w 0x1424117416f9002 0x123c35a8a610aaa 0xbdc117417780ba 0xdb4284850d0362) (w 0x106415381270256 0x25740bb891d11ae 0x41d1816f0b5a 0x4b409785d902c2))))) (q (q (q (q (w 0x1f2c3c88735013a 0x50440087a715fe 0x295c3cc4161801e 0x10f4003816700aa) (w 0x15fc1d181e480ab 0x1f6409c8b1c82f3 0x12240a5417f91ba 0x5e40bf85ad0c46)) (q (w 0x17e42fd823300aa 0x5840f2843d0be2 0x15fc0a08aff0f96 0x3c04e812d025e) (w 0x2ce05988f880ab 0x8602a802111a1 0x15404e807711c1 0x36c154808480ef))) (q (q (w 0x29741ef826504ee 0x9fc14183410b22 0x14242d6857303aa 0x29840b78c450a02) (w 0x1dc02e848f0d6a 0x2cc2aa80210262 0x1f2c3c88cbf0106 0x1edc40087a715fe)) (q (w 0x3c04e8055092e 0x23d407088ec8043 0x1cd4477889111f2 0xb6a03bcaff0fda) (w 0x8d411b82f317ce 0x17b407b80f50fb2 0x25244b788e5029a 0x64449e88b51266)))) (q (q (q (w 0x20145088aff0e6a 0x25841ad88e08107 0x10745a682f28167 0x11a435684870086) (w 0x2d0c00d83db00e2 0x223446c8a0f034e 0x1e9c0c888df11ba 0x20c05980cf1002)) (q (w 0x842348cbf00ee 0x274007805515fe 0x66411b82f28037 0x3d405681430fb2) (w 0x4ac1b681d501ee 0x274c180827f0506 0xadc1538319024e 0x20c05980cf0036))) (q (q (w 0x842348cbf00ee 0x20145088aff0e6a 0x27402a88010d9a 0x3ac118401b801e) (w 0x49c3be850904fe 0x314c2aa8a5d054e 0x29ec475803311a2 0x23e447988f511e2)) (q (w 0x1e4439a88ef1122 0x8640087a715fe 0x29742a781450f19 0x298426e80270682) (w 0x249c4be88e50ae6 0x22d44a18949129a 0x7f2019caff0f22 0x2fcc3be834106de)))))) (q (q (q (q (q (w 0x2584470857316ce 0x1e9c491893f128a 0x424b87b71002 0x8c06d4077801e) (w 0xd0452e827f0506 0x123c530820b1686 0x236c5078c450aaa 0x2bfc3c888df11ae)) (q (w 0x1e9c2d6895d0f6e 0x15cc08e40839002 0x4ac0768507015a 0xadc18c8301015b) (w 0x1dc0b785ad0106 0x1b3465f80210066 0x1edc40083450f4e 0x3c04e8055092e))) (q (q (w 0xf82010c01b0a4a 0x8c13f82e314fa 0xa9c0938be90a1a 0x5744fa8c450efa) (w 0x23c453d88d10f7a 0x224447c88f311ea 0x2bfc3f6873511de 0x2f5a019c8010f4e)) (q (w 0x196c25a85390862 0x15cc15b86490c9a 0xd144a1894911ca 0xc6404040779002) (w 0x229446e82b7054e 0x2bfc39a893f126a 0xd72040c8010d9a 0x45b3809701da)))) (q (q (q (w 0x59c4b088e10f32 0x29740b44083800e 0x267410884d50a1a 0x25e2348489136e) (w 0x8c04b88670001 0x283c6228b4307b6 0x1edc46f88db102a 0x20457f80cf092e)) (q (w 0x25e00788010f4e 0xadc18c80ad16cd 0x20404185ad012e 0x11a465f803300ee) (w 0x20041a287a70042 0x6c007809d00aa 0x179422986928037 0x1f1c3f48c05068e))) (q (q (w 0xd141b6836f0d96 0x95c2f240219002 0x84c0c44033846a 0x2fcc0ad8021043a) (w 0x12406c40558ae6 0x2e840cc86930032 0x301415d8349068e 0xdbc36581e70fd2)) (q (w 0xd144028a1106da 0xaec03140499002 0x75c12780470032 0x4f43e88d230132) (w 0x1abc36988051422 0x115c2fe862280ef 0x215c1498c9e8103 0x4e41db813f005a))))) (q (q (q (q (w 0x8cc63f836b042e 0x15fc6688a7f022a 0x20e007801b11ce 0xc9a04bccbf065d) (w 0xd2c1288ba100de 0x87c2f18bab009e 0x1be16e88010f4e 0x198c22b84590421)) (q (w 0x25c08c806f04b2 0x239c480889505ba 0x87c24b87b71216 0x6c48188010f4e) (w 0x2e741db406f801e 0x313a04bc10d0272 0x239c57286810746 0x4e429f83b68133))) (q (q (w 0x2741d18092813b 0x1edc2f18001083a 0x24e4828175092e 0xb9a04cc0990001) (w 0x25e4738253012e 0x198c32f82b30155 0x24c04c8a5d012e 0x5d4482821f00de)) (q (w 0x242c47388950106 0x20043d3861b1206 0x125c3db86af0da6 0xb5a037c00f0036) (w 0x2e845f180bd0566 0x16cc65e868a8133 0x12d405f80d903ce 0x193407680190cbe)))) (q (q (q (w 0xd1c5d081990156 0x2eac027834b04a2 0x239c48088950bc6 0x284457f87ed1206) (w 0x1edc4008345100a 0x13e4828175092e 0xd8428482450f89 0x150c572845707fe)) (q (w 0xdac555804e815b 0x153c26a8bbe809f 0x2ce473814d027e 0x66400c82bb05a1) (w 0x2cc5d0821717c6 0x297430287c50eb2 0x24c2fd8097015a 0x242c4738901009e))) (q (q (w 0x1b4c4028a110c36 0x1bc24b87b70d5e 0x20c482800f02ea 0x17b447f404f8036) (w 0x1be2428ad700e2 0xa6c31184591771 0x8c03784890422 0x240426b859307b6)) (q (w 0x240c48589070b5a 0x20043d38aff0f96 0x2c741db408391fa 0x151411c40938272) (w 0x107447f87131186 0x1c424182c7050e 0x28d410980930332 0x125424e806f07b6)))))))) (q (q (q (w 0x202c31182550912 0x16b447389010b5e 0xedc36f8b0480df 0x107421e823311fe) (w 0x1e0447385f10be6 0x24c0994097900a 0x20c04b85fb00de 0x239c2bf817711fa)) (q (w 0x1e44481890b120e 0x1e045088aff0f96 0x13c40087a7100a 0x1be00d85d9001e) (w 0xedc29e809f0139 0x20041a288e70272 0x2049c4970f6e 0x23f42aa83bd1386))) (q (q (w 0x2bfc3c88901112a 0xbcc2868caa812f 0x230c11b828105fe 0x240444a810d169a) (w 0x20143c08aff0f22 0x239c04b8469161e 0x125c3db89050102 0x8c1ed8aff0f96)) (w 0x240c2d681750b26 0x8e03888010f4e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(2,1805962143481282566),(3,14698537099),(4,1080944732324888602),(5,33),(6,9187559540175099338776),(7,1117019714067316767),(8,136904969920626),(9,14161666199),(10,9150643533478849101855),(11,8701401335480732963349955216662553),(13,74960485203564070271451167),(14,136904701427881),(16,4036598235580089173313597255656979784693776418),(17,175120599392502177800431443365015517856434559002009615),(18,16711041113),(19,2398342472198974070813),(20,911224822743391341560090714189),(21,118761148956823),(22,74962293205216857603391603),(23,120410080518291),(24,9187559539076259561586),(25,13355924648405873598509),(26,16174653495),(27,296757130960411703128621064635456346652703),(28,1523745),(29,53198971783196262018416775),(30,136903694680245),(31,113812742258830),(32,8356652372350060854475437170696272),(34,36225357558438975459184183866000875542),(36,1338201259581073947424846211080917427526303775),(37,6368961373795884011951493940174897),(39,74962293011543927589961759),(40,15503917263),(41,314457132879298275262107370922127861620851),(42,4036598235580089173314504023808665951700008992),(43,954876934013198478),(44,544983937785987104),(45,7969407821038171185178),(46,202317723639887),(47,129207314800754),(48,136904701501644),(49,32038157726939636452900870),(50,26125456931149812207507656087857288450659552854047),(51,4746653355892999837050313785360439),(52,1085487920545398898),(53,20106601902536183356552592840787746839),(54,119309226369078),(55,74962071650615043075342367),(58,136905372786895),(59,284758247968199719800367472669),(63,1121528812930703441),(64,111234531356220838533414989),(65,337599989592380270540123803994786850144287),(66,123615579906890551083130902),(67,15503843417),(68,12482723894),(69,9187564030580252598417),(70,1080977172481114166),(71,360331403046674449),(72,1053962173465305238),(73,475425194379431181811578036251),(74,18777373877036475300431007980816949270),(76,19109822904841900322993826641530314778),(77,16175161405),(80,16711647413),(81,96722957958226299228446752),(82,13892722831),(83,68457675951880885056771382506451910688),(84,314457132879293315039432580594428510363709),(85,70730646814484620961644594),(87,124259512303730),(88,118761551216754),(90,616563962704912443743230885952),(91,52178486666293329288804682820804288534),(93,11585037196439035723821),(97,127007083249814),(98,72846451394196110498521120),(99,8892389084009711517726),(100,132506923524303),(101,371),(102,120408737988662),(103,15200662114418351669265),(104,2454419177555686444891673930760223),(105,12214255646),(106,8891875627465185828896),(107,136905372663886),(108,1823976541990764550),(110,614090802119094960404421672990),(111,62128313147424),(113,14697775131),(114,3205006988825065128420754504040478),(115,1085496714960543858),(116,75264487757631765561573488),(119,15089589791725851959306),(120,1085497266796880017),(125,16321753051493542756696070),(126,186345845695644709184180313313672213040423439580790815),(127,51509653890049997393332488773183012898),(128,10551947481160811274251),(129,15839436914),(130,93702598165047054264844328),(131,43432857034769),(132,116562327077014),(133,581901642010858255907818750006),(134,69520318695538267999698986),(135,1085497266796888209),(136,136905372819570),(137,113811198754951),(139,129756936446140),(141,508942495779119121),(142,7505377983706775189520537713655858),(143,247603725516224686323537100806),(144,104575478007445985117290511),(145,510089329089440104050959056927),(146,337600155400984695139254213000152903573531),(147,11806461178467179749408),(148,2292159901330677763915275879858205),(153,7084387457061372788762),(154,57493857352200379255243835625215279135),(155,72846451466283398330564641),(157,15089589791726120427526),(161,4421711386238358975924283461820422),(162,1012658830597341971164761939978),(163,4036905872940675771275072449194129428893130778),(167,10551785325735635435527),(168,2398346975798534291481),(169,8596691693488277028881),(170,8080583733674698309770),(171,124829560228981707861385233),(172,7464543298711831151550780046180406),(173,35737886392352),(175,579422135044013065845009858674),(178,435581536260639390488881671462789463490566),(179,131956093378672),(181,124258505785458),(182,284745856257174233466464870422),(185,8043708259925788049435),(186,8634112159971199967296),(187,911230258850787000569763061792),(189,1085496717980942542),(203,1288047087694594070),(204,1288047087694594062),(206,18777373889419200718949147717979742242),(207,589433529093262897542433812401564720250903),(208,2028466292051599846406918072688663),(210,11437499272096421175334),(213,10551785325185745502233),(216,2292159901028889030869387816869922),(218,18777373906752778862311267744736485410),(219,118761349914771),(221,41377089429394565182752422806423814169),(222,33801217360022313011377338762068873468206637219874),(224,19109680905698101652654307808546906138),(226,117269752556261899925921871),(228,120410079911963),(229,72542633573378848105300025),(233,16926990841650492131721238),(236,1058462474557333643),(238,98967590600871),(241,124804368777350),(243,14905419600110310195234),(244,8855477611153214087283),(245,1062978719373975691),(246,136904701190279),(247,7084387426824400338976),(248,8633940996796946661425),(250,8855301948774091194429),(257,1058472916629209118),(259,127008761045127),(260,65287897924443376652017809),(261,62129386946608),(263,1121525514530136274),(264,66526628151328),(271,1612345298024603689),(273,1121528809910419486),(278,901329760518984575620118863948),(279,61146942257474661218891842470466420808),(280,30226576990133590396829724),(285,1342130966025822218),(288,289712427268387664956875931682),(290,1824012830304206920),(292,1085496716705767610),(294,1085473075192119329),(301,8043600154838469697559),(302,127008157278374),(303,7564079388915934544008),(306,1747451636638908488),(308,9187564034978701901902),(310,71335294263840300300902575),(312,819754099772031030),(315,1837523629186318408),(318,1769969634775760968),(326,442401),(330,1769933346462318598),(331,15089702383366206349318),(337,127007485771918),(339,544971292731113504),(340,14351814606019314769930),(342,14351832620417824284678),(344,39881261899389527615105452986928988191),(346,4021867640762111950892),(350,36574212409954727765934112),(351,1121528812930728141),(353,39216647955993635042601702099306913932),(356,1825612476385536330874805383479311),(358,14942272559708702466054),(365,1115125743146102711470055765401584230054576134),(367,2028436574538595664740951072702495),(368,4868357723079779336615812139311130),(372,36271464338120168576712728),(373,3547447),(374,1017933924792713330),(377,23575307942155871548686342),(383,1747451637243011144),(387,129207784661197),(388,1121528264047395029),(389,2028461336663004930983957629059078),(399,2292159900726805149917220956291104),(400,39881586242154793436902133908132724768),(402,981886975428763675),(404,9187564043223428407410),(405,3724613747799608054975243769990684050920300571),(408,981886983817388059),(409,9187577553474769535182),(411,864793393640194081),(412,810742502202146832),(416,13355924648407215857675),(417,39881261899389527615105451885873848345),(418,3449203),(426,14698078355),(428,156547503083042128428006817740758154731546),(430,113809520967815),(431,179610698221409561374890615317449401709117292385878022),(433,391223207520419152043748622366),(434,594277112176858300195380060191),(435,123616834470152191827386402),(446,132504909906065),(448,2676386180955689982933085124659105092421812255),(457,7084401006901038776476),(458,23575640055607891937320966),(460,299616248522722925113529073690),(463,39187862002565851576460728263712332121499156758534),(466,15638012054),(469,43435876941838),(472,1085494517749325969),(473,1751932143837470730),(474,4594454426482128090197476229390913799769571360),(475,8043645209524696244251),(477,1441187618644951072),(480,16711590041),(481,120410281820299),(482,369),(500,1121528813870399654),(510,891425031574052344718489354278),(517,1049465171511754958),(523,129207314874482),(524,9150512907648506642489),(528,3357573164031870754841),(535,12175328519691929477130),(546,35737819283481),(568,12322906976431257542726),(585,517972787932479526),(587,3408064),(605,1522266157712302098),(610,9187577559522083487950),(613,14698569842),(615,14161174642),(617,981901281160478835),(619,886437612163876186140134916160),(623,113652751966364216383176756),(631,136904701657289),(647,1121528813870227632),(660,199018785882147),(664,1085497266461343889),(667,8338874179505261527154),(673,6174670880),(682,1585333594590093344),(684,117112015798416),(685,12765628834200420605963),(689,1058466322848489614),(691,132505379938511),(699,194621209395299),(702,15705358563),(703,15436898419),(704,15705333875),(717,13490135175),(742,14698496147),(743,9187559539075454533801),(746,9150670557827942711496),(750,136905037021384),(758,409860003831472142),(759,15772434605),(780,16376045725),(785,1657386792527921232),(788,1657386792259289136),(791,16712040629),(797,1121523315305160857),(808,12765628834200420999194),(819,16712114290),(820,9187564043225643262066),(822,16443416690),(827,1121523315976560841),(835,1693419988130267192),(840,9187577554025263595730),(841,58830449360938),(843,1121530463808970936),(855,432),(856,544997684231733304),(857,24181431311140196295327758),(858,62128313196576),(860,34155991687204313848217632),(863,8006805772276635861106),(865,1585329197147611168),(866,14315123789751604543522),(869,15089887040847405711394),(870,3449143),(873,3547451),(877,1121520564512931954),(878,3186967),(888,132506923450569),(894,3187043),(900,63779392733266),(903,105563720646689),(908,3187015),(914,30790016974870),(916,3383611),(917,3416379),(930,481935193277063238),(932,3285353),(946,3514703),(947,6491138615640113003696900110884896),(950,3187027),(952,711649014735487006),(959,8855419042361449373723),(960,3514715),(967,916146359274931756155043266610),(972,1080944184179867760),(977,1058459725644046478),(979,3449191),(980,1103501769634365555),(983,1116972981198831736),(987,3416427),(990,9150449853955188408377),(991,72542633438249964670287902),(998,1035946675645563080),(999,1998909),(1003,3416435),(1004,517946396431958042),(1005,1121528814138654798),(1013,132506923507916),(1020,11806208973589243494429),(1023,50032946708506),(1024,420),(1026,428),(1032,5050894460773731803735194545209366),(1044,579425458704447166655320440862),(1078,986402131606364295),(1079,1116979579207753758),(1095,819735405792378934),(1097,837749804301860922),(1099,14698586266),(1101,132506923376816),(1105,981864992377716826),(1113,120405583872089),(1123,1504264403250921486),(1124,1657386792527921231),(1125,7084369466306188484638),(1127,16643981342),(1137,116562125267079),(1170,1121528812863611072),(1176,104576031409769848825667615),(1193,837768498281513018),(1194,15168348274),(1195,1504246261309063238),(1196,1504264403250921542),(1197,9150449851754554531870),(1201,3383655),(1204,9187577558973267247304),(1206,10551947470165694996502),(1209,810742502202261534),(1210,932357836364963985),(1211,8892375595203612434608),(1215,864790096045736000),(1218,14564294809),(1220,1585315452715278367),(1222,8486484160886587252763),(1227,129207784300717),(1229,131955220938833),(1230,5906235424),(1233,837755298839748666),(1235,15772262588),(1243,116562259992721),(1245,3547423),(1248,1288108112200589337),(1251,10551947470165694996494),(1252,10551947473466041819150),(1253,132506923630768),(1254,1080977173152145472),(1257,11437526296992653131814),(1259,72846340956976084891861126),(1261,1080966170586767418),(1262,117108525703282),(1265,1035941174060408946),(1266,136904768422041),(1270,3514721),(1275,72542633438249964938723358),(1282,1504253408134668358),(1284,8634058098081557733406),(1285,3383607),(1287,8634112154473641828406),(1288,3514655),(1289,136905573728409),(1291,136903694680178),(1298,114363102470286),(1299,136904768684146),(1301,8043645190834743615543),(1304,8043618185727237677083),(1305,1085496718316134569),(1307,1085466478122352670),(1308,8633787858466026315806),(1311,129207314391179),(1313,132505111175335),(1315,17594266599438),(1316,16711876722),(1318,15772237997),(1326,1630361895557636173),(1328,1585329197416046624),(1329,1080977172481056822),(1330,117108257243250),(1334,8892141388778314014750),(1336,129207784136843),(1339,8892393606303452627088),(1341,8634112156672665083962),(1343,132506923581610),(1347,16376537323),(1349,18438295717155610491609113),(1357,1540213),(1361,1933493),(1362,11585073225236054728730),(1363,16711876789),(1366,986403231184846962),(1370,1585329197147226129),(1371,16711852220),(1373,1080959577744744497),(1375,98967590625448),(1376,118761148981398),(1379,132505379938449),(1380,116562125750471),(1381,120411019985010),(1384,1121528813869990002),(1385,569518312498392242719450267763),(1386,129207314784410),(1388,136905573990569),(1391,614091105900292572029103235270),(1392,14698496114),(1397,2028466290842674116885172300431366),(1401,106394327428013047157358624),(1403,6715317436811363737627),(1404,1121523315976298665),(1406,1121528813870252208),(1407,413),(1409,9187564043223227007144),(1410,32438948806682),(1414,129207784562893),(1415,113812742193227),(1417,1121516167875862643),(1424,35738154893343),(1426,136904768422002),(1427,1040448076048302222),(1428,409860003831472150),(1433,94904698711896048877920306),(1440,1630431714076123171),(1441,13208413754460270772294),(1449,124806650757288),(1451,292766964819165209),(1457,981903480251269235),(1459,19647221536770239666315286),(1460,11437499272096421175318),(1463,136903694655641),(1464,927840490828922958),(1470,1040451375187173491),(1471,16174915772),(1480,1666466566462398514),(1483,16711647346),(1484,1058470171944280203),(1487,7600878292668978028559),(1488,17594266632214),(1492,9150512881256066441231),(1494,74960116142554318387806238),(1496,136902889373877),(1498,14497136663),(1499,1666466560019808338),(1506,136904701452438),(1507,15772000413),(1508,416),(1509,129206509478058),(1510,136903896277106),(1512,1085496717511073962),(1515,134156526633164),(1516,1121528264315805900),(1522,1121525515335155826),(1524,931005871798895159290219675704),(1528,130306826453197),(1529,35738154893344),(1530,100957333674368742474727496),(1531,517946946456313882),(1533,103908211359776),(1534,35738154827808),(1537,111838108835827811588194388),(1538,112443752355270242096021554),(1540,124255217016946),(1543,1085496717980950733),(1545,16711885004),(1547,8338901214297434013810),(1552,1585317101915709472),(1553,1666456664415027250),(1555,132506655146185),(1562,132507057684680),(1563,14295728242),(1565,136903761952921),(1569,9187559539076260004040),(1571,9187564034978970435768),(1574,1121528264315732168),(1577,8855364999164310536224),(1599,16175161532),(1602,103915124400186),(1603,1080962878159519856),(1608,1121528813870252237),(1609,981871590654828571),(1616,1116994972370542650),(1621,1585329197147217937),(1624,927825093705998360),(1629,48362825755862776908226697),(1631,183),(1632,86871888109601),(1637,203417369329699),(1638,9150670554528199868616),(1643,159),(1652,193),(1653,1080983771161509969),(1657,1080977170870444062),(1662,127008089776263),(1664,187),(1676,1121528813870317781),(1687,1121528813870252205),(1700,1085462078800461854),(1702,16174686381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe8c284806511a5 0x1ad453085550002 0x239c480889511fa 0xd1c54d80aa80cb) (w 0x43204bc36b11ce 0x4ca04ec071161e 0x8c032809d012e 0x125c3db80810f22)) (q (w 0x135c1ed8aff0f96 0x1e9c48189070b5a 0x24c0cc8ba11002 0x20145088175120a) (w 0x6c485804f00de 0x28c044401b801e 0x224a011caff0e6a 0x7340ec88e30412))) (q (q (w 0x328440b88eb13ba 0xaf406781770a0e 0xcc409c80230efe 0x1e4447888f911de) (w 0x8e2ec8aff0f96 0x23b44758cbf0249 0xf640098090809f 0x141c5bf8c37182e)) (q (w 0x1ef4093805906d6 0x6c0278cbf11a2 0x15f457f873511f2 0xcac530404f801e) (w 0xb8c0da4065891e 0x1ef4153812717d2 0xaf42848cbf11a2 0x2244477804f0efe)))) (q (q (q (w 0x1cd447688f111f2 0x6c0118aff0fda 0x32fc5184023801e 0x50c0fc89d2809f) (w 0x9541b6834901ee 0xa9c18c812716ce 0x2bfc39a814d1142 0x24ac02788010d9a)) (q (w 0x3c011814d1266 0x28c2be82ec8047 0x1be2b38484809f 0x38a027c04f0199) (w 0x140a011c0230036 0x26142cd83a513ae 0x20dc5328b7f07b2 0x49c079827b06d6))) (q (q (w 0x41d188d1054e 0x2e840768aff0e6a 0x9fc17182408103 0x7bc3588be90506) (w 0x32fc46887bd054e 0x2bfc3f6808111ea 0x224447780230036 0x20600788f111f2)) (q (w 0x22624e82850d71 0x25e4db8a2507b1 0x27636587e909bd 0x2b7c04fc3e51999) (w 0x2ae2be89550ace 0x2ea40a3860701e1 0x1e042f689270002 0x108442489dd100a))))) (q (q (q (q (w 0x9c434861b1266 0x27a056ccbf11ca 0x1c4056806f0ace 0x9c43489dd0bda) (w 0x239449984211092 0x9fc16d406f997e 0x27e16f80790506 0x20ac58282fd0235)) (q (w 0xf645e587a30466 0x2b6076803f07ca 0x46c03982a9033d 0x32ea059cba10d5e) (w 0x10c12f87af1812 0x44c179809700ae 0x249c4ee8071116a 0x2cc000882b039a))) (q (q (w 0x27c49380ad0afa 0x21244ee806f129a 0x3d407b807110d2 0x9c21087b701da) (w 0x239424b8ba10bda 0x24f445a8933197e 0x204011801b001e 0x2e7c33680f080df)) (q (w 0x181c0518a870752 0xe944bb40ad8322 0x141c5bf850307b2 0x49c13d805906d6) (w 0x2bfc39a82a70632 0x237c32888d6817b 0x12d405e80db91b2 0x2b42be89550a6e)))) (q (q (q (w 0x1e0457f873513c6 0x2014508819901da 0x3c00d8cbf1742 0x1fac05883d8815b) (w 0x2ac01f824907ca 0x1ce03981648157 0x66403880ab0159 0x20145d08a1101da)) (q (w 0x2382056c01b001e 0x22b449c892f00d6 0x2374068892a80d7 0x1ac0bb805d114a) (w 0x2c657f87cb0f22 0x56c284850d0339 0x227415e87ff17e6 0x247c48d8419123a))) (q (q (w 0x2c65d080b11246 0x1ac498848f006d 0xb6a01bc8050f02 0x247444e82830ab6) (w 0x95401b89231236 0x12d406d82a7024e 0x2bfc39a89e30a6e 0x66400c80ed0f02)) (q (w 0x15f45d088051422 0x3c65f80b10bb2 0x20403780ad0036 0x1cc17940378046) (w 0x243cc80f50086 0x11a4456893911c2 0x299404b40098032 0x208c07987a31082)))))) (q (q (q (q (q (w 0x5aa035c0ed11ba 0x1ac5a18571161a 0xf6c1f28009019e 0x2bfc39a803f06ba) (w 0x66403888010f4e 0x2e8407688051422 0x1ce089800080d7 0xb0a004c0ed0012)) (q (w 0xdac22e845f039a 0x26dc02b88611082 0x208c01380f3024e 0x2bfc39a819111ba) (w 0x10c2ad88a280af 0x1e7c36b857700fa 0x91413e84b5099e 0x141c284850d09fe))) (q (q (w 0x15c5a18583057a 0xfc1ec83db089a 0x1e0423481130122 0x1c440087a7100a) (w 0x2bfc06780ed0032 0x15f44aa80090002 0x1bc056801b00d6 0x1cd45d080370102)) (q (w 0x2014508819915fe 0x26011800f197e 0xde30386f10ba9 0x2b2c47a85070d61) (w 0x23e447887bd009e 0xfe076801b001e 0x2b8408484370af9 0x21244ee84cb05da)))) (q (q (q (w 0x239401380f310d2 0x45c084404381da 0x14e41b584370bd6 0xbb456581270afa) (w 0xfc02184cb019a 0x2bfc39a801b0012 0x3c65f8ba101da 0x2ab401b40098046)) (q (w 0x141c20b40238996 0x30416440378d86 0x2a1a01fc725148e 0xa6429840438cda) (w 0x261456083d8809f 0x3b403880aa80af 0x23fc0918b290bda 0x6c00488e71216))) (q (q (w 0x1bf417f406b801e 0x141c286857700b6 0x6c0bb82bd0106 0x240c48588e71202) (w 0x241c2ec83b711fe 0x1ac57f87cb0f22 0xaa202dc009001e 0x99446984b50ab6)) (q (w 0x14342848cbf182e 0x1ac48382bd0a0e 0x240444a801b0ffe 0x15f41db89031216) (w 0x239c47f8b29120a 0x2402d88050f02 0x3c41d4405b801e 0x181c0818cbf0046))))) (q (q (q (q (w 0x16c00d800f0322 0x1ad402082108047 0xf6c26b404195fe 0x3b417685050ae2) (w 0x258c00081970746 0xdc3cd87911376 0x6c02d80e30996 0x242c00788fd120e)) (q (w 0x6c02f80230012 0x2bc02d400980b6 0x3c004857d0036 0xf2c22a822e8013) (w 0x2600580088037 0x272c13d809b17f9 0xde00485bf0047 0x16e6098d1907b1))) (q (q (w 0x8843178d4d03b9 0x13bc02d850f0c22 0xa92035c00907d2 0x34bc57e8a4304de) (w 0xdc2c0806a80df 0x89c12e86be806f 0x34bc57e8c9100de 0x1ae2df8b25144e)) (q (w 0x1564350840f1869 0x16fc3338a2700d6 0xea2037c009006e 0xec414c8b030652) (w 0xdc0c88d2f15fa 0x19a203ec06f0012 0x1bc03e8ac70a2a 0x1a9201bc009006e)))) (q (q (q (w 0x2434c831117f6 0x17cc2f78abe80df 0xf645b1860d0b32 0x171403786730ce2) (w 0x269a037c0090b8e 0xc445f9807d86d6 0x19c434d8b7d07b2 0x1be004806f0d2a)) (q (w 0x205446b81570f95 0xb84497408182b2 0x1d1440e40838efe 0x18a414281f1103e) (w 0x2d8c1ed8aff0f96 0x2434c86710b56 0xe8c16d80808123 0x534359807900f6))) (q (q (w 0x2074410880f0846 0x9fc0f88817103e 0x1ae40448abb0506 0x242d580910622) (w 0x11c440e40818106 0x46c3b281f1103e 0x2d8c1ed880502b6 0x1a6c34a86710622)) (q (w 0x266c03780830102 0x2672037c009006e 0x266c03780818a0e 0x24e40e0406f806e) (w 0x33ac3bf8923115a 0x216c054883c8107 0x9c2108bf701da 0x23ac0b980899652))))))) (q (q (q (q (q (q (w 0x33ac0c88083091e 0x24465f8a628123 0x32c2048c03700de 0x314c67580830842) (w 0x2428e8cbf00da 0x20e0488507006e 0x7d41d68381190d 0x2fdc16f83c10c76)) (q (w 0x24e44708343108a 0x1dfc49188f5115a 0x14c41b40918012 0x65c64280ed01e6) (w 0x28443b289a30656 0x234462988050a86 0x644477889111da 0x1e341d5854e812f))) (q (q (w 0x51426e81950137 0x24a44ce8543012a 0x28c40a4814d1142 0x8f455f40a9864a) (w 0x9e404f88df1546 0x12d42ce8ccb1262 0x188c27f85030bf6 0x1c403d80ed04f6)) (q (w 0x82c3e58781068a 0x201440085ed1652 0x2ae2e385ab15fe 0x2ac02ec3c500b9) (w 0x3b4029825a8157 0x2fdc04a885d06d6 0x2ac45088d9004e 0x171c04b80a900ba)))) (q (q (q (w 0x160204accbf0322 0x25c57c8bf300fa 0x2e43d4407d997e 0xc2c07680fb09fe) (w 0x1ec25a8ccb013e 0x3b40cc84ff00f2 0x26745d08a11068a 0x2a402e88051002)) (q (w 0x19c41ec844d00fa 0x25434d86950622 0x20c65f809116fa 0x1f601b800900de) (w 0x23ac0b9808911ad 0x32fc0c8807d1236 0x32fc0c883a900de 0xeea037c0830102))) (q (q (w 0x276c475407d8506 0x14740dd88448107 0x20f2044ca490a0e 0x2e5c28e836b02a2) (w 0x534044848f1492 0x2265318ceb0106 0x32fc04480811491 0x1f618a807c8103)) (q (w 0x20203dc07b029d 0xde004803700de 0x8b412983b30f81 0x1edc61081010bc6) (w 0x125c3c88a110d26 0x23cc57f88050846 0x262040c8eb14f6 0x1edc02a821f0042))))) (q (q (q (q (w 0x200424b85730f4e 0x247c48e889d1242 0x122010c0090cf6 0x304c52440898ae6) (w 0x15fc0bd40118022 0xc241fc8ad28123 0x3b407984ff05d2 0x298428384dd1742)) (q (w 0x234462980651842 0x224447688eb11ea 0x2bfc3c8867b11de 0x25640287651422) (w 0xdb41b7876701f9 0xac41b282df0fb2 0x1cd4456893911c2 0x2440086cd15fe))) (q (q (w 0x2e41fc8aea812f 0x134c56989571996 0x140c27f83db096a 0x17435a85070612) (w 0x4842a28097091e 0xd1440287810eca 0x240a680911002 0x2ca42f6801901da)) (q (w 0xdbc023811e812f 0x2a943ec80f506da 0x248c44e88d700fa 0x53400c8097123a) (w 0x2bfc39a8b290bda 0x25e04886af0da6 0x1ec04f80a90331 0x33ac48d88d9125e)))) (q (q (q (w 0x201450888a11252 0x24404a80970153 0x24665f80370012 0x4204bc0250d69) (w 0x23b2048c0090122 0x682040c61b0102 0x301411d8583038a 0xdb41b787e90e1a)) (q (w 0x3d40a282a901b2 0x48415b87d9154a 0x8409a81011682 0x2ca42f680ed0032) (w 0x1e04508867b029a 0x1b4c4008345100a 0x2424b87b70d5e 0x20fa010c0810c36))) (q (q (w 0x141c28e80f5008a 0x12d446c84c50976 0x51432d84db0ee6 0x15cc1a0878f0c9a) (w 0x246c46c892d056e 0x204010892b1142 0x125c3db8801068a 0x17404f40218012)) (q (w 0x2d04552836f06be 0x1b4c4028781026a 0x64076814d0d5e 0x2a92022c5ed1652) (w 0x235c490807d0112 0x247c48e8923113a 0x1cd433d814d008a 0x2a435786d315fe)))))) (q (q (q (q (q (w 0x125c3db8021012a 0x24465f80370012 0x842be86da8043 0x32fc01b80090122) (w 0x1a9c30b8b708043 0x2f3452440378142 0x2060b183c2808b 0x16a01fc03f1741)) (q (w 0xfa4613826f0a1e 0x16fc1d480230b02 0x102a011c0090322 0xf6202dc69b188e) (w 0xdac55b8ac70116 0x304c02d831117e6 0x402dc29906fa 0x2264758107102e))) (q (q (w 0x22e303830714ed 0x15cc02a80330379 0x9ec04588250067 0x208c410880f05be) (w 0x15fc30d8107102a 0x22e40083450f4e 0x141c609807f1311 0x19ec02d808b01ae)) (q (w 0x2240008aff0f22 0x32fc01184970f6e 0x2ff2011c0090042 0x16e57f87cb076a) (w 0x3b40fb84b51021 0xfac5e285a709f6 0x32141c9407f8b8a 0x2adc307869915b2)))) (q (q (q (w 0x2261ec85dd0ce2 0x224c13a803b157d 0x29340b8818302fa 0x7ac55185f70b9a) (w 0x183421b8ad5134e 0x15c42c0807f0112 0x22618380888077 0x14fc26684391125)) (q (w 0xc4c082408b8a7a 0xa543628703055e 0x2e8403c80f50552 0x313404581390332) (w 0xec10384ef0112 0x1ec02d827b04fe 0x2844366800100fa 0x201440088170e6a))) (q (q (w 0x20c283808f15fe 0x23ac4688c5311ea 0x32fc33d88ef1122 0x162c0c880210046) (w 0x6041c9403b8012 0x12fc278860f0d32 0x17743388ab7112e 0xc1c277805b87b2)) (q (w 0x78c0f68b528107 0x28fc5e383550117 0x176403b88530216 0x1de0368aa70b02) (w 0xdac1c88af70131 0x9c462686170d4e 0x20c57c84ef11be 0xa0c0008aa700ee))))) (q (q (q (q (w 0x223403688e1014e 0x162c33d88d711b6 0x1a4203bc00915fe 0x193432d84b5041e) (w 0x23e2b885810c92 0x20e1838c130105 0x59c43280810f31 0x27c14b81988103)) (q (w 0x2464028a1100f6 0x1db400184bb1995 0x153c3c2878d0122 0x17435a8a6109ba) (w 0x13bc626844d0102 0x2bfc3c88525040e 0xd1415b808f004e 0xda001c0011002))) (q (q (w 0x13bc5b88c4d0722 0x19cc30c403795f2 0xc42d8001006e 0x9c15b808f0106) (w 0xec400834500ee 0x240108023197e 0x23242c68c028007 0xd9c15a8a050ee6)) (q (w 0x1fe41b6836f0462 0xc4432d8bf302b6 0xf642e78ad907f2 0x17644cb830704e2) (w 0x1f2c39a857f0a4a 0x20041a288050eca 0xc2444688db11ba 0x1e444708a61154e)))) (q (q (q (w 0x2eda01bc06d15fe 0x1f3401dc969096a 0xba4077808480ef 0xd0403b83f904ee) (w 0xdc46f8a0f14ba 0x2384530800109ba 0x2344446806d011a 0x1e4433d88d711b6)) (q (w 0xde400834515fe 0x20dc09480f3007d 0xc4419e8bf302b6 0xc1c1fc89530b9e) (w 0x23bc2928089132e 0x23d45308aa71122 0xfe0048aff0f22 0x8c4174813b0355))) (q (q (w 0x297403b83f904ee 0x137401f88f314f6 0x1ec2838a610002 0x22444758c5311ea) (w 0x1e44292867b11de 0xd144028a1115fe 0x125c3db80371002 0x32fc01180030afe)) (q (w 0x2ed201fc0090042 0xb7c3cc80b707da 0x2004366893902ce 0x8c203bc6af0da6) (w 0x298404f84dd0756 0x149403b805d0d6a 0x1ec0138aff0f22 0x1de1fc88051422)))))))) (q (q (q (q (q (q (q (w 0x164c18b85ab0019 0x7540ed88a5034a 0x20640087a70d9a 0xc1c609807700b5) (w 0x1de2ec80091732 0x27c04884dd0135 0x1e4402e86b514c2 0x284403d802715fe)) (q (w 0xcc190405d900a 0x17449f8939128a 0x149433d800100ee 0x1edc40083450f4e) (w 0xce004857f092e 0xcf45f98a8b1079 0x2a9c5b885cf0622 0x216c5e383071826))) (q (q (w 0x2fc4350405d804e 0x193432d84b517ae 0x17449085730c92 0xadc0408033123e) (w 0xd140118037007e 0x8424b87b71002 0x24001857f197e 0x8e266888e8007)) (q (w 0x2400180450041 0x96c4e388368067 0x144151851d00e2 0x2c9a01bc0ed01e6) (w 0xda01fc0510a2a 0x1764028a471422 0x193432484db0975 0x1dbc602837b073e)))) (q (q (q (w 0x1624171872f0fc2 0x8dc32482a9000a 0x1f642b9825103ae 0x20041a28bf7056e) (w 0x2e8407b80f5100a 0x125400d8542800b 0x11c12880628037 0x2fdc3ec80f503ae)) (q (w 0x143406f40198032 0x2bfc3e5801a808f 0x66402688c68037 0xeac217404d80f2) (w 0x1e440ca8065118e 0x28443b2804d15fe 0xac02b4063900a 0xae1ec83e5130a))) (q (q (w 0x29c202bc4cd036d 0x14e429f84b51846 0x15e02b87710886 0x193432d84b50665) (w 0x1ad451c85070c92 0x21e443f8883056e 0x196400834510e6 0x28240e2871917e9)) (q (w 0x21f4402876510f6 0x21bc459815e80ef 0xfa03cc6b50a0e 0x28e4324407b9626) (w 0x1444b4887f0cb6 0x20640083451626 0x10443f8cfd00ad 0x1ad4283887d110e))))) (q (q (q (q (w 0x20041a288791106 0x472020c5d919e6 0x28e415b8b6901da 0xd143d386af05d6) (w 0x9d400040579002 0x2261358000810b 0x2046c9750001 0x2be4000409184da)) (q (w 0x26e4368000812b 0x204fc0b50001 0x4dc00040a183d6 0x2ae51980008153) (w 0x79a000c04f0001 0x6c122827f05c6 0xeec03e8687024e 0x1fb400585090a1a))) (q (q (w 0x21ac57f86b10e6a 0x16b4674887510fa 0x21fc17c895b1106 0x17646748009110e) (w 0xdbc16681e68037 0xd5c16a81fb03f2 0x1ca451b81a506a2 0x28c39a80c51416)) (q (w 0x324000887b0e1e 0x181c43a887d10d6 0x9340164001856e 0x1f6439a81390146) (w 0x8cc000817b15fe 0x221c439857f0be6 0x244ad887510fe 0x6c30382f919d2)))) (q (q (q (w 0x39c536810e8003 0x181c43a8cc10e1e 0x2bfc39a80a30086 0x21d4443801b0002) (w 0x666b8ce90012 0xa0c13f836d0139 0x2bfc1538bf30fda 0xc24015401b8632)) (q (w 0x2c3407988391826 0xc2016c57f16d2 0x108407688390a3a 0xb402f88ff12da) (w 0x1abc17589bb11ce 0x662016c00119d2 0x1d7403180318032 0x1ad40268b69028a))) (q (q (w 0x176401688fd012e 0x241c480889511ce 0x1d9435782eb1376 0xb60008ce9100a) (w 0x2c345d885cf12fd 0x15fc00840438bde 0x10e0008ce90086 0x1a6c34c8b910815)) (q (w 0x25c35a82b70a0e 0xb4188804311fa 0x1f5c483887511ce 0x2c0008ce9092e) (w 0x158c04285f8805b 0xc241ec8b13087a 0x10e2bf8b0d1826 0xdac5cb404f8002)))))) (q (q (q (q (q (w 0x4027801080bf 0x18e0018872809f 0x33a4001408599d2 0x13fc5c88ad8813b) (w 0x2dc55380ed12e6 0x33cc35a83630a0e 0x27443e888310f2 0x125c3eb872b0bb2)) (q (w 0x435782eb19d2 0x21415b857f0bde 0x21e2016c02d009e 0xb4008404f812e) (w 0xb666b800b0002 0x28e5898c131885 0x2b62c485830c91 0x3dc36282ad0061))) (q (q (w 0x56c5b3825506da 0x2b435789bb1642 0xc615b8801068a 0xb400082490fb5) (w 0x24431b40af88d2 0x24630484a10866 0x29fc2ee80891135 0x15fc0008c0f0c0e)) (q (w 0x2bc016817b005a 0x401681110afe 0xb666b88728003 0x21d2044cce9002a) (w 0x335c06e40af99ae 0x5417c80510a0e 0x14a058cce90002 0x21bc076884b0082)))) (q (q (q (w 0x1c941b583710a0e 0x21d45d680dd0f7e 0x5417c88871196 0x335c15b8ce90002) (w 0x10600080b10112 0xdb410981d501fd 0x2fcc0ad81a506de 0xd1405686af05d6)) (q (w 0x102029c2b71002 0xe3c4b940418016 0x22601a80ab18fe 0x30c5e8889707b1) (w 0x274c1a881f70466 0x4e46498a0b0e52 0x5b41cc873501da 0x22442583710ff2))) (q (q (w 0x21d417c88871196 0xd40634089856e 0x5443980890152 0x335c0208ce90002) (w 0x5466b82028083 0x56020800119d2 0x5467480830001 0x3cc1e088388083)) (q (w 0x5402083b703a6 0x10667488e7056e 0x23f4041cb0d00c1 0xc4401e85070d6a) (w 0x2542f7897f0082 0x106000801519d2 0x400a80cb011d 0x22667488e7056e))))) (q (q (q (q (w 0xedc0e980190bd9 0xadc2ec808911fe 0x2d8a00ccce911ce 0x284c4f286710b32) (w 0x108441c408f8a3a 0xc4404488ff011e 0x21d448380410032 0x33a400a800111ce)) (q (w 0x10661d8b6e8033 0xa044c05310e5 0x400a8ce90106 0x642c580890107) (w 0x1ad443c40898002 0xf40208507161a 0x20c4418973105e 0x17bc0448311062e))) (q (q (w 0x6400a8001012a 0x304c03f805a807b 0x106000801519d2 0x5540178a4d0115) (w 0x183421b80a11546 0x15c400a80010082 0x1c403d402f807a 0xbe4674806f00ba)) (q (w 0xbc00c80150002 0x20bc18b80528083 0x3202dc58b0782 0x741f78053062e) (w 0x39200ec58b0b8e 0x16c00e8b53178e 0x21ec441887d10d6 0xf4017804110e6)))) (q (q (q (w 0x6600a80010032 0x181c055862f1605 0x400a8019006a 0x193200cc00b19ae) (w 0xd1415b87d90392 0x18c473401d9002 0x33a419b802f99d2 0x10666b8336807b)) (q (w 0x1abc4dd804d0289 0x102026c8050eca 0x2f9400a404199d2 0x600c82f90002) (w 0x220c28385ad00ad 0x21fc439895b01ba 0xbe46748009110e 0x403240158002))) (q (q (w 0x304c27d4019802a 0x1cc1f8809b0026 0x2f6456484fa8027 0x10c429c40579826) (w 0x1334033405780ae 0x4c02b8001096a 0x16e00380150002 0x24140ba80930009)) (q (w 0x160008ce91206 0xf467480190006 0xc5c00b405b80b6 0x2244283851d106e) (w 0x5e67488e711de 0x12dc0f781b502b5 0x192438482fb055e 0x25a41ed865b0926))))))) (q (q (q (q (q (q (w 0x2c4c1eb801716c6 0x20041a288050146 0x29ec47888ef1122 0x33a4473800111e6) (w 0x5443988ed11ea 0x5341ac401780b6 0x2b44548031125a 0x1764008345056e)) (q (w 0x25a40a6851d1455 0x12432d809917e6 0x2b433d85730c92 0x1f44008345056e) (w 0xe52031caff0e6a 0x1f6405980f501ee 0x24ac4c6896d1392 0x1abc4dd8ce900c6))) (q (q (w 0x20041a282b7015a 0x2bfc39a807d00ba 0x14b43ec40638002 0x75c66585291142) (w 0x1cd403e805d00c6 0x1edc400834515fe 0x2fda02ec0011792 0xc843bf8055075a)) (q (w 0x1edc456893f128a 0xd1415b80ad1792 0x172031c0011002 0x1403184691626) (w 0xc5c417405d8cf6 0x204283851d063e 0x21d4441887b10d6 0x16c00a8ce900ba)))) (q (q (q (w 0xd1400b82b7015a 0x1200ac0011002 0xf467480190042 0x335c005805b002a) (w 0x1cd409388ce802b 0x3c057401795fe 0x2bca00ccce9002a 0x14401f8507014a)) (q (w 0xf657f87910cee 0x177c2ed801d11fd 0x23244ac8745083a 0x2bfc3e5840507f6) (w 0x7648388050eca 0x7413b804d015d 0x1b0c53084dd0052 0x225401e88fd139a))) (q (q (w 0x2bfc3e587911202 0x6448388050eca 0x241447380150b02 0x66005800119d2) (w 0x54674800f0059 0xfc4e08836803b 0x1604439802f03d2 0x435789bb002a)) (q (w 0x42c084ef19ae 0x256a00ec01d002a 0xbe4674800f19ae 0x2022007c58b00a6) (w 0x141c42280a5156a 0x13bc02881e9007e 0x29c1d68b328053 0x192444187cb1192))))) (q (q (q (q (w 0x22044178a130cb6 0x16ac04e886b10f2 0x2bfc3c88029001a 0x20041a286af0da6) (w 0xc5c18c8311056e 0x42c0858b00a6 0x5400c801d001e 0xb2006c00b19ae)) (q (w 0x1b6a00acce90012 0x20da00cc00d05f2 0x2fcc5ab83111426 0x1f3c3338ce911ce) (w 0x10400680150cce 0x21f42d6801a803b 0x21d443f888710d6 0x74674800919ae))) (q (q (w 0x335c441401b801a 0x33a400d80298012 0x33a400480ae8037 0x6e005801a805b) (w 0x33cc0d8807900ed 0x14241b6815b10f2 0x21ac43e8047010e 0x3745d6895b110e)) (q (w 0x7400088751102 0x6c2c58ce90012 0x6e66b800d05f2 0x6e00d8ce90051) (w 0x2f5c350845d0119 0x6e005801a8053 0x23f2012c02515e5 0x1e440128029012e)))) (q (q (q (w 0x34674866715fe 0xda012c01b0002 0x3417c8b67008a 0x400c857d003a) (w 0xce2017c6af1376 0x171c1c8838f1956 0x285c5928b970a0e 0x2bfc3c8802f0622)) (q (w 0x400c857d001a 0x29242838caa806f 0xf61dd873d13da 0x43338029006d) (w 0x33a40194037801a 0x285c28e882c8083 0x9c0178311062e 0xdc00ec01d001a))) (q (q (w 0x96012801b0082 0xa2013c05f13ed 0x335c013804f0cce 0x340008ce9004a) (w 0xe3c07440258036 0xc440e58b250722 0x3417c802f003a 0x241c00080190afa)) (q (w 0x241c020888319d2 0x9466b888319d2 0x3e2006c00b0036 0x5c1b786c50dba) (w 0x274c00f8ce90012 0xadc39286af05d6 0x7e432680bf0016 0x20a443f865f0ae6)))))) (q (q (q (q (q (w 0x1c9443e886b1102 0x20041a282f912b6 0x435782eb13a6 0xb46748009110e) (w 0x3a00bc015056e 0x144406a400f8016 0x3c00b81c3088a 0x256c00a800d005a)) (q (w 0x33a4004888705f2 0xd1c392400f99ae 0x2f450480ed0bce 0x2774015887900d2) (w 0x1a9c5bf884b0bf6 0xdac1b8886f04f6 0x2eb402c815b0f6e 0x220444382f91792))) (q (q (w 0x417c887312b6 0x340168ce90012 0x3e0058cd7001e 0x3443980750065) (w 0x335c67488e7001e 0x122415f8c12802b 0x11a41348507133a 0x3467488e7010a)) (q (w 0x15f436d8cd7001e 0x54007800105f2 0x1466b8222802b 0x3400a800f006a) (w 0x7e402a8030800b 0xbac0d2805303aa 0x2b45e487b70d5e 0x5e4008345056e)))) (q (q (q (w 0xc16f851d04d1 0x33a4454804b1086 0xadc05686af0da6 0x5c18b8801068a) (w 0x19ec00a80351a92 0x4006861b001e 0x12405d81bc8033 0x1e9c35786d30ae6)) (q (w 0x20041a282b7015a 0x1474492401b862a 0xc5c67488410006 0x5401a8d49002e) (w 0x3430d800f0cf6 0x1d241fe401d800a 0x6c60281d50fca 0xc5400c801d0ae6))) (q (q (w 0x186c6a480170626 0xd143d3867b006a 0xadc007800d1002 0x1b6c66b8005002a) (w 0x3c00082f90afa 0x6941888696800b 0x168458181f70ce6 0x16fc01a8581012a)) (q (w 0x122404f806a802f 0x289c283861b133a 0x9ec56840198b7e 0x2c94188801902b6) (w 0x33a400285bf002e 0x5435782eb0002 0x6005800f001a 0x240008cbf10e1))))) (q (q (q (q (w 0x10c002ccd719d2 0x4c01180568017 0x140058001000e 0x2c4c01d84fe800f) (w 0x1c46c8b2901da 0xd14507806d11a2 0x21c400580051002 0x1e65f8cd70002)) (q (w 0x1c36d80110af9 0x142003ccbf000a 0x32fc000800700da 0x1841e9803e8017) (w 0x2c942838152801b 0xa1401e8311142e 0x234c00680a5102a 0x1c00588e119d2))) (q (q (w 0x40698001000a 0x16000828d197e 0x2423480910fb5 0x40028ce910e2) (w 0x1b406b400799ae 0x1b6c67480090002 0x33a400284690012 0x406980070afa)) (q (w 0x21c403a8008800f 0x1c0028ce90002 0x21c2002ccbf19ae 0x33a465f88d30006) (w 0x82001c0050002 0x33a44698871019a 0xc65f80050002 0x680803919ae)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,(R u34 Z1811 34),Z2763⟩,⟨⟨Z329,Z3976,Z329,Z329⟩,Z1199,(R Z2006 u111 111),Z3087⟩,⟨⟨Z543,Z4071,Z543,Z543⟩,(R (R Z1364 u31 31) u59 59),(R (R u107 Z2220 107) u123 123),Z3498⟩,⟨Z703,(R u126 Z1533 126),(R (R Z2539 u97 97) u114 114),Z3739⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3910,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),Z1855,Z2878⟩,⟨⟨Z380,Z3997,Z380,Z380⟩,Z1227,Z2040,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z593,Z4109,Z593,Z593⟩,Z1407,Z2269,Z3577⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1595 95) 127),(R (R Z2642 u119 119) u123 123),Z3774⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,Z1059,Z1894,Z2921⟩,⟨⟨(R u1 Z423 1),(R Z4022 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,(R u107 Z2093 107),Z3319⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,Z1442,(R (R Z2327 u110 110) u125 125),Z3620⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1663 1) 34),Z2679,Z3810⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R u98 Z1943 98),Z2981⟩,⟨⟨Z491,Z4046,Z491,Z491⟩,(R u18 Z1305 18),(R u34 Z2134 34),Z3437⟩,⟨Z652,Z1481,(R u48 Z2448 48),Z3682⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1768 u43 43),Z2719,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,(R u98 Z1827 98),Z2782⟩,⟨⟨Z333,(R Z3981 u23 23),Z333,Z333⟩,(R Z1205 u23 23),Z2011,(R Z3094 u59 59)⟩,⟨⟨(R u107 Z547 107),Z4076,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u95 Z1373 95),(R u48 Z2235 48),Z3519⟩,⟨(R Z720 u110 110),(R u126 Z1539 126),(R u34 (R u18 Z2561 18) 34),Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),Z1872,(R Z2884 u55 55)⟩,⟨⟨Z398,Z4007,Z398,Z398⟩,Z1234,Z2047,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z600,Z4125,Z600,Z600⟩,Z1424,Z2283,Z3589⟩,⟨Z777,(R u95 Z1600 95),(R (R Z2646 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3938,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1070,(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),(R Z4029 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1271,Z2100,Z3327⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,Z1453,(R u48 Z2333 48),Z3637⟩,⟨Z805,(R u34 Z1714 34),Z2690,Z3823⟩⟩,⟨⟨⟨Z287,Z3959,Z287,Z287⟩,(R u82 Z1121 82),Z1958,Z2994⟩,⟨⟨(R Z509 u66 66),Z4051,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),(R u98 Z2152 98),Z3460⟩,⟨Z659,(R Z1498 u125 125),(R u48 Z2456 48),Z3690⟩,⟨(R u82 Z901 82),Z1779,(R (R Z2726 u55 55) u61 61),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u98 Z1837 98),(R u126 Z2793 126)⟩,⟨⟨Z341,Z3985,Z341,Z341⟩,Z1214,(R u48 Z2020 48),Z3112⟩,⟨⟨(R u107 Z556 107),Z4091,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1394,(R u48 Z2242 48),Z3546⟩,⟨Z724,(R u126 Z1546 126),(R (R Z2615 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3921,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,Z1880,Z2904⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,Z1241,(R Z2059 u112 112),(R u63 Z3269 63)⟩,⟨⟨Z613,Z4130,Z613,Z613⟩,Z1430,(R Z2299 u61 61),Z3602⟩,⟨Z783,Z1620,Z2655,Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3943 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1081 18),(R u34 Z1910 34),Z2948⟩,⟨⟨(R u65 Z447 65),Z4034,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,Z2109,Z3337⟩,⟨Z638,(R (R Z1469 u31 31) u61 61),(R u48 Z2384 48),Z3644⟩,⟨Z817,(R u34 (R Z1729 u2 2) 34),(R Z2695 u114 114),Z3830⟩⟩,⟨⟨⟨Z300,Z3964,Z300,Z300⟩,Z1161,(R Z1979 u55 55),(R u126 Z3003 126)⟩,⟨⟨Z517,Z4059,Z517,Z517⟩,(R u82 Z1328 82),(R Z2166 u110 110),Z3465⟩,⟨Z665,Z1503,Z2488,Z3704⟩,⟨(R u82 Z907 82),(R u107 Z1790 107),(R (R Z2747 u119 119) u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3903,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u98 Z1841 98),(R Z2802 u114 114)⟩,⟨⟨Z346,Z3989,Z346,Z346⟩,Z1218,(R u48 Z2028 48),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,Z1401,(R u107 Z2257 107),Z3564⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1588 95) 127),Z2623,Z3763⟩⟩,⟨⟨⟨Z172,Z3925,Z172,Z172⟩,(R Z1044 u23 23),Z1887,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,(R Z4017 u23 23),Z406,Z406⟩,Z1251,Z2083,(R u63 Z3273 63)⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,Z1438,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3616⟩,⟨(R u48 Z787 48),(R Z1630 u31 31),Z2670,Z3805⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3947,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,(R u18 Z1293 18),(R u34 Z2122 34),Z3385⟩,⟨Z646,(R u95 Z1474 95),(R u63 Z2396 63),Z3663⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3837⟩⟩,⟨⟨⟨Z315,Z3969,Z315,Z315⟩,(R Z1178 u119 119),Z1985,(R Z3015 u114 114)⟩,⟨⟨(R Z534 u43 43),Z4063,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1341,(R u107 Z2211 107),Z3491⟩,⟨Z671,(R Z1525 u62 62),Z2513,Z3733⟩,⟨Z926,Z1799,(R (R Z2752 u119 119) u125 125),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,(R u34 Z1812 34),(R Z2778 u62 62)⟩,⟨⟨Z330,Z3977,Z330,Z330⟩,Z1200,(R (R Z2008 u111 111) u119 119),Z3091⟩,⟨⟨Z544,Z4073,Z544,Z544⟩,(R (R Z1366 u31 31) u59 59),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3500⟩,⟨Z705,Z1534,(R u34 (R u18 Z2551 18) 34),Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),Z1866,(R Z2880 u55 55)⟩,⟨⟨Z383,Z3998,Z383,Z383⟩,Z1228,Z2041,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z594,Z4110,Z594,Z594⟩,Z1412,(R Z2275 u112 112),Z3578⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1597 95) 127),(R Z2643 u119 119),Z3784⟩⟩,⟨⟨⟨Z194,Z3935,Z194,Z194⟩,Z1063,Z1898,Z2922⟩,⟨⟨(R u1 Z424 1),(R Z4024 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,(R u107 Z2094 107),Z3321⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,Z1443,(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R u48 Z796 48),(R u34 (R u1 Z1666 1) 34),Z2680,Z3813⟩⟩,⟨⟨⟨Z244,Z3956,Z244,Z244⟩,(R u82 Z1115 82),(R u98 Z1944 98),(R Z2990 u62 62)⟩,⟨⟨Z492,Z4047,Z492,Z492⟩,(R u18 Z1306 18),(R u34 Z2135 34),Z3445⟩,⟨Z653,(R u95 Z1484 95),(R u48 Z2449 48),Z3684⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1770 u43 43),(R (R Z2721 u55 55) u61 61),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u98 Z1828 98),Z2783⟩,⟨⟨Z334,(R Z3982 u23 23),Z334,Z334⟩,Z1210,(R u48 Z2013 48),(R Z3096 u59 59)⟩,⟨⟨(R u107 Z548 107),Z4077,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1375,(R u48 Z2236 48),Z3521⟩,⟨(R Z721 u110 110),(R u126 Z1541 126),Z2594,Z3747⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),Z1874,Z2897⟩,⟨⟨Z399,Z4008,Z399,Z399⟩,Z1235,Z2053,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z604,Z4127,Z604,Z604⟩,Z1427,Z2285,Z3591⟩,⟨Z778,Z1606,Z2647,Z3791⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3940,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1074,(R Z1904 u97 97),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),(R Z4030 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,(R u107 Z2102 107),Z3328⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,Z1455,(R u48 Z2342 48),Z3639⟩,⟨Z808,(R u34 Z1719 34),Z2691,Z3826⟩⟩,⟨⟨⟨Z288,Z3961,Z288,Z288⟩,(R u95 Z1157 95),Z1959,Z2995⟩,⟨⟨(R Z510 u66 66),Z4053,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),(R u98 Z2157 98),Z3462⟩,⟨Z660,Z1500,(R u48 Z2458 48),Z3691⟩,⟨(R u82 Z902 82),(R u107 Z1780 107),Z2732,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3900 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R u98 Z1838 98),(R u126 Z2794 126)⟩,⟨⟨Z342,Z3986,Z342,Z342⟩,Z1215,Z2021,Z3113⟩,⟨⟨(R u107 Z557 107),Z4093,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1395,(R Z2247 u43 43),Z3547⟩,⟨Z726,Z1547,(R (R Z2616 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3922 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,Z1881,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,Z1242,(R Z2063 u112 112),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z614,Z4131,Z614,Z614⟩,Z1432,(R Z2300 u61 61),Z3613⟩,⟨(R u48 Z784 48),Z1623,Z2656,Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3944,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4035,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,(R Z2115 u97 97),Z3339⟩,⟨Z639,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3649⟩,⟨(R Z828 u112 112),(R u98 Z1735 98),(R Z2696 u114 114),Z3831⟩⟩,⟨⟨⟨Z302,Z3965,Z302,Z302⟩,(R u95 Z1163 95),(R Z1982 u55 55),(R u126 Z3004 126)⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,(R u82 Z1329 82),(R u107 Z2198 107),Z3467⟩,⟨Z667,Z1508,Z2499,Z3706⟩,⟨(R u82 Z910 82),Z1791,(R (R Z2748 u119 119) u125 125),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3904,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),Z1850,Z2859⟩,⟨⟨Z347,Z3991,Z347,Z347⟩,Z1223,(R u48 Z2029 48),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z568,Z4104,Z568,Z568⟩,Z1403,(R u107 Z2258 107),Z3572⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1589 95) 127),Z2624,Z3764⟩⟩,⟨⟨⟨Z173,Z3926,Z173,Z173⟩,(R Z1046 u23 23),Z1888,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4018 u23 23),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1254,(R Z2086 u43 43),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z619,Z4147,Z619,Z619⟩,Z1439,(R (R Z2324 u110 110) u111 111),Z3617⟩,⟨(R u48 Z790 48),(R Z1631 u31 31),Z2671,Z3806⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3949,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),(R u98 Z1932 98),Z2965⟩,⟨⟨Z469,Z4042,Z469,Z469⟩,(R u18 Z1297 18),(R u34 Z2125 34),Z3390⟩,⟨Z648,(R u95 Z1475 95),(R u63 Z2398 63),Z3665⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2706,Z3839⟩⟩,⟨⟨⟨Z318,Z3971,Z318,Z318⟩,Z1182,Z1988,Z3071⟩,⟨⟨(R Z536 u43 43),Z4065,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1343,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3493⟩,⟨Z694,(R Z1526 u62 62),Z2525,Z3735⟩,⟨Z937,(R u34 Z1801 34),Z2753,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3885,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z953,(R u34 Z1813 34),(R Z2779 u62 62)⟩,⟨⟨Z331,Z3978,Z331,Z331⟩,Z1202,(R (R Z2009 u111 111) u119 119),(R Z3092 u59 59)⟩,⟨⟨(R u107 Z545 107),Z4074,(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3505⟩,⟨Z718,(R u126 Z1535 126),(R u34 (R u18 Z2557 18) 34),Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3913,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1000 82),Z1867,(R Z2881 u55 55)⟩,⟨⟨Z392,Z4005,Z392,Z392⟩,Z1229,Z2043,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z595,Z4111,Z595,Z595⟩,Z1413,Z2276,Z3579⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1598 95) 127),(R Z2644 u123 123),Z3786⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3936,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1064,(R Z1900 u97 97),Z2932⟩,⟨⟨(R u1 Z426 1),(R Z4026 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1267,Z2096,Z3323⟩,⟨⟨Z630,Z4158,Z630,Z630⟩,Z1445,(R u48 Z2330 48),Z3633⟩,⟨(R u48 Z797 48),(R u34 (R u1 Z1668 1) 34),Z2681,Z3816⟩⟩,⟨⟨⟨Z275,Z3957,Z275,Z275⟩,(R u82 Z1119 82),(R u98 Z1950 98),(R Z2991 u62 62)⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,Z1311,(R u98 Z2145 98),Z3447⟩,⟨Z654,(R u95 Z1485 95),(R u48 Z2450 48),Z3686⟩,⟨(R u18 Z894 18),(R u107 Z1777 107),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3897,(R u65 Z28 65),(R u65 Z28 65)⟩,Z967,(R u98 Z1829 98),(R u126 Z2787 126)⟩,⟨⟨Z335,Z3983,Z335,Z335⟩,Z1211,(R u48 Z2016 48),Z3097⟩,⟨⟨(R u107 Z551 107),Z4079,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u95 Z1379 95),(R u48 Z2240 48),Z3524⟩,⟨(R Z722 u110 110),(R u126 Z1542 126),Z2597,Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3918,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),Z1875,Z2898⟩,⟨⟨Z400,Z4009,Z400,Z400⟩,Z1236,Z2056,(R u63 Z3235 63)⟩,⟨⟨Z606,Z4128,Z606,Z606⟩,Z1428,Z2294,Z3596⟩,⟨Z780,Z1617,Z2652,Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3941,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1076,Z1905,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),(R Z4031 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,(R u107 Z2103 107),Z3333⟩,⟨⟨Z634,Z4163,Z634,Z634⟩,Z1464,(R u48 Z2344 48),Z3641⟩,⟨Z814,(R u34 Z1720 34),Z2692,Z3828⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3962,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1158,Z1962,(R u126 Z2997 126)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,(R u82 Z1323 82),(R u98 Z2158 98),Z3463⟩,⟨Z663,Z1501,(R u48 Z2459 48),Z3697⟩,⟨(R u82 Z903 82),(R u107 Z1781 107),Z2736,Z3858⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u18 Z972 18),(R u98 Z1839 98),Z2795⟩,⟨⟨Z344,Z3987,Z344,Z344⟩,Z1216,(R u48 Z2025 48),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u107 Z558 107),Z4095,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1399,(R u107 Z2252 107),Z3553⟩,⟨Z735,(R u127 (R u95 Z1583 95) 127),(R (R Z2619 u55 55) u59 59),Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1032,Z1882,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,Z1247,Z2064,(R u63 Z3271 63)⟩,⟨⟨Z616,Z4141,Z616,Z616⟩,Z1433,(R Z2302 u61 61),Z3614⟩,⟨Z785,(R Z1628 u31 31),Z2664,Z3801⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3945,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2117,Z3341⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3651⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R Z2697 u114 114),Z3833⟩⟩,⟨⟨⟨Z305,Z3966,Z305,Z305⟩,(R u95 Z1169 95),(R Z1983 u55 55),Z3007⟩,⟨⟨Z524,Z4061,Z524,Z524⟩,(R u82 Z1332 82),(R u107 Z2200 107),Z3488⟩,⟨Z668,Z1512,Z2511,Z3725⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u107 Z1792 107),(R Z2749 u119 119),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3906,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),Z1852,Z2871⟩,⟨⟨Z352,Z3993,Z352,Z352⟩,Z1224,(R u48 Z2031 48),(R Z3123 u128 128)⟩,⟨⟨Z588,Z4106,Z588,Z588⟩,Z1404,(R u107 Z2259 107),Z3574⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1592 95) 127),Z2630,Z3765⟩⟩,⟨⟨⟨Z174,Z3928,Z174,Z174⟩,Z1053,Z1892,Z2912⟩,⟨⟨(R u1 Z420 1),(R Z4019 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1256,(R Z2088 u43 43),Z3317⟩,⟨⟨Z620,Z4149,Z620,Z620⟩,Z1440,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3618⟩,⟨(R u48 Z792 48),(R u95 Z1634 95),Z2673,Z3808⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3951,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),(R u98 Z1937 98),Z2968⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,(R u18 Z1299 18),(R u34 Z2128 34),Z3422⟩,⟨Z650,Z1478,(R u63 Z2402 63),Z3670⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z2707,Z3840⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3973,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1196,Z1997,Z3085⟩,⟨⟨Z539,Z4067,Z539,Z539⟩,Z1344,(R (R u107 Z2218 107) u111 111),Z3495⟩,⟨Z700,(R u126 Z1530 126),(R (R Z2537 u97 97) u114 114),Z3737⟩,⟨(R Z938 u23 23),(R u34 Z1802 34),Z2756,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,(R u98 Z1826 98),(R u126 Z2781 126)⟩,⟨⟨Z332,Z3979,Z332,Z332⟩,(R Z1203 u23 23),(R (R Z2010 u111 111) u119 119),(R Z3093 u59 59)⟩,⟨⟨Z546,Z4075,Z546,Z546⟩,(R u95 Z1372 95),Z2223,Z3517⟩,⟨(R Z719 u110 110),(R u126 Z1536 126),(R u34 (R u18 Z2560 18) 34),Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),Z1868,(R Z2883 u55 55)⟩,⟨⟨Z395,Z4006,Z395,Z395⟩,Z1230,Z2044,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z598,Z4112,Z598,Z598⟩,Z1415,Z2281,Z3582⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1599 95) 127),(R (R Z2645 u119 119) u123 123),Z3787⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3937,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1065,(R Z1901 u97 97),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),(R Z4028 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1268,Z2097,Z3325⟩,⟨⟨Z631,Z4159,Z631,Z631⟩,Z1452,(R u48 Z2331 48),Z3635⟩,⟨Z804,(R u34 (R u1 Z1669 1) 34),Z2682,Z3817⟩⟩,⟨⟨⟨Z277,Z3958,Z277,Z277⟩,(R u82 Z1120 82),(R Z1955 u110 110),(R u126 Z2992 126)⟩,⟨⟨Z498,Z4050,Z498,Z498⟩,(R u82 Z1316 82),(R u98 Z2151 98),Z3458⟩,⟨Z657,(R u95 Z1487 95),(R u48 Z2453 48),Z3688⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,(R (R Z2724 u55 55) u61 61),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3898,(R u65 Z29 65),(R u65 Z29 65)⟩,Z969,(R u98 Z1836 98),(R u126 Z2788 126)⟩,⟨⟨Z336,Z3984,Z336,Z336⟩,Z1212,(R u48 Z2019 48),Z3111⟩,⟨⟨(R u107 Z554 107),Z4083,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u95 Z1384 95),(R u48 Z2241 48),Z3525⟩,⟨(R Z723 u110 110),(R u126 Z1545 126),Z2598,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3919,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),Z1877,Z2901⟩,⟨⟨Z401,Z4010,Z401,Z401⟩,Z1239,(R Z2058 u112 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z612,Z4129,Z612,Z612⟩,Z1429,(R Z2297 u61 61),Z3598⟩,⟨(R u48 Z781 48),Z1618,Z2653,Z3797⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3942,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1077 18),(R u34 Z1906 34),Z2946⟩,⟨⟨(R u65 Z446 65),(R Z4032 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,(R u107 Z2106 107),Z3335⟩,⟨⟨Z637,Z4165,Z637,Z637⟩,(R Z1468 u31 31),(R Z2354 u62 62),Z3642⟩,⟨Z815,(R u34 Z1723 34),Z2693,Z3829⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3963 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u95 Z1160 95),Z1971,(R u126 Z2998 126)⟩,⟨⟨Z513,Z4057,Z513,Z513⟩,(R u82 Z1325 82),(R u98 Z2163 98),Z3464⟩,⟨Z664,Z1502,(R u48 Z2460 48),Z3703⟩,⟨(R u82 Z906 82),(R u107 Z1789 107),Z2745,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3902,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R u98 Z1840 98),(R u126 Z2799 126)⟩,⟨⟨Z345,Z3988,Z345,Z345⟩,Z1217,(R u48 Z2026 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z559,Z4097,Z559,Z559⟩,Z1400,(R u107 Z2253 107),Z3559⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1586 95) 127),(R (R Z2620 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨Z139,Z3924,Z139,Z139⟩,Z1043,Z1886,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z405,Z4014,Z405,Z405⟩,Z1248,Z2070,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z617,Z4143,Z617,Z617⟩,Z1436,Z2320,Z3615⟩,⟨(R u48 Z786 48),(R Z1629 u31 31),Z2665,Z3803⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3946,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4038,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),(R u34 Z2119 34),Z3384⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R Z2699 u114 114),Z3835⟩⟩,⟨⟨⟨Z309,Z3967,Z309,Z309⟩,(R u95 Z1172 95),(R Z1984 u55 55),(R u126 Z3010 126)⟩,⟨⟨Z529,Z4062,Z529,Z529⟩,(R u82 Z1334 82),(R u107 Z2205 107),Z3489⟩,⟨Z670,Z1514,Z2512,Z3726⟩,⟨Z917,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z1854,Z2875⟩,⟨⟨Z353,Z3994,Z353,Z353⟩,Z1226,Z2034,(R u126 Z3221 126)⟩,⟨⟨Z590,Z4108,Z590,Z590⟩,Z1406,Z2265,Z3575⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1594 95) 127),(R (R Z2641 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,Z1057,Z1893,Z2920⟩,⟨⟨(R u1 Z421 1),(R Z4020 u23 23),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,(R u107 Z2091 107),Z3318⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,Z1441,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3619⟩,⟨(R u48 Z793 48),(R Z1658 u128 128),Z2678,Z3809⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3953,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R u98 Z1938 98),Z2969⟩,⟨⟨Z489,Z4045,Z489,Z489⟩,(R u18 Z1303 18),(R u34 Z2131 34),Z3424⟩,⟨Z651,Z1479,(R u48 Z2446 48),Z3680⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,Z2710,Z3841⟩⟩,⟨⟨⟨Z328,Z3975,Z328,Z328⟩,Z1197,(R (R Z2005 u111 111) u119 119),Z3086⟩,⟨⟨(R u107 Z542 107),Z4069,(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3496⟩,⟨Z702,Z1532,(R (R Z2538 u97 97) u114 114),Z3738⟩,⟨(R Z940 u23 23),(R u34 Z1810 34),Z2757,Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
