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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (lf 1466531) (lf 56630687899719) (lf 127558852591782)) (node (node (lf 43432789794827) (lf 119856968712216) (lf 43432789794827) (lf 43432789794827)) (lf 12685025453) (lf 7315529805) (lf 13577380161132188794928)) (node (node (lf 47830433718291) (lf 16644333688) (lf 47830433718291) (lf 47830433718291)) (lf 7852236853) (lf 120410953392339) (lf 1056833)) (node (node (lf 120407194820755) (lf 14362124374) (lf 120407194820755) (lf 120407194820755)) (lf 12685107371) (lf 136903761928345) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 127007486173319) (lf 128108608430249)) (node (node (lf 113810124955783) (lf 119857237147676) (lf 113810124955783) (lf 113810124955783)) (lf 35737416605713) (lf 43435743043599) (lf 1666395641519816786)) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501828630) (lf 14564368595) (lf 3211535)) (node (node (lf 12684861581) (lf 128658296356966) (lf 12684861581) (lf 12684861581)) (lf 12685107381) (lf 14698586269) (lf 3342667))) (node (node (node (lf 900803498022609030) (lf 3473791) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879653513) (lf 15638077641) (lf 130307900334283)) (node (node (lf 7674638256168252850316) (lf 119857371365406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 62127843434573) (lf 136905641320629)) (node (node (lf 119309428007049) (lf 126456320278586) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136297) (lf 12617996333166656798742) (lf 3490079)) (node (lf 720663361889681550) (lf 1532087) (lf 6375989279) (lf 3539287))) (node (node (node (lf 13624270987) (lf 9664503824) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 120410416455883) (lf 16175177963)) (node (node (lf 14161207443) (lf 1335363) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 132505178595473) (lf 136905574121688)) (node (node (lf 32437673615379) (lf 14362001475) (lf 32437673615379) (lf 32437673615379)) (lf 136902151184537) (lf 8120901719) (lf 3359031)) (node (lf 2214797329) (lf 12953526449) (lf 827491) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 56630687883271) (lf 62129454243913)) (node (node (lf 96216999387275) (lf 133051108442136) (lf 96216999387275) (lf 96216999387275)) (lf 15906218125) (lf 15906480331) (lf 132507057660081)) (node (node (lf 47832447000599) (lf 1425475) (lf 47832447000599) (lf 47832447000599)) (lf 12685090997) (lf 133604958691475) (lf 3227907)) (node (node (lf 120409073868939) (lf 136353804124246) (lf 120409073868939) (lf 120409073868939)) (lf 846779546229620890) (lf 1794139) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3342709) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 1035945575462789254) (lf 136904835670185)) (node (node (lf 7600842263877932630150) (lf 131951865233436) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62126769446929) (lf 12322848423038629232654) (lf 134706483716307)) (node (node (lf 118209782210711) (lf 12214640694) (lf 118209782210711) (lf 118209782210711)) (lf 101717107957927) (lf 1777877) (lf 3277077)) (node (node (lf 18144022454287) (lf 131957099724906) (lf 18144022454287) (lf 18144022454287)) (lf 106115557138589) (lf 1745053) (lf 3457359))) (node (node (node (lf 1006739467) (lf 85771570872336) (lf 1006739467) (lf 1006739467)) (lf 15637749897) (lf 15638012041) (lf 129758144512170)) (node (node (lf 1812111379) (lf 131951999451166) (lf 1812111379) (lf 1812111379)) (lf 7084346957107568115856) (lf 5436465169) (lf 16712114357)) (node (node (lf 7969822186296669536392) (lf 136351925076026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023593) (lf 119311441649815) (lf 3227941)) (node (lf 35736342749213) (lf 1499295) (lf 1585337443887480864) (lf 3359067))) (node (node (node (lf 7453250302387237781643) (lf 133050571571216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913990596238000266) (lf 129206375243915) (lf 15906726061)) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 1080978823225868432) (lf 1121530463204868280)) (node (node (lf 50031738740763) (lf 16107044931) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405433594008) (lf 8120901717) (lf 3506487)) (node (lf 88521357598865) (lf 680003) (lf 1892455) (lf 3359079)))) (node (node (node (node (lf 89070240874630) (lf 3457393) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 118211393167559) (lf 108807456308923179341512744)) (node (node (lf 113809185431687) (lf 10940022812) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 14027432077) (lf 132506990543024)) (node (node (lf 30238650327047) (lf 1425509) (lf 30238650327047) (lf 30238650327047)) (lf 16443154581) (lf 133605361344659) (lf 3326211)) (node (node (lf 8043618172539944263818) (lf 131956025983066) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738222026781) (lf 1558297154224209946) (lf 3260741))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 3825606697) (lf 5973352521) (lf 1117024664621220008)) (node (node (lf 82209907429036952849072136) (lf 10940039198) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524493969) (lf 113813078204559) (lf 133605831098546)) (node (node (lf 1253401) (lf 133053121708086) (lf 1253401) (lf 1253401)) (lf 12282388631) (lf 16443416725) (lf 3293467)) (node (node (lf 10551960966121102983182) (lf 136355548954736) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 12953559197) (lf 778327) (lf 3162451))) (node (node (node (lf 2885902347) (lf 11678122000) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 58829174317131) (lf 129207784521898)) (node (node (lf 5570224147) (lf 1425571) (lf 5570224147) (lf 5570224147)) (lf 63225610018867) (lf 7583965257) (lf 66528305946681)) (node (node (lf 17044376608787) (lf 119859653066816) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184567) (lf 118761685926038) (lf 3162407)) (node (lf 35736342749201) (lf 35738222010417) (lf 63229100089443) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (lf 7315234859) (lf 129207314768011) (lf 1080994218401956012)) (node (node (lf 10182981059645284720658) (lf 15436374118) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1482805) (lf 63228026200147) (lf 16376496316)) (node (node (lf 87421711769747) (lf 119860592590926) (lf 87421711769747) (lf 87421711769747)) (lf 33539064487963) (lf 8120901657) (lf 3391803)) (node (lf 106113677861009) (lf 696397) (lf 1612345848116068390) (lf 3506535)))) (node (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (lf 56628540137479) (lf 118210990497927) (lf 132506789404873)) (node (node (lf 96217938911371) (lf 105563585773596) (lf 96217938911371) (lf 96217938911371)) (lf 11745452175) (lf 1695823) (lf 64329148555347)) (node (node (lf 84023517546404981246148614) (lf 16241770610) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772796951) (lf 5973385299) (lf 3514795)) (node (node (lf 86322065875085) (lf 15704342629) (lf 86322065875085) (lf 86322065875085)) (lf 11658617006051033448476) (lf 14698504347) (lf 3211591))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 14564270279) (lf 1630362445917470794)) (node (node (lf 114909770817679) (lf 105563719991326) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849681) (lf 114363102445710) (lf 13724904574675183108148)) (node (node (lf 101715631349911) (lf 113262180548666) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136309) (lf 48934106488855) (lf 3359007)) (node (lf 10805829783) (lf 1581243) (lf 6376087631) (lf 3408215))) (node (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (lf 102815948431499) (lf 58829174300683) (lf 59930564993069)) (node (node (lf 12013707411) (lf 12483584058) (lf 12013707411) (lf 12013707411)) (lf 63225610002451) (lf 132505178595533) (lf 13872528070710125068344)) (node (node (lf 50029725442067) (lf 131954281152576) (lf 50029725442067) (lf 50029725442067)) (lf 136902151184565) (lf 1777753) (lf 3244331)) (node (lf 2214830105) (lf 11806492703664571351072) (lf 133606435250403) (lf 3440993))) (node (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 1053962173263995018) (lf 62129722499121)) (node (node (lf 117108525703317) (lf 16107462768) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 63228026183699) (lf 1056889)) (node (node (lf 120407060603027) (lf 131955220676686) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001626) (lf 136903762043081) (lf 3277117)) (node (lf 417827) (lf 1745101) (lf 128108608413863) (lf 3342697))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3178861) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1859747) (lf 56630687948871) (lf 127008761233574)) (node (node (lf 43432789794823) (lf 126454038577176) (lf 43432789794823) (lf 43432789794823)) (lf 11879686285) (lf 5436448781) (lf 13577380161131920359472)) (node (node (lf 17044108140551) (lf 12215238710) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 133605092925651) (lf 3162371)) (node (node (lf 120407194820747) (lf 128657222615126) (lf 120407194820747) (lf 120407194820747)) (lf 103916399648939) (lf 1117012018962530504) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3228021) (lf 9597689991) (lf 9597689991)) (lf 6715398561535624495238) (lf 127008023044231) (lf 136905372803273)) (node (node (lf 113811198697607) (lf 10469810204) (lf 113811198697607) (lf 113811198697607)) (lf 62126769446957) (lf 12322848423588720623686) (lf 1666395641519816754)) (node (node (lf 118208171532435) (lf 113261912113206) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501730326) (lf 1745107) (lf 3244303)) (node (node (lf 6936696433977169445004) (lf 131956831289446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 1794253) (lf 3359055))) (node (node (node (lf 900812294115631238) (lf 3506559) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 14027399305) (lf 130307900137643)) (node (node (lf 7674638256168252850312) (lf 10604027934) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 5436465225) (lf 16443662549)) (node (node (lf 6789122479188201341064) (lf 128655343566906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 12617996332616565440534) (lf 3522847)) (node (lf 1318945) (lf 1532079) (lf 5973352481) (lf 3178841))) (node (node (node (lf 11476885643) (lf 126453501706256) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 129206509478091) (lf 132507057873101)) (node (node (lf 12013756563) (lf 13825064995) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 50029859659795) (lf 14630469699) (lf 50029859659795) (lf 50029859659795)) (lf 136901614182553) (lf 5973401625) (lf 3408183)) (node (lf 4362346521) (lf 869298094524989600) (lf 860261) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 98530627489893313900199942) (lf 66527500755017)) (node (node (lf 113809185431691) (lf 136349643374616) (lf 113809185431691) (lf 113809185431691)) (lf 8707709976289488486540) (lf 13758980237) (lf 132506789224625)) (node (node (lf 30238650327059) (lf 13825851470) (lf 30238650327059) (lf 30238650327059)) (lf 12416622741) (lf 133605361377491) (lf 3260675)) (node (node (lf 6862900449933387776138) (lf 14630559834) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1548349) (lf 50033349713947) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 1646665) (lf 1117024664621465768)) (node (node (lf 7600842271574581174410) (lf 133051376877596) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11216124826914660876304) (lf 114912858300615) (lf 134156727894226)) (node (node (lf 118209782145159) (lf 126456051843126) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957911) (lf 16443449557) (lf 3211543)) (node (node (lf 18144022421519) (lf 133056611369066) (lf 18144022421519) (lf 18144022421519)) (lf 12953559221) (lf 1679517) (lf 3490127))) (node (node (node (lf 1812062219) (lf 86871082516496) (lf 1812062219) (lf 1812062219)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 1062978719843958954)) (node (node (lf 5570207763) (lf 133051511095326) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320616) (lf 62127843434513) (lf 1117027414004367540)) (node (node (lf 7969822190145161576584) (lf 12885450816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023577) (lf 118211661586583) (lf 3260709)) (node (lf 2214846493) (lf 1433759) (lf 12987084340326780502048) (lf 3391835))) (node (node (node (lf 86321394720907) (lf 136349106503696) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 129207314800843) (lf 16175177933)) (node (node (lf 15944596496403) (lf 14630469667) (lf 15944596496403) (lf 15944596496403)) (lf 133603213598867) (lf 1728595) (lf 2007277)) (node (node (lf 50031738707987) (lf 16241279043) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405433495704) (lf 5973385241) (lf 3522871)) (node (lf 88521223381137) (lf 811075) (lf 57731273482311) (lf 3408231)))) (node (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 98967590600866) (lf 127007486189767) (lf 108807751456828358694338600)) (node (node (lf 96217938927759) (lf 11678220316) (lf 96217938927759) (lf 96217938927759)) (lf 97318524477583) (lf 1941709) (lf 132506722107568)) (node (node (lf 47830836371463) (lf 15436464230) (lf 47830836371463) (lf 47830836371463)) (lf 9002857885867424759956) (lf 981902380739747986) (lf 3350935)) (node (node (lf 1286173) (lf 133055537627226) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 12765570287405265141786) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 3288670217) (lf 7047094345) (lf 1925227)) (node (node (lf 97316511015053) (lf 11678236702) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849705) (lf 114363102478534) (lf 2007157)) (node (node (lf 48932092846101) (lf 136351656640566) (lf 48932092846101) (lf 48932092846101)) (lf 12282290327) (lf 1761367) (lf 3391773)) (node (node (lf 10551960966121102950414) (lf 136355683172466) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 12685058205) (lf 778319) (lf 3277139))) (node (node (node (lf 5033385995) (lf 100065222246416) (lf 5033385995) (lf 5033385995)) (lf 10994520700901422022666) (lf 58829979623499) (lf 1941613)) (node (node (lf 3422773267) (lf 12214255651) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 5436416017) (lf 66527500640313)) (node (node (lf 32437673631771) (lf 12885729344) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297257) (lf 972895731106496662) (lf 3211559)) (node (lf 2214846481) (lf 35738222010401) (lf 106993846205060452603936802) (lf 3539291))) (node (node (node (lf 112710479126669) (lf 11678187544) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 1053962173398221003) (lf 1974385)) (node (node (lf 86321931657363) (lf 15704342563) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 63228026216531) (lf 1056863)) (node (node (lf 87421711769739) (lf 13825253454) (lf 87421711769739) (lf 87421711769739)) (lf 32439015923739) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 864779649745649816) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3211625)))) (node (node (node (node (lf 4764852231) (lf 3424627) (lf 4764852231) (lf 4764852231)) (lf 10847144904496058220550) (lf 127007083520135) (lf 132506789404841)) (node (node (lf 113810124955787) (lf 10469531676) (lf 113810124955787) (lf 113810124955787)) (lf 11745419407) (lf 44535523139655) (lf 64329148555315)) (node (node (lf 118207768879251) (lf 16644423800) (lf 118207768879251) (lf 118207768879251)) (lf 31339772698647) (lf 7852433491) (lf 3547567)) (node (node (lf 12684894365) (lf 16107044965) (lf 12684894365) (lf 12684894365)) (lf 11658630518499183001628) (lf 120410684874907) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 15638012103) (lf 1630362445917470762)) (node (node (lf 6493974569610265067656) (lf 10603749406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 113813011087502) (lf 13724918087123332661300)) (node (node (lf 101715094462601) (lf 117660227125306) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 47834326425623) (lf 3408159)) (node (lf 10805829775) (lf 1581239) (lf 6376087583) (lf 3424599))) (node (node (node (lf 13624254603) (lf 113259361976336) (lf 13624254603) (lf 13624254603)) (lf 129204227498123) (lf 58829979607051) (lf 62129722466349)) (node (node (lf 14161191059) (lf 12885426211) (lf 14161191059) (lf 14161191059)) (lf 63225878437907) (lf 114912858316945) (lf 13872528070709319761976)) (node (node (lf 32437539397643) (lf 133053792796736) (lf 32437539397643) (lf 32437539397643)) (lf 136901614280857) (lf 5973401685) (lf 3309867)) (node (lf 35736342732817) (lf 11806492703664571285536) (lf 128658297348258) (lf 3473761))) (node (node (node (lf 17043571204107) (lf 10201096216) (lf 17043571204107) (lf 17043571204107)) (lf 11879686315) (lf 1679437) (lf 62129454063665)) (node (node (lf 954862087519248530) (lf 16241279011) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639445) (lf 102157552558725185994768402) (lf 8658034753)) (node (node (lf 102814874558603) (lf 133054732320846) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272302936090) (lf 119311441666201) (lf 3350935)) (node (lf 811043) (lf 14228750536) (lf 127558852821190) (lf 3391851))))) (node (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (lf 10773348927599370633250) (lf 47834057990151) (lf 1908841)) (node (node (lf 9961593089371192508422) (lf 128653061865496) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 15906250925) (lf 14027432139) (lf 132507057856721)) (node (node (lf 30238650343447) (lf 12483674170) (lf 30238650343447) (lf 30238650343447)) (lf 12685058227) (lf 118211795902611) (lf 3187075)) (node (node (lf 120409073901723) (lf 131955757547606) (lf 120409073901723) (lf 120409073901723)) (lf 12550824107) (lf 977398781112287384) (lf 3506497))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (lf 8486322021408760414342) (lf 963883583378350214) (lf 136905372803241)) (node (node (lf 113811198828687) (lf 126454307012636) (lf 113811198828687) (lf 113811198828687)) (lf 35737416572945) (lf 12322848423588720623630) (lf 1666395641519685682)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 1396146124410372118) (lf 16443416787) (lf 3326223)) (node (node (lf 1302559) (lf 133056342933606) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 14698520733) (lf 3408207))) (node (node (node (lf 900812294652502150) (lf 3539327) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 15638143177) (lf 129207851638955)) (node (node (lf 7674638256168252833928) (lf 126454441230366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 62127843434569) (lf 16443662517)) (node (node (lf 7969714099905612644488) (lf 131953878499386) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 119311441748167) (lf 3178789)) (node (lf 18144022470681) (lf 1532063) (lf 1585337443887546448) (lf 3211609))) (node (node (node (lf 13624369291) (lf 128652524994576) (lf 13624369291) (lf 13624369291)) (lf 8633913991695816810658) (lf 113813212455051) (lf 132507057873069)) (node (node (lf 14161240211) (lf 13825761358) (lf 14161240211) (lf 14161240211)) (lf 133602810945683) (lf 132505178546321) (lf 136905573990584)) (node (node (lf 32437673615371) (lf 15435874371) (lf 32437673615371) (lf 32437673615371)) (lf 7084382990303170461848) (lf 66526426882121) (lf 3424567)) (node (lf 4362346513) (lf 581699) (lf 893029) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 98531217785703672605851654) (lf 66527500754985)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 11879702699) (lf 1712333) (lf 132506990739664)) (node (node (lf 47830836371475) (lf 14362722390) (lf 47830836371475) (lf 47830836371475)) (lf 16443187381) (lf 120410953375891) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 126458467762266) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 35738222026805) (lf 1558297154224275530) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (lf 3825541159) (lf 5973286983) (lf 1080992019110232232)) (node (node (lf 7600842271574581174406) (lf 136349911810076) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 97318524526737) (lf 114912858300559) (lf 134156727894194)) (node (node (lf 6715326495144419672198) (lf 128655075131446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416639143) (lf 2007253) (lf 3490073)) (node (node (lf 17044242358287) (lf 136355146301546) (lf 17044242358287) (lf 17044242358287)) (lf 106115557073053) (lf 119860996178076) (lf 3539279))) (node (node (node (lf 2885804043) (lf 9663963152) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 1663051) (lf 129758144315562)) (node (node (lf 1812127763) (lf 136350046027806) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 7583965261) (lf 2039929)) (node (node (lf 7969822190145161560200) (lf 113262583201856) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94300641436780481642561560) (lf 118761685926086) (lf 3309861)) (node (lf 35736342749209) (lf 864793395251757214) (lf 1585337443484827680) (lf 3440987))) (node (node (node (lf 112709673787531) (lf 85772107743256) (lf 112709673787531) (lf 112709673787531)) (lf 3288703019) (lf 120410416439435) (lf 16175177901)) (node (node (lf 29139004497941) (lf 14631067738) (lf 29139004497941) (lf 29139004497941)) (lf 6863008549520194945170) (lf 50033618231379) (lf 2007229)) (node (node (lf 50031738707979) (lf 16643981379) (lf 50031738707979) (lf 50031738707979)) (lf 1531963) (lf 8120901705) (lf 3211577)) (node (lf 106113677893785) (lf 598083) (lf 1612345848116297798) (lf 3424615)))) (node (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 113812943986823) (lf 108807751488355205353373736)) (node (node (lf 113810124972175) (lf 100066027552796) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 1679501) (lf 1085497268139327664)) (node (node (lf 47832447049751) (lf 15704899690) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 1089990970819895442) (lf 3449251)) (node (node (lf 10478020867438799962132) (lf 136354072559706) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35738221977629) (lf 14698569931) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046832169) (lf 7047159881) (lf 59930565173323)) (node (node (lf 97316511015049) (lf 100066161770526) (lf 97316511015049) (lf 97316511015049)) (lf 106114751783057) (lf 936862535504150670) (lf 66528306159701)) (node (node (lf 84628054252200188107210772) (lf 105565599039546) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515577) (lf 48934106587207) (lf 3490077)) (node (lf 10551960965571011592206) (lf 12684992669) (lf 778271) (lf 3342675))) (node (node (node (lf 5033517067) (lf 102264245534736) (lf 5033517067) (lf 5033517067)) (lf 10994736873683535806474) (lf 58829979639883) (lf 62129722712141)) (node (node (lf 5570256915) (lf 12215148598) (lf 5570256915) (lf 5570256915)) (lf 32439284424723) (lf 7583965201) (lf 13872528070710125199448)) (node (node (lf 50029859676187) (lf 126456722931776) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297241) (lf 118761685827734) (lf 3309863)) (node (lf 4362346527) (lf 35738221944865) (lf 106994141352965631956762658) (lf 3318163))) (node (node (node (lf 918828891648401546) (lf 100065759117336) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702989) (lf 981897982156300426) (lf 62129722695761)) (node (node (lf 117108257235091) (lf 15704809578) (lf 117108257235091) (lf 117108257235091)) (lf 4094074931) (lf 50033618214931) (lf 25636634718)) (node (node (lf 120407194837147) (lf 126457662455886) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 136903762043093) (lf 3522875)) (node (lf 319523) (lf 1679561) (lf 128108608643271) (lf 3260777)))) (node (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 113811198697611) (lf 113260167282716) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 44535523139599) (lf 64329148424243)) (node (node (lf 118208171548823) (lf 102266795671606) (lf 118208171548823) (lf 118208171548823)) (lf 11437233557518980268054) (lf 7852466261) (lf 3383707)) (node (node (lf 10537312397) (lf 16241279077) (lf 10537312397) (lf 10537312397)) (lf 12953559227) (lf 120410617757850) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 13490512009) (lf 1630362445917274154)) (node (node (lf 7674566190327676371080) (lf 113260301500446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 1712209) (lf 16712114419)) (node (node (lf 119307280507017) (lf 119859250413626) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558553) (lf 12617996333166656897094) (lf 3440927)) (node (lf 10671579279) (lf 1581231) (lf 6376054863) (lf 3473751))) (node (node (node (lf 10403045515) (lf 117657408552976) (lf 10403045515) (lf 10403045515)) (lf 102816082649227) (lf 99740291179273090748661770) (lf 13429720636300764741676)) (node (node (lf 10403111059) (lf 12886237248) (lf 10403111059) (lf 10403111059)) (lf 92487031319405306755432466) (lf 132505178595529) (lf 136905641238745)) (node (node (lf 50029725442059) (lf 136352327729216) (lf 50029725442059) (lf 50029725442059)) (lf 106115288604825) (lf 66526426882133) (lf 3211569)) (node (lf 2214830097) (lf 11806492703664302850080) (lf 133056343859362) (lf 3490145))) (node (node (node (lf 17043571204103) (lf 113259898847256) (lf 17043571204103) (lf 17043571204103)) (lf 12684992683) (lf 5436448843) (lf 13577380161132188991568)) (node (node (lf 1237015) (lf 16241680498) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 102158438002440724053245970) (lf 1056881)) (node (node (lf 120407060603019) (lf 136353267253326) (lf 120407060603019) (lf 120407060603019)) (lf 1414162721943142426) (lf 136903762043033) (lf 3375425)) (node (lf 1368227) (lf 1630279) (lf 127558852821158) (lf 3441003))))) (node (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 1384611) (lf 56630151012359) (lf 66528037642343)) (node (node (lf 87420906365067) (lf 131951596797976) (lf 87420906365067) (lf 87420906365067)) (lf 15906349229) (lf 1679563) (lf 132507057856689)) (node (node (lf 47830836387863) (lf 12886327360) (lf 47830836387863) (lf 47830836387863)) (lf 16443154611) (lf 133605361361107) (lf 3195139)) (node (node (lf 120409073868947) (lf 133055269191766) (lf 120409073868947) (lf 120409073868947)) (lf 12550758555) (lf 1117012018828214424) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 1035941177416278150) (lf 132506789159081)) (node (node (lf 6420178585566483398790) (lf 128653330300956) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446953) (lf 12322848423588720590862) (lf 1666395090623021106)) (node (node (lf 118208171532423) (lf 119858981978166) (lf 118208171532423) (lf 118208171532423)) (lf 12416639155) (lf 14295916693) (lf 3522833)) (node (node (lf 18144022454295) (lf 136354877866086) (lf 18144022454295) (lf 18144022454295)) (lf 12685107357) (lf 1794205) (lf 3440975))) (node (node (node (lf 1138699) (lf 83572547584016) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 14564270217) (lf 129758144512202)) (node (node (lf 1204243) (lf 128653464518686) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 7583965263) (lf 16712114389)) (node (node (lf 7969822190145161576596) (lf 133053390143546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 119311441748119) (lf 3195173)) (node (lf 18144022470673) (lf 1499311) (lf 1585337443887546400) (lf 3293529))) (node (node (node (lf 13624500363) (lf 131951059927056) (lf 13624500363) (lf 13624500363)) (lf 8633859947400709554314) (lf 129207314784459) (lf 15906726093)) (node (node (lf 14161436819) (lf 14362001443) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 941365585509941392) (lf 136904768684216)) (node (node (lf 50029859659787) (lf 15704342595) (lf 50029859659787) (lf 50029859659787)) (lf 9150449853405433594024) (lf 66526426882073) (lf 3473719)) (node (lf 88521357631641) (lf 614467) (lf 958565) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 1482921) (lf 98531217821732469624815622) (lf 66528037642281)) (node (node (lf 96216999387271) (lf 10469269532) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510351) (lf 15906513101) (lf 132506990739632)) (node (node (lf 47832446984211) (lf 14631157850) (lf 47832446984211) (lf 47832446984211)) (lf 12685058197) (lf 133605092909203) (lf 3293443)) (node (node (lf 8043618172539944263826) (lf 128657491050586) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35738222026797) (lf 1558297154224275482) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (lf 7046766631) (lf 7047028807) (lf 1117020816129196200)) (node (node (lf 7600842271574514024582) (lf 10603487262) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030849709) (lf 114912858267791) (lf 134156727763122)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639127) (lf 1745045) (lf 3522841)) (node (node (lf 10551960966121102983190) (lf 133057014022256) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 12953559213) (lf 778331) (lf 3211601))) (node (node (node (lf 5033287691) (lf 10939924496) (lf 5033287691) (lf 5033287691)) (lf 58827831877675) (lf 50033081294923) (lf 1062978719843958954)) (node (node (lf 3422740499) (lf 1425443) (lf 3422740499) (lf 3422740499)) (lf 32439284441139) (lf 5436448785) (lf 66528306077785)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 972895731106496662) (lf 3326245)) (node (lf 2214846489) (lf 1581121) (lf 1859683) (lf 3473755))) (node (node (node (lf 112710479093899) (lf 86871619387416) (lf 112710479093899) (lf 112710479093899)) (lf 4094009387) (lf 129206509461643) (lf 15906480301)) (node (node (lf 46731190542357) (lf 15435874339) (lf 46731190542357) (lf 46731190542357)) (lf 8929043885775664726162) (lf 63227757764691) (lf 1941693)) (node (node (lf 85231410240267290920763402) (lf 117661569302606) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 33539064487979) (lf 5973286937) (lf 3359035)) (node (lf 106113677893777) (lf 630857) (lf 1612345848116297766) (lf 3457383)))) (node (node (node (node (lf 1543626759) (lf 3359091) (lf 1543626759) (lf 1543626759)) (lf 56628540153895) (lf 127008023060679) (lf 136905372803303)) (node (node (lf 113811198713999) (lf 102265050841116) (lf 113811198713999) (lf 113811198713999)) (lf 96218744414351) (lf 15906480269) (lf 1990771)) (node (node (lf 47832446984199) (lf 16107552880) (lf 47832446984199) (lf 47832446984199)) (lf 31339772796967) (lf 1744981) (lf 3482023)) (node (node (lf 10478020867438799962124) (lf 15435874405) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 35738221912093) (lf 14698569883) (lf 3162439))) (node (node (node (lf 9740205152083657170950) (lf 3416479) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046897705) (lf 14027399367) (lf 59930565173291)) (node (node (lf 114908697059465) (lf 102265185058846) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607919) (lf 114363102478478) (lf 66528306159669)) (node (node (lf 84628054252200188107210760) (lf 12482797626) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558581) (lf 48934106587159) (lf 3522845)) (node (lf 10805829787) (lf 7084401006900703232156) (lf 6376087639) (lf 3359063))) (node (node (node (lf 9597722763) (lf 105562780467216) (lf 9597722763) (lf 9597722763)) (lf 129204361732267) (lf 50033081278475) (lf 62129722712109)) (node (node (lf 5570453523) (lf 12482723875) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 101553901283135817486237712) (lf 13872528070710125199416)) (node (node (lf 32437539397651) (lf 128655746220096) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703129) (lf 118211594469526) (lf 3162411)) (node (lf 35736342732825) (lf 35737953509409) (lf 106994141370980030466244642) (lf 3375457))) (node (node (node (lf 918828892453707914) (lf 102264782405656) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 1053955576194228362) (lf 62129722695729)) (node (node (lf 99516339658901) (lf 16107044899) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 63227757748243) (lf 8658034801)) (node (node (lf 102814874558611) (lf 128656685744206) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001642) (lf 119311441764505) (lf 3178813)) (node (lf 352291) (lf 1745097) (lf 128108608643239) (lf 3309929)))) (node (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 118211393151111) (lf 136904835915945)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 44535523106831) (lf 63228563054643)) (node (node (lf 118207768879239) (lf 105565330604086) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501828646) (lf 5973385237) (lf 3326217)) (node (node (lf 12684861589) (lf 16643981413) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 1794261) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (lf 12416589993) (lf 14564335817) (lf 1630361895557480490)) (node (node (lf 7674638247921714299016) (lf 117658348077086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 5436465229) (lf 136905641320661)) (node (node (lf 101715094446217) (lf 12483076154) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 12617996333166656897046) (lf 3473695)) (node (lf 10671546511) (lf 1581215) (lf 6376054815) (lf 3490135))) (node (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 99740291233316286277107722) (lf 13429734148748914294828)) (node (node (lf 12013723795) (lf 548899) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 114912858284177) (lf 136905641238713)) (node (node (lf 50031738724379) (lf 13825065027) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 5973401673) (lf 3277107)) (node (lf 4362346525) (lf 12953559217) (lf 133056612294818) (lf 3514795))) (node (node (node (lf 43432789811215) (lf 117657945423896) (lf 43432789811215) (lf 43432789811215)) (lf 15906218155) (lf 7315497035) (lf 13577380161132188991536)) (node (node (lf 17044108140563) (lf 16643981347) (lf 17044108140563) (lf 17044108140563)) (lf 4094074901) (lf 102158438020455122562727954) (lf 8657969217)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 12685107379) (lf 136903762026649) (lf 3408193)) (node (lf 1400995) (lf 56630151028807) (lf 1044962122311188646) (lf 3457387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19724dac50b0a99 0xaa448349b78bca 0x26ee2d984a29373 0xfac2f649bd898e) (w 0x7ec2f749bf87ca 0x10fc1fd49c183ea 0x12ec21b84b69387 0x271e41d87e8938b)) (q (w 0x1df439cc83b0e71 0x1df24e5c1af1393 0x15c444349cd9076 0x5a40d749cf9362) (w 0x25242d781d513a3 0x29a4e9c995119a 0x136c25b49d580be 0x1e1a4ecc09713af))) (q (q (w 0x276e1ee87878e36 0x1d041ee87190f09 0x277e418882e93bb 0x20c440749e18f02) (w 0x10fc2c3480f905e 0x27962ec85fa93c7 0x1f624f3c57b07f5 0x172c417c82f1062)) (q (w 0x27ae30386d493d3 0x27b64c681691281 0x6cc4f7c7390fad 0x1c7441c86f493e3) (w 0x27ce41d882c8e3b 0x20e24fac83b0fad 0x1bd43eb89f79076 0x20b24fdc5cb13f3)))) (q (q (q (w 0x20ec3b749fd938e 0x232426a884a8edf 0x1e4c3ea874c93ff 0x1fba500c3f3040a) (w 0x28162f98a038e2e 0x1bd44fbc9f71059 0x27cc3b04a0793d6 0x282611e863093e7)) (q (w 0x270a505c0290971 0x283e25c8a0d890a 0x107c1fd84650021 0x20ec4064a118822) (w 0x136c26f83fa9427 0x285e23283fa942b 0x201250cc71b0e85 0xfcc32e878f1056))) (q (q (w 0x286e42186f48cbb 0x1d0c37a871b1089 0x28761c888a88e87 0x6c250fc11f0aa9) (w 0x288e0ea8a2182d2 0x2302507ca0f0975 0x27ea512c5af0b6a 0x289e49d89490ac2)) (q (w 0xf742e586d30d05 0x1b4e3be87d7101a 0x28a610082eb0021 0x1552515c33f063d) (w 0x1fa2516c437087e 0xfea509c67d1426 0x28be21b842709b2 0x28c60e781050365))))) (q (q (q (q (w 0x1bc2519c30305d9 0x1df251ac27d04fe 0x19843464a378ede 0x28362908a0c9473) (w 0x1aba51dc57d0dcd 0x19843234a3d8d7a 0x290631186e0947f 0x290e1df83bd1165)) (q (w 0x291608e857b0289 0x1e14523c7df0fb9 0x1ea640987a89493 0x21e2525c7011171) (w 0x1f7c3d54a4d8e02 0x293e38088988f57 0x172238ac7150ec9 0x16dc460476593de))) (q (q (w 0x1f2641d87c894a3 0x1c643b94a538fae 0x1dc641b877094ab 0x29543e84a578e76) (w 0x2966380893494ab 0x4252dc70112a1 0x237400848ed91da 0x236646c801094bb)) (q (w 0x814394880b0e95 0x107425940f181e2 0x297e41f86f48e53 0x279a530c46d1299) (w 0x29241ed49e78aee 0x29962d8894e94c7 0x16c44b780a51219 0x644005818e94cf)))) (q (q (q (w 0x22f42df896e831f 0x17042de88be8323 0x60c00841918322 0x20ec3b04a698302) (w 0x29ae4f086d88ec3 0x1d0419187190ed1 0x1eee41887ba94db 0x29c62a08a6f8e7a)) (q (w 0x20b4539c83b0f6d 0x29de38a873c94eb 0x210246ac8d50021 0x1eec3d34a799026) (w 0x249419f898894f7 0x168c1fd4a7d929e 0x24942b0893294ff 0x2a0e53987d69503))) (q (q (w 0x1d02542c3610299 0x15f43724a878e32 0x1db441a87469513 0x1f742e4476d840a) (w 0x1c343af47198e32 0x84a16ec74b05ba 0x1e2c1f9470d91d2 0x814389874e8ebf)) (q (w 0x1d3e35e86e48e27 0x24ea474c54b0975 0x26c52e4a8b8b62 0x26c04c890a951b) (w 0x2a36546894c951f 0x1922548c6bd0d59 0x20ec3d14a938bb2 0x2a5e41b87ca952b)))))) (q (q (q (q (q (w 0x104425c4a998f72 0x2a7635e86e09537 0x2a7e37b86ff12b9 0x129c550c7a90e7d) (w 0x2a9633586909547 0x2a9e38086f912b9 0xc3c297819f01f5 0x12cc03080a6861f)) (q (w 0x17044594aa98972 0x294445f4aab9216 0x16fc2dd897e94a3 0x273441c4a5194a2) (w 0x251a4e6c6f507b6 0x17c2556c8ab0722 0x27740d94aaf8c0e 0x2ac6468801093bb))) (q (q (w 0x22fa472c8e50021 0x231a559c5b10b6a 0x2ade4658ab58ba2 0x1a4a55cc5b51161) (w 0x14142a84a2f945e 0x8f43494abb8aee 0x11043174abd8472 0x210a55fc6910d1e)) (q (w 0x1d0c0d948438fbe 0x1bf437c89b09583 0x10fc22286929587 0x10fc24284e8958b) (w 0x2042563c4b90976 0x158448d4ac98e2e 0x18642254acb921a 0xa1c3264acd89ba)))) (q (q (q (w 0x203c36d428784fa 0x108425c480f8cfa 0xdac1078368959f 0xdae418881a86d3) (w 0x16602c805f0175 0xd9a40bc83b102d 0x11da40dc20d0422 0xb2223bc59d090e)) (q (w 0x107c01a4ad1847e 0x206441b8762806b 0x2b4e123844a8ec7 0x4256ac82d0db5) (w 0x12e256bc1270246 0x28dc1bc4ad9897a 0x1c0a56ec3d915b7 0xc3a28adf9066))) (q (q (w 0x20dc40c4ae1840a 0x2b8e14f86909033 0xa021c4470085 0x10a2381c7050e06) (w 0x1c1625d84b7086e 0x2b9619e833f1115 0x2b9e481833f120d 0x1dd2574c4dd07f5)) (q (w 0x80c2ee471b8e36 0x1dd638b87668bbb 0x139a575c46b0975 0x2bb634786910882) (w 0x2bbe02f80610ca1 0x1b6a578c33f07b9 0x1b6a2e6c5cd105e 0x19843244af38c0e))))) (q (q (q (q (w 0x1c5e38b878295eb 0x1e0e2d985b51179 0x2b7257bca2508d6 0x2042379c6f30722) (w 0xb5c37947178e2e 0x2b7633084e88de7 0x22d257cc33f1171 0xb5c3534afb8b6a)) (q (w 0x2bfe2cf8a7e95fb 0x153a55ccab90021 0x22ca580c9e70236 0x104457f4b038b6a) (w 0x2c1e40987fe960b 0xde23bac7750fdd 0x20dc3fd4b0985ae 0x2c2e30c868c8ff7))) (q (q (w 0x1a4a586c6530d19 0x20cc3d84b0f853e 0x181c2e647b18f16 0x20cc3ce45cd89aa) (w 0x2840528ab08f3b 0x2c4e235859c9623 0x12e258ac34312b9 0x10442aa4b178826)) (q (w 0x2c6e2d9894c9633 0x1fb258ec50b0b39 0x107425d4b1f9062 0x2c8e2d789509643) (w 0x22e2592c41107f5 0x2ca61e48b278b6a 0x2cae01780330aad 0x1544596c52907f5)))) (q (q (q (w 0x1672597c48d145a 0x254445c8b2b14d2 0x299446e85af0b6a 0x2cc620884b294d3) (w 0x2864a680a11519 0x12dc25d848d1649 0x22e428685010142 0x16cc2da8951129a)) (q (w 0x29a65328a690b5e 0x107411383cb164d 0xcc5948a6511ba 0x48c5934a8d9636) (w 0x16bc4a8850d0aae 0x23740088a8d14ca 0x16cc5308950964f 0x29a45938a618b5e))) (q (q (w 0x28365068554964f 0x2a345348a651656 0x2a3425c8b27005e 0x29a658d8b270056) (w 0x1a3434882430c5d 0x2c9e20f8556951b 0x29742aa84470069 0x14042868a1107f6)) (q (w 0xd6230846d11ba 0x155c2a884391659 0x118453480351423 0xfea01ac5b3129a) (w 0xd45324a698872 0x143405040359646 0x16bc2da89511172 0x12642588a650aae))))))) (q (q (q (q (q (q (w 0x12ea01acb1b006a 0x14344a688b90142 0x29942ab85b30b6a 0xfea01acb23006a) (w 0x12345978b1b8a46 0x2c144a84b298822 0xd42d9894d0b5e 0x26c474403594ca)) (q (w 0x22e446e8ad714c2 0xd42d9894d0b6a 0x2b5c53081830b3a 0xd446e85b51172) (w 0x25542e88956806b 0xcd430286e691bb 0x2986181836491d3 0x1b8437282470c59))) (q (q (w 0x299401a8b22965f 0x21c64388010806b 0xfcc0018adf0f15 0xb3c16a8ae08f17) (w 0x81e103801085ab 0x299648685b7121d 0x2b7e481833d10e5 0x171a591c5b31215)) (q (w 0x13542e54a6394c6 0x20563ef88149667 0x287a59ac50b0aa1 0x14b43554a1f93ce) (w 0x12ca59cc507166f 0x15e43704b3b88d6 0x91c3724b3d8c52 0x10e42a84b3f8dc2)))) (q (q (q (w 0xb741024b418aae 0xe061c086f085bb 0x16725a1c9ef0b8d 0x41c0d74b45890e) (w 0x20dc39d4b478b7e 0x1bd44fb86d89693 0x2d2e4fc85c693ef 0x16345a6ca971079)) (q (w 0x115c3c54b4f8dea 0x10dc3004b51889e 0x17643554b538882 0xc8453b81b296ab) (w 0x1bec53583d896af 0x18fc1b986a694d7 0x2d6e161868e96b3 0x2d76013843d0089))) (q (q (w 0x185c3494245848a 0x150454185ca96bf 0x1f2e5a487ca96c3 0x2d260b4859113a2) (w 0x2d8e27a84ed0f15 0x2d9622a81550b21 0x16343ff88130f9d 0x172a3e7c4550c7e)) (q (w 0x13240d887ff93de 0x54c0d74b6780fe 0x15c44f486da96d3 0x140423a49e98c0e) (w 0x8c0224b6b87f6 0x155a011c0c50182 0xac5544045883a 0x17425b4b6d8972))))) (q (q (q (q (w 0x294c2e34b6f80ca 0x1f7c40e4b718b1e 0x1e825b9c7d10d42 0xc22e87110ef6) (w 0x2dde333864696eb 0x20543ee4b7988c6 0x2dee285890e902b 0x181c5bec661122d)) (q (w 0x2e0653b832096ff 0x2df25c1c6650425 0x1ffc0d74b858dfa 0x2e1e263867c8fff) (w 0x29c608a8a71035d 0x2dfe3f88b7f0bd9 0x172a5c4c5d9166d 0x131c48b4b8b8986))) (q (q (w 0x20ec3eb86610b96 0x224a5c6c6f51072 0x175c2f64b8f8396 0x73c4394b918fca) (w 0x2e563208b369727 0x210e37a88430f7d 0x1d0c4e84b978a82 0x20f641e86f48e87)) (q (w 0x2e6645987431209 0xfca5cdc3a71125 0x51c43947958f2a 0x1abc1988550973b) (w 0x2e625cfc6bf0aea 0x2e8645985bb039e 0x1dec3da84fd16e1 0x40c07f80030e22)))) (q (q (q (w 0x15dc4398ba1039e 0x145c46789090aa2 0x22cc0b485af0a66 0x2e844394103920a) (w 0xf2408180fd0242 0x29e43f74103808e 0x181c2f687ef8dea 0x4844394a79922e)) (q (w 0x15642b885511747 0xba417380110206 0x2e7c48d86c30d5e 0x2cba081c69711a2) (w 0xb8c5c1cb3f1706 0x2e9651986e4973f 0x1abc2a880df173e 0x1b6a5cfc6bf0aea))) (q (q (w 0x245c30385ed13fa 0x2e9e33089fd9226 0x2ea61a1855707fa 0x44096809b0975) (w 0x21cc5d480df0a92 0x240c46885590aee 0x1b0c35585cf0d5e 0x27f41dc8ae69753)) (q (w 0x16a444949fd8cc2 0x27f45cc81cb1757 0x2e9a4fec5af1166 0x27f408e88730686) (w 0x3f42a683fd1206 0x1e40d949fd8aa2 0x19f425e85c3096e 0x1fa43a0883b101a)))))) (q (q (q (q (q (w 0x181c5bf85ed0fbe 0x16bc4898653122e 0x21cc08e88b30cc2 0xff407e89fd0ae2) (w 0x173c5d4854d0aa2 0x2e7c48d86c30d56 0x40e487810311a2 0x181c3a0ca130bd9)) (q (w 0x22cc0e78b4a8fd3 0x27f404a8adc93fb 0xfe42ac857f10e6 0x2b7634286e09427) (w 0x12ec35f8a13165e 0xc82509c4290966 0x45419a88130ece 0x19f445981431022))) (q (q (w 0x181c04a80b9016e 0x12f4489891709d2 0x2de16686530cc2 0x37c0088a8f025d) (w 0x2dc43940b991a2 0x4451480d91742 0x1d9e459811511a2 0x22c42881d313f5)) (q (w 0x1d9e25e88b30ece 0x10412583bf06d1 0x1a1434480b70426 0x13a406c82e50cca) (w 0x1d9c04d80950022 0x234448182270172 0x2b2c48d890d0932 0x21440e98b4a8083)))) (q (q (q (w 0x44547808b1166 0x2344357804105d2 0x2b2c361849907f2 0x284c21484b30976) (w 0x106487810314ca 0x2de30384c7101d 0x194c481834316fa 0x4a45d040b990e6)) (q (w 0x21cc48d80b905ce 0x14ac2bb85750d5e 0x155c2a680fd0ab2 0x15fc59740b99226) (w 0x40e4fe80d990e6 0x40c113c559165d 0x4240f18b608207 0x131c20180d906d3))) (q (q (w 0x16e435f8903122e 0x290c48382271226 0x1afc2dc8103034a 0x15fc43940d98cc2) (w 0x22cc5c68b2f039e 0x27d42e247678b72 0xf243b3480f9072 0x18943714227844e)) (q (w 0x89c3328213064e 0x1afc46880d905be 0x1d0206cc6bf0d5e 0x1efa113c607098e) (w 0x89c5be47678fbe 0x204632984030f7f 0x1b0c35585cf0f7d 0x2e5a3dfc6530806))))) (q (q (q (q (w 0x1efc4864813822a 0x1c6c42249f59236 0x284e37a837d13fb 0x2e448680d913e9) (w 0x243c020890b084e 0x42020c59f1226 0x154421380df08de 0x2e5402040b98a9a)) (q (w 0x3663c4876a8083 0x1dae37a8321108a 0x27d62a680310aa1 0xff4547c4bd0965) (w 0x2dfe0f18b4a96c3 0x2e3625b802d0965 0x2c9c20f80290975 0x240c0958556972f))) (q (q (w 0x2dc113834307fa 0x15d448588731236 0x27d45cb85590aee 0x241c1b48872816f) (w 0x40c59783bf0afe 0x1fa448d41038cc2 0x24425d83fd0206 0x194c5c684bd09d2)) (q (w 0x198448b891307f2 0x131c081891a844f 0x89c48584031022 0x198448b89131206) (w 0x22cc0838ba08207 0x2e0c2bf83c910e6 0xff43a0422791a2 0x12f427480910976)))) (q (q (q (w 0x242a1b4c607171a 0x89c48d83690f7e 0xfe408182df05ce 0x173c05b890d0d5e) (w 0x198448b86c30d56 0x40e32989130082 0x40c2ac8b2f1595 0x1b0c35585cf016e)) (q (w 0x194c0208661122e 0x173c05b8a651226 0x198436189170d56 0x243c02089130ca6) (w 0x1712020c59f172a 0x22ca05bc67d102a 0x3641924103823a 0x2e145c48040844f))) (q (q (w 0x27d4213854c8083 0xda6521890685cf 0x1d0642880951165 0x1efe2598b8d0851) (w 0xfea3f4c3bb120d 0x10602088118cce 0x22ca5c1c1d51165 0x4540d74b8583a6)) (q (w 0x2e5630385ec971b 0x2e663ec87bb0a7d 0x187c2fe823b0dcd 0x2e8619386ac973f) (w 0x2e9e30f821f0bf9 0x10602086671635 0x10923c7c78f07e5 0x2ea62fd85fd0066)))))))) (q (q (q (q (q (q (q (w 0x180a5d6c4210c05 0xfea504c5fb1412 0x185c3704baf8926 0x2ece35e86aa9763) (w 0x193402f848d096d 0x28d41314bb588c6 0x23445da86bd0702 0x22ca1c0c4630c9a)) (q (w 0x2b5c08d8b939726 0xda256bc8d10022 0xe025dac1d303ca 0x113432643818082) (w 0x224c0ec8b4a976f 0x15642be88730b56 0xfec2d7838105ce 0xe0457f890e8703))) (q (q (w 0x2ee61fe85528703 0x2e425ddcbb510a1 0x2d8c38786090faa 0x115c27a80170006) (w 0x26f4253853d0a82 0x20ec3f887a30f6e 0x17143ee87d70fbe 0x242c26384030b62)) (q (w 0x2bfc2ac87bf121e 0x1af45978487091a 0x1a5c48888cf1212 0xfec23d89130c66) (w 0x245c37e8381121a 0x18262e785ec8703 0x17125c8c1690b21 0xfca541c5411506)))) (q (q (q (w 0x173c35547938f26 0x17b45dfc6b3177b 0x20c441687ed13d6 0x1bdc41c883f1076) (w 0x210437a47ed8c0e 0x17c08e80a69063 0x12cc25d858709b6 0x17b41fe854d0aae)) (q (w 0x193432385cf0fde 0xfec0208463172e 0x1fb437a47ef8b5e 0x245c2d789130dee) (w 0x1bdc3eb85c48fdb 0xb9c26385590e3a 0x1bdc2d787ef1216 0x245c1c0891b0c0e))) (q (q (w 0x12343df47ef9226 0x100c3f6483988c6 0x244c56588391216 0x2bfc486890f1236) (w 0xfec57f890f0fde 0x9dc32e43818702 0x7540f287408fdb 0x154408d88728e83)) (q (w 0x1bd23f7c5590ae2 0x1894109480f901e 0x123418282870d1a 0x1af435786f1090e) (w 0x20fe2468a8c9073 0xfec02088d11072 0x2e6c48243818702 0x2d4241cc16902aa))))) (q (q (q (q (w 0x182c00e84f509da 0x17b42f984a30a7a 0x20ec3f887a30f6e 0x2a0c3ee87d70fbe) (w 0x1e8e20186f90b8a 0x2e923d8c7b107e5 0x4432682610662 0x15444fa80df0172)) (q (w 0x241a05cc8d10aea 0xb1c428426187b6 0x1ede0ea81d3120e 0x1f423eec57f0dc9) (w 0x29542c847d18fbe 0xa1c0af844d06f2 0x2cfc4498213120a 0x16a41c5830506fe))) (q (q (w 0x1afc46886f10a52 0x16245328041059a 0x1afc35780410172 0x6242ce40b98702) (w 0x21061e288b29077 0x27f437a4a65920a 0x2e5e2cf890e93fb 0xc8205cc3810172)) (q (w 0x281c48b4b9b822a 0x29e653c8912940f 0xe02503ca071225 0x78c1b44ba58d86) (w 0x57c5324bc1839e 0x27f41bc4bc382aa 0x224c4828bc313fb 0x1bc42d4838b06fe)))) (q (q (q (w 0x1abc16683810082 0x844176437f974a 0x38c0c582630792 0x19342ce838500c6) (w 0x2e5a5e2c46b0b42 0x243a1bfc38106fe 0xdfc5918bc50b5e 0x1044688ba50d5e)) (q (w 0x19c23a437f8702 0x245a1c0c6490c8e 0x2e8a468c913172a 0x2e5e4838ae70696) (w 0x244446789090f45 0x2e8e08a89028f47 0x2e448d86f906fd 0x1bd45a6858e8173))) (q (q (w 0x2d3620189bc86ff 0x2e25d2c41d0a99 0x121c1fd4b899712 0x17643238b89178b) (w 0x1a3205cc0410172 0x1fc0d84b898c2e 0x1fc55181b0978f 0x176e10185da9547)) (q (w 0x177a111c1fd0445 0x80417745df8406 0x98e0ff826285df 0x9a2132c1ff04c9) (w 0x7fc133426983fe 0x8960fe822484cf 0x28ca176c20105d9 0x26c5884a338402)))))) (q (q (q (q (q (w 0x9560fb82548137 0x18424f5c6f713d5 0x179c35c46118bc6 0x103e1f2840e8d73) (w 0x117222fc3e708bd 0x178c309445d87ce 0x18562f186148c27 0x197a35dc5e70d75)) (q (w 0xfa427f465f8bca 0x13ee1f484fa89ff 0x94a27ec3e909f9 0x7d410d425383ee) (w 0x10361f2840c8437 0x1752205c3e50815 0x7ec2e945d583f6 0x175e0fd85d68ba7))) (q (q (w 0x2aca518c5b51461 0x46c55d4a6794ce 0x2b362098acc9577 0x2cca4e8c5bb13a1) (w 0x16d45114b118dfa 0x2cce1f38b749447 0x298a5a8c3e716a1 0x17045b34a638e02)) (q (w 0x2d8e1f48b6296cf 0x1ffa541c5b11505 0x1bf405b47ff8b6a 0x2dc62d78b70816f) (w 0x27a2551c5c11545 0x1bec36949e98df2 0x173637e85cc8da7 0xa387c70f0005)))) (q (q (q (w 0x1c1c00147118e22 0x1c2638480028e0f 0x812001c70b0005 0x1d1c102470b8e8a) (w 0x1d1e3a482048e8b 0x8123a4c74b0409 0x1e341f942058e9a 0xfce3c883f28e97)) (q (w 0x1cca37ac8450de9 0x1f7c3964733906e 0x1cd63ef87348e5b 0x1cba393c7890e4d) (w 0x1e2439b472f8f12 0x1d3641987e28e6f 0x1d423c4c8330f2d 0x20cc3ab47519066))) (q (q (w 0x1e3641a879e8eaf 0x1d12383c8350e0d 0x20d43a54745906a 0x1e4641588228e97) (w 0x1d1a384c82b0e11 0x20ac3c747479056 0x1e5e40587f48f1f 0x1d22001c80b0005)) (q (w 0x202c1f947499016 0x1cc63ea873087e7 0x1c3a3cfc7d50f8d 0x1f543c9470f8faa) (w 0x1c7e3bd871e8f27 0x1c42392c77b0e49 0x7f400847118ef6 0x82e105801083fb))))) (q (q (q (q (w 0x42101c2030021 0x80400841ff83fe 0x82610480108403 0x423bdc8e10021) (w 0x23c400847c79162 0x1f7e47e80108fab 0x423f1c8f90021 0x240400847f59122)) (q (w 0x208e47a80109017 0x84a008c84f0021 0x3410940098012 0x3e0078212801b) (w 0x174a109c3eb0ba9 0xfac2eb45d387d6 0x84e2f082128bab 0x17522e9c5e10ba5))) (q (q (w 0x16cc53345d58bc2 0x20ae2df8b8c8baf 0x2d9a419c5bb1691 0x16fc409483583a6) (w 0x20de5458a269027 0x211625b805f1561 0x1e92427c3fd0965 0x1dc41bc47a5952e)) (q (w 0xcae1958a329123 0x22c600680090401 0x2802470c39107b1 0x1df2478c60b0c1a) (w 0x29d429f48f58e3a 0x11843df48f98db2 0x2246448873a91fb 0x2a32480c1551055)))) (q (q (q (w 0x148c59b4a278cd6 0x1ab429286b094cf 0x12a455081b08a4b 0x2a2e0d888b294eb) (w 0x12cc5a4c06108f1 0x4343884b678972 0x28225bac1b30226 0x1afc5d84b8d87fa)) (q (w 0x2f2e2818ba49793 0x1125e6ca971079 0x3842894bcf89d6 0x2f4e073851297a3) (w 0xf725eac05f04cd 0x1ca44854bd791ea 0x1b6a5ecc44d08aa 0xa7c30283dd13c2))) (q (q (w 0x1ed24f0c6910d1a 0x245584bdb8e22 0x1aba5eec00d001e 0x2e8a5efc2cd09d6) (w 0x6ba5d1ca430776 0x2d425f0ca1b150e 0x163c2c88be389f2 0xff42514be58b72)) (q (w 0x23e608488f897cf 0x17b42c687d10fe1 0x2f725f4c4550806 0xf625f5c35906be) (w 0x10a425c48f591ea 0x11e45f6c061000a 0x6bc4594bef8f7e 0x2e5c1a58b9c97e3))))))) (q (q (q (q (q (q (w 0x15525cec907066a 0x42429f4bf381fa 0x23e61a188f897eb 0x173c5fbc6b30d41) (w 0x1fde3c987f697f3 0x201a5fdc6610701 0x1fcc3084bfd8f26 0x2c1c3de4bff8e8a)) (q (w 0x100c2e8853d0c72 0x2ac2600c4f308aa 0xe4447a4c0380c2 0x2c0408f8ab0980b) (w 0x301e1848bdc9603 0x3026388879b0819 0x1542605c3b91209 0x1c5c3414c0d89d6))) (q (q (w 0xdac3e6471787ba 0x2dce5b9858c981f 0x1a32608c02d0aad 0x305636a8c138c0a) (w 0x305e2c687cd13be 0x245c60cc4c7101d 0x245c60c890a9837 0x307e275854c983b)) (q (w 0x26f4610c58d07fa 0x309624386469847 0x19ac2e284bd0d19 0x1842613ca1b148e) (w 0x1aac3f985db0bd2 0x10cc25f84eb0e96 0x145c36185c50b1a 0x181411b8c2707f6)))) (q (q (q (w 0x277c54b8a470daa 0x297c41e8a1b13ee 0x2424488891508aa 0x19cc48c890f1216) (w 0x11342428c16984f 0x2a3425e87a2982f 0x246c2e785d91226 0x305c32347a38082)) (q (w 0x13ac3d18381182f 0x246c61380410172 0x243448c890f1216 0x18e4138865e984f) (w 0x2014615c63f1853 0x12fc355878f0b9e 0x171427584ed0986 0x2a5c3fd8a470b1a))) (q (q (w 0x244422a883d1436 0x30b635986731212 0x1e8c612cc250701 0x309c61689150082) (w 0x2464487890b121a 0xfec2e78b368f47 0x1a34329866b0c72 0x16342e284eb097a)) (q (w 0x1fec52386d50c0a 0x20f450d89df152e 0x298a59bc45514be 0xeac4838c2783be) (w 0x186c14f828117ba 0xe2c34686911126 0x19ac378848d0b56 0x1f2461084a2985b))))) (q (q (q (q (w 0x30862e287d7152a 0x1a4430d828117b9 0x1bc461084bd0d1a 0x1ec63d884fc9843) (w 0x171406a84c3097e 0x1f44523858d0b22 0x30be32986391002 0x20fa59bcb371231)) (q (w 0x140c1fd8c170bb2 0x245402080b909d6 0x2cde48c891b166e 0x20fa60bc4550b19) (w 0x308241fc66b185a 0x115461786f1060a 0x1abc48a85cf0bb6 0x145c28180b90d56))) (q (q (w 0x2cdc359883f07f6 0x244460e87a30a66 0x2464487890b1212 0x20fe22a8b4e8f47) (w 0x14f42c6849b0b89 0x286c3dd8a97148e 0x13cc24dca5f107a 0x2d3e485890d166f)) (q (w 0x12944de801b081d 0x8542fe440f898e 0xb5c36d8a2b0c0a 0x240c5738907120a) (w 0x22cc1e48a43078a 0x1b5411b8610983b 0x277c2e8869913ee 0x1fcc4028c2b14be)))) (q (q (q (w 0x20fc278874b0f1e 0x184641e87fb08aa 0x1b6c2fa8b970aa9 0x1edc1638605183a) (w 0x1984348868d151a 0x13244288611122a 0x171425e84c3097e 0x2d2c06c89df148e)) (q (w 0x244437a8a5f1436 0x246c60c89171212 0x241416b89028d33 0x1a645a747f38792) (w 0x1a6648787a31216 0x1e8e00d87110f35 0x129420784f900a2 0x20fc31e8591137a))) (q (q (w 0x20f43fd8a9708aa 0x2d3e2638a1b0f56 0x103c27c804b0f45 0x16342c889bd094a) (w 0x4742a8440f898e 0x129c00f81b48f47 0x2d443d188b30106 0x1a8427584f90b16)) (q (w 0x113c3c987e50ba6 0x1b3c3038b4f081e 0x233c48489110cfa 0x21cc2b485610ada) (w 0xdac37a8a190ae2 0x1eac41e8a9714be 0x131c38e880d1436 0x16a42d583fa969f)))))) (q (q (q (q (q (w 0x72c610c893172f 0x53c03c81c0985f 0x13ac1fe858f094e 0x22cc08e87a30aaa) (w 0x131c2e48c31985e 0x20f454b857110e6 0x30ce50d8a470f56 0x1e8c4598b651755)) (q (w 0xfec48a883f09d6 0x1bc261ac66b0cc2 0xf741c58b9d0622 0xafc5ee890707b6) (w 0x214414f82c5058e 0x172425e84c90d22 0x2e762e18c308623 0x30cc48b8c350622))) (q (q (w 0x1e1c2b888731216 0x1eac41e8a970dea 0xe02618ca1b148e 0x5546104c338b56) (w 0x2b2c618890e9843 0x6a44594c319236 0x12942e48c358f46 0x1eac52384eb0b22)) (q (w 0x20f450d883f152e 0x10448a84a588aa 0x30de263857110e6 0x1eac5238b9d0b91) (w 0x2e7641e8a1b152e 0x13ac323844d0b19 0x1a6261cc0b90bb2 0x13ac2ab46999862)))) (q (q (q (w 0x30ee2ac8c189863 0x2cb261ec90b122e 0xecc3784c3f8cd6 0x1b540ef86b31126) (w 0xb1c3028bdd120e 0x1a4434682c5057e 0x171425e84c910a2 0x297c5a58a4713be)) (q (w 0x246c61f8c419436 0x2ef431c4c438ab2 0x2ef622a883d0ff6 0x2a32622cbc10b8d) (w 0xafc5ee4c479872 0x30f4621890a9893 0x78c43946998d32 0x130c25f8610987b))) (q (q (w 0x78c1ec46118b8a 0x162424c86989887 0x31360e185c89897 0x1a825a7c559169d) (w 0x244c2e98417183e 0x9dc34186070d9e 0x1e4c40287e5136e 0x10ac48489110f1e)) (q (w 0x113c6114c4f8ab2 0x15a42ac84c7189e 0x1eac252891b1596 0x312c52f836b0fa2) (w 0x131c50d8a47189a 0x2d3c2b888730ab2 0x20c45648c191596 0x38428a4b4f9236))))) (q (q (q (q (w 0x105c625c5550a9a 0xfdc1c085dd189f 0x156434c866107ea 0x245c24c86971596) (w 0x5c5f24c51922a 0x22cc0aa8be10362 0x21440f581e91126 0x24440e185c90992)) (q (w 0x18642fd41e9919e 0x30aa629c41717cb 0x1a6462989130ba2 0x177c41e87fb122e) (w 0x162424c86970c66 0x12fc3c7880508aa 0x21cc0f48c51094a 0x2b2c2b685690ae2))) (q (q (w 0x162448489110ab2 0x291c3e88a87169e 0x31020f4c91b1436 0x1814586478f8cc2) (w 0x1e3c30889149857 0x244450d8a4703d2 0x2d3c48b891b1212 0x18461fb8c4e83d3)) (q (w 0xbc3c7c1210445 0x310620b85fa969f 0x181430389130bb2 0x129456489150cfa) (w 0x1552627c4c71062 0x313c61b4c518242 0x15c443985590ca6 0x1bc441c88b2986f)))) (q (q (q (w 0x13ac354811d0b1e 0xff4627c54d0aaa 0x2a5c2e785d914f2 0x131c2528915107a) (w 0x1a641fa8381122e 0x12945238c4d122a 0x15642c484991436 0x30dc263857110e6)) (q (w 0x7a448c8acb122e 0x105c2aa4c379236 0x31561fa8380989b 0x22cc0b187b309f9) (w 0x12fc3d1859107e6 0x20f425284eb152e 0x24244888455107e 0x13f62ec8c52894b))) (q (q (w 0x21cc25286611229 0x15b42b085690ae2 0x10dc3464c578ab2 0xe046278c598876) (w 0x16240e1869907ea 0xfdc0f585ac8d33 0x1324623885107ea 0x1a642e48311097a)) (q (w 0x286c3c38a97148e 0x162424c86f5107a 0x21cc25289151232 0x15b42b085690ae2) (w 0x2b2c61b8c570ab2 0x2eea188c91b03d2 0x311c28183fb09c6 0x110434744a58172))))))))) (q (q (q (q (q (q (q (q (w 0x4742aa46998d22 0x1a643db88b3186f 0x241a252c4a518b2 0x313e14f82c707ba) (w 0x1a4a62bc3111831 0x19ac1fd4c5b858e 0x30d262fc51718bb 0x17ac43984a90af6)) (q (w 0x1b5462989131782 0x12fc3d8851b18be 0x171406a85cf0986 0x1eac52385910c72) (w 0x13ac4ef8a970ff6 0x297c41e8a1b1696 0x198448a8455107e 0x14cc48489110ca6))) (q (q (w 0x171425e8c46986b 0x20f450d8a97148e 0x246448d8311186a 0x311e62b891703d2) (w 0x1b6c25283c915bd 0x181422288b3120e 0x1a6434687b7058e 0x12f426488511236)) (q (w 0x277c54b8a470b8a 0x297c41e8a1b1696 0x245c61a8919188e 0x246c0f4831118ae) (w 0x1ec428d8c14894b 0x35425e84c3097e 0x2a5c52385910b8a 0x297c41e8a1b13be)))) (q (q (q (w 0x129448a8455107e 0x24244888533186a 0x245c18881e91236 0x12c25444a598ae) (w 0x745a887030b22 0x1f942ea85410be6 0x171425f87930ebe 0x2c7c54b87ab148e)) (q (w 0x297c41e8a1b0f76 0x100c24d84ed09ea 0x2df260ac91315bf 0x5c2544b7d98ae) (w 0x2d8c61ac4050a82 0x171402884c3097e 0x1eac52385910c7a 0x286c3dd8a970ff6))) (q (q (w 0x245422a8a5f107a 0x233c488865316fa 0xc44252890d0936 0x2b7c2ec891296fb) (w 0x2e41fa842b0702 0x233c48489110c66 0x13ac48c85890932 0x100c1094adf8936)) (q (w 0x12c02884a90c7e 0x1d7c3f28c350e06 0x171426184bf0f26 0x1fec3d58a470b22) (w 0x20f450d87bb152e 0x2b7c48a845514be 0x126c27a84ed16fa 0x242448884a5121a))))) (q (q (q (q (w 0x7a618881e9119e 0x2732188c5d90c8d 0xbf435c44a5853e 0x140c3554adf8db6) (w 0x2b7c36a4b7d8d86 0x30d620b860095bf 0x311e16f86c50d59 0x128c02780170e21)) (q (w 0xd241024c57894e 0xf6c1ee82f1072e 0xb1c162890717ba 0xe5e4678911053e) (w 0x72c62fc1df06d1 0x13fc62b87b498c3 0x318e29e854101a2 0x141e1fd85070171))) (q (q (w 0xe5e42882bf072d 0x13ea632c4eb0d55 0x319e35186a101ae 0x31a633184670c8d) (w 0x129c251804f08bd 0x122e24580bc98d7 0x2b5c093811f1725 0x2e4e2868ab095af)) (q (w 0x2fc607e811d17e1 0x3122636c3fd0aa9 0x31844494c6f8c36 0x7a44878b4b0b4e) (w 0x31ce38987f898e3 0x40a63acc5315fd 0x1bac34641038396 0x31e620b854c98ef)))) (q (q (q (w 0x31ee1ec8a490b8d 0x18645a083330c01 0x8e43c74c7d882e 0x1a6450f85550c02) (w 0x2bfc2d184170c32 0x2c042a74c7f8cc2 0x11c42ca8aff18b2 0x31fc2ee864708ce)) (q (w 0x35c5ed4b018cc2 0x86435086a318ce 0x17b42f980470d9e 0x4841fe8ab11206) (w 0x1fbc2a8854d13ea 0x15842ac88cf1212 0x35e2b888730ad2 0x1c2c22886590c71))) (q (q (w 0x11c38887030f2a 0x240c55882d9042e 0x101c2aa8121023e 0x1adc2f685ef07fa) (w 0x143435086a70d9e 0x242448880d709d6 0x15a42b68559119e 0x17442b88873121e)) (q (w 0x1fec63a84519226 0x297c41e8b1f06d6 0x246458089150bbe 0x15c44398acb0ab2) (w 0x7a4487891b18e2 0x1a5438783968cb3 0x54403f80830f0e 0x2f8456086f50dd6)))))) (q (q (q (q (q (w 0x11c2ed81cb0d56 0x22cc20b88931472 0x3f421b843b1562 0x27d43d18aff0b4e) (w 0x142c3f785510a9a 0x156446789090cb2 0x21cc0f4890f1596 0x54648d8c710ae2)) (q (w 0x15521cbc41715fd 0x169c20b88930206 0x21cc081c55915fe 0x1966565891b0ae2) (w 0x11c44de8ad718d9 0x19f43298647089a 0x196448985dd0c0e 0x7a44878acb0ab2))) (q (q (w 0x2b243d5891b18e2 0x286c52385c91062 0x19660a88917098e 0x2c060e585a71125) (w 0x31b608e8c679166 0x7a448781031595 0x1724638857110e6 0x245c2638a1b148e)) (q (w 0x2454228891b02a2 0x7a456589190cb2 0xdac58f891b18e2 0x40e41e87fb14be) (w 0x224c0bec17d1639 0x22cc4de81cb089a 0x15343d18ad707fa 0x1724081850b0aa2)))) (q (q (q (w 0x131c50d87ab148e 0x2b2c2ac8151122e 0x15c443981e9121e 0x17f2081c91b18e2) (w 0x171a0a8c6030876 0x304c2f641e99732 0x19661c88c2688a3 0x176418884870701)) (q (w 0x304e21185549733 0x2b7a613cc590a99 0x202441489b707e2 0x9dc11882fd0e26) (w 0x277c34189eb0db6 0x2dc3ed87d91592 0x6ba638c6070b8a 0x111451c4c7f8eca))) (q (q (w 0x19846138c81887e 0x240c1a18320984f 0x1aa635486f09907 0x2ac2642c77d07b9) (w 0xe02643c11f0236 0x18dc1bb46a98d52 0x11d400585128c6f 0x322e201853c9913)) (q (w 0x312a646c4eb0a79 0x3032647c3f7086e 0x324e2c78c9181fa 0x32562d285a107f5) (w 0x1d663a3875904a9 0x286a64bc1271825 0x326e2638c998e32 0x131c48b86231471))))) (q (q (q (q (w 0x317c2e44c9d897a 0x224c50d8a47193a 0x243c0818aff0b4e 0x1fde3fb861298bf) (w 0x1fca64fc0330445 0x327c2fd47f3878a 0x10d45004c9f8bfa 0x328e1e489029943)) (q (w 0x17ec64f8439173d 0x21ca652c61d0792 0x764373890706c2 0x30642e4855903be) (w 0x131c0818a1b148e 0x105c2bc8554994f 0x329665281029953 0xcd4655c5590dc9))) (q (q (w 0x1acc1ec8b4b195b 0x2414351839103be 0xefc1e287f3120e 0x1bd43c38a5f06d6) (w 0xcd46278694995f 0x188c37086e70dd6 0x13242ac891710a2 0x17245a584bd098e)) (q (w 0x1e1c50d8a470206 0x17446574c4f8dea 0x169c4498ca51226 0x317c48a85df15fe) (w 0x243c45989190206 0x32960918ab098bf 0x2e7c373832d193d 0x31242734caf8bfa)))) (q (q (q (w 0x3126347868d047e 0x32c627b810d0a85 0xfea659c6630c8d 0x17ea65ac5790aea) (w 0x18746204cb78c3a 0x4ae0958c129883 0x32e62fd84391751 0x32ee2c0857f07f5)) (q (w 0x12344e14cbd90e6 0x8fc5ee49c38a52 0x2fe65fc86e0997f 0x241a660c3610dcd) (w 0x8fc1ee8bdd057a 0x330e19a8699053e 0x169c44981cb189d 0x2e4c2a64c4f95fe))) (q (q (w 0x1fde11a87f69727 0x331633e8681086a 0x1b8a663c617195d 0x243a664c6c9069e) (w 0x2dda627cc5f189e 0x1d5c1294c5f88ce 0x1a82665c70b0eaf 0x1e8a666ca5f06d6)) (q (w 0x324c0d74ccf89d6 0x131c62b85429927 0x2ec45a88917080a 0x1a8435386b301a6) (w 0x13cc46785e90ba6 0x113c3c987e50f2a 0x2f72202c9091222 0x9ec5db4cd1973e))))))) (q (q (q (q (q (q (w 0x8fc2e78bdd16e6 0x1b9c65786b30d92 0x198430b8bb10d1e 0x156c2024bb789e6) (w 0x2cdc2c7858d0abe 0x1eac3b387d106d6 0x40c2798a1b14be 0x10163198919189e)) (q (w 0x7942e48a491985 0x139415e8851120e 0x12f42468c4917ba 0x1a3437386c9047e) (w 0x198430b8bb10d1e 0x1b82624c1030932 0x2e744394cc38d8e 0x30642c486111782))) (q (q (w 0x1c743eb85c90386 0x131c6278405121a 0x1b9a202cc49122e 0x8fc3734c4986a6) (w 0x334e33086250d1e 0x33561b1803b0295 0x245c66bc6051471 0x7425e84c70be2)) (q (w 0x113c3ca8b5118ae 0x150c2af855b019a 0x100c59b858f0b1a 0x233c484891109e6) (w 0x286c3e887670f56 0x24646278a5f163e 0x33663648bdc966f 0x30f2612c6611849)))) (q (q (q (w 0x2f7466dc90706c6 0x1b8437386c917d6 0x194c334867d0c0a 0x15ac2b78bfc99bb) (w 0x9dc439847b136e 0x1a0c33e8b9d07f6 0x242448886050c52 0x70c60c8103101a)) (q (w 0x1c743eb84c70b92 0x30f44834b9d989e 0x1b9c5f58cda97fb 0x131c2e48bdd173a) (w 0x1b24363871d0fae 0x31543164b9d8206 0x30cc4494c3d8bba 0x2e741068c3d194e))) (q (q (w 0x1f5c2e48cdd0c66 0x17746128917098e 0x2cdc48684990b12 0x244c627871d101a) (w 0x30f259bc103080a 0x337459b86e1167e 0x309448b84c70b92 0x177438e87d7101a)) (q (w 0x16240818499080a 0x12f438c4405989e 0xecc1da8bdc966f 0x13cc216840e973b) (w 0x245c4de883f1832 0x233c48485e90c2e 0x1f443d584550206 0x313c20289151436))))) (q (q (q (q (w 0x307c41f440f9232 0x17b41fe8403121a 0x2c7c20789130ba2 0x101448a891914be) (w 0x22ca207c605189e 0x30bc4594c1f9842 0x30ce3368cd0985f 0x1a0433e842f0fed)) (q (w 0x30cc48b84c7137a 0x1b3448489110ca6 0x12f45f347f78bd2 0x2f9e48b868d0bf6) (w 0xfec23d87f71846 0x13cc278890d0c22 0x20fc40687ab0fa2 0x24642c4871d1436))) (q (q (w 0x101448a84550bbe 0x1b8436486c7189e 0x5ba3fbc103081e 0xe2439888391786) (w 0xdcc48282530eb6 0x1b8435986a3059a 0x53c126827100a2 0x13e42c886390c7e)) (q (w 0x20fc3e8836b0ff6 0x174450d8a5f107a 0x40c20787f71226 0x101448a84551232) (w 0x13c45f1416f989e 0x156430b8c1a84a7 0x103e081816f080b 0x28e2398cc3b02dd)))) (q (q (q (w 0x5bc39889171386 0x19bc5f34731881e 0x2e9c1fe8bdd137a 0x40c65a8cc90bf6) (w 0x286c3d5840f02de 0x5bc24c8cb88cdf 0x1fde39885df081e 0x245c41cc4bd0d25)) (q (w 0xff411c89bd0946 0x19bc2fd85fd193e 0x177c50d87ab0fee 0x20f2207c40f0e62) (w 0x1cc448a44a39032 0x103e627840f08aa 0x15642be8c4510e5 0x322a337c71d0fae))) (q (q (w 0x1f5c622473189e6 0x15f443987f78e3a 0x286c3b38731121a 0x313c2ac840f1226) (w 0x5be0b781031232 0x2e2207c8430e61 0x176421c8cb90a8a 0x12f43484be393ca)) (q (w 0x171c2e287b717cf 0x1a4415f88509837 0x1ac2611c4bd0992 0x1045cc4c338a22) (w 0xafc34a4c3b8c3a 0x30f632986f08d2b 0x224c1d781df120d 0x2e761848b9d17ba)))))) (q (q (q (q (q (w 0x32d2627c105035d 0x78c2e54c558b46 0x329e0e588b29917 0x322a668c48d07f5) (w 0xd4443989070ac6 0x10ac60a435186aa 0x244431980b917c6 0x1a5c24c88cf1212)) (q (w 0x156424d84eb02de 0x100c64686aa8937 0x40a60ac9130bb6 0x280c2f64c8b8cde) (w 0x14f435687bd0b9e 0x1484289840301ce 0x30ec05c891309d6 0x156424c8605088a))) (q (q (w 0x40c24d890d0d7a 0x1624645890d02de 0x1e841f88c6a8937 0x2a545398c5718c6) (w 0x171454187d70202 0x21cc5f189130806 0x2bfc2c08445193a 0x322c486849b121e)) (q (w 0x126446789090c66 0x5bc08185590d2e 0xfc620281028203 0x156460c8c2d122d) (w 0x10160b781030d7a 0x176c35584eb107d 0x1af465a84050937 0x40448a816f0206)))) (q (q (q (w 0x245c5868bbc9507 0x171460c84eb097a 0x40c35e8559107e 0x245438e87d702de) (w 0x243460a83f10202 0x156450d87671506 0x4040b781030d7a 0x2d2c5e08cbc87e3)) (q (w 0x10160818559080a 0x13ac421c8430a79 0x244c2ed84030d56 0x243c62a890d080a) (w 0x156435e810107e2 0x2ff2080c10302de 0xfc65ee8beb06b6 0x2102202c0710175))) (q (q (w 0x199465f484183aa 0x30f2541c68d0d26 0x20342e4867d173a 0x131c38e8b0d8fae) (w 0x1b8430286e5167e 0x40c0b781010d7a 0x2f8e33686f0977b 0x24525fec3f1173a)) (q (w 0x2ef448b86170936 0x5bc08086bd0dc2 0x308c603449b8206 0x243a603c6610de2) (w 0x17246038aff0936 0x245c3118bfd13f2 0x1b943708b3f177a 0x40c0b781010d7a))))) (q (q (q (q (w 0x1aac5e986ac8203 0x5be2ec8c408207 0x241224dc44d109d 0x213e1dc8a431442) (w 0x1f2429e849b0b19 0x6f45454bbd94e6 0x14f4275859d029e 0x1f843eb8a1914e6)) (q (w 0x17ea5e9c0790b8e 0x15643fb4c07883a 0x12f424d47f790e6 0x1f442e2853d0b1a) (w 0x1c7450d87d70ece 0x13cc60ac1011216 0x19bc61dc90d1847 0x2a2a337c5591232))) (q (q (w 0x2bfa545c0790136 0x19bc48787f70b02 0x1e6c1f7840c8cdf 0xfbe06687111666) (w 0x16342c7801f00a6 0x29cc3e4853f0a7a 0x98a3fbc5c50fae 0xee402f8b3384fe)) (q (w 0x177448386510c8e 0x30f625b87290e82 0xff448985d10bd9 0x318e259872918af) (w 0x13ac5d28c570a99 0x322e65288b298af 0x1d7264ec22b1401 0x1552155c2ab0e8a)))) (q (q (q (w 0x2cba3aec41f1416 0x32961fd8a0b8d8e 0x177432386670cc2 0x32f625987290822) (w 0x224c20885a907f5 0x16442758bc30a9a 0x32f422684630b1a 0x113462b858c9787)) (q (w 0x9cc6504c5798c6 0x7541ec83dd1696 0xb4448283b9120e 0xcbc459890305ae) (w 0x13c423d85510fe6 0x1a8c1fd822f09d6 0xff420885f30d42 0xcd44898c4b0ba2))) (q (q (w 0x1b9c60386b30d8e 0x177c62b86050dc2 0x24244888bc3122a 0x1624080890b119e) (w 0x286c3e8871d0efa 0x246452f836b163e 0x282e1fb8a0a845f 0x145c3c487c30ae5)) (q (w 0xff42168c4b0816 0x1f0e2f785ed0042 0x10745e1c5231895 0x12ac5bb4ca1974a) (w 0x2dde6478c4b07f6 0x282c3728b3f17f9 0x32842ee8b770d8e 0x15545a7860296ef)))))))) (q (q (q (q (q (q (q (w 0x2d3e20e8c070c3e 0x22ca3e1c5330f85 0x241c35181d50fe6 0x18143708cc10d66) (w 0x2d3c48985d10f86 0x24645bb89150bbe 0x242c5e088730d9a 0x2c7c1b585c50b92)) (q (w 0x12f438e8a5f0fae 0x19bc0808589045e 0x2440458ab0845f 0xa404d89d48f87) (w 0x163422684bb0c96 0x15342aa84eb0a0a 0x1d7c3ce845c8c97 0x69c3a08368969f))) (q (q (w 0x12cc25b83fd0a86 0x191c3028bf8834f 0x191a1b4ccdd0cfa 0x2fe63308b778bba) (w 0x17241b48917176e 0x18cc5a7847f08fa 0x246427989091222 0x328a1b4c053089a)) (q (w 0x3344598703022e 0xff403c854316ea 0x242425984b7034e 0x336080890b119e) (w 0x1c0c30284090bd9 0x1a9c35980d30dc2 0x1aea0d3c5d10d42 0xbde35086a705ee)))) (q (q (q (w 0x13745bac6c707f5 0x331448b84d91762 0x69c48982f70c6a 0xfcc41280cd097a) (w 0x2454229875f0f2a 0x233c484891106d2 0x157c36681011216 0x1c7440687d70ab6)) (q (w 0xdac58f8767150e 0x14c2268c2314be 0x286c3e8858d0b1e 0x2992066c91909e6) (w 0x241c0d3c2d703aa 0x1b941a883611206 0xbde35086a70d66 0x2e741b4c6690de1))) (q (q (w 0x158c622445387e2 0x14fc00f83ee94cb 0x24321f7c0530a7a 0x336337822f019a) (w 0x22cc0e989f10b91 0x1e43e181bf10a2 0x11ac25984bb097a 0x8be07e81011216)) (q (w 0x12cc4f8c41315fd 0x158c5fa4bb788d6 0x8ec196822297eb 0x187425d86e70056) (w 0x2edc57f841316a6 0x243c080890b08d6 0x2bfa196c66f019a 0x177c6578bb78c3a))))) (q (q (q (q (w 0x334487866f065a 0x14341c3859c865b 0x12dc02f8ab104c6 0x110437043878eba) (w 0xe1c622caff0dd6 0x11ac323865104fe 0x11b41fe8b92870f 0x1d742e88c630bda)) (q (w 0x13ac582854c9727 0x181437086b30d42 0x246448a85d11726 0x11c16c871098c7) (w 0x2b5c3cd86a71206 0x155420584eb0242 0xff421680210a9a 0x233c48485ed0bde))) (q (q (w 0x31b460642d9921a 0x181437086b30d42 0x17145e0887305b2 0x2d2a216c90d0b92) (w 0x12f46314c6d95ae 0x1f5c58f836b085a 0x24542e8871d14be 0x404485890d070e)) (q (w 0x1b821c3c919121e 0x12cc21d842d8dd6 0x177423586470f7e 0x17742358647188a) (w 0xe2c5ce8260988b 0x2c3437883610cf2 0x986329877d0dca 0x1c4445980510369)))) (q (q (q (w 0x13dc29d87f30f2a 0x1acc35086a309de 0x18a448b865504c2 0x18e431f8aff0c46) (w 0x12cc25c844d00f2 0x17b41fe84090802 0x233c48489110c0a 0x2a1c2e881011216)) (q (w 0x297c1b58b1f1436 0x2994439883d0ff6 0x2b82204c71d0fae 0x2b0410c82170096) (w 0x4540ea8be10646 0x1fcc13582d11166 0x1a8c5ee890309ee 0xd541b189070d42))) (q (q (w 0x330435986c9066a 0x21cc20486e10dce 0x233c484891114ca 0x1c5438e87d70ba2) (w 0x246448a8a5f06d6 0x2e742b18b4a8813 0x1b9413086f110e6 0x1022130c6530e3a)) (q (w 0x17741c38533188a 0x404485890f1226 0x1a8c0d389028813 0x33043598351120e) (w 0x17b430286e10dce 0x2f0443982f70a6a 0x102425e85c90b8a 0x297c3eb8b1f06d6)))))) (q (q (q (q (q (w 0x311448a85d10e3a 0x244c2ee83870a66 0x242c066890f065a 0x33633789190202) (w 0x1ca43ae8c030971 0x14c5a741a7883a 0xbde0d988b280a7 0x3f401481b31915)) (q (w 0x1f242c684eb0aae 0x171c3f087d71432 0x1e44f388731782 0x12e4226846308de) (w 0x404485841d0e52 0x156461d832d8ab2 0x3842aa43519232 0x69e5d2841d034e))) (q (q (w 0x286448281690369 0x22cc3e08ba30772 0x1d0404a853d120e 0x12cc25b83fd00f2) (w 0x24345658c22870f 0x3341a881a70813 0xd4648c81011216 0x1e407e81bf05ed)) (q (w 0x2b2c27987f685ef 0x12f44e18ca1121a 0x233c48485e906a2 0x18cc06681011216) (w 0x30f21a8c919121e 0x2f0443989e708c6 0x308c5a584bd121a 0x40448585590b8a)))) (q (q (q (w 0x19be48c8a1b148e 0x2ac42a885051021 0x30f4208805f05ee 0x12cc25b86470ca2) (w 0x1fce080890b0eba 0x13ac2a887ef18d9 0x1134237858d1562 0x404485875d0fe6)) (q (w 0x1fbe50d87d1150e 0x11bc3f9cad70aa9 0x19f432986470956 0x242c3f784bd0b92) (w 0x2b2450d8a470202 0x181c33784091062 0x245c1a889130bba 0x243c48c80cd1236))) (q (q (w 0xcb64e1832c86a3 0x10741968bc31749 0xcb648781011216 0x270c3308c811519) (w 0xfdc2088c4a8813 0x1fbe02f84b68cdf 0x2a323fbc46f0ca2 0x12ac3254b4f8cc2)) (q (w 0x1f5c3e486610c8e 0x21441fd8bb50b92 0x2d3c25e84e109b2 0xcb42ee84090cde) (w 0xcb648781011216 0x22cc52183c915cd 0x20b43028c1b0db6 0x19845de8a390fae))))) (q (q (q (q (w 0x11342f48b768813 0x1f245b8858d07de 0x21443eb8bb514e6 0x102425e84e10b8a) (w 0x243456584f30cc2 0x24244878351065a 0x2464066891b119e 0xcb6080890b0c66)) (q (w 0x2e942aa850d045d 0xd46080890b083a 0xfbe2358b050965 0x28b42a680e1045d) (w 0xfbc4e18aff0822 0x2e3a117c1011216 0x1d044838a43192a 0x12dc1fe841317a6))) (q (q (w 0x2434080890b0966 0x6cc0de88b287df 0x1e4275853b0b3a 0xd2c1a48036837b) (w 0x1e6c1ee80b10e3e 0x2e8c20689071372 0x2f4c0de853f003e 0x12ec4288079176a)) (q (w 0x2bfc215841309be 0x1e1c50c872714e6 0x12f42e287e10fae 0x243448b85e907de) (w 0x404485846b1596 0x2f4a00fc0cd1236 0x21441fe8095194e 0x12f426a84b3096e)))) (q (q (q (w 0x194c2d380b71126 0x244c2ee86070c8e 0x8bc4868acb003e 0x11ac066891b122e) (w 0x7e080890b065a 0x136429489e713c5 0x242c235872906a2 0x11ac0668bf90202)) (q (w 0x7c080890b065a 0x2c626e8afe806f 0x404485846b07de 0x7c01b8acb17f2) (w 0x242c066832d08d6 0x321c439401f8202 0xde2ac85710aaa 0x11e205bc4631965))) (q (q (w 0x12e403081bd890e 0x7c117c41d0e52 0x324a196c1011216 0x30742948bb51842) (w 0x286406c87c913be 0x17143f087d70fb2 0x12f448789191236 0x13641fd84e110a2)) (q (w 0x1104066841d1412 0x7c2ef8c07065a 0x1e3a196c1011216 0xdc2aa8873000a) (w 0x1121a8c5590ae2 0x2ac41118501024a 0x1184236802b07f6 0x69c39484b9088a))))))) (q (q (q (q (q (w 0x2e921f7c23d083a 0x13641fd85010a52 0xcb41f784411412 0x301c301823d06a2) (w 0x177c066891b083a 0xcb6080890b003e 0x243a1a8c3871775 0x1fa411143879846)) (q (w 0x12e411e802b0e82 0x27c41f7c6030bf6 0xe1c080890b1696 0x102607a80e8870f) (w 0x24642ef83871219 0xe1c25e880e870f 0x7c066832d1596 0xe1e41785c6865b))) (q (q (w 0x1d2c01087990815 0x134426686b50bde 0x245c53c8a070c0e 0x244c08089091222) (w 0x30c2325ca5f163e 0x1134030858d15ae 0x2eea38fc4b30972 0x113445984b7012a)) (q (w 0x194c34986390f6e 0x10442f68a8d0c0a 0x244c38f872787fa 0x2d2c2e2864b0f1f) (w 0x1f5c2e881011216 0x2c7c50d87d10e3a 0x244c41e87fb14be 0x315a3cdc5331236)))) (q (q (q (w 0x40448589170c0e 0x297c58f8a1b0fa2 0x156448789191226 0x162c5f885508f6f) (w 0x194c350863909d6 0x1e3c62b8a8d0d9e 0x15c433788730f6e 0x242c487879b0ab2)) (q (w 0x1f4454385d10202 0x297c1b58b1f1436 0x246c489883d0ff6 0x279c3f9478f9232) (w 0x21cc259846108da 0x192c393879b9782 0x4044858b4b0b8a 0x2c7c38e87d70ba2))) (q (q (w 0x244c41e87fb14be 0x2e4a325c5331236 0x35c27586a10d9e 0x1e3c2c4864b0ab2) (w 0x2c7c2e881011216 0x246c4898a5f06d6 0x1e8c5c240d79232 0x1a8427084eb10a2)) (q (w 0xb6430386cf122e 0x17242ac857110e6 0x14cc06b84bd0b8a 0x1f5c2e881011216) (w 0x297c1b58b1f0e3a 0x35e48c891b1226 0x195c33f826d0c75 0x17bc3c9822d040a))))) (q (w 0x133435a86b70db6 0x245c503860709a2 0x174446789091222 0x2c7c38e882d101a) (w 0x244c41e87fb14be 0x5b3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,1090000314117914718),(17,515043509127709532471063355532),(26,12885680192),(27,7932991760088100184153),(32,1094505017351143598),(33,977373487780929670),(34,1040449725517127830),(41,2150183031385254387290908018622491),(44,6494024117452704669832),(77,113810124980367),(80,7084265876919165763648),(88,132505849700559),(91,1085496717980852429),(92,1094503916161794222),(102,1121529359800205406),(107,614091407984105944907416166494),(108,3547447),(120,2028448950009426134912252296470546),(128,95666102321231),(129,9003105606939157643476),(149,1040450275608289415),(168,127008761258150),(183,9187573052624927908041),(190,8966104026352293486731),(199,981886983952629915),(200,117661569892447),(211,8523368657784785199278),(222,128657491845258),(244,38689094611918592453902358),(254,91819019944070),(255,94018043199622),(256,98416089710726),(257,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(265,194621209362531),(269,1324114368224616454),(273,819750800968704134),(274,1035927981128999046),(275,1950088878576943126),(279,8634116677871190278351),(290,109413823348873),(297,2332724719933924086383570313297926),(298,1342130966025822218),(304,338961783288557477845684098289634101674071),(305,837765199746654346),(306,1053944579064430763),(307,1053937981860438154),(308,1053944578930204810),(323,129206173802669),(341,277328793864097631546246447120),(362,16616688732438838669006218255830958086),(364,39881505258598139833481762099732086865),(366,2312442300355490579888528234397714),(371,8486475169637500305608),(374,837769598330101906),(375,1089971177462849682),(379,10552321319519751225376),(391,12684796050),(392,1094504467595583690),(405,837771247530205330),(406,1089998115094659166),(424,34564126849376136204121369884488253473),(436,134156190711981),(437,3449203),(447,576512435457507354),(448,8707921672962785788108),(451,1697927434571808800),(459,127008291610823),(503,69823804947928686792130593),(504,9187311810307475963937),(505,14794739153262386675778),(514,53199119357155448965939336),(516,64383048328715367900954771),(517,12027664488512367419398),(518,12027736546106405347334),(519,316947410474823938545774420047),(534,136905104359640),(552,108207753249116707321823302),(553,75264635340566265322602529),(558,12175328513094859710474),(559,12175328519691929477130),(571,8634062630277010899082),(581,62871706699349633019265160),(589,114363101438023),(593,24898437214),(594,6530723914526893768736),(637,12470404365078758055954),(638,8966203116541158547657),(639,12470512453668838203410),(643,8966176086145489240238),(658,133605831123122),(742,36574175471422334782668817),(745,194620672491619),(746,194621209395299),(747,14362468447),(749,15705358563),(750,16242229475),(751,16242262243),(772,1612413468148555846),(776,8929264583050610270409),(777,13282196222757367775272),(778,13282196226605859799080),(795,94904698711896048877920306),(812,3468384238362692026397),(814,269902968788159846498022473772),(815,1639371844329504812),(823,8929206035155875651785),(842,8892393620597372199057),(844,132506990485680),(852,601710194387003692096840892604),(860,1675403390463148084),(861,1675405039931916340),(873,1020099166546584232057572294688),(889,2332712332674627857776404397793306),(890,28992077918),(897,14351864145614343323654),(898,8486466158039661658246),(899,14499438098204019736582),(900,14647012050793696149510),(901,14315123789751604543522),(902,963869287847886934),(903,14942159955973048975366),(904,15089733908562725388294),(905,15089887040847405711394),(906,3449143),(907,316946806048744554688024018976),(908,1932114615195009056),(909,3547451),(910,27717009502),(911,7018246099952151144019578447421473),(914,3350799),(916,1040449725382910154),(918,3514649),(919,3547417),(920,846785747288966696202599587919),(921,3416349),(922,3514653),(923,3547421),(924,3383583),(928,932340789974409249),(929,38689094625413994817773590),(930,14499591230488700059682),(931,14647165183078376472610),(932,14794739135668052885538),(933,14499591248083033849922),(934,3187043),(935,136905506881720),(936,3186983),(939,1751932143837470730),(940,262473513392650549699564290058),(942,972895730972352647),(943,14315123807345938333762),(944,3383607),(945,3039543),(946,1292603468108398624),(947,3514711),(949,4722789852024635015190),(950,11548112178695171801122),(951,3383611),(952,3416379),(954,2941239),(957,80273610948675),(961,13825720415),(963,3547457),(964,3187015),(965,2028448957264014187361744988487686),(966,3219787),(968,3252597),(969,14942313105852063088706),(970,15052993570294320398402),(971,3285353),(973,66196621660715177657876513),(974,3187019),(975,3318105),(977,972895731106177177),(978,2842959),(980,3481935),(981,3514703),(984,2312442308819152052944432278290450),(989,3449175),(991,8486466158589753508040),(993,932340790176391311),(995,711649014735487006),(996,3383643),(997,2842911),(999,32342381659918175750971434),(1000,3514715),(1002,1035908187906162790),(1006,1121530461929537689),(1007,1089951383434608754),(1009,1080944184179867760),(1014,269902968788159846498022473777),(1015,936862535503929483),(1018,702641815480746012),(1019,1058470171206344843),(1021,3416427),(1023,38688873214930670927953942),(1029,1116972981198831736),(1032,130307900211400),(1033,4722762847470307696671),(1034,3023201),(1035,3383667),(1036,3416435),(1037,1116998273120780461),(1041,1053922586415644778),(1045,10551929453568162258970),(1048,28455207006),(1049,3357640720225304567830),(1050,4722762843069643702289),(1051,74961296860310461324148768),(1052,132506721845329),(1053,986403780672577675),(1054,27918336094),(1055,4722848419712927940687),(1056,102816014671905),(1057,4722789869618968805446),(1058,62871780481830026556358790),(1063,86445317329336456194555918),(1080,684627416971264024),(1096,1292566082363998234),(1112,810746350761476242),(1128,108207716328588271648784454),(1130,819735405792378934),(1132,837749804301860922),(1134,8634112159971199967296),(1136,96718788228419618752167965),(1138,927821796849270862),(1140,136903694032953),(1142,981864992377716826),(1144,20106703344301110340738612848971055138),(1146,4722789856972772933664),(1148,2596448045819238029366478682644505),(1150,69521315265630145689002184),(1152,86441553801710807428620317),(1242,1094495120471548102),(1243,1639370194860736556),(1245,1504246261309063238),(1246,1504264403250921542),(1247,196819561537603),(1248,196819561537571),(1249,1777873),(1250,113813011112078),(1251,3383655),(1252,2629919),(1253,11843233051280771596310),(1254,4722789856972772868128),(1255,1117024659184681049),(1256,10551947470165694996502),(1257,708176663915671796788658446358),(1258,6420237140058287759494),(1259,932357836364718222),(1260,932357836364963985),(1261,15975456864322661515296),(1262,2596381181641910286021285139103758),(1263,3449209),(1264,4888645085047460803088564462485536),(1266,1094503917638443206),(1267,119311441690777),(1268,299615645461918801333137440793),(1269,13872496542763753201752),(1270,8486484160886587252763),(1271,2892063),(1272,127008291545287),(1273,3088695),(1274,118761685926023),(1275,4722911482202540408888),(1276,23690477662),(1277,576512435256164384),(1278,4722789854223926706202),(1279,1080950781651853342),(1280,2028448957264014187371642338213922),(1281,3481959),(1282,1914086473058533414),(1283,594280738511653838060591497304),(1284,9150666051479267770566),(1285,1121528264047395029),(1286,7933050326129072193686),(1287,977397681265098894),(1288,118211594518678),(1289,4722789853673566847002),(1290,116562259992721),(1291,954876934080757899),(1292,3547423),(1293,28723642462),(1294,8855139778499468304443),(1295,968386083359498375),(1296,86441664500191847218667534),(1297,10551947473466041819150),(1298,14631026783),(1299,9150670554527931408584),(1300,1094477525801844870),(1301,11437526296992653131814),(1302,118211527385238),(1303,72846340956976084891861126),(1304,1288059732078305294),(1305,837771247731761298),(1306,16375980203),(1307,2629947),(1308,132506923630800),(1309,1121523864993988761),(1310,136905506832562),(1311,132506923581642),(1312,1121530463808848073),(1313,1581086),(1314,64987179116067311202762888),(1315,3514721),(1316,2892097),(1317,105563720523806),(1318,105563317870616),(1319,105563586306076),(1320,119861130018911),(1321,2892123),(1322,2842939),(1323,2580767),(1324,105565599572026),(1325,119859653386330),(1326,864771402066083904),(1327,28186771550),(1328,7084382990303103352984),(1329,3468384238362759135264),(1330,12987291524601739927577),(1331,16309305557),(1332,119311240364231),(1333,36574286084320138514333728),(1334,1292563883072208918),(1335,2810143),(1336,232759326963731764560974307354),(1337,3383639),(1338,232756606401022273084432007182),(1339,2547999),(1340,594280738511653838059383537734),(1341,2810191),(1342,9150548936445525671993),(1343,14698578120),(1344,1117010367546597430),(1345,72846451646445526441164974),(1346,75263602133733207933354120),(1347,3514655),(1348,1121530462063755417),(1349,708164270802527116120000036890),(1350,9150670557827942711496),(1351,113813011087441),(1352,136905506963634),(1353,1094504467595583658),(1354,3383631),(1355,3416411),(1356,2842967),(1357,968388282987126926),(1358,136905507012824),(1359,136352327802993),(1360,2744607),(1361,24181431293125797785845777),(1362,132505111470256),(1363,16644571265),(1364,62871780463815627174445190),(1365,113261375897695),(1366,8929061886975671803965),(1367,13208413754460270542886),(1368,95667310641286),(1369,14362591327),(1370,8633787858466026315806),(1371,8929278060856559296542),(1372,711649014735487071),(1373,118211795427475),(1374,132505111175335),(1375,9150670557827942449320),(1376,4722789838828884639758),(1377,16644964481),(1378,132505715417264),(1379,8855414550312466382990),(1380,3481969),(1381,136353804566617),(1382,8892371093803075444872),(1383,1040445877024571527),(1384,7084382987553988771984),(1385,65289669010057027776749704),(1386,15200693644016407478328),(1388,113812742193233),(1389,1445688469694595098),(1390,9187577559523492823249),(1391,931043344366741608341088960596),(1392,2028404384168011861222355525255174),(1393,132506990542897),(1394,1116976274834137143),(1395,864791195691196473),(1396,1085484072456282316),(1397,1058466322848465038),(1398,8892393606303452627088),(1399,129207784038539),(1400,96718788480624496352821280),(1401,113643749955255696299327544),(1402,132506923581610),(1403,129206240657503),(1404,7084261359569871495198),(1405,100066162106422),(1406,13651108582383788974135),(1407,1794248),(1408,120408200454175),(1409,11678236767),(1410,120410953343175),(1411,3481963),(1412,11585073225236054728730),(1413,1085497268072218825),(1414,68460191148956867469555976463627042896),(1415,132506722107441),(1416,12987016786332369551377),(1417,1058466323049865370),(1418,9150449786876590481433),(1419,1040445877025054862),(1420,972895730905194646),(1421,14161641672),(1422,1094495120404332698),(1423,3449191),(1424,1040449725315760270),(1425,13825851487),(1426,968390482010407111),(1427,968389382498336903),(1428,968388832742924438),(1429,118211594215559),(1430,14564294856),(1431,9187577558973267247304),(1432,968388282987135177),(1433,1067455377946534026),(1434,1094495120471548054),(1435,1932159147697750048),(1436,133605831172309),(1437,1058466322915647686),(1438,1121530462063894697),(1439,136905573990569),(1440,118211594494102),(1441,1292603468108464160),(1442,120410617782426),(1443,10551929440923711389721),(1444,1053962173263995023),(1445,70375053131808),(1446,12322934004626561294410),(1448,2028466290842674116885172300431366),(1449,127007620407462),(1450,1099011915513651410),(1451,232749654376493142173167042574),(1452,7505387856700126030729720984199195),(1453,1085497268139204777),(1454,109412682498185),(1455,1121528813870252208),(1456,113813010128967),(1457,2028466291749516060052333485178886),(1458,104576031423285595509874717),(1459,8634058125577939419334),(1460,86441664356061815668711446),(1461,64987548258139110620332170),(1462,62871780463815627778539664),(1463,114363102093451),(1464,4722776358819750739994),(1465,35063091961365645899743306),(1466,136905641001160),(1468,129207784562893),(1469,1094492921112412250),(1470,133605831139541),(1471,576512435256041497),(1472,1292563883072307222),(1473,95668115349537),(1475,13577380161132188991567),(1476,1121528814205984976),(1477,106390194915956985806004256),(1478,9150666051479267770439),(1480,12765570287404728147999),(1482,13208413754460270772294),(1483,1638557),(1484,8966180598543021719758),(1485,11437373169657520209951),(1486,851282046076911649),(1487,1121523315976634537),(1488,1099011914909294775),(1490,1040450275608510671),(1491,1121523315976364201),(1492,8560329705974331457736),(1493,14295613468),(1494,1040455772629418119),(1495,15906537672),(1496,1121530463808970968),(1497,136905506963666),(1498,11677212689),(1499,136904835915995),(1500,972895731106103367),(1501,11678122017),(1503,133604756594787),(1504,11677212697),(1506,14228742344),(1507,86441664446133808216096785),(1508,9187573055923462799573),(1509,8966158070098450620623),(1510,23287824478),(1511,1040449725315334227),(1512,981902380739747991),(1514,1053937981860438159),(1515,4722789856972504432672),(1516,69823399119540917132550219),(1517,12507189738243388162054),(1518,98967724851368),(1519,134156726722611),(1520,4722789838828884672534),(1521,134156593365165),(1522,1085494518957547718),(1523,132506990280785),(1524,2170475350252355934763081817276495),(1525,1121502422503899308),(1526,69521130771167260804972683),(1527,579425459663930110651060027592),(1529,118761685827607),(1530,12617996332616565317657),(1531,1666466560019808338),(1533,8892389113699881304268),(1534,75264635367587863086825505),(1535,2271889873848535090615370251567138),(1536,2332744531810993868252225357930575),(1538,38689094508320406116761629),(1539,1044962122311327951),(1540,2068998919981883390543564107759622),(1541,12953436218),(1542,118761685434451),(1543,3039579),(1544,968389378673074311),(1545,1040450275608019079),(1546,52592995943107637403115602),(1547,12765628835850292445263),(1548,576522881019347023),(1549,871582634145186394437883461663),(1551,900815593589661723),(1554,1085496717980942542),(1555,1085496717242679497),(1556,901329760518984575619112189995),(1557,132505110683753),(1558,73753367367580133203099736),(1559,109962841014305),(1561,1094498968963268755),(1562,1044962121573015718),(1563,972895730300870809),(1564,7018315433057865028918591479332955),(1567,132507057725640),(1568,1121523315976626377),(1569,11806492703664571351065),(1571,133605830877365),(1572,1121523865061089449),(1573,8929206035155875692742),(1574,1040450275608436886),(1575,86441664338047417159204889),(1576,972895730301067417),(1577,1085494518957662409),(1578,136903896277207),(1580,132506990485703),(1581,1085495067505336465),(1582,132507057684680),(1583,129207784661197),(1584,11677212701),(1586,134156727894099),(1587,120408201478177),(1588,1085496717980950733),(1589,6775141880085588885621298107613254),(1591,72846377854950238275879057),(1592,174244678749431241451329092837468900294690),(1593,13318999609771288756258),(1594,1085494518957695191),(1595,134706349539536),(1596,1040450275608510665),(1597,38689094611906496349798432),(1598,8892371093253520957623),(1599,38689094575859555442573334),(1600,132506923507913),(1601,93698466418669450288111638),(1602,15200693613226860347424),(1603,968369587665166474),(1604,65894353330339971014951115),(1606,12618523257621661278278),(1608,118761684885527),(1610,14698479773),(1611,1040450275608092807),(1612,70375053066272),(1613,576522881019273248),(1614,16617053857906804222948496783695994914),(1615,8560329705972183711912),(1618,9187559539076260004040),(1620,1121523315238314134),(1621,136905573728345),(1622,136905572950073),(1624,103367400751573946060759059),(1626,136903762043084),(1627,1121523315976511686),(1628,8560329705974532849870),(1629,136903761952921),(1633,136904768684245),(1635,9187564043226314375342),(1636,136904768413877),(1637,247605539200120032794440384522),(1638,4722888963654916227154),(1639,972895727683575891),(1640,14228791496),(1641,1121528814138753193),(1642,75263602025646816876478609),(1643,132506923434089),(1644,1121531009068007592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241c3298c1b1485 0x12e422687410c72 0x171425e89150966 0x11f402a878a8c97) (w 0x1a3432986390c76 0x13dc00e86050c16 0x14f42a085ed09de 0xb6432583fd0be6)) (q (w 0x2b2c5a585c5097a 0x242448880d7121a 0x1744080890b119e 0x286c3b3871d0fae) (w 0x20f43fd8a5f163e 0x246448a891b1226 0x7e066801f065a 0x3361d783ab17b9))) (q (q (w 0x1c4a06bc3f70b59 0x17ba16cc2a3054e 0xc82196c60d042e 0x4540d9460b8d3a) (w 0x192e25e8cd68c1b 0x12da34ec0411871 0x104405c4727889a 0x2e428483fa8f1f)) (q (w 0x1ede21084131562 0xeec1e48b83120d 0x1fce01582228fd3 0x2f040d3857d10e5) (w 0xfec2318310901f 0x17640b78b7d0082 0x1b9459f845282df 0x13ac231835088a7)))) (q (q (q (w 0x2bfc05c83fb121e 0x15f42c0857f121a 0x2f0425e887308a6 0x242c4fc85c70b8a) (w 0x16321a8c6bd0202 0x12e45ec82f7179e 0x1f5c3e487e11432 0xbdc507457f883a)) (q (w 0x10745d280450aea 0x26c5168c1e905f 0x163c22684bb05ee 0x1f8450c857f0b1a) (w 0x2dec20e87d70f92 0x286441784eb0a1e 0x2f2c1fd457f8fc2 0x21cc26d84df0afa))) (q (q (w 0x2ed45e0880f10a2 0x2f22bfc57f105f 0x143c37887c30512 0x1aac1f88b9d0892) (w 0x1b943708b3f165e 0x203c428857d0bb6 0x2f0425e84d510e6 0x27e42e385c50386)) (q (w 0x1af448b81011216 0xfc600f891b06a2 0x203e1dc8841120d 0x5a40da801b0819) (w 0x286c54381151026 0x21062438b2c881b 0x12dc20985f50dc2 0x103445980950972))))) (q (q (q (q (w 0x13b4355874b0f32 0x24244888c1509d6 0x134426684bd0d7a 0x21443f489030bd2) (w 0x241448b85c509aa 0x171c080890b101e 0x27c425c440d93f2 0x224e58088b3012a)) (q (w 0x404485840d121e 0x135442884bd0b8e 0x103648b89f90b8a 0x242c25c83fd1085) (w 0x39c3e188438202 0x176c35586ad09d6 0x12f426a8851081a 0xfc448689f90b8a))) (q (q (w 0x242c48d86bd06a2 0xd4648b801f0202 0x1f442e284bd0e3d 0x12f42e243f18fae) (w 0x44c459440d8f36 0x26e61fe80950a82 0x1c7450d83f11695 0xfc6080890b083a)) (q (w 0x243c4fc840d0b8d 0x404485841d07e2 0xfdc5c6853c87e3 0x1036355810309d6) (w 0x18144f284130d39 0x277c20686b30daa 0x1f5c3ec8a730f92 0x1b3448681011216)))) (q (q (q (w 0x191a206c5d90b12 0x104c3db804108c6 0x171425e87f707de 0x242c2ec840d0b8e) (w 0x26e45b143ef8202 0x113422d84b3096e 0x84c56f86750c72 0x1d7c1f9874d104a)) (q (w 0x135426684d110a2 0x1d9c3fd85c5097a 0x20f427687d7105a 0x245460a871d1436) (w 0x233c484891107de 0x242c2f489170d2e 0x12ca1f7c90d0202 0x141c20989e50882))) (q (q (w 0xfce2ec846b18be 0x2142206c09518cd 0x171425e84d51126 0xfbc48789f90b8e) (w 0x245c080890b07e2 0x163a1f7c01f06a2 0x29e40b485cf18ca 0x1c7c57383fd1486)) (q (w 0x1acc41687d10db6 0x2414503871d1436 0x171425e87e9101e 0x40448589f90b8e) (w 0xfc648b89130c0e 0x11ac1fe8a8f18e1 0x173c2ed88d10c66 0x277c4f586b30d56)))))) (q (q (q (q (q (w 0x24443eb87d9138e 0x244c48b8697119e 0x12f4582879a89db 0x142c27685c70b8a) (w 0x40448583f1121e 0x286c3e8859087e3 0x22cc1dc890502d2 0x11343a08095120e)) (q (w 0x40448584b30972 0x281c5df8a7889db 0xff460a84eb0a0f 0x12f426a885109da) (w 0x245c4fc85c70b8a 0x3232276c3f1121a 0xff450d85070ece 0x1354428840d0972))) (q (q (w 0x27e42e385c5097a 0x243448b81011216 0xfbc276890f07e2 0x17221a8c01f06a2) (w 0xfbe0d384bd105e 0x2ac41f8c46f096d 0x13543ae88510f86 0x1e3c2a644ed897a)) (q (w 0x2d5429181028a0f 0x1af42ec816f07e6 0x28a417483cc82df 0x1f0c04880950d5e) (w 0x213c2c6885109d6 0x2c3454387d109aa 0x404485871d1436 0x11ac237890f00f2)))) (q (q (q (w 0x110425984b9089a 0x114c0b78b2f0876 0x1b9448b81011216 0x1af43708605167e) (w 0x246c1a88559003e 0x242c2bf83ee82df 0x246c1a885590202 0xfbe0b78915003e)) (q (w 0xc8418f81170435 0x1e54389875505ea 0x133415383d90f26 0x2c3438a867f0b86) (w 0x297c130877d101a 0x233c48489110e3a 0x157c3708605066a 0x240c1b089070ab6))) (q (q (w 0xd6c5ee826b06aa 0x2cfc372856310e6 0x17a41f7890d0ab2 0x7c35e8351122e) (w 0x163448742619236 0x1f0c25a844d0b2a 0x2c343e884d510a2 0x404485871d1436)) (q (w 0x39c27586bd122e 0x10ec22086ab0d5a 0x5bc1308b2f0bb6 0x1b943708b3f0c0a) (w 0x156400f891b0d7a 0x302c483416f86a2 0x17242c781d502d2 0x1c7450d87d70fa2))))) (q (q (q (q (w 0x12f4487811d1166 0x69c4da855509d6 0x15c4439841d174a 0x242c2ac86cd1596) (w 0x11fc02941a78202 0x1f4433e858f0b1a 0x14e38e8a1b101a 0x14a130c46313ad)) (q (w 0x142c287890f09da 0x2444319850709d6 0x181c080890b1212 0x1e8c2088c2e80a7) (w 0x8420543ef8a9a 0x163431a8a790bde 0x1d2c3cc83ef09d6 0x24442e4867d0caa))) (q (q (w 0x245c48986071212 0x1f4438e880d0fae 0x242c52f8b1f1436 0x86404243ef8202) (w 0x240c02385f10366 0x48464383fd1166 0x15442a687a301fa 0x16343e1872687e7)) (q (w 0x1c941f984eb0a1e 0x135426688510f2a 0x24441f784bd0b86 0x245430385611212) (w 0x15b42b4891300a6 0x286c3e88a87122e 0x15c44398a5f163e 0x242c2ac86cd1596)))) (q (q (q (w 0x26d2029c1a70202 0x14c48741a7960a 0x5bc3668acb034e 0x40448583510ab2) (w 0x12243464053803e 0x5be26c86170e52 0x2ba20d3c4630965 0x1d74422435189b2)) (q (w 0x1041fd864d09b2 0xfbe283850f0a06 0x15421f9c4dd1661 0x118c3df44538a1e) (w 0x1b0454144ed87ea 0xfba2bfc6e10dce 0x15fc558862308de 0xd44283850f0eba))) (q (q (w 0x241a1f7c5070a06 0xa7c1c583df14c6 0x19ac5e086910de2 0x15f465a887309b2) (w 0x176c08143df8ab2 0xfe461684ed11fa 0x3204596450787ea 0x170e4ed87e08aff)) (q (w 0xf845e08a65120e 0x1b8c14f8873066a 0xf863118ac50b02 0x2cb22f8c23f0d25) (w 0x1af41ef85590a0e 0xf7c48683e11386 0xf7e080890b0d7a 0x299a1f0c5230171))))))) (q (q (q (q (q (q (w 0x13641fd83e10bb6 0x1af437086231762 0x2cfc5fe8b4a87c3 0x18d61ef86bd0dca) (w 0x19d634882810de1 0xfec181866b17ba 0xfbc2ed8b7d0d5a 0x188c5d88b3f0dca)) (q (w 0xfbe1f086bd0dc2 0x2f7434ec66d0ce9 0x24342b1887306b6 0x2cfc1f0863507de) (w 0x246c35e83df0dca 0x4044858053003e 0x2ac4015860287bf 0x1ca45a484b887c3))) (q (q (w 0x140c05c43ef883a 0xfe42c1463587f6 0x4544e8458387ea 0x241c62d8bba8e3f) (w 0x10e422284b90e82 0x1c9e2088b668e4b 0x1edc28483e10971 0x176405b87f707f6)) (q (w 0xc1417640b98172 0x142622684ba87c3 0x243c04d8c1f1515 0xbdc2ab850b0a1e) (w 0xdc2e387e11432 0x242c25c84b300c2 0x2df41fd478f8202 0x1043ccc66b0bb6)))) (q (q (q (w 0x242c3c7841d151a 0x21ca020c6cd0202 0x279c07e83311906 0x176c1668ba5008a) (w 0x140c5be80d90d5e 0xfec31a87e10d86 0x10425e84d90b92 0x2a32020c1011216)) (q (w 0x2d2a05cc6610172 0x1b3402086359596 0x143c08d85568083 0x2a323c7c4b90f86) (w 0x2e43c7841d0f32 0x1b1463740b989c2 0x141c3468691151a 0x141e56584e10cd6))) (q (q (w 0x141c1fd8c611755 0x2ed443988510172 0x242c36680411782 0x142c5b340418202) (w 0xbdc2aa8b410afe 0xdc2e387e11432 0x104425c84b300c2 0x242c02084dd07ea)) (q (w 0x1b3431a40378202 0x198434c4037806e 0x241c5b382c70173 0xfd425c8741081a) (w 0x319442142f789ba 0x241c5ee87410d8a 0x316c33685db058a 0x24345658a39145e))))) (q (q (q (q (w 0x104421d841518b2 0x214401e8acd05ee 0x2f043928bb510e6 0x1041fb84dd006e) (w 0x242c02983df0d9a 0x2c6a00fc01f0202 0x18743704037890e 0x14e3c988268083)) (q (w 0x40633e88150b95 0x18fa17bc4210975 0x3845d243df84a2 0x2822206c41d0aaa) (w 0x1b9a283c5fb088a 0x32da31ac61f06c6 0x8e411147258826 0x1d0624783fa8473))) (q (q (w 0x172c36d867b07b9 0x1c7452389df0efa 0x1a0a3c7ca1b14be 0x13545888799902a) (w 0x105620a84b88f37 0x30da3dbc4f30a7d 0x13cc29e47c393ce 0x1fde2368ab08fd3)) (q (w 0x203e208850f0a99 0x1532417ca5506f5 0x2d9a421c50b0822 0x21161fa84391902) (w 0x1bc2427c6c90dc9 0x1b741fd80cd0926 0x214629484450c4a 0x1bac3368beb0dc5)))) (q (q (q (w 0x1c0448388510d1a 0x1bf448b86f91236 0x2f7436486e890a3 0x1a4c33682c317d6) (w 0xaf466c48938d1a 0x33434886f1119f 0x19b45f586e491a3 0x224c31288d10dd6)) (q (w 0x246c380890710a2 0x214637e89170df2 0x14b41fd48939386 0x334468c48d0de2) (w 0x23f622086850c4a 0x3345ee86c90de1 0x3363478b5b057a 0x3343368beb0dcd))) (q (q (w 0x241c428889311fa 0x245c37c891b0e02 0x270c37040cd8dfa 0x224e0828b5690a3) (w 0xdea47ec6c50de1 0x33400f49058e36 0xfec249868c803f 0x1dd63ba85ec819b)) (q (w 0x1bc2488c35f0dcd 0x57c2c74913850a 0xbc07081fc922b 0x26e612f864c922f) (w 0x147c17d80cb01e1 0x163c11882750266 0xf641ed8197032a 0x1f5c3c387370f92)))))) (q (q (q (q (q (w 0x163a065c3910fc2 0x12c42ce40f1999e 0x24ca099c50d0aae 0x10e457f42fb8696) (w 0x1942258c5510aae 0x136c23c49d78bb2 0x166c25d49db8976 0x283a2cdcb27083e)) (q (w 0x2c9c20f85550a42 0x15c41a58c7a93c7 0x5840b2871093e3 0x58c0b3870e93f3) (w 0x2996240865e940f 0xd161c6834507b1 0x276253cc4e31549 0x92437349d988c6))) (q (q (w 0x2352122cb5d048a 0x1802541c00f001a 0xa4c11c4a8b8522 0x2454142398056) (w 0x14ac29086aa8527 0x2a0e1e589028a57 0x12ea547c5d90a55 0x14842894acb813a)) (q (w 0x2b9e10e85fc95af 0x12e2574c65317cd 0x14845e84b01814a 0x2c9e2428478961b) (w 0x2cc62c98a990a79 0x286a029c05315bd 0x11240114adf8e02 0x892011c0c50492)))) (q (q (q (w 0x11141fd4b49847a 0x23545148c32969f 0xb8c36086ac96af 0x2d76140869096b7) (w 0x2dde06e8b6f11a9 0x2dee0aa85bb0361 0x168c5c1c41307f5 0x12ec0518b02970b)) (q (w 0x2e365598783083e 0x28925c7c1dd1119 0x2e4e3c184df15fe 0x12e2228ca0308a1) (w 0x2c0a5cec41f0122 0x1e0c5c984b9012e 0x2bfc55987830822 0x2745814b93944a))) (q (q (w 0x2ae625d8b8d1572 0x2acc512850d0f06 0x1a843b18322971b 0x1b8437386b3066a) (w 0x1e0c5828b8c8ec7 0x28942ca8a251566 0x173456288c8960b 0x283c4668ae5052a)) (q (w 0x15342ac85790af6 0x79457f859f0822 0xf1c1de8afb006a 0x1e0c5598b051606) (w 0x17365c9884b144a 0x283c300829b16d9 0x2bfc2cf89c3088a 0x231420e8b93174a))))) (q (q (q (q (w 0x289455987830b9a 0xfec62985068537 0x2bdc23085df196a 0x1e0c2e688c5083a) (w 0x289455985010a16 0x2c0e4e1872895f7 0x23143c18ab315f6 0x2ae257dc29b0b9a)) (q (w 0x1e0c2e688c5083a 0x2894559829b0a1a 0xfec48b81509573 0x2bdc230846d0bbe) (w 0x140457d85551572 0x1074512829b0a16 0x2acc3c185cd118a 0x153448b85548537))) (q (q (w 0xa6e2da829a8b9b 0x1e0e10682af157d 0x3342512c0df0401 0xbb2559c59d0a46) (w 0x1ac43558ab9860e 0x2bde59384b8957f 0x109a506ca0d0971 0x155c2a88afb8872)) (q (w 0x2c9e28586b0960b 0x142c35583070d61 0x2db417686b096db 0x2d145964b8d8a16) (w 0x2e8e1e5829a9727 0x17ec301823d0445 0x2ed65d1890e9757 0xf6a5ddc1e31101)))) (q (q (q (w 0x51a5dec39103b6 0x2ed25dfc7a30a4e 0x2d045c94bb58b5e 0x105c5d54b418aa2) (w 0x194459986469783 0x2f0e22286009667 0x2f3e2d98ba31215 0x180a5e8c2d711b1)) (q (w 0x26c14d4bd3883a 0x2f660df829a8137 0x175a04dc09b179d 0x2ed404d81810266) (w 0x26e5ec829b179e 0x1e8c0a3850101f5 0xcfc438880b0afa 0x1bca07dc335067a))) (q (q (w 0x2e343ef80fb03be 0x23643fa82030416 0x166c48540fb91aa 0xf242d98ba301f6) (w 0x60c0ba814f078a 0xefc01a8bb50382 0x2e8c486829b0136 0x2e8c48640358b62)) (q (w 0x10dc55940fb8b62 0x60c099c4bb096e 0x166e0938ab108da 0x242a2ebc41707f5) (w 0xa6c01a80fb0b36 0x26c2d98bb51746 0x704091890c806b 0xa6c04d80350302)))))))) (q (q (q (q (q (q (q (w 0xd62d88bb51746 0xa6a04dc41d1755 0x16b20dbc035036e 0x1a922cdc6f10926) (w 0x2ca425d46f385ae 0x12342744871896e 0x1a9640c86a489d3 0x2ac614d81b90069)) (q (w 0x1fda594c2d7063d 0x243c5a088710a1a 0x2e8c55885af13c6 0x283402241b7836e) (w 0x283a3fbc41d1642 0x2b822a2c5210a8a 0x1552438c3eb0bc2 0x2c8a487c4450876))) (q (q (w 0x2bea0dbcba3036e 0x28362ab8551005a 0xd414d81bb036d 0xac0168602806b) (w 0x154420b8b92836f 0x28b439341bb8aae 0xd407d429b87ea 0x3ee30b85fc806b)) (q (w 0x10a2393c43b0851 0x3ac0ca4ab18872 0x174435140eb82b2 0x2bee311868c82b3) (w 0xe1432486691161 0x1b9459f8a330606 0x165465a81029647 0x1aac35683850ca2)))) (q (q (q (w 0x2d3c3714b938d7a 0x39c5918b931466 0x2c8e35e86ad0d56 0xc14327838305d9) (w 0xe0e33386f1090e 0x22c433483a50de1 0x1b9459f8a330606 0x193c2958b228c9f)) (q (w 0x1ab435580e70706 0x122432843838d7a 0x2aac00f464f8c92 0x1bf426381009557) (w 0x2c8e08a853e8203 0x2d3e45c81d310ad 0x24e445e81531139 0x23240a988a89727))) (q (q (w 0x7545a74ba3928a 0x2e1a5dac1c3018a 0x243ef4b878dfa 0x2446c4bcf801a) (w 0x1f1a5ecc00f001a 0x2f9e0078009001a 0x24006800f14b9 0x2fc604f8a5c97d7)) (q (w 0x2fc25fcc5590289 0xe1c36c4bf18132 0xc0c194836697fb 0x54421243298476) (w 0x302e2ec86029807 0x30564aa8403129d 0x144a60dc5d90bf9 0x14b43654c1d8a46))))) (q (q (q (q (w 0x95c33486488d97 0x132426a8978983f 0x26542b888809843 0x30b6330868e9847) (w 0x1bc2617c50f1609 0x17444954c318d7a 0x30c2488076986f 0x18458e44918176)) (q (w 0x115c2278b629873 0x1bc424986709877 0x15444fa812c8ce3 0x23c04487c6987b) (w 0x315e332864c988b 0x1f1a630c23f0d1d 0x1722631c08b0122 0xf40a24c65898e))) (q (q (w 0x1e263c4870a98cf 0x2d72636c6170d1d 0xabc4594c6f8cda 0x139a638c66d0d32) (w 0x320e6388c7b891a 0x57c2e480cb1695 0x1c0405888c10197 0x212c0ed8c83006a)) (q (w 0x223425e88c3115e 0xe9445b88b9076a 0x19b463888d1075e 0x230c45780ca9907) (w 0x2302065c70103be 0xd41fd80cb0b3e 0x223445c8c8309c6 0xe941da83af116e)))) (q (q (q (w 0x19b425e8c7111a2 0x1b241d086f08197 0x9cc23e8c9c8743 0xf642e485ef0c72) (w 0x1f5c5018b0707ba 0x1c74418856f0f0e 0x77c3808b4b0dea 0xd641ad88b910de)) (q (w 0x2d6c3728ab7066a 0xbc446188bb115e 0x1a9a5adc8c7006a 0x18145ad4c7186d6) (w 0x2ec446285db0dc2 0x16242d685170a52 0x2e5c460888d0326 0x1b24349862315fe))) (q (q (w 0xe8433086530926 0x320e342885096b7 0x2dfe01a870116fd 0x1c040f185c30b8d) (w 0xcd41ac886f1172 0x1b8437185591976 0x1a1c2e1c6c9006a 0x124c6418b5b053e)) (q (w 0x31825adc6c90742 0x189459f86e70dd6 0x17c631285f09907 0x31dc3714c879386) (w 0x189464189c3190e 0x128e25186a298ef 0x2d6c63bcc7717cd 0xb5c55b84a296b7)))))) (q (q (q (q (q (w 0xd4c2fe88b5118a 0x334c37385df0476 0x1af446586b30c4a 0x22e21a9cb5b116e) (w 0x18941a987011222 0x1b821a9cb3f006a 0x158c3d844a38d92 0xb5c24180ef0862)) (q (w 0x65c0ca85c90b8e 0x291c1bc891501d6 0x1e143b787c90e66 0x57c1ec877d0efe) (w 0x2e5c460888d0722 0xd438081e315fe 0xd3c45c886f116a 0x22ec19a835906b6))) (q (q (w 0x1bc2077c6231186 0x3bc37249118cc2 0xd4c5f386c90946 0x1962077cb5b116e) (w 0x1bc41d588b915c6 0x14a444683fb0cd6 0x2f9c01a8b971386 0x22dc31286230dba)) (q (w 0xd4e077855916b6 0x19ac349829f0b85 0x31dc4e1868d1386 0x2302077c35301de) (w 0x11542c8435388aa 0x170e27283fa8947 0x14546258007084d 0x17645d08382956f)))) (q (q (q (w 0x111421c89e495c7 0x2e863d489bc96b7 0x230422685b91062 0x1bdc3338c5f0622) (w 0xc4263bc5d9119a 0x17f2641c4630cce 0x17645334c878c3e 0x320e2098c8307f6)) (q (w 0xff42c48c7708e9 0x230263bcc83117a 0x10944648c770376 0x8742fe81510c36) (w 0x320c2ec8be704c6 0x6ec5cc4c7780ce 0x95c64f843b084a 0x38c06f8c77041a))) (q (q (w 0x1c07382e505d2 0x6ee3218c830bb2 0x31de64186431731 0x119c645cb3907f5) (w 0x6ec3e3841b18ee 0x6ee1c280670bb2 0xe1621280070a25 0x31de211850f0f8d)) (q (w 0xe161fd84670709 0x106c1c085110f8d 0x149463b838507ea 0x190c03381bb0d62) (w 0x1f1a0ddcc830bb2 0x32241c2c51108e2 0x2f9c10e88b298ef 0x1aac35883070cd2))))) (q (q (q (q (w 0x105c20d815118ee 0x193c3248c8307ee 0x322c63bc5d90376 0x32262ec81bb0c9e) (w 0x11d40028b7d0849 0x193c63b83fb1912 0x6ee64185d90376 0xc4440885d916f9)) (q (w 0x13040294c778376 0x2b24416867d098a 0x159c29e87bd14e6 0x13ac293814910de) (w 0x18c435586f7048e 0x2a3c33086c31192 0x9c01888110a2e 0x22fc5d484250c0a))) (q (q (w 0x22ec46085b918ee 0xff42ec86971186 0x194c4668c83117a 0x2042013c1bb0622) (w 0x17640dd83111672 0x97c4594027804e 0x14e2ec81bb0ca2 0x91e28886eb0d55)) (q (w 0x524437856711f1 0x1ac4275891701b6 0x87445a8b3305d6 0x2f9c37b823b043e) (w 0x9fc33086c51192 0x1acc2ec86510622 0x14c3e382470206 0x10f40a888bf0322)))) (q (q (q (w 0xfdc21c84170836 0x23340dd8311004e 0x2a4a013cc830bb2 0x2e9c5f38669146a) (w 0x1af41c186ad05be 0x9e01380538bb2 0x96c5d58c4717cd 0x180c11e800504be)) (q (w 0x36e01389e50bb2 0xb8c3e3822104c5 0x1b1435586ad01ce 0x9c2ec86030422) (w 0x32c34840db81b6 0x2f9c12b88b28197 0x1764301823d01b6 0x1ae206dc02713ca))) (q (q (w 0x2fc42541499052 0x19fc33e829f0996 0x22f42dc871d101a 0x2bbc237805b1182) (w 0x22cc11087c7070a 0x110422486c50d56 0x23243188be70dee 0x14c3308669119a)) (q (w 0x2794301823d0c0a 0x19243298651004e 0x2f9a029c5d901b6 0x8f417281918cd2) (w 0x192401389e50c06 0x14e02985d901b6 0x14c35686c50321 0x180c11e80db0c92))))))) (q (q (q (q (q (q (w 0x9e2ec802713ca 0x12da029c3330aa9 0x281441840db88d6 0x110431841918ba2) (w 0x15842b1888a8377 0x8ee2b8887e843f 0x2622123c57110dd 0xb9a10fc21f0476)) (q (w 0x22fa11dc54d0876 0xcc455c425b8242 0x140c2a886ab01be 0x232a16fc5250a56) (w 0x71462742e3804e 0x7540f2884a8663 0xe161de89028667 0x106e49784c71245))) (q (q (w 0x2252212c0f70299 0xd6c21244c18b4e 0x11240a644c59976 0x2c32265c62f088a) (w 0xeec1c245258a8e 0xcce1998b4e870b 0x2e42293c09518c5 0x3c45845678b76)) (q (w 0x22c626e8afa9023 0x1eda459c5bf1645 0x95c62b47b78b6e 0x28162dc8b6491f3) (w 0x2882539c5c1178d 0x16e43984a218b76 0x2ae62df8cb08e63 0x1832422c43f1089)))) (q (q (q (w 0x16d456f460d8b7e 0x4062d9810095bf 0x3192438c1fb10e1 0x1c046214b0d8dfa) (w 0x1ec61f487b09647 0x2ed2207c5b9081d 0x16e43e74b4f834a 0x2d9637e8c188f9f)) (q (w 0x2cc24f8c6f913e1 0x178c4784b318b6e 0x20de561883691e3 0x2782561c5bd17d1) (w 0x1405649e18df6 0x16c45fa40ab8156 0x16c62db87e8815b 0x2c322dbc5790cdd))) (q (q (w 0x16cc5b247e98b66 0x20fe2dc883e961b 0x30024f8c1e313e1 0xe444e64b658b7a) (w 0x1c2439180849723 0x1942cc84788e13 0x1c8e0148c1080cb 0x62e00280070315)) (q (w 0x4ca5d3c5d10bdd 0x17e45a44bb588d6 0x1f9c2ea40338066 0x1f9e21385548bf3) (w 0x1c125e3c6bd0dc5 0x11345984be980ce 0x2262598c4b707fa 0x5443184bf583b2))))) (q (q (q (q (w 0x19c13146318bfa 0x184a600c6490c8e 0x2743e3461398e6 0x300c3014c118146) (w 0x306622a863e9807 0x32a1c3c3870db5 0x3740c640cb8cda 0x125e24b8076831b)) (q (w 0x1a8212dc25b10dd 0x1b2c5f146a189e6 0x3400782029887 0x3c0fe4c478012) (w 0x1de63a4877883fb 0xbda627c6070dad 0x142c35542f78146 0x318e28589f498af))) (q (q (w 0x1e5241dc4711075 0x108c3004c6585b2 0x14a43724c738bb6 0x10fc3734c778d8e) (w 0x13cc5614c838882 0x322616b83209587 0x3c00680091045 0x3c00481fe9917)) (q (w 0x3400488e4991b 0x270c34948e5801e 0xb0c3128c8f8dce 0x19ac46886908587) (w 0x328636383fb1927 0x1bc43358c7707f5 0x323e64786231942 0x328637886870dc5)))) (q (q (q (w 0x2b0a651c1531141 0x32846474ac38ba2 0x327e30b8c9e9943 0xb0c1de88cf1941) (w 0xef45ee48cf991e 0x233c1d583af191f 0x5a465142c38586 0xd643368c8e919f)) (q (w 0x1bc2650c2c306be 0xd64647439d873a 0x2f8a647c2c306be 0xaf4161868f0dbe) (w 0xb0e6508c8f075e 0x323e08a810510fd 0x2d2a650c6f91931 0xd443b86f90ae2))) (q (q (w 0x1fd40ee80109947 0x329e006800f0012 0x32be0af81691119 0x323c43a81071249) (w 0x3c00487d4991f 0x3c5e74cb1801a 0x32ce2708692979f 0x26d265bc50b1681)) (q (w 0x26d265ec43b088a 0x8ea65fc437087e 0x17d406f820108da 0x299c63189b50d5e) (w 0x32f41fd88410a5a 0x142c5a28cb7163a 0x17062e08a748403 0xcc253ac1150645)))))) (q (q (q (q (q (w 0x7341ec433182a6 0xbf41024cc1867a 0x4b2662c5e7045a 0x2c002835b069e) (w 0x335e3648aa699a3 0x32aa379c4f30de5 0x8fc1654cab8d66 0x1bfc37d89b08597)) (q (w 0x2f5e19f8bd699b3 0x336e1ad836311c9 0x164266ec403094d 0x1e1c5914cdf905e) (w 0x338e01a871c99c3 0x11c43284ce58efa 0x2e2e2b68b8a99cf 0x86a110c2211759))) (q (q (w 0x25c06d4bad803a 0x33ae03c84b899d3 0x86a567c091159d 0x18ea676c70b0ea2) (w 0x11b448b4cef960e 0x33ce0b2870299e3 0x321a67ac6170dc5 0x241437a4c87843a)) (q (w 0x16d40ea88f4920b 0x33e6231864c99ef 0x119c3264cfb8cc6 0xa5425b4cfd8cc6) (w 0x3406088870299ff 0x1c32681c24d0539 0x30b2682c3b3076a 0x2f5c4c44d078c36)))) (q (q (q (w 0x90c11f8bc71a13 0x90e14f87011a0a 0x3dc189835b1a11 0xabc159870d0d8a) (w 0x1c643c24d09853e 0x30c42498cba8e33 0xcd453e86bd0dca 0x261426a871907ba)) (q (w 0x249414f82431a12 0x68a121c94f0e02 0x294412147198506 0x342615c885d0b4e) (w 0xac401e84c50e19 0x2f5c42e8989055a 0x2e5c2d58a510486 0x34244c286ff0b4e))) (q (q (w 0x1c364a78925053e 0x4ba684ca7d19ed 0x13346324d0b81e6 0x32842b4838d1a1b) (w 0x1acc4fb8bd719ee 0x30c4378898914fa 0x2494473898112c2 0x342237fc94f0dfe)) (q (w 0x1a6457f4d098d7a 0x34461b8876a9a1f 0xd419889c91645 0x2172689c391067a) (w 0x1c340f580350486 0x1c3603c8d028487 0x23d268ac03d0185 0x2dc268bc0350e02))))) (q (q (q (q (w 0x144c38080e117f2 0xfc357816909d6 0x1bb40cd819f12fe 0x34142d385a9172e) (w 0x1aba01fc8bf129e 0x2f342c784eb1a12 0x22fc4bf816914a2 0xdfa0cdc94f0e02)) (q (w 0x26125b8c6af09d6 0x2dc437586990dfe 0x294421581690e02 0xfc2d38b9712fe) (w 0x22fc4a7893b0486 0x13ac51e821e807f 0x2a5c3eb858f0b8e 0x2744380873b0e72))) (q (q (w 0x169c4bf8a5102d2 0x253c49d803f191e 0x1c044e6403f917e 0x1bfe1c88243806a) (w 0x12428f84830f15 0x17242e3810b0222 0x2da40d88197032a 0x1e1439c8733148e)) (q (w 0x120e0a9877d0efe 0xcd453e85810dc9 0x2bfc215848307b2 0x258401a87010336) (w 0x22fc49288e71302 0x120a0cdc94f0722 0x239c4c08961006a 0x1e044ef86d7086a)))) (q (q (q (w 0x29f437d8a6b07b2 0x66c35986bd1312 0x227c1c888bf124a 0x66e4a7893b007e) (w 0x227c0cd8d1310fd 0x253c492893b007e 0x146c35d403f917e 0x120e3a8870a8337)) (q (w 0x1dc428fc0351079 0x54c1bc473386f2 0xb5c01f89868ea3 0xfe492893b059a) (w 0x1dfe28c847d0f15 0x17240858111009e 0x28842b3858f0b8e 0x2a1c3e88a4713a2))) (q (q (w 0x5a438083790ee6 0x169c5cb897f0856 0x239c4c08961006a 0x54c56d4989917e) (w 0x444024870294a3 0x54c5b481b10216 0x2a1c0cb82750e16 0xcdc1bc87730e6a)) (q (w 0x25841ed83d90676 0x253c49288e71302 0x227c528870102a6 0x22fc4a789251312) (w 0x1343bf4049806a 0x171c2e4810b0222 0x6c41be85670b1e 0x1dbc3e48a47035e))))))))) (q (q (q (q (q (q (q (q (w 0x5a43be87850e72 0xdf452a8566832f 0x444381804d009e 0x5a40d781b10216) (w 0x171c278857284eb 0x1ce454b87d70b1e 0x1d3c4c382750e76 0x160438582050f3e)) (q (w 0xcd453e833f0676 0x2494473898112c2 0x1c040b4842b0262 0x139468a4581929e) (w 0xa9c42e898503d6 0x9d403c870b054a 0x239c4c089610362 0x135a13ac29f02d2))) (q (q (w 0x1ebc12a82a508aa 0x1d2c3ad820505b2 0x146423e87930f2a 0x163c2e385c900aa) (w 0x2a5c3eb837d0ace 0x9d439d87390ee2 0x1c040cb858107ba 0x2e5c4bf842b02d2)) (q (w 0xe441c6889f0b4e 0x26044b08049071e 0x22fc4a7892511ce 0x146464e4049806a) (w 0x163c18e85c7071e 0x33041a283dd08fa 0x31fc54b87150fae 0x1cec39e8739032e)))) (q (q (q (w 0x5a44e888330e02 0x169c5cb897f0856 0xcf4473898112c2 0x54c4488330832f) (w 0x323c0cb889f0722 0xfc01a804910fe 0x22fc4a789251276 0xfe4a788bf03aa)) (q (w 0xf62024c0350de9 0x1c044a7419799ca 0xfe1e5803e84eb 0x188c562842d0d31) (w 0x271427484b6863b 0xfe1de803e8663 0x17bc2f9842f0c29 0x1a445628bae868b))) (q (q (w 0x135e0b08cf2885f 0x42c68044e98e16 0x18562b685c48b03 0x66e351819b0d4d) (w 0x1c4c3a688290ba6 0x17641c145d38e16 0xfe01f890c8e6b 0xbb23b9cb531615)) (q (w 0x1984348477f81ce 0x1ebe64788be8f3f 0x526389851d0291 0x4ca217c529085d) (w 0x20ce3288aef00c6 0x15ce3a587c50ae5 0x1f1613d82850c99 0x1bc22e1c4e30b85))))) (q (q (q (q (w 0x1a9a42ec30d0612 0x11145cb487f8ba2 0x2432448c74f178e 0x2c2a473c03f078e) (w 0xd44e6492589ca 0x1b6c28e86b89313 0x11fc32f46b98dae 0x1864272869288ff)) (q (w 0x294622684b4939b 0x2e5a52ac6c90ce1 0xba46194a6b924a 0x4f609e80bc94fb) (w 0x183256dc33f1129 0x18944974b0b80fe 0xfa42a142938526 0xa941ee4b5387ca))) (q (q (w 0x20aa5d7c33b16e3 0xe625c0c1151702 0x1de617a83998ef2 0x1b9a5fcc3370e15) (w 0x219a314c3fb0c52 0x216e610885b098e 0x1612610c61f0c01 0x1b943718529088a)) (q (w 0x189416286928b0b 0xbec43a4c3389c2 0x2c5443c42fb95ca 0x4244374ae595ca) (w 0x323258ac533191e 0xd6c3724c8d801a 0x1af40814c9d8d92 0x33e63338cf899e7)))) (q (q (q (w 0x163a480cb431201 0x20425a1c7d10a6e 0x16c2680c2bf058a 0x2d0c5f04d0587fa) (w 0x214a5a1cb4b1436 0x1a4a684c86b067e 0x181441c4d138c4e 0x1fa440a8b869073)) (q (w 0x131c3cc87e8902b 0x345638188028f33 0xf643ca83950e25 0x2d0e0b48b429a33) (w 0x346e4b8815f1139 0x233445a833f11e9 0x347630b86e691eb 0x25fe4bf8115124d))) (q (q (w 0x16425bdca8716f5 0x20f464c8a9708fa 0x12961c584a49a3f 0x1a4a690c1691239) (w 0xc041cc4d238c36 0x46639581189a4b 0x1cae33483b51861 0x1702693c0f7028d)) (q (w 0x32ca694c3e507ce 0x2f2695c2c50c4e 0xb5c4fe4d2d80d6 0x34c63f4892e9a5f) (w 0x34ce0ef81e51091 0x163a30ac4c30c29 0x1b92129c59104a6 0x1b6a69ac35b0d82)))))) (q (q (q (q (q (w 0x34de380833f0ac2 0x34e6294852f0289 0x234269dc4030be5 0x30b43cf86610882) (w 0x34fe026870e9a7b 0x25f256dcadb1159 0x1b8a6a0c923067e 0x2f626a1c3630c3e)) (q (w 0x1f8a5ecc3b50766 0x35160068009001e 0x1a9a6a3c1df1139 0x2e426a4c2d709e6) (w 0xa2a5c8c70103be 0x5cc4114d4b80e2 0x353e15f886a9a9b 0x1aac35680e71465))) (q (q (w 0x5ac0b6870e9aa3 0x355650586289aa7 0x1e2a1a6c76d0699 0x72c44c44ef89de) (w 0x355e2ac8d048edb 0x164a6acc66b1711 0x225a6adc16708b6 0x310a6aec943140a)) (q (w 0x313c4a44d5f875e 0x311a6b0c941128a 0x21226b1c3af0756 0x2a8a6b2c1cb03a6) (w 0x2e3c4254aa38992 0x72c5b44b8f9aca 0x24060e589009acb 0x359e44381e312b1)))) (q (q (q (w 0x35a60ea81cf10f1 0x35ae0ea81e310dd 0x23b26b6c3b317d5 0x35be007800d0012) (w 0x35c60e781cb10d9 0x35c443781d91119 0x21f42b8897c9ae3 0x21dc2b889489ae7)) (q (w 0x35cc26389ce9aeb 0x21ba6b9c5c70b92 0x211a6bbc1d303c2 0x35de6bb884b039e) (w 0x7be0f782bb07c5 0x2a42599c46b1665 0x8446af4d799022 0x35ee3308c009abf))) (q (q (w 0x35f63db8a6f13a1 0x1a26bfc4c713f5 0xeb40f74d81890e 0x1ca4244869083df) (w 0x141c2aa4d8387de 0x33c43944d85883a 0x28240dd8ba50c22 0x18c420e8c070a0e)) (q (w 0x18c620e85548377 0x7f6006800903f9 0x19c2504c71d15a9 0x149435549139226) (w 0xda256ac6bd0e9e 0x181c5044369875e 0x361e22583fa99e3 0x36265b489d11141))))) (q (q (q (q (w 0x158e44385631309 0x362e42484d51151 0x1926c6cca31291 0xa2424b4065890e) (w 0x125e0528c108513 0x2c52608c1f51989 0xe9c5ec4b15862a 0x16f62de8cdc97b3)) (q (w 0x3592662c5af1229 0x16ec6ad4cdd8b6a 0x356e1618d5e8b77 0x18525c5c5b31715) (w 0x178c30946158df2 0x310e1088c428c27 0x29c2665c1f71995 0x16bc48045bf8b7e))) (q (q (w 0x16d62da8c7e8b5f 0x33da3cdc6fd0f35 0x7e416a49018e02 0x29c637c8b8a85ab) (w 0x128a2d9c5b30c29 0x1bf43cc44a38b72 0x1e6637d8bd68c2b 0x16f2129c5b904a5)) (q (w 0x1ea42de45b98992 0x2f5e0e28b689717 0x24ea63fcb5312c1 0xe1c4a4493b8ac2) (w 0x33de1fe8bf2870f 0xa3e326828f096d 0x2f4c6c2823d0375 0x31e41fd41bb980e)))) (q (q (q (w 0x30362ac8c0c98f3 0xda462388110d59 0x26c42b089849abf 0x361649d89489acb) (w 0x57c3f48a530945 0x32bc46788c094a7 0x36460e98b109b1f 0x22e26c9c4c70b79)) (q (w 0x215a6cacd691ad6 0x78c43b41e183c2 0x104453f4d97926a 0x167427581e894ff) (w 0xfc604583f083d3 0x50a0f0c1e110f1 0x2e5a6ccc0f303d6 0x1db445c4d9b807a))) (q (q (w 0x7541e488c88edb 0x367e01d800c9b3b 0x96a673c25f19cd 0x1aba12dc0fd17c2) (w 0x7ac0d14da18a06 0x36961e3801e9b47 0x1db40ef81d51119 0x25340ea88bc8edb)) (q (w 0x25540ea88c49b4f 0x51c02181429b53 0x29740ea87c68087 0x36b601e80bc9b57) (w 0x34fe10280171a7d 0xd1c1a4826d0362 0x2e444808905150e 0x36be1c88a1b17c2))))))) (q (q (q (q (q (q (w 0x134428c82f318c9 0xf645a58d1f13fa 0x2e440af8c99198a 0x1f4438e877d0722) (w 0x169c45642f39436 0x2d2c606858e98cb 0x246a606ca1b0fa2 0x3f4606491b878e)) (q (w 0x14843f34c0d97c2 0x1a9a3f3c51507ee 0x1fba0fcc1f903f6 0x13cc43f47ef80ce) (w 0x24d43a188b890ff 0x1f9e3f38b049b63 0xfea582c34916e1 0x9f46214b71944e))) (q (q (w 0x2bd26bdcd7b15ea 0x2a326d9c20303fe 0x2d9c25983f50912 0xfe426c8b708913) (w 0x1e0e33287829b6b 0x2532687c6ef1a1d 0xd442594db7982a 0x36ee1e5801e9b73)) (q (w 0x36f607180e50d61 0x78e0f281e3108d 0x28e26dfc1d517d5 0x215a6e0cb71121e) (w 0x776699889903ba 0x32da277c4f709dd 0x2acc59d4125824a 0x1b0c6d04ab388d6)))) (q (q (q (w 0x368603084b89a67 0x2f4a213c43b084d 0x107420685cd0406 0x1ebe58a87ae881b) (w 0x2af414880250445 0x186434986010896 0x55c0ad8702804b 0x56e091845282af)) (q (w 0x1ab2229c5d71369 0x29863728b3f14c2 0x153265cc6171971 0x2b9448f4dc3886e) (w 0x3716243847295cb 0x371e01680290aa9 0x21260e881c91091 0x230445e883f118d))) (q (q (w 0xd40b4858e9b93 0x37364e887cb1b97 0x30326e7c0fd09d6 0x7544ab4dd182d2) (w 0x37560ea89509ba7 0x375e42f81e512a1 0x231a6eacdd51181 0x71445c4dd99ba6)) (q (w 0x21b20e2c89910f2 0x2eec4a84ddb839a 0x330408289ca9777 0x13ac41f49cb806a) (w 0x37763e584a29983 0x29ca555c2b91555 0x1d9601a84c90eca 0x372a552c48d1549))))) (q (q (q (q (w 0x7a6efc169105e 0x12345134de1877a 0x121c3e28aa4944f 0x31263128c489bc7) (w 0x208a6f2cdcb1b91 0x37c1954de7810e 0x2ae05580689bd3 0x8e24684950045)) (q (w 0x153437085f50d55 0x376e0e48dda9bd7 0xf24493833f1411 0xa7c3028a631baa) (w 0x26542ac842f0d1a 0x231a6f6c03512a2 0x131c4c84c17982e 0x23226f8c9711bdf))) (q (q (w 0x24544534df3839e 0x20f454b8035107e 0x14c0124df5806a 0x37de30c84170c02) (w 0x37e64b88dcd1179 0x227443e834b1809 0x301601a894d12fa 0x231c2a880fd1b11)) (q (w 0x32bc6fa84a309d6 0x286c543883d152e 0x33644ac4d89806a 0x373c11d4a9f953e) (w 0x106450f4cd9921e 0x36ee01a8dba943f 0x373e4a881df1141 0x37ee4b88cc51139)))) (q (q (q (w 0x2a9c45e8da71819 0x3622606c035195e 0x30346c4caa70eda 0x34cc16689fc981b) (w 0x217c5558a790b5a 0x77c1c888cf0eca 0x25c44a888a11182 0x36ec01a8aa7181a)) (q (w 0x369c17989788ecb 0x257c471894d113a 0x362401a8aa712e6 0x25c464d89909557) (w 0x2a9c3b2876d1556 0x2e5a3b2c0351b76 0x37c3584aab9bee 0x3694606c551157e))) (q (q (w 0x2aac2ed8de509d6 0x20f454b8c99097a 0x1d946dd8aa706da 0x4846064c9b806a) (w 0x37946c4c4eb0aa2 0x2e5c2728aab0bb6 0x1d94553836d1b2a 0x326c5e68dbb0666)) (q (w 0x1ae264dc035154e 0xf641c7838d11e2 0x52c090892691e3 0xf44788335067e) (w 0x217c413898d03d6 0x12fc26487931556 0x20b46118569097a 0x1c745a58c990f0e)))))) (q (q (q (q (q (w 0x262c4b186970dea 0x2e5c215899511d6 0x25446ea88f1806a 0x36ec5538c9b12e2) (w 0x176c6064aab8eca 0x13ac2a88c790242 0x2a5c5238d731bca 0xd41b6883d1436)) (q (w 0xd46e58c169847 0x16a42d58c22982f 0x13ac5e68c169847 0x16a42d58aa718f2) (w 0x36246ca4bcd806a 0xdb441e8a971bca 0x369c5e685db006a 0x1d946dd8aa71846))) (q (q (w 0x131c65047659556 0x25c44ca89911baa 0xd46dd8aab0eca 0xd453681ae8ecb) (w 0x2aae15c89cc94db 0x2f36079811b0289 0x36bc5f080cf13f9 0x2f024fec0350722)) (q (w 0x2df41e583fb0792 0x2e642ec8c970926 0x346c0788c049783 0x3f46e640f1806a) (w 0x31e420b84eb0aaa 0xd2c12d4027804e 0x23341c888f507b2 0x3f46d88743111a)))) (q (q (q (w 0x1e1c2c784eb0aa2 0x14cc41e86f5152e 0x96e01a8caf06da 0x124c5be802707f5) (w 0x16b2013cb990bb2 0x2e642ec849316fa 0x1fa45b888a88deb 0x2a5c52380f1122a)) (q (w 0x16b4246883d1436 0x2a9c17384eb0a46 0xfd406b40f1806a 0x37043f4899081af) (w 0x22043c2811d148e 0xe4419f89f107b2 0x26544a888a1124e 0x2a9c1e480f112e2))) (q (q (w 0xb9c29185ad091a 0xd43b286f501ae 0x230446789fc81e3 0x23ac4ca89511142) (w 0x3c412d89631316 0x129435440f1954e 0xd43308c270172 0x206c16580c484b7)) (q (w 0xf2c165c14b033a 0x47401e83c9148a 0x96c6b9885b03ce 0x326450d84bd148e) (w 0x79e01a85ab154e 0x256443c811d1b81 0x25344ae84c70ae2 0x2d2c64c81e7097a))))) (q (q (q (q (w 0xd45e085a9154e 0x79e0788765172e 0x1f8407e8227124d 0xb342aa821500a6) (w 0x1ab420b81510fd2 0x1bac4b88b971322 0x2e642ec80270cc2 0x28e466c88b8804f)) (q (w 0xd46e8405384b6 0x22f426388c8844f 0x12f4029822704b7 0x37ba029c0351932) (w 0x129601a8c9911e2 0x25421a3c3470e15 0x2e5c0298971094a 0x79c01385ab154e))) (q (q (w 0x16b2013c76501e2 0x35c1738a270a46 0x1a0a078c6611732 0x181c2b48b870fda) (w 0x22942d984c7161a 0x22b4451889b1152 0x20343e889151bf6 0xd438e8a1b0fae)) (q (w 0x148c2d6847b1b9e 0x1bd406b82e709d6 0x9c553863301e2 0x78c0f040f18eca) (w 0x904162814d03c3 0x67c1da8c47047e 0x309c05c86a90766 0x70c330838107f6)))) (q (q (q (w 0x10920cfc5a90b56 0x8f41948811007a 0x1ab41998d9513ca 0x105c30186690dd6) (w 0x70c5cc85d91782 0x371c0448daa83c7 0x1acc37881a10176 0xa7c1eb86d7003e)) (q (w 0x20b45c386830ca6 0x96c38e8607101a 0x369c0ea88cd1192 0x36545e68da90666) (w 0x19720d0c0350386 0x1a0c2b38277089e 0x20343e88569170e 0x286c2638b0d0c0e))) (q (q (w 0x22e44ae89590e3a 0x68401a89531296 0xccc6ca8da9007a 0x2a9c3198dbb1b4e) (w 0x67c5cb81e30856 0x6863b2802701e2 0xf2451682cb0289 0x375408e803d0796)) (q (w 0x2e5c0d08bbb1bae 0x70c3b280f1033e 0x4741b24027804e 0x17d42cd85550612) (w 0xf245198a911a66 0x1af459f86e10e9e 0x28cc35640f182b6 0x56c07885db0792)))))))) (q (q (q (q (q (q (q (w 0x822078c74f0d7a 0x4ac1e380230156 0x8e24a81f306ca 0x22344638a531191) (w 0x233c2da40ab9b9a 0x216c05588c114b6 0x4ec09c8df9018a 0x2a442fa855501fa)) (q (w 0x28d401183551466 0x125418483b70502 0x148c2d6859b091a 0x185c6f584eb0a1e) (w 0x1b843a78dc5167e 0x9c078818f0d7a 0x3694519402386da 0x176c17386ad0a1e))) (q (q (w 0x35c35e874f0046 0x1db401a836d004e 0x8e013836d01e2 0x8ec356850f0655) (w 0x2e5c30e890f0bb6 0x1b843a7836d0046 0x2b8a011c0270d7a 0xa1c1db40ab8d7a)) (q (w 0x35c2cd80370612 0x148c3a786bd06da 0x1bf4380895881e3 0xd442d8c990257) (w 0x5cc0d1806b03c2 0xd9410183b30616 0x4a409381b90706 0x14a094c50f0f86)))) (q (q (q (w 0x344449340538256 0x1f843c383c707b2 0x131c3f4801f0b6a 0x25c44a889911182) (w 0x3f419a812b00a6 0x1cac6234053806a 0x36541ad83550706 0x10ec487812900a6)) (q (w 0x3c42d58b970c46 0x1d3c01180ab0476 0x9c35e86e1167e 0x9e01a8de08047) (w 0x309c1fd40238046 0xde2029c6610d52 0x351c4a640ab995e 0x1b546a7881081e3))) (q (q (w 0x1aac35886b30d8a 0x1a34302861b0bea 0x14a42ac842f16e2 0x132427585571386) (w 0x20b42e280f11bea 0x286c38e8b4b148e 0x16b42498aa70ab2 0x14a406b8587023a)) (q (w 0x2d2c3b680350046 0xd40118aa70ab2 0x35c37a8a268253 0x22841c88dec8273) (w 0x124c09c812912a2 0x14a44e18aa70b5a 0x36545a541298046 0x16ac2ac89e71b76))))) (q (q (q (q (w 0x4ee0118035154e 0x77c45441298252 0x3c4586895902b7 0x25620c7c0351696) (w 0x15640c7419f943a 0x4ec0118129153e 0x4ee17d83dc8253 0x4a601a8de10251)) (q (w 0xc141db8281085d 0xdb45c485db1522 0x124c24686bd0b36 0x8c09485290b5a) (w 0x3c42638d66831f 0xd409585c70b8a 0x2ac5ef858e8343 0x1f243f0871b195e))) (q (q (w 0x7c1e580350fae 0x15640c781b98342 0x14a42cd838b0afa 0xd401181290d7a) (w 0x10ba0c7c0351bc2 0x298c14f85ad091a 0xe2c2ac88a103b2 0x220435e85290b36)) (q (w 0x254401181290afa 0x369449341e1806a 0x1f843c38b23067a 0x254452d85c703cf) (w 0x14a42cd838b0ab2 0x220445081d90d7a 0x8c094818f0afa 0x2c344c841f3806a)))) (q (q (q (w 0x63c4b881f30586 0x2e5c09480230ab2 0x63e01181290af2 0x22640af882f1229) (w 0x18c0e081c314c6 0xa341648263010e 0x13ac2928ddf01de 0x311c12683050d5e)) (q (w 0x191c3268287053e 0xdb451c879f0c4a 0xd41c586bd0ab2 0x15f435e85590372) (w 0x37840dcc0350716 0x79c0d041c1806a 0xe2c2ac895103c2 0x121c0e0857d1102))) (q (q (w 0x166c2d6848d0926 0x4a40c786bd0a52 0x6520d0c0350046 0x31ac076840702ae) (w 0x200c402879d0e8e 0x2e1c30a8277136e 0x1cdc54a8ac90c0a 0x1f843eb87db178e)) (q (w 0x131c3f4822906be 0xda41d589911ade 0x26340ec81a10586 0x23ac4b888811142) (w 0xe2c0e089631316 0x11ec2468493090e 0x14a437a85ad0b36 0x8c094857d0d7a)))))) (q (q (q (q (q (w 0x2e5c01a818f0c66 0x8e01181290af2 0x376c43781d71119 0x15646674129838a) (w 0x250c6c68b4b107e 0x6c20abc0351272 0x2ee20c7c0351bba 0x15a43d841a189d6)) (q (w 0x71610e8c208383 0xb9a0f0cd971945 0x22da0f3c5230a52 0x24d40ef8a0502ae) (w 0x250c52c8a1b0fa2 0x7020abc0351272 0x7542e485c7097e 0x16ac4f387a3116e))) (q (q (w 0x128c06a8157112e 0x13ac3eb87d10b66 0x20fc38e8a1b03c2 0x250c49f85331292) (w 0xd452c89351272 0x15645d8894482af 0x1f243eb85c70fd2 0xd41e588b7140a)) (q (w 0x176c66086aa8383 0xcf467041e19286 0x166c43b87e10716 0x1564294857d0b8e) (w 0x7ce01a889703be 0x225c0ef81c1003d 0x1af452c8935127a 0x32d402041c1806a)))) (q (q (q (w 0x7840e085ab172e 0x1a5c52c81570d7a 0x8c4a18939127a 0x1e1c68c4041804e) (w 0xa8c15385690ada 0x1fa430a83870fc2 0x11ec09c89450c0e 0x24dc49f893911ae)) (q (w 0x225c0ef89490df2 0xd401186f51282 0x4e40f385ac8273 0xcfc02080d70dea) (w 0x8c4a4891d126a 0x251430288148273 0x13f432981e313ca 0x24e45cc8b5b082e))) (q (q (w 0x2f620abc023172e 0x14c05c83cd0566 0xf646928d6080a7 0xa8c153878713be) (w 0x1fa430a87e10fb2 0x75402989450c0e 0x24fc49c88d7116e 0x247449a833f0df2)) (q (w 0x36ec4a081931292 0x55c2d58b970b52 0x9c01180410272 0x1e1459b879e80a7) (w 0xe2c1db83d90502 0xcd43308c3110ba 0x7cc0ef874f165e 0x24d435e80d7112e))))) (q (q (q (q (w 0x251209cc03514b2 0x188c3298d97102a 0x1b8442e835b0c0a 0x32d459e8c470e9e) (w 0x4e42d58b970e56 0x1cd41c186bd123a 0x57407681948273 0x200c40287030e8e)) (q (w 0x17bc13b89b70432 0x2f1c30286150202 0x271c075822906be 0xe2c6b181d90e6e) (w 0x21dc23d87e10fae 0x15f465a85c50b36 0x225c59785590a52 0x24fc49e88d701ae))) (q (q (w 0x25042e786bd126e 0xb0c4a284c70dfa 0xd646af40eb806a 0x3ac5cb8b3d1122) (w 0x1af41c187350272 0x2474020863300a6 0x242a020c0231272 0xf0c48140538786)) (q (w 0x22340ed884a81d7 0x4e61e1801e81db 0x4e2020c0350082 0x7544664139806a) (w 0x5760ea88b482af 0x231a0cac03506fd 0x311c6bc41c186a6 0x76e01a8da483b3)))) (q (q (q (w 0x212407640418082 0xb9c0f38ab681db 0x85414e41e18082 0x6cc191829f00f2) (w 0x1e1c50c80d907ba 0xd45fe41e3806a 0x6be01a81ae83e7 0x14f20d9c0350365)) (q (w 0xd42e54229806a 0x90601a85c6847b 0x6d20d8c0350361 0xd42c841b5806a) (w 0xca601a858c8597 0x1712195c0350b91 0xd42a04353806a 0xd6601a854286ab))) (q (q (w 0x164a1afc0350a7d 0xd43694369806a 0xe1e01a84a686ff 0x2b021e4c0350951) (w 0xd44ee43d7806a 0x113e01a8b4a8857 0x2da224ac0351621 0xd44f444a5806a)) (q (w 0x12a601a876a894f 0x297a27ec03513ed 0xd450d4525806a 0x14fe01a88308a7b) (w 0x284a2a0c03516e5 0xd45f04543806a 0x7e01a801e8b1b 0x6422c7c03513f5))))))) (q (q (q (q (q (w 0xd46664191806a 0x164e01a86588b23 0x1e6a2d9c0351931 0xd466f45c5806a) (w 0x172601a87988b8f 0x23d22e5c0351941 0xd45a14603806a 0x196601a8d1e8c2b)) (q (w 0x2d4a32ec0351209 0xd45c846a9806a 0x1b5601a88928da7 0x33c237ac0351a5d) (w 0xd45eb471d806a 0x1d1e01a8a088e6f 0x35fa3b2c03518fd 0xd43c7476b806a))) (q (q (w 0x1d0e01a87428f0b 0x36420f4c03503d1 0xd4179478f806a 0xbce5bd853c806b) (w 0xd523ccc70112b5 0x1ebc45a479b8ece 0xc9c519479d991e 0x19943e286908f5f)) (q (w 0x57e0af85c68ccb 0x1e9c5338b1f0c11 0xd622e3c44d1376 0x2c61e460994de) (w 0x12e425b842908f2 0x1f0e22683288f4f 0x1ca23edc07f0365 0x17345e947ed88c2)))) (q (q (q (w 0x11842358cb50bbe 0xa7400f45cd883a 0x173623685cc902b 0xda240dccf7070d) (w 0x1b1c5d8482f9922 0x15ac2b787949063 0x15be1fe83868ad7 0x6c241ec66b18d9)) (q (w 0x21260a98bbd1392 0x1f7a42dc08b0971 0x1f5c195489388da 0x12fc19548f1899a) (w 0x171630285c491eb 0x6c2316c90f0c59 0x3fc388490582a6 0x1ce43eb823c922b))) (q (q (w 0x27a6286804493bb 0x2d7a4f8c6230d25 0x184a142cb89050a 0x3240d74613846e) (w 0x2462064c0ff026a 0x3fe0ea88cb0796 0x158429e8a4706a5 0xef44ad49f78df2)) (q (w 0x270c0a649fb9232 0x3fe07f89fa93fb 0x28160a289c30189 0x6d4504ca190091) (w 0x286e0b489929427 0x34b250ec48f0c99 0x28640d94a278116 0x10fc21c8b3a948b))))) (q (q (q (w 0x294e3db8950887f 0x12ea52fca7b0791 0x38423b4a6395ee 0x303c1b44a6f830e) (w 0x48c52e4a7b8d4e 0x13cc0ca4127824e 0x2ade30481b4953f 0x2bfa2e3c5c70bb9)) (q (w 0x54c5c04ac189ca 0xb5c5c04ac985ae 0x2c46279836895c7 0x2332591c85d0dc9) (w 0x1f2c1b44b3781de 0x2cf668a865e8f97 0xa225a1c48708e9 0xa2625b80bf00b6))) (q (q (w 0x7a5a5c70117d5 0x335c5a58b53855e 0x2da637386e50c4a 0x19b43708cd71695) (w 0x2dee458862316e7 0xfec335885d1695 0x2a9c5b4823f16f6 0x19ac34686df0cea)) (w 0xd4411f8b7b07f6 0x317233acaa716d2 0x19d434986910c46 0x19d60958aa706a2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,174),(17,1094494570648551483),(18,72846304000435343800713398),(19,193),(25,128106460790951),(26,21269940092459379959954090940745121821),(27,14161633480),(31,117660227911766),(32,133605294268622),(33,455612715245090992391564951686),(34,1040449725517127830),(36,3539072),(41,13825957966),(44,6494024117452704669832),(50,15705137307),(77,69823804979453883109982342),(80,7084265876919165763648),(85,94906506713487256108621874),(86,1540278906819895321),(88,132505849700559),(91,1085496717980852429),(92,132506923376816),(100,708186330525489717430808944659),(101,1085464278830661662),(102,1085495067773894856),(107,14631379100),(108,3547447),(109,1058466322915647630),(117,12550848566),(118,711654512695713825),(119,1121528809910419486),(120,927847086824210465),(125,1121528813870399654),(127,16241279009),(128,4169450606598625550368),(129,9003105606939157643476),(140,118477903405421912725274630),(146,8966104026351018393747),(147,7932964730244871307328),(148,864778000343957537),(149,16107700353),(153,986402131404865678),(156,187),(157,792356585258758943291015036960),(158,537328847096122237376208683148),(164,289712427268387664956875931682),(168,127008761258150),(171,1116979577060073505),(172,13651113095330943262770),(173,1080949679992610849),(174,819741997962543137),(175,3357640720776872411165),(183,9187564043225576104141),(190,8966104026352293486731),(197,837756402579759239),(198,8043492070650799120522),(199,32342123337914710390685710),(200,4722884455657577693222),(202,70374851756058),(203,576496490458316832),(205,112443752355270242096021554),(207,8855301932278463569979),(208,972895727079022663),(211,1058460275534569670),(215,1288047087694594070),(216,1288047087694594062),(217,1288047087694561294),(218,1288046537603203086),(219,127008760782983),(220,1526547414449905249496313886094452997114740744853069193275),(221,74962330121229603585056975),(222,128657491845258),(224,8634058098081557733406),(226,1121523314097250473),(236,1121529909959033000),(237,183),(238,105563586428961),(240,8486484177386846404808),(241,71948015114477512044828670906033496086),(243,1035946126091075784),(244,542278793643060783018334748694),(247,869295894763380881),(249,4722911482202137493536),(252,203417369329699),(254,98967590600871),(255,94018043199622),(256,1094502817254269082),(257,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(265,194621209362531),(269,1324114368224616454),(271,136353804386393),(272,1040455772629491847),(273,819750800968704134),(274,1035927981128999046),(275,7932676462479149367327),(276,1540279456911474758),(279,8634116677871190278351),(284,100067437764751),(285,8597218685024632193230),(286,1585337443484827680),(288,193522637144096),(289,35738154827808),(290,1121515067826962569),(291,711652312129151006),(297,7017998479299016757760075512365062),(298,1342130966025822218),(301,1080977170870444062),(304,1058459725644046478),(305,837765199746654346),(306,1053944579064430763),(307,1053937981860438154),(308,1053944578930204810),(314,117660630130774),(322,1121528813870252205),(323,129206173802669),(324,586846450401634976841080094856),(327,71335294263840300300902575),(329,75264229273503114548084790),(333,8634058129426230091926),(341,277328793864097631546246447120),(353,16712081601),(357,190221619118106),(362,2028404386284037923462673126735878),(364,123616834470152191827386402),(366,2312442300355490579888528234397714),(367,1094498968695120058),(369,1058472916629209118),(371,8486475169637500305608),(374,837769598330101906),(375,1089971177462849682),(377,4722776328030002585614),(379,1040445326933483655),(381,1116992773347090489),(391,12684796050),(392,1094504467595583690),(398,136905372541104),(404,190221619183690),(405,193522637078560),(406,13208413748962376736809),(408,1080977723579564174),(409,105563720646689),(418,891425031574052344718489354278),(419,960678044181140015910979174434),(422,2434136759790973803798492227059736),(424,132505379938511),(425,193522637144144),(426,1540279456911376406),(428,1540278906820018198),(431,1540279456911474710),(436,1558295504352788506),(437,3449203),(447,124523824041323385426673696),(448,8707921672962785788108),(449,1121529913650462902),(450,1581110),(451,1504246261309030414),(459,127008291610823),(460,247606446115881701997610811420),(462,134156257861819),(464,136905036882101),(484,1504245711217672206),(491,576478346570022926),(495,13355924648406880313355),(496,851282596369686674),(503,70730683825120790760251596),(504,1058460275534078091),(505,1085485721589465289),(514,53199119357155448965939336),(516,64383048328715367900954771),(517,12027664488512367419398),(518,8523368657784717525126),(519,38689869442725882091987023),(522,936862535436583047),(525,1080977172481056822),(530,65288783476248604570755208),(531,1049465170840576134),(533,316932297167877614730114940942),(534,136905104359640),(535,132505715474608),(543,1058466323519627465),(551,8590655520),(552,128457260727661745998151750),(553,73450766923757856256327884),(558,12175328513094859710474),(559,12175328519691929477130),(571,8634062630277010899082),(575,1639371844329496620),(577,10884029392041627942946),(580,614091105900292572028834799814),(581,62871706699349633019265160),(584,435806883542358030672054009992),(586,1585329197147226129),(587,932341339932188702),(589,114363101438023),(593,1558304301049831450),(594,10551803340134145040406),(595,36574175471417936736157721),(596,576491542320398358),(600,120410953367702),(608,120408737497116),(610,75263159357832243644145800),(613,614088687900872197106937569428),(619,117570471193471488694116358),(628,16616688732437931716369072554770653190),(630,8671005660219488985293),(631,19109680895795185690677187267669344262),(637,12470404365078758055954),(638,576527280542253112),(639,12470512453668838203410),(643,9150666051479267909830),(644,113812742193227),(655,3408000),(658,3440768),(659,932325396946477086),(661,133605831155925),(670,3506304),(671,3473536),(672,4280162592939940921418),(673,576493191252230170),(674,977399330801049742),(689,1080981568514555993),(691,1558295503815794719),(693,15052993573043099418649),(695,1504311682318065678),(697,2434136767347830231678982132613144),(703,132506923507916),(704,117570471175457090184601610),(705,136354006221005),(706,1121530461996646552),(710,576478346570055702),(711,70374650413088),(712,576524531696156754),(713,396352505296322589),(717,1098998170074448028),(727,38688983931454148384645149),(728,12618090910408166268998),(729,8590589984),(730,4722726788434101485590),(731,9187568539678377894089),(732,12322888959833657188366),(733,12765628834200420605963),(734,12322888959833724805134),(735,26599578080272879938953242),(736,23879015370781403396653070),(737,132505379938449),(738,8596691693488277028881),(739,4665516298000509501156593093959750),(740,544971292731113504),(741,8120827936),(742,75264561535594266424369355),(745,503637843795665278203456558679590902759458),(746,194621209395299),(747,1040449725651321031),(749,15705358563),(750,16242229475),(751,16242262243),(760,1121528812326559913),(764,224308023345251),(769,614073271440088705760091176990),(772,1292580927314640918),(773,93696068076206599713513494),(774,10551929453568162258958),(776,8929264583050610270409),(777,297137347494716231541116469282),(778,4722776358268451422239),(788,9187451442788792991913),(790,8855486620552029077654),(792,1040450275608486038),(794,1121523315305160857),(795,94904698711896048877920306),(805,132506922590289),(807,129207784546474),(812,576510785250131994),(814,576493741612023834),(815,1639371844329504812),(818,1085496716772851885),(823,8929206035155875651785),(824,1099010266178748588),(826,972894081637679233),(842,8892393620597372199057),(844,132506990485680),(846,134156593529005),(848,13651113095330339184727),(850,1878064824006098994),(852,188022327369750),(860,931043344366741608341088698420),(861,1675405039931916340),(869,136355885498548),(873,35738087718941),(874,16926990841650492131713038),(889,111829918476942290041921591),(890,4722884429816101527578),(895,292766414593589277),(897,14351864145614343323654),(898,8486466158039661658246),(899,14499438098204019736582),(900,193138594659002634868287946758),(901,14315123789751604543522),(902,792729752825061391),(903,14942159955973048975366),(904,15089733908562725388294),(905,15089887040847405711394),(906,3449143),(907,316946806048744554688024018976),(908,56826044448500371395133588),(909,3547451),(910,4722911480553876947000),(911,86441553801713007995387935),(913,118211594018951),(914,1121523315976560841),(915,1049465171377447046),(916,1040449725382910154),(917,1121529913650028701),(918,3514649),(919,3547417),(920,103367400792108542938767439),(921,576493741612089370),(922,1121529913650503862),(923,10551803339584254976022),(924,3383583),(928,130306356682952),(929,4722776342873476685846),(930,14499591230488700059682),(931,576527279736946744),(932,14794739135668052885538),(933,14499591248083033849922),(934,3187043),(935,136905506881720),(936,11584825526706189361181),(939,1751932143837470730),(940,262473513392650549699564290058),(942,972895730972352647),(943,14315123807345938333762),(944,3383607),(945,5050894460773731803735194545209366),(946,188030850195478),(947,3514711),(949,576522880616620064),(950,105563720744993),(951,3383611),(952,3416379),(953,1085497268072161446),(954,1400676665629884486),(956,247606446115877198397983440924),(957,80273610948675),(959,950361788171845811),(961,9150670557278186627245),(962,38690090848689112069111840),(963,3547457),(964,12064621012759039246370),(965,2028448957264014187361744988487686),(966,3219787),(967,1585329197147217937),(968,3252597),(969,14942313105852063088706),(970,15052993570294320398402),(971,3285353),(972,133053792919666),(973,1932092624492609558),(974,963870386419859479),(975,132506923434160),(977,972895731106177177),(978,2842959),(979,175120599682452714054908006787808451605105716422099078),(980,3481935),(981,3514703),(983,102266997989522),(984,282280555275775397087943393298),(987,12618090910408166268950),(989,3449175),(991,8486466158589753508040),(993,190229135450194),(994,129206173704365),(995,711649014735487006),(996,3383643),(997,1292583126337929242),(999,3948044634570608992298),(1000,3514715),(1002,1035908187906162790),(1005,10551893412126692392977),(1006,1121530461929537689),(1007,1089951383434608754),(1009,1080944184179867760),(1011,599232500292500697545736077446),(1012,193521630437408),(1014,8523382168583667310797),(1015,114363102224523),(1017,819750800968704143),(1018,702641815480746012),(1019,1040449725315334286),(1021,3416427),(1023,38688873214930670927953942),(1029,1116972981198831736),(1031,8966090515553747280019),(1032,98968060395688),(1033,4722762847470307696671),(1034,96768433111182),(1035,3383667),(1036,3416435),(1037,100953275899579284265820174),(1041,1053922586415644778),(1045,10551929453568162258970),(1047,104580053358429218768371735),(1048,1121528813870317781),(1049,8670987648569691422859),(1050,4722762843069643702289),(1051,74962256217134969624412192),(1052,132502963167313),(1053,1058466323049701515),(1054,1121528813870227632),(1055,576519582283087951),(1056,14564286664),(1057,8966104026902922125513),(1058,1085487371528036553),(1060,2596309379305947784580073947013134),(1063,136903694680245),(1064,136905574121681),(1069,936862535235281035),(1070,15839207605),(1080,29922832695026112912244742),(1087,111829881547431942942285874),(1096,136905506619549),(1097,73148092692946082948235378),(1112,1121528814205788361),(1113,12617969311018801094687),(1127,981870484633411611),(1128,129756399468732),(1130,819735405792378934),(1132,837749804301860922),(1134,8634112159971199967296),(1136,96718788228419618752167965),(1138,927840490828922958),(1139,14362820694),(1140,136903694032953),(1142,981864992377716826),(1144,1855553422804754464),(1146,1585337442880823328),(1148,1085496716369977517),(1150,133606502006965),(1152,35738154893343),(1154,10551803340134145040398),(1159,128107534688406),(1160,134156593750204),(1161,1099010266178748593),(1162,1012654900665982928595003195398),(1163,116009685147786),(1165,16644497528),(1170,1085497268072161425),(1181,963872582959571002),(1215,8043744286519219970071),(1220,576496490458251296),(1242,1094495120471548102),(1243,1639370194860736556),(1244,1062978718233125003),(1245,1504246261309063238),(1246,1504264403250921542),(1247,196819561537603),(1248,196819561537571),(1249,1777873),(1250,113813011112078),(1251,3383655),(1252,2629919),(1253,316932297315483092517182980121),(1254,1085494517279621265),(1255,1117024659184681049),(1256,10551947470165694996502),(1257,708176663915671796788658446358),(1258,6420237140058287759494),(1259,1094503917571096746),(1260,1058459725644292241),(1261,579421832554398342737652990090),(1262,1292603467705745440),(1263,3449209),(1264,596758433233301074223644999712),(1265,968387729405624455),(1266,1094503917638443206),(1267,119311441690777),(1268,8523382168583599734931),(1269,13872496542763753201752),(1270,8486484160886587252763),(1271,2892063),(1272,1121528812326690992),(1273,3088695),(1274,118761685926023),(1275,8120885328),(1276,123615100291544634567647238),(1277,16241279040),(1278,7711567773113227837576),(1279,1080950781651853342),(1280,2028448957264014187371642338213922),(1281,3481959),(1282,435803256506617749804300730504),(1283,122407096840658888262115334),(1284,2351232),(1285,1121528264047395029),(1286,8486470663288824971407),(1287,977397681265098894),(1288,118211594518678),(1289,576477796478664718),(1290,116562259992721),(1291,954876934080757899),(1292,3547423),(1293,8929205979070312210459),(1294,1058460825156141226),(1295,968386083560824967),(1296,10551947470165694996494),(1297,10551947473466041819150),(1298,98416425255046),(1299,62871780292669494613074056),(1300,1094477525801844870),(1301,11437526296992653131814),(1302,118211527385238),(1303,72846340956976084891861126),(1304,1288059732078305294),(1305,837771247731761298),(1306,16375980203),(1307,2629947),(1308,132506923630800),(1309,1121523864993988761),(1310,136905506832562),(1311,132506923581642),(1312,1121530463808848073),(1313,1581086),(1314,1950076232918024206),(1315,3514721),(1316,2892097),(1317,105563720523806),(1318,105563317870616),(1319,105563586306076),(1320,936862535235256395),(1321,846816880412436791966988501014),(1322,9187559541273404022956),(1323,2580767),(1324,105565599572026),(1325,119859653386330),(1326,864771402066083904),(1327,1544778107864006670),(1328,616567893005251421378190950552),(1329,8634058125027579117706),(1330,1639371844329545772),(1331,16309305557),(1332,119311240364231),(1333,1085497268071800977),(1334,16926990787607296603275286),(1335,70730241049204429214081162),(1336,1585333594590093344),(1337,10551893412126692425745),(1338,11437373169657520111647),(1339,2547999),(1340,132504909906065),(1341,34760233285631686878838810),(1342,1094498968963309715),(1343,986406530122899655),(1344,1117010367546597430),(1345,12215115830),(1346,75263602133733207933354120),(1347,3514655),(1348,1121530462063755417),(1349,1044962120431968431),(1350,9150670557827942711496),(1351,1094503917571219669),(1352,136905506963634),(1353,1094504467595583658),(1354,3383631),(1355,3416411),(1356,2842967),(1357,968388282987126926),(1358,136905507012824),(1359,576523980329639962),(1360,2744607),(1361,2914900833214291722257),(1362,16174915760),(1363,16644571265),(1364,62871780463815627174445190),(1365,1085494517279613073),(1366,8929061886975671803965),(1367,13208413754460270542886),(1368,1035947225669755014),(1369,8670956116774760267930),(1370,8633787858466026315806),(1371,26297162157915291007500302),(1372,12618090908207934595091),(1373,118211795427475),(1374,132505111175335),(1375,8966135548799832473746),(1376,132505849700497),(1377,34760565385583354819829839),(1378,132505715417264),(1379,8855414550312466382990),(1380,284752505349182113926925770781),(1381,932356186829086859),(1382,8892371093803075444872),(1383,1040445877024596103),(1384,7084382987553988771984),(1385,65289669010057027776749704),(1386,9187573047676252913815),(1387,981904030141407378),(1388,113812742193233),(1389,9150404801458388541468),(1390,9187577559523492823249),(1391,28723126303),(1392,2028404384168011861222355525255174),(1393,284752505349182113926925770778),(1394,9150449851754151936057),(1395,1044962122311000233),(1396,132502963200081),(1397,1058466322848465038),(1398,8892393606303452627088),(1399,129207784038539),(1400,96718788480624496352821280),(1401,113643749955255696299327544),(1402,132506923581610),(1403,70730204160228680669446282),(1404,7084261359569871495198),(1405,1121528814205796553),(1406,13651108582383788974135),(1407,1794248),(1408,936862535235526815),(1409,1040450825364299978),(1410,96718788480624495413166097),(1411,3481963),(1412,11585073225236054728730),(1413,86441406191729420733243409),(1414,7584022607),(1415,132506722107441),(1416,12765664862997775466522),(1417,1058466323049865370),(1418,711652309847171095),(1419,1040445877025054862),(1420,972895730905194646),(1421,14161641672),(1422,1094495120404332698),(1423,3449191),(1424,1040449725315760270),(1425,1121530463473303733),(1426,968390482010407111),(1427,1094498968963571890),(1428,11437499272096421175334),(1429,118211594215559),(1430,14564294856),(1431,9187577558973267247304),(1432,4219253764885110406635521900691482),(1433,71032730817082911062605962),(1434,1094495120471548054),(1435,1085462078800461854),(1436,133605831172309),(1437,1058466322915647686),(1438,2271899769509577041454780643360774),(1439,136905573990569),(1440,986406529988247702),(1441,119860593516682),(1442,120410617782426),(1443,10551929440923711389721),(1444,1049465169229701254),(1445,864790096045736065),(1446,12322934004626561294410),(1447,62871226962395530910769183),(1448,2028466290842674116885172300431366),(1449,16174686381),(1450,1099011915513651410),(1451,601707171482019217629267410998),(1452,7505387856700126030729720984199195),(1453,1094503917571219657),(1454,1085497266528559277),(1455,1121528813870252208),(1456,113813010128967),(1457,2028466291749516060052333485178886),(1458,284758853980834210783664201807),(1459,8634058125577939419334),(1461,64987548258139110620332170),(1462,1094498968963571893),(1463,114363102093451),(1464,9150670554528199868616),(1465,616566986089552803119559409793),(1466,136905641001160),(1467,62871780391747587306209334),(1468,129207784562893),(1469,616566985314676953786736771201),(1470,133605831139541),(1471,5906112537),(1472,26296202859679909463449626),(1473,1040448076048335047),(1474,1040451924674601159),(1475,1657386792527921231),(1476,1121528814205984976),(1477,15680196381248863199246),(1478,73450582456316567458594962),(1479,86871888756769),(1481,7600896314770914394139),(1482,13208413754460270772294),(1483,1638557),(1485,11437373169657520209951),(1486,968388282986668167),(1487,1121523315976634537),(1488,1914091969341636678),(1489,8855274911783164182555),(1490,1040450275608510671),(1491,13208386729564038815782),(1492,8560329705974331457736),(1493,8523413684433464967302),(1494,1324114368224616471),(1495,96718788228417418722279441),(1496,1121530463808970968),(1497,136905506963666),(1498,1058466322848104590),(1499,136904835915995),(1503,534855084593230290777869066390),(1505,1040450824424702118),(1506,14228742344),(1507,136905507012792),(1508,9187573055923462799573),(1509,8966158070098450620623),(1510,65289927079803932852248712),(1511,1089970077414260850),(1512,56220437682920203387068467),(1513,1040455773166624934),(1514,1053937981860438159),(1516,103915124400186),(1517,12507189738243388162054),(1518,98967724851368),(1521,134156593365165),(1522,1085494518957547718),(1523,810742502202261534),(1524,69521130766643865874161798),(1525,864790096045736000),(1526,69521130771167260804972683),(1527,579425459663930110651060027592),(1528,7084337941660231131200),(1529,118761685827607),(1530,864776894657339417),(1531,1666466560019808338),(1532,960671696029278924051612762146),(1533,8892389113699881304268),(1535,2271889873848535090615370251567138),(1536,8707921672960638042284),(1537,8523413693231168536710),(1539,1044962122311327951),(1540,2068998919981883390543564107759622),(1541,1094503917571063974),(1542,73450582442805770187129014),(1544,1819518574713471015),(1545,1040450275608019079),(1546,8486466149785069477952),(1548,13355924648408021327914),(1549,1094503917638443174),(1550,119861130453138),(1551,129207784300717),(1554,1085496717980942542),(1555,1085496717242679497),(1556,901329760518984575619112189995),(1557,132505110683753),(1558,132506923630768),(1559,73450730012249808406995078),(1560,136905507045564),(1561,1121528812259319953),(1562,1044962121573015718),(1563,8486321992267675230262),(1564,8966104026349072146571),(1565,2028466291749516073564784185065478),(1567,132507057725640),(1568,1121523315976626377),(1569,1117025764669620397),(1570,6457072074813548388382),(1571,124806650757288),(1572,1121528812863414441),(1573,8929206035155875692742),(1574,1040450275608436886),(1575,113643749955257346237980728),(1576,972895730301067417),(1577,1085494518957662409),(1578,136903896277207),(1579,1099011914909573335),(1580,132506990485703),(1581,1085495067505336465),(1583,129207784661197),(1584,1085497268139139241),(1585,1094495120471548039),(1586,136354139668508),(1587,65289410570967669760229521),(1588,1085496717980950733),(1590,1121528814205984944),(1591,132505111339181),(1592,1896078671618916402),(1593,8634121186418619629703),(1594,1085494518957695191),(1595,16711852216),(1597,114912791167120),(1598,8892371093253520957623),(1600,132506923507913),(1601,136903225057464),(1602,15200693613226860347424),(1603,1121523315976298665),(1604,11437499272096421175318),(1605,1053941280395296874),(1606,98967590625448),(1608,118761684885527),(1609,1085480223561449648),(1610,14698479773),(1614,136903694655641),(1615,75264524642109965081100456),(1618,9187559539076260004040),(1619,6641602578040793202721),(1620,1121523315238314134),(1621,136901546647641),(1622,136905572950073),(1623,711654509138894875),(1624,1035926881885814886),(1625,1085495067438088337),(1626,136903762043084),(1627,1094495120403939478),(1628,75264524642109967430238414),(1629,136903761952921),(1630,1094502817254269129),(1631,1094495120404390089),(1633,136904768684245),(1634,1558295504352665629),(1635,9187564043226314375342),(1636,136904768413877),(1637,30225285546889652440727562),(1640,9187311814154826997899),(1641,1121528814138753193),(1642,75263602025646816876478609),(1643,134703060787329),(1645,9187406391946964574286),(1646,1288061931101593622),(1649,3383424),(1650,2629760),(1651,1058470171944280203),(1652,8670956117324985655441),(1653,114363102445583),(1654,252569993078367505851036745734),(1655,1914089222441812010),(1657,9187573047676253159636),(1658,1121530463808970936),(1660,129206509478058),(1661,1085496716705767594),(1662,1085496717511073962),(1663,936862535503978671),(1664,1085466478256726161),(1665,792729752825872427),(1666,12618469225971206258775),(1667,1085496718316142761),(1668,9150404794861318774800),(1669,529893348768813499840763961478),(1670,18777373889420711876228171802628988962),(1671,132505849536688),(1673,1085481872895901865),(1675,35738154893344),(1678,1121528813870317752),(1680,6863008500583537827867),(1681,1085494517749383337),(1683,65288783476248604570755222),(1684,2914887322415409610766),(1685,1085481323140030609),(1686,62870046285209169762017416),(1688,12987588791862953426976),(1690,1121529912375025817),(1691,13872496536164938293303),(1692,959354691829022856),(1693,13208332681419566997542),(1694,132506923270320),(1695,16616688715104353277841031299877453839),(1696,9150512902143969075257),(1697,1121530463137374361),(1698,1080962878159519856),(1700,111829881506892948957519927),(1701,71333560125763489681875089),(1702,70728027219221609805037674),(1704,9003105606937009922230),(1705,122407096840672632358789126),(1706,75264487744112721952964777),(1707,12618550336945597931607),(1708,1121528813870252237),(1709,133057081778349),(1710,856725236208822013031818412063),(1712,7626800101776549144912080545464376),(1714,1117024663345430617),(1716,105563317084191),(1717,86871619674145),(1718,7084400999203316408384),(1720,86871888822305),(1722,1116994972370542650),(1723,86871620321313),(1725,74962330125735402235445422),(1726,284753715345052498618726211606),(1728,7563930766829495091339),(1729,596757829619378413292138127536),(1730,1117010367815032890),(1731,70125667485965818562920584),(1733,1080949682140225564),(1735,981871590654828571),(1737,12322934004626561294350),(1738,105563720712225),(1740,55616380669045303061651592),(1741,86321931624585),(1742,1080964523399585825),(1743,6641602569793717756041),(1744,936862535571259531),(1745,56825306493165181198278796),(1747,927847086958428193),(1748,1035933478015516705),(1749,7084261373319203307553),(1750,62871558931738411075223692),(1753,1085496712611577990),(1754,9150670554527864299720),(1755,8486466157489234174016),(1756,1085484072322023622),(1757,159),(1758,133605830647955),(1759,7084360466806669058079),(1761,972895731106586825),(1763,118761685377159),(1764,70730204155700337332338718),(1765,1558295504352665631),(1766,3357676749022323531798),(1769,1053947873034772511),(1770,981890282486972449),(1772,1053947876525031457),(1777,132506923409581),(1779,70728027169676516144496746),(1780,102266997989527),(1784,1080983771161509969),(1785,1080950779503976473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153463784ab050d 0x217429186f11696 0x1b1c3728b3f0cc2 0xf32255c12b154e) (w 0xcc1b2829d0f46 0x15442a6832f095e 0xe9463786e10a46 0xc245a5827d0502)) (q (w 0x2a9c3638b3f0dca 0x322213ec6750256 0x256c48f85d10eea 0xa06380895512ae) (w 0x334464e80a70f4d 0x1a141e28aff1696 0x29643788be30786 0x1b843028b3f0502))) (q (q (w 0xcbc07e86e5066a 0x15442a689f507fa 0x176c5be827d0a46 0x1b1c41886e50956) (w 0xfdc1fc812b154e 0x121c67f427d8cea 0xb22140c36d079a 0xa0437883c718de)) (q (w 0x1a4434686dd0c4a 0x4ac2ba8cb506a2 0x1a74164428184fa 0xa0436e86250796) (w 0xd4433586910d1a 0x9f40958575196a 0x1bc41d28b4a8503 0xa0452c432f8742)))) (q (q (q (w 0x1a3436e8625065e 0x4ac65a83510cd6 0x9f6553827d0aea 0xa063458cc306a1) (w 0x1fbc13483c304cd 0xa04095426784f6 0x28d2133caa704ce 0x2745f4427b8d8e)) (q (w 0x9961328269000a 0xa063478625065d 0x9f413d826515ba 0x99c1a888310d8e) (w 0x2552132caa70256 0x11e43df427b8e02 0x1a4c3f7866b0c46 0x32321b2cb5f0d22))) (q (q (w 0x4aa255c6e50612 0x9f4133826506ca 0xd6c6464265954e 0x2cfc255426786c6) (w 0x28d4255c6f106cb 0xfec5c484ec895f 0x12ba33ac8b106a2 0x9f455386750d8e)) (q (w 0x996132812b0cc2 0x255a257c68b0dc1 0x2b8c48f46758e02 0x2cda342c70112b6) (w 0xccc65786850196 0xcd400f83cb078e 0x1b345cb8c7714ce 0x176c52d827d04ea))))) (q (q (q (q (w 0x20c4363828114b2 0x13641fd86c7095e 0x1b1c56e8aa709ba 0x2a9c26e84d907f6) (w 0x1c11288148197 0xcbc34583270f5e 0x334c37086af095a 0x1774326852318ee)) (q (w 0x20c40658af50cc2 0x137426c83fb0d8e 0x2fba065c265154e 0x2d7c349866b0c46) (w 0x2d2a112c79f0d22 0x1bc2140cc6f0612 0xc9e11286870dbe 0xa041938b730d19))) (q (q (w 0x2a9c06585f104fa 0xcbe380891e8503 0x6f2257c6870dcd 0x1efc2ee8bed15ea) (w 0x1d3c25788b11712 0x9f406582250502 0x2512065c265154e 0x32c09541bd85ae)) (q (w 0x22c4311842c8197 0xa06095826595fe 0x12be66b835b0dd1 0x32e55382810195) (w 0x283c5628295003d 0x32c21c83f70256 0x1a76052801e8503 0x2a9c3df8c3f1711)))) (q (q (q (w 0x270c13e80cb0502 0x32c420812b0196 0x138409540cb8502 0x994553427d8196) (w 0x1a1c37042818256 0x89415f8b4b19ae 0x32c619827d0502 0x2bd236fcaa70256)) (q (w 0x121c2ee847904c6 0xe843df874f17da 0x2ec436f88b110ba 0xafc15c8b4b19ae) (w 0x30cc13e8281044a 0xa0655380cb0256 0xafc5a58cd71645 0x4ac619827d0d22))) (q (q (w 0xf321d0caa70196 0x2545ea818d0712 0xa242a880970116 0x148c343834f0606) (w 0x1b843728c9d048a 0x1bac5a58b6707f6 0x19b433586610dde 0x2dec1328b970742)) (q (w 0x4ac619827d0502 0x7a04acaa70196 0x254217818d8572 0x25609580cb04fa) (w 0x32e04a87011299 0x1cc432984510f79 0x9162e8840316ca 0xbc40cd83730945)))))) (q (q (q (q (q (w 0x201415787911696 0x3064127865f003e 0x1fac3e887fb1032 0x2a9c36685ed0fe2) (w 0x1744065812b0ce6 0x354c27c836884fb 0x197c40188070e06 0x30640fb8251049e)) (q (w 0x1fc43f587d10ff6 0xb6c53d428188aa 0x93c59e428989f2 0x1f4425142f184a2) (w 0xa241788c191002 0x13c43e7437388aa 0x5ac38182f10ebe 0xa044e0837302da))) (q (q (w 0x9f41f283ff080e 0x32c09586730bca 0x1c044a9427d8ba2 0x5b60b684a28503) (w 0xca20b5c16b0511 0x5ac388879509e2 0x17b401083ff02da 0x1f444df89c10bde)) (q (w 0x18e43fe8801163e 0x1a34302862504fa 0x32d423d866b0d22 0x15642e8824504ea) (w 0x11541408aa70256 0x8c081416b8196 0x5ac3cc86bd0a56 0x8e553809514b6)))) (q (q (q (w 0x39c3d784450dc5 0x1af454886ab15fe 0x1a140a98a4e8207 0xae41e583331496) (w 0x332413a85a7003e 0xcd411f8b4b196a 0x1a4c371866d0cd6 0x19d401181030d1a)) (q (w 0x4ac1b685db04f6 0x111457d86eb154e 0x19d42ed802315fe 0x8e13d812b154e) (w 0x1abc00581b915ad 0xc1414682630bba 0xedc326864714b6 0x121c57f8de30de2))) (q (q (w 0x28e43cf86dd0b56 0x8c640857f0cc2 0x4ac553809506da 0x8c09c8a588047) (w 0x1804148801e8047 0x19ac29483fb0872 0x8c30b8b5f1712 0x2d2a011c12b154e)) (q (w 0x270c0114103857e 0x9e4138837a8047 0x5b617d8ae482d7 0xca20dcc2d70649) (w 0x100c27989bb0f4a 0x2a61e580a8848b 0x2ec413ec23b0dc1 0x335c42e86e88503))))) (q (q (q (q (w 0x8c37042898046 0x2d4c34c4373954e 0x1a3462c88d08743 0x4ac3118b1a876f) (w 0x121c5fd4407954e 0x215a222c0950c8e 0x23e425544518e02 0x171a255c6610c9a)) (q (w 0x30b42558bfb0c0a 0x1e62255c8310d8e 0x176c22a86ab048a 0x9ec20184ab0cea) (w 0x170c36388310a46 0x8c04a84bd091a 0x4ac15c8a5b154e 0x1aac5618798848b))) (q (q (w 0x19d42ed83fb0a46 0x9ec30286230dd6 0x1a4c55286910f3e 0x296c553824516be) (w 0x7c228812b0572 0x9166dd8a4b00fe 0x1a4411d866b080d 0x8c04a8b5f0d26)) (q (w 0x79a203caa70256 0x101c27285c31062 0x1fc00f84510572 0x8c04a8a4b04ea) (w 0x9145538dbb0256 0x9163638adc812b 0x167c57f85c313e1 0x7c22884078572)))) (q (q (q (w 0x4ac04a8a4b00fe 0x2bea04acaa71b76 0x167c1fd8623085a 0x2a9c011812b0b46) (w 0xabc1448b4a885b 0x2a9c09586890566 0x4ac311868e8513 0xa2400f4451954e)) (q (w 0x10b437086eb08a2 0x168c2cf83fb0c46 0xa26553812b0046 0x5340a5802f1a15) (w 0xd8c01d8a3b0496 0x92e3128c49058a 0x312404a860d065d 0x36ec10680ef0046))) (q (q (w 0x19d2216caa70256 0x12f451c8a5b08aa 0x1cfc3d485bd0792 0xa2404a8403085a) (w 0x10b6553812b0c4a 0x2a745cf8cd30bbd 0x10b413d44518c4a 0x4ac553845104ea)) (q (w 0x2a841e4442d8046 0x19d408284550366 0x29341fe8a5b065e 0x1b9c36383631896) (w 0x2542168cd3167e 0x8340778c490512 0x4ac3128a9d1b76 0x3652197caa70046))))))) (q (q (q (q (q (q (w 0x8c199876d0496 0x70c5538dbb0256 0x40c349424b865e 0x2e5c31184e5095e) (w 0x92c553812b0046 0x36ec6ca876d0666 0x296c0aa8a4e8207 0x13cc6258274865f)) (q (w 0x1934143836486c7 0x198416586f1089a 0x63c39d8675152e 0x188c5cb832f0362) (w 0x2a9c095802306e6 0x36ec5258103012a 0x19d2143c28914b6 0xfec1978de3031e))) (q (q (w 0x40c04a812b172e 0xa2452d8dbb1496 0xa1c3648b4b0d8e 0x1502197c24b154e) (w 0x1f142e7844d06c6 0x8c616844518b2 0x1b1c359828914b6 0x92c3648b4b0dd6)) (q (w 0x188c14386bd0f32 0x92e0958aa7065e 0x13cc13a83b71895 0x331c13d85d10a82) (w 0x1b1c35980230786 0x188c3cc86ed0dd6 0x1af42ef812b065e 0x296422a8aa7050e)))) (q (q (q (w 0x92c33a818f02d2 0x36ec52580950206 0x2882011c28914b6 0x32a04ac1690f96) (w 0xabc48540238046 0x1144472866d18da 0xfea065cbb10d92 0x2e24623866b0e4a)) (q (w 0x1b240658351050a 0x32e5d8883108a2 0x794081cce31909 0x2f7415c80110257) (w 0x3c006800917d6 0x19b419a85f10d92 0x1a3437386e1053e 0x18e20c7c0230d26))) (q (q (w 0x2c7c3fd85ed0936 0x2f3c2e885250a3e 0x20446458cb11522 0x194c3368661188e) (w 0x63c31286050046 0x2c040e880ee8497 0x1a8c18b83fd07ba 0x2c7c1b585ef0bda)) (q (w 0xa4c67185250efa 0x8c37286b3078e 0x2f3c2e88beb0c0a 0x208c5ee88111522) (w 0x32346238af50012 0x19cc312800d001e 0x9d419a812a84eb 0x32c45ee82b90022))))) (q (q (q (q (w 0x3c006800917d6 0xa7c0c786250046 0x1a42095c24b0d22 0x4ae125812b16a6) (w 0x4a43d3807907ad 0x3f46dd802301de 0x2e5c29182251422 0x1b941a7821104ca)) (q (w 0x19ac1fd86870d92 0x4ac64e86610c46 0xc9c3ae885d031e 0x1b24372830915fe) (w 0x4a60c786230256 0x4a2095c4f306b1 0x8c2d941298196 0x4a427084bd0666))) (q (q (w 0x23441228350831f 0x91618486e4844b 0x92e3128c610dd1 0x8c5cb8ca70b65) (w 0x12f427084dd048a 0x91637786ed0496 0x9141da81dd0b65 0x91625e84e10046)) (q (w 0x89612284dd0449 0x4a2122c66111a1 0x12141c04129844a 0xf1c48542258c8e) (w 0xdac292424b8252 0x154c4b742658d46 0x12a41fe80fd0a76 0x1b9430283350bda)))) (q (q (q (w 0x13ac2928b1f0dc2 0xb5c35186a70d66 0x248c292836b12ea 0x8c09480cb0496) (w 0x12f4587810284eb 0x3c437485b3066a 0x25340118aff0c46 0x14c49c427b8252)) (q (w 0x14e094897b04ea 0x3c413ac4bd0b65 0xbb2143c5a715f6 0x336c0738be3074a) (w 0x298435586ad193a 0x4a4125874f0d7a 0x25ec2e8805281cf 0x25d431985db01ce))) (q (q (w 0x9ea029c0cb0252 0x191c0338b430b4e 0x14c4bb8af50cc2 0xa1c1fd40e78252) (w 0x1b1c01184871686 0x2bd4323806701ce 0x4a402989770cc2 0xf645cb80f081cf)) (q (w 0x30c419a86230716 0x39c2ee874f153a 0x1df402989770cc2 0x32c094894d19c6) (w 0x7344e540538046 0x2ea421b85fa8197 0x3c620085ec81cf 0x372a094cd411299)))))) (q (q (q (q (q (w 0x92e353881d0fa2 0x147a13dc76706b1 0x7ec31f42878d4a 0x12841ac428983ee) (w 0x1a42149c369036a 0xf1445f42ed89c2 0xfa184c1d511ce 0xc244a783b90776)) (q (w 0xc9e01481448613 0xe406280c30332 0xcbe2fa86e08333 0x16121accb070a7d) (w 0x1d3a1b1c74f1976 0x11845c143659976 0xdce50a84b70972 0x2c5a1dbc4d50655))) (q (q (w 0x33c16e440189be 0xf6418f832305ea 0xa9c151878701b2 0xb72216c1030092) (w 0x131c11e444585ea 0x126e34f836888a3 0x2952250c5d10335 0xf0c48644ab8422)) (q (w 0x8d45ff403f807e 0x137618b8344895f 0x12e2295c7ab0a79 0x2c7c29242398472) (w 0x165c07285128a77 0x11541b445138a46 0x248c49684f30a83 0x1b443794553924e)))) (q (q (q (w 0x36408a88b31912 0x1f341b587bb0fa6 0x6cc45a458589e6 0x1464027878a8b2f) (w 0x1964662856701a2 0x2a1c0d880170fa2 0x10c40a9858d0a7a 0x25522e3c5b3089e)) (q (w 0x93c57045f1972a 0x6c41bd804d002e 0x1dc429e8a870b1a 0x157c3ca46258a3e) (w 0x2bcc495465f8ab6 0x14f233ac9330dee 0x1a1e20186858f36 0x5413982ff15c1))) (q (q (w 0xf7406481350466 0xd1a00ac1b3026e 0xf6c1ec82a1054a 0x4d65b182288193) (w 0x4de26784d30ebd 0x12dc25c84391081 0xa960e488e08467 0x147a00ac01507b1)) (q (w 0xd6431f42ff8046 0xd544bf88c0868f 0xcfc49a43598b62 0x40c45c44d39292) (w 0x45448f45b18046 0x26440b489448c7f 0x1a7e34b8c428d13 0x14a352c2d70a85))))) (q (q (q (q (w 0x18e44b346ab8afe 0x24c236ec3e707d6 0x1b7e4d2821903b6 0x240416cc38d05b1) (w 0x256c4a3833f0b92 0xf2c46583bd0786 0x26744b584cd0f2a 0x15b449880ff11f6)) (q (w 0x2f12370c9b30ad2 0x1fbc20887df1576 0x150a374c4b70972 0x18c16a81331436) (w 0x2aec3ef804700ce 0xa7412686e9142a 0x129c14f82a31112 0x3fc4ce896b0e2e))) (q (q (w 0x232c1e18947012e 0x181c4ad833f0796 0x17a436f82151366 0x24c410b83bd0046) (w 0x1b843c24063878e 0x24c44d9833f01fe 0x256c01183c700c6 0x129c4444063877a)) (q (w 0x2e744f184bd023e 0x11b4099406781fe 0x1d0c5368993029e 0x1c2c1c689008dbf) (w 0x1f7c02386df0b02 0x26744b58a151576 0x8c04b80ff11f6 0xf1c49883bd12b6)))) (q (q (q (w 0xf2c46583c3128e 0xff429d8aae8dbf 0x222436f853b8972 0xa8c04b8063094e) (w 0x24c419f8717054e 0x181c01180ff078e 0x129e1de895b1366 0x18c25384bd0a75)) (q (w 0x26cc1de8023012e 0x26cc19f809700ce 0xef44ad83c71262 0x15642758ba480c7) (w 0x1f4c0b4878506d2 0x3f423581e31326 0x1fdc2ef844d0c8a 0x18c4d281bb1642))) (q (q (w 0x25c07f89b3067e 0x24c41de895b0046 0x232c1e18947078e 0xda2031c6730796) (w 0x1cec5d28a9709d6 0x136c4e88169196a 0x173407e84b91326 0x2c843fb841d089a)) (q (w 0xf0c4a3809701fe 0x282a033c3cb1196 0x129e26d8a15196a 0x136e4e88169105d) (w 0x136c4c984611949 0x12dc226867301fe 0x264a29dc4b90822 0x222423081050e86)))))))) (q (q (q (q (q (q (q (w 0x286429d857d196a 0x12dc28f8049152e 0x19cc0318067094e 0xef4011809701fe) (w 0xf0c4a383c71262 0x9a2031c3cb1196 0xa743f7827f0c86 0x1a4420e8b4900cf)) (q (w 0x2e7425b84b90d26 0x18c4d784e10572 0x18e04b83c70786 0x54c4c985a71155) (w 0x24c4465882b0e3e 0x9a607f83c70796 0x3fc1138615130d 0x169c4c98dbb1196))) (q (q (w 0xf3c0118947155a 0xf3c01180ff1312 0x9fe2d088aa844f 0x18e0318269130d) (w 0x25ea134c38d0409 0x1f5c50c80630fd2 0x8c07f8ce30092 0xaa448c8869079e)) (q (w 0x19a031c947044e 0xbb425b84b90066 0xf1c15c80971966 0x2824510403389c2) (w 0x26bc019801e80cf 0x13a40d8422780c6 0xcdc19d838f094f 0x40c4c48a190222)))) (q (q (q (w 0xf3c011804907ae 0x26cc65d8d1c89d3 0xcd419e833f1112 0x4cc28688928a77) (w 0x264c0a78b4113c6 0x45451081b1130e 0x1241eb8a1901fa 0x8c6dd88cb01fe)) (q (w 0xe3438545a1879e 0x6b60d6858106f2 0x163425484d717f1 0x12438d82d5035a) (w 0x26220d6c3cf0046 0x2ebc0d682a1071e 0xf3c0118ce30efa 0x25ac2d0807b00fa))) (q (q (w 0x232c07f88fb133a 0x135c0d842d59b76 0x1241eb8a190222 0xf64150838d0e16) (w 0x23ec4ce896b07ba 0x3fc5d78dbb1196 0x129a2d0c3cf0046 0x13a450c81110542)) (q (w 0x25ac19b804907ae 0x232c07f88fb133a 0x16841e780231b76 0xf3c01180ff175e) (w 0x1e467283c71262 0x7c1e3893105aa 0x21a41e78023128e 0x97c3284227844e))))) (q (q (q (q (w 0x167c23a425f88de 0x1934242806107f6 0xa6433080b90f3e 0x136c4c34295852a) (w 0x2bfc4c982d58e3e 0x36ec46580ff0a52 0x193422683c71262 0x1df43e487390cc2)) (q (w 0x11d6330864d178a 0x316405c86191515 0x14ec1ee44a78cc2 0x30b451c829f090a) (w 0x136e1e7802301fe 0xa744d9829f15e1 0x11d426d85f70c2e 0x2bd432685dd094e))) (q (q (w 0x24c41e7802301fe 0x89223ac661078e 0x198463685dd15fe 0x264a112c79f0172) (w 0x1dbc1bd816915fe 0x26cc19f83d90efa 0x1e7c122838b044a 0x11d4126828d0172)) (q (w 0x8c6dd88cb01fe 0xa541e38931079e 0x6b2112c01f135e 0xe3c19d80810106) (w 0x1df41ed83dd09d2 0xa561e7802319c6 0x5a40a9827f1325 0x3f42a8898684ff)))) (q (q (q (w 0x148c13f81af1056 0xf3c01180491432 0x3fc6dd88cb1262 0xa5414f8aa484ff) (w 0x23ec07f8dbb1196 0x9fa1bdc96b133a 0x115416a427f8a52 0xb566dd88cb01fe)) (q (w 0x8c418f836f07b1 0x11d61e780230456 0x26cc455833f0549 0xb544c9831d0b4e) (w 0xdec13f83fb158a 0xf1c4988295053e 0x1df450c87d11232 0x26ac67180490a7a))) (q (q (w 0x26bc113897b044a 0x25ac1e7802300c6 0x232c07f88fb133a 0x18e4fd89471b76) (w 0x20ca02bc05700ed 0x3f40d740ff88d6 0x121424542259432 0x9fe2b78554844f)) (q (w 0x319a16ac1050e85 0x11ac4e2431d83d6 0x287a245c07906f7 0x41421544a787ea) (w 0x73436a442b867a 0x111c59644db867a 0x68a223c143028e 0x29a437344e982ee)))))) (q (q (q (q (q (w 0x31229dc6e30d8e 0x1824306456f83e2 0x270c21745a1822a 0x9962e88264885f) (w 0x253a095c4030255 0x121450e45cd94a6 0x5660ac898e8bef 0x33d2304c0230a79)) (q (w 0x12e21a7c34f0d82 0x12e2321c4bb090a 0x9944ad46d5812e 0x996011895712aa) (w 0x28c20f84610975 0x1b7e1fb8afe88c3 0x1a4a370c5610481 0x169c3b646e38572))) (q (q (w 0xb041ae83e28dd3 0x22e40e388568583 0x14a076c0ed1132 0x4c46b440538586) (w 0x7c60f882c08263 0x1142160c6fd076d 0x1bf447843b78dfa 0x1c5e0058a6e88a3)) (q (w 0x2c120e6c1cd0855 0x1be40f9442b8df6 0x79e1fb81e683e7 0x212237dc1f70eb1) (w 0x178c25747318392 0x6660f58198895f 0xd62355c2c30d55 0xfa427743598a66)))) (q (q (q (w 0x1cee380878489df 0xd2178c1f705e1 0x8c1ed403583be 0x1bdc38e43db879e) (w 0x1bf637e876a8def 0xfa01ac7010069 0xd5c00447019056 0x124c618471d86ba)) (q (w 0x1dae57c88b48eb3 0x1dd602089c5172d 0x11ca3c2ca151739 0x12640c74473890a) (w 0x1e2e6f486ae890b 0x1e464408105124d 0x22f44b881691271 0x15060b485408f33))) (q (q (w 0x1e6e0e984c90b65 0x23320abc15712b9 0x134c48e47a38ed6 0x256419f89b089a7) (w 0x313c46647a5925e 0x10dc27347a7918a 0x1a3c349866b0b86 0x2324154884a8f5f)) (q (w 0x6c23e2c8b90f7f 0x46c6cc47cb93ba 0x1f3e0f58bcc8f9b 0x19a3e9c9e71799) (w 0x253442b893500fe 0x28c23efc02312a2 0x46c07447eb80f2 0x144417586ae8fe3))))) (q (q (q (q (w 0x8a620182288ffb 0x200628782e91479 0x20160c1818114b9 0x204649581151189) (w 0x33629489c30199 0x20be4ac84c71299 0x25120bec47102f9 0xa7c2c94833898e)) (q (w 0x212608a84a48b27 0xddc028826d0df5 0xe44055486986f2 0x36841f940ab911a) (w 0x2f9a444c41106a2 0x13a2449c2ad0562 0x2bc44d644e981e6 0xf22455c957125a))) (q (q (w 0x51245fc53f0f52 0x225a185c14b0616 0x233c49e8155195e 0x15e02b80c29197) (w 0x2532467c6bd167d 0x214a472c89d0722 0x454543892314e6 0x2552478c58d0a7a)) (q (w 0x254247cc9590dee 0x249a47dc881067a 0x233c0ec490b9a42 0x24c61598d06921b) (w 0x251e46481c91151 0xff46db862113c9 0x12e4030840c8c43 0x33124adc75d0e52)))) (q (q (q (w 0x25ae27987b71532 0x30ba4b7c1e510d5 0x120431c497b800e 0x8b42f7448188fa) (w 0x17646de4237846e 0x140c2bb8550930f 0x121c39480409327 0xfbc02049a58b46)) (q (w 0x2cac63e822287df 0x2af414883ef0a16 0x105c30c8ac50c02 0x270c4d283fb0afe) (w 0xfbe6a886e48447 0x21e24d2cb7f17e9 0x26964d2886d03be 0x26ae4a185d11281))) (q (q (w 0x163a4d7cc371259 0x2e2c39f49b38ac2 0x26fe3ed84c900fe 0x272e294843f07f5) (w 0x32244eec3c31269 0x9024f2c10501b2 0x15c401189e50fc2 0x4c40b6891f12ba)) (q (w 0x36e24f2c01f10f2 0x10744f3857708c6 0x15f46da49f18c62 0x25344f889e70af6) (w 0x46c08f8a5c93e3 0x286e3d583c893f7 0x28428881811625 0x49c65b40a1929a))))))) (q (q (q (q (q (q (w 0x8c60a88be824f 0xfec31088be943b 0x300c59c8a7d0fe6 0x11340938a1d0bb2) (w 0x20142888b450b3a 0x234043809314ba 0x21e24c80790046 0x21c50e81b70151)) (q (w 0x1134050849900f2 0x14445f8801e811b 0x7a046c08d0b3a 0x27e4028093813e) (w 0x2362ec8aef0119 0x14f43d584c9070d 0x1e404f808d182a 0x28404388570046))) (q (q (w 0x201461c8126810f 0x21e043850b0e46 0x1f7c4df83c10c7d 0x28c4a6885703a6) (w 0x25544a7801f011e 0x22e4015802d1816 0x28c00f408d8126 0x20d40b489dc813f)) (q (w 0x23c0518857129a 0x254404988b90046 0x23401485550ab2 0x2cea046c01f005a) (w 0x1822050c02304ea 0x49e0d880a9950e 0x6de046802d0141 0x49a13ac50b0e45)))) (q (q (q (w 0x49e04988b900f2 0x197c22f8a5f0451 0x14ac2de46098f42 0x27e40b28609097e) (w 0x168448f83c1126a 0x236c4a589530046 0x6cc29b82408a57 0x1eb454a8a190fae)) (q (w 0x13ac2ce844d0792 0x1e4093814f0a56 0x22e400980230c66 0x25544a785890126) (w 0x23413a8db7129a 0x6dc015802d1816 0x4e049808d0dd2 0x24d4015ca091209))) (q (q (w 0xff42d0891f0782 0x1e404580ed0142 0x226404388b90046 0x1842ce84eb0b4e) (w 0x1ea423e85bc805b 0x24142e0873f08be 0x1c443d0876d02a6 0x54c55b810d0226)) (q (w 0x22e42c488db1296 0x1db42d0408d9132 0x23449a83c1123e 0x13ac016894d1b6e) (w 0x1e402380610b3a 0x14cc04388b90c66 0x2872016c5a70bd2 0x2c4c2ce894d089a))))) (q (q (q (q (w 0x1e40168a5d0a22 0xb62f485330026 0x1db449a80230055 0x61c44c88b900f2) (w 0x169c016805d14ba 0x2faa015c0870026 0xa5c10e8a930cd2 0x1ac460180af060e)) (q (w 0x14444c38b1316aa 0x25542ec8aef14ba 0x21c00985330056 0x37c4c38cb68057) (w 0x17645778b2714ba 0xb6015894f0026 0x27ec046cd9507ad 0x32dc58e80fd00c2))) (q (q (w 0x21c45c802300f2 0x2bfa043c02b129e 0x37459a8a0d087e 0x4c043805d14ba) (w 0xb4015894f0a16 0x8c03c808c8057 0x297409189fb1172 0x902016c0fd0026)) (q (w 0x6d2043c5590046 0x25440b480790152 0x161a046c9350056 0x3a435785311002) (w 0x234082891f05d2 0x155c208855110f2 0x2974287802d141a 0x280c557408d8026)))) (q (q (q (w 0x23e4509853f0636 0x76c4f8891f12b2 0x5a4046857d12ba 0x25544a8802300f2) (w 0x155c1fe85510ab2 0x143c0168a0d0932 0xac49a801314ba 0x23434e88b8811b)) (q (w 0x2974287802d141a 0x247a016c1390026 0x3f4509408d878e 0x24e49a81690046) (w 0x8c2aa85591069 0x24d40b48857129a 0x2a8a050c8b912a2 0x24c05083fd0666))) (q (q (w 0x215c1e1893502d2 0x264044894d1172 0xac4a88079013a 0x1ce43eb80868113) (w 0x25c45c83330362 0x53c4bd8551014a 0x297401680e501ba 0x7c00980790112)) (q (w 0x255c22a8a1c8027 0x1af41b1402d92a2 0x13cc2c28dca810f 0x24e2378aca8113) (w 0xfea04cc40d083a 0x28e2050ca8f16b6 0x32fc63d40a9848a 0x2ed464a818a81cb)))))) (q (q (q (q (q (w 0x5a41b440e987ee 0x2674350898081db 0x49e2f385e11316 0x2314460887f118d) (w 0x6d60ea88c88317 0x25620dbc3510911 0x26e210ec857092a 0x1fbc326424588de)) (q (w 0x374589429788de 0x1fbc034430781c2 0x22c5b7846500da 0xff403c85a080db) (w 0xf8437686ae86c7 0x20f465a8a9c87c3 0x311c07d440d8c2e 0x1a2c11c41fd83fa))) (q (q (w 0x8e620e8c0717a6 0x26c3f9802f13c5 0x190c1fd402f97a6 0x8bc5ad88408137) (w 0x10420e84b312b6 0xd444e18bca845f 0x1b92117c041045e 0x140c35f85510f16)) (q (w 0x1a44147826288bf 0x33ec23186630cca 0x140c173426389b2 0xb9a244c3f70aea) (w 0x2a544dd42e79b86 0x4144e8452b8fae 0x26e20e809a8a63 0x3a197c32f0a99)))) (q (q (q (w 0x30aa1d4c3a9075a 0x30644794537897a 0x135a2c2c1f703f6 0x1f60d981af00fa) (w 0x2cca031c3c300c5 0x3441b440ff81fe 0x14f43e881630b1a 0x100c2b0835481a3)) (q (w 0x18e03189188b0f 0xa4e27a810d0525 0x1bf42638539070d 0xa1430b80e6870f) (w 0x162648a856a8a73 0x28022e0c433095d 0x9cc21885690602 0x277c1ec87470dae))) (q (q (w 0x1826671877d0a4a 0x11ac20f80a30975 0x65c1b884a88c43 0x65e1e780230b1a) (w 0xf3e1dd83c7120d 0x256a31fc3f71111 0x206c3ed4665883a 0xf2c439468b80fe)) (q (w 0x12fc1a9469d9ad6 0x1c8e3ac80628d43 0x1d6665a845f07f5 0x18a1c1c38300c5) (w 0x1fc491478b964e 0x1be411e47a190a6 0x1eb61fa8c928df3 0x18a358c6b100c5))))) (q (q (q (q (w 0x10ec0db46c58d8a 0x23421fbc62f07ee 0xde221dc6910d32 0xfa1c9c39305a6) (w 0x28f4031462f822a 0x1f7e65a8d548fb7 0x8a3f9ccb5109d 0x1efc2d84023804e)) (q (w 0x251c4c445b19172 0x8c4a28959033e 0x1a7634e88788f7f 0xab41588dbf1125) (w 0xa4e0b18292855b 0x2502158c5f112b1 0x21a22f8c945172a 0x200611882d7066e))) (q (q (w 0x2332402ca9300c5 0x142c0314247848e 0xb9617280628a17 0x18a360c6c100c5) (w 0x1abc03146ad8d5a 0x17662ec80628d5f 0x177a40dca2900c5 0x8c1ee45df8d2e)) (q (w 0xbbe34b82ee87bb 0x8f228ac6970a29 0x8c120423d8046 0x1af635e80628483) (w 0x1b62361c6c300c5 0x8c36d46d98046 0x1b5e01186d68db7 0x18a281c50300c5)))) (q (q (q (w 0x143c03145118a22 0x1a0601186808a1f 0x19fa33ec0230cf9 0x8c195467f8046) (w 0xd4e01183528657 0x18a35fc6bf00c5 0xba403142eb85d6 0xf6601183d885d3)) (q (w 0xf5a341c0230d05 0x2c7403143d78046 0x177634b85dc906b 0x18a227c023089d) (w 0x8c25448699672 0x1ffe01187fe8953 0x312a409c0231025 0x2f2403148738d2e))) (q (q (w 0x224e5be80629113 0x13f245fc02319c5 0x8c02444fd8046 0x149601185248093) (w 0x14f228fc0230a3d 0x8c29f453d8046 0x20fe011883e8a7f 0x18a2a1c0230a85)) (q (w 0x8c2c648d194ce 0xc4618880628b1b 0x18a308c6970c21 0x1a5c33748f9936a) (w 0x103e011840e8cdf 0x18a407c80f00c5 0x1a5c2db48439086 0x241e5c680628b6f))))))))) (q (q (q (q (q (q (q (q (w 0x163a48acb6d00c5 0x2d5c031458f8046 0x1b2e34b86ca9233 0x16420c8c0230321) (w 0x2a4403145918046 0x25ee631806292b7 0x16ca4c0cc5700c5 0x8c2da45b38046)) (q (w 0x262661880628b6b 0x18a16fc2df00c5 0x2afc031499d978e 0x1cce0118732936b) (w 0x18a100c20100c5 0x32dc03149b9997e 0x27c665e806293bb 0x18a3a7c74f00c5))) (q (q (w 0x1cd403148919122 0x1ae601186b88e6b 0x180a4ebc9d700c5 0x8c30a46038046) (w 0x16be01185ae8c2b 0x197232cc0230cb1 0x8c5d7465d8046 0x28260118d609403)) (q (w 0x6ea37ac0230de9 0x1a5c6ad41bb8d2e 0x287656a8062941b 0x35ea3a3c0230e8d) (w 0x8c3a14a1f8d2e 0x7a601181e88e87 0x18a3f3c6970fcd 0x36f40314125824a)))) (q (q (q (w 0x32e01180ca9453 0x4ea020c04100c5 0x3034031413b8046 0x78e01181e2946b) (w 0x18a395c72b00c5 0x8c0ca445388a6 0x28f60118dc8832b 0x2a7a47ac02311e9)) (q (w 0x8c0814a4b8046 0x293667980628207 0x18a527cbb300c5 0x8c1524a53953a) (w 0xd961b28062854b 0x1a92398c0230e61 0x8c31246a58046 0x10b6011842c8c4b))) (q (q (w 0x73216ac02305a9 0x8c47041cd8046 0x56011801491c3 0x32252acc1b00c5) (w 0x8c34340c98046 0xbce01182f28d0f 0x171a1a3c023068d 0x8c37045c78046)) (q (w 0x284e0118a128dc3 0x18a342c0230d09 0x1a5c132434f869e 0xa1e011828684cb) (w 0x1f2a3bac77500c5 0x8c47847cb8046 0x7660ec806291e3 0x1e9a486c90d00c5))))) (q (q (q (q (w 0x8c03347a78046 0x233e467806280cf 0x18a0bec17d00c5 0x8c45547fd8ffa) (w 0x8be11780629157 0x18a111c22300c5 0x261c0314087810e 0x2860508062930f)) (q (w 0x18a015c02b00c5 0x8c3cd43e187c2 0x49e34b81268f37 0x18a22fc45f00c5) (w 0x264c0314697966a 0x39607280629327 0x18a206c40d00c5 0x122403143ef87de))) (q (q (w 0x4e00980628913 0x34213ac27500c5 0x8c30440d18046 0x26ce01189b28c13) (w 0x18a011c0230d41 0x23f403146a18eb2 0x18e69a80628eb3 0xf6a47ecd0910ad)) (q (w 0x1c2c1c7837504da 0x1e1c19d83370632 0x67c4a243758e36 0x296e2e88c1894b3) (w 0x345a23bc50b08ed 0x12f41954a5f867a 0x1df43b08c8894c3 0x14fc2e88cee94cf)))) (q (q (q (w 0x29be2b0899494d3 0x1a022a0c4eb0a81 0x2e9a53dc8c913fe 0x1e456c4a7d8c0e) (w 0x13462688d0c9517 0x2a3e48f82d704c9 0x2a464a286fd1271 0x231a549c2d70951)) (q (w 0x24ba54ac8a70396 0x149254cc9230dfa 0x2c4254ec7b70f76 0xe1448f4a9f809e) (w 0x111a0aeca8302ba 0x1aba1c2c3f90a5e 0x1e743a14aa181c6 0xe823cec15d116a))) (q (q (w 0x27da1d0caff0cda 0x15641204aa3897a 0x13962728694954b 0x1b5a34ac4bd0b65) (w 0xed406b4aa78d66 0x77c45640d78d3e 0x2a8c34841df92ba 0x2e5c0ee81df057e)) (q (w 0x283418a803f0cda 0x257206bc3a101ae 0x158436c496f92de 0x1acc01f852513be) (w 0x25bc18a866d0de2 0x19b421d496f857a 0x10ea4b7c96f141b 0x283215ec66d057a)))))) (q (q (q (q (q (w 0x26924b7c96f057e 0x1abc06f8385043e 0x170c361852307c2 0xebc1b381dd16ba) (w 0x35c4b783a5076a 0x19b41068211062a 0x15c44d240d78386 0x279c5df421f8d3a)) (q (w 0x87c2e1811d0386 0x1db45ae84e303be 0xd9c1da866d03ba 0xc541068211075e) (w 0x31640df84b8823b 0x2a34199868d121e 0x8bc36182bf06a2 0x1a7c378843b0082))) (q (q (w 0x47415e81bf8cda 0xd1a06bc3a101ae 0x1d3454e84550426 0x1c2c4ab824d0d0e) (w 0xa2c094895311b6 0xd0419c85611a7a 0xafc17681d5022a 0x1e8c0ab8dd500e2)) (q (w 0x19b4135876d0666 0x35c1d081bf007e 0x35e6dd8315057a 0x19b40ef8aa316b9) (w 0x47401f83af076a 0x1db206bc31501ae 0x47606b82c31b76 0x19b45cb862309c9)))) (q (q (q (w 0x6fc6dd8332837f 0x47606b82c3023a 0x14fa0dfcc5917c9 0x16bc45b41dd9406) (w 0xfc44b893d1276 0x2ca445b41df862a 0xe4468b421394ea 0x87e4a6889d1272)) (q (w 0x20943fc84dd0335 0xcdc19d87490e26 0xaf668b89348517 0x1a4425e811d0b65) (w 0xcaa08ecb530cda 0x2eb418f43398fae 0x288c24b431f8642 0x1e452e88ed11b2))) (q (q (w 0x249c03388b486cf 0x3f454e4385923a 0x10946cc83090ab2 0x70c42e87590f9a) (w 0x374a1d0c3b3007a 0xe966d38a3d107e 0x13ac27982e50d5d 0xe8433086eb074a)) (q (w 0x1f4c18485a71baa 0x70c1998b97007a 0x1a4a1d0c5ab1b2a 0x68c38283f70166) (w 0x21141858acd01ba 0x1bbc23c800f098a 0x2c00386610cda 0x3cc2d485c30b4e))))) (q (q (q (q (w 0x34ac2d5803d0fa6 0x217400740b3972e 0x1a3445882bf0996 0x34ac059892505da) (w 0xccc2e18b970386 0xe846ca80f30b52 0xafc03880c48167 0x3c1628d12857f)) (q (w 0x170c01e80b3057e 0x70c1998d95172e 0x2bc06140b38b52 0x316c313844907ee) (w 0x34f45cb85c3139a 0x2c00382c7077a 0x3a15fc3b10586 0xbb6223835706ba))) (q (q (w 0x1d407981a301ba 0x57406b82bf1aee 0x2cc1dd82c30762 0x70c2d485a70b56) (w 0xf42b740758016 0x2ce16385c307f6 0xee444b80890d5d 0x289408d80e1113e)) (q (w 0xb0c456800b000e 0x22407a82ec8113 0x2cc296859f1142 0x29e2044c00b00ee) (w 0x72c04442bf858e 0x70c5c782bf1ae2 0xeec0ae82c301ae 0x1aba044c0750eda)))) (q (q (q (w 0xee40ef856112d6 0x3f4512811b0612 0x14b42cf82ed1182 0x35c405980f50a46) (w 0x1dc0448b37111a 0xb0c0ae80d7057e 0x1d43b68b8f0776 0x1d60e180070016)) (q (w 0x22638e80390299 0x3d61ab835d0019 0xf8c0a683ab1b3d 0x14bc04487c701ea) (w 0xf402b41df8a52 0x77c2e183fb0166 0xafc16380751ae2 0xb0c06b81c3171e))) (q (q (w 0x15e3b683bb02ba 0x1a3c00682490299 0x1bbc18783ab085e 0x1fd207ac0f507c6) (w 0xa424841df8396 0x77c01c80b31a72 0x15c6b880f500ee 0xb1c15f815d01ae)) (q (w 0x1db45c783bb0586 0x4202bc0750386 0x15ec016401183a6 0x2440148da7063a) (w 0x67403580791b56 0x273405c8b4f0186 0x15c2d380750386 0x7541998d95007a))))))) (q (q (q (q (q (q (w 0xfec2e18333031a 0x16ac2d480270666 0x634199402d80ae 0x16a42d583fb158a) (w 0xc9c057407780ae 0x6740358527188a 0x1dc0c680c50186 0xccc6ca85c3007a)) (q (w 0xb41fd80750386 0x9c02b85a90b56 0x15e2b086f6805b 0x1d600285d71755) (w 0x365203bc4391785 0x1acc4c04091804e 0x24ac5ca89eb0b9e 0x2be47c845307fa))) (q (q (w 0xe7437880df07c1 0x40435986530d5e 0x248c0b6860713d6 0x272c4f3892b0cea) (w 0x309c49780af0142 0x167c2d1850b1422 0x277c3eb89c715fe 0x24cc0ae82410fb2)) (q (w 0x28a406f89dc815f 0x5b2059c9070f16 0x32d449981f30772 0x1acc0ae855913ce) (w 0x2d142ed80b31302 0x340405f40d78a16 0x131c264892f10a6 0x2fc295832a817f)))) (q (q (q (w 0x248c030805b02ba 0x210c46a83fd087a 0x26e406b897b11f2 0x20d45a283fb089a) (w 0xbac48a850b10d2 0x2fe2ed80b30f16 0x25ec22988d51076 0xbac2858b45196a)) (q (w 0x284206bc0b30f16 0x9042d187e1044a 0x246445a897b0ab2 0x142c0ae8189030a) (w 0x2bc05f40f58166 0x2cac01885590bfe 0x35c4ee820112f6 0x2fa06bc50b11a2))) (q (q (w 0x23541e1883b00ea 0xbac2858b4501ae 0x1d646880b30f16 0x1d603a814f01e9) (w 0x6241018b2b18e5 0x14541812c817f 0x2bc38b80bf08ee 0x15ec4f8855900ea)) (q (w 0x2bfc1fa8a110af2 0x2a0c45a40af8a16 0x169c44a8737017f 0x248c1db87e11432) (w 0x15ec43a815d0ab2 0x2bfc1fa8a1101fa 0x24bc057891d0a16 0x10bc2c9891e815f))))) (q (q (q (q (w 0x15640ba83bf112a 0x6bc07e84b081af 0x142c0a780d7116a 0x57412087e11432) (w 0x130206bc91d0ab2 0x4060ae80f5894a 0x10bc48f829f0275 0x279c08088b5077e)) (q (w 0x27745a280fd196a 0x1e1c285891d01ae 0x57412087e11432 0x2be07580af0ab2) (w 0x80c07e81230b2d 0x1d42cc846d13ba 0x57412087e11432 0x9d403c80af0ab2))) (q (q (w 0x80c0c088b481af 0x20d40a78b6f0362 0x8cc03c827501ae 0x1f8450c89c300ea) (w 0x2bc2ac815d0482 0x12f42da88b4815f 0x53c46a8b770306 0x2e942ed8b13060e)) (q (w 0x25ec03a850b02ba 0x35e057869701fa 0x1ce43eb8a391a61 0x247445a8895094a) (w 0x235441d818302fa 0x3f44bd815d01ba 0xb9c11d89230d2e 0x2bc06b80750bb2)))) (q (q (q (w 0x1c442b540eb8a16 0x90425f80830102 0x1ea43eb89bb0792 0x2472080c73f0e72) (w 0x40448183c301ea 0x57449088d31252 0x23e449180fd07fa 0x21d4063844d01ae)) (q (w 0x80c09188b50236 0x3ac41a847100ea 0x35e057897b0d2e 0x1d406b83970bb5) (w 0x16ca03ac0af11f2 0xfea057c4c702ba 0x31a4330859f037e 0x1b8449940d78bb2))) (q (q (w 0x291c03a803f02ba 0x320452040eb8a7a 0x3ac07acaff0d7a 0x163a057c0af125e) (w 0x10cc07840eb897a 0x15640ae844e81e3 0x4ee2ac844e8203 0x14920bac15d1531)) (q (w 0x2a5c28f417d86d6 0x2ec418681fc8307 0x61615982af1a3a 0xa1a0c4c33f07b1) (w 0x2924370418d89e6 0x29241ee419d8312 0xcfc2b0873a837f 0x80626885b283bf)))))) (q (q (q (q (q (w 0x89626a82a90d01 0x8ee199808b1b55 0x36e2124c497003d 0x12d213ac63f142e) (w 0x7a157c08b142a 0x9ec29e42bf9596 0xb0e4d9895c84f7 0xa401885950975)) (q (w 0x30740ed80e1025e 0x764315403181c2 0xfec01e844b15ea 0x81c10182090416) (w 0x216c0d3812d03fe 0x38450a87850cca 0x140c2a5854703b6 0x12b46c341a78062))) (q (q (w 0x36cc328864f0c56 0xb9e0ff82070406 0xb9c175c09d003d 0x17645d542e78a06) (w 0x1d0432640998132 0x2aa44ea846f0886 0x1d0c46c42ed814e 0x27447680110786)) (q (w 0xc1e07080fd092e 0x38418382ed05cd 0x47c04c81a70a06 0x76c01885470a96) (w 0xfec2208a528133 0x2754237864d091e 0x29e28180a71552 0x274103820903b1)))) (q (q (q (w 0x151c0708099014e 0xc408f81a70a96 0x264175820a8133 0x266018811f01c2) (w 0x443a1813911b1 0x12ec23787c711da 0x38407e811f0132 0x2660d380310a96)) (q (w 0x69c6bb86950eb9 0x26409680310a8e 0x21ca04cc0e103b6 0x152c04c80a78a46) (w 0x22e204cc0310a8e 0x152c05341a793ca 0x24c00f41d98a8e 0x7fc10186508127))) (q (q (w 0x2bac23580290126 0xc42a580e10132 0x1a9c1dc8bd08127 0x1f540d985d11b56) (w 0xa441187c711aa 0x38427580fd00f2 0x1494543836b0976 0x76c48b8bd30a7a)) (q (w 0x152c049850b0bbe 0xc42a582bf0062 0x80e1e189368133 0x1daa04cc5950131) (w 0x256c46687a71486 0x232445f882d0bb6 0x28741de87a2840f 0xb341908335003e))))) (q (q (q (q (w 0x176c07e82070413 0x26445a804901b2 0x1ab2103c1db0126 0x1acc45a80fd0412) (w 0x12406c85db040e 0x81e049809903b6 0x1a9c16b8139116d 0xdac2758207156a)) (q (w 0x76c45a88c50a4a 0x1d743e342078126 0x29c281827506a2 0x152c2a380e1040e) (w 0xca2053c0990062 0x2c84226853d0fa2 0x38412488c109d6 0x29e01880a70132))) (q (q (w 0xc2103c33f032d 0x31c20ecc09903b2 0x23642e8852505ae 0xda104c8230faa) (w 0xabc03581eb1b5a 0x12e201bca150116 0xf5c3eb807914c2 0x152c05380fd117e)) (q (w 0x36b41fd420b8062 0x22c157846500b6 0xdc23285ac80b7 0x372c42f4037855e) (w 0x14f43e881d310aa 0x29c04c84eb006e 0xc42a581d90a06 0x3840ed8005025a)))) (q (q (q (w 0xee419940378416 0x16e50a805a8117 0x70c02d808b006d 0x384002812d0416) (w 0x764281854b03b6 0x47c6bb40378062 0x1e453140118022 0x38407e801107ae)) (q (w 0x29c04980990a96 0x298a008c031006e 0xdc008801f012e 0xc42a580930132) (w 0x15dc50740119b76 0x442a640318a92 0x22e28a8040806f 0x22a037c06f1b01))) (q (q (w 0x13fa049c3f90b4a 0x9ec28c80d517b6 0x12c04184030d0e 0x21a04cc3d70b1a) (w 0x272425240a78b46 0x3560e48115054a 0xb341af84eb0fb5 0x42429e84a90ece)) (q (w 0x258408a876481c3 0x2e9400886308213 0x26ec57486dc8393 0x14f428f87ab0ff6) (w 0x76631983e707ca 0x22ec29e807f1435 0x21641f383e50796 0x22ea0ecc1d90572)))))))) (q (q (q (q (q (q (q (w 0x76400f420b878a 0x32d40e441d992be 0x22ea0b7c16f0493 0x1aa408a82758796) (w 0xb5c353881d0ece 0xf62157c3e907d6 0x2e6c0ea882b06e2 0x185c4ce42bf9296)) (q (w 0xafc19a833f12da 0x1f043c38a1901b2 0x36ec45d81150d52 0x24dc013894b055e) (w 0x258a173c139003e 0x7543f68079012a 0xf9c4f384d90c86 0xbb60e4841d07d2))) (q (q (w 0x12bc4ef86db12d9 0xa7c150873d081a 0x28c442c82cf05ae 0x1e404b84db039a) (w 0x17a433983ed11be 0xcf40e48559003e 0xb9c4b082ed10f6 0x252c0ec8139126e)) (q (w 0x14a450741cd804e 0x25840e4841d039a 0x7c13a81d905ce 0x28642528202839b) (w 0x76608a86a90f82 0xf0c49b81531a51 0x259a0e3c07f038e 0x16d2150c1cd0f3e)))) (q (q (q (w 0x15dc280855101fa 0x21ec15084bd0b86 0xef44a583910196 0x24dc0a982b90396) (w 0x258a065c89b0786 0x24dc0a980cb032a 0x71c42c83e90786 0x72c0ec89611136)) (q (w 0x1dc27340cb9136 0xa3414881850bee 0x19846368b890572 0xa7c1c58d3c838f) (w 0x76619f83dd0312 0x2012150c0b9172d 0x205c150828d15fa 0x71c4b681d90efa))) (q (q (w 0x24dc33083bd1296 0x259c1f483eb0786 0x32e0658499039a 0x7540e3c3bd1295) (w 0x34744b640cb8196 0x36415f8335067e 0x1aa43e087871432 0x252c0e48961022a)) (q (w 0x176405b80a0857f 0x11ac2948db8859f 0x92c4b08963083a 0xafc16782d7055e) (w 0x7344b383e907d6 0xef410180cb12be 0xfa41f58afc8197 0xfa41f380ec8407))))) (q (q (q (q (w 0x80e0be820281db 0x2422125c11504f5 0x82e10580cb8196 0x82c2ec811d1801) (w 0x22ec0e689670796 0x7344b386610196 0x82c49b40cb8406 0xfcc64a40cb8196)) (q (w 0x1c7c4b141cd88d6 0x53c1e18bb5126e 0xf942d081af00f2 0xd42105c11507d2) (w 0x11ac06d870501d2 0xf0c49b80ed12c6 0x74c42c42af9176 0x2a5c10582af012e))) (q (q (w 0x1d943e087b91432 0x32c1e588bb022a 0x1b8c42c420b92c2 0x1fc25e8605055f) (w 0x280c1e489bb0bda 0x4543b287bd0f52 0x25841f583e707ca 0x17b215fc0cb12ca)) (q (w 0x1ea450189bb0c96 0xfac1f383e50f7a 0x257c15f8274859f 0x12f4157420b8416) (w 0x257c1e489bb00fe 0xa944b1889b039a 0x1243e8878701da 0xf9429f87a90a7a)))) (q (q (q (w 0x252c1e588bb07ce 0x82c1e18937077a 0x7742f6407f8c0a 0x25941f583e500fe) (w 0x80c49b407f8196 0x80e3028aa6839b 0x71a03fc07f1211 0x1aac03f896d067e)) (q (w 0x118c14786908417 0x257c10584d90cc6 0x181451d87648417 0x2c7c2f985ed0636) (w 0xcf44b6887b0a4a 0x25941f583e5067e 0x71c147c3350196 0x32c4b2820b059e))) (q (q (w 0x18e203fc90900fe 0x2c1c2f689bb0a6e 0x149429f8b1f0f52 0x25941f583e707ca) (w 0x71e03f89670196 0x1eec14781e507b9 0x1a3c14f80490f0e 0x181434684e110b2)) (q (w 0xf942928b1f0bda 0x14fc58386390ca6 0x259403f896707d6 0x71c4af83e70196) (w 0x71c15b894a838f 0x18e430286530d1e 0x14fc58f8b070bda 0xfac1f383e50a4a)))))) (q (q (q (q (q (w 0x32c4b2807f12ce 0x75445d407f9212 0x2e8429f40cb9296 0x210a0e3c3e707ca) (w 0x2bfa105caff087e 0x60c076428f9086 0xa3c157c9630307 0xa3e48483c3126e)) (q (w 0x3b215bc3c31211 0x2cc15740ed8fa2 0xc542ed83c3126e 0x28c4f142af9212) (w 0x22fc3eb878e857f 0x10441fd89d910b2 0x25a448480dd0aae 0xa3c157855900fe))) (q (q (w 0x14a42878b130a1e 0xadc49b818312c6 0x1dea167c28f055e 0xb3c24982450c42) (w 0x24dc0c189631396 0x242414782af056e 0x24220c1c90904ea 0x92c45d42458796)) (q (w 0xf940c18961048a 0xadc0e6418387d2 0x257a0c1c183039b 0x1fc4b48183038e) (w 0x261c2888b128307 0xa942d3889a838f 0x252c19f83cb1176 0x16ca122c909077a)))) (q (q (q (w 0xe2c06582430cf2 0x9144b689890796 0x1b741de86531296 0x12429f8787160e) (w 0x25a448482b7126e 0x3b445d40cb80fe 0xf0c1e5853d126e 0x2424084827481db)) (q (w 0x14c2084c53d0ece 0x258c49b88bb039e 0x2bac1e1812310f6 0x2a1c48487f70062) (w 0x42420e81c90a7a 0x1e3c42c42458306 0x91405280971176 0x291c484807f12d2))) (q (q (w 0x4240e485590a7a 0x26f44af40a58306 0x97c110877a8213 0x7342ec8909014a) (w 0xf9c1f281090306 0x14f43d5807f12d2 0x32c076896280ff 0x1fe48481cd00fe)) (q (w 0x2962ec83c30165 0x1fe03f83c71241 0x2422065c3910ea1 0x2c0c0e4407f80fe) (w 0x2040b381b081db 0x2a743598cac8213 0xd1a0c1c2870952 0x1a420e6c63311ba))))) (q (q (q (q (w 0x74408142458b86 0x68435341d18552 0x1adc25741a18bda 0x1802125c6db0db2) (w 0x304c48b8b6b0c32 0xfea13ac9f50846 0x224c1fd42878a02 0xabe2828408851f)) (q (w 0xb02143c2871421 0x8020dfc1e5037e 0xfa0f2c07f07aa 0x8061fe841d1026) (w 0x1ab20ebc1d711c1 0x28462642038406 0x121c18840a187f6 0x176444980a10cce))) (q (q (w 0xade28185508143 0x2942167c0fd0fed 0x632173c2cb097a 0x30220c6c2f50602) (w 0x157c02581630036 0x2a741eb858d04f6 0xca2176c07f09e6 0x13cc2b2855d16a2)) (q (w 0xc361da8d4a860f 0x7d40fd8d3b11dd 0xc462b086f8861f 0xc6e19a88910f49) (w 0xca61908a77035d 0xfc21cec90f1869 0x2bdc59043a1942a 0xeae20e8506874b)))) (q (q (q (w 0x6ea0dac1b512b1 0x25621d7c1c90afa 0x72c46443b5856a 0x296468b43b99152) (w 0x34fc48243c992b2 0x2a1c169826d0462 0x1ccc32e83c90f7e 0x266c47b853d0b1a)) (q (w 0x296445489451192 0x8c603f8959128e 0x1cca1f0c1150b19 0x25142c683c90632) (w 0xf1c49783e594b2 0x61c0a78027003e 0x6040bc83b91192 0x26c44e781f28303))) (q (q (w 0x1f6c44389b10686 0x221c35786b31be6 0x2774091811b01be 0x1f6a091c5110302) (w 0x158c22740df81be 0x4da0c3c92f0246 0x351203ec07f00fa 0x13140a6823f0506)) (q (w 0x7ac01e80c3017a 0x3254079807d10ce 0x12f42ad80791746 0x113c1eb858d150e) (w 0x266c47b853d0b66 0x4544648cbb128a 0x2d140c38dbb1192 0x48c4c285110302))))))) (q (w 0xf4542407d925e 0x74c0ea886712b2 0x32544438cbb01e6 0x36ec46483b91be6) (w 0x6045a2807d0386 0x7d8a22 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14161666199),(9,71032878373012853006155840),(10,239478555724302879372056982676053456799775627191435274),(15,174),(17,193519952715853),(18,72846304000435343800713398),(19,193),(21,8670956108524597166144),(22,16174530593),(23,69823804979453883109982376),(24,8006855315719552426126),(25,1085481322133446801),(26,279804675381591002585202180125),(27,972895730905170071),(31,14362787926),(32,119861197521010),(33,455612715245090992391564951686),(34,1040449725517127830),(36,432),(41,136905372663886),(43,544997684231725112),(44,6494024117452704669832),(45,64080706283422559432220811),(49,1121515066619011186),(50,15705137307),(51,409860003831472142),(54,936862535705043083),(55,7563930768479567855755),(58,986406528108871734),(59,127008157278374),(62,616566683193807928531144818800),(63,67),(67,1121513968651141234),(68,534848433988481306033139097735),(69,8043748806619643363474),(70,105564860842038),(72,10604445729),(73,7933050324479938633874),(74,27506087995559712257204238),(76,18943588250979731433760804757630607382),(77,8523364152535823220878),(79,13892706439),(80,1058472920454709362),(82,71032915284528045936205938),(83,1121516718101299314),(84,1085496718383448252),(85,777474102996887604790609461278),(86,1540278906819895321),(87,8670956103025092583478),(88,132505849700559),(89,8338914727845095194738),(91,1085496717980852429),(92,132506923376816),(95,12214255646),(100,7870367244415686452791706793541649),(101,11584848044704326213661),(102,132506722181320),(104,409868250168680467),(106,26296534919090934823247901),(107,1085496718316494962),(108,3547447),(109,1058466322915647630),(111,1121511766070812786),(112,75259838525024071626186777),(114,8080642293117458972786),(115,8560329705974331482318),(116,581898015011997952938223976583),(117,14026473504),(118,127008023109834),(119,1121528809910419486),(120,13208332681419567013961),(122,1121528814138777714),(125,1121528813870399654),(127,8670987648569691291822),(128,14564114486),(129,35737886392352),(132,10551947481160811274251),(140,118477903405421912725274630),(142,16174653495),(145,72543629819136776906604599),(146,8080642278820318175346),(147,1666451723256750181),(148,9150512907648506642489),(149,103367400792108542871592982),(152,105555331112985),(153,986402131404865678),(154,465522895143708307142464802077541291606022),(156,187),(157,1777696),(158,537328847096122237376208683148),(164,289712427268387664956875931682),(168,127008761258150),(171,1116998271308333089),(172,916146359274931756155043266610),(173,1080949679992610849),(174,12214255649),(175,3357640720776872411165),(181,1414190210337841178),(182,1116998272919207993),(183,1121528813870309583),(186,1080977172481114166),(190,371),(192,1080984317495238768),(193,616528899539132577154924429334),(194,9187564043225642967215),(196,11806461178467179749408),(197,7505070978810781734718419558088734),(198,517963990765641781),(199,75264524574545525981036622),(200,517972787932479526),(202,6107578394),(203,19647221536770239666315286),(204,534852967607865303783185719431),(205,112443752355270242096021554),(206,4464503914743447609376),(207,8855301932278463569979),(208,61484056442545548688442607980019204146),(211,74960485185573317101117504),(214,9135121246392914320891094153031535434934031302662),(215,1288047087694594070),(216,1288047087694594062),(217,1288047087694561294),(218,1080969474289303585),(219,614091105900292572029103235270),(220,11437499272096353927190),(221,74962256293718162583183475),(222,8855274888140710928435),(223,508942495779258385),(224,8634058098081557733406),(226,1121523314097250473),(227,8671010166567827824754),(228,127008090284239),(230,69520318695538267999698986),(232,508942495779119121),(235,11806208973589243469849),(236,96722957958226299228446752),(237,183),(238,359),(239,4464621020428722692128),(240,8486484177386846404808),(241,8782716688776668839248514517295126),(242,279804675123332079754148192290),(243,126458267345102),(244,66196141802109452939427862),(247,869295894763380881),(248,869298093518168209),(252,203417369329699),(254,9187564043223227007144),(255,94018043199622),(256,69823103931107737904537631),(257,113647624244424871515144248),(258,14905419600110310195234),(259,36572404385814731508932630),(260,4746653355892999837050313785360439),(261,1058466323385409650),(265,767579045237236939775961128998),(269,1324114368224616454),(270,106394327428013047157358624),(271,62266764097633004798017568),(272,1040455772629491847),(273,8892371094353368219762),(274,1657386792527601681),(275,7564079388915934544008),(276,12618036865563303231567),(279,1085494518420791410),(280,4868253730072366973605221719293970),(281,119310971953294),(283,1612345298024603689),(284,72846304045475188767637681),(285,62568995426430379329896481),(286,193519952724000),(288,23623041056),(289,35738154827808),(290,1085497266796888209),(291,1116979579207753758),(292,1121523315238363340),(293,511804786755282129721090455014657052999714),(297,7017998479299016757760075512365062),(298,1342130966025822218),(301,1080977170870444062),(303,1058470171138973835),(304,1058459725644046478),(305,8892389103253648261258),(306,70730646814484620961644594),(307,1121498023584948377),(308,1000285777286429109445917474850),(314,4888632708068129704853648545235079),(317,47834259308566),(318,75264635318065312367788238),(319,100953275899617767240359950),(320,75264635367604908268863694),(322,1121528813870252205),(323,986406529585971350),(324,199018785882147),(325,33801217360022313011377338762068873468206637219874),(327,1017931726977564786),(329,856757880895007686586643243027),(330,16616952421097869300463539164922773535),(331,1062978718636040331),(333,8634058129426230091926),(336,132506923171997),(338,11806208973589243486237),(341,277328793864097631546246447120),(342,58035080966602087740874785),(343,64987621918987124745617555),(344,886437612163876186140134916160),(347,972895731307430002),(350,7084387426824400338976),(351,968387731083411591),(352,193521630052369),(353,9150449799522517778464),(357,190221619118106),(359,1040449725315268631),(362,3357573164031870754841),(364,1012669107979486760398422941730),(366,2312442300355490579888528234397714),(367,1017931727581429874),(369,1058472916629209118),(370,99517816004722),(371,104579721240502737018953754),(372,100617327632498),(373,13892706443),(374,2332729671694228797331117286088726),(375,819754100241612915),(376,2271899778879121177442568313651206),(377,409845160357371918),(379,1040445326933483655),(381,1116992773347090489),(383,3408064),(387,470970902724739800220033610110802264735750),(388,14362001441),(389,7969808679346279465096),(390,8707655931444491165841),(391,1612415116274950179),(392,1585333595127021600),(397,72542633546343506445729849),(398,65289410557456870878118033),(399,93702598165047054264844328),(403,65287897906425678936473735),(404,16926990841650492131721238),(405,23622975520),(406,13208413748962376736809),(407,75264635322574959376261330),(408,1080977723579564174),(409,105563720646689),(412,27649507360),(418,891425031574052344718489354278),(419,58830449360938),(422,2434136759790973803798492227059736),(423,9187564043223428407410),(424,132505379938511),(425,23623041104),(426,1540279456911376406),(428,846816880043695580120248672326),(431,1540279456911474710),(433,60149335686491133622616095),(434,1121508469750571122),(435,47524322927169550086929464543115559046),(436,1558295504352788506),(437,3449203),(441,8523382166934332252302),(442,589433529093262897542433812401564720250903),(445,1058466322848489614),(447,124523824041323385426673696),(448,8707921672962785788108),(449,1121525514999611506),(450,65893320177534707198853134),(451,100949475293838794884833294),(457,11585073224685896048666),(459,127008291610823),(460,247606446115881701997610811420),(462,1040449724912812182),(464,1058462474557333643),(466,579425761895389517357620773002),(468,869298643206906003),(469,74962256293718162717466831),(471,72544072590571531473723507),(474,8855234388731628486720),(475,1585329197147611168),(476,1080950782457413665),(484,72542633564357355064721440),(487,1499200),(491,17594266599438),(492,1441187618913452064),(493,1441187618913386528),(494,1441187618644951072),(495,13355924648406880313355),(496,391843406298734618),(498,4868253730072292988437552559284250),(503,75264635300050911911919730),(505,1085485721589465289),(512,1040445326866129038),(514,53199119357155448965939336),(515,1121528813064675473),(517,12027664488512367419398),(518,9187564043225575850098),(519,4243215057748501389391),(522,936862535436583047),(525,1080977172481056822),(531,1049465170840576134),(533,11806461178465904492561),(534,18943791099827918869356493720864964640),(541,132506990379184),(546,2312442301262406305528384630046738),(547,7527100332376132337812),(551,720928),(552,226506979254304),(558,12175328513094859710474),(559,9187451444438664429682),(560,8080642292017880490119),(569,1053962173599563979),(570,6491138615640113003696900110884896),(575,1639371844329496620),(576,1630361895557537869),(577,10884029392041627942946),(578,9187564034978701901982),(580,9187514494833447780466),(581,1058466322848489487),(586,1585329197147226129),(589,104576326593708772664172570),(592,921139219294373828201833463858),(593,1558304301049831450),(594,10551803340134145040406),(595,118210990121095),(596,30790016974870),(597,1121528264315601077),(599,277330306866150144393750085666),(600,120410953367702),(608,120408737497116),(617,9150449853955188408377),(619,117570471193471488694116358),(628,56826413324833400894414988),(630,8671005660219488985293),(631,2332724718724998253256490438705158),(637,12470404365078758055954),(638,66528238829624),(644,113812742193227),(645,120410953375858),(647,118211661160562),(648,120410684416114),(649,14363025563),(655,416),(658,420),(668,75264524642109967228846253),(669,1121523864255914168),(670,428),(671,424),(672,104579868404599722252656671),(673,32438948806682),(674,977399330801049742),(681,7018293144695921571928420030791706),(689,1080981568514555993),(691,1558295503815794719),(695,62871263855890825760309384),(697,2434136767347830231678982132613144),(703,132506923507916),(704,117570471175457090184601610),(705,136354006221005),(706,1630431714076123171),(707,12618117938602933084182),(708,16617155269953007911884985071055224838),(710,17594266632214),(711,5906235424),(712,63779392733266),(717,1098998170074448028),(727,3357703786014794047517),(728,72542633438249964670287902),(729,655392),(731,9187460451637516640371),(732,12322888959833657188366),(733,12765628834200420605963),(734,12322888959833724805134),(735,26599578080272879938953242),(736,277330306866190676790396420130),(737,132505379938449),(738,8596691693488277028881),(739,247615513354708236595070492701),(740,544971292731113504),(741,8120827936),(742,846816881224440323224990384150),(745,503637843795665278203456558679590902759458),(746,194621209395299),(748,129208120270962),(749,15705358563),(750,15436898419),(751,15705333875),(760,886437612163849164542370693178),(764,224308023345251),(769,74960116142554318387806238),(772,1349336658592734821139891561664246735689760800),(773,93696068076206599713513494),(774,10551929453568162258958),(776,8523377665534265466995),(777,297137347494716231541116469282),(778,409875398806208543),(786,1193225992035504769351963476334033625973735442),(788,9187451442788792991913),(790,8855486620552029077654),(791,963870379506655255),(794,1121523315305160857),(795,94904698711896048877920306),(812,50032946708506),(814,32989308600346),(815,15052993573043837698114),(823,8043753311868269699187),(824,1099010266178748588),(830,1657386792527921232),(831,1657386792527921200),(832,1657386792527724592),(833,1657386792259289136),(834,48384350666774),(835,463919145969901590),(836,8855419042361449373723),(837,6775032974612055878588697816588305),(843,986407080079573106),(844,132506990485680),(846,105563317084184),(847,1117025211356913779),(848,9187446934790850691186),(850,517946396431958042),(853,1121528814138654798),(855,134154512908402),(856,124258908258418),(860,113652751966364216383176756),(861,1675405039931916340),(862,16712114290),(863,136905641074802),(864,136905640812658),(866,16443154546),(869,136355884990579),(873,35738087718941),(874,936862535235526801),(875,1693419988130267192),(876,1693419988130136120),(877,1693419987324829752),(879,1794261),(880,193522167373856),(884,120409409437729),(889,111829918476942290041921591),(890,517946946456313882),(891,544997684231733304),(893,32040223802813787805122570),(894,62128313196576),(895,292766414593589277),(896,86446092128594904578514970),(897,14351864145614343323654),(898,8486466158039661658246),(899,14499438098204019736582),(900,193138594659002634868287946758),(901,14315123789751604543522),(902,792729752825061391),(903,14942159955973048975366),(904,15089733908562725388294),(905,15089887040847405711394),(906,3449143),(908,56826044448500371395133588),(909,3547451),(911,86441553801713007995387935),(913,136902956515442),(914,1121523315976560841),(915,1049465171377447046),(916,1040449725382910154),(917,1121525511442636914),(918,3514649),(919,3547417),(920,19647221500728248306376718),(921,32989308665882),(922,1121525515335155826),(924,3383583),(925,4464621020978478514208),(929,409860003831472150),(930,14499591230488700059682),(931,66527433523256),(932,14794739135668052885538),(933,14499591248083033849922),(935,136903694680178),(939,1751932143837470730),(943,14315123807345938333762),(944,3383607),(945,5050894460773731803735194545209366),(947,3514711),(949,7084369466306188484638),(950,105563720744993),(951,3383611),(952,3416379),(953,1085497268072161446),(954,8043748801118460821618),(956,247606446115877198397983440924),(959,950361788171845811),(961,9150670557278186627245),(962,968390482009923719),(963,3547457),(964,12064621012759039246370),(966,3219787),(968,8043600154838469697559),(969,14942313105852063088706),(970,15052993570294320398402),(971,3285353),(972,8043708259925788049435),(973,5301854225),(974,64684246675877801239207990),(975,132506923434160),(976,7600878292668978028559),(977,9150449851754554531870),(978,9150666030035837517881),(981,3514703),(982,132504910004400),(983,8892375595203612434608),(984,282280555275775397087943393298),(987,12618090910408166268950),(989,3449175),(993,190229135450194),(994,8855301933380122583070),(996,3383643),(997,3246987262537337356302),(998,64986551913254707258335368),(999,65289927066290934544212104),(1000,3514715),(1001,64987289796530653948436616),(1005,136903291977842),(1006,1121530461929537689),(1007,75264487744112172197150889),(1009,1080944184179867760),(1011,569518312461471699435135221875),(1012,193521630437408),(1013,1288108112200589337),(1014,8523382168583667310797),(1015,114363102224523),(1016,64987511238522682488291475),(1017,1121514518406955189),(1019,1040449725315334286),(1021,3416427),(1022,1098998718152204402),(1023,3246987262537337356310),(1024,52174531574135881825911143057186021425),(1029,1116972981198831736),(1031,7969961827575354515570),(1032,8486322015906839584791),(1033,396364600662482975),(1034,96768433111182),(1036,3416435),(1037,842271545871089778),(1041,1053922586415644778),(1045,10551929453568162258970),(1047,1080977173152145472),(1048,1121528813870317781),(1049,1080966170586767418),(1050,986406529451376754),(1051,74962256217134969624412192),(1052,132502963167313),(1054,1121528813870227632),(1055,58829979664463),(1056,14564286664),(1057,8080646800015688802418),(1058,1085487371528036553),(1060,86441406101657428185833501),(1063,136903694680245),(1064,136905574121681),(1080,29922832695026112912244742),(1081,8043753311868605218931),(1087,111829881547431942942285874),(1092,9187564043225643262066),(1096,136901546975346),(1097,124259244089458),(1109,792356587177400500631468638240),(1113,12617969311018801094687),(1119,413),(1125,8043618172539943247899),(1127,136903694557298),(1130,819735405792378934),(1132,837749804301860922),(1134,8634112159971199967296),(1136,11806208973589243494429),(1138,7600923335263932358715),(1139,14362820694),(1140,136903694032953),(1142,981864992377716826),(1144,62266394973562410019053594),(1146,193519348719648),(1148,986407080079966322),(1149,8043645190834743615543),(1150,9150449851753615007760),(1152,35738154893343),(1154,10551803340134145040398),(1157,8043618185727237677083),(1158,1121515066552057970),(1159,128107534688406),(1160,134156593750204),(1161,1099010266178748593),(1165,16644497528),(1170,1085497268072161425),(1176,1085496718316134569),(1197,136904365719666),(1215,8043744286519219970071),(1219,1058472916428152946),(1220,136905036890226),(1225,968391028141899890),(1230,136904768422002),(1237,8634112156672665083962),(1239,8634112154473641828406),(1241,66526292607008),(1242,8338874179505261527154),(1243,1639370194860736556),(1244,986406529921523826),(1247,31133049944347491539533841),(1248,196819561537571),(1249,1777873),(1250,113813011112078),(1251,3383655),(1253,1058466323519627468),(1254,1085494517279621265),(1255,1117024659184681049),(1256,10551947470165694996502),(1257,708176663915671796788658446358),(1259,1058472919582457970),(1261,579421832554398342737652990090),(1262,986406526230118514),(1263,3449209),(1264,596758433233301074223644999712),(1265,968387729405624455),(1267,119311441690777),(1268,8523382168583599734931),(1270,8486484160886587252763),(1271,2892063),(1273,3088695),(1274,118761685926023),(1275,8120885328),(1276,123615100291544634567647238),(1277,7932964726946336424000),(1278,7711567773113227837576),(1279,1080950781651853342),(1280,11806208971389213605905),(1281,3481959),(1282,435803256506617749804300730504),(1283,122407096840658888262115334),(1284,931005871798895159290219675704),(1285,1121528264047395029),(1287,977397681265098894),(1288,118211594518678),(1289,17044175241230),(1290,116562259992721),(1292,3547423),(1293,1932087675817869326),(1295,74962293205220706565341299),(1296,10551947470165694996494),(1297,10551947473466041819150),(1299,62871780292669494613074056),(1301,11437526296992653131814),(1302,118211527385238),(1303,72846340956976084891861126),(1305,837771247731761298),(1306,68312278770055771986509938),(1307,2629947),(1308,132506923630800),(1309,1121523864993988761),(1311,132506923581642),(1314,1950076232918024206),(1315,3514721),(1316,2892097),(1317,63228026216474),(1318,9187496482084272898162),(1319,136904365981810),(1321,136904768684146),(1322,1058473471284396146),(1323,2580767),(1324,8855301948774091194429),(1325,109412029908202684592807978),(1326,864771402066083904),(1327,292766964819165209),(1329,8634058125027579117706),(1330,1639371844329545772),(1331,11843327641718031310870),(1332,517973337956999210),(1333,1085497268071800977),(1334,16926990787607296603275286),(1335,1117012560395837527),(1336,1585333594590093344),(1337,10551893412126692425745),(1338,11437373169657520111647),(1341,111230030553349177867632670),(1342,108203325485551235583762470),(1343,986406530122899655),(1344,1117010367546597430),(1347,3514655),(1348,1121530462063755417),(1349,113812741693455),(1350,9150670557827942711496),(1351,579425458704555253046377447483),(1352,8855364999164310536224),(1353,517946396499173398),(1354,1053929184693141537),(1355,3416411),(1357,968388282987126926),(1358,517963990832963606),(1359,104576326557677773400432651),(1360,1098993768202395762),(1362,23624097824),(1365,1085494517279613073),(1367,13208413754460270542886),(1368,1035947225669755014),(1369,8670956116774760267930),(1370,8633787858466026315806),(1372,12618090908207934595091),(1373,118211795427475),(1374,132505111175335),(1376,132505849700497),(1379,8855414550312466382990),(1380,284752505349182113926925770781),(1383,1040445877024596103),(1384,7084382987553988771984),(1385,65289669010057027776749704),(1389,9150404801458388541468),(1391,28723126303),(1395,1044962122311000233),(1397,1058466322848465038),(1398,8892393606303452627088),(1402,132506923581610),(1407,1794248),(1412,11585073225236054728730),(1413,86441406191729420733243409),(1414,7584022607),(1417,1058466323049865370),(1418,711652309847171095),(1420,972895730905194646),(1421,14161641672),(1423,3449191),(1426,968390482010407111),(1428,11437499272096421175334),(1431,9187577558973267247304),(1432,4219253764885110406635521900691482),(1435,1085462078800461854),(1437,1058466322915647686),(1442,120410617782426),(1443,10551929440923711389721),(1446,12322934004626561294410),(1452,7505387856700126030729720984199195),(1455,1121528813870252208),(1456,113813010128967),(1457,2028466291749516060052333485178886),(1464,9150670554528199868616),(1466,136905641001160),(1468,129207784562893),(1472,26296202859679909463449626),(1474,1040451924674601159),(1475,1657386792527921231),(1481,7600896314770914394139),(1482,13208413754460270772294),(1483,1638557),(1485,11437373169657520209951),(1489,8855274911783164182555),(1491,13208386729564038815782),(1496,1121530463808970968),(1498,1058466322848104590),(1499,136904835915995),(1510,65289927079803932852248712),(1513,1040455773166624934),(1516,103915124400186),(1523,810742502202261534),(1525,864790096045736000),(1529,118761685827607),(1531,1666466560019808338),(1539,1044962122311327951),(1544,1819518574713471015),(1548,13355924648408021327914),(1550,119861130453138),(1551,129207784300717),(1554,1085496717980942542),(1555,1085496717242679497),(1556,901329760518984575619112189995),(1558,132506923630768),(1565,2028466291749516073564784185065478),(1568,1121523315976626377),(1571,124806650757288),(1576,972895730301067417),(1577,1085494518957662409),(1578,136903896277207),(1583,129207784661197),(1586,136354139668508),(1594,1085494518957695191),(1600,132506923507913),(1601,136903225057464),(1603,1121523315976298665),(1604,11437499272096421175318),(1605,1053941280395296874),(1608,118761684885527),(1610,14698479773),(1614,136903694655641),(1615,75264524642109965081100456),(1618,9187559539076260004040),(1620,1121523315238314134),(1621,136901546647641),(1626,136903762043084),(1628,75264524642109967430238414),(1629,136903761952921),(1634,1558295504352665629),(1636,136904768413877),(1637,30225285546889652440727562),(1640,9187311814154826997899),(1642,75263602025646816876478609),(1646,1288061931101593622),(1651,1058470171944280203),(1652,8670956117324985655441),(1653,114363102445583),(1654,252569993078367505851036745734),(1658,1121530463808970936),(1660,129206509478058),(1662,1085496717511073962),(1665,792729752825872427),(1666,12618469225971206258775),(1671,132505849536688),(1675,35738154893344),(1678,1121528813870317752),(1681,1085494517749383337),(1683,65288783476248604570755222),(1686,62870046285209169762017416),(1688,12987588791862953426976),(1691,13872496536164938293303),(1694,132506923270320),(1697,1121530463137374361),(1698,1080962878159519856),(1700,111829881506892948957519927),(1702,70728027219221609805037674),(1707,12618550336945597931607),(1708,1121528813870252237),(1710,856725236208822013031818412063),(1714,1117024663345430617),(1716,105563317084191),(1718,7084400999203316408384),(1722,1116994972370542650),(1726,284753715345052498618726211606),(1729,596757829619378413292138127536),(1730,1117010367815032890),(1733,1080949682140225564),(1735,981871590654828571),(1737,12322934004626561294350),(1738,105563720712225),(1740,55616380669045303061651592),(1741,86321931624585),(1742,1080964523399585825),(1745,56825306493165181198278796),(1747,927847086958428193),(1748,1035933478015516705),(1749,7084261373319203307553),(1757,159),(1763,118761685377159),(1766,3357676749022323531798),(1770,981890282486972449),(1772,1053947876525031457),(1779,70728027169676516144496746),(1784,1080983771161509969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee425289ef0dc1 0x26c44a285a71152 0x48c4c288c9022a 0x6742d38a588187) (w 0xefc4d8892f12b2 0x24bc09180c3130a 0xefc061412380fa 0x169c0ad81228187)) (q (w 0x1f4061831512b2 0x3594227407d925e 0xba40c081250fb6 0x25646ce851100fa) (w 0xe2203ec07d0776 0x1ac43fe86450dda 0x167403e80071036 0x30e00581810a22))) (q (q (w 0x173c1c4824d068d 0x30c4d486af0dda 0x113403e881b0d62 0x60400580070b3a) (w 0x127c2c7407d8a22 0x86438740c38d0a 0x4545cd83251822 0x2e8c118412380fe)) (q (w 0x2ed41b18b3a824b 0x169c1de8124826f 0x7c03e80c71b76 0x49608d8a1080fb) (w 0x1f600f83c300f9 0x197c0a6c4bf0b65 0x59404180c30e22 0x30e03f858d07ae)))) (q (q (q (w 0x56e0ea802712b1 0x60666e8a570195 0x61e1ae83571a89 0x1f3a0ceca6711c1) (w 0xcf40eb41f39b36 0x1a2416b83288463 0x30a460c4283928a 0x373416e42e988aa)) (q (w 0x1f6c17a822b09d6 0x9ac16683d907ba 0x351453a8b8112b2 0x1d3c64e833506c2) (w 0x4544cd88f7119e 0x1ce43be873d0e2a 0x9042ac85631056 0x264441587390fae))) (q (q (w 0x1f4063815b130a 0x36ec46481db125e 0x56e1d881f0818f 0xb7639c87d70481) (w 0x219c0e983639056 0xb9436283128773 0xee40ad83a91a8a 0x35942d788a901e6)) (q (w 0x24bc03e8991018e 0x36ec464898503b6 0xf8c06e871882b7 0x8340f783ad0086) (w 0x7b4079800702b6 0x31c6b285af1152 0x76c497807d1322 0x10e6dd88c9130a))))) (q (q (q (q (w 0x68c06e8d9b1409 0x74c43382bb00e2 0xd740c383a906c6 0x22a407981ed0086) (w 0x26440638d650b5e 0x26140ed892f00fa 0xd8a021cdbb1192 0x56e497895903aa)) (q (w 0x10c44381cf06c5 0x26140638d6502b6 0x76c4978dbb1192 0x31e16e81ae8087) (w 0x15440c3c5ab13cd 0x221c021850f0236 0x23240e588a9039e 0x15420f6c44f1b76))) (q (q (w 0x15644e7820d8236 0x7b6021850f03da 0x143c2ac80df0aa1 0x31a06fc1ed0086) (w 0x83216ec1cf020a 0x37c16e88870afa 0x24bc021850f03da 0x10e6dd88c903b6)) (q (w 0xa06fc50f0fe1 0x1fc387400380fe 0x83603f871083db 0x1d7a16ec07f0f25) (w 0x1fc3ca42e580fe 0xd8e03f874a86bb 0x1c1a1d4c07f0e05 0x1fc50343ad80fe)))) (q (q (q (w 0xef603f89f88773 0x135a1ecc07f0b01 0x1fc01a43e780fe 0xbc603f82f0806b) (w 0x6b21f4c07f0c49 0x1fc00a41ad80fe 0xa5603f8294802b 0x197a1f5c07f0ae5)) (q (w 0x1fc2e343ed80fe 0xfde03f870887e3 0x1622204c07f0c11 0x1fc04c442380fe) (w 0x143c17587e280ff 0x1f8a022c7f7008a 0xdb44734099813a 0xce1e1803285d7))) (q (q (w 0x30721b6c1a51195 0x72c1f8408b8116 0xf0e0a9865c8397 0x27423689c515fd) (w 0x24d437a891e813b 0x24bc160885287e3 0x2ac44e184b4884b 0x27604e801e885f)) (q (w 0x183425e87390671 0x127c1aa4137826e 0xc0413984ae8673 0x1d1c48081030986) (w 0x10f60ea89b309fa 0x2e9a21fc3a905c9 0xa5c13141dd83ba 0x1b62131c4d90cc6)))))) (q (q (q (q (q (w 0xf7a14bc33f0c16 0xf2c46443df88b2 0x25141c6870b07b2 0xde21e5c8f71336) (w 0x1632028c37700a2 0xa2a18cc7330632 0x17441c78a0306d6 0x90c29f85250206)) (q (w 0x23dc4cd89a90b92 0xcf4082828286f3 0x110e3fb88e68883 0xb5c1418b8101fa) (w 0x1bea224c689128a 0x1a94033838f009a 0xcdc19d82d70e66 0x94423a81ac8897))) (q (q (w 0x1a94033877d01b2 0xde4229c8bf0092 0x26a447b899b1346 0x25e4229829488b3) (w 0x23dc4cd8459075e 0x345a229c5df1352 0x221c4c88453071e 0x239c14181110882)) (q (w 0x251416b86891702 0x73c52382408883 0x294c467862c88a7 0x11961d4870a88c7) (w 0x921dac2b90769 0x75445b44138826 0x286c29e446d926a 0x6f4497446f8806)))) (q (q (q (w 0xbe421a8612837b 0x1f5c1ed83dd076e 0x41419443b78efa 0x1341fb43438686) (w 0xd0e16b834288eb 0x11de5848a370311 0x13c278856d087d 0x3314120832b08fa)) (q (w 0x1f4452381b10ace 0x116c106432b950e 0xb2c00b84f906ba 0xbcc2c681950cb2) (w 0x55629e87d102aa 0x94a162c2c51a45 0x20c2129c1b10106 0x5a449a42f38aea))) (q (q (w 0xeb408c447992a2 0x113c2b482e48233 0x14f4543810907b2 0x2a1c261825288fb) (w 0xaaa129c53d0fa2 0x28ac1c6838f0456 0xc2a247c1890b92 0x2e5a185c11f0072)) (q (w 0x15d422f4491863a 0xf8c15a801e88bf 0x125e1cb88f8856b 0x72224fc57d1939) (w 0x2032018c7f70062 0x124c4f344a5917e 0x143c55044938d2e 0x2420c8ad2895b))))) (q (q (q (q (w 0x26039807107f6 0x70c01c8dc70179 0x36546dd80270666 0x242257cdbb004e) (w 0x3e400440919b76 0xe4185814b028a 0x12bc048811f0666 0x1db46dd80270386)) (q (w 0x7a004cdbb004e 0x70c01c80bd011e 0xccc3b689e700e6 0x36546dd8009004e) (w 0xcca004cdbb004e 0x52e6dd808f804e 0x9c0a580391b29 0x24c1fd414b9b76))) (q (q (w 0x285400384a713ea 0x70c08f814501f2 0xccc3b68d950296 0x1e00480271b76) (w 0x1e00389c30011 0x36ec004c0270dd1 0x47e50a84b68127 0x2f320a2c5590391)) (q (w 0x2e5c3b6414b9b36 0xc2e0138dbb086e 0x153221bc1db02b9 0x22c2a644af8a46) (w 0x12bc049830b1386 0x1552045c30b1386 0xc2c4e1808b0236 0x22e0138dbb1b2a)))) (q (q (q (w 0x102185c3cf07e1 0x36ec01644af8126 0x28542d4876c896b 0x9c0458dbb0666) (w 0x12fe04b801e8117 0x30455d807307f5 0x70c3f7828d1b56 0x25c013876d000e)) (q (w 0x1b46d544c3811e 0xb7c51a83fb0a1e 0x194c3248dd90ba2 0x130c14e829f0cfe) (w 0x2e5410a85cf078e 0xcc0da8607155e 0x1c04b84b907fa 0x149458f88bf101a))) (q (q (w 0x36a40ab808b011e 0xf32019c0271b76 0x1b60138dbb03b6 0x1b216fc50f0aa1) (w 0x1f4c6d540338066 0xcc1fa803d144e 0x1c01381c30eda 0xce6dd808b011e)) (q (w 0x23c00f80970465 0x36546dd80330116 0xd72019cdbb004e 0x1a8c35b86b50e26) (w 0x31440ae82d7065a 0x195c5ca83fd07fe 0x181c4e085d10caa 0x1b62f28525163e))))))) (q (q (q (q (q (q (w 0xe04234814b1b55 0x1db400381c30c8e 0x18e2047c0270666 0x1b62e8845500da) (w 0x37640478653170d 0x37542ee860700da 0x1fec45f880d02ae 0x369c6d482ff1032)) (q (w 0xcc048802708da 0x9c0da80931b76 0x1db401681871b76 0x12bc0488dbb004e) (w 0x366c51340338066 0xccc3b68d950386 0x36ac08d82de80db 0x15f4003804100da))) (q (q (w 0x2e5a036c0271b2a 0x1b4013876d0b6e 0xcd4549815c811f 0x1f9c37380fd0242) (w 0xf443987d3084e 0x23c0f081e707ea 0xccc3b6800700da 0x9c0e18d950afa)) (q (w 0x36ec045846d0126 0x2e5a019c033004e 0x1db4020806d8c22 0xcc0e480270126) (w 0xab400f40339b76 0xcc0c3876c8117 0x36ec6ca80271b76 0x1846964033804e)))) (q (q (q (w 0x32546d5803d1372 0x142c41a8b45024a 0x365400381c302fe 0xcc01383330eda) (w 0x23e1d08040807b 0x206c0bb80f301bd 0x365401980071b56 0x23a048c0270eda)) (q (w 0x9c0488333007a 0x23e013876d0b52 0x1c034823b0081 0x1ac0bd803d0016) (w 0x1db401983330122 0xe7c0d14069804e 0x2854020409381ee 0x2f411f89fd01f2))) (q (q (w 0x17c006803b00b2 0x1ac049803d04b2 0x1db4048817b0666 0x70c01980271b2a) (w 0x285407c89fc80b3 0x2f405d8473047e 0x2c9402d405f8076 0x68c037804101f2)) (q (w 0x18402f800d0746 0x23c049805900d2 0xf4048817b00d6 0x1db46ca80330386) (w 0xe22006c0270666 0x96401ec3c105de 0xe8c2748dab02f6 0x1c0e1821100e2))))) (q (q (q (q (w 0xccc3b68d950066 0xf202cc00d004e 0xe9c0e180330126 0x1db40bd800b001a) (w 0x3601980271b2a 0xcc006825d003d 0x1f3411f8a04801b 0x3cc049800f0076)) (q (w 0x346d581770236 0x365401980070386 0x16401383330eda 0x3c17082ae801b) (w 0x3cc18e803b07f6 0x279c3e981770236 0x3403580731b56 0x36543b6833300b2))) (q (q (w 0xcc00380270386 0x221a003c033078a 0x28ec2ac887d0dfa 0x3619a80070dce) (w 0x3e2aa85450aad 0x14567842113b5 0xce6dd8dd8800b 0xa60148de7025d)) (q (w 0xad201dc3b10065 0x70c0388c8b06ae 0xf6019803b03e2 0x12e2014c0290279) (w 0x2d4463842f0402 0xa40a183bf0072 0xa603283bb125a 0x2240a38d4d025d)))) (q (q (q (w 0x25da02cc1ef0776 0x15644e18029161a 0x3dc4d48da300b2 0x7bc1f18c8b058e) (w 0xec0f880070386 0x15ba014c03d0066 0x208a02cc9c30282 0x16e060819900ba)) (q (w 0x28cc08a8c890d5d 0x5cc0bd88c71286 0x101202ec335125a 0x1744118039064e) (w 0x3644ef86d90d66 0x12f41a987e10fb2 0x368c289805900b6 0xcd401e83bb0386))) (q (q (w 0xc241b089ad0ac2 0xd5c64582bb000e 0xcc01d81f10052 0x25dc58689a88073) (w 0x4fc0628a150b86 0x158415d803901f2 0xd841ab89ad1916 0x1c18481c30052)) (q (w 0xf4019803b03e2 0xaec02c84908053 0xe60f883571916 0x160c1898a9d0d81) (w 0x111c0a38c8b0ab2 0x263c08a803903de 0x5e407180dd118e 0xa40798da302e2)))))) (q (q (q (q (q (w 0x70c01d81f1007a 0xeec49680070612 0xefc46340298066 0xa444281cf0073) (w 0x74c01c40298066 0xa6019802910ca 0xcc01483bf1529 0x163464881948053)) (q (w 0x7b43ad82548067 0x1d0c47a847c8073 0xfb201dc8bf0fae 0x20c1de403d841a) (w 0x163c41c874680b3 0x19ec34989a880b7 0x12f414f86d70c0a 0x314c58d8a1080bb))) (q (q (w 0x17bc37889a10cd6 0x28ac191869b01fa 0x2c7c02480d90bbe 0x260c01389570a4a) (w 0x17e36786b30ac2 0x8ac20484cf0555 0x1adc0f289a900be 0x9cc2d9805d0d9e)) (q (w 0x255c4558d170716 0x266447980270ad2 0x22fc416877d062a 0x6c0c8405d8d9a) (w 0x2edc529405f8032 0x1960e2801e80c3 0x1a623c8a4b12a1 0x1ae475807f1319)))) (q (q (q (w 0x52037c7b71329 0x12f44f040718096 0x1fe1c783da80e7 0xce2044c169018d) (w 0x163c29e83d70ece 0x8342fc80f0811f 0xa5c1af40919876 0x24e4ef87150f76)) (q (w 0x1cb4543877d00e1 0x22fc2c683d711f6 0x262c4a889270a7a 0x59c00a407191d6) (w 0x2864397833d168e 0x24d446b893f0f0e 0x1edc6be87c1123a 0x1df400a40b5820e))) (q (q (w 0x1d840b2872d150e 0xb5c64483290ed2 0x2544493893d067a 0x41c05a88eb1316) (w 0x25641da8b5e802b 0x86c0f68754816b 0xb5c279893c8177 0x3061e88800817b)) (q (w 0xae442540c59912 0x12f412d84c916be 0x59450940c7917a 0x86c3a983ad0102) (w 0xb5c64483250682 0x349a06ec04901b2 0x1e040ec40df86b6 0x1eec049806e81c7))))) (q (q (q (q (w 0x2542037c7bb0b9a 0x35f4037899501c6 0x2ca2037c2eb022a 0x38e30286db13e6) (w 0x218a078c1150371 0x16e2079c92b1616 0x30a07bc8530f42 0x3dc08a89bf10c2)) (q (w 0x1eac58f830f01e6 0x14f42928161150e 0x1cec46440f391e2 0x3de45c88cd0f46) (w 0x35f207cc2c107ed 0x44c1064107822a 0xbb432c83ed021a 0x1854466411b889e))) (q (q (w 0x239c2b08d8514de 0x49619a81d08243 0xddc1ea81a91171 0x19a097c2d70d4a) (w 0x2474485811b153e 0x20640fc853d0fa2 0xbb208dc4f30a3e 0x49c0fc811b022a)) (q (w 0xfc279851f1032 0x4f654081748237 0x225209fc82b0aa5 0x24a4469891d0396) (w 0x239c2c6811512fe 0xcfc06a414186da 0x35649388a1132a 0x16ca0a1c561089d)))) (q (q (q (w 0xae4122414793fe 0x45405789228297 0x59e241831e815f 0x249a0b8c55900c1) (w 0x234c48e88950396 0x127416541739252 0xd2c0eb41758b66 0x2a1c0ba81b082ef)) (q (w 0xbfc29e8a9702f7 0x5fe1b681a50eda 0x22843c383910311 0x12449e8951132a) (w 0x6943b6817302fe 0x83c164417f83b6 0x34f44888a6b0d96 0x10fa0c3c6610d3e))) (q (q (w 0x16c1eb85690106 0x40c538829f08fa 0x24fc46b84d31292 0x5a40b1890b11ea) (w 0x2a1c0848a4708f2 0x29c423e41958a7a 0x23d449f8949123a 0x15420ccc53d148e)) (q (w 0x68e080892d0a82 0x6540bdc17b0a79 0x6a61e382ff152e 0x7a0dcc5590d15) (w 0x69401641a98352 0x105c5cb41a98352 0x3f44bf85590aaa 0xcfc14f819700b6)))))))) (q (q (q (q (q (q (q (w 0x24f40ed89270b92 0x6946ea8951132a 0x239a0bfc17f0352 0x6a607e81150142) (w 0x248a0e2c079059d 0x72e4a6897d03b2 0x724640884101d9 0x17a40e5811b039f)) (q (w 0x76c024878702fe 0x8ac12881ac8397 0x1a945948111071e 0x1d0c03384770b92) (w 0x25f44bb89230252 0x25cc47189390f32 0x12406c81a5129a 0x15640758d8283a7))) (q (q (w 0x17a408d81c90472 0x76c0e581d30bbe 0x51447340eb82fe 0x1d0c0e28066828b) (w 0x1eec68284b2838b 0x1f2c39e844d097a 0x13cc0b48a21012a 0xa443b98b96812b)) (q (w 0x61e33082a1030e 0x9a20e5cb310971 0x7b4064842b071e 0x1ec3c380c98752) (w 0x138418888530fc2 0x25403c81cb097a 0x24a4469810d0226 0x5a42b081071afa)))) (q (q (q (w 0x105c012409589e6 0x2e5c4738223145a 0x65c07e81150b52 0x76c4918129043e) (w 0x5fc49c894d01d6 0xd444228412804b 0x504083c5a9172e 0x3ac01281db045e)) (q (w 0x1bc53788e6804b 0x24f40bf8971039e 0x1be01281db124e 0x301c2ac821501c5) (w 0x92a071c1c917a6 0x29bc69b83110866 0xe3c4ca833f11d6 0x1df4416818907ba))) (q (q (w 0x2e6c3b48761148e 0x1bc2ef80e311ce 0x5fc4b886730bd2 0xb5c4a88995067e) (w 0x9449e81db124e 0x239c08380d480df 0x24f40bf8971045e 0x1bc01281db12a2)) (q (w 0x792012c1a5005a 0x66468b84a905a2 0x134c4a285690b92 0x2a4449c8949123a) (w 0x1c2a037c93f11ae 0xe3402682a707b2 0xa540338743071e 0x26c416b87330a86))))) (q (q (q (q (w 0x5a44cf88ff1266 0xec2b6844e81ab 0x24bc47b899b0077 0x16ca075c02501aa) (w 0x3ae0758107898e 0x2394473855900d9 0x4a423b81df0e76 0x3ac4bc897d1246)) (q (w 0x940ed806f02d2 0x25c4083899080db 0x1b6012806d00df 0x3ae15484d506fd) (w 0x4362ac81c91b09 0x19a0bfc0790f95 0x25143d2844900f2 0x76c0368025125e))) (q (q (w 0x2524269873a8397 0x7242ac81c5039f 0x1b424c85e90236 0x73a0e2c1cb03b6) (w 0x51439d41cb821a 0x264449381df067e 0x1b401281c5132a 0x247a036c1d503b6)) (q (w 0x236c4a681db0076 0x51649a895112a6 0x71603380790061 0x75e24c85e90236) (w 0x724018855902fd 0xd0c0eb887882ff 0x11e44a881db123e 0xf3a0ebc145126a)))) (q (q (q (w 0x158454e41e180da 0x57408a80070612 0x75c003830903c2 0x1b6036895112ba) (w 0x76c0ebc03b125d 0x266c47b894512f2 0x78601289b11322 0x79e26383b70d05)) (q (w 0x7820f7c2d906b9 0x16ec1fb41f1820e 0x42c3d887d112ee 0x14f40e880170352) (w 0x25cc03387430cb2 0x15b42b4893911c6 0x248c09481df0e76 0x6940f8879912fa))) (q (q (w 0x1bc03681e103b6 0xeac0e441e1804a 0xe94005812c83e3 0x25c00287f70062) (w 0x940e58944800b 0x3592005c1db03c2 0x6a400880890142 0x94021892f136a)) (q (w 0x1b42ec81db03c2 0x1d0a018c00b02d2 0x1b40ed89330352 0x366c6cc40a18016) (w 0x5cc07580fd11fa 0xcfc19a88bf0e86 0x76c19f88d505f6 0x88405080310016)))))) (q (q (q (q (q (w 0x1b42ec81e104be 0x72e540873a825b 0xb3452a89df0405 0x1c7c5c082150e7a) (w 0x17640e581a914da 0x7a0d4c8e702d2 0x2840f881a9025a 0x942ec800b0062)) (q (w 0xc60ed81e100da 0x2b1c07e80a30089 0x10742ac80050112 0x1600f81a50392) (w 0x144738d6502b5 0x76c0f0806d004a 0x1600581690062 0x1e407e81150885))) (q (q (w 0x24cc018c0670e86 0x1cec0e282fa808b 0x239a036c1c90ab2 0x11403680898c2a) (w 0x2c0ed81e1000a 0x2e0518098800b 0x1fda022c1df11cd 0x3f44bf885f012e)) (q (w 0xcfc0cb81d1003e 0x24f44ca8991124e 0x940f081db000a 0x140a2895c800b) (w 0x26600283ce80db 0x1b404c8031123d 0x160028951126a 0x15841a9403183aa)))) (q (q (q (w 0xc2445f87d7098e 0x944ac894d000e 0x96002803112ba 0x1e425c84bd06a5) (w 0x57408a8a130402 0x22fc3eb8561079e 0x257401280070612 0x16002803108f2)) (q (w 0x23f2012cd0f1a79 0xc608181290f36 0x1984576829f03b6 0x6e2036c0050b46) (w 0x14f42c78a190f56 0x249457f40998092 0x1b603680050cc2 0x24e426385cb1291))) (q (q (w 0x4b603680a1928a 0x345a0a2c80d03cd 0x206406085d3071a 0xbfc15182a70e36) (w 0x26c416b82950092 0x56e4cf88ff1266 0x5760d285a71745 0x57423b85a7033d)) (q (w 0x18cc0ad8005125e 0x1b40ed81070bd2 0x169c44e415b825a 0xb5c3b780cb02bb) (w 0x6242d388e4833f 0xf1c491819f0efa 0x140ad897d003e 0xa9c0b3412d825a))))) (q (q (q (q (w 0x120adc38f071a 0x36142c7419f81ae 0x131c00f83c7014a 0x4b4002806d128a) (w 0x20404181ac814b 0xa541eb82a3054e 0x1df403f81448353 0x24cc0d489b080ff)) (q (w 0x23a0a2c99f11fe 0x2cc47381450ac2 0x239c05780050bb2 0x1403681db0166) (w 0x1b6052812d0bb2 0x76c49180b30089 0x1b44be819f12f2 0x116002812d0bb2))) (q (q (w 0x1b603c84eb026d 0x32540bc837b0b3a 0x239c08a8181115a 0x7c17b880b01da) (w 0x11ac4a4893305ae 0x45404940a5813a 0x24142458afe8127 0x24c48e85a7112a)) (q (w 0x1b843f087d91432 0x11ac07688e70ac2 0x1402281db014a 0x8840e381fe8127) (w 0x24c2ec89d701fe 0x14022846b013a 0x19341468698808b 0x24e002866115fe)))) (q (q (q (w 0x7a052c14311cd 0x143452e40938126 0x279c4fd82750aa2 0x11c41e781a7014a) (w 0x140d2809308ce 0x1406b804512ba 0x20bc2e5895c8127 0x5fa049c0450126)) (q (w 0x15ec55984bd029e 0x11ac0e4841d0e52 0x1ffc5b085be81af 0x158408a81e9029e) (w 0x247c0d380d711ce 0x1144ae81a503b6 0x35e002809308d6 0x4cc17b898714b9))) (q (q (w 0x35c2ec802b01fe 0x114049846b013a 0xcd40814045800a 0x58404180dc8127) (w 0x1db42d3800481af 0x11602281a501bb 0x113c57f8c531b09 0x212445640ed8bbe)) (q (w 0x2a1c22786e11502 0x239c45f853d0fae 0x177c0768c75025b 0x3b60ed8005008a) (w 0x22b444e80d71129 0x33742c683d703f2 0x15542a680fd09d6 0x14941b5853d150e))))))) (q (q (q (q (q (q (w 0x1f5c1208559072e 0x3b405088bf025a 0x169c00285e903b6 0x140d286e9000a) (w 0x22b416b80ca81af 0x262076c9491266 0xd2415540998992 0x178c2f28b86825b)) (q (w 0x5160ad8188826f 0x202a0adc7e912b1 0xc9411080fd13d2 0x2f4c30d8215005e) (w 0xbe499809d180e 0xe3c0bcc24f06ed 0x59400c833b035a 0x3c4415860d1736))) (q (q (w 0x1c5438d802f11ce 0x149402482d7150e 0x26b40ed89330a7a 0x144cf88ff1292) (w 0x1702017c0450bbe 0x13f43a382730d6e 0x134c2c785c90312 0x17a446b810d123a)) (q (w 0x40419f80e2821b 0x4342ef80a50392 0xbc024878703b6 0xbe06b80450ce6) (w 0x1c6c086c5a701d9 0x76c0a1817f8092 0x1401781bb11ce 0x75406b80450bbe)))) (q (q (q (w 0x279c25e87ec805f 0x38c2ac816d0b1e 0x80467540e38392 0xb0c2b0860d097a) (w 0x12450c80e311ce 0x35c02285df000a 0xbc48f895d126a 0x694374802f079e)) (q (w 0xc64152402f800a 0x22fc3be81530722 0x2bfa071cc6501af 0x38c002416d9556) (w 0x24cc4a481a502ae 0x35c49940e383b6 0x273457f418198ca 0x172404c829f10aa))) (q (q (w 0x10f20cfc91d1272 0x134c0cf88e71b0a 0x38c2f488d71272 0x67e339800503b6) (w 0x169c21d849310d9 0xa7c07e81050716 0x17240cb890101ae 0x6ca0d3c075067e)) (q (w 0x69c05241b98222 0xbc07181db033e 0x454103419f800a 0x73c2ac8496834f) (w 0x24e44a284c7106e 0x67c0ed802f000a 0x1cec2d383e48377 0x1a5c4ee8559029e))))) (q (q (q (q (w 0x1d419f819701fa 0x239c0d3813c838b 0xbc00281bb038a 0x7540cf81db01c6) (w 0x29409d81c8805f 0x75401780e3027b 0xf32071c3cf005f 0x1642c6416d82da)) (q (w 0x42c106405987ae 0x56a0cfc0590222 0x69404c885702da 0x56e45f87d7129a) (w 0x239c2b08115011d 0x23e4a6891f02b6 0x38c047816d0665 0xbc4ae8005034a))) (q (q (w 0x56c586895882b7 0x23c00383090ac2 0x38c4ae8005129a 0x4f44ae4005805e) (w 0x69406e8005005e 0xbe04b8372800b 0x23e02580d307ed 0x34e49e8d5d1271)) (q (w 0x5ea06ec1db1239 0x76c49389231216 0x287a071c53d0fa2 0xf0a09ec5dd078e) (w 0x29cc096415b8722 0xa941c9815b04da 0x1df444a86d302a6 0x1c6c29e8a87117e)))) (q (q (q (w 0x24cc49489230092 0x3740ed85a711a6 0xc2071c67301c6 0xc54012829f0572) (w 0x17746128a1f01c6 0x228c01d4031800a 0x35c47281f71142 0x34c0768b090d4a)) (q (w 0x14f43e8831506da 0x1de201dc0490e36 0x296c19684a904da 0x26ac0cc85c90312) (w 0x25244a184d31282 0x24f449f88d71272 0x2c7c45f877d062a 0x1417f87fb0a4a))) (q (q (w 0x5ea01dc03b0326 0x34e29e87d102d2 0x262c4ca879b091d 0x22fc3be80d311d6) (w 0x4b616b85250e2a 0xec09681d312e1 0x23d416e412d862a 0x1a8a0b6c395040a)) (q (w 0x6661cc86b705ea 0xcb4139856902da 0x17240c48a71089e 0x24e44a489411356) (w 0x1f5c3be893f11ae 0x14941b58b1f117e 0xf7c085846482db 0xe341c782170432)))))) (q (q (q (q (q (w 0x62451585d1032e 0x229c44788a315b6 0x1df418a80ed114a 0x1c6c2928715117e) (w 0x227406b82d70092 0x4b40b680d70b4e 0x38c01882ff0ff6 0xb2a018c673000a)) (q (w 0xa82071c93d06da 0x1f2407180ed851a 0x4f448e81d90efa 0x113450f8af51292) (w 0x142ee8a3f08d6 0xe440af40e38062 0x11ac3378b96825b 0x177405b857f147e))) (q (q (w 0x2dc04a88e6816f 0x24cc493812d112a 0x11ac2268af5049a 0x25609e85dd147e) (w 0x7644ca812d1159 0xdb41be876f0efa 0x38c04a82d701da 0x28fc126844d08d6)) (q (w 0x142ee8a1f15ea 0x55444b40958062 0x2de49e88d7127e 0x15b405b81930331) (w 0xa7c139805b0ad2 0x134c2e4832d0312 0x235c49f81db123a 0x1e1c4d589411286)))) (q (q (q (w 0xdac58f89490092 0x2de00280950a4a 0x1134071c3f315fd 0x361421d86530c72) (w 0x624227829f0716 0x2dc0ed891d0b92 0x12417f87870ff6 0x144a489431356)) (q (w 0xbc205bc0950062 0x5c1a3863901a2 0xfaa076c74300ce 0x48421184350a66) (w 0xff42c785170bda 0x12dc25d84bd06a2 0x1fec076844d08b6 0x196403c8017163e))) (q (q (w 0x1d0c2e8852505fe 0x269c4d6816900ce 0x6944cf88ff132a 0x172a090c673000a) (w 0x113425b812d897a 0xbfc32c87fb01da 0x24b44d7838500f2 0x4840ed89271216)) (q (w 0xc43398005034a 0x7a076c0b7012a 0x4f635280791a06 0x6820aac16900ce) (w 0x26340ac85d10d9e 0x8542ac805d02aa 0x454515805b11ce 0x2c7c1b5829f01fa))))) (q (q (q (q (w 0x14942e481970e2a 0x14090833f05ae 0x2dc07680950062 0x3b60a98c6480b7) (w 0x12438d891b0219 0x4860ed892c821b 0x26bc2a784eb16b1 0x6cc07e81db0202)) (q (w 0xd4453f84b900f2 0xdac29e8a870dbe 0xb6c08c41558a4a 0x94426080cb02ee) (w 0x5c0ed89af068e 0x14cc0aa858d0362 0x14f454388bf0efa 0x32e14480490e36))) (q (q (w 0x32c08cc6e111cd 0x32e09088bf0fae 0x32c22680e30231 0x21c2065c8bf0fae) (w 0x113431c863d04a2 0x42c473865301c6 0x74115843b00ba 0xe3c22781971736)) (q (w 0x28ac14f838b071a 0xb5c2e48189067e 0x1df438a87fb0196 0x1445f852505fe) (w 0x25405b805b021a 0x1adc0f240318062 0x17240c48a090ad2 0x16e48e84d3039e)))) (q (q (q (w 0x22fc3be882d03b6 0x24fc46b8949128a 0x248a04ac031000a 0x7c1e380b79a62) (w 0x32e45f87d70062 0x3564ca80d512f9 0x1a241f381370e15 0x1a92071c1a50f32)) (q (w 0x8ac07181b10e1a 0xe3c10a81f5003a 0x28ac14f8197071a 0x3542e4833f0312) (w 0x32c18a82d7003e 0x22fc406877d0062 0x149438a853d150e 0x1341c780388197))) (q (q (w 0x24cc35286f50216 0x5a4033801703b6 0x69447f899513a6 0x159a06ac53d150e) (w 0x38e29e87d1009e 0x344390878d08b9 0x5c07183f7010a 0x19c3a1865901d6)) (q (w 0x234c493890b125e 0x262c38540e3917e 0x6c2086c16907ce 0x74115810d027a) (w 0xe341c7821503ea 0x624515829f032e 0x38c16b85c9067e 0x22fc3be80d503b6))))))))) (q (q (q (q (q (q (q (q (w 0x149438a853d150e 0x18cc01880cb0932 0x2040d8401d812a 0xe3438583d907ce) (w 0xa8c15381111a2e 0x24cc14a81a90182 0x267c4be801f078e 0x2a1c4d8894911fe)) (q (w 0x256024871b0a7a 0x93435283c71265 0x3fc235865101da 0x18cc2ee8949012a) (w 0x35601880a0812b 0x19f442a84bd19d1 0x6fa071c80d01d6 0x22fc07141218552))) (q (q (w 0x3fc23586470ca6 0x25144a0860701aa 0xc400e80950bba 0x5941e540d5800a) (w 0x123c1c7821714e6 0x7c0c481971652 0x76c49787a5037a 0x25e447b899b1346)) (q (w 0x14f454388bf0efa 0x38e00285250e2a 0xa9c088838d19d9 0x6a40c48a2b0546) (w 0x23bc49582d70b92 0x22fc3be8975132e 0x79209ec5250e2a 0x62439d838d0ad2)))) (q (q (q (w 0x25cc49181290b92 0x4f430389c10fd2 0x254071801f078e 0x1f5c3be8031003a) (w 0x3542928b1f117e 0xdec57f40e3800a 0x2e03e800b02ab 0x57e2ee83c701fd)) (q (w 0x1a9404b814f1769 0x362a0b6c92b10c6 0x12f406d80970b4e 0x57c0b686070cfa) (w 0x9340ad800b01d6 0x11ac32386510ca6 0x22fc40680e301fe 0x7404a85dd01aa))) (q (q (w 0x2472005c0050062 0x76c065800b0076 0x252402d8944803b 0x20b43be893f11ae) (w 0x28040d6403b917e 0x1a94127825107ee 0x5a403381110216 0x26544d689d31266)) (q (w 0x1df40d2899f11fe 0x16e29e8a87117e 0x2563d28441125d 0x11c22680d107ed) (w 0x1e424c8a630976 0xe145ca805f07fa 0x24ac4698927135e 0x149458f81a5125a))))) (q (q (q (q (w 0xec02d809501d6 0x22fc00e849903b6 0x32e01880050016 0x1a940d8825107ed) (w 0x444085805d021a 0xa9c39d838d03ea 0x62451583210546 0x32c16b85c9067e)) (q (w 0xec02d809501d6 0x1df400e849903b6 0x1c5429e8a87117e 0x14018800b0a4a) (w 0x26c43f4897c803b 0xf2a01dc8bf0fae 0x345c19683df071e 0x1e9449785d1032e))) (q (q (w 0x2c7c4bc89a31352 0x7c17f87fb0a4a 0x1fa4491405b800a 0x68204ac8bf0fae) (w 0x3f42ac805d0ba2 0xc8402ec73b11ce 0x25416b833f03be 0xec02d813d0c0e)) (q (w 0x2c7c38a81db0142 0xc4005852506d6 0x1e24205403b800a 0x15b401082a30602) (w 0x17240c481df1412 0x73c2f88a7d065a 0x25044d5891d09a6 0x235c4a48943128a)))) (q (q (q (w 0x22fc416877d127e 0x512010c525163e 0x24ac16b85c9067e 0x1df44d1899711de) (w 0x16e2928715117e 0x28c07e89e311cd 0x1f8c00f81971736 0x1f43d281bd125e)) (q (w 0x25604e85250e2a 0xff409686d5003d 0x3ac42989af172a 0x149458f805b117e) (w 0x1740cb40a1800a 0x28416b833f03be 0x5fc02d80950c0e 0xec24c81db0042))) (q (q (w 0x2c292836b163e 0x2e00e80050062 0xd1a00ec3e70e15 0x66c1b7863b08fe) (w 0xe3c38988091052 0x86292836b071a 0xc612782770c75 0x8411a822b03b9)) (q (w 0xee2e88d170206 0xd1c00b804f03d9 0xdc41b7858d0362 0x814414819b05b6) (w 0x2a1c1c6838f0e26 0x13e292836b0a7a 0x16e57a828d1a79 0x9444c82b31ad9)))))) (q (q (q (q (q (w 0xe2c32e847902a6 0x2bd43c1824d00b6 0x2c49a85dd143e 0xf1c5474025800a) (w 0x7c49a844f0da2 0x14005895d004a 0x33c16983e880b7 0x201a02ec58d0e66)) (q (w 0x10c4532856905ba 0x2562d9844f0902 0xf1c48f83d91911 0x1204218856905ca) (w 0x254c46d85b3089e 0x24d400f85250e2a 0xbfc3fd863900aa 0x255c46e895514d2))) (q (q (w 0x2862d3889880ab 0x32e23c80a382a6 0x15404a893502d6 0x1c6c339895d12a6) (w 0x16c17f87fb0092 0x944ab800511ba 0x19c4a840258016 0x4b425c8b3b00f2)) (q (w 0x2c7c4ae82b107fa 0x3fa02ac94d0a4a 0x53c23c8bb5012e 0x11342b3895080b7) (w 0x6c403c84b701b6 0x12f426a885700b6 0x25630389350cfa 0x254423c849b0a85)))) (q (q (q (w 0x1924226846b049a 0x14f43e889350c8e 0x25c3298094812f 0x17743f4894d00aa) (w 0x25544ae8959126a 0x2a1c45f880d0fae 0x14012853d0fa2 0x32c49a40558016)) (q (w 0x25e3f4894c812b 0x99414e86b31225 0x24d4126836f003e 0x14240e640cb8716) (w 0x32c18540cf80f2 0x22fc3eb8097019e 0x17bc10a82b107fa 0x2c7c4aa89590c0e))) (q (q (w 0x2540d880790a4a 0x14f454388dd12ae 0x2c4ae802500aa 0x76406e400b800a) (w 0x2362012c8bf0efa 0x16a41d0878503e6 0x36146ba88551272 0x113c07587e90ab2)) (q (w 0x25241b680250d12 0x652012c8bf0fae 0x15649e893903b6 0x28d41fd80110535) (w 0x15646c287ad0b52 0x624227829f0716 0x1540ed891d0b92 0x1df44a4800b06da))))) (q (q (q (q (w 0x15600285db117e 0x624504830103c9 0x76c48e84d30b92 0x154344844f0ad2) (w 0x1df44a488d7127e 0x1401288bf105a 0x1560ed890a804b 0x44408682171455)) (q (w 0x65c139838d06e2 0x23ac2e4833f0312 0x1c5445f877d02d2 0x26544c680550a4a) (w 0x96002802502d2 0x113c2ed80b31b09 0x2c0ed891d03b2 0x1445f877d1292))) (q (q (w 0x29fc3f4893880ab 0x15646c288f90dbe 0x1f5c02a8945089e 0x12e202ac00b117e) (w 0x7642ed40cb86a2 0x464067c0750166 0x22fc3eb877d03b6 0x37608a819681ab)) (q (w 0x3b4005800501a9 0x227206ac02500aa 0x113c3f485591086 0x1f5c2d38aff1152) (w 0x1f5c0a98119117e 0x9402a80ed117e 0x1552012c0d50016 0x279c253890f145e)))) (q (q (q (w 0x21dc4c987ad07f6 0x41414f88e70716 0x24742e4882b0312 0x22fc3be801f078e) (w 0x163407e853d150e 0xa8c180814880ab 0xaf437b8a09054e 0x76c48e84d30b92)) (q (w 0x22fc4168055128a 0x235c49f80250016 0x15600289411292 0x35650a8a9b07f5) (w 0x38e38988290d71 0x6dc076c41116e1 0x3fe2ed889306a2 0x14f43e8817b12f9))) (q (q (w 0xd44076412d932a 0x19c03c812d0196 0x265406b88ad0b52 0x24cc2c6811511ce) (w 0xa8c0d640cb83b6 0x3b614a8081054e 0x74403d83d906e9 0x89a096c58d0092)) (q (w 0x1e406a811f1b36 0x21ac0f5897d0b52 0x32c4d880ed025a 0x444456888b11ce) (w 0x19c06b82d5022a 0x26540ed89330b1a 0x94002899f11fe 0x243c3d740cb80aa))))))) (q (q (q (q (q (q (w 0x15643d6855507f6 0x62414f844f0716 0x4f645f877d0b92 0x2a0432c8a710269) (w 0x234c49184030102 0x25fc41588111252 0x1f5c0d2804111ce 0x6c400b8767117e)) (q (w 0x76c2c6853d150e 0xfea09ac0050016 0x98c208857f056e 0x32207fc0ff001e) (w 0x3fc08c407b80f6 0x3f40d88079026a 0x14f42c687d7150e 0x3260058005117e))) (q (q (w 0x23dc4cd81d71321 0x3fe45f87d70fd2 0x40c2b4856d03dd 0x238c22786591a2e) (w 0x25e44b8812912e6 0x32c06481db01fe 0xfda07fc02500aa 0x1f8c085804700f6)) (q (w 0x23dc4cd892f0086 0x352021c0170932 0x41413088831326 0x1ee07e892b10c6) (w 0x2e542e78b79051d 0x104402180eb00f6 0x1df400789e307fa 0x1e42928b1f117e)))) (q (q (q (w 0x3f429e8a870362 0xafc00f407b8b1a 0x10e07e804301ab 0x4664318487023d) (w 0x21402385bb11d9 0x143c3f287210baa 0x154416e836309d6 0x113c2ac85690ada)) (q (w 0x11ec08c8b950bc2 0xa6c00783fb07fa 0x14f43e88499057e 0x5c03c8525163e) (w 0x7c45f80eb01fa 0x1ec2ed88930086 0x15406580c90016 0x22fc3be858d01fe))) (q (q (w 0x76c29e8a870362 0x32c0528025000a 0x19846138a8c801f 0x25142ac86f68087) (w 0x45447380cf0d2e 0x25244a0891d09a6 0x11e07e800b000a 0x29402ac50b0961)) (q (w 0x2c00780470302 0x163407e88bf0efa 0x10a007c02503b6 0x36a012c50b01ca) (w 0x15447380af0162 0x2c641fd404381fa 0x1e45da404793ce 0x239c2ac803280ab))))) (q (q (q (q (w 0x25444ae8143089e 0x24d203dc00f08f2 0x52c1e640858146 0x1eec2c388e7004a) (w 0x76c02181af0e7a 0x694330859f010a 0xac002895512ba 0x3c4a6807b0016)) (q (w 0x173c1fe82b0804b 0xf1c07e80b30aae 0x28644e3801f035e 0x142c3f487e10fae) (w 0x2564005807b010a 0x3c4ae8005129a 0x9441789b311ce 0x2972012c00f12ba))) (q (q (w 0x3a42968705095a 0xac5da846b013a 0xd4450a83308087 0x69423580db0086) (w 0x2c012802b8056 0x9603d8005001e 0x232021c3c70165 0x7c02188e71056)) (q (w 0x176c005807b010a 0x3c012853d150e 0x44c183400b800a 0x2a1c20782930256) (w 0x3e29e87d10ece 0x204343856516c5 0xda423781ab0106 0x2a012c0070612)))) (q (q (q (w 0x2442de404383aa 0x1a1c22b81ab0226 0x1f443d5830f0946 0x13d42928b1f0a7a) (w 0x8a401280070612 0xc242b0800f0046 0x1d9c45f87d7000e 0x27da007c53d0fa2)) (q (w 0x204c03c83fd05ce 0x76c48f81151426 0x14f43e8800f1b4e 0x254c46d895108f2) (w 0x15840d2800512aa 0x1c184804312ba 0x694374400f8016 0x2a2005c00b001e))) (q (q (w 0x90c19a838b1906 0x28e4616829f0206 0x8e0058617001f 0x9665a883107f5) (w 0x3104012848d1ab1 0x61456840438016 0x14e465c8b5f1a3a 0xb2203dc61701ce)) (q (w 0xa145af8abd0522 0x177c021807a810b 0x327a021c00b0046 0xb140fe82b91992) (w 0x23630b828516be 0x2342e182f301cd 0x177c021808d8c2e 0x332011c00b0046)))))) (q (q (q (q (q (w 0x185c529808500ee 0x185c35e88510087 0xf3203bc00b0046 0xb1415c81fd069e) (w 0x8c0d2828516be 0x2222042c0770016 0x1dc04285c30a52 0x94a011c00b0046)) (q (w 0x1a244bc88f71336 0x1e6401940779be2 0x37c40d28077098e 0x131c03b40338046) (w 0x37c400f83c70236 0x4ec01180330bd2 0x1de25281368067 0x2512019c0330b65))) (q (q (w 0xa9c1ee40858fd2 0x28e41989388123 0x5a402083e111cd 0x106c6f880a3014b) (w 0x22602080888147 0x28e0ed80a30b65 0x6e2048c33b0121 0xcc05140a98106)) (q (w 0x1d5c40140238046 0x42431c82e904e2 0x2a1c1a387fb11ea 0x14f422a82ff0fae) (w 0x24e44d58943117e 0x8dc010805c8147 0x174458f87fb0076 0x238c4bb852505fe)))) (q (q (q (w 0x2c366897512e6 0x198c31186a0815f 0x13a058c6910d26 0x177461240b38ba2) (w 0x2c62e180b08193 0x22fc3eb80851271 0xe3c0268464810b 0x2c24352810b071a)) (q (w 0x25e447189230122 0x5a400b80d312e6 0x22fc3be874300ce 0x1bc06480490e36) (w 0x76c01180c9010a 0x215415c80b08193 0x2c649c84890132 0x239c149803d089d))) (q (q (w 0x23d408480a90162 0x1f5c54387670fa2 0x24e448e88bf0a7a 0xf649f88d7127a) (w 0x1854035c97f00d5 0x248a058c04111ce 0xf40588971014a 0x76c01181a5079a)) (q (w 0x21201ec0c90016 0x3b413f40a58112 0x15643d580fd12fe 0x163c29e81a90222) (w 0x37c44b889271322 0x21405288eb1316 0xf60ed80c9007a 0x28e33980a31279))))) (q (q (q (q (w 0x5a40338175015d 0x28c339853d0fa2 0x42c0388880814b 0xa0427d85590afa) (w 0x1c627589270a66 0x1c447384f70245 0x67c359851b0f6a 0xf7c01881590d4e)) (q (w 0x263c14a82d70ba2 0x23ac4c58971124e 0x1c5405180a5131a 0xbfc3fd852506d6) (w 0x1dc07640718016 0x1614584838f08b2 0x1c6c29e87d10346 0x5c07e81690092))) (q (q (w 0x2c2203bc0670e86 0x248c4bb80910166 0x25d44b9897911c6 0x5a409f88e700ee) (w 0x2a1c45f877d0d9a 0x12438d853d0fa2 0x1fec038808500de 0x76c011800b05fe)) (q (w 0xfb41aa406f807a 0x1044738403022a 0x23d408480a9041a 0x1f5c543876701a2) (w 0x250c45f853d08aa 0x235c4a08939123a 0x239a038c089127e 0x1c44b8804100d6)))) (q (q (q (w 0x76c011803d00de 0x177c046807a8047 0x18201ec617001e 0xfb4227406b98aa) (w 0x1eac1c383d680df 0x266c03740718a7a 0x6c40388113077a 0x14f4543814d07ae)) (q (w 0x266c0a6806e80e3 0x20c040820d020e 0x1d9c2018ab900e2 0x169c5c9406f8a7a) (w 0x315413e4071834a 0x9203bc50b0d7a 0x3ec6298291107a 0x185c1e6800f0bbe))) (q (q (w 0x2c01e800b034a 0x96560879e801f 0x26442a8407003d 0x317c576403d9272) (w 0xc4145407b8cc2 0x2194018c5d10076 0x213414a829f00f6 0x264429886310c2)) (q (w 0xdac58f85dd0ce6 0x3154029407b8a4a 0x7c366840700f6 0x23d4277403d807a) (w 0x2a42af827b0102 0x113c20181150c1a 0x235c4a08939123a 0x2a1c45f87d7127e)))))))) (q (q (q (q (q (w 0x23a42f6407b8a7a 0x24b44d784030076 0x1b3449589290202 0x2062928b1f061e) (w 0x20a406185e10335 0x2e6c02c8161066e 0x2a1c16b81151056 0x14941b587150a7a)) (q (w 0xae4012808100b3 0x19cc366830f01e6 0x14a012c525163e 0x9400f40818276) (w 0xf4473807b0102 0x76c00782ff0ff6 0x1d8a007c00b0046 0x153407e821509d6))) (q (q (w 0x187420b8ca90c02 0xf60078084804b 0x2da040cc4115fd 0xcba041c8bf0fae) (w 0x1a9c35984eb18aa 0x204044c5cf0d46 0x20c292836b05ae 0x8c00781db007a)) (q (w 0x6405d408d8016 0x65c0b081f5045a 0x20ac025808501e2 0x1c5404181150c1a) (w 0x239c29e8525150e 0x3c0ed85e9011a 0x2cbc2758bf6810b 0x31420c8bf2811b)))) (q (q (q (w 0x266c03e82950fc6 0x12438d85250e2a 0x1f645f87d70fd2 0x17bc19e86050019) (w 0x7d40fd88ef1652 0x2662928b1f0e2a 0x317c65a807d15fd 0x1f6319800b19ce)) (q (w 0x266c4d4803106f1 0x7c03e81071346 0x14941b58b1f0d9a 0x2c2ee82ff0ff6) (w 0xf406b809902ba 0x76c011800f0106 0x1ba018c00b010a 0xf6495892311a6))) (q (q (w 0x3c40fa805900e1 0x239c03d803d1056 0x149454387150062 0x2c36680850a7a) (w 0x3e00781db0046 0xa92018c50d11a9 0x168c0438895066a 0x5c4227403d8b4e)) (q (w 0x166005800f0046 0x1df403a803d1239 0x7d405d403d917e 0x32240b08325045a) (w 0x12c00c806f85ae 0xf5c545858e80e3 0x21da03dc20100eb 0x15f403c87911442))))) (q (q (q (w 0x41447381c90fee 0x26a03ec0fd022a 0x249a041c1c90aea 0xff403a40858236) (w 0x26635f87dc80eb 0x14f41eb8a8700f9 0x1f843c88a448137 0x28e3e5823d02d2)) (q (w 0x13ea052c3351735 0xcac35386a30a36 0x20843d9819b0736 0xc2f383010eee) (w 0x7dc12886a307b2 0xb5c35285d104de 0x20ac292836b0dea 0x444085853d150e))) (q (q (w 0x13342d940038b1a 0x13413780388153 0x1bd4352810b03ee 0x3a42144017802e) (w 0xe61bd8aeb07f6 0x1365da806d1625 0x10444f38037008d 0x1fa4464403787f6)) (q (w 0x14f45238047917a 0x2be2db808280db 0x23143598ab50d45 0xdac2db81c9165e) (w 0xb18a4a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2332742054720550474193515114127386),(2,1117019714067316767),(3,1761313),(4,14698135585),(5,136352328269855),(6,75264487753119371585069080),(7,62266764097610463937036319),(8,14161666199),(9,71032878373012853006155840),(10,36225357568351563639451569706118668313),(11,284758247746820766621336002575),(14,2028387053007461865898507810070534),(15,174),(16,4036598235580089173313597255656979784693776418),(17,65894058092349045755609119),(18,616563963000163946005651013687),(19,193),(20,15704342561),(21,4766935775472540265294911406342175),(22,16174530593),(23,8523382166934332498065),(24,66196621674212228617781302),(25,4685776422567428391342135002267679),(26,34155844162791320274092061),(27,968390482010407065),(28,4766935775472798587275838187880590),(29,4036598235580089173314504023808665951700008992),(30,616560335115751791075738959903),(31,14362787926),(32,119861197521010),(33,75264524642100070147293298),(34,9150643533478849101855),(35,12987588805062394380318),(36,432),(38,581898014790398278840720031775),(39,1338201259581073947424846211080917427526303775),(40,1414163272303001611),(41,136905372663886),(42,1058466322848104463),(43,544997684231725112),(44,69823067006096590573404191),(45,4766925868324895094042472294375451),(46,19109822904841900322993826641530314778),(47,517972787932028935),(48,1121523315506872434),(49,1121515066619011186),(50,136904701427881),(51,409860003831472142),(52,65893541556454352937811999),(53,1121523315506864242),(54,1080977170870042654),(55,51509917566327511716459643920892116998),(56,51509917566327511716495674917269979151),(57,596758430023418982762189094944),(58,7637348402317773496342),(59,9187514497032605253746),(61,571990866776021933899389329430),(62,389324404664698830578083149166215768039447),(63,68457675951880885056771382506451910688),(64,1121523315976659159),(65,9187518998432672448654),(66,36225803781362843976263941994104225823),(67,1121513968651141234),(68,916150893226870613671655923762),(69,7084360469554777956385),(70,7505108120034717828282571027275874),(71,23575935203518019092471814),(72,11806425149669825126432),(73,101709188038688),(74,864793387331739675),(75,12987435674975462752288),(76,1121513417552896114),(77,41376907145228375982598264272934133774),(78,14698537099),(79,13892706439),(80,120409408667676),(81,4422015949712792163473853511884814),(82,11437814539463432749087),(83,1121516718101299314),(84,7583932448),(85,777474102996887604790609461278),(86,1540278906819895321),(87,75264155648675650097758323),(88,338961119039751911487254819691024911581214),(90,616563962704912443743230885952),(92,132506923376816),(94,65893319875754501448589363),(95,12214255646),(96,6368961373795884011951493940174897),(99,75264155594610461047922718),(102,132506722181320),(106,118211392749703),(107,2398342472198974070813),(108,3547447),(109,1058466322915647630),(110,26296534919090934823256095),(111,75263602079690012673384598),(112,75259838525024071626186777),(113,62476170255734852596577957397422997538),(119,1121528809910419486),(120,93695994163116321102151711),(122,1121528814138777714),(123,614090802119094960404421672990),(124,7139687978509574490378925498253318),(128,14564114486),(129,35737886392352),(134,4421711386238358975924283461820422),(141,36225803781362843976263949142540419103),(142,16174653495),(143,954876934013198478),(144,62126769504273),(146,833228057832841233),(147,1666451723256750181),(150,153824246516714214719835415006817818910735),(151,52176093448425660340653438063232688143),(152,105555331112985),(153,986402131404865678),(156,187),(157,1777696),(158,4888593092777614459429677699620896),(160,65894353213230434427863071),(163,1080950781651451934),(168,127008761258150),(170,129207314800782),(171,1116998271308333089),(179,51509653890049997393332488773183012898),(183,1121528813870309583),(185,8043618185734082969631),(188,11585037196439035723821),(190,371),(193,616528899539132577154924429334),(195,614091105937190549480887525491),(196,11806461178467179749408),(197,7505070978810781734718419558088734),(198,517963990765641781),(199,75264524574545525981036622),(200,517972787932479526),(203,19647221536770239666315286),(205,112443752355270242096021554),(206,284745856257174233466464870422),(208,61484056442545548688442607980019204146),(216,1288047087694594062),(218,1080969474289303585),(224,8634058098081557733406),(228,127008090284239),(232,508942495779119121),(236,96722957958226299228446752),(237,183),(241,8782716688776668839248514517295126),(242,279804675123332079754148192290),(252,203417369329699),(254,9187564043223227007144),(258,14905419600110310195234),(260,4746653355892999837050313785360439),(261,1058466323385409650),(265,767579045237236939775961128998),(269,1324114368224616454),(270,106394327428013047157358624),(274,1657386792527601681),(280,11806208973589176360985),(281,119310971953294),(283,1612345298024603689),(286,193519952724000),(289,35738154827808),(291,1116979579207753758),(292,1121523315238363340),(301,1080977170870444062),(304,1058459725644046478),(305,1085496716705767610),(306,70730646814484620961644594),(307,1121498023584948377),(317,47834259308566),(321,39881261899389527615064919489227513878),(323,986406529585971350),(324,199018785882147),(325,33801217360022313011377338762068873468206637219874),(330,2028436574538595664740951072702495),(350,7084387426824400338976),(352,193521630052369),(362,3357573164031870754841),(366,1824012830304206920),(369,1058472916629209118),(374,2332729671694228797331117286088726),(383,3408064),(388,14362001441),(390,8707655931444491165841),(392,1585333595127021600),(397,72542633546343506445729849),(404,16926990841650492131721238),(407,75264635322574959376261330),(409,105563720646689),(418,891425031574052344718489354278),(419,58830449360938),(422,2434136759790973803798492227059736),(428,846816880043695580120248672326),(434,1121508469750571122),(435,47524322927169550086929464543115559046),(437,3449203),(444,39881586242154793436902133908132724768),(445,1058466322848489614),(449,1121525514999611506),(462,1040449724912812182),(470,1769933346462318598),(471,72544072590571531473723507),(476,14942272545964605792262),(478,15089702383366206349318),(484,72542633564357355064721440),(494,1441187618644951072),(499,14351832620417824284678),(502,1837523629521952844),(503,75264635300050911911919730),(504,58035302350015978734583834),(507,23575307942155871548686342),(512,1040445326866129038),(518,9187564043225575850098),(522,936862535436583047),(530,12987588791867315503136),(534,18943791099827918869356493720864964640),(539,442401),(541,132506990379184),(546,2312442301262406305528384630046738),(549,156547503083042128428006817740758154731546),(551,720928),(552,226506979254304),(553,235851149991961),(559,1121514519010951282),(560,8080642292017880490119),(561,75264487744112722690883698),(566,864793393640194081),(570,23575640055607891937320966),(571,299616248522722925113529073690),(572,8043645209524696244251),(578,9187564034978701901982),(586,1585329197147226129),(591,136903627546777),(592,921139219294373828201833463858),(596,30790016974870),(597,1121528264315601077),(602,1974305),(607,13892722831),(608,120408737497116),(630,8671005660219488985293),(638,66528238829624),(655,416),(658,420),(669,1121523864255914168),(670,428),(710,17594266632214),(711,5906235424),(712,63779392733266),(717,1098998170074448028),(728,72542633438249964670287902),(729,655392),(731,9187460451637516640371),(738,8596691693488277028881),(740,544971292731113504),(741,8120827936),(748,129208120270962),(749,15705358563),(750,15436898419),(751,15705333875),(769,74960116142554318387806238),(774,10551929453568162258958),(776,8523377665534265466995),(778,409875398806208543),(788,9187451442788792991913),(791,963870379506655255),(794,1121523315305160857),(795,94904698711896048877920306),(824,1099010266178748588),(831,1657386792527921200),(832,1657386792527724592),(835,463919145969901590),(836,8855419042361449373723),(846,105563317084184),(848,9187446934790850691186),(850,517946396431958042),(853,1121528814138654798),(861,1675405039931916340),(862,16712114290),(875,1693419988130267192),(879,1794261),(884,120409409437729),(889,111829918476942290041921591),(890,517946946456313882),(891,544997684231733304),(894,62128313196576),(895,292766414593589277),(896,86446092128594904578514970),(901,14315123789751604543522),(905,15089887040847405711394),(909,3547451),(911,86441553801713007995387935),(913,136902956515442),(914,1121523315976560841),(915,1049465171377447046),(917,1121525511442636914),(920,19647221500728248306376718),(922,1121525515335155826),(929,409860003831472150),(930,14499591230488700059682),(931,66527433523256),(932,14794739135668052885538),(935,136903694680178),(944,3383607),(947,3514711),(949,7084369466306188484638),(950,105563720744993),(951,3383611),(952,3416379),(954,8043748801118460821618),(959,950361788171845811),(971,3285353),(974,64684246675877801239207990),(977,9150449851754554531870),(981,3514703),(982,132504910004400),(993,190229135450194),(994,8855301933380122583070),(1000,3514715),(1007,75264487744112172197150889),(1013,1288108112200589337),(1017,1121514518406955189),(1021,3416427),(1031,7969961827575354515570),(1033,396364600662482975),(1034,96768433111182),(1036,3416435),(1045,10551929453568162258970),(1047,1080977173152145472),(1055,58829979664463),(1063,136903694680245),(1064,136905574121681),(1081,8043753311868605218931),(1087,111829881547431942942285874),(1096,136901546975346),(1113,12617969311018801094687),(1119,413),(1134,8634112159971199967296),(1136,11806208973589243494429),(1139,14362820694),(1149,8043645190834743615543),(1152,35738154893343),(1157,8043618185727237677083),(1158,1121515066552057970),(1176,1085496718316134569),(1197,136904365719666),(1220,136905036890226),(1230,136904768422002),(1237,8634112156672665083962),(1239,8634112154473641828406),(1243,1639370194860736556),(1249,1777873),(1250,113813011112078),(1253,1058466323519627468),(1256,10551947470165694996502),(1270,8486484160886587252763),(1285,1121528264047395029),(1287,977397681265098894),(1292,3547423),(1297,10551947473466041819150),(1301,11437526296992653131814),(1308,132506923630800),(1309,1121523864993988761),(1315,3514721),(1316,2892097),(1317,63228026216474),(1318,9187496482084272898162),(1319,136904365981810),(1321,136904768684146),(1327,292766964819165209),(1332,517973337956999210),(1341,111230030553349177867632670),(1347,3514655),(1348,1121530462063755417),(1362,23624097824),(1370,8633787858466026315806),(1380,284752505349182113926925770781),(1391,28723126303),(1395,1044962122311000233),(1402,132506923581610),(1407,1794248),(1414,7584022607),(1418,711652309847171095),(1423,3449191),(1426,968390482010407111),(1428,11437499272096421175334),(1431,9187577558973267247304),(1435,1085462078800461854),(1446,12322934004626561294410),(1466,136905641001160),(1468,129207784562893),(1472,26296202859679909463449626),(1474,1040451924674601159),(1475,1657386792527921231),(1483,1638557),(1485,11437373169657520209951),(1496,1121530463808970968),(1498,1058466322848104590),(1499,136904835915995),(1516,103915124400186),(1523,810742502202261534),(1525,864790096045736000),(1551,129207784300717),(1554,1085496717980942542),(1568,1121523315976626377),(1571,124806650757288),(1583,129207784661197),(1601,136903225057464),(1603,1121523315976298665),(1604,11437499272096421175318),(1614,136903694655641),(1618,9187559539076260004040),(1621,136901546647641),(1626,136903762043084),(1629,136903761952921),(1637,30225285546889652440727562),(1640,9187311814154826997899),(1642,75263602025646816876478609),(1658,1121530463808970936),(1660,129206509478058),(1662,1085496717511073962),(1675,35738154893344),(1697,1121530463137374361),(1700,111829881506892948957519927),(1707,12618550336945597931607),(1716,105563317084191),(1735,981871590654828571),(1737,12322934004626561294350),(1738,105563720712225),(1747,927847086958428193),(1748,1035933478015516705),(1757,159),(1770,981890282486972449),(1772,1053947876525031457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ce4ad877f149d 0xb5c64480fd0341 0x2c7c02480d9156a 0x7a05bc52506d6) (w 0xa6400f40bb84ae 0x316146801e8187 0x7a064c1e3003d 0x307c00f40cb990e)) (q (w 0x346573801e819f 0x7a069c461003d 0x31c00f40e586ce 0x2d605a801e818f) (w 0x7a073c931003d 0x1c184401f805e 0x3a62798182805f 0x3ae30e8b750dc9))) (q (q (w 0x3b62e78d490bb1 0xb7415183010409 0x24436b81890152 0xbc2b4856d07ba) (w 0x15c37b877d105a 0x22e446188af117e 0x1e8c4648607004e 0x2c46688c5062a)) (q (w 0xb40ec40a9804e 0x233405488bf0efa 0x36ec013800b1172 0xa8c1c680e28153) (w 0x172468b882d054e 0xc42071c33f117e 0xda039c56100e6 0x253c43c8cb51416)))) (q (q (q (w 0x32245bc8b9b020a 0x118a079c5dd05ae 0x3f44a788790afa 0x25444e8871f05aa) (w 0x286449a80f30056 0x2a4013804901b2 0x3ce00b81b08057 0xac07dc82f0b65)) (q (w 0x15423c402b804e 0x9c415860d029e 0x1fcc3ef8bea80ab 0x8ca07fc0cf16f2) (w 0x17743a780131386 0x22e402a894f01fe 0x2a401380491432 0x22e4015833501f6))) (q (q (w 0x18c4864013804e 0xbe41a6402b8e56 0x8b41f886a504de 0x177464480f100b6) (w 0x12fc1308cbb0056 0x236c49a86cd062a 0x12406c802712a6 0x1a202ac1150152)) (q (w 0x1a1c2ac802b0012 0x1db408a80551b4e 0xbc1998d690262 0x9c45c89550026) (w 0x30c32840138152 0xfec2db846b06f6 0x17745bc8cb51416 0x2e6c10c808e80ab))))) (q (q (q (q (w 0x25140e8882b0c1a 0x36450c88b71282 0x18a202dc1f50092 0x20542d48be704ce) (w 0x7ac65d84bf01be 0x223407e8b150f8a 0xb5c4708c891736 0xa7c109821500b6)) (q (w 0x22fc3be80270206 0x18e24c804901b2 0x13cc13d801b01f1 0x1e45da893d02c6) (w 0x183408a814f0096 0x235c45b89451056 0x12450c88bf0fae 0x6e18a803f0932))) (q (q (w 0x1a241f6865b0449 0xfdc093844f021a 0x7d400c8bb5077a 0x53c025816100f2) (w 0x1264415860d01e2 0xd62034c315007e 0x12f425f85eb01b6 0x26dc11e8a7b0cfe)) (q (w 0x209440483ed0336 0x90c1c787490e26 0x231446480c108a2 0xb5c03488af1186) (w 0x18c19d83370036 0x33c5bc8055007e 0x1b3431983150bba 0xbfc40c87710026)))) (q (q (q (w 0x22fc40687d7004e 0x1d9c02480d91432 0x39200dc0a90a7a 0x118c4078cd1013e) (w 0x1a84448890d0eea 0x166c3348641196a 0x1af401389890e46 0x1d3a031c45f0416)) (q (w 0xe2c68b8335154a 0x286445f87d700c6 0x10b2031c3830092 0x235c49f894500b6) (w 0x23e2ad81e480b7 0x22bc46188c9089e 0x40c02d838d01ba 0x1d4409405b9a2e))) (q (q (w 0x12f42764075822a 0x1d4437823d1976 0xcd419e874f0ab2 0x6c031803f00b6) (w 0x1f5c00983150932 0x22da00dc0a9117e 0x36e0138075801e 0x11c072c027001d)) (q (w 0x4c00d88bf0fae 0x1de03b8040808f 0x16c2d984c70791 0x15643a783350b4e) (w 0x1b40138023089e 0x6c0238077007e 0x6e00980a9062a 0x2f9a023c48d09d9)))))) (q (q (q (q (q (w 0x375202dc0df19aa 0x16c07e86e901d2 0x70c25f82611976 0x16e06782d7005e) (w 0x934329812f0d01 0x364c22686510c8e 0x16c45e825b169a 0xbc00985dd03aa)) (q (w 0x1db42368d950666 0x22fc40682ff0ee2 0x36a40da853d0f56 0x4e05480270036) (w 0x4c01585ab1975 0x9c00d8d950eda 0x3292009cdbb0152 0x1a8a00dc5b7196a))) (q (q (w 0x1a7202dc5e70bc2 0x156465d833501c2 0x1de0178a53133a 0x72015ccbb0055) (w 0x3c4415801903ea 0xf9c079401d8c1a 0x9cc1c681110e16 0x28644808103032e)) (q (w 0x14941b5805b0092 0x53c02640df85ae 0x98c355404d9056 0x38624c80130152) (w 0x2bd457f80c50171 0x4c61280130bba 0x3d405cc5dd01c2 0x20aa062c0a90026)))) (q (q (q (w 0x3bc01f802308f2 0xc540138041023a 0x3840248a19018a 0x2a400980b91b76) (w 0x4e0098dbb005a 0x22e2020cdbb116d 0x158407b40a99b76 0xfc6dd80b9919a)) (q (w 0x15646dd80f6818b 0x11406240e18392 0x38401383150026 0x9c0098045062a) (w 0x233412d85ca818b 0x36ec0138013008a 0x7d40b340c5818a 0x2ca41c7838d0456))) (q (q (w 0x12406c8d170206 0xb5c292836b00b6 0x1d141c7805081c3 0x84c10d8753075a) (w 0x45c087860f0d6e 0x1d1c27e877101b2 0x9c17f80490952 0x17a4028c56105ae)) (q (w 0x23343b580c5005e 0x22e445b88c9062a 0x4c02288c3115e 0x1ca062cdbb004e) (w 0xecc5f340739492 0x3ce08e80e7030e 0x1ce330807303b1 0x9341ce8cfd050d))))) (q (q (q (q (w 0x1dbc5158377042a 0x1df407e8d8f0ec2 0xe44470819d08ee 0x1cc01f80f3111a) (w 0x22e418a88cd0ed6 0x11445b802d05ae 0x36ec06280270026 0x1146dd82e2805b)) (q (w 0xb60168013004e 0x11601f8ac90141 0x24d400983150102 0x21e2039c02d004e) (w 0xca401f8105093e 0xc5403984791702 0x9c49a82d7005a 0xfc00a887880e7))) (q (q (w 0x2de41248cbb1396 0x213c2ac86fd129a 0x33c5f58073066a 0xb418a80270196) (w 0x22402240158026 0x4c016831502fa 0x116013893505ae 0x11e4194801700cd)) (q (w 0xb5c319804512a2 0x253200bc027126a 0x1b942ac89cb0dfa 0x5f435186b30b46) (w 0x9c49a82d7005a 0x17d443940458b9e 0x15f45448a3b0d8e 0x19c16a887880cf)))) (q (q (q (w 0x454074406792a2 0x1144a88067007e 0xb5c00a8017066a 0x4c49a88b912b2) (w 0x5618a8027005a 0x2b7c0728a870099 0x11665d8c9c802f 0x13601f80170029)) (q (w 0xc5401680130102 0x1ce07088b680cf 0x4c00a85e900ce 0x3c5bc824880cf) (w 0x226009802d004e 0x24fc49e818d011d 0x2404081844f11ae 0xfc00985e901c2))) (q (q (w 0xfc08a8283062a 0x1cc18a8089011f 0x4c00a85e900ce 0x2f9c022886e80cf) (w 0x20462f803f002e 0xb400980cf0196 0x1a449e4017862a 0x203406c836b0236)) (q (w 0x1242928a870932 0x9c56f8033117e 0x1a600985e9062a 0x1ce19b833b0112) (w 0x15645bc86fd1179 0x2f9c437884f008a 0xcf400b80731192 0x32c0678067066a))))))) (q (q (q (q (q (q (w 0x5e00a802d0026 0xb465a802515fd 0x962e785a30026 0x5c01283150099) (w 0x1362f480e0804b 0x21bc65d8bb70dcd 0x22dc0268335067a 0xb400985a3004a)) (q (w 0x1e40574025802a 0xc5401380330136 0xcba019c02d0026 0x18441fd86c70a46) (w 0x244344404d996a 0x22fc034858d0efa 0x19e18a803f022a 0x1a665d80eb0dcd))) (q (q (w 0x1ce18a8033011d 0xcc039833700cd 0x382019c025002a 0x17a424f886f067a) (w 0x38419e800c80cf 0x17a430f8065083a 0x134243864c80e7 0x1cc62386690176)) (q (w 0x199c378404d80ce 0x11636483b3008a 0x1960328d570c69 0x19a405d87c30c99) (w 0x21bc0228065188e 0x1d9c3e880ab015a 0x13cc40f881d0e36 0xb5c026803f01da)))) (q (q (q (w 0x9401988b71182 0xb40098015002e 0x1b244284015862a 0x4740738a3903fa) (w 0x4c01680150c2e 0x7545f340159b76 0x36543b6804517d6 0x9c6dd80cb019e)) (q (w 0x5e00a8013005a 0x311c33480bb0619 0x3b440e876700ca 0x11404580091baa) (w 0x11b41998d950eda 0x4c01680271b76 0x5600b8015005e 0xdac35180bd0b21))) (q (q (w 0x1d449a40178a4a 0x9c2368025804e 0x9c6dd846c8067 0x9c02c8934808b) (w 0x4c39a802c809b 0x2da009c015062a 0x232401f85590c0e 0x22dc3d180b901ee)) (q (w 0x9c00588cd118a 0x17b200ac013062a 0x223429a86ff0cf6 0x2c7c2d385b3089e) (w 0xdac55a86a71192 0x20aa016c8c50a4a 0x286401388b9012a 0x32d42a640658092))))) (q (q (q (q (w 0x35420f80d30022 0x167c592854c8023 0xfd457f4067996a 0x1434104406780ce) (w 0x44033801309d6 0x332a039c09d002a 0x93432b80c9066e 0x4cc22683470c72)) (q (w 0x20ac03c814f0096 0x22dc04881150c1a 0x26ac4a18935128a 0x22fc3be8027127e) (w 0x147c3fd80491432 0xc54039803f0026 0xcd45cd85b08097 0x12406c84df1906))) (q (q (w 0x20604f841480eb 0xcd425c87270a75 0xfc3068b9b00f2 0x1d4040802d062a) (w 0x168c032859f07f6 0x12406c8a19004e 0x1cc01f80150026 0xb602582d7062a)) (q (w 0x1bc19b88210941 0x20ac5cd83e702ca 0x12406c8a19022a 0x12e292836b05ae) (w 0x25544ab80950005 0x3c001c013004e 0xb4019802700da 0x15f42298876805b)))) (q (q (q (w 0x79408140658ab2 0xb4427882bd00df 0x6443518591062e 0x21cc59783fd0d66) (w 0x6c2db83f900ca 0x235c292836b0a7a 0x250c4d58941127e 0x251401389350026)) (q (w 0x209c35d401b927a 0x22cc28e805f0772 0x5c306882b05a2 0x6c01f887f09e6) (w 0x1d9c0248a19062a 0x1b34292836b0a7a 0x250c4d5894111ae 0x5445b893d0026))) (q (q (w 0x5a42254017805a 0x16c47980df131e 0x6e292836b05ae 0x2cbc0b4857d11f5) (w 0x13c359805d1a2e 0x16c36685d10d46 0x244292836b05ae 0x11d202ec8bf0efa)) (q (w 0x1a94096810b0222 0x26344f689d11446 0x12450c802700ba 0x14941b582d700b6) (w 0x22fc3be80910036 0x162c352405d8026 0x7dc0fc828911d6 0x1df4048801b00ba)))))) (q (q (q (q (q (w 0x1fec292836b117e 0x1bd200dc0130a3e 0xde4344803b07a2 0x1fec47b89a31352) (w 0xdac16b805b0a3e 0x6a02ec0130a4a 0xc02e84990b6e 0x12c4c7401b8d9a)) (q (w 0x3c438f801903ea 0xc00d803f0c1a 0x12406c8a19062a 0x2c200cc6cd0026) (w 0x640c5803f0276 0xb5c0168015062a 0x4c292836b002e 0x1b40118002802b))) (q (q (w 0xb400a8033004e 0x260048dd4802b 0x36a402285d11a92 0x9c00a802f1bb2) (w 0x36ec009852506d6 0x5e00e803e802b 0x9c00a80050151 0x156425f821c8033)) (q (w 0x20aa00dc1c90106 0x3c408a860d00e2 0x6c01f80a9003b 0x1f5c2f483150e4a) (w 0x12406c8a19117e 0x256445f87d7012e 0x24d400a85df0032 0x2e5a00cc013004e)))) (q (q (q (w 0x1db4078821502a2 0x12406c85df1172 0x24d400c8dbb005e 0x6600a8013004e) (w 0x5401380050081 0x20c3f58876805b 0x177c45b8025075e 0x4c0248a19002a)) (q (w 0x4c2ef8c411b76 0x24f2019c02d002a 0x126439282ed15fe 0x177c45b8025022a) (w 0x235c00a85e90026 0xcc6dd8315007e 0x36ec3d14025805a 0x38418a8027000a))) (q (q (w 0x1254423402d8bd2 0x20c2ac8887097e 0xce62081c9075e 0x2e1c03f83d10c6d) (w 0x1acc35188c9101a 0x22f4463886f1512 0x3430280e5115e 0x1c6c45f87d70066)) (q (w 0xb5c292836b0092 0x38419e833f066a 0xb400985df0bd2 0x3600a8019004a) (w 0x23043798cab089d 0xfc292836b0b46 0x744378069062a 0x286418a800d007e))))) (q (q (q (q (w 0xcf419a804901b2 0x9401685e901c2 0x366dd80150032 0x1e8c45780511191) (w 0xc54013800502ae 0xbc00c80150bd2 0x3402282d700b6 0x2e5a002c52506d6)) (q (w 0x9c3b680050e4a 0x4c00680150bbe 0x24279883e800b 0xbc01380291b4e) (w 0x36ec0028013001a 0x9c0058040800b 0x2cc18284aa8013 0x14009831512b6))) (q (q (w 0x168c5ec8140801b 0x1a45448d430e46 0x345c52f833510ee 0x1af40138935062a) (w 0x21c052803e802b 0x6618a87230492 0x111431d80011995 0x64329826b05ea)) (q (w 0x541c589890ce2 0x250c49f88d7009a 0x147c3fd804901b2 0x24d445f877d0122) (w 0x176c2e786bd004e 0x4c4a28009001a 0x60228041000a 0x2e5c2d5861d00ed)))) (q (q (q (w 0x230c30380e28013 0x22e446288cd115e 0x4013800b1b76 0x36ec4644015800a) (w 0x54012c00b0033 0x2c0544015804e 0x1e8c02b402d804e 0x36ec01788c502ae)) (q (w 0x54013800b062a 0x56013800b0032 0x230c2b4838d00dd 0x180c3d188cd115e) (w 0x2c00088b901ee 0xce6dd8315004e 0x9601980270049 0xce25f8401172d))) (q (q (w 0x15840198b0d1b4d 0xbc3b6833302ae 0x9c01280151b76 0x56013800b0032) (w 0x1c0200cc2c110ad 0x226420081530036 0x6407d8033097e 0x22fc02487d71432)) (q (w 0x176c0008027062a 0x6600a8013001a 0x65c01f806b00f9 0x4002831501ba) (w 0x2864009800d0bb6 0xcd4448401b8092 0x162012c0050036 0x18bc03d4041804e)))))))) (q (q (q (q (q (q (w 0x21b42ac857d0097 0x6c19a833d0e9e 0x4002831501ae 0x136009800d0bb6) (w 0x342ed8041004a 0x6600c80150026 0xcd44378099003d 0xd447082311182)) (q (w 0x230c4578033111a 0x7e6dd88bf0efa 0x51c00f80c70b65 0x9c00c8dbb1172) (w 0x4c00685db0002 0x132000c015000a 0x1418a801b0636 0x104464802712b2))) (q (q (w 0x36ec464802712b2 0x4c00685db0002 0x243b64001802a 0x140138dbb0002) (w 0x4c00a800d0bb6 0x18f41b784a88003 0x169c09e81c101fa 0x194c2d48037117a)) (q (w 0x10ec3d6888d007e 0xe442b08247053e 0x113c08187fb0716 0x233418a851f0c06) (w 0xc5445b87a3118e 0xb4013800b0026 0x425a8dbb0002 0x126409d818e800b)))) (q (q (q (w 0x5bc2ac804a8013 0x22dc02c8499031e 0x24d40028001062a 0x36a006cdbb004e) (w 0x401389350012 0x1fcc0434009800a 0x2cc18183050e46 0x36ec004401592b6)) (q (w 0x4c18a85db002a 0x3ba004c00d000a 0x474001800d9b76 0xe0008009000a) (w 0x7d410b803b01bd 0x12406c8b2901c2 0xb5c02d851f0ff6 0x5a00cc52506d6))) (q (q (w 0x90c0c7838f0afa 0x304442800f052a 0x286418a802711e6 0x16c024871b01b2) (w 0xcdc292836b05ae 0x2cdc00c833b067a 0x143668009023a 0x5e00980010ce6)) (q (w 0x13c00dc1790515 0x2c7c024871b0ba2 0x14941b582d700b6 0x15f4242401f8676) (w 0x220c00e803f001e 0x36450c8315004e 0x2cdc00c833d0092 0x143668009023a))))) (q (q (q (q (w 0x7600180010ce6 0x7d441287970689 0x742e8801f0336 0x6419b833b002e) (w 0x1b3408e8673166e 0x4292836b163e 0xc00482d7000a 0x1744010801a8007)) (q (w 0x1fec58f80490e36 0xdac16b805b0a3e 0xa00bc33b0a4a 0xc542ed80151b76) (w 0x33d2001c0050026 0x8543648b29066a 0x177c06585fd03fa 0x10a00cc617023a))) (q (q (w 0x19cc2c784bd016a 0x6e30b8a530ab2 0x40c01f829f0819 0xcd459b801b01ba) (w 0x185c00c899d1b76 0x4c18a80270006 0x12406c86cd023a 0xe00280010012)) (q (w 0x1b245d884390199 0x177c2fd80d103fa 0x1430b811d0026 0x9e41bb40098002) (w 0x20943a4824f14d2 0x237417e819b046e 0x236c4ab826512aa 0x16c58f80490e36)))) (q (q (q (w 0xa00cc52506d6 0x2e6c006401b808a 0x12406c801b05ae 0x1408e8003005e) (w 0x5c6d4400d8002 0xf4c1bb8dbb03ee 0x6c16b800d0032 0x19cc01380490e36)) (q (w 0xa400286cd0002 0x2932006c0030026 0xfbc2908303014e 0x1af4527895b0166) (w 0x4c18a85db001a 0x1e0018007000a 0xfd406640098012 0x185c0048a5300ee))) (q (q (w 0x9c0028003000e 0x76c45a40018002 0x36ec013800b0002 0x12fc36f811e8007) (w 0x191c329822510a6 0xfa002c92f08d6 0x242c49380551496 0x22d445f880d000a)) (q (w 0xc0008027123e 0x166dd81db0bba 0x19a003c4bf0849 0x2604e80110062) (w 0x17b429d86770125 0x149458f83fd0e4e 0x320c0928852801b 0x3425c401189be)))))) (q (q (q (q (w 0x1fec4e2844d0c72 0x4404080070a3e 0x282c00485a307f6 0x4044978027123e) (w 0x14f452389af125a 0xc00280011256 0x16dc0468550800f 0x1d0c07e8615007e)) (q (w 0x40448e8007124e 0xc292836b135e 0x36ec00088b5000a 0xac3ce400583b6) (w 0x11c01c892702e6 0x2474013891f00c6 0x1400a85db116a 0x28a003c0030002))) (q (q (w 0x1d3c1b285591396 0x33e426a8121066a 0x1e425f80c310a6 0x1400a85db000e) (w 0x2474013891f0006 0x76c00088b5125e 0x1cc426040059b76 0x1e425f88530552)) (q (w 0x2bfa003c92f02aa 0x1e00385df0e4a 0x4040e484990109 0x247c48e88b5000e) (w 0x142f48003004e 0x1e6dd81db0002 0x2612483f50105 0x1842cf8b85141d)))) (q (q (q (w 0x3430a8926801b 0x448e800911ce 0x26742ac85c48013 0xaa409083350e9e) (w 0x247c00484bf10a6 0x14003892f004e 0x405f80010006 0x421b400383b6)) (q (w 0x421b8002800b 0x408080528007 0xc24c80270016 0xe0ed8001017e) (w 0x76c48f800f1169 0x1e0018001004e 0x22d4005803d0045 0xc0008027123e))) (q (w 0x146dd800703b6 0x272 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h97 h110 h112 h114 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 (R u65 Z864 65) 82),Z1754,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z315,Z3930,Z315,Z315⟩,(R u82 Z1113 82),(R u34 Z1917 34),(R Z2883 u55 55)⟩,⟨⟨Z516,Z4014,Z516,Z516⟩,(R u18 Z1306 18),Z2091,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z657,Z4116,Z657,Z657⟩,(R u95 Z1475 95),Z2269,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,Z1791,Z2683⟩,⟨⟨Z344,Z3951,Z344,Z344⟩,Z1196,Z1971,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z548,Z4036,Z548,Z548⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2145 98),Z3384⟩,⟨⟨(R u110 Z717 110),Z4153,(R u110 Z717 110),(R u110 Z717 110)⟩,(R u126 Z1533 126),(R u110 Z2362 110),Z3670⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3884,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1837 98),Z2732⟩,⟨⟨Z403,Z3971,Z403,Z403⟩,Z1225,Z2014,Z2995⟩,⟨⟨Z611,Z4059,Z611,Z611⟩,Z1403,(R Z2195 u59 59),Z3465⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1592 95) 127),(R u63 Z2402 63),Z3724⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3910,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,Z1880,(R u126 Z2781 126)⟩,⟨⟨(R u65 Z447 65),Z3991,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,Z2047,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z630,Z4081,Z630,Z630⟩,Z1439,(R u48 Z2229 48),Z3572⟩,⟨(R u48 Z795 48),(R u95 Z1637 95),(R u34 (R u18 Z2551 18) 34),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z902 82),Z1766,Z2653⟩,⟨⟨Z329,Z3937,Z329,Z329⟩,(R u82 Z1121 82),(R u98 Z1937 98),Z2901⟩,⟨⟨Z522,(R Z4020 u23 23),Z522,Z522⟩,(R u82 Z1325 82),Z2100,Z3321⟩,⟨⟨Z664,Z4122,Z664,Z664⟩,(R Z1498 u125 125),Z2276,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R Z1796 u97 97),Z2693⟩,⟨⟨Z349,Z3957,Z349,Z349⟩,Z1202,(R Z1984 u55 55),Z2946⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,Z1369,(R u110 (R u98 Z2154 98) 110),Z3417⟩,⟨⟨Z726,Z4158,Z726,Z726⟩,Z1538,(R u126 (R u110 Z2374 110) 126),Z3684⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3896,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1012 82),(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z411 1),Z3977,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1229,(R u48 Z2020 48),(R u126 Z3004 126)⟩,⟨⟨Z615,Z4063,Z615,Z615⟩,Z1412,Z2205,Z3491⟩,⟨Z780,(R u127 (R u95 Z1598 95) 127),(R u48 (R Z2459 u46 46) 48),Z3733⟩⟩,⟨⟨⟨Z244,Z3915,Z244,Z244⟩,Z1074,Z1888,(R u126 Z2788 126)⟩,⟨⟨Z455,Z3996,Z455,Z455⟩,Z1277,(R Z2063 u112 112),(R Z3123 u128 128)⟩,⟨⟨Z634,Z4095,Z634,Z634⟩,Z1443,(R u48 Z2235 48),Z3578⟩,⟨Z808,(R u34 (R u1 Z1668 1) 34),Z2594,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3829,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),Z1777,Z2670⟩,⟨⟨Z333,Z3942,Z333,Z333⟩,(R u95 Z1160 95),(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z529,(R Z4026 u23 23),Z529,Z529⟩,(R u82 Z1334 82),Z2109,Z3327⟩,⟨⟨Z668,Z4129,Z668,Z668⟩,Z1503,(R (R Z2300 u46 46) u61 61),Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z981 18),(R u34 Z1810 34),(R Z2699 u114 114)⟩,⟨⟨Z378,Z3962,Z378,Z378⟩,Z1214,Z1997,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,(R u95 Z1379 95),(R u98 Z2163 98),Z3447⟩,⟨⟨(R Z748 u31 31),Z4163,(R Z748 u31 31),(R Z748 u31 31)⟩,(R u126 Z1542 126),(R u63 (R u48 Z2388 48) 63),Z3697⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3900 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,Z1855,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),(R Z3982 u23 23),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1239,(R u48 Z2028 48),Z3087⟩,⟨⟨Z619,Z4069,Z619,Z619⟩,Z1427,(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨Z785,Z1617,Z2499,Z3739⟩⟩,⟨⟨⟨Z287,Z3921,Z287,Z287⟩,(R u18 Z1083 18),Z1898,(R Z2802 u114 114)⟩,⟨⟨(R Z483 u2 2),Z4006,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1288,Z2070,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z645,Z4104,Z645,Z645⟩,Z1453,(R u48 Z2242 48),Z3591⟩,⟨Z820,(R u34 Z1723 34),(R (R Z2619 u55 55) u59 59),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,Z937,Z1781,Z2679⟩,⟨⟨Z340,Z3946,Z340,Z340⟩,(R u95 Z1169 95),Z1958,Z2920⟩,⟨⟨Z536,(R Z4031 u23 23),Z536,Z536⟩,Z1344,(R u34 Z2119 34),Z3337⟩,⟨⟨Z702,Z4143,Z702,Z702⟩,(R Z1525 u62 62),(R u110 Z2311 110),Z3644⟩⟩,⟨⟨⟨Z172,Z3880,Z172,Z172⟩,(R u82 Z997 82),(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z388,Z3966,Z388,Z388⟩,Z1218,(R (R Z2009 u111 111) u119 119),(R Z2990 u62 62)⟩,⟨⟨Z597,Z4053,Z597,Z597⟩,Z1398,Z2179,Z3460⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1583 95) 127),(R u63 Z2396 63),Z3718⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3904,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1057,Z1868,Z2763⟩,⟨⟨(R u65 Z440 65),Z3986,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1251,Z2040,(R Z3094 u59 59)⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,Z1433,Z2223,Z3521⟩,⟨(R u48 Z790 48),(R Z1629 u31 31),Z2525,Z3760⟩⟩,⟨⟨⟨Z300,Z3925,Z300,Z300⟩,(R u18 Z1094 18),(R Z1903 u97 97),Z2875⟩,⟨⟨Z498,Z4010,Z498,Z498⟩,(R u18 Z1299 18),Z2083,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z651,Z4110,Z651,Z651⟩,(R (R Z1470 u31 31) u61 61),Z2257,Z3602⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2630,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3810,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z866 65) 82),Z1763,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z318,Z3934,Z318,Z318⟩,(R u82 Z1114 82),(R u34 Z1918 34),(R Z2884 u55 55)⟩,⟨⟨Z517,(R Z4017 u23 23),Z517,Z517⟩,(R u82 Z1316 82),Z2093,Z3317⟩,⟨⟨Z659,Z4119,Z659,Z659⟩,Z1478,(R Z2270 u112 112),Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3845,(R u65 Z115 65),(R u65 Z115 65)⟩,Z964,Z1792,Z2690⟩,⟨⟨Z345,Z3953,Z345,Z345⟩,Z1197,(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z551,Z4038,Z551,Z551⟩,(R (R Z1366 u31 31) u59 59),(R u110 (R u98 Z2148 98) 110),Z3385⟩,⟨⟨Z718,Z4154,Z718,Z718⟩,Z1534,(R u126 (R u110 Z2363 110) 126),Z3680⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3885,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1838 98),Z2736⟩,⟨⟨Z404,Z3973,Z404,Z404⟩,Z1226,(R u48 Z2016 48),(R u126 Z2997 126)⟩,⟨⟨Z612,Z4060,Z612,Z612⟩,Z1404,(R Z2196 u59 59),Z3467⟩,⟨Z777,(R u127 (R u95 Z1594 95) 127),(R u48 Z2453 48),Z3725⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3912,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,Z1881,Z2782⟩,⟨⟨(R u65 Z449 65),Z3993,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z631,Z4083,Z631,Z631⟩,Z1440,(R u48 Z2230 48),Z3574⟩,⟨(R u48 Z796 48),(R Z1658 u128 128),(R u34 (R u18 Z2557 18) 34),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),Z1768,Z2655⟩,⟨⟨Z330,Z3938,Z330,Z330⟩,Z1126,(R u98 Z1938 98),Z2904⟩,⟨⟨Z524,(R Z4022 u23 23),Z524,Z524⟩,(R u82 Z1328 82),Z2102,Z3323⟩,⟨⟨Z665,Z4125,Z665,Z665⟩,Z1500,Z2294,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),Z1799,(R Z2695 u114 114)⟩,⟨⟨Z350,Z3958,Z350,Z350⟩,(R Z1205 u23 23),Z1985,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z558,Z4044,Z558,Z558⟩,Z1370,(R u98 Z2157 98),Z3424⟩,⟨⟨Z729,Z4159,Z729,Z729⟩,(R u126 Z1539 126),(R u126 (R u110 Z2375 110) 126),Z3686⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3897,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1021,Z1850,(R Z2749 u119 119)⟩,⟨⟨(R u1 Z415 1),Z3978,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1230,Z2021,(R Z3015 u114 114)⟩,⟨⟨Z616,Z4065,Z616,Z616⟩,Z1413,Z2211,Z3493⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1599 95) 127),(R u48 Z2460 48),Z3735⟩⟩,⟨⟨⟨Z275,Z3916,Z275,Z275⟩,Z1076,Z1892,(R u126 Z2793 126)⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,Z1280,Z2064,(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨Z637,Z4097,Z637,Z637⟩,Z1445,(R u48 Z2236 48),Z3579⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),Z2597,Z3786⟩⟩⟩,⟨⟨⟨⟨Z88,Z3830,Z88,Z88⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1778,Z2671⟩,⟨⟨Z334,(R Z3943 u23 23),Z334,Z334⟩,Z1161,(R u110 (R u98 Z1948 98) 110),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z530,(R Z4028 u23 23),Z530,Z530⟩,Z1337,(R Z2112 u97 97),Z3328⟩,⟨⟨Z671,Z4130,Z671,Z671⟩,Z1506,(R Z2302 u61 61),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z982 18),(R u34 Z1811 34),Z2700⟩,⟨⟨Z382,(R Z3963 u23 23),Z382,Z382⟩,Z1215,(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨Z581,Z4048,Z581,Z581⟩,(R u95 Z1384 95),Z2170,Z3452⟩,⟨⟨(R Z749 u31 31),Z4165,(R Z749 u31 31),(R Z749 u31 31)⟩,(R u126 Z1545 126),(R u63 (R u48 Z2390 48) 63),Z3703⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3901,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1044 u23 23),Z1860,Z2753⟩,⟨⟨(R u1 Z423 1),Z3983,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R u48 Z2029 48),Z3091⟩,⟨⟨Z621,Z4071,Z621,Z621⟩,Z1429,(R Z2220 u123 123),Z3500⟩,⟨(R u48 Z786 48),Z1618,Z2511,Z3741⟩⟩,⟨⟨⟨Z288,(R Z3922 u23 23),Z288,Z288⟩,(R u18 Z1087 18),(R Z1899 u97 97),Z2859⟩,⟨⟨Z486,Z4007,Z486,Z486⟩,(R u18 Z1290 18),Z2076,(R u63 Z3235 63)⟩,⟨⟨Z646,Z4106,Z646,Z646⟩,Z1464,Z2247,Z3595⟩,⟨(R Z826 u112 112),(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3837,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z940 u23 23),Z1782,Z2680⟩,⟨⟨Z341,Z3947,Z341,Z341⟩,(R u95 Z1172 95),Z1959,Z2921⟩,⟨⟨Z542,(R Z4032 u23 23),Z542,Z542⟩,Z1349,(R u34 Z2125 34),Z3339⟩,⟨⟨(R u110 Z713 110),Z4145,(R u110 Z713 110),(R u110 Z713 110)⟩,(R Z1526 u62 62),Z2320,Z3651⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,(R u82 Z998 82),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z400,Z3967,Z400,Z400⟩,Z1222,(R (R Z2010 u111 111) u119 119),(R Z2991 u62 62)⟩,⟨⟨Z599,Z4054,Z599,Z599⟩,Z1399,Z2185,Z3462⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1586 95) 127),(R u63 Z2398 63),Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3906,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1059,Z1872,Z2769⟩,⟨⟨(R u65 Z441 65),Z3987,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1254,Z2041,(R Z3096 u59 59)⟩,⟨⟨Z626,Z4076,Z626,Z626⟩,Z1436,(R u48 Z2224 48),Z3524⟩,⟨Z791,(R Z1630 u31 31),(R (R Z2537 u97 97) u114 114),Z3761⟩⟩,⟨⟨⟨Z302,Z3926,Z302,Z302⟩,(R u82 Z1103 82),Z1905,Z2878⟩,⟨⟨(R Z510 u66 66),Z4011,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1302 18),Z2086,(R u63 Z3271 63)⟩,⟨⟨Z652,Z4111,Z652,Z652⟩,(R (R Z1471 u31 31) u61 61),Z2258,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2641 u119 119) u123 123),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R Z900 u2 2) 18),Z1764,Z2647⟩,⟨⟨(R Z323 u23 23),Z3935,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1115 82),(R u98 Z1932 98),Z2897⟩,⟨⟨Z518,(R Z4018 u23 23),Z518,Z518⟩,(R u82 Z1319 82),Z2094,Z3318⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,(R u95 Z1484 95),(R Z2271 u112 112),Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,(R Z1794 u97 97),Z2691⟩,⟨⟨Z346,Z3955,Z346,Z346⟩,Z1199,(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z554,Z4039,Z554,Z554⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2151 98),Z3390⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,(R u126 Z1535 126),(R u110 Z2364 110),Z3682⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3886,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1839 98),Z2745⟩,⟨⟨Z405,Z3975,Z405,Z405⟩,Z1227,Z2017,(R u126 Z2998 126)⟩,⟨⟨Z613,Z4061,Z613,Z613⟩,Z1406,Z2198,Z3488⟩,⟨Z778,(R u127 (R u95 Z1595 95) 127),(R u48 (R Z2456 u46 46) 48),Z3726⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3913,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1071,Z1882,Z2783⟩,⟨⟨(R u65 Z450 65),Z3994,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1271,Z2056,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z632,Z4091,Z632,Z632⟩,Z1441,Z2231,Z3575⟩,⟨(R u48 Z797 48),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),Z1769,Z2656⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,(R u95 Z1157 95),(R u110 (R u98 Z1942 98) 110),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z525,(R Z4023 u23 23),Z525,Z525⟩,(R u82 Z1329 82),Z2103,Z3324⟩,⟨⟨Z666,Z4127,Z666,Z666⟩,Z1501,(R (R Z2297 u46 46) u61 61),Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z972 18),(R u34 Z1801 34),(R Z2696 u114 114)⟩,⟨⟨Z351,Z3959,Z351,Z351⟩,Z1211,Z1988,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z559,Z4045,Z559,Z559⟩,(R u95 Z1372 95),(R u110 (R u98 Z2160 98) 110),Z3437⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,Z1540,(R (R u110 Z2377 110) u112 112),Z3688⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3898,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,Z1852,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z417 1),Z3979,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R u48 Z2025 48),Z3071⟩,⟨⟨Z617,Z4067,Z617,Z617⟩,Z1420,(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨Z783,(R u95 Z1600 95),(R u48 (R Z2461 u46 46) 48),Z3737⟩⟩,⟨⟨⟨Z277,Z3918,Z277,Z277⟩,(R u18 Z1077 18),Z1893,(R u126 Z2794 126)⟩,⟨⟨Z471,Z3998,Z471,Z471⟩,Z1282,Z2065,(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨Z638,Z4099,Z638,Z638⟩,Z1447,(R u48 Z2240 48),Z3582⟩,⟨Z815,(R u34 Z1714 34),(R (R Z2615 u55 55) u59 59),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,Z917,Z1779,Z2673⟩,⟨⟨Z335,Z3944,Z335,Z335⟩,(R u95 Z1163 95),(R u110 (R u98 Z1949 98) 110),(R Z2911 u128 128)⟩,⟨⟨Z531,(R Z4029 u23 23),Z531,Z531⟩,Z1341,(R Z2115 u97 97),Z3333⟩,⟨⟨(R Z694 u46 46),Z4131,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1512,(R u110 Z2307 110),Z3641⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R u18 Z983 18),(R u34 Z1813 34),Z2706⟩,⟨⟨Z385,Z3964,Z385,Z385⟩,Z1216,(R Z2006 u111 111),Z2968⟩,⟨⟨Z588,Z4050,Z588,Z588⟩,Z1394,Z2172,Z3456⟩,⟨(R Z750 u31 31),(R u126 Z1546 126),(R u63 (R u48 Z2392 48) 63),Z3706⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3902,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1046 u23 23),Z1866,Z2756⟩,⟨⟨(R u1 Z424 1),Z3984,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1247,(R u48 Z2031 48),(R Z3092 u59 59)⟩,⟨⟨Z622,Z4073,Z622,Z622⟩,Z1430,(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨(R u48 Z787 48),Z1620,Z2512,Z3756⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3923,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1088 18),(R Z1900 u97 97),Z2871⟩,⟨⟨Z489,Z4008,Z489,Z489⟩,(R u18 Z1293 18),Z2077,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z648,Z4108,Z648,Z648⟩,(R Z1468 u31 31),Z2252,Z3596⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2623,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,Z1789,Z2681⟩,⟨⟨Z342,Z3949,Z342,Z342⟩,(R Z1178 u119 119),Z1962,Z2922⟩,⟨⟨Z545,Z4034,Z545,Z545⟩,(R Z1362 u31 31),(R u34 Z2131 34),Z3341⟩,⟨⟨(R u110 Z715 110),Z4147,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u126 Z1530 126),(R (R Z2328 u111 111) u125 125),Z3661⟩⟩,⟨⟨⟨Z185,Z3882,Z185,Z185⟩,(R u82 Z1000 82),(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z401,Z3969,Z401,Z401⟩,Z1223,Z2011,(R u126 Z2992 126)⟩,⟨⟨Z600,Z4055,Z600,Z600⟩,Z1400,(R Z2191 u59 59),Z3463⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1588 95) 127),(R u63 Z2399 63),Z3721⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3907,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1063,Z1875,(R Z2778 u62 62)⟩,⟨⟨(R u65 Z443 65),Z3988,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1260,Z2043,Z3111⟩,⟨⟨Z627,Z4077,Z627,Z627⟩,Z1437,Z2226,Z3546⟩,⟨(R u48 Z792 48),(R Z1631 u31 31),(R (R Z2538 u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨Z305,Z3928,Z305,Z305⟩,(R u82 Z1107 82),(R u34 Z1906 34),(R Z2880 u55 55)⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,(R u18 Z1303 18),Z2088,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z653,Z4112,Z653,Z653⟩,(R (R Z1473 u31 31) u61 61),Z2259,Z3614⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R (R Z2642 u119 119) u123 123),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z901 82),Z1765,Z2652⟩,⟨⟨Z328,Z3936,Z328,Z328⟩,(R u82 Z1120 82),(R u110 (R u98 Z1936 98) 110),Z2898⟩,⟨⟨Z519,(R Z4019 u23 23),Z519,Z519⟩,(R u82 Z1323 82),Z2096,Z3319⟩,⟨⟨Z663,Z4121,Z663,Z663⟩,(R u95 Z1487 95),(R Z2275 u112 112),Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R Z1795 u97 97),Z2692⟩,⟨⟨Z347,Z3956,Z347,Z347⟩,Z1200,(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z556,Z4040,Z556,Z556⟩,(R u95 Z1368 95),(R u98 Z2152 98),Z3399⟩,⟨⟨Z725,Z4156,Z725,Z725⟩,(R u126 Z1536 126),(R u126 (R u110 Z2365 110) 126),Z3683⟩⟩,⟨⟨⟨Z194,Z3895,Z194,Z194⟩,(R u82 Z1011 82),(R u98 Z1840 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z406,Z3976,Z406,Z406⟩,Z1228,(R u48 Z2019 48),(R u126 Z3003 126)⟩,⟨⟨Z614,Z4062,Z614,Z614⟩,Z1407,Z2200,Z3489⟩,⟨Z779,(R u127 (R u95 Z1597 95) 127),(R u48 (R Z2458 u46 46) 48),Z3730⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3914,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1072,Z1886,(R u126 Z2787 126)⟩,⟨⟨(R u65 Z452 65),Z3995,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,(R Z2059 u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z633,Z4093,Z633,Z633⟩,Z1442,Z2233,Z3577⟩,⟨Z804,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z907 82),Z1770,Z2665⟩,⟨⟨Z332,Z3941,Z332,Z332⟩,Z1158,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z528,(R Z4024 u23 23),Z528,Z528⟩,(R u82 Z1331 82),Z2106,Z3325⟩,⟨⟨Z667,Z4128,Z667,Z667⟩,Z1502,(R (R Z2299 u46 46) u61 61),Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z974 18),(R u34 Z1802 34),(R Z2697 u114 114)⟩,⟨⟨Z352,Z3961,Z352,Z352⟩,Z1212,Z1991,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z564,Z4046,Z564,Z564⟩,(R u95 Z1373 95),(R u110 (R u98 Z2161 98) 110),Z3439⟩,⟨⟨(R Z747 u31 31),Z4162,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u126 Z1541 126),(R u63 (R u48 Z2385 48) 63),Z3690⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3899,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1032,Z1854,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z420 1),(R Z3981 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1236,(R u48 Z2026 48),Z3085⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,Z1424,(R Z2218 u111 111),Z3496⟩,⟨(R u48 Z784 48),Z1606,Z2488,Z3738⟩⟩,⟨⟨⟨Z282,Z3919,Z282,Z282⟩,(R u18 Z1081 18),Z1894,(R u126 Z2799 126)⟩,⟨⟨Z472,Z4005,Z472,Z472⟩,Z1285,Z2067,(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨Z639,Z4103,Z639,Z639⟩,Z1452,(R u48 Z2241 48),Z3589⟩,⟨Z817,(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3833,(R u1 Z99 1),(R u1 Z99 1)⟩,Z926,Z1780,Z2678⟩,⟨⟨Z336,Z3945,Z336,Z336⟩,Z1167,(R u98 Z1950 98),Z2912⟩,⟨⟨Z532,(R Z4030 u23 23),Z532,Z532⟩,Z1343,Z2117,Z3335⟩,⟨⟨(R Z695 u46 46),Z4141,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1514,(R u110 Z2309 110),Z3642⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3875,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z985 18),(R u98 Z1826 98),Z2707⟩,⟨⟨Z386,Z3965,Z386,Z386⟩,Z1217,(R (R Z2008 u111 111) u119 119),Z2969⟩,⟨⟨Z590,Z4051,Z590,Z590⟩,Z1395,Z2174,Z3458⟩,⟨(R u95 Z753 95),Z1547,(R u63 Z2394 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3903,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1053,Z1867,Z2757⟩,⟨⟨(R u1 Z426 1),Z3985,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,Z2034,(R Z3093 u59 59)⟩,⟨⟨Z624,Z4074,Z624,Z624⟩,Z1432,(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z789,Z1623,Z2513,Z3758⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3924,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R Z1901 u97 97),Z2872⟩,⟨⟨Z497,Z4009,Z497,Z497⟩,(R u18 Z1297 18),Z2080,(R u63 Z3269 63)⟩,⟨⟨Z650,Z4109,Z650,Z650⟩,(R (R Z1469 u31 31) u61 61),Z2253,Z3598⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2624,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,Z952,Z1790,Z2682⟩,⟨⟨Z343,Z3950,Z343,Z343⟩,Z1182,Z1965,Z2932⟩,⟨⟨Z547,Z4035,Z547,Z547⟩,(R (R Z1363 u31 31) u59 59),(R u34 Z2132 34),Z3359⟩,⟨⟨(R u110 Z716 110),Z4149,(R u110 Z716 110),(R u110 Z716 110)⟩,Z1532,(R u126 (R u110 Z2361 110) 126),Z3663⟩⟩,⟨⟨⟨Z187,Z3883,Z187,Z187⟩,(R u82 Z1007 82),(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z402,Z3970,Z402,Z402⟩,Z1224,(R u48 Z2013 48),Z2994⟩,⟨⟨Z605,Z4057,Z605,Z605⟩,Z1401,(R Z2193 u59 59),Z3464⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1589 95) 127),(R u63 Z2401 63),Z3722⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3908,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,Z1877,(R Z2779 u62 62)⟩,⟨⟨(R u65 Z446 65),Z3989,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,Z2044,Z3112⟩,⟨⟨Z628,Z4079,Z628,Z628⟩,Z1438,(R u48 Z2228 48),Z3559⟩,⟨(R u48 Z793 48),(R u95 Z1634 95),(R (R Z2539 u97 97) u114 114),Z3763⟩⟩,⟨⟨⟨Z309,Z3929,Z309,Z309⟩,(R u82 Z1109 82),(R u34 Z1911 34),(R Z2881 u55 55)⟩,⟨⟨Z513,Z4013,Z513,Z513⟩,(R u18 Z1305 18),Z2089,(R u63 Z3273 63)⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,(R u95 Z1474 95),Z2265,Z3615⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R Z2644 u123 123),Z3806⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
