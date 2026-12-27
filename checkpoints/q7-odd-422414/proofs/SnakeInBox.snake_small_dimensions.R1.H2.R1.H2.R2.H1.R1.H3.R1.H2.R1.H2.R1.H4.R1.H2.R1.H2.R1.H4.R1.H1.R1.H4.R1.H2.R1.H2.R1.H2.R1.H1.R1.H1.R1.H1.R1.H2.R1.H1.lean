import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772796967) (lf 139104396091565) (lf 15704768618)) (node (lf 12013756563) (lf 7084401006900703232156) (lf 7986896999) (lf 138550948364346)) (node (lf 1482915) (lf 13893198023) (lf 3244315) (lf 1482915)) (node (lf 1433647) (lf 106993846205060452603936802) (lf 3457387) (lf 1433647))) (node (node (lf 11208351879) (lf 66524279136309) (lf 70926084186217) (lf 14630469667)) (node (lf 118209782210711) (lf 811075) (lf 136905574121656) (lf 16107044931)) (node (lf 127005875314855) (lf 133605361361107) (lf 3162419) (lf 127005875314855)) (node (lf 96218744414351) (lf 65427854647335) (lf 3424633) (lf 96218744414351))) (node (node (lf 11476885643) (lf 33539064487979) (lf 111830139851395168316571698) (lf 117659421818926)) (node (lf 120409073885339) (lf 126457663250566) (lf 114852675792889672121417788) (lf 128657222615126)) (node (lf 15637881001) (lf 12618104422856248672326) (lf 3342661) (lf 15637881001)) (node (lf 132504104607913) (lf 108807751456828358694338600) (lf 3473791) (lf 132504104607913))) (node (node (lf 113811198828687) (lf 68723570860085) (lf 68727597867061) (lf 126456051843126)) (node (lf 87421510402190) (lf 1679437) (lf 14093889000144529768510) (lf 16912449637)) (node (lf 129205167022219) (lf 104576584825608357357961242) (lf 3359067) (lf 129205167022219)) (node (lf 133603213598867) (lf 130307900334283) (lf 16107405424) (lf 133603213598867)))) (node (node (node (lf 1204363) (lf 93696104730989123407855638) (lf 1974507) (lf 16912728188)) (node (lf 116560313360530) (lf 4228341815) (lf 7986798647) (lf 14631305306)) (node (lf 98967590600866) (lf 1974477) (lf 3326245) (lf 98967590600866)) (node (lf 25841409253391) (lf 128658297348258) (lf 3375473) (lf 25841409253391))) (node (node (lf 13356032135) (lf 8120639541) (lf 1657395039200706608) (lf 15704342563)) (node (lf 466967) (lf 1736908) (lf 8389615675) (lf 117661569302606)) (node (lf 6715398561535624495238) (lf 133605361344659) (lf 3473719) (lf 6715398561535624495238)) (node (lf 792729753094504590) (lf 13208400238163494748198) (lf 3187075) (lf 792729753094504590))) (node (node (lf 112161729912970) (lf 94905178124558541550600218) (lf 133605898215603) (lf 128654538260526)) (node (lf 120407194820747) (lf 58829979639883) (lf 16980541628) (lf 138552827412566)) (node (lf 58827831877675) (lf 14430134471) (lf 3440975) (lf 58827831877675)) (node (lf 63225878454323) (lf 131957033582760) (lf 1277987) (lf 63225878454323))) (node (node (lf 1812127763) (lf 106115557187741) (lf 139104664576213) (lf 136351656640566)) (node (lf 87421510402190) (lf 15906480331) (lf 3162371) (lf 136354877866086)) (node (lf 1417261) (lf 14698561738) (lf 3514795) (lf 1417261)) (node (lf 8929061900174174208146) (lf 1941613) (lf 1294371) (lf 8929061900174174208146)))) (node (node (node (lf 1105927) (lf 101717107957911) (lf 1925351) (lf 12215148598)) (node (lf 5838921751) (lf 106115490054320) (lf 66528306077753) (lf 16241918066)) (node (lf 56628540153895) (lf 63228026216531) (lf 3326247) (lf 56628540153895)) (node (lf 11142112670088899641358) (lf 860261) (lf 3482023) (lf 11142112670088899641358))) (node (node (lf 5033287691) (lf 106115288719529) (lf 16175177905) (lf 16241680498)) (node (lf 1270046982567772170) (lf 56630687948871) (lf 8255266907) (lf 128656685744206)) (node (lf 1384489) (lf 1744981) (lf 3391803) (lf 1384489)) (node (lf 62125695688745) (lf 15503777959) (lf 3416479) (lf 62125695688745))) (node (node (lf 3154239495) (lf 103916399583387) (lf 1099011914909499570) (lf 138550143057966)) (node (lf 6862900449933387776138) (lf 120410416455883) (lf 1056863) (lf 133055537627226)) (node (lf 58827831861259) (lf 1761493) (lf 3293523) (lf 58827831861259)) (node (lf 92487031301390908245950482) (lf 59930565173291) (lf 12483526714) (lf 92487031301390908245950482))) (node (node (lf 5570256915) (lf 139100906021037) (lf 1135043461982863540) (lf 113262180548666)) (node (lf 811043) (lf 1504253957890457670) (lf 3293443) (lf 136355146301546)) (node (lf 11879686315) (lf 120410617757850) (lf 3359079) (lf 11879686315)) (node (lf 12685058227) (lf 68727060930637) (lf 12483543098) (lf 12685058227)))) (node (node (node (lf 4764917767) (lf 101167352135830) (lf 1892527) (lf 1573027)) (node (lf 118208171532435) (lf 12953518256) (lf 13872528070710259417144) (lf 14362001475)) (node (lf 88858040197222780681601030) (lf 102158438002440724053245970) (lf 3440943) (lf 88858040197222780681601030)) (node (lf 11879702699) (lf 65427989127267) (lf 3424627) (lf 11879702699))) (node (node (lf 10403029131) (lf 136902151184553) (lf 63228563054643) (lf 102266258800686)) (node (lf 120407194837147) (lf 127008023109831) (lf 68727329235005) (lf 138552290541646)) (node (lf 12416524455) (lf 16443416787) (lf 3350935) (lf 12416524455)) (node (lf 106114751783085) (lf 62129454243881) (lf 3359103) (lf 106114751783085))) (node (node (lf 96217938911371) (lf 103366643826842) (lf 68727597867123) (lf 113261912113206)) (node (lf 103364630364308) (lf 120410416439435) (lf 1007679) (lf 15704342629)) (node (lf 102815948431499) (lf 16644751572) (lf 3424599) (lf 102815948431499)) (node (lf 133603213615283) (lf 13355992207901063725098) (lf 14631010394) (lf 133603213615283))) (node (node (lf 12013707411) (lf 106115557073053) (lf 8121147507) (lf 128655343566906)) (node (lf 1859747) (lf 1695947) (lf 3482023) (lf 138554572243056)) (node (lf 11879686285) (lf 6376087631) (lf 3178857) (lf 11879686285)) (node (lf 16443187381) (lf 139104127639757) (lf 14362591318) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 31339772796951) (lf 139104127393965) (lf 16107421808)) (node (lf 14161240211) (lf 9298023808194401697964) (lf 7986896983) (lf 1572931)) (node (lf 1417385) (lf 13893197967) (lf 3178789) (lf 1417385)) (node (lf 26941189349415) (lf 106994141352965631956762658) (lf 3506539) (lf 26941189349415))) (node (node (lf 13355835527) (lf 3825655849) (lf 62129722695729) (lf 14631067738)) (node (lf 118209782145159) (lf 696393) (lf 8389615731) (lf 16241279043)) (node (lf 100617059360903) (lf 133605361377491) (lf 3359031) (lf 100617059360903)) (node (lf 11745452199) (lf 13208400238713586335814) (lf 3449251) (lf 11745452199))) (node (node (lf 13624369291) (lf 32439015923739) (lf 134706483716307) (lf 119858445107246)) (node (lf 102815008776339) (lf 7047028807) (lf 139104664527037) (lf 131955757547606)) (node (lf 8560118009301034123400) (lf 12618104422856248672278) (lf 3293511) (lf 8560118009301034123400)) (node (lf 1080961229026328744) (lf 136905372803303) (lf 3506559) (lf 1080961229026328744))) (node (node (lf 927837190347636870) (lf 68723570860077) (lf 139104933028083) (lf 128655075131446)) (node (lf 10671571094) (lf 7315497035) (lf 8658067577) (lf 128658296356966)) (node (lf 6862972516324592599178) (lf 104576584825608357357895706) (lf 3391835) (lf 6862972516324592599178)) (node (lf 6863008549520194945170) (lf 15772442827) (lf 16241623154) (lf 6863008549520194945170)))) (node (node (node (lf 1335435) (lf 93696104730989123407757334) (lf 1974503) (lf 11677319203)) (node (lf 1237015) (lf 4228341807) (lf 7986667575) (lf 15436611686)) (node (lf 1368103) (lf 16107815116) (lf 3162407) (lf 1368103)) (node (lf 34637770711055) (lf 133056343859362) (lf 3408241) (lf 34637770711055))) (node (node (lf 1138699) (lf 8120639529) (lf 1657395039200673840) (lf 15704809578)) (node (lf 1269787) (lf 1630279) (lf 8255332459) (lf 119860592590926)) (node (lf 8486285992611741450374) (lf 981902380739747986) (lf 3506487) (lf 8486285992611741450374)) (node (lf 1450033) (lf 15638257891) (lf 3219847) (lf 1450033))) (node (node (lf 1171471) (lf 94905178124557991190806554) (lf 134156727894226) (lf 131953073193006)) (node (lf 120409073901723) (lf 50033081278475) (lf 16980476092) (lf 126458467762266)) (node (lf 32438747488267) (lf 14430134423) (lf 3457359) (lf 32438747488267)) (node (lf 32439284424723) (lf 136355549880488) (lf 1335452) (lf 32439284424723))) (node (node (lf 3422740499) (lf 139101174472891) (lf 139104664576181) (lf 138550679928886)) (node (lf 319523) (lf 1941709) (lf 3187075) (lf 138553901154406)) (node (lf 3288703019) (lf 120410617757850) (lf 3162467) (lf 3288703019)) (node (lf 1482805) (lf 68727060930667) (lf 1335454) (lf 1482805)))) (node (node (node (lf 1543626759) (lf 101717107859607) (lf 1925327) (lf 12482723875)) (node (lf 47832446984211) (lf 106115490054320) (lf 13872528070710259515496) (lf 16644571256)) (node (lf 30239724199943) (lf 50033618214931) (lf 3244331) (lf 30239724199943)) (node (lf 11142112669538808283150) (lf 893029) (lf 3539313) (lf 11142112669538808283150))) (node (node (lf 2885902347) (lf 136902151184567) (lf 1990771) (lf 16644333688)) (node (lf 87421711769747) (lf 47834057990151) (lf 8255266875) (lf 131955220676686)) (node (lf 7046766631) (lf 6241820755) (lf 3440955) (lf 7046766631)) (node (lf 7583703087) (lf 1044962122311188646) (lf 3441021) (lf 7583703087))) (node (node (lf 5301985295) (lf 102816351084699) (lf 1099011914909499570) (lf 102266795671606)) (node (lf 8043618171440365453450) (lf 129207314784459) (lf 1056831) (lf 136354072559706)) (node (lf 90068884478223274941366282) (lf 16711868629) (lf 3342675) (lf 90068884478223274941366282)) (node (lf 102816619602099) (lf 59930564976683) (lf 1573020) (lf 102816619602099))) (node (node (lf 5570453523) (lf 139100906021021) (lf 1117027414004367540) (lf 117660227125306)) (node (lf 1368227) (lf 1504253957890457614) (lf 3326211) (lf 138554169589866)) (node (lf 12684992683) (lf 68725718605909) (lf 3424615) (lf 12684992683)) (node (lf 16443154611) (lf 68727060930605) (lf 1573022) (lf 16443154611)))) (node (node (node (lf 4765048839) (lf 101167352037526) (lf 1695919) (lf 13825761358)) (node (lf 118209782145171) (lf 581699) (lf 13872528070710125199416) (lf 14630469699)) (node (lf 88859811120682653817520134) (lf 102158438020455122562727954) (lf 3457327) (lf 88859811120682653817520134)) (node (lf 97318524477583) (lf 57731273482311) (lf 3506547) (lf 97318524477583))) (node (node (lf 10403045515) (lf 1116994424628740264) (lf 111830139851395719213367378) (lf 12886327342)) (node (lf 102814874558611) (lf 118211393151111) (lf 114852675792889672658419804) (lf 119861129461846)) (node (lf 15637749927) (lf 2007253) (lf 3547567) (lf 15637749927)) (node (lf 106114751783081) (lf 66527500754985) (lf 3383707) (lf 106114751783081))) (node (node (lf 113810124955787) (lf 103366643761306) (lf 66528306159669) (lf 117659958689846)) (node (lf 103364630364300) (lf 129207314768011) (lf 974943) (lf 16107044965)) (node (lf 129205167038635) (lf 1794139) (lf 3473751) (lf 129205167038635)) (node (lf 102816619585683) (lf 13355992207350703931434) (lf 1278053) (lf 102816619585683))) (node (node (lf 10403111059) (lf 139101174472877) (lf 8121147495) (lf 131953878499386)) (node (lf 10773348927599370633250) (lf 13893197967) (lf 3514795) (lf 136355683172466)) (node (lf 15906250925) (lf 6376054863) (lf 3309929) (lf 15906250925)) (node (lf 12685058197) (lf 139104127639725) (lf 14631026778) (lf 12685058197))))) (node (node (node (node (lf 1204359) (lf 65424633258023) (lf 1080994218401956012) (lf 16241639538)) (node (lf 14161436819) (lf 9298010295745849426076) (lf 7986896951) (lf 13825998926)) (node (lf 1482921) (lf 1695949) (lf 3227941) (lf 1482921)) (node (lf 34637904994343) (lf 106994141370980030466244642) (lf 3539307) (lf 34637904994343))) (node (node (lf 11208417415) (lf 66524279136297) (lf 1657395039200706664) (lf 15435874339)) (node (lf 963857191810515078) (lf 11953940565911115726914) (lf 8389615723) (lf 16643981379)) (node (lf 127005875364007) (lf 120410953375891) (lf 3408183) (lf 127005875364007)) (node (lf 11745452175) (lf 13208400238713586335782) (lf 3473785) (lf 11745452175))) (node (node (lf 13624500363) (lf 94905178124558541550665770) (lf 134706483716275) (lf 11677769774)) (node (lf 120407194820755) (lf 1663051) (lf 16980541676) (lf 133055269191766)) (node (lf 1400875) (lf 12618104422856248573974) (lf 3359055) (lf 1400875)) (node (lf 1466419) (lf 136904835915945) (lf 3539327) (lf 1466419))) (node (node (lf 401423) (lf 106115557187765) (lf 136905641320661) (lf 131953610063926)) (node (lf 10671571086) (lf 7315628109) (lf 8658067569) (lf 131956831289446)) (node (lf 8633859947400709554314) (lf 104576584825607806998102042) (lf 3490139) (lf 8633859947400709554314)) (node (lf 8929061901273753084066) (lf 15772442795) (lf 16644276344) (lf 8929061901273753084066)))) (node (node (node (lf 1335443) (lf 93696104730988573316399126) (lf 1974479) (lf 11678277678)) (node (lf 5838659603) (lf 4228309039) (lf 2039929) (lf 15705047146)) (node (lf 30239724216359) (lf 1728595) (lf 3211559) (lf 30239724216359)) (node (lf 11142112670088899674150) (lf 133056612294818) (lf 3441009) (lf 11142112670088899674150))) (node (node (lf 1812062219) (lf 106115288719541) (lf 1974509) (lf 16107044899)) (node (lf 50031738707987) (lf 47834058006599) (lf 8255332443) (lf 13825253454)) (node (lf 8486322021408760414342) (lf 1089988771796639890) (lf 3522871) (lf 8486322021408760414342)) (node (lf 3288719405) (lf 15504007335) (lf 3375485) (lf 3288719405))) (node (node (lf 3154239499) (lf 103916399648939) (lf 134156727894194) (lf 133052584837166)) (node (lf 120409073868947) (lf 58829174300683) (lf 1056891) (lf 128657491050586)) (node (lf 58827831894059) (lf 14430036119) (lf 3490127) (lf 58827831894059)) (node (lf 63225878470707) (lf 1925227) (lf 11678220334) (lf 63225878470707))) (node (node (lf 5570224147) (lf 139100906021045) (lf 139104933028053) (lf 12886425658)) (node (lf 352291) (lf 1679501) (lf 3195139) (lf 131957099724906)) (node (lf 4094042157) (lf 14698561690) (lf 3309923) (lf 4094042157)) (node (lf 3825639475) (lf 62129722712109) (lf 11678236718) (lf 3825639475)))) (node (node (node (lf 2617368583) (lf 100617327796375) (lf 1925295) (lf 12483584058)) (node (lf 47832446984199) (lf 12953551032) (lf 113643749955258445950943288) (lf 16913006716)) (node (lf 56628540203047) (lf 63227757748243) (lf 3359023) (lf 56628540203047)) (node (lf 97318524510375) (lf 958565) (lf 3359091) (lf 97318524510375))) (node (node (lf 5033385995) (lf 136901614297257) (lf 64329148424243) (lf 16912769148)) (node (lf 87421711769739) (lf 56630151012359) (lf 8255135803) (lf 133054732320846)) (node (lf 7046832169) (lf 7852433491) (lf 3473723) (lf 7046832169)) (node (lf 7583703085) (lf 1908841) (lf 3473789) (lf 7583703085))) (node (node (lf 43433863536651) (lf 846779546229620890) (lf 133605831098546) (lf 12886392886)) (node (lf 8043618172539877081226) (lf 120410282221707) (lf 1007735) (lf 138553095848026)) (node (lf 102816082665643) (lf 2040023) (lf 3359063) (lf 102816082665643)) (node (lf 100617462112403) (lf 13355992207901063921738) (lf 13825704014) (lf 100617462112403))) (node (node (lf 10134659219) (lf 106115557138589) (lf 1135041812513849524) (lf 119859250413626)) (node (lf 1400995) (lf 1504253957890424846) (lf 3350935) (lf 133057014022256)) (node (lf 15906218155) (lf 68725718605901) (lf 3457383) (lf 15906218155)) (node (lf 12685090997) (lf 110016824881924623227781164) (lf 1294403) (lf 12685090997)))) (node (node (node (lf 13355786375) (lf 100617260679318) (lf 1080992568866095278) (lf 14362001443)) (node (lf 100615985488007) (lf 614467) (lf 16712114361) (lf 15435874371)) (node (lf 100617059377319) (lf 120410953392339) (lf 3506479) (lf 100617059377319)) (node (lf 11879702695) (lf 57731273482279) (lf 3252619) (lf 11879702695))) (node (node (lf 11476787339) (lf 1116998273120764072) (lf 111830139851395719213367346) (lf 11677491246)) (node (lf 120407060603027) (lf 127008023044231) (lf 114852675792889672658419772) (lf 14362124374)) (node (lf 12416589993) (lf 1745045) (lf 3178821) (lf 12416589993)) (node (lf 132504104607919) (lf 66528037642313) (lf 3408255) (lf 132504104607919))) (node (node (lf 96217938911367) (lf 102816283967642) (lf 68727329415221) (lf 119858981978166)) (node (lf 103364630315148) (lf 981897982156300426) (lf 974911) (lf 16241279077)) (node (lf 102816082649227) (lf 51133398212635) (lf 3490135) (lf 102816082649227)) (node (lf 133603213631667) (lf 15906726115) (lf 15436316774) (lf 133603213631667))) (node (node (lf 12013723795) (lf 139101174472861) (lf 8121147479) (lf 133053390143546)) (node (lf 1384611) (lf 13893165199) (lf 3547567) (lf 138554706460786)) (node (lf 12684992653) (lf 1859683) (lf 3359083) (lf 12684992653)) (node (lf 16443220149) (lf 130307900154029) (lf 1294437) (lf 16443220149))))) (node (node (node (node (lf 1335431) (lf 93696104730989123407855654) (lf 1135039063399170220) (lf 16644292728)) (node (lf 99516339626131) (lf 9298023808193998979228) (lf 7986798679) (lf 14362869846)) (node (lf 1482925) (lf 1974479) (lf 3309861) (lf 1482925)) (node (lf 34637770743847) (lf 133606435250403) (lf 3342701) (lf 34637770743847))) (node (node (lf 13355901063) (lf 8120639543) (lf 13577380161132188991536) (lf 15436374118)) (node (lf 963870385950048390) (lf 1745101) (lf 8389615707) (lf 16912449603)) (node (lf 127005875298439) (lf 133605092909203) (lf 3424567) (lf 127005875298439)) (node (lf 11745419407) (lf 13208400238713586106406) (lf 3539321) (lf 11745419407))) (node (node (lf 95118293049483) (lf 94905178124558541550665754) (lf 134706483585203) (lf 126455514972206)) (node (lf 102815008776331) (lf 50033081294923) (lf 139104597409980) (lf 136353804124246)) (node (lf 32438747504683) (lf 103367511432038389123694614) (lf 3408207) (lf 32438747504683)) (node (lf 32439284441139) (lf 136905372803241) (lf 1294492) (lf 32439284441139))) (node (node (lf 1204243) (lf 106115557187757) (lf 136905641320629) (lf 133053121708086)) (node (lf 10671538318) (lf 1679563) (lf 8658034801) (lf 133056342933606)) (node (lf 8633913990596238000266) (lf 120410684874907) (lf 3318163) (lf 8633913990596238000266)) (node (lf 8929043885775664726162) (lf 1062978719843958954) (lf 16912711804) (lf 8929043885775664726162)))) (node (node (node (lf 89070240874630) (lf 101717107957927) (lf 1974447) (lf 12214255651)) (node (lf 5838659591) (lf 106115557171377) (lf 66528440393833) (lf 16107700336)) (node (lf 56628003282983) (lf 50033618231379) (lf 3309863) (lf 56628003282983)) (node (lf 11142112670088899674126) (lf 827491) (lf 3457393) (lf 11142112670088899674126))) (node (node (lf 2885804043) (lf 136901614297269) (lf 16175177905) (lf 16107462768)) (node (lf 50031738707979) (lf 56630151028807) (lf 8255332411) (lf 126457662455886)) (node (lf 8486322024707295297670) (lf 1089990970819895442) (lf 3359035) (lf 8486322024707295297670)) (node (lf 62125695688749) (lf 127008828350631) (lf 3391869) (lf 62125695688749))) (node (node (lf 5301723147) (lf 103916399648923) (lf 134156727763122) (lf 136351119769646)) (node (lf 120409073868939) (lf 58829979607051) (lf 1056887) (lf 131956025983066)) (node (lf 58827026554891) (lf 118211594469526) (lf 3539279) (lf 58827026554891)) (node (lf 63225878437907) (lf 59930565173323) (lf 12215091254) (lf 63225878437907))) (node (node (lf 3422773267) (lf 103916399599773) (lf 139104933028021) (lf 12482797626)) (node (lf 417827) (lf 1695823) (lf 3227907) (lf 133056611369066)) (node (lf 7315365933) (lf 14698496154) (lf 3342691) (lf 7315365933)) (node (lf 12416622771) (lf 68726792478765) (lf 12215107638) (lf 12416622771)))) (node (node (node (lf 4764852231) (lf 101167352135846) (lf 1892559) (lf 1572899)) (node (lf 100615985488019) (lf 12953551024) (lf 13872528070710259515448) (lf 13825065027)) (node (lf 56628540137479) (lf 102157552558725185994768402) (lf 3408175) (lf 56628540137479)) (node (lf 97318524510351) (lf 1892455) (lf 3391859) (lf 97318524510351))) (node (node (lf 9597722763) (lf 136902151184565) (lf 67627683438675) (lf 100067235512366)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 2072701) (lf 136353267253326)) (node (lf 11879653543) (lf 1745107) (lf 3522875) (lf 11879653543)) (node (lf 7583703081) (lf 66528037642343) (lf 3539325) (lf 7583703081))) (node (node (lf 43433863536647) (lf 103366643826858) (lf 2007157) (lf 12214362166)) (node (lf 86321998758028) (lf 129207314800843) (lf 1007711) (lf 15435874405)) (node (lf 96218878664843) (lf 2040021) (lf 3408215) (lf 96218878664843)) (node (lf 133602945179827) (lf 13355992207901063921706) (lf 14362574934) (lf 133602945179827))) (node (node (lf 10403094675) (lf 139101174472885) (lf 1135043461982617780) (lf 126456320278586)) (node (lf 1466531) (lf 12322848423038629232654) (lf 3449251) (lf 136355548954736)) (node (lf 12685025453) (lf 6376087639) (lf 3506535) (lf 12685025453)) (node (lf 12416622741) (lf 139104396091627) (lf 13825720398) (lf 12416622741)))) (node (node (node (lf 10134610055) (lf 1515577) (lf 1974385) (lf 14362632278)) (node (lf 118208171532423) (lf 680003) (lf 16712016057) (lf 15704342595)) (node (lf 100616656707719) (lf 133605092925651) (lf 3522863) (lf 100616656707719)) (node (lf 11879702671) (lf 57731273252903) (lf 3375481) (lf 11879702671))) (node (node (lf 13624270987) (lf 1531963) (lf 111830139851395719213236274) (lf 113261375242286)) (node (lf 102814874558603) (lf 117661570228358) (lf 114852675792889672658288700) (lf 126458199326806)) (node (lf 15637815465) (lf 1761367) (lf 3293509) (lf 15637815465)) (node (lf 132504104607917) (lf 66528037642281) (lf 3441023) (lf 132504104607917))) (node (node (lf 113810124955783) (lf 1548349) (lf 68727597867093) (lf 12214640694)) (node (lf 87421510402190) (lf 1053955576194228362) (lf 778303) (lf 16643981413)) (node (lf 129205167055019) (lf 52232909905947) (lf 3539287) (lf 129205167055019)) (node (lf 133602945163411) (lf 15906726091) (lf 15704752234) (lf 133602945163411))) (node (node (lf 14161207443) (lf 139100905971869) (lf 8121147447) (lf 136351925076026)) (node (lf 1417379) (lf 1695887) (lf 3383707) (lf 138555109113976)) (node (lf 15906349229) (lf 63229100089443) (lf 3391851) (lf 15906349229)) (node (lf 1499191) (lf 139104396091597) (lf 15436333158) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a380c1b30c75 0x1c04215470388f6 0x1c1e2dd85708e0b 0x1682384c5a30a31) (w 0x168c2c6470b8b46 0x16ec28a470d8b42 0xedc23d84928e1f 0x13fc2dc84e08e23)) (q (w 0x1c562dd859e8e27 0x167a38bc5bb0b71 0x16ec29747198e0e 0x1c6e27c85748a5f) (w 0x4e410c471d8752 0x1c5e38b859e8e3f 0x1c54291472189c2 0x1c8e16b83688e2b))) (q (q (w 0x1622392c2e70551 0x1ca62dc87278b76 0x1622395c1150319 0x170c270472d8e1e) (w 0x1cc6145863a8e5f 0x1cce25884b30ce9 0x1cd623d847d0d7d 0x1cd437484870d8d)) (q (w 0x193c23e86408e6b 0x11f424586688e6f 0x1b1c23f865a8e73 0x11fc33047398e72) (w 0x1224374473b88f6 0x1c1239dc73b0cd2 0x5340c74705876e 0x1cfe2f685f10e7b)))) (q (q (q (w 0x1d0607b81e1001d 0x74428185a90a41 0x28407441d181f6 0x1d0e0fc84768a43) (w 0x138c23082610979 0x6c41df84268e8b 0x126438684268363 0x11ec27183eb076e)) (q (w 0x1d260f781e28e8f 0xdbc1b683370e49 0x1a5413486808e97 0x9f4139866c8e9b) (w 0x184072474d8e9a 0x1d4630f800e8e9f 0x1d4e31b80610cb1 0x18443aac059001d))) (q (q (w 0x9f430447578c6e 0x16442a547598be6 0x15362b4854c8eb7 0x13dc293475d8a3a) (w 0x1d861bb85fa8ebf 0x15823b1c2890be1 0x129c34045618b76 0x16c429847658cea)) (q (w 0x1da6311800e8ecf 0x3a3b5c635001d 0x1854007476d8c32 0xa640bb82848c2b) (w 0x13d42a0476f852a 0x13823b8c509054a 0x5ec14b47738b7e 0x1dde13d84cb0eeb))))) (q (q (q (q (w 0x1de61bc837b0d75 0x1dee3b4805b0d55 0x82a3bec4f90a35 0x106c31d477f843e) (w 0xc1415447818d0a 0x17e23c2c6850f07 0x19723c3c5f706f6 0x3a3c4c65b06ee)) (q (w 0x1e36062878b8192 0x91a3c7c5bb0a45 0x13ec2954791838a 0x1e4e392836889f7) (w 0x15523cac5a30ab1 0x11f437f47978b76 0xbac26247998d92 0x164a3cdc2a908e6))) (q (q (w 0x19523cec42b09fa 0x17e23cfc6870916 0x3a3d0c5ef0916 0x16442e046118c22) (w 0x146e270851b0f47 0x13f428f47a58322 0x157c3d4c1910f4f 0x1eb63ca85488f57)) (q (w 0xa5a3d7c2f5068a 0x1ece13d87b18372 0x3923dac5b10b5d 0x1ee606387b780b6) (w 0x19443ddc1b90211 0x128c25f47bd8c6a 0x1ef40dd86508f7f 0x1f0630f81088f7b)))) (q (q (q (w 0x19fa31ac6350211 0x14223e1c67308fa 0x39227ac0fb09ea 0x6ec3dd450980b2) (w 0xa4c0b882568f77 0x9ac12c47c584ce 0x1f2601e825c8f8f 0x1db23e5c0cb01d1)) (q (w 0x3dc10e47cd80b6 0x16407447cf81e6 0x1f3434247d1818e 0x1f4e146863a8f9b) (w 0x1f5606380c30ed9 0x1f5e06380c3001d 0x1f6632a847f0d25 0x1f6e34384830d21))) (q (q (w 0x86401d8081001d 0x1f7605080e701c6 0x91c3efc7670a49 0x118c22647e1841a) (w 0x39404c87548fc7 0x314071475581c6 0x1f9e2dd85448fcb 0x155c2b1c5b10ac5)) (q (w 0x1fae27186088fd3 0x1be23f6c4e30d25 0x1a4a3f7c6b9060e 0x1c6c2ad47f189ce) (w 0x1c2638485268fe7 0x85a3fac1bf052d 0x85a3fbc0f301ee 0x1eec0ce87f983e2)))))) (q (q (q (q (q (w 0x12d436647fb8fee 0x17c2399c7330cf2 0x1eea3fec5ed0516 0x1eee3fb81250ff2) (w 0xda23b0c7610bf1 0xc4436547f785b2 0x17c23ffc6e70ff3 0x128c254860503ba)) (q (w 0xc4434848018c12 0xedc1d348038d12 0x201e306800e900b 0x3a404c7cf001d) (w 0xdfc300461b8c36 0x3cc095480b8c0a 0x121c24086c4901b 0x20462b485c2901f))) (q (q (w 0x204e13281d304ad 0x15f22c7c4f90b1d 0x1c3424c48158b76 0x40c083823a902f) (w 0x16662d185989033 0x15f621387270af9 0x1b2a2cac5bb0b29 0x162240dc65d022a)) (q (w 0x16c4292481d8b2a 0x7d4142481f8b2e 0x208e2cf84989043 0x209604f8099001d) (w 0x39403d809f0f15 0x7d412c478b81ce 0x16a4274482783de 0x3ec00085031053)))) (q (q (q (w 0x20b622c86069057 0x167a2cbc5b10b2d 0x207c104482f8b2a 0x20c626f84d7087a) (w 0x38a419c14d0325 0x20de0628835812e 0x135c21e881f0419 0x20b4304481f89be)) (q (w 0x13ac2748000905b 0x27404b800e89d3 0x20e605c80e489d7 0x10fa41dc7b50b15) (w 0x1c5424c483d88b2 0x16c428b47158416 0x193a298c531107f 0x92a420c67f029a))) (q (q (w 0x210e26f84d7039a 0x14da422c1150325 0x4541d444fd89fa 0xe2e07c838a8a6f) (w 0x1262423c05f01cd 0x1c9c2a24849876e 0x1c9e40b842a8a8b 0x63a40bc7df040d)) (q (w 0x734220484b8096 0x213e01e80e4909b 0xcec23948518082 0x21560de860290a7) (w 0x91242bc0cd06d9 0x16442c048598fbe 0x131242dc5350b03 0x11ca42ec4cb03fa))))) (q (q (q (q (w 0x217e26584c503fa 0xf62430c1cd048d 0x16c42bf4863829a 0x92442d83d690cb) (w 0x219e01280e690b7 0x1012434c2310525 0xfa426544318862 0x21b627e824490d7)) (q (w 0x15fa396c72d031d 0x264071457f907e 0x21be05580e2907f 0xdc2438c07d01c5) (w 0x9ac26442d785ae 0x136c268884890e7 0x13061f584c090eb 0xdbc04180c90ed9))) (q (q (w 0x1a242f9887786d2 0x21ee343837710f3 0x17cc43d805f10cd 0x21ee343837b0d0a) (w 0x113243ec0e50be5 0x1e34072487f88ee 0x220e11386929103 0x94442c0e70be5)) (q (w 0x106c20b812e910f 0x18644438880825f 0x1a1c1bb86890be6 0x22260d9868e9103) (w 0xdec34283031101 0xaa243dc87b0d0e 0x2842f9488186a2 0x22363c680e29117)))) (q (q (q (w 0xde42f986890142 0x221e0108886911f 0x10a2448c32306e1 0x1864447489387d6) (w 0x15ca447c88710f6 0x28407148958b46 0x203244cc87b112f 0x184040871f8e3e)) (q (w 0x39c05086850f9a 0x221c1a782b91132 0x21ec050888f0d0a 0x20c3e680e69133) (w 0x28444788871132 0x105c095489b90f6 0x18404282190272 0x226444d80e90f9a))) (q (q (w 0x221c43d86190142 0x221e2f9888f0d0a 0xbbc447c3510f09 0xa41a7489990f6) (w 0x843c5489b804a 0x1a1402f87cc913b 0x1e141a8887a8f9b 0x227c1bc8878913f)) (q (w 0xde42f98689113a 0x21e643d8619113e 0x21e41d883010581 0x2642f940298052) (w 0xa443d8325069e 0x4be09786848053 0xa4180c68906f2 0x21e401f800f110e))))))) (q (q (q (q (q (q (w 0x31407440298c32 0x221c43d88250602 0x17cc30c800f0052 0xc0616a88808053) (w 0xa443d83790d12 0x221c30c812f10f2 0xe941e884268053 0x1e2c344412f831a)) (q (w 0x226434283790be6 0x186443d80290042 0x89c10d86548053 0xaec1a7478b843e) (w 0x21e606585f28577 0x125a43dc7090319 0xc0c4424887905e 0x2266081823c8607))) (q (q (w 0x115c22c84c50d29 0xd3c1b380e2913b 0x1a1c1bc86890be6 0xd9e181868506f6) (w 0x18641b380231119 0xde434485f3110a 0x10fa181c3030d0a 0xd9e22c8497105e)) (q (w 0x22361f384110715 0x227e0a2814d0d1a 0x13fc2cf889d092d 0x1c0444f818f0a2a) (w 0x1743c5866d0c76 0x13441b788770196 0xc0c01484df09b6 0x1a3c2f9804b0d22)))) (q (q (q (w 0xc8c442830905d6 0xa644083550d26 0xd3a28ac0b90ba5 0x211c43b40298052) (w 0x1a1c2f9837b0d0a 0x2202014c3030052 0xddc343878b860a 0xa434483790d0a)) (q (w 0x1ea63d485a68053 0x38a43bc08301c5 0x227610e88858102 0x1a1401482fd01cd) (w 0x137c26b885a85fb 0x227e0b981a890b7 0xbf41bc85150d11 0x22841a4836a9143))) (q (q (w 0xde41bd86890d0e 0x17cc014830305fa 0xbf60e2825c8053 0xc0e345837f0d19) (w 0x17ca1a4c7df0411 0x18660148619104a 0xc0630c830106d5 0x186418080c90be5)) (q (w 0xc041a580288603 0x14642ba812e8053 0x13fc27b84f90b12 0x82c29185270a52) (w 0x136c2688227076e 0x223a097c11509be 0xa6014868906f2 0x1a12180c1b3025d))))) (q (q (q (q (w 0xa4343837b05f2 0x1a2428a836e89f3 0x17cc343837709f2 0xe7421340298052) (w 0x4543d4887489f3 0x1e7428f451589be 0x1da41bb87508a3f 0x149e38f821c8a47)) (q (w 0x4bc30cc1ab0531 0x189c317862b0476 0x4be24680fd0202 0x3c09783550c65) (w 0x103420988070c22 0xde430d84170836 0x264050808b0ed2 0x1e761bc85d8825f))) (q (q (w 0x136c42181cd0691 0x7d414b434989be 0x41c0e187a98532 0x1e742ea47df820a) (w 0x1e72421c0b50f3b 0x1d543ef808901ae 0x264184884305da 0xd443c582a90016)) (q (w 0x20a429e412f825e 0xa5229ec2a50002 0x1d563a481e303e2 0x20a620c84150711) (w 0x210e0e381cb1055 0x223e35b83790da5 0x1f7c0f888290899 0x3f607e800e9143)))) (q (q (q (w 0xd3c0fa823b0106 0x67c1608299052e 0xec17f80630832 0x228e09780e701c6) (w 0x8741d881a71019 0x20c0408231069e 0xec40487cf0fba 0x228a3e7c0e701c6)) (q (w 0x4be09787cf06aa 0x18c142819f052d 0xd2c1aa879b01ce 0x1e3407f81010f06) (w 0xc8c06480cb0172 0x172c007478d863a 0xa5409e823a8b97 0x5dc14c47cf852e))) (q (q (w 0x228e3e782851032 0x4bc3c6834b01c5 0xda417388808f1b 0x4be097878d114b) (w 0x1e6c45181e90439 0xc8c44083090fbe 0xcdc07180cb0172 0x9e406e478d86aa)) (q (w 0x8c40ee810901a6 0x19623cdc21b043a 0x216a451c65d06f2 0x1b3442dc3eb029a) (w 0x6cc28a86cb0822 0x190c36786750daa 0x104442d86b0914f 0x1ae40d985150d5e)))))) (q (q (q (q (q (w 0xde4359863f0ce2 0xdf42264515914e 0x1d5423b851510b7 0x223c05580b704fa) (w 0x1e74451825f0fbe 0x1e6c3e788a3044e 0xbb418487df0112 0x223c02580e30006)) (q (w 0x220419b832f06aa 0x174010834f0f1a 0x17c0118005000e 0x4be097809f01ce) (w 0xd6228ac1dd0439 0xddc354478d854e 0x148a3bcc7790d56 0x1e6e3bc805b00be))) (q (q (w 0xaa419d84050989 0x3c05a85d68f3b 0x4bc30f879b01ca 0xc041ab86c68c3f) (w 0x2743c487790f06 0x190435f86c30c3e 0x103420d84170d82 0x39c04587790826)) (q (w 0x85a30fc12f0f36 0xe9443a810b043e 0x1f5c2b885a103d2 0x163404e84ff09ee) (w 0x10ac3c4837f0b12 0x6cc1db83010da2 0xcec3ef86d30896 0x13443c18357066e)))) (q (q (q (w 0x39c04580e509b6 0x1b3c20d86430f36 0xe2436586cd081a 0x105c30f83770c46) (w 0xc0609787790826 0x39427bc07b01cd 0x1de418082ff09ff 0x1fc1b64301825e)) (q (w 0x187e06280e30ae3 0xa52311c1dd04b9 0xdec2ea47898462 0x223e133825a8f37) (w 0xa523b8c77101f5 0xc02451c29902ee 0x4bc2eb48a78e96 0x1e6c18088a70172))) (q (q (w 0x1e6e18088a70172 0xaa4453c33b0989 0x70a216c309085a 0xa6425088a3027e) (w 0xbfe17f879a9153 0xda43cdc3370f05 0x22b618088ab85f2 0x22be31f837b0c81)) (q (w 0x1752458c37b0bad 0x22b417f80e50172 0x39405c88b10602 0x4be180812f05fe) (w 0x190a17fc8b10ba9 0xdba180c64106ee 0x8440348ad85a6 0x38c07380810076))))) (q (q (q (q (w 0x22ce135863a9163 0x22d6040824f01a1 0x86245bc1dd08a9 0x1c5c24b41d583aa) (w 0x11e422c871789c2 0xb1c165853c9173 0xda402182de858f 0x111c23942cb86da)) (q (w 0x32c12c48bb83e6 0x12941f583d4917b 0xc4c187853c917f 0x23061ab82a88627) (w 0xd3a461c3090551 0x77422642b98572 0x13ee27d855c918b 0xa52463c1610c45))) (q (q (w 0x8c414c48c984fa 0x1572466c1c11197 0x1382408c4e11022 0x16c42de48cf8b7a) (w 0xa922d7c4e10b5e 0x16b425e45418a82 0x13843d185748b63 0x16f632583b70e06)) (q (w 0xedc38187190931 0x157238cc6470c96 0xf7422547a38ad2 0x2441a248d18676) (w 0x235627e85c491a7 0x109246bc4e10496 0xedc388870d8e1a 0x18e246cc6470c96)))) (q (q (q (w 0x236e31d828904d6 0x14b246ec63709c2 0x8242e2852d8a76 0xfc072453b89c2) (w 0x244113853a91bf 0x12d4459863891c3 0xd142c8855a91c7 0x239e10f829891cb)) (q (w 0x1732474c1c1052d 0x9c07348eb816e 0x23be06585ec91db 0xaa2478c52d0419) (w 0x234646888f385d6 0x2032390c7210e21 0x23d610b8219004a 0x22c1d488e50ae9))) (q (q (w 0x8d410b82190216 0x239624384670212 0x138247bc8ef0c71 0xcdc15447298e52) (w 0x18ea468c8d105d6 0x9ac3fe48f9852e 0xedc38148fb8be6 0x23fe118821691fb)) (q (w 0xd82480c1fd04b1 0x118c262407380e6 0x241614488f69207 0x1394483c9030ca1) (w 0x156415888d29213 0x121c27085bf0b46 0x392469c4a70c8e 0x152417a804b11d6)))))))) (q (q (q (q (q (q (q (w 0x2441a285590b46 0xa2431c82b1090e 0x190432388d30bda 0x104c457863f0c6e) (w 0x2344325890906aa 0x242e169836891a7 0xaa4469890d8c86 0x2392469c8d1120e)) (q (w 0x8cc1be844f0f8a 0x1ff42f988b703ba 0x4ee09d83c88f8b 0xd14472c08b01cd) (w 0x168c2ac8487121f 0x152c17a804b0b7e 0x17b415885c10b22 0x129c323848709c2))) (q (q (w 0x152e468864b1212 0x156623381d7089d 0x25c05a808901ad 0x70c09b821b09d6) (w 0x18ec11982991146 0x152c3e285cd05da 0x234c2ac82a90c1a 0x104c31f82b1115e)) (q (w 0x243432383550c82 0x13ae46889070552 0x112a2a5c53f0549 0x1c44381845706fa) (w 0x16ec2d1859f0ae6 0xedc27385b90b7e 0x11540f984768ab3 0x226c10d47c58896)))) (q (q (q (w 0x17b431b87dd0142 0x183438c821f044e 0x192c327847b09ce 0x12dc3e2837d0c8e) (w 0x226e13485cc8fbb 0x18e43eb816104b6 0x16fc27082890c76 0x89c24c85a10b46)) (q (w 0x27c41280a10c6e 0x1f74155834f0bda 0x139c30684a706f2 0x192c32783b708f6) (w 0x104c31f890d0c8e 0xd623ebc4eb0552 0x39a3ebc7d709d6 0x2841a782c10046))) (q (q (w 0x238c27088dd11f6 0x124c2d085a30b7e 0x115c209863f06f2 0x139c46884c50996) (w 0x13ac32783b708f6 0x1f5c32886470c96 0xaa448586430f1a 0x1592275c40909d6)) (q (w 0xa9c46045658ad2 0x13823eec4eb0faf 0x1c84325482591aa 0x191c23d85bc8e43) (w 0x191c23d87208b7b 0x234e19d84ea8e43 0x86a46ac35109d5 0x77404587fd1162))))) (q (q (q (q (w 0x89c2ad8637068a 0x87c2ba84e10b22 0x1c642ac8703094e 0xda415883b70c86) (w 0x10241f1863f0c96 0x113c323847b0826 0x2354320844b06fa 0x193c46884c50ca2)) (q (w 0x18e22acc8d30fba 0xd4445747198512 0x156627585590826 0x192a412c825048d) (w 0x1312458c64711fa 0x138c32888d388d2 0x13ac3ee864f0ab2 0x97c14944eb91a2))) (q (q (w 0x1f7605c85cc8ab3 0x23da46ac36d0bda 0x238e27088dd8952 0x96246dc8db0c6d) (w 0x23ee05b88f784d2 0x58a483c2b105e1 0x13aa486c24d02e6 0x244619b84eb8822)) (q (w 0x20c489c0e30bd9 0xe9248ac32b00fe 0xec07349178216 0x173248dc0e31233) (w 0xa2431d863911f6 0x39c010821d0c6e 0x11242f6860d001e 0x23ee275834b064e)))) (q (q (q (w 0x8ac113850f0231 0x14fc24c83a50ace 0x168c152859f0ae6 0x16e42df845f0b76) (w 0x16f42708721055e 0x18f4007801111f6 0x11ec322860d0c16 0xaa41708647076e)) (q (w 0xc9c209863f06f2 0x244432184a7122a 0x110c262865109ca 0xdf4204864b11a2) (w 0x246c2f6411989d6 0x13ac48a81190696 0x156c1a041199222 0xac445885750b22))) (q (q (w 0x4641918641115e 0x18fc323830d08f6 0x1024275837d0826 0x18dc119863a8233) (w 0xdbc4718905054b 0xe8c1da84a1122a 0x15742b485c30aee 0x22bc24382b10682)) (q (w 0x193c1aa83370c82 0x131432884e50232 0x23441be844307c6 0x18fc32384eb061a) (w 0x466204864b0826 0x86410e81390255 0x18c07485ec8257 0x14004807f0106)))))) (q (q (q (q (q (w 0x104c27589110656 0x234439283e687c7 0x13ac1f1831f0232 0x38c12980d28a1f) (w 0xa5431d453f9236 0xbb448680dc8ae7 0x1f7c29f891b0112 0xd2c30685ed0c76)) (q (w 0x14fe18f82a9064e 0x424095811f0439 0xa5c23b817311b6 0x10ac38281ab0fbe) (w 0x192c32783b70c1a 0x16842d1858d0c8e 0x192c1aa864f0e22 0x4ae32384570812))) (q (q (w 0x194431c88b30995 0x4ac39084a7096a 0x115c1a583550c9e 0xc7c287853f089a) (w 0x2344321837907c6 0x104c31f840909d6 0x5c447c412b8232 0x1834129890d02c6)) (q (w 0x9410b43e38082 0x1c44327849d0432 0xd042aa85bb0b3e 0xac424389050c6e) (w 0x2374328450f88ae 0x1c44270864f08c6 0x16ec2b4859f0b86 0x143c1a085550aba)))) (q (q (q (w 0x3c1f1844d08ae 0xb4c1f3836f0082 0x22bc15484870562 0xc8c19083290c82) (w 0xc34468860d0256 0x104c31f864709d6 0x46608c84090c96 0x4ae48484e70c9d)) (q (w 0x2344204864b0232 0xe2607c83888233 0x4a20f4c0f703d1 0x3e41c6412981e6) (w 0x79e07b81e6871b 0x59a0b1c0f502c5 0x3d40b2416781ea 0x4b6079812c82cb))) (q (q (w 0x78a0f2c0f703c9 0x3dc3a441e381ee 0x13ae07c882887c7 0x54a287c28d1209) (w 0x139c388415381da 0x155625487448a7f 0xfd21e0c3910781 0xa7c18d43f58726)) (q (w 0xc5e14f83168637 0x46a18cc29f0631 0xa6c15b411b81d6 0xe0e0788382856f) (w 0xe121c0c0f10701 0x139c0d8438581e2 0x157607b87548363 0x1eea0e8c0ef03a1))))) (q (q (q (q (w 0x121440f4569851e 0x164624288308aeb 0x1f822d0c7fd0e7d 0xa7416345a38512) (w 0xc4e14f8312858f 0x22822dcc48b11c1 0x13c400045bb8202 0x13ce279800089e3)) (q (w 0x2276c4ed0001 0x140c07d400189de 0x140e28280fa89df 0x138207dc50701f5) (w 0x170427045058b8a 0x141e2d4856a89c3 0x13b2285c5a90a15 0x167400044ed8b56))) (q (q (w 0x140e2ce85028003 0x15422a1c5670a85 0x159c27845518ace 0x152e2b3854a89e3) (w 0x13ca288c5390a21 0x3cc00744f38a72 0x406080800e81e7 0x3a07cc0f9001d)) (q (w 0x3dc00740f581ea 0x3fe07f800e81ef 0x3a29cc5eb001d 0x18c400745678c4e) (w 0x1676317800e8ad7 0x3a2d4c633001d 0x1c084400f8c56 0x2e0058108800f)))) (q (q (q (w 0xe0a006c00d0211 0xa841c041098542 0xe0e15083848703 0xe02084c38f0211) (w 0xe3c1c14381871e 0xe1619c88ba8707 0x1fea218c2eb0861 0x7f42dd45ab851e)) (q (w 0x46620881188b77 0x151a2dec2c9120d 0x16f431f45bf8ac6 0x8cc31b45c1860e) (w 0xa9614482a48b87 0x171614480a10c6d 0x112a2f5c21107c5 0xaa419d81190712))) (q (q (w 0x112a306c2a9066e 0x21422646278676 0x18be010821c8c57 0x18c6005800701ed) (w 0x18ae225862b0655 0xc1420e463386aa 0x183608c860d0612 0x394071801f014d)) (q (w 0x1c4602081648e0b 0x1cfe002807f0a4d 0x1d1612c817302c9 0x24041874984ba) (w 0x1eee39484288eab 0xbac184812b0c95 0x9a405b80d88257 0x1fee13e85cc8fc3))))))) (q (q (q (q (q (q (w 0x1d2a40fc7ad05ed 0x1152287c6370a1e 0x193a414c44d0672 0x11a4232865109c6) (w 0x20c63f4836488cb 0x12c450c0ab01c9 0x844127855c9163 0x39c14c82970102)) (q (w 0x10a402581ab01ca 0x21942a6858b05e6 0x22ce1f588bf0b06 0x19443cec7770f39) (w 0x19242f6863b1166 0x1834205864b0232 0x22cc19d844e9167 0xbbc16586430592))) (q (q (w 0xdf408c86490552 0x22ee20b863e9167 0xaa4313860d1166 0x22ce0bf84048c4f) (w 0x189a468c4c50992 0x190a313c2a9066e 0x22bc1bc831f0596 0x46431384170c7e)) (q (w 0x23b2313c2a90c1a 0x35a46dc2bf0046 0x237605a80e5006e 0x238604e809701f1) (w 0xc4a471c279052d 0x2ac1b1836506ea 0x12c02785ed01ca 0xbc417982b3055a)))) (q (q (q (w 0xcaa027c60b0c8a 0x1e34313431380fe 0x1d40fd808891db 0x1d607180d701b6) (w 0x8cc04e81270435 0x201c144863b0c6e 0x2dc05a80b30c72 0x13cc2b741fb80ea)) (q (w 0xf40b248f98212 0x96412e826711f7 0x20ec25e490581ca 0x22a40d584570852) (w 0x9e400382390532 0x1f7c04480dd04be 0x2d405988070c76 0xd9241dc64b00ea))) (q (q (w 0x12c18682f30b7e 0xaf404f80e7069e 0x2ac05a80b3100e 0xbb441d88ed00ea) (w 0xa9c30685ed0b9a 0x192c1f584b10c4e 0x16fe08c86490592 0x189c2df83050c7d)) (q (w 0x16fc205860c8b7f 0x3400388068b7f 0xc34227483b8016 0x241e175890291db) (w 0x18ea484c00501a5 0xbac265890d8ff6 0x16fe31385bf0ca2 0x24460ef80970431))))) (q (q (q (q (w 0x7ec0e181050509 0x1ff415382ed0612 0xc8c3c641fb82ee 0x49c403491586d2) (w 0x24760ee80cf042e 0x24742b981fb0531 0xca448a89030466 0xb9c175836906de)) (q (w 0x7ee306863b0a1e 0x1562287c26b0995 0x117c38b84bd043e 0x4d41de84f50a82) (w 0x10a421281ab036a 0x233c3da83eb0aaa 0x150625987130b12 0x1ac0f683bf03a1))) (q (q (w 0xd0c38b84930406 0x1cbc3d187130b3e 0x97c12482470292 0x194426284cb08ae) (w 0x12cc46787670a82 0x18f432288ef0c72 0x46432484330c16 0x16fc32181fb05c2)) (q (w 0x1ae31d80ab0c4e 0x1aa0f6c3eb0f75 0xc3419186410e6e 0xc241b4836f0c96) (w 0x16fc32182e705d6 0xd0a035c64f0c4e 0x170c14c4203861a 0x10a40d583430122)))) (q (q (q (w 0x1c4c39785890f46 0x111c09b82168a83 0xa6445188a90386 0x150424586370466) (w 0xda4325830d07d6 0x192425282e70612 0x7743a286228a83 0x19442a0863a8ab3)) (q (w 0x15ce17383688a83 0x241c2a045c38646 0x7ec03585c30c82 0x189c08c85bf0c86) (w 0x190c1bc88ba80d7 0x7ee20b88ae8233 0x27c2a0c2bd069d 0xb542f680c5100e))) (q (q (w 0x7ec191836d06d2 0x1834313806b0232 0x138c1ab864e80d7 0x119448684c88233) (w 0x1ac15481190ca2 0xa5a035c06b0256 0x4ae0d5811984be 0x7ee21d85990a91)) (q (w 0x20ea232c21f0529 0x239a2dfc2370472 0x17143fe45c38356 0xa9431c45c58c72) (w 0x183619c84c8854b 0x2362313c3e90849 0x1e74328845907d6 0xc2c20984170c92)))))) (q (q (q (q (q (w 0x18ec325806b0c9a 0xab416347458c9e 0x15ea3cec2b3058f 0x11640fd457b8a96) (w 0x191c32885c106fe 0x1024205842d0c92 0x190418884ad08f2 0xaa41a8806b0c9a)) (q (w 0xdb20fdc7450c9e 0x1f743fe45c191de 0xaa419b836d0b82 0x1c822e0c1fb0c86) (w 0x1c8625184590822 0x5ac01780171055 0xbc41df81cf0392 0x10a4123824905e6))) (q (q (w 0x162427e854d084a 0x12bc38985050e5e 0x97c13583e90c72 0x1c8432884c9098a) (w 0x11e4305863d0c8a 0x18fc165863b0c96 0xdb40558369058a 0x18dc0e685b8805f)) (q (w 0x39c4038639013a 0xbec2f680c50196 0xbc39186490956 0xbe1b4836d0086) (w 0xc1c0e4c4090595 0xcdc19d8641005e 0x7ec32185c106a2 0x1ac326864f0552)))) (q (q (q (w 0x73e04e80e6805f 0xd4419b88d50601 0x1dc2017c2a9005e 0x10aa0fdc3f307e2) (w 0x124417dc2990356 0x5dc0e14301843e 0x12621f8c299052a 0x124c2c4859f0602)) (q (w 0x22c07143018b3e 0x97c14a44918156 0xa5a3a2c4bd0b83 0x1f760df87bb84ce) (w 0xba454c7290849 0x2342457c2a906ae 0x21439f48bb88da 0x36c03b80888e7f))) (q (q (w 0x7dc04448d581ba 0x37406d829500ee 0x1de2f987fd04d2 0x39c46cc023069d) (w 0x2d419785c5100e 0x1dc03a80b3016e 0x1ac17685cd0f1a 0x1dc203bc8af054e)) (q (w 0x1efc25e837307e6 0x8a41de829504be 0xc043da821f0456 0x18ec46787131172) (w 0x191422c83090c96 0x22bc170860b0c7a 0x19343278479095a 0xbac457422980d6))))) (q (q (q (q (w 0x22bc03582a710be 0xfce175885e8457 0x1dc114822b0ca1 0xacc29e40778c86) (w 0x11e4256872e8453 0x14f6453885e8457 0x152a2e2c27d052d 0xc7c225460b85c2)) (q (w 0x11ac226464588d2 0xc400984f28ee3 0xc6c2a982f505e2 0x1b61a0834500da) (w 0x38a18dc0a30a81 0xb6c1b745418196 0x9c40b24553819e 0x9ac12d48ef84ba))) (q (q (w 0x24760f881e6921b 0x248612e891f84b6 0x248e1b780830659 0x249615382d31216) (w 0xda2017c077005e 0xb9c05e82a7065a 0x1de2e6874b115e 0x1dc32182c9009d)) (q (w 0x233c39785630a9a 0x1cdc320802f0c92 0x2ac3c8402f8ca2 0x1252027c36d089e) (w 0x1ac01740778846 0x1cde1588340805f 0xd123aac0850ea9 0x104432347918562)))) (q (q (q (w 0x128c035864c8c8f 0x230a017c651005e 0xbe017892786a2 0x12f41f587210c91) (w 0x22e410f829504be 0x233c3da864b08b2 0x193c31d84a308f2 0x1ac01786510c9a)) (q (w 0xbac153885e805f 0xbe01788af0e43 0x1c4a16fc2df06dd 0x77410b4929895e) (w 0xbe035802e9257 0x54e281851302a5 0xa4a281c57b0781 0x7bc0f445138466))) (q (q (w 0x49c2bdc21d0436 0xd4c154492d813a 0x24be020816286a7 0xdb2491c92306d1) (w 0x8bc25040bd817a 0x9c4265493188de 0x9441f3493387f6 0xb4c45683f90996)) (q (w 0x96c04081e6926b 0x1c94491493784ae 0x190c49dc3571273 0x872321c02f06aa) (w 0xa9c457493d83b6 0x250601382be927f 0x1cde24083110e6d 0x204624184ad1022))))))))) (q (q (q (q (q (q (q (q (w 0x190c1aa86410c8e 0x244a323c02f0c9a 0xd0c1b2808b0156 0xb2439787a30aca) (w 0x120c18886470c92 0x190c25683550c82 0x1152017c02f0c9a 0x5fc26446438652)) (q (w 0x192617483688c8f 0x962489c32306a6 0x244c481494383ba 0x251620084c69227) (w 0xa4a313c58f0c4d 0x77447a494784ce 0xbe035802e9293 0x1c8a4a5c13f0791))) (q (q (w 0x22ec1544723866e 0x253603e82589177 0x253e15483f910bd 0xe923dfc4590f7d) (w 0x80a1ddc3bb0222 0x7c40f142038116 0x254e0fe829492a3 0x2f20a8c15107b5)) (q (w 0xcdc19740bd8652 0x20c03d82b892ab 0x166e3d1859a92af 0x22ca094c1370251) (w 0x22ce26484c505d6 0x10124acc10907b5 0xc441a1495b854e 0x257e188834092bb)))) (q (q (q (w 0x248a4b0c3b70855 0x71410b496386aa 0x18fc49f878292cb 0xd5c461402f805e) (w 0xa624b3c64f0c7f 0x1fec2654969827e 0x25ae23584c88ff7 0x192a4b6c54d0b05)) (q (w 0xbc27284e312ce 0x25be27e824892cf 0x18ec46082eb0ff5 0x10b432584e70c9e) (w 0xbe4b38651005e 0xb2a325c3051181 0x248a328c2a9066e 0x23041aa835705ce))) (q (q (w 0x259e0fc82948ff7 0x128423ac33b08e9 0x25ce1c3844c92e3 0xec4bac0b30c21) (w 0x25e600f80e292ef 0x25ee1de83bf03f5 0x9724bac0b512e9 0x1294260497d82c2)) (q (w 0x24a624089288983 0x25fe006800b0c21 0x4a24c0c0c104b5 0xae2094c0210336) (w 0x1c4bf4983864e 0xcec19b844a92ff 0x261e19b832a930b 0xda24c4c1f10991))))) (q (q (q (q (w 0x3924c5c36f0106 0xcdc189498d816e 0x263e3cb88228627 0x207e158881f0e6d) (w 0x20c618888310e6d 0x1fa61b287e90681 0x18424c8c1d904ad 0x1b24c9c0c70186)) (q (w 0x1e5c3f3837b0b7a 0x265613a829480db 0x265e13c827512fd 0x119e0ec84670899) (w 0x266612d808104ad 0x35c06c817d0091 0x26760d9818e9337 0x10f24aec48312b9))) (q (q (w 0x7c07b499f839a 0x60c1eb49a180fa 0x1c6c2c08427074a 0x135c26d84d10b1e) (w 0x268e3d3818e8307 0x1cb228fc51f0321 0x1f92396c893029a 0x1f407b49a58132)) (q (w 0x26a606480e4934f 0x11524d5c2c1069d 0x26b6191844b03e6 0xc8c4d681e308a9) (w 0x26be0da80fa935b 0x86a4d8c15d1241 0x27c07349b3824a 0x26de19b82ba936b)))) (q (q (q (w 0x91240bc817048d 0x26ee0c789b98a62 0x87410d822d03d1 0x4e40f48218937b) (w 0x26fe2bd880d020a 0x63221dc37f0875 0x73410349c18f4e 0xa841c7882a9387)) (q (w 0x271e0df8946938b 0xb024e4c0530321 0x15ea160c34f0046 0x64a4e5c9bf0042) (w 0x137c4dd49b99372 0x25c3a849bb89ae 0x23bc12c49cd813a 0xc00480a691df))) (q (q (w 0x9140858964939f 0x25963d384fd031a 0x86c10b809d134d 0x1836306836c93a3) (w 0xa240e382610489 0x25c442821893a7 0x275e20184ca93ab 0x1d8404e80970a45)) (q (w 0x276609780288a47 0x136c21d49db8ec2 0xfac25e443b89ae 0x13b4286811a93bb) (w 0x143605a80e489db 0x136c4efc37f0879 0xfe426249e189ae 0x279602985f693c7)))))) (q (q (q (q (q (w 0x19524f3c3550f0d 0xa342f747d38fa6 0x27ae05b80e293d3 0x94c0f1810702c5) (w 0xbac1b783e70082 0x112c04288c10e4a 0x18cc20a8985089a 0x13942124633930a)) (q (w 0x27a64f485ec93db 0x1c4a436c86d0a09 0xe8c1d3818b086e 0x1e5c38382f50682) (w 0x62e15884870fce 0x10de00580070ad5 0x27be0dd81b9000d 0x27c60dd81b90c61))) (q (q (w 0x18524f9c17302cd 0x9724fac00b000e 0xa2430a49f78196 0x27ee02e80e693f3) (w 0x19724fcc9f90c21 0x17ba4fec6750512 0xa3438c47638ec6 0x6a420c812c8e33)) (q (w 0x27fe00689f4825b 0x2806003800b0a71 0xb24449854505e5 0x28060068a009407) (w 0x1c005800d0ed9 0x137c2698a02940b 0x113441487429407 0x16402e876c940f)))) (q (q (q (w 0x84030880c9413 0x1cc6398866c9417 0x283634582b10d0d 0x24da507c1f504ad) (w 0x20410e4a1184e2 0x283e0f78a0e9427 0x285609e81390351 0xb02238c4cb08e1)) (q (w 0xc8c0694a178636 0x286e05080e69433 0x2876160812500c5 0x4e450e82b91415) (w 0x20c040821d1436 0x113215cc0a11012 0x246415c4a0b89d6 0xae605080e30142))) (q (q (w 0x8f409181ef0439 0x10540b349198e62 0x4e4398805d0352 0xc0818231027a) (w 0x287e13c89f4943b 0x1403582970516 0x27d40bc80dc9443 0x2884147806b0516)) (q (w 0xc8c18f80d30112 0x39c071805d142e 0x1400189bd108e 0xae450e8919045a) (w 0x84073431f8142 0xae4050831f137b 0x8cc4fd8730863f 0xae605082b9063e))))) (q (q (q (q (w 0xc7e33682890ca9 0x288602e805913f1 0x25fa511c2b901ce 0x288a4fac9f50512) (w 0x6a40ab89f9013e 0x8e451089f50372 0x288e15c831f046e 0x289620c841b1355)) (q (w 0x26400280e90106 0x28a60b98296944f 0x18420c88770581 0x21de5118099144e) (w 0x25de07189770b9d 0xa240028099025a 0x2884433812c9447 0x25fc0dc88771446))) (q (q (w 0xc7c11b82390512 0x25fc0dc8a290572 0xc7c11b82390512 0x9e42e848678572) (w 0x288414b800d1447 0x4b2513c31f0252 0x27d44fc81b902ae 0x289c0738099004a)) (q (w 0x8dc11c887710ce 0x194a096c2b9063e 0x4b438c82a50516 0x25d42e7412d8572) (w 0x39c072809f02af 0x25da152c2890572 0xa9402e87570132 0xa2415c828b0c6e)))) (q (q (q (w 0x152e2a589ae854b 0x13d43abc56f0211 0x21de16482f090cf 0x20fa4bbc2c905e5) (w 0xbb406e49af8166 0x2854020816693f3 0xc9c4d5416781ca 0x1745108099142b)) (q (w 0x7d411d885f02ce 0xfa41f582970d02 0x163c21584250356 0x134c1a884990b4a) (w 0x206418f821f09ba 0x19dc1db84150cf2 0x106c096867f0832 0x194c38c840f0cf6))) (q (q (w 0x20fa096c2a50572 0x17407442a58186 0xc941b642b9813e 0x32c15c80f5107f) (w 0x28440442b982ba 0x28a6091821c944f 0x28ae11b8239000d 0x27c516c0b70b95)) (q (w 0xa940d280e701ca 0x28b2517c12d02ba 0x39c072809f018e 0x28b2518c12d054a) (w 0xa94518805900ba 0x269c12e4a33825a 0x17402c8a3301c6 0x28be0968a2f1462))))))) (q (q (q (q (q (q (w 0x31c06189bd1011 0x284096820f04ba 0x285a107ca2f0fa6 0x32c404805f12aa) (w 0x24f428a80e3018e 0x28bc3e980a1041e 0x1f4c05080e7025a 0x32c12d420f945e)) (q (w 0x28c6152812c927b 0x28ce51788970fa5 0x94c40489bd0439 0x83c5188a33018e) (w 0x28bc09687d30142 0x25fc14685be841f 0x16fe11c82370466 0x112431983b30839))) (q (q (w 0x127424f832f04ae 0x4a4011834f066e 0xa9404f884701ce 0xa344034129927a) (w 0x96c06381291326 0x1f74152829702e2 0x28bc2df82670466 0x1842094c20f025a)) (q (w 0xe222dfc807051a 0x95c503812707ca 0x131a403c1dd0a2a 0x8ec0e181f9085e) (w 0xcdc19785151032 0x8c01080cb069e 0xa9404f80e701c6 0x289c2df4993827a)))) (q (q (q (w 0x39401e825a8b7f 0x264c2df49bd818e 0x28bc1358297137a 0x4b41528129041e) (w 0xd3c40389549327 0x4a41078a0f0f9e 0x39c0118993054a 0x4b404f80e30196)) (q (w 0x70c20481648253 0x4a414b813d02e2 0x4a6001820f145e 0x201e204840b0711) (w 0xcbc035828d0b9d 0x264e1a7821d066e 0x28c62e7828d0b99 0x2dc094824f1325))) (q (q (w 0x38c01180210196 0xa94517809f01ce 0x9a45184129825a 0x31c07180a1041e) (w 0x4b415281290b7e 0x39401e825b145e 0xa9409485bf018e 0x28c2094c12d145e)) (q (w 0x83e413812d816e 0x16fe07289a104a9 0x4f441d817111d6 0x268412c4993852e) (w 0x264c3e949a181ca 0x264e1078129139e 0x1eba517c463098d 0x137c26e82b100a6))))) (q (q (q (q (w 0x28c605b85ce8f5f 0x4f44bf81710b7e 0x83c4c9828d052e 0x83e09489cf0fa6) (w 0x173a2dfca3113d1 0x38c107899384d2 0x16fe4f487d30b7e 0x16fc14688eb13d1)) (q (w 0x38c44d820e91d7 0x16fc14689e90fa6 0x26f44d0420f91d6 0x241420980628b7f) (w 0x38c4f489a70fa6 0x3944f4489b93d2 0x38c4f4489b9136 0x23ac00f80e491d7))) (q (q (w 0x264c3e948eb93d2 0x97403581e6920b 0x39401e8905051a 0x23ac44d800913d2) (w 0x1f4c14a87d304ca 0x4b64f4812d041e 0x83e14b82510351 0x283a3e9c2650529)) (q (w 0x7e4264489b8332 0x241607b825c91d7 0x26320cbc059032e 0xa424c9c12d1412) (w 0x38a0cbc05d032e 0x1740cb8129014e 0x2dc4c9826901ca 0x1642e54197825a)))) (q (q (q (w 0x3940cb812d00ba 0x264e50480e48523 0xa524d0c1970ba5 0x27bc518c265141e) (w 0x83a519c05d0352 0x115c476420f8332 0x941078a32946b 0xa44096805d01ce)) (q (w 0xa4406385cb1342 0x30c0724197832e 0x69412e420f832e 0x4b410781970186) (w 0x65e0cb80c310e2 0x6960cb82970be5 0x171a107c2390531 0x6960d2829184d2))) (q (q (w 0x994438c8eb0529 0x99444d82949343 0x17cc0dc81bb1402 0x17cc0d28197025a) (w 0x4ec250412d832e 0x6961db8426832f 0x226e1a087ad05e1 0xa4a4c0c2731301)) (q (w 0x12b42fd4a3384d6 0x12ac3894a378c0a 0x28ee16485fa9473 0x22a21b1c2c906c5) (w 0x1322454c4e507d6 0xd4c4c3427f84fe 0x127c0a083ca947b 0xf2e0a683d68283)))))) (q (q (q (q (q (w 0x138224fc75d0321 0x12a43044a3f8952 0x8cc4a34a418be2 0xdfc38e84e09487) (w 0x184185471d8956 0x291e2d58294948b 0x2272465c1bb1195 0x2140f4489d812e)) (q (w 0xc2a524c1f3088e 0x3240794a4b854e 0xb243794a4d818a 0x4740dd81a8949f) (w 0x294e16a836a94a3 0x29560dc827b0525 0x86c10b807d03d1 0x9e413a8a0094af))) (q (q (w 0x7040df8a0094b3 0x8e411b8a0094b7 0x25742cd844094bb 0x30c404459b8622) (w 0x297e0508521018e 0x28ac005800d001d 0x269a530c239046e 0x298e12c825b02ba)) (q (w 0xe4414d82ad0a05 0x7040df897e855b 0x299646181c28a07 0xc4a218c17b0861) (w 0x2844e643138696 0x224e2728892939b 0x274a318c00d0c61 0x138c3df49d38952)))) (q (q (q (w 0x130627284c08f7f 0x1d8a4aec37712b9 0x28c5144a219442 0x27d600689f49453) (w 0x1cda2dec3790b79 0x11fc1dd473786f2 0x257e241895e8777 0xf2a4e2c0f11389)) (q (w 0x1449643cb8966 0x20461bc8810925b 0xab250bc01f142d 0x138c45c42ad8562) (w 0x7ee1c981fa9173 0x1fa21c9c3791061 0xe444bd47e986ee 0x226e1bd889a9063))) (q (q (w 0xc024b1c35712c5 0xa2c4b2430189ce 0x257e1bb895e92cb 0x22e24bdc0091361) (w 0x12b41c948b98946 0x207e1bd881e8727 0x1c72454c4a51151 0x1394396471d8902)) (q (w 0x62e1bd818a8e5b 0x28e2036c48700d9 0x121c3c849b18906 0x106420d86610cb2) (w 0x9ac13284768f23 0x21fe414887e9473 0x15ea46cc01f11b1 0x140684a678246))))) (q (q (q (q (w 0x55c07140d18006 0x27f404587e494d3 0x15243ca895f068a 0x1d8c26f84dd05ea) (w 0xac420c86608fcb 0x29a23f2c7e512bf 0x1f9432d49fd8132 0x28843a9804b13fa)) (q (w 0x18dc11f876300ba 0x22123f2c2890516 0xc341a284550116 0xb242a4889b0f2a) (w 0x187c158865d05ea 0x105427586610cc6 0x1d8c26f84dd0832 0xa241458637047e))) (q (q (w 0x67c14c81290cb6 0x1d4c51087e50cce 0xa2414586370096 0x1f9611f831f0ec6) (w 0xfac0d581190979 0x19a4231866b1126 0x198c22684570a7e 0x1054275855d0cc2)) (q (w 0x134c20786650832 0xa24145863709b2 0x1ec2d6859f0b12 0x1d8c18f80e701ca) (w 0x173a4fec7e5047e 0x11643354a6984ea 0x87c0fc8497098e 0x13742698a69052a)))) (q (q (q (w 0xfa4144823f063e 0x10544f981a894d3 0x4a405389cf004a 0x39403d8299052e) (w 0x27ce3b1831f01ce 0x8dc250846f0cd5 0x29a433186691126 0x27f4333859f082a)) (q (w 0x6e40dd89f50852 0x27cc0d5842b076a 0x18dc3f2840f0cca 0xa2411f831f0516) (w 0x59a3f2c58909a6 0x2cc06c4167882a 0x173c043c275010e 0x1d8c0dc81bb13ea))) (q (q (w 0xa2c31b823f063e 0x1e4432d49fd8512 0x18dc26f8975013e 0x22c07282890516) (w 0x173c11f876301ce 0xa2c31b89fd1442 0xa2411f87e50f2e 0x12c4af82f48f23)) (q (w 0x1d4c3f287e709be 0xa64094865b13e6 0x8fc3b1831f0f22 0xa26144828b0c6e) (w 0x242218fc37f0749 0x8b414947538006 0x1e4615883a68ec7 0x1cc20eac09703a9)))))))) (q (q (q (q (q (q (q (w 0xe0a3f2c23f081e 0xb2440f49098ade 0x184342836d0d12 0x257e34680e90096) (w 0x27ce118822d1075 0x27f614c829704f2 0x7a60f480051019 0xa243f289fd0b99)) (q (w 0x1f9611982988b9b 0x27f635c82b10dd5 0x1732510c1f10431 0x86a2e6c28b081e) (w 0x49409d4a69803e 0x7f40f884a1042e 0x29ae52c85c68277 0x65a536c0b31069))) (q (q (w 0x2cc0714125824a 0x29be1f583d6832f 0x39a538c7e50511 0x257c3484a73834e) (w 0x49410d495f8102 0x77c042895e94eb 0x1a1c073895f9412 0xa2410d821d0252)) (q (w 0x105420c868b0be6 0x29de538823f0e62 0x3dc53cc0b50ba5 0xa2409185f30102) (w 0x115253dc23f0e62 0xe4c3f48691061a 0x86409486870562 0x293434482c914f6)))) (q (q (q (w 0x69c09180e90156 0xa2426e84d914ee 0x13ac14587810be6 0x105434684190d16) (w 0x29de538823f0e62 0x28243b68a7901c9 0x1cc453b809d012e 0xa2411f8a710be6)) (q (w 0x1c0c1e7842494e3 0xd042ad858f0e36 0x13742698371061a 0x1a2c15883b709be) (w 0xb2434482c50832 0x8fc39884150d1a 0x24621e7c28b0f02 0x48c04e89d1143a))) (q (q (w 0x1c0e06480c50eda 0xa241648689079e 0xa2c3c086930be6 0x8fc39884150d1a) (w 0x17cc3818288879f 0x243a381c23f0e62 0x14fc504859f0f2e 0x112c22a84570102)) (q (w 0xe4c3f48691061a 0x136405587030d12 0x1a4c2f984df09ba 0x106434582b109d6) (w 0xa2c3c0823f0e62 0x25c4c943cf879e 0x8fc39885f30512 0x69c4af821c8e07))))) (q (q (q (q (w 0xa241e7870301d2 0x106434584150be6 0x86a0d3c23f0e62 0x1a1c09480a114e6) (w 0x1cc42f98289034e 0x173434781a7847e 0x38c2f943cf94e2 0x1fa614c83ce8e63)) (q (w 0x167402c889f0015 0x2274118857b013a 0x8fc14c82970f52 0x227e2e683cf0512) (w 0x39c48d805d0b39 0x281c3bb800a921f 0x243c04e82110b3a 0xa643d4889d0462))) (q (q (w 0x29c42e68289113e 0x6a244fc4eb079e 0x6a602c80e50082 0xac41db898f0689) (w 0x246626f84dd09a6 0x273430d85a90ace 0x246e144808b013a 0x874073805d01ed)) (q (w 0x227410f81a91236 0xf3c53882890532 0x6a644f841b0832 0x1092313c6270b49) (w 0x9ec2c7860907d6 0x8c424c8a010b4a 0xa6414b87a9043e 0x181c2ff8601076e)))) (q (q (q (w 0x106420a81a90c06 0x173414484dd09a6 0xa5a0d4c3cf14e2 0x6a408e83cf14d6) (w 0x75400644258512 0x1bac1db86fe83ab 0x1fa41098a728b9b 0x6a621282890352)) (q (w 0x22ba109c4dd1009 0xa64212c1290f1a 0x6a411f87fd079e 0x6a6269828b14e2) (w 0x10921e7c9f30529 0x6a40bb82950466 0x8fc3fe863b0512 0x295a212c28b09a6))) (q (q (w 0x299408287e9826e 0x24fc21289f300d6 0x18ec11f81a909a6 0x10aa035c2890516) (w 0x41c0e144258b1e 0x48c079489f820a 0x7f4250491b93a2 0x73e0e7876c927f)) (q (w 0x8b44afc5690529 0x1ac0dd81b91402 0x263e2f982890352 0xe924c9c2770529) (w 0x75c10b810b10b6 0x115c4c9882d0c0a 0x1634383870b0926 0x17fc1db842b0b12)))))) (q (q (q (q (q (w 0x6ac26e84d3131e 0x6ec0dc8a01045a 0x17cc14481a900d6 0x4ec14a485b8c0e) (w 0x2804116841f10b6 0x6a403581bb0372 0x1bea42dc5f30512 0x1bc24c7c6e7076e)) (q (w 0xc0250ec6e3076e 0x342b34a658f2e 0x6ec0dc89ef0016 0x1374269872693df) (w 0x27ba538c1a90356 0x16a2539c68b045a 0x29de003800b001a 0x4f40dc822d0466))) (q (q (w 0xcd419984ba94f7 0x1e5c03687b50682 0x224c1f585890b16 0x28bc158868d0d2a) (w 0x15ec3c084150866 0x134c3b68123013a 0x8fc26f84dd09b2 0x185c0d582890516)) (q (w 0x6a40bd81770d06 0x3a2036c85b00d6 0x1b453c885b0e06 0x1ac504841914e6) (w 0x4f4144822f140a 0x216c09486870352 0x67450980e880db 0x1b225dc097033e)))) (q (q (q (w 0x162e42d8289113a 0x162c381c19b01cd 0x29ec349806d012e 0x216c03581a90512) (w 0xa2e145878080db 0x22c34a846314e9 0x162434883451126 0x15243f383110f2a)) (q (w 0x137415885bd1136 0x6a40d5828909be 0x162e164841f00d6 0xa2405087030435) (w 0x1c0e42d806b0352 0x1a1c2c584150d19 0x1a24035828b0e06 0x162e20c868a8517))) (q (q (w 0x3a2145c06b0516 0x3cc0cd8a4d012e 0x1448d419b93a2 0x1644d4419b8336) (w 0x1a4c145819b0e07 0x216c03581a90512 0x75448d419b80da 0x6e4036885b0512)) (q (w 0x6a4035819b0376 0xa2e4a984a083ab 0x2c145895f0791 0x6a40dd81d50372) (w 0x1ac20f819b00da 0x26542f2428b8512 0x6e4145800b00da 0x1ac0cd81bb03aa))))) (q (q (q (q (w 0xb241b2406d8352 0x1b424681a68337 0x1b1422c86c8834f 0x29c410f8a4683ab) (w 0xa24036806b0352 0x29cc523428b834e 0x1ac0d382890832 0x1b414583b70352)) (q (w 0x69e16483da80db 0xa52145c1290431 0x1674005885b845a 0x66452884bb013a) (w 0x6e414485ab033e 0x103c03681a90d1e 0x103c25d890f00d6 0x1b403581a90512))) (q (q (w 0x66442a85f28333 0x1ae0d4806b00da 0x962036c1bf1485 0x99408388130e22) (w 0x6a6132885a8333 0xa2620789e90ffa 0x296a25dc1c110d1 0x8c450045ab8512)) (q (w 0x27a43fe82990fba 0xa262d58289081e 0xe222d5c1dd140d 0x251242ac87f0242) (w 0xeca200c40108e2 0x4dc4954869876a 0x116421b489b9292 0x2c00685a90ed6)))) (q (q (q (w 0x6e43dd490f800e 0x2c00680f88f77 0x74c318491b800e 0x254e00680f2928b) (w 0x1bd24afc1b9128d 0xa624d4c6f908b2 0x65414949e98376 0x109a0cac2651026)) (q (w 0xdfc1db843d103a 0x204e26e84d909a6 0x112a40ec3b70929 0x77412b4a138646) (w 0x9a405d82549487 0x24ac012821884ab 0x251410c4a4d83ba 0xa52012c025023e))) (q (q (w 0x8c42f94a518466 0x11c623884c694e3 0x6ac44947758eea 0x180c2d2858f052e) (w 0x5c414b4a798512 0x1ac2f8826714fb 0x29fc521877494ff 0x8b450082670466)) (q (w 0x171a3bac06b0be2 0x29e424b4a7f8182 0x87c26e84d30c02 0x181441686090c0e) (w 0x1ac2f882671486 0x6142154a798466 0x134c1a782ab0426 0x6161448603076e))))))) (q (q (q (q (q (q (w 0x134c0c2818b0bf1 0x1c1c1448603076e 0x16542c7843f061a 0xedc24a859f0b4a) (w 0x104c2f685ff0bee 0x134c53c84150822 0x180c10f84dd09b2 0x8440e286070512)) (q (w 0x290c302882d04ae 0x8cc03585f104ce 0x2804133877514fa 0x17cc03585f1045a) (w 0x256c239418594e2 0x4b20c5c4c908e2 0x61603585f1030a 0x292109c02114d1))) (q (q (w 0x4fc107477586aa 0x17c413485f292b7 0x11c2534c5c700d6 0xa520c5c18b02f6) (w 0x6162f98a69030a 0x2512534c79712b9 0x29c610c821b0242 0x1efa53cc2910529)) (q (w 0x2a0627184a30b5e 0x16b41b08a35097d 0x129c39787130aca 0x202c1db83a486c3) (w 0x2a0e1e38970946b 0x17da540c4791501 0x10443004a858562 0x8e41e28970950f)))) (q (q (q (w 0x89c04887149513 0x2a2e11c84a08e2b 0x246a546c1cd0411 0x2a2e2508a8b046e) (w 0x2312547c26d04b1 0x237c1b848c59202 0x2c003800e86e3 0x1c07a48df801a)) (q (w 0x246c43f4901801a 0x186a548c2330462 0x2a4e006800b000e 0x2a5635781150cb1) (w 0x2a5e017806b0c71 0x92254cc4630941 0x7041074a9b8966 0x131423688c2953b))) (q (q (w 0x2a7e24e84c688db 0xffe23683ff1181 0x1fd2236c26b04ad 0x14c35a4aa184f6) (w 0x12bc25586789547 0x194c0a68662954b 0x3400385ca954f 0xe402445cb8016)) (q (w 0x270a01cc0dd01b2 0xde42fb49c380d6 0x198c4bb86589553 0x34003856692ef) (w 0x89c3784aab8016 0x10de0068436955b 0x1d760c7875d05e5 0x2abe14a827d0b8d))))) (q (q (q (q (w 0x1ba24e0c9c10a09 0xdb2558c669022a 0x139451f4ab38646 0x1ac4124a3f80d6) (w 0x21ee43d8206904b 0x1d0a55ac15b1485 0x45443d47438676 0x2ade0e5820c90f7)) (q (w 0x85a55cc06b00d2 0x122c3624abb8466 0xb243714abd890a 0x2afe17a82f30562) (w 0x198c560c1150dc5 0xf2a561c1910e7a 0x5645214ac587d6 0x10544974ac784ce))) (q (q (w 0x19c2497c3e7126a 0xd6249ac06b025a 0xf940b24ac98676 0xac417a4acb89d6) (w 0x22660838898959b 0x219a2dfc5bf01c5 0x46a567c45908c2 0x46e0c6818f002a)) (q (w 0x2b46112822109e9 0x46a05dc0bb0ea1 0x267a285c4ef0a16 0x1b2425486c503aa) (w 0x2b4e2c083d6933f 0x128256ac4a503d9 0x2b4c51f4ad78786 0x1412569c4a907d6)))) (q (q (q (w 0x2ac074496f92de 0x2b6e22b89dc95b3 0x2b7622a88290655 0x1b0256fc2790f81) (w 0x105450586c315b6 0x83c56f4a0b881e 0x2b7a56dc2970f52 0x16bc5054adf84ea)) (q (w 0x282e2c78a3e8b5f 0x8dc0fb878d0071 0x2b863e08adf132a 0x2b8e41284910a75) (w 0x4bc20786c309ca 0x2b9e56f85d695cb 0x6ec0dc8ae10bad 0x12242d74ae18d0e))) (q (q (w 0x106436186bf09ca 0x196c035812f081e 0x97c2fc86730952 0x16be3438ae1052e) (w 0x1b1455e81cd15c9 0xa6412f821f0b5e 0x196c0358ae1052e 0x17e434386730952)) (q (w 0x6e40f787c08b5f 0x2b8614b82950376 0x7c40f1807d1109 0x16bc34385f915c2) (w 0xedc4b986be8b5f 0x2b8619e80dc92e7 0x218603584af10c1 0x21c2572c4630991)))))) (q (q (q (q (q (w 0x6ec0dc87c104ee 0x21c634385af0d92 0x59a574c4e71039 0x1f04207878d148a) (w 0x1ea414c829704f6 0x1a1c2d786c90bf2 0x8dc14a416790e2 0x1f04522c27710e3)) (q (w 0x175a575c1bb0372 0x1b240b38aeb15b6 0x1b0a0b3c6870b5e 0x2bae35f85af8816) (w 0x14b40e58ab91049 0x13ca55cc06b0a0a 0x44c034856f0296 0x2a344308381048a))) (q (q (w 0x1b144cf81cd1386 0x12a4035861d0d32 0x4241e54aed8d92 0x21641034aef87de) (w 0x434103485980d6 0x4545754af1844a 0xe0c1d24af38326 0x4344214af58ada)) (q (w 0x2bde0a3814b0226 0x1afc04581150419 0x82a57cc41101c6 0x21c43e04afb844e) (w 0x2bf60e081bf15be 0x44c086804d1085 0x2b6c0d5818d031e 0x235c12482630bae)))) (q (q (q (w 0x1d9c30e86bd0d32 0x12a428287a7119e 0x5344364aff80d6 0x2bf456d486d80d6) (w 0x1afc121884495b7 0x2ac035841115f2 0x2bba422c52d0f4e 0x43427988430ade)) (q (w 0x21b40c981150226 0x1e9c42286c1029a 0x1a64467850510ca 0x12a4035861d0d7a) (w 0x4bc05680af0866 0x12c36384e30d76 0x2ac3a580ab01ca 0x6442e1820a908b))) (q (q (w 0x394071804b0116 0x4c4008884295df 0x1a640598adf0ea2 0xec2eb861d0d7a) (w 0x87c105808b01ce 0x51c0a582970532 0x1d9c1248af715de 0x18744228825119e)) (q (w 0x1e9c29686990d7a 0x1b1c27184a90a0a 0x1a1c2fc87390d92 0x1ac32d81670c82) (w 0xe0c1d44af98ce6 0x2b44421856f002e 0x39c045820b044a 0x2be200bc06b0096))))) (q (q (q (w 0x1afc00b81910356 0x51c57b86c10822 0x2254124814d0296 0x20943b387a70a5a) (w 0x1a6446785050ee6 0x12a4035861d0d7a 0x211436384e30866 0x1b2434385f90e72)) (q (w 0x19cc32d81670c82 0x89610f8208802f 0x205a422c04b0321 0x2064410481780d6) (w 0x13cc48483ba9043 0x1dfa1ddc1cb1086 0x6ac07382990116 0x1dfe0c9818d0096))) (q (w 0x17e4343812f002d 0x1de44238750802f 0x39c01d80b90166 0x82c045890981c6) (w 0x14643be875f09c2 0x15f3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(11,623996742166729257967885664316),(18,6899911046515666509959),(20,1572959),(23,95663820357678),(28,918837689620603028),(39,6369280803736119940009590941777979),(53,516155),(54,9187564022332975931565),(57,856691382891383663474338119699),(58,954850542714306700),(59,7626502960197445134178155145658417),(67,869294244556415123),(93,64684431138816591129526358),(94,133605360902291),(104,837756402579759239),(121,91819019944070),(122,94018043199622),(123,98416089710726),(124,124804368777350),(125,14905419600110310195234),(126,92918531571846),(127,95117554827398),(128,99515601338502),(132,194621209362531),(140,12953452605),(141,6126015639875800311292665824362536),(146,75264635363083714307678375),(148,118209916428351),(149,12952510513),(150,12550848575),(151,12953313375),(157,75264487559447543635419311),(160,16108036281),(168,109412288162616966606446603),(169,2150183021712667094620374800023562),(171,819742553758810166),(177,837765199746654346),(178,1053937981860438154),(179,963872587053916246),(193,8620303888645783627377463232553007),(194,1294399),(197,626472622208523650349258932401),(202,58337570707452373950128295),(203,87421711728787),(204,70729281732942006387622062),(205,856691383371008016592122011674),(210,111225898316026438285582384),(211,109412288162616967747461162),(212,106115422937269),(216,13577348635934796931113),(228,1085487920814080204),(231,7084373970457250087050),(232,282280554095039643588122443794),(234,9298249001915302977622),(241,837769598330101906),(242,1089973376620331187),(243,1089971177462849682),(244,599232499111751435999570624679),(246,2596457951153826598147146302079024),(253,2535581007851665260734022372622370),(257,12618523288959755993175),(263,136902151110825),(265,101167351849095),(274,93698576846899878155403286),(276,136127403826747570550662301185919206703114),(277,129359785610246974478180414),(298,7121285483450149871763),(319,139104596959389),(324,132504104452159),(325,7932924208294122405951),(328,106115557187742),(338,118210050646163),(342,297137346941367964621597106216),(347,12027736546106405347334),(348,8080642281020750913695),(349,968389382498336903),(352,8486470663288824971407),(355,16617195862012337906097615151594356742),(357,1053962723422486732),(363,1058466323049865370),(367,8634062628077853425802),(381,13577672934141973110888),(382,102815746965555),(383,117661569876063),(384,15200986377993126289512),(385,1053968769527734371),(393,14631461015),(395,12470404365078758055954),(396,12470512451469814947858),(397,1040449725516931207),(399,108203214805083494590242854),(420,284754923200821343185946230806),(425,16711868620),(432,330784038566516350808587468363358592794650),(433,856691383371008017142481805338),(435,2596457951153937301133983937396786),(440,986403777786626187),(448,194620672491619),(449,194621209395299),(450,136355885244595),(452,15705358563),(453,16242229475),(454,16242262243),(457,34760417753075173089165338),(477,267898457993624269404040377557231543195676208783245318),(480,13282196222757367775272),(485,13355929156955920621615),(487,7121289989798824869934),(497,837771247731761298),(504,1080970025790455976),(505,1139547061408661709),(506,13429788193594314162220),(511,16980582641),(512,76473708765689468830515373),(530,1914100217960792112),(534,2072817),(536,15906717873),(539,1089970077414260850),(541,111829918476951087208980562),(562,12953550905),(563,1121529913046163637),(566,1139516821147631786),(568,9335169527061367193780),(570,138554908754100),(584,10670530583),(591,12359597778953730048014),(605,1085473625686335657),(608,14020088508102268911676),(624,15643415502336132104254),(628,14351864145614343323654),(629,1859759),(630,2068969203979630533421375311396870),(631,14315123789751604543522),(632,14942159955973048975366),(633,15089733908562725388294),(634,15089887040847405711394),(635,87421577486478),(636,911162558709718156508953706535),(637,2810167),(638,3547451),(639,10671513742),(641,8892199938323725557814),(642,15938563407515484930110),(643,3187043),(644,96217939001483),(645,3367551376800435427685103380448792050972033058),(646,87421711663243),(647,139104060186811),(648,3350823),(649,1121502422705299632),(650,1094477526070509718),(653,11179303436498420613182),(655,316946806048663480548278452238),(656,968374535870169230),(657,8043744287073070301279),(659,8486326530506415587462),(662,3547447),(663,3383611),(664,2580783),(667,108203214751035348977377327),(668,86871217619078),(669,2596450522303779392823708514402326),(670,139104865894636),(671,1693419988130340967),(672,120409073901718),(673,3318087),(674,3023183),(677,18777373889419200718953646369133625378),(678,3514703),(680,3318099),(681,129207314636939),(682,14020088512500382261301),(684,73450877460088965743984778),(686,869296994879168658),(688,3383643),(689,3416411),(690,3514715),(691,1035908187906162790),(692,8523265060698026549423),(693,1089951383434608754),(696,120406859243667),(697,14698561741),(698,287236849347511855016967454742),(701,8929061901822569136274),(702,13392912720395093475376),(703,2973999),(704,3481963),(709,12886335590),(711,3481969),(712,287236849347511855567058911254),(714,3383667),(715,3416435),(716,3449203),(717,2474746160255008440613875285901334),(718,1080944184179867760),(720,91280762353413126405619726),(721,2474746143630839399212046044315670),(724,1116972981198831736),(725,76171477315281164759933111),(727,127007955222614),(728,124524082349806706056069180),(732,316949526759091048599605665842),(733,1094506663799922869),(734,12322906983029065572431),(735,103366643671194),(736,12953518141),(737,12952477745),(738,139101174366365),(741,98967590600860),(742,9298276032309361516649),(757,837771247530205330),(773,14942785992609566883906),(774,1139531116543705242),(776,819735405792378934),(778,837749804301860922),(780,12953518129),(781,927821796849270862),(783,14698143891),(785,1094477526070542490),(787,1697987360237428840),(789,9003105606939157643476),(791,824256598411174023),(792,98968060395688),(793,9187577560622870315190),(794,1135006073687965820),(799,2040049),(801,1094498968963268755),(802,1139544311555875029),(803,139104597418157),(804,130306826453197),(805,2040015),(808,128657558978764),(896,105564794134577),(897,120408268595339),(898,963870386486984850),(899,3383655),(900,2548015),(901,3449209),(902,1697927435847041128),(903,3383599),(904,1053937981860438171),(905,15237587132714521968702),(906,316949224417000716496328384550),(907,316949526759199150935728701496),(908,102266258841655),(909,3481959),(910,316947410622438425180156444710),(911,69519986937908557633470598),(912,139104865894605),(913,129207314849999),(914,1736907),(915,38690090871220856718557232),(916,13614273654228081426494),(917,91277699689437103546294314),(918,309519165923631669388522151950),(919,15790989454925808517182),(920,12886163606),(921,128657491705979),(922,136354878636151),(923,12618090917005437362255),(924,136353804632183),(925,136354878374007),(926,91277847263391892245962766),(927,1035943925054292115),(928,1094477525801844870),(929,138555110105273),(930,940892767316663763386097369196),(931,37783396483988588098682928),(932,8633918497494601515146),(933,1794202),(934,103914385932346),(935,113811198828698),(936,963850593868234838),(937,981886983818403975),(938,1053958323832209555),(939,224308023312483),(940,103914453311612),(941,3481935),(942,232756606400986253084579938318),(943,3449143),(944,119861130018911),(945,869298094457921712),(946,1135026965348048954),(947,3416379),(948,981864992377716826),(949,1134987379708313724),(950,105562915291270),(951,9298028310144627409052),(952,1139544311555596466),(953,15495841549746455691326),(954,1121483178768482438),(955,16980123821),(956,119861130412127),(957,65892323891216899329704014),(958,3481903),(959,51513710602258707198687878088583626790),(960,12885540910),(961,1736911),(962,14228652110),(963,117661569892447),(964,106115490046121),(965,1761487),(966,16644751565),(967,3383607),(968,108203214755541698524864550),(969,14698578130),(970,3449175),(971,3383639),(972,1135043459901522039),(973,1728719),(974,2028466291749552967052931537059858),(975,117660630564983),(976,117659959279735),(977,3514711),(978,2596450522303779392819309930921998),(979,3547439),(980,12953493680),(981,12654745684133082873870),(982,2810191),(983,3800421135786686406678),(984,106115489980589),(985,139101174358189),(986,3416445),(987,113810125045899),(988,113812004135051),(989,106115422871725),(990,9298028306845622304814),(991,14020088512500852293692),(992,963869287847886934),(993,1117010367815278650),(994,9298276039463033012434),(995,1139516821147631770),(996,842270997189091467),(997,986391133402873998),(998,864778549428609102),(999,1116998823077920948),(1000,842269348257251467),(1001,106115422945461),(1002,864793943463911558),(1003,2040021),(1004,136352328237175),(1005,133055269830775),(1006,132504104689837),(1007,131954348826798),(1008,869297543091298452),(1009,1139547611231699122),(1010,136902151168176),(1011,3383631),(1012,73146875104243433854083241),(1013,138549069357177),(1014,136352327803005),(1015,138546787516494),(1016,136352327802993),(1017,2941271),(1018,132504104698029),(1019,120410617798795),(1020,8486484121853924925523),(1021,16712089819),(1022,102266259619903),(1023,8929260079443331440723),(1024,1135007723425087611),(1025,1089990969476702291),(1026,108203325499062034197168166),(1027,1974499),(1028,824241204979908742),(1029,1089999763288154211),(1030,1035923583082487942),(1031,133055269232743),(1032,38689869442725882024812606),(1033,20106926480521241346459497879342301232),(1034,3383659),(1035,2474746143630839403718395256160282),(1036,136351858475181),(1037,8486484158686758821927),(1038,930969599633477189230731780152),(1039,34760417753075173089165326),(1040,76171477072064794515128476),(1041,15200693644017347133496),(1042,316949526648410569313740013594),(1043,102816753819802),(1044,133605831123122),(1045,2028404384168011861222355525255174),(1046,1135043456143368307),(1047,3088755),(1048,2535600816102142132265419658395682),(1049,91277847263391892178780174),(1050,100615985512595),(1051,120408805466259),(1052,120407194837134),(1053,810743601982406702),(1054,916113412504594915006008148018),(1055,120410952908947),(1056,9150422825756194070571),(1057,16616688732438838669006218255830958086),(1058,11142477469355365228582),(1059,113810125013127),(1060,113643749955258445749608504),(1061,11142477469355365228586),(1062,916112505662629218849355423799),(1063,94018915745931),(1064,11476918411),(1065,136355885498548),(1066,5111781311830583937523975525310631),(1067,120410617634963),(1068,2474746143630839403718395256193062),(1069,106115490046133),(1070,16980476085),(1071,1139547061408858324),(1072,11585073225236054728730),(1073,109412288167125514036142127),(1074,3416427),(1075,282281160255261575416230772770),(1076,1040455772025438313),(1077,16980082797),(1078,2596450522304259152287012330291247),(1079,10671538203),(1080,136902151209141),(1081,139104597057723),(1082,13872496541113814605880),(1083,12322906978081263181894),(1084,120409409675419),(1085,2393579367619406385450883066748970),(1086,12886163598),(1087,9298276039463032750258),(1088,1761484),(1089,136352327213111),(1090,98416962224275),(1091,13688060629973163999288),(1092,131954280636463),(1093,118210386387095),(1094,1090000867967975594),(1095,869297544030929050),(1096,1094495120404332698),(1097,1657393389933256752),(1098,3449191),(1099,118209782210714),(1100,136352328261805),(1101,73450729886136926427553966),(1102,100616455315603),(1103,131953543487662),(1104,10671472667),(1105,12953518253),(1106,14698602706),(1107,16980476117),(1108,37783285803524145908793406),(1109,1794255),(1110,129207314784410),(1111,112161864024110),(1112,10670530575),(1113,139104597442794),(1114,6973675491067398676618),(1115,1094498968359362743),(1116,4612231017210527072312),(1117,1139547611030438092),(1118,986391685037965471),(1119,13356005721448725102666),(1120,2040012),(1121,1974484),(1122,73450582312183786861117594),(1123,8966176068551893532811),(1124,139101174431901),(1125,106115154436265),(1126,132504104657065),(1127,15348267597156779278398),(1128,1139544862251368652),(1129,139104530301141),(1130,954866487176437900),(1131,2596450522303779392825357446234138),(1132,118211594018951),(1133,117661570228383),(1134,87421711712395),(1135,1053941280395296874),(1136,1022417731398590602),(1137,106114684657821),(1138,10671472663),(1139,12953452601),(1140,132504104698025),(1141,139100838895797),(1142,134156727500883),(1143,76473192009122789901680778),(1144,130870573684138420438614038),(1145,1941716),(1146,8486331036855090659496),(1147,869297544366366874),(1148,282281160218219458583758716934),(1149,1053937981860438159),(1150,13208413754460270772294),(1151,869295345343209638),(1152,810742502403670154),(1153,139104933011692),(1154,6899847980176219652230),(1155,139104933011661),(1156,7895922622210169888854),(1157,129207314825421),(1158,1139516821147566234),(1159,76171477310752275358351477),(1160,1094475876803010707),(1161,1139547611231641815),(1162,1117026312949178570),(1163,13208620922791976034402),(1164,299615645461887275586459992086),(1165,124806650757288),(1166,1089975025887764626),(1167,73146911988722182323912850),(1168,8929066404872709161106),(1169,1089991520709935306),(1170,1090000317138518221),(1171,1974487),(1172,124826313759663920238805051),(1173,1094477526137757862),(1174,8929264565456209174663),(1175,5132034008455146133830219586699419),(1176,1139547610493149365),(1177,139103993028781),(1178,113261912113215),(1179,8929070911221921120426),(1180,133055605555412),(1181,136905439797462),(1182,986391685037899935),(1183,1121523863249158325),(1184,117661570228375),(1185,1094478076094898330),(1186,842273747646120104),(1187,869297544769175725),(1188,73450729886136926427529384),(1189,131957033582769),(1190,846779544618852499),(1191,1139547061408850132),(1192,851282596369686674),(1193,6641602578041531351174),(1194,133055538421906),(1195,1040449725315375251),(1196,896375582879170236882296061994),(1197,136904835604649),(1198,1540294300586926102),(1199,869297544769167533),(1200,13577380165530571038768),(1201,136905439797450),(1202,8782738975628487836682009014820906),(1203,134703127953589),(1204,128106058154153),(1205,139104529907893),(1206,2974031),(1207,2596450522303779392825907806027802),(1208,9298280542513306992820),(1209,4949509653182388188787003699830870),(1210,6715331001493094449206),(1211,827014676003959744623005843470),(1212,87421510344839),(1213,8929066404873044705419),(1214,1058448728715903115),(1215,819754099772031030),(1216,1139531114798727325),(1217,8966158069548157419667),(1218,16309305557),(1219,119861130453138),(1220,139104596959411),(1221,14698496147),(1222,102815008792718),(1223,9150675058121249792105),(1224,1094478076094881962),(1225,139101174431925),(1226,106115221594269),(1227,7121294492848293650486),(1228,103366643761299),(1229,918820645982339210),(1230,11142342361366476963854),(1231,61481906571500140352864891432895733815),(1232,139101174456501),(1233,15975159617400802197518),(1234,120410952949907),(1235,98416425255046),(1236,9298249016208954138736),(1237,8486470663288824971398),(1238,73450582456316567458594962),(1239,118208171581587),(1240,124826313759666119262265406),(1241,1040432681274695830),(1242,118208171458695),(1243,968391031765778567),(1244,2474607494346439414101610206642190),(1245,235226743528457478738983337998),(1246,103366643671179),(1247,599232499111764944048062873734),(1248,2596450522303779392819309930954790),(1249,93696104969681552993083430),(1250,29922832695026112912244742),(1251,1085473625619234989),(1252,11142189238979213516838),(1253,599232499111764944048062873743),(1254,824246153117778006),(1255,117659959222411),(1256,828762947891486858),(1257,11585118260682304167978),(1258,101167351980179),(1259,139101979771053),(1260,1302623),(1261,14631485535),(1262,940873120095352198418110701628),(1263,916112505662633731796509712434),(1264,111829918476951087208980530),(1265,139104597401805),(1266,113260301246479),(1267,136903023378527),(1268,106115221545129),(1269,102815008792726),(1270,1657393389933265000),(1271,8486371567602402451558),(1272,7121253958802984001682),(1273,7121276478999942758446),(1274,6863008549519725232191),(1275,986391134678106271),(1276,112712559599764),(1277,96217938968711),(1278,9298194954321929101383),(1279,837768498281513018),(1280,98967590600862),(1281,309519165923762284773838815246),(1282,105565197271208),(1283,9298276039463032791218),(1284,864787346394071183),(1285,13614260141229840515131),(1286,1035945574924935239),(1287,102816753819818),(1288,76473487157030168680571050),(1289,1099011914909573335),(1290,73450730012249808406995078),(1291,7933045820878834753671),(1292,601703846640862854327546560650),(1293,118209782210702),(1294,9150639029324163661929),(1295,477901983772133113061960728634),(1296,851281496925184150),(1297,869298644414996538),(1298,968389380350853254),(1299,7932924197847889428614),(1300,968374537145409671),(1301,1121502422503882887),(1302,6899798441130074390662),(1303,1139547611231781052),(1304,106115422920874),(1305,1139516821147680944),(1306,7261701871814302299409699757154342),(1307,133055537987707),(1308,9150688559029829476539),(1309,981871587366658123),(1310,1121516168144322706),(1311,15643401989337891192891),(1312,138550948642939),(1313,1094478076094898346),(1314,139104932602037),(1315,869295895434633391),(1316,134704335896755),(1317,16107872462),(1318,1094477526137757831),(1319,9298212923638247186507),(1320,136902151209143),(1321,986403780873633931),(1322,1139516820946280621),(1323,8929061902373466046630),(1324,869298643206914205),(1325,1085473625149415582),(1326,1121502422503882910),(1327,7932942225441410891910),(1328,9187532497135450030186),(1329,6936818041062713122950),(1330,12655335695821208166504),(1331,73146875099735434166681735),(1332,1860049874130231318),(1333,106115557032094),(1334,100615985537171),(1335,109412398910643651826434090),(1336,8523238036351483216022),(1337,8486335540454650929254),(1338,75264635363083714307678358),(1339,1116991675178483832),(1340,106115422945438),(1341,7121276479000144109688),(1342,106115489964203),(1343,120409073893531),(1344,37783396492988639789695036),(1345,76171514204273958687506601),(1346,927828391569842247),(1347,15503442026),(1348,76171514204268461733347497),(1349,9187577554575019221164),(1350,767558491911644794567556259862),(1351,1139513522210095258),(1352,623995229164649726271867469996),(1353,927840490828922958),(1354,8486430115490425069607),(1355,102266259095598),(1356,1139547611231748280),(1357,94904624722236330264051738),(1358,136905372475561),(1359,1139547610761625785),(1360,139104395731117),(1361,1089984367172116495),(1362,128655343706227),(1363,8633913996085943459883),(1364,113260301639771),(1365,1035926881885814886),(1366,1117021357562339383),(1367,139101174431902),(1368,9150620988537844391975),(1369,133605361377434),(1370,8966176069101918019757),(1371,767558489956276409755230191635),(1372,2596450522303779383818158527004691),(1373,1121502422369714342),(1374,133055269232695),(1375,827014676889007141744320045070),(1376,8634112112688173015079),(1377,6125867125761139547940346212507662),(1378,109412398870107956040917039),(1379,8965986917367544127627),(1380,16645005526),(1381,124806113878154),(1382,12322888963682485264398),(1383,2535600817310809674953263623241762),(1384,123617129618052973334986786),(1385,309520677302469799986300674090),(1386,316950433342860874519413243952),(1387,1121530463808970936),(1388,87421241901083),(1389,9187564033878250463318),(1390,8966135553199758000274),(1391,7896075762190894997590),(1392,117110606110860),(1393,216440855484395575323492280163352502001714),(1394,139104933011644),(1395,963876435814318166),(1396,113643491687329515422146616),(1397,117655261200470),(1398,18582146183136463843990378510068104569590464034841514731823151),(1399,51513710602258708527105656823631700006),(1400,767559398716689967782268624937),(1401,6125817572492714679233438269390862),(1402,1000363754957387841463699431462),(1403,2028404386284037923464322595741730),(1404,3378854205705064800749888901564455019300184102),(1405,93696215663658443332698134),(1407,22747005673417676887711424697354005123730126487578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c296812f0a09 0x45457c818d0482 0x190403584110d7e 0x196c36382270e72) (w 0x2bf612f82970356 0x424421803107b5 0x13bc04585070412 0x454089810d01ce)) (q (w 0x14b439e818d0096 0x233c28288650f4e 0x4bc580c14d00d6 0x175c0d58afd0d82) (w 0x98c1308227052e 0x1ce4271801704be 0x187435e86990d8e 0x19cc36484a90cb6))) (q (q (w 0x19042fc86870866 0xee457a401782ce 0xbd21dcc84309e2 0x20941dc8057056a) (w 0x2bbc0a581470156 0x1d6c38d852d0efe 0x28fc2828ab90efa 0x4bc35486c309ca)) (q (w 0x1a641e684130812 0x12a4035861d0d7a 0x175a15ac1150866 0x28fc1dcc6c315b6) (w 0x2ac54d4af58efa 0x12c29280e50ece 0x53403581930efe 0x2bf40978af495fb)))) (q (q (q (w 0xad608a82b50d82 0x16041ec80351085 0x28fc1f581af10da 0x12c0c78af309ca) (w 0x1af434c80ab01ca 0x44c254806b0c3a 0x53457a8afd021a 0xad435f84110d82)) (q (w 0x2bfc2728aea95e7 0x1044360814d15e6 0x1b2409782b50d7e 0x1aa408a89c8856b) (w 0x1b0420884130d7e 0x1a6451f8b010efa 0x12a4035861d0d7a 0x1b0c09784e50866))) (q (q (w 0x175c0d5821f15b6 0x98c1308297052a 0xad636482b504be 0x1ac0c681b315d5) (w 0x1afc20886c1029a 0x196c00b82b50912 0x190433985f90d0e 0x6cc44949c982ce)) (q (w 0xc24579c6c315d7 0x190429a858f1182 0x192c4e7806295eb 0x2ac07280e3003e) (w 0x1b240358af51536 0x1afc20886c1029a 0x196c00b82b50912 0x190433985f90d0e))))) (q (q (q (q (w 0x8141254aff82ce 0x13f407289c90156 0x1cb42c9804b0f4e 0x6ac56d86c31126) (w 0x2bfc12f82970bae 0x1afc20886c1029a 0x1ac00b82b50912 0x12a40b386410cb6)) (q (w 0x17e434386730d92 0x14b40558aee802f 0x8160358505104a 0x83215ac12f022a) (w 0x1d9c3af88610922 0xad44e4c5170a32 0x73455e806b022a 0x81257fc65b0d8a))) (q (q (w 0x1b140e68abd0952 0xc5a102c6c909c6 0xd7c03883330aa2 0xe0421f87bf0ada) (w 0x14942ba85970f6a 0x2ac0718aef0116 0x39c0d58844862f 0x168c10f808b0532)) (q (w 0x81457e8317102e 0x2af436484a900d6 0x8160ea86c5039a 0x51c11080711389) (w 0x2bb44cf843f0296 0x1d9c2cb852d048a 0x21b44678505104a 0x73455e84a900d6)))) (q (q (q (w 0x75436484e30d8a 0xa6218bc10d0226 0x14cc0d5875f044a 0x89603582451376) (w 0x2ac056874b0d75 0x8841c0859086bf 0x13a427884ef0ada 0x8940a5814706be)) (q (w 0x394071804b0116 0x187435e86990156 0x89c24b4225839a 0x21841afc5330e16) (w 0x1b1455e84a9044a 0xd7c122422589c6 0x734254806b029a 0x2724102435f89c6))) (q (q (w 0x1b140e68abd00d6 0x4341128316840b 0x2bfc1af82050226 0x196c55e86c50952) (w 0x1b1c0ea86c909c6 0x1e3c2cf8496840b 0xc5e08a82259386 0x138c0ea82270449)) (q (w 0x89636486c5157a 0x235a1afc597119d 0xe040a6853b0922 0x12a4035835f133e) (w 0x138c36281cd157a 0x22c41a4435f8d92 0xe043be814d0e7a 0x22c10485910a52)))))) (q (q (q (q (q (w 0x13d42b7835f1212 0x6ac18b8225021a 0x98411382970bae 0x754102825f04c6) (w 0x187435e86c709c6 0x73455e86c900d6 0x27220eac65b0d8a 0xad2102c1cd00d6)) (q (w 0x18a112c6c90952 0x13941dc4261803e 0x1b2408a8205044a 0x196c36281cd157a) (w 0x19cc320801703aa 0x8960b386870bf2 0x1afc15ac4110d81 0x912112c225062f))) (q (q (w 0x1ac112814d15ea 0x1b140e686c90952 0x17e400b81d50cb6 0x19cc0b386410d0e) (w 0x14c32586a8844b 0xd260358af90322 0x45418b812f03d9 0x2b6c36184e50692)) (q (w 0xa542eb81ab043e 0x754112825f052e 0x1a1c2fc8017157a 0x19cc03586c90952) (w 0x5e0b386410cb6 0xf620eac4090d85 0xeea0f6c03510d6 0x1af434c8013035a)))) (q (q (q (w 0x64c57d802d0c3a 0x4540358249031a 0xb61db81d48027 0xe920eac019074e) (w 0x2b442b78383005a 0x51c1dd81d50416 0x1a6436080130296 0x454035861d0d7a)) (q (w 0x22c06f85f88027 0x2bec06fc04b0156 0x1ac0a68a9b0326 0x8840ea882a844b) (w 0x81c106814b028e 0x1af434c824515e2 0x75608a806b0c3a 0x1b040ea81cd0025))) (q (q (w 0x1e9c2968895044a 0x14143b98ab90ece 0x7560358115119e 0x4241e583ed0b5d) (w 0x7b427888430ada 0x92436085d704fa 0x1a640e58af70822 0x10cc035861d0d7a)) (q (w 0x88608681130d7e 0x23e2112c08503c5 0x1cf41ec83cb0062 0x5b6035816d02de) (w 0xfd439e845700ed 0xfa41718031098e 0x161c08483cb07b6 0x210c27784f50a0e))))) (q (q (q (q (w 0x80420886c102da 0x1a640e381cb0482 0x12dc035861d0d7a 0x43408986bf04be) (w 0x108c1fa40778866 0x13cc22b8587092a 0xfa41718035098e 0x1d5c25b83cb07b6)) (q (w 0x1a439e816d09e6 0x187434c820901be 0x89c12f81ed00d6 0x1afc46b84110d82) (w 0x14b43d388cf10ca 0x1ac3b9870b0a0a 0x53415a40698866 0x219435f807700d2))) (q (q (w 0x1c2c28287a7119e 0x1a6089806b0ee6 0x2ac04580e30bf1 0x1d7c12480778416) (w 0x1ac28b85190ece 0x5b620886be81bf 0x7540b6416f822a 0x1c1c00941ed8cb6)) (q (w 0x734387878f0a5e 0x8062c4842a8027 0x5b4009859f10e9 0x1b040f684090d86) (w 0x2bf42fc40138cb6 0x37e0a680df02db 0x233c3b388650441 0x4540e686c500d6)))) (q (q (q (w 0x88609785f883db 0x196c00980df03da 0x1d7c03b8a9a8027 0x1ac28b85190ece) (w 0x1afa03bc14d02da 0x1dc06fc1150816 0x139c36184090d82 0x17e2009c65b0026)) (q (w 0x1de3d3852d0efe 0x884282416d80d6 0x1b0c273816f02da 0x5b632d806b0812) (w 0x125a03bc0770cb5 0x1b0a0b7c4c908ae 0x169c0b741ed837e 0x884034407780ee))) (q (q (w 0x1ac03b8069822a 0x4c120825f0d8a 0x8ea03bc65b039a 0xa5c1c4813d0ee2) (w 0x1b0c12f82950816 0x9040b6807709ce 0x71439c86c70026 0x89c32d81cd0d8a)) (q (w 0x59c320865b0ce6 0x4e34386c7002e 0x88446784e70b5d 0x21643b381150d7e) (w 0x1de32d806b048a 0x104435f812f03a9 0x102436184e70bf2 0x196c03b814d0d82))))))) (q (q (q (q (q (q (w 0x5ba03bc65b044e 0x81a097c78f0b3e 0x1dc32d806b00d2 0x1a603b825f025e) (w 0x102c0d5887b0d7d 0x1024360814d052e 0x1ac03484e70d86 0x89c03b825f0cb6)) (q (w 0x59c320865b0ce6 0x1a1c39c86c7002e 0x9f42eb40698026 0x6440d5829700ef) (w 0x1ac05580e50096 0x4f440c81c2825f 0x2b8a0b6c295052e 0x1ce432d822100d6))) (q (q (w 0x23ac3e0416f8bf2 0xa5c40c813d03ab 0x5be0b7825f052a 0x196c40b8205025d) (w 0x1b1439c865b01be 0x139c36186410bf2 0x75206fc6c702de 0xa5414b813d037e)) (q (w 0x139c36180df04be 0x1a411386c702de 0x19cc36386870026 0x4e00b81670cb6) (w 0xeca034c49d0991 0xa5206fc411071a 0x4c343807700d2 0x115c4b94013802e)))) (q (q (q (w 0x1de36284970932 0x204264827703c5 0x133424b807708ae 0x1a1c20486c309aa) (w 0x4c25986c1095e 0x234a03bc0170ce6 0xd6401680770c4e 0x89c208874b0d7e)) (q (w 0x1aec266865b0d8e 0x1b1420486c3096a 0x4c25986c1095e 0x2302016c673002e) (w 0x4be481807787f2 0x12bc36086c5005a 0x19cc00b80130966 0x5e0a682448027))) (q (q (w 0x131a016c37f15a5 0x11020b3c1f903ea 0x11e4362416f86fe 0x8164a58a9883ab) (w 0x1dc2110c3c91261 0x12c073424183ae 0xad63d3806b0e7a 0xb8e0f881f5042d)) (q (w 0xc5e25a82c910c5 0x109a1a4c11d14ad 0x14c454d435f8732 0x23d21c0c14d0e7a) (w 0xe9e11983c3037a 0xee625284a70d99 0x1bea1ddc4a30da1 0xa1a1e4c47d0906))))) (q (q (q (q (w 0xa1e12c825d02e6 0xfb614d829f068d 0x1bba1ddc4a70775 0x14da1fac4a50946) (w 0x1124319443f8562 0xac45494491888e 0x1b5425686fc89eb 0x121c33043bb8776)) (q (w 0x2c48045298916 0x14c6231862a8a5f 0x15d625684b10ddd 0x1e922c3c7290855) (w 0x85a2c8c489022a 0x14c34245a381e6 0x45424f8acc8b5f 0x187625486d4893f))) (q (q (w 0x124a313c12114ad 0x17921c8c3950722 0x1b42319c5cf08fe 0x15d62ba86cd0956) (w 0x2ea320c94511e9 0x251454740bb817e 0x1406a46bd8016 0x12a433d40d58006)) (q (w 0x3dc2d147298df2 0x187625a861c8b47 0x10aa3abc8410de1 0x734412477f9062) (w 0x49c07f478f890a 0xf240ea86c68f4b 0xe2409380f883ab 0x1e4608a87908793)))) (q (q (q (w 0x1ed637c84a50dd9 0xee436a84b10de5 0x10fe245843e8773 0x205e37c84a70d9d) (w 0x206635883eb0d65 0x14a435f84890cb5 0x1afc24186e68cb7 0x11ec2ff480f901e)) (q (w 0x342ce482b8c0e 0x13c2418c00b000e 0x1282056c0ad015e 0x12bc33640af888a) (w 0x21160b8852e9083 0x216624284810cc1 0x237a430c115063d 0x1bba431c9ff0966))) (q (q (w 0x21ae552867d0966 0x1ac2458c4ab0de5 0x246a475c6710966 0x1972480c27b04ee) (w 0x2402484c6d308fe 0x12cc2f84931878a 0x12c4369494b8c02 0x6cc30149738de2)) (q (w 0x26ee3188adc933f 0x1a024e2c4a90cf1 0x1bb24e4c4b3094a 0x1bfa547c67b029a) (w 0x180a55cc66b08fe 0x2b4e2f886090e5a 0x19ea4dcc14d1371 0x6cc3594adb8366)))))) (q (q (q (q (q (w 0x1e3e257878e95c7 0x1d92576c4af0c09 0x12d42fd461d8c3a 0x12a437e47658be2) (w 0x128c33e4aef895e 0x1b2a577caef0d02 0x11f435b4af1894e 0x2be652c829495eb)) (q (w 0x2bf625684b50cf9 0x2bf433a84af0da1 0x199423f86f68da3 0x2bfe1168a7695fb) (w 0x26ee006891b1375 0x3400580070ed1 0x2c0e15886e49603 0x11b21b1c4b106c5))) (q (q (w 0x2c1e4a28b058a5e 0x25c2584c47d0f81 0x41409b813f1256 0x2bd43544b0b8462) (w 0x179423e85d695eb 0x2c3e02986aa961b 0x10da40cc8190d71 0x11f437b4b119172)) (q (w 0x16ac5884b138d86 0x87c31a891b14ee 0x2c5e1718a56962b 0x16aa4e2c9c91389) (w 0x25262058949100e 0x145258cc2671569 0x22c437e4b1b803e 0x271437943f587ea)))) (q (q (q (w 0xeac05748b19392 0xec61d8834e815f 0x271611686311521 0x2156082885511fd) (w 0xe224e4c22d1521 0x145411985ab075a 0x29da548c1dd0432 0x1b9a588c6351622)) (q (w 0x1bea58ec47908f6 0x12040164b1f8902 0x1be445c86f4805b 0x1a040a686f29643) (w 0x1d5c01686f69647 0x1bfc37d86e90de2 0x414313402d8cfe 0x8cc03686408c4f))) (q (q (w 0x190620483f480db 0x2c7658e8b1f0dd1 0x1bda0ccc1d30331 0x4145414b1f9642) (w 0x1c2934a838462 0x1c4a94b218c62 0x1c4c41149538016 0x19c425a86aa9047)) (q (w 0x2c9e1db8822964b 0x11cc20183390595 0x3d219cc4c90996 0x14bc39f8231149a) (w 0x2c641f28241116e 0x77412c8041083a 0x290a1f2c26b1486 0xafa201c26b14fa))))) (q (q (q (q (w 0x70a013c027069a 0x1e8c4ae447382f6 0x53423c89c094fb 0x1dfc2144b298216) (w 0x6441d082f48eff 0x16243d387e70e26 0xe860d9842b0b26 0x161a595c1f111e9)) (q (w 0x295a596c47b076e 0x1b8a0f4c8f503d2 0x1bc2597c67710da 0x277a598c67f10da) (w 0x277e37a86ed1352 0x1b9c371845913b9 0x21fa4eec6e50dd6 0x7744958199075a))) (q (q (w 0x128c31a4b338822 0x287c14a4b35886e 0x11f43604a1f932a 0x2ce626086ce966f) (w 0x58a3dbc0b50f6d 0x84c2d1416390a2 0x214607180e7016a 0x168a575c58f15d5)) (q (w 0x21464888851013a 0x24462d1812713a1 0x10241c487431425 0x2cf60648ab29677) (w 0x202259fc4490765 0x255e01d806312ae 0x2036002880d1139 0x27125a0c03b01a5)))) (q (q (q (w 0x208a5a1c23101fe 0x2d1e1db8b4580d6 0x159c2d486150b3a 0x2d2e03588b89693) (w 0x1fd25a6c03f00c5 0x255c07347f584f2 0x36a5a7c0a101c6 0x272c0734047808e)) (q (w 0x2d4e050880d16a3 0xa2a5aac0530d6d 0x1ac123428b8142 0x9260358248848f) (w 0x912125c06b0495 0x1ac39e424580d6 0x270e24289c28e7b 0x2b3254dc06b1535))) (q (q (w 0xde443b437b86f6 0x24a6035892890ef 0x2a22566c47d092d 0x12145464a89820a) (w 0x23160e988c4951b 0x6921d3c3c7074d 0x1ac1c041a589ce 0x5e25980168703)) (q (w 0x2882541c3ff1505 0x41c2004a2183ea 0x1cb6035872c8803 0x2b3a38ac47f0e29) (w 0x12cc4364acf81e2 0x2bde0778af690db 0x235a2c8c28d0b21 0x120c2cd48d780d6)))))))) (q (q (q (q (q (q (q (w 0x2b0e0358ac28b37 0x210a55fc377157d 0x1ac4b7484381de 0x2d5e119897092df) (w 0x277a569c18515a5 0xfd44ee49df88f6 0x13e035804e93bb 0x112a3bfc4e30efd)) (q (w 0x1ac5464b59870e 0xd8e1bc8362951b 0x234200bc06b002d 0xe54567437988d2) (w 0x1e462438790959f 0x166a0cac22d0329 0x139456a437786ee 0x26e625989b88b37))) (q (q (w 0x127a497c3f9125d 0x1ed44ef449f851a 0x277e01f836e8f6b 0x223e4a38171111d) (w 0x251e04e809701e9 0x1ed637b87b50dc9 0xdb419682a705bd 0x1b0c4d48acc85bf)) (q (w 0x251c4824ad58dee 0x38c41a801f13be 0x70a41ac0cb01ca 0x9a406d829702f2) (w 0x2362482c231016e 0x5d42974b5b92aa 0x2c163188b0496bb 0x2d7e13b889f0ec5)))) (q (q (q (w 0xeca5b0c05315e9 0xa4c264813f088a 0x5c59b86f096c7 0xbd41558b6304be) (w 0x7143e18af516c2 0x2c265848a7695eb 0x1b0c59bc1b30e79 0x2cdc3784b638d82)) (q (w 0x2d845b1847d0dee 0xf741c44b378f86 0x2d8e0b8816487bb 0x17124c9c22d1325) (w 0x21b42ef45c58356 0x272c11889d496cb 0x272e05080e716a6 0xec4ea82131011))) (q (q (w 0x2d9e05080e301ce 0x9f42638473052d 0xc8c10e80d3088e 0xec40488d90042) (w 0x8c405080e301ce 0x15141bd44c796ce 0x2a142ff4b698856 0x19dc1588670950b)) (q (w 0x1b042058af296d7 0x100c0b24af38822 0x290c12c80410807 0xe925b6c26b03ba) (w 0x61e1bf83d7030e 0x2a3a5b7c99f0855 0x61c3894b718366 0x6942c48707102a))))) (q (q (q (q (w 0xfc20c3c4a307d6 0xdfc1bb4b738c4e 0x16c3bd8567001e 0x22321bbc41d05de) (w 0x3941bb8413169a 0x934127808b013a 0x275410b821b038a 0xedc0c385de849b)) (q (w 0x9321bbc5dd0bc2 0x178c20383bb0302 0x9a409b88350f1a 0xa5414c83f104ce) (w 0x7541bb424d8302 0x241414b81ab0bca 0x172a1bbc181049a 0x26f416e440784ce))) (q (q (w 0x11cc1bb8413111a 0x101c14b81c302e2 0x8b4118878d106a 0xb760c0824d120a) (w 0x1be42e681b30e4d 0x263c39343778dfe 0xb7437d86f50366 0x754126821f06ee)) (q (w 0xb76209830a849b 0x6cc1db81870d82 0x1b1c36286bf0d86 0x7543c6824d0d92) (w 0x61c20b830a830f 0x1e3418541878f1a 0x16b45348674849b 0xdde54087bf00d6)))) (q (q (q (w 0xd6419e88dd01f9 0xfc444f87e8880f 0x1afe0c081870532 0x1ac2c688930cf1) (w 0x116445c84970e16 0x1efe5a58ada8ef7 0x1b9456a89290b3d 0x1efc3bd49298cf6)) (q (w 0x1afc10f892903aa 0x1dee0c38181005a 0x1dec34085cd1689 0x24a457781d5005a) (w 0x6040c386bf043e 0x1efe06980e48ef7 0x1dec16ec78d05b9 0x24a603587168ef7))) (q (q (w 0x1bd4035898f1045 0x87c3bd86fb0cfa 0x61c57781d50d7e 0x1afe20b824c830f) (w 0x61a3bdc06b0ba1 0x24a453b41878d7e 0x2bbc0ea89ff121e 0x38c05b85ca9253)) (q (w 0x167c3cb895d0116 0x29dc58087c1159a 0x87c1168437121e 0x9a413285ca937b) (w 0x1f7441a89bd052a 0x6fc4944835919a 0xa5414b821f045a 0x26f60c38835119a)))))) (q (q (q (q (q (w 0x84c534c03b00c5 0x22c18380e701c6 0x1ac11587a312ba 0x29dc58087c113fe) (w 0xa640bb88cd0302 0x1aac18a82289503 0xac16182e50c42 0x25741f68343068a)) (q (w 0x4042498391097a 0xcc42cf85ad0f2a 0x1ac1ac87130ee6 0x22c04b83770ba2) (w 0x29f4115422988b2 0x8a434086d500d6 0x179412f8a210116 0x27410980e68453))) (q (q (w 0x2bbc0ea822885cb 0x2a044ca83070bae 0x61c41a89bd05ca 0x10dc4ca85e28453) (w 0x233414c81770452 0x1c5a114c9bd030e 0x1baa1bbc4590ef6 0x1ac40883ed8816)) (q (w 0xddc34086d50fde 0x75449487f50bca 0x18865738aef083e 0x188421b87f50bc5) (w 0x20d4466821f045a 0x8a611489bd030e 0xd6419e88dd00c5 0xdaa310c839060e)))) (q (q (q (w 0x39401f836b866e 0x1dee30a88c30192 0xcdc08080c906e1 0x5dc310828506b2) (w 0x60414a829905ca 0xdec1f64371906e 0x22e43f780530d92 0xb141b543ed883e)) (q (w 0xdae46182f30192 0xfb45aa86b70b52 0x1dec03584e10eb6 0x24b45a843ed860e) (w 0x1d6c1b54621813a 0x13842b58aa30d6a 0xc1c57781d507da 0x87c310877b00d6))) (q (q (w 0x20d4114883706e2 0x9520c3c181030e 0x22e42e6422983b6 0x166c30042559046) (w 0x75418584130c12 0xa5c0d5878d030a 0x754389859f15aa 0xa5410f81850776)) (q (w 0xa460c38291030e 0x6141b5c8b90c11 0xa5410f86070c0a 0x1fa41f84371830e) (w 0x24a21f6c1810532 0xfb4310c21f0462 0xa442e3827504f2 0xdaa148c371030e))))) (q (q (q (q (w 0x181c0c28295043e 0xedc301436b830e 0x124c20b872313ba 0x167c2d68359049a) (w 0x182422c84a30e26 0x754303836b04be 0xa461488187030a 0xdae133826514ed)) (q (w 0xa460c382910c09 0x29aa1f6c27514ed 0xdc414888cd030e 0x340798aba830f) (w 0x3ce31880070016 0xa460bb82651616 0xdc6082813f16ad 0xa641b8818107e1))) (q (q (w 0x1282391c1870466 0x8cc0f881fd074e 0x2d5c1e181e8874f 0xa441b88723074e) (w 0x61c1198a510532 0xac436541878302 0x39c53480e28787 0x264c3f482988e47)) (q (w 0x172c0c3829504d6 0x264c14a827b04fa 0x2514236477b830e 0x11c40c583fb16ba) (w 0x11c642984c887f7 0x11c23f4caa30e79 0x172a41ac1871326 0x20d441cc27b04fa)))) (q (q (q (w 0x61c4c9877b0462 0x295c09b89528ef7 0x294414c826b04f6 0x61c4c9877b0466) (w 0x290c0b889c8830f 0x27140c3477b83ba 0x1d1c35f8676906b 0x1ac33d867f0cf2)) (q (w 0x19dc1db8726928b 0x19ec4a2841112a7 0x2516035867f0d02 0x1a0433d859b0cf1) (w 0x208c44985cc937b 0x2b12510c7130b12 0x1bfc37483eb09f2 0x16240a689c11442))) (q (q (w 0x13e646788650e26 0x13e43788b270dc5 0x29a61f581a489f3 0x1554433c38f10cd) (w 0x29f61f58ac50362 0x29f402984170d71 0x219438985ad0b12 0x1df439e8397119e)) (q (w 0x5344e080eb09c2 0x2a0420b8b549503 0x2a06270877d0e7a 0x2b34230845f0efd) (w 0x1bcc36086290d3e 0x162427c8a810de2 0xada27cc7130b3e 0xd142a1839f0586))))))) (q (q (q (q (q (q (w 0x14c028813301f6 0x270441184610116 0x2a3c56682b50e7a 0x18b436d86030dda) (w 0x13e437b86f90d86 0x167c3ca877d137a 0x1c4c3b984e10a0a 0x18943bf42b79162)) (q (w 0xedc230845f0d3a 0x1c4c2c488230e2e 0x1ada161c8230b9a 0x1b1c3748b5506f6) (w 0xb0e270875b0586 0x12a437f85cd0e4d 0xb7415b42c38586 0x10cc41a8169128a))) (q (q (w 0xa5410f877b0356 0x13e60c38789052e 0x1cb22a1c4170e69 0x1b042a1872796c2) (w 0x1cd420887990f86 0x1bc420b87268a87 0x1e643e1854308fa 0x13e458987350822)) (q (w 0xa5414b877b0356 0x80c10e44f9830e 0x39c52d420388a2 0x1cf402582030422) (w 0x115c3ca877d0216 0x1c5c3b984e11382 0x27fc46f806b029a 0x29dc584891b0f82)))) (q (q (q (w 0x87c11681ab037e 0x252414a82971162 0x6043c484f90812 0x2ccc44d4203830e) (w 0x1ff4172840689f3 0xfac0d285890e26 0x101e45886810cf2 0xedc203806b0b0d)) (q (w 0x41414281ab165e 0x22c459881df02ee 0x13e409b88ff038a 0x97c0c08187051e) (w 0x1bb2203c6bf0406 0x101c2a1c67b10da 0x97c09b88ff038a 0x61c101828f09f2))) (q (q (w 0x60414783f10302 0x11f43ab44078406 0x1d9c2c4824515e6 0x105c59b85170e1e) (w 0x60409b88ff038a 0x2c322c3c7c30e6a 0x1e642c38b0904ea 0x5dc12f88b1080e)) (q (w 0x61c101828f09f2 0x2722203c2dd0302 0x27fa2c3c1dd04ce 0x1ea411887279446) (w 0x80c20382990b0e 0x1ac15b4789830e 0x20d40b4821f0866 0x61c2c387890462))))) (q (q (q (q (w 0xade10184070532 0x1bc411813503a1 0x2b3454d816908c2 0x1bb454785431062) (w 0x1bdc37c86c30db6 0x167c3b382b70366 0x1e240358713119e 0x1ea412f843303fe)) (q (w 0x161c4588231043e 0x61c10184070532 0x2c2413c8b0c80df 0xa6411887a900de) (w 0x19fa037c203080e 0xb0a09ac73512a6 0x161c10f813500d6 0x104c10184070532))) (q (q (w 0x61c03784110e6a 0x9e42f0406f8366 0xa64118806f1062 0x1be10184070f52) (w 0x230c20583891309 0x1be0c3806f0812 0xa54135827d0ba1 0x9f45b2806f0462)) (q (w 0xa6409b88ff038a 0x1bc118829504be 0x1d9c2a68af4826b 0x105c59b85170a3a) (w 0x4dc47f81350e6a 0x8c414a829904d6 0x2c1a09ac18700de 0x9ac521829702e2)))) (q (q (q (w 0x11a415441d19326 0x1bc0c3878d0992 0x344318b488407 0x80a15bc0070016) (w 0x1bc4c981351072 0x20a4461413585ba 0x233440386310407 0x1bc4c981351542)) (q (w 0x76c07b406f830e 0x61e53489ee826b 0x9564118255131d 0x16cc385853f1555) (w 0x18d441883eb097a 0x99413388df121e 0x20ea161c3f504be 0xb7654b826504ce))) (q (q (w 0x101e20a82c306d5 0x6ec10f822d1251 0x1bc45745438372 0x1d1c41845b38f1a) (w 0x29ec53988df0f7a 0xa5420a821f045a 0x101c0dc81bb0356 0x101e03785b30376)) (q (w 0x1e342038419115d 0x1054161440780de 0x8c44f98a770832 0x1ea414b829904ce) (w 0x291a161c06f080e 0xb0c0378a970a86 0x1a041bb867c880f 0xdde57781d500d6)))))) (q (q (q (q (q (w 0x7542a1c255163d 0x9e42f2837715de 0xa5c3d482c30c42 0x10642038299043e) (w 0x75603782c3152e 0x233420782dd079d 0xb762078a968587 0x1bc0ea82c30fba)) (q (w 0xa543bd829683ab 0xf3e27c829886ef 0x24aa1bbc3770b0e 0x16ac0cac87f032a) (w 0xdde0ee837709d6 0x22c2203c06b0be1 0x1c3424c44f9882a 0x287a2c3c3b707d6))) (q (q (w 0x17440dd840713aa 0x13742c3821f0532 0x19e433d86810cfe 0x2a5c0358677082a) (w 0x106403781d506ee 0x1bc0ea8377152e 0x161e47182b6880f 0x61c46f45b394e6)) (q (w 0x6ac0dd81b904ea 0x16ca0c3c299052a 0x8c4116821f0e6a 0x2a5c0c3821f164e) (w 0x1cd4389858900de 0x6ec0dc83ec8b67 0x161a1f6c299052a 0x87c116823114f6)))) (q (q (q (w 0x1ef22c3c73507da 0x87c14c829504ea 0x16ce2d985cd1046 0x6ec0dc82751061) (w 0x1ec22e6c299052a 0x8c415b862184f2 0xade2e6821f045a 0xa540dc85bb0509)) (q (w 0x1bc1bb8a970532 0x2c9c2ee45bb83aa 0x13e420387350bca 0x7540378377152e) (w 0x16ee2f085bb043e 0x1cd420384f90b65 0x2a5c20a85bb0b0e 0xadc03781d506ee))) (q (q (w 0x2a5c20a87350b76 0x10640ea806f06ee 0x7540378377152e 0x103c42a88f4856f) (w 0x10241c481dd0b56 0xadc03782dd06ef 0x75615b840b03aa 0x7143838917042d)) (q (w 0x258430142b78b12 0xa5412f81ab13ba 0x61438985ad0b12 0x2c745b385e507ea) (w 0x4a42a142dd83aa 0x150a203c21f163a 0xfd458e8407030a 0x1794203c21f03aa))))) (q (q (q (q (w 0x2244fc42dd85ba 0x2c440b882a90452 0x8c4482818506a2 0x9a414a821f045a) (w 0x612114c1d505ba 0x16b438982dd8252 0x237c48783eb097a 0x99c11888310c6a)) (q (w 0x1ea414b829904be 0x8a41fa8b1d03aa 0x1bec25186fe8453 0x7545b38a788b0f) (w 0xb0406589548b67 0xa942df80e70583 0xedc5b745bb8142 0x1c1e30186070bfe))) (q (q (w 0x61458e87130b12 0x8a4209828f0b76 0x22022ddc5b303aa 0x5c40bd83e705a6) (w 0xe2c2dd83bb166a 0x8c411681d50452 0xa9416045bb8b66 0x75405080e701c6)) (q (w 0xa5c1338b148583 0x8c42dd82c1030a 0x8a420985b3045a 0xbc16081848b67) (w 0x8a611484130b66 0x7741c4819910fd 0x16ee0d986e48b67 0x16cc58c89c9079d)))) (q (q (q (w 0xb02114c22903ba 0x75405080e700c2 0xf3e0c282c18452 0x27bc46f8a691061) (w 0x17fa386c1bb0356 0x1d1e0858603146a 0x162438681d3042e 0x257c3b988950e26)) (q (w 0x181c1fa8b1d0532 0xf3c16082290c12 0x1c360dc870c8ef7 0x243c24a83b71555) (w 0x8a43dd8b1d1062 0xfd41e787130b3e 0x8c4116821f163a 0xb0616086070ef6))) (q (q (w 0xb042d581dd0329 0x65611484150712 0x8a652b813703d1 0xa5411481051655) (w 0x282c38642c18532 0x6044ff87bd1062 0x6921e7c1b90376 0xedc1f58813056e)) (q (w 0x19e433b845906fe 0x1ac340867d0cf6 0xa543a382e2834b 0x6943b9889516ce) (w 0x6ac58e88b1079e 0x6960ea81950582 0x19fc378806b0b35 0x6ac0d286ff0dee))))))))) (q (q (q (q (q (q (q (q (w 0x69614c8195163a 0xf3c5a987fd0a85 0x2c740ca88b103aa 0x694118822d043e) (w 0xadc53d802c856f 0x1ff2016c1a5032a 0x101c0d242b78252 0x29dc47185e48583)) (q (w 0x8b4118802d0582 0x2d9c3fe402d834a 0x6941e78298834b 0x6120d2c1d5032a) (w 0xb40d281d70516 0xedc17d41a583aa 0x69445887130b12 0x98c4b241a5832a))) (q (q (w 0x17fa145c14d14fa 0x27bc0eb82190142 0x10cc0d5828b005e 0x16b414c806b0c4a) (w 0x1414389858f0b02 0x19dc371806b147e 0x22c40ea81a50dd6 0x1d120d2c02d032a)) (q (w 0x5344b2428b891e 0x27bc17dca970583 0x177414a825f04ea 0x19dc14584270b26) (w 0xa2e0d583eb08f6 0xa540c3825f05f5 0x16dc2da858f0bba 0x1b8c33b81ab0516)))) (q (q (q (w 0x11ec375829908f6 0x61e0ca88b1034a 0x75c10c80a10c05 0x696372847b079e) (w 0x69454b85c10581 0x1ac28286ed0356 0x22c4372847b0cf6 0x6540ea81870532)) (q (w 0x28843714187805a 0x7541e782b7164e 0x8b410f81951162 0x92a0d2c1870356) (w 0x284c36580ad00e6 0x1a7431284570972 0xc42b684f10936 0x1c2c1e583d90212))) (q (q (w 0x16242c68561102a 0x5428581b1077e 0x1e9c27e873d031a 0x1b5c34e86250866) (w 0x98c1f58555029a 0x16142c98a7c802b 0x18942198263002a 0x2a6c1ae83d8802b)) (q (w 0x164c2c484fd102a 0x123c50984270d96 0x5426084bd08ae 0x5341f5847b09ba) (w 0x46c288856e802b 0x163c1e581b10212 0x16b42da87a7102a 0x2a5c0a680150b6e))))) (q (q (q (q (w 0x19dc37189ef07d6 0x69426e847b0dd6 0xe240ea81ff0356 0xb421981951162) (w 0x560c3822d043e 0x27fc00a8a23052d 0x6540c38231045a 0x87c0ca88b1168e)) (q (w 0x9e4555402d830e 0xb4018c5dd052e 0x540c38231045a 0xb423d8030805b) (w 0x61c118822d002a 0x12c50d8602802b 0x6ac0dc8a970e7a 0x1e9c2f08279052e))) (q (q (w 0x20c423d806b0a0a 0x5437686e50cf6 0x7540c3822d0462 0xbea00ac1951162) (w 0xa641f6825f0356 0x19fc0358505052a 0x2b141ce89c0805b 0x6e42138a970eae)) (q (w 0x29dc13c82970356 0x1794016822d0462 0x22c451f858f0b02 0x1bc41f5867f00d6) (w 0x2b12016c6ff0dee 0x29ec2138a970732 0x2b12018c3eb0356 0xb042c2859306be)))) (q (q (q (w 0xfb412f81ab152e 0xfac33f82950532 0x181a039c6ff0dee 0xc2056c04b1436) (w 0x145c38788650b12 0x29ec54b80ad0e7a 0x29dc13c82970356 0x1794039822d0462)) (q (w 0x1ba433f86f1005a 0x22c400a86ff0dee 0xa1200ac19503aa 0xb614a88a30fbe) (w 0xc600a8195082a 0x1744035821f0a85 0x2c740ca803115de 0x46e23d8b2680e7))) (q (q (w 0xc8c0c3c90b1101 0x19dc08d861d034b 0x46c2ee41b1843e 0xadc10f81b10952) (w 0x1cc20a81d50062 0x179c2f08195002a 0x1ce08283488063 0x98e13c81b90525)) (q (w 0xa6413a84150451 0x65400a8031052a 0x188415b811a8517 0xb0610f867713fe) (w 0x2c74160806b04a9 0x7540ca803115de 0xa2c118822d043e 0x8a613a822884ab)))))) (q (q (q (q (q (w 0x65414a82990b9a 0x18844e586028517 0xa2c11682311062 0x65401881d504aa) (w 0xedc2128a3e84ab 0x17fc14c81ab08f6 0x2d9c3018b670be2 0x46e254811a8517)) (q (w 0x29b404489f91101 0x5e457085ff0583 0x46c5558279052e 0x8c4116821f0362) (w 0x46e0ea8415056e 0x5e457082c10e0d 0x9e438982970b12 0x19ec418847b0952))) (q (q (w 0x8c415b811b0dca 0x754018828b045a 0x5412a8415152e 0x2d9c3044015832a) (w 0x2b8416086088237 0x271413c829702f2 0x5408d822d0462 0x560ea803104aa)) (q (w 0x8a414c40318bca 0x181a08dc3ed052a 0x8c453b86211396 0x754018811b045a) (w 0x181a0cac015032a 0xb0430341b196ce 0x9e414b817915c2 0x6c41168231138a)))) (q (q (q (w 0x75400a81950062 0x18044cf859a802b 0x65616e802e8063 0x189a0d8c1b30e59) (w 0x2b1c5a142298462 0x28c04d887f1236 0x2a4442a81991666 0x66620881dd0832)) (q (w 0x2b4a12ac32306d1 0xa2e4f28601133e 0x4fc538834d0765 0xa640bb83f10242) (w 0x54208838d052a 0xade00a8b7303aa 0x32c4ab8955142d 0x28415280e301ce))) (q (q (w 0x181423c80308583 0xb74018c6030c12 0x105c16082b7032a 0xade0ea80150822) (w 0x25ba17dc92d169d 0xadc17d43498232 0xade2e381d5002a 0xec0028a1911b1)) (q (w 0xebc3a18450869b 0xc9c44e81df069e 0x39c01d834d1012 0xb42e380a101c6) (w 0x540ea82b70332 0xc2016c0150832 0x6541608031830a 0x105c1348411052a))))) (q (q (q (q (w 0xb400a81d50332 0x38c05a8808832b 0xc449680a114da 0x65454b81d5005a) (w 0xc600a8411002a 0xade52c885b1401 0x10dc4ff8b2911bd 0xa6413a8b170356)) (q (w 0x2cfc10e434d852a 0x49c15e835d8282 0x2d4073880911b2 0x2845b38a6d01c6) (w 0x104420b828a86bf 0x75400a8a9706be 0x106401681950062 0xb04303402d802a))) (q (q (w 0xbec3034031882e 0xb40ea80150062 0x19fc05681b08063 0xc420881990de2) (w 0x1bfc00a81d50c9e 0x5420c802d0dee 0x8b416e8b10802b 0x18c2016cb67043e)) (q (w 0xc614a88f504ca 0x2b610f822d1621 0x1f7401682890062 0xb600a81d5119a) (w 0x171a018c22d1329 0x6560ea802d1396 0x233432080ad0699 0xa2420480150fea)))) (q (q (q (w 0x7540168a971396 0x29da016c015032a 0x23343ee836b10b6 0x1fd457f811a815b) (w 0xb446680ad0bca 0xb600a840b002a 0x39c4068b3b1681 0x171c0508b6701c6)) (q (w 0xb400a8377119a 0x6ac1a440ad83aa 0x28407182b50156 0x46e0358505029a) (w 0x237c555847b056e 0x1fd401889ff14ee 0x2a5c45888cd015a 0x754016840906ee))) (q (q (w 0xb600a840b002a 0xb2039c23100e5 0xfea00ac015081e 0xa5c0d482950462) (w 0x100a016c01504d6 0xf9412c80410826 0x9ac01681dd1486 0x264c583402d802a)) (q (w 0x74413584bb0802 0x54135802d0976 0xa5c0d4818a805b 0x54016841504d6) (w 0x55447f8b06815b 0x290c1c487710346 0x103c056841503ba 0xb600a826b005a))))))) (q (q (q (q (q (q (w 0x2b64f285a10c01 0x1bc00a8b67155d 0x132a0cac02d152e 0x654118829708e6) (w 0x6541188839002a 0x1d8a0cac0151326 0x2bb42f8419984ee 0x6a6257867a8347)) (q (w 0x34593821f0b45 0x105443180070016 0x264c46589ff00d6 0x20c453b8aab0f66) (w 0x1cd44c987b31196 0x7560ca802d002a 0x2c9c10f8b671401 0x29dc23d806b1326))) (q (q (w 0x232c555886313fe 0x105401689930f66 0x75600a819503aa 0x1cc4c987b31061) (w 0x1ecc465883080e7 0xe240ea80730482 0xb400a8195082a 0x11ec08d8a0080e7)) (q (w 0x2aac46f89ff14ee 0x23344c98aa110c6 0x5454b806f0812 0x1cc2078073005a) (w 0x1ce029873c805b 0xa540c5823103a1 0x46e4c9826b052e 0xb454b82fb00dd)))) (q (q (q (w 0x65613e84708317 0x46c4c9818b0b8e 0x62e00a802d0822 0x131c19383b11139) (w 0x2a5c03785c70142 0x62c01684110236 0x10c4265406f802a 0x1bc0c5c27d052e)) (q (w 0x106400a802d0822 0x56016840b005a 0x1452016c12916cd 0x15ea037c1dd0e3e) (w 0x1af20e8c21d010a 0x1a220eac25b04e2 0x56435e42418962 0x2dc2df415983aa))) (q (q (w 0xa260618a2c83ab 0x168c07e81010479 0x1a342558690856b 0x19b425a8688856f) (w 0x1a240cd86848583 0x12d4367419b8d1a 0x77c32142dd8cf6 0x30c06385a885f7)) (q (w 0x5be188816e864f 0xd260ef873f08a9 0x26fa1a6c4090d19 0x7cc4c4435f8e7e) (w 0xe66506868486ef 0xe764fe84a916d5 0xebe040808308a9 0x1e0a1d8c4a90d71))))) (q (q (q (q (w 0x145a843cf9052 0xfb64ec878687cb 0x211a1fdc3550c96 0x1de43b080030a46) (w 0x35607380d48803 0x134456283eb0af9 0x101e55485fa8807 0x27407180b905fd)) (q (w 0x1e0a17fc09d108e 0x100c3044425930a 0x105c1c484248807 0x109617f87870826) (w 0xc40ca899f0805 0x18141db837f0b8e 0x181c2f886030bfe 0x1e1c209860107f6))) (q (q (w 0xa42f6840d05fe 0x105c21282ff0f0e 0x1e1c20d82ff0f0e 0x1694249419585fe) (w 0x182441683eb0306 0x1344302880b0236 0xedc2f6860109b6 0x181c3c384170bfe)) (q (w 0x2db42d941838c06 0x1e1c20b841b07f6 0x106c0c1819505fe 0x1e1c0ca840d07f6) (w 0x1e1c209802905fe 0xc8c452418385fe 0x1e0a17fc183032b 0x100e0c180a3136e)))) (q (q (q (w 0xfec212c7211101 0x17b2213c2ff0306 0x109c2018a670516 0xbfc0c180a3000a) (w 0x26a444387b48807 0xdba218c4db09a2 0x100c44082d114fe 0x20b44f044038306)) (q (w 0x167c2ca86050c02 0x71410f843110ea 0x10740918a290436 0x17fc1fd86070146) (w 0xbfc0c184270806 0x15ec065852087f7 0x28c002812300ba 0x100c05183e48807))) (q (q (w 0x25e407443e58306 0x28c1fd83e50196 0x60a17fc2ff0306 0x86a17fc2ff124e) (w 0xe341d9840b0282 0x49c18d82bd0646 0x5060c180a305fe 0x2c84044827913f1)) (q (w 0x47c01482a70062 0x220445680d10af6 0x28c0a081a5000a 0xff444640d18306) (w 0x8c41298b2105ff 0xf9610d821d045a 0x864012825305fd 0x56c17f40258146)))))) (q (q (q (q (q (w 0x941168b2082b7 0x56c45683e5023e 0x60c05181a505a6 0x34444080290282) (w 0x27640a084150306 0x1004012c1410822 0x94203878b0053 0xa4051884681a3)) (q (w 0x145406a85208283 0x50420e812300ba 0x34401480a3004a 0x5060028b5a81ab) (w 0x28c01280d501ce 0x101a068c0d10052 0x9420980d593b2 0x103406a40d181a2))) (q (q (w 0x2442068c0d1004a 0xc20b840706ba 0xcbc15e81270146 0xc6c002802506a2) (w 0x344205802901a2 0x941a480a4804b 0xa64ec83890836 0x3dc3fb83210f05)) (q (w 0x106c01283490a4e 0x104c1f680290712 0x1fdc07b402987da 0xc8c22a82fb004a) (w 0x10e021836881a3 0x26ac05085391566 0xc8c01282fb01a2 0x3440c3838881a3)))) (q (q (q (w 0x276a014c0290646 0xa406a80290f16 0x29403d85708053 0xdb2068c0250ec2) (w 0x94293873f0102 0x3563c3841b0ec2 0x3520adc1db11dd 0x346012853901a2)) (q (w 0x26fa06ac0cf06dd 0x24012841b014a 0x3443c382d901aa 0x26fa052c0290ec2) (w 0x9429c40d18836 0x94e1a583688307 0x262c168c2d11101 0x60c04d83251356))) (q (q (w 0x101a0c1c0a5004a 0x60c17dc0a50f16 0xdbc06780d08307 0x9416c80d184a6) (w 0x192429e42538012 0xce217fc34b1102 0x217c202810702fe 0xbfa18dc2cb063a)) (q (w 0x2940c1825313ce 0xfcc18d42ff8052 0x9417f89ab063a 0x294014818304a6) (w 0x294014825313ce 0x9406842538306 0xb6400480a50052 0xb541b440d18306))))) (q (q (q (q (w 0x29416cc34b1102 0x20bc29f42ff8306 0xd5430384590876 0xbfc4d5830d0637) (w 0x182430180a5004a 0x1804014860504a6 0xd7a068c0d10bfe 0x154c1b4841505b2)) (q (w 0x34401482db004a 0x276417d80a50306 0x2961f6840d0053 0x292068c2d501a9) (w 0xa601483091102 0xc9442b40a5882e 0x94e06885390307 0x297c0ee80c70f91))) (q (q (w 0xc24440878685ab 0xb6c1b442d9860e 0x94c14542db8596 0x106420885ed1102) (w 0x101c3c382d90052 0xd542124025804a 0x963c380250053 0x92129c0290c11)) (q (w 0x2942038787032a 0x1822012c5ef13b2 0xda429e830d06ce 0x181c39282eb044e) (w 0x13441aa83511102 0x18143c384d709b6 0x15cc16540a5804a 0x22c10f8a8c832b)))) (q (q (q (w 0x17b457585a48517 0x11641138419092e 0xd5418d86070bfe 0x943c384db09a2) (w 0x18043028603061a 0x1e1c0ca831d1186 0x267216cc78704a6 0x169c2f687a713ca)) (q (w 0x17c424b814502be 0x11641138603111a 0x181c46182eb039a 0xd4444080a50e4a) (w 0x136c26f84d106aa 0xb6401286050f0e 0xda2012c78704a6 0x22ac01240a585f2))) (q (q (w 0x101c3c58760804b 0x652012c02504a7 0x94191836905a2 0x1e0c19080a4832b) (w 0x2960ca8787004a 0x1e0a0cac0910bf1 0xb66183830506f2 0x9605281a50049)) (q (w 0x29401284130f0d 0x14c0d8402584a6 0x6c606585be814b 0x253a129c0b300e9) (w 0x9720d2c351034a 0x276401242b98572 0x13fc05380e6804b 0xbee064800e85f3)))))))) (q (q (q (q (q (q (w 0xbfe14c8821052d 0x2232182c09f108d 0x179218dc92f02e6 0x220c32a432589c6) (w 0x139c27186f8865f 0x1ae41b186d48673 0x2ce436643498de6 0x138c27286f686bb)) (q (w 0xd8e13a887086bf 0x1d72095c12b0981 0x4ac449436780a6 0x122428d81928257) (w 0x1a2a1f2c025022a 0x122432c43ed8822 0x1f42f543f38d5e 0xff60b9816287f7))) (q (q (w 0x1bfa200c4e50d1d 0x6ec10743398672 0x101e1f583168807 0x22fa212c1ef0529) (w 0x1fc434744278592 0x1adc27386b28863 0x1bc427386ec8877 0x181c273860288a3)) (q (w 0x178427385e488e3 0x124e3f68694891f 0xd9a19cc35f0671 0x94444868d0592) (w 0xd9e3a0874886bf 0x1a520eac26903a9 0x45433244018802 0x14c28f44958dca)))) (q (q (q (w 0x180224dc68f1112 0x4f410244b99476 0x12f644c8a4c8977 0x1064a180411485) (w 0x130623f84850df5 0x130433384790cd1 0xd060128340898f 0xd1a1a2c0250689)) (q (w 0x941a14347804a 0xd9601283648687 0xbd2179c02505e5 0x9417842f5804a) (w 0xbde01282f685e3 0x14ea268c0251171 0x942dc44d7804a 0x137e012871289b7))) (q (q (w 0x1412278c0250e2d 0x943b94505804a 0x144601288ce8a17 0x138228dc0250e5d) (w 0x9446b44e1804a 0x8ae012822a8a43 0x22a2017c025005d 0x9438e4523804a)) (q (w 0x14ee01289b08a73 0x1d7229ec02512ed 0x9454b453f804a 0x154e01288248a87) (w 0x166a1b0c02506c1 0x944364561804a 0x15ce01289c08ae3 0x127a2bdc0250b21))))) (q (q (q (q (w 0x944b7449f804a 0x1616012878e8afb 0xe822c6c025164d 0x9416143a1804a) (w 0x164601288228587 0x66a00ac0250029 0x94596419b804a 0x16562b2851a804b)) (q (w 0x2a743fa8363086d 0x16863d183448b37 0xd120cac1950bdd 0x133c04881150f56) (w 0x38c2e345a589a6 0x169602985a48b4f 0x16922d5c4330ff5 0x2afc36045a58562))) (q (q (w 0x139431a45b38592 0x8e411b85b59062 0x1bbc0d987e88b6f 0x104420b86f50c9a) (w 0x15aa2dcc40b0832 0x1434073809f0132 0xb240a6853e8b7f 0x13041aa8abc8b83)) (q (w 0x17361aa880e8983 0x9ac14845eb8816 0x18961198b730bdb 0x189e1e282bf0765) (w 0x294414c85690c49 0x199c2f586910466 0x1a422b4c5cd0982 0x199c2678569002a)))) (q (q (q (w 0x100c21b44c18982 0x9322b4c62106c6 0x94c2b545cd8836 0xd4402c805d05da) (w 0x15a42e685bf1102 0x15aa129c41f0c0a 0x2cc05a80b90282 0x22041a882ed00ea)) (q (w 0x1b9a2b4c6050b7e 0x141401287a70b72 0x266c33e80b90da2 0x139c19e88dd0fc2) (w 0x130437d878d06b2 0x94c32681b30c0a 0x2234377456b8ad2 0x97c13c838102c6))) (q (q (w 0x2dc044867d13f2 0x2a8c03a80ab0166 0x192c17382eb05da 0x18141b188c106ae) (w 0x94e129864d0366 0xcf403587e10cf9 0x15a412983590ad6 0x2bdc10542538c0a)) (q (w 0x136c282857d0a5a 0xba1c0c09100d6 0x87c1c08569881e 0x233427182990cce) (w 0x10dc37e83bb0382 0x9f405580b900d6 0x266c33e825f04ea 0xcf446e87e10072)))))) (q (q (q (q (q (w 0x249c46186c50f1a 0x1fd426086a30dba 0x94c37a859b0df6 0x25f2129c5e30c0a) (w 0xbac4464381818e 0x94e1298690886f 0x132a2b5c14d0a41 0xc7415483f90636)) (q (w 0x174a18dc36906de 0x1d6c17b804b131a 0x19b426e83470ab6 0xac416485f300d6) (w 0x19b44f585d2863b 0xc7404585f300d6 0x166e065836e863b 0x104434287af0d15))) (q (q (w 0x284343808b0826 0x149a2dcc4150c76 0x257434445278c5e 0x76c03d825c8b7f) (w 0xc76188831c8b9b 0x4b22f1c0bf0ba5 0x17cc035866d012e 0x1ac096866c8bd7)) (q (w 0xc7406a86888c4b 0x1a342f5809d0eda 0x1ac33686250b72 0x174a18ec6910be6) (w 0x1a3c4448a030e9a 0xc74344868b0816 0xfc3e689df0c76 0x17ac3b6804b00b2)))) (q (q (q (w 0x188c12d85b90d1a 0x18942f9809d0faa 0xbca18ec06b0cda 0x151417945b98b5e) (w 0x1f5418e80e48c5f 0x1ac3368625013a 0x1f543b6884f0be6 0x19b42f58625013a)) (q (w 0xc7639885f300d6 0x19b418e80b70ba5 0xd9218ec5f300d6 0x1eb439b45eb90de) (w 0x484313462586f6 0x1a1c016812c8c4f 0x1ac33685f3063a 0xc7627d8344805b))) (q (q (w 0x132227dc31106c9 0x18fc249464183ea 0x64401744018802 0x190e50789368927) (w 0x1e12324c1cd0cf5 0x1034218835705de 0x1002327c6850c9b 0x24432a442d885a)) (q (w 0xd5c48382a88ccf 0x100421684310cfb 0xbcc025887c8d47 0x1d6c2b183650156) (w 0x13341a1855b0aae 0x1a8c3488311099e 0x10c41aa86870592 0x12c56c4557885a))))) (q (q (q (q (w 0x17cc2c5881f0726 0x1a8c34885570116 0x10b421883550d0e 0x2c41b243938592) (w 0xbcc28085470ac6 0x16bc0a6814f0002 0x133430b868306be 0xbc16483cd0c9a)) (q (w 0x23418884d30726 0x10c41aa8687011e 0x19342dc4001885a 0x1d6c2698393005e) (w 0x133c00083430ab6 0x10c41aa86870622 0x1a42000c2c9085a 0xd5c1548001120e))) (q (q (w 0x6200842d0862 0xd54000893b0d11 0xe22000c42d0862 0x241c000408f8756) (w 0x10b421883570552 0x18941f640018802 0x134c20a802f0b5e 0x1a2434886870c9a)) (q (w 0x10041fc8903124a 0x10c41ab82a906aa 0x10b432780010d1a 0x2c606381588003) (w 0x2b0c33b857b0ca5 0x10f42cc850a829f 0xd7e57886ea82b3 0x1ae21b2c58f09c1)))) (q (q (q (w 0x1e8c1a3439389ca 0x46e528811a868f 0x86a200c5b305e5 0x25e44c6442d9282) (w 0x139c0f64431816e 0x7b636380150f82 0xa5c14a8a510462 0x17e421880130062)) (q (w 0x84a280c5d70d0e 0x39c2808adf0462 0x17e42188013139a 0x84e00186870bae) (w 0x16c280ca4b00e9 0x1d44286803b006e 0x233410985d714da 0x7b22abcae70bf2))) (q (w 0xa545288231045a 0x96a0f6c557052e 0x21142eb85f9016e 0x4f40f68013046e) (w 0x116c297052a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1572993),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,117660227911766),(10,136352395354240),(11,11585037196439035723823),(18,38690127778219802952712240),(19,13826056343),(20,16980525271),(22,1572927),(23,11677450286),(24,106115154485405),(28,918837689620603028),(32,1094478076094898315),(33,120410617372811),(35,846771848238809227),(39,777500098112319328614452002875),(52,139104932561081),(53,516155),(54,616566985831122729758635704488),(55,73450729886136376067539078),(57,11142315349115366932527),(58,954850542714306700),(59,139104932962539),(67,869294244556415123),(71,15705383139),(82,4612194984014454939695),(86,747786513489713465412932730927),(87,9187573050425635963059),(88,9334894775043940933771),(93,7896048723000072126550),(94,133605360902291),(104,120410282090635),(106,120410080764043),(111,1089998668676251814),(121,9187347844052834156712),(122,94018043199622),(123,98416089710726),(124,124804368777350),(125,14905419600110310195234),(126,92918531571846),(127,95117554827398),(128,99515601338502),(132,194621209362531),(140,12953452605),(141,76473413581729104179716279),(146,75264635363083714307678375),(148,118209916428351),(149,114861530536291476970496092),(150,12550848575),(151,139104933011691),(154,842273747645841542),(157,75264487559447543635419311),(160,1089990971020664967),(167,50183103494236468530076297548616032270),(168,109412288162616966606446603),(169,2150183021712667094620374800023562),(171,819742553758810166),(172,316949526648509678744729272370),(173,626468388938756412872705859722),(177,837765199746654367),(178,1053937981860438154),(179,139104060121269),(182,9150666030585996558510),(183,7504793646388258601357863297933362),(193,120410953179283),(194,1294399),(195,129207314866386),(197,139103925969053),(202,117659959279639),(203,87421711728787),(204,1139516820879220912),(205,856725237389638869258821320730),(209,133053390504059),(210,1139547060938957015),(211,109412288162616967747461162),(212,1080966173405634672),(216,120409141239967),(228,1085487920814080204),(231,7084373970457250087050),(232,8929174493463661822102),(234,106115422740637),(241,837769598330101906),(242,1089973376620331187),(243,1089971177462849682),(244,599232499111769452597506064552),(246,117660697682006),(253,2535581007851665260734022372622370),(256,1855553422804975664),(257,133606837862578),(258,76473745663680668939780273),(263,136902151110825),(265,14362402902),(272,76473745650164369345388712),(274,950361788171845811),(276,8929264569304701395113),(277,15790989454375851352126),(278,1121513967912976470),(288,119859653337195),(290,11585104750433446281258),(291,11585104750433446281242),(292,11585104750433446215706),(293,11585104749883086422042),(294,136355549724878),(297,1982578),(298,133605361377482),(304,927837190884548746),(305,869295894897729693),(319,139104596959389),(323,76169411027718040785748122),(324,842260551895695494),(325,11437814574651831443511),(328,76171513983568989845381297),(338,118210050646163),(342,297137346941367964621597106216),(346,9150449852303505703046),(347,133056612008059),(348,66196621566123641020866714),(349,968389382498336903),(352,119859653853307),(353,1085473625350701102),(355,16617195862012337906097615151594356742),(357,1053962723422486732),(360,120410953343179),(362,73450176483814163774267526),(363,1058466323049865370),(364,139104530284751),(365,986403780941152395),(366,1080983769819603056),(367,599233709255209296722970951818),(369,103916131229862),(370,101167351980167),(376,183623744045126),(377,183623744045070),(378,183623744012302),(379,1504245711217672206),(380,963870386486886534),(381,70730240837517654205972586),(382,102815746965555),(383,76171477090079192823234716),(384,15200986377993126289512),(385,1053968769527734371),(386,118211392823431),(393,14631461015),(395,109411771653779054783848495),(396,12470512451469814947858),(397,76473487373227142667755722),(398,1400684361137307670),(399,108203214805083494590242854),(402,136349911883901),(403,9150427321111833264248),(407,136352328237113),(412,138555110064257),(416,1540295949585891398),(417,1540295949585891350),(418,1540295949585793046),(419,15827837887833084313622),(420,856730678146176996341057290266),(422,16174809194),(425,16711868620),(430,940906974040123966614305194044),(431,1135033564565299302),(432,40378910957826702979554892195742318618),(433,136902151151773),(434,1661898639432138814),(435,73450877460084016599351430),(437,9150454359204419666040),(440,76171514204247570341306537),(443,16980025523),(444,9335147007963584700620),(445,1504258906229694478),(448,1058448728715944075),(449,194621209395299),(450,136355885244595),(452,15705358563),(453,16242229475),(454,16242262243),(456,1693423836756623461),(457,1135020364452995150),(460,1035945575865385031),(462,76170813065839330475040839),(464,2596450520792991237847125812699150),(467,75264524470952838343073969),(471,133605830647955),(472,1135020364050055227),(476,138554170359931),(477,138554707230843),(480,13282196222757367775272),(481,8486484108109022879815),(484,8634098644228005576842),(485,13355929156955920621615),(487,133605831073970),(494,15906685155),(497,837771247731761298),(498,316949526094864129164793167886),(502,15772156006),(504,1080970025790455976),(505,1035941176207663182),(506,138554707361915),(509,102266997989527),(510,851282595832750239),(511,16980582641),(512,100953940049993600305061902),(513,136902151102633),(515,896306371543924372040243961903),(530,106115490029747),(531,109412398870107956041179215),(534,7896134314484682907814),(536,102815008792711),(539,1090000316198895786),(541,1117024662808698958),(543,108202661326189092844003375),(552,1117024664687747178),(562,12953550905),(563,1121529913046163637),(566,1139516821147631786),(568,136355549266049),(569,1080994214576505000),(570,138554908754100),(583,136355549249665),(584,9187573052623585460403),(585,11142617080943813640206),(586,8855473083357954695207),(589,594269252019158934817727701030),(591,31133049944360137064308750),(604,1053962170175971403),(605,76473745663680668939722921),(606,74962366798520776748540039),(608,16241320050),(611,136355683680375),(616,563016481592819768),(619,316949526648266451926372466710),(621,38690127778205506550030386),(623,1860057023036440638),(624,1909596618937516094),(628,14351864145614343323654),(629,1859759),(630,2068969203979630533421375311396870),(631,14315123789751604543522),(632,38690127778222552604196920),(633,15089733908562725388294),(634,62266321312731439733334087),(635,87421577486478),(636,138550948782203),(637,104576584920183399508426778),(638,3547451),(639,10671513742),(640,8855364984325534859404),(641,8892199938323725557814),(642,1945625415956480062),(643,3187043),(644,96217939001483),(645,1891582220428034110),(646,87421711663243),(647,139104060186811),(648,1873567821918552126),(649,1121502422705299632),(650,1094477526070509718),(653,1927611017446998078),(655,316946806048663480548278452238),(656,38690127764679313699717146),(657,4612217505313006092350),(659,8486326530506415587471),(660,126456051982423),(662,3547447),(663,98967590625448),(664,76473745663672971553325268),(667,108203214751035348977377327),(668,38689869460746876463071270),(669,15237587128865493016638),(670,100953939941889617061920782),(671,23879015334761403544584206),(672,120409073901718),(673,12483674158),(674,3023183),(677,18777373889419200718953646369133625378),(678,3514703),(680,3318099),(681,38690127764679864059576346),(682,14020088512500382261301),(684,73450877460088965743984778),(686,869296994879168658),(688,4612217505313005748272),(689,3416411),(690,3514715),(691,1035908187906162790),(692,16173744174),(693,316949526648469115558536011802),(696,38689980141187678482087983),(697,316949526648266447527789019174),(698,133056612221051),(701,38690127697123120131727374),(702,38690127764679864059510810),(703,2973999),(704,3481963),(706,4722884429816101527578),(707,1135043461780562040),(710,316949526759199149287065239608),(712,38690127778222551798890552),(714,1562819447629987902),(715,3416435),(716,3449203),(717,120410080764063),(718,1080944184179867760),(720,1932109117167026198),(721,828762946549137542),(722,38991658103707577033818159),(723,10470244502),(724,1116972981198831736),(725,16711901299),(727,113262582947855),(728,124524082349806706056069180),(730,9298239976027773534337),(731,76171514195240371220742273),(733,1080990361251618863),(734,12322906983029065572431),(735,12618554836696934572054),(736,264946674384332430903957905422),(737,12952477745),(738,139101174210609),(741,98967590600860),(742,842273747041968275),(753,105565666893963),(757,104577950136887883671945290),(758,9187347847351838892209),(773,14942785992609566883906),(774,1139531116543705242),(776,819735405792378934),(778,837749804301860922),(780,12953518129),(781,927821796849270862),(782,138553096355963),(783,14698143891),(784,106114617548957),(785,1094477526070542490),(786,4243215057748434214926),(787,616563963369094326633557729414),(789,9003105606939157643476),(791,202865197531150),(792,98968060395688),(793,136351656935543),(794,1135006073687965820),(799,2040049),(800,139104596992181),(801,8929070911222122463402),(802,1139544311555875029),(803,139104597418157),(804,8855274888140710928435),(805,2040015),(808,128657558978764),(813,126458199982199),(819,105565330792471),(830,16980582643),(863,136355549864150),(872,133055538217083),(896,105564794134577),(897,120408268595339),(898,963870386486984850),(900,2548015),(904,1053937981860438171),(906,38690090808156165465628710),(908,102266258841655),(909,3481959),(913,927837191421476998),(914,1736907),(915,7121294495048122302522),(916,1135039059975954544),(917,91277699689437103546294314),(921,128657491705979),(922,136354878636151),(924,136353804632183),(925,136354878374007),(926,11142315338119512449038),(928,1094477525801844870),(932,8633918497494601515146),(933,1794202),(934,103914385932346),(935,113811198828698),(937,981886983818403975),(938,1053958323832209555),(939,9150639005139001606187),(940,103914453311612),(941,3481935),(943,3449143),(946,119859250970747),(947,3416379),(948,981864992377716826),(949,1134987379708313724),(950,105562915291270),(951,9298028310144627409052),(952,1139544311555596466),(954,1121483178768482438),(955,16980123821),(958,3481903),(959,7464236255727811446923160220729378),(960,12885540910),(961,1736911),(962,14228652110),(965,1761487),(966,16644751565),(968,108202698242195238399959087),(969,14698578130),(970,3449175),(971,3383639),(973,1728719),(974,2028466291749552967052931537059858),(975,117660630564983),(976,117659959279735),(977,3514711),(978,8523220015904585826442),(979,3547439),(980,12953493680),(982,2810191),(985,139101174358189),(986,7505115550093248009750285254524978),(987,113810125070475),(988,113812004135051),(991,65893320073950822432620682),(994,9298276039463033012434),(995,1139516821147631770),(997,986391133402873998),(998,864778549428609102),(999,1116998823077920948),(1000,842269348257251467),(1001,106115422945461),(1002,864793943463911558),(1003,2040021),(1004,136352328237175),(1005,133055269830775),(1006,132504104689837),(1009,1139547611231699122),(1010,136902151168176),(1011,3383631),(1013,138549069357177),(1015,138546787516494),(1017,2941271),(1018,132504104575133),(1019,120410617798795),(1020,8486484121853924925523),(1023,8929260079443331440723),(1024,1135007723425087611),(1025,1089990969476702291),(1026,108203325499062034197168166),(1027,1974499),(1029,1089999763288154211),(1031,133056343752823),(1032,38689869442725882024812606),(1034,3383659),(1035,1135039062123438192),(1036,9298240005716868702286),(1037,8486484158686758821927),(1038,930969599633477189230731780152),(1043,102816753819802),(1045,136354878177399),(1048,1080962878159519856),(1049,91277847263391892178780174),(1051,120408805466259),(1054,916113412504594915006008148018),(1055,120410952908947),(1056,105565599522931),(1057,2028404386284037923462673126735878),(1058,98967926169768),(1059,113810125013127),(1060,113643749955258445749608504),(1061,11142477469355365228586),(1062,916112505662629218849355423799),(1064,8965946382770263793802),(1065,136355885498548),(1068,126456051982451),(1069,106115490046133),(1070,16980476085),(1072,886400735683243987683269599279),(1074,3416427),(1075,34458149440692921592774690),(1076,1040455772025438313),(1077,133056611958907),(1080,136902151209141),(1081,139104597057723),(1083,1504261105521385542),(1084,120409409675419),(1085,2393579367619406385450883066748970),(1087,9298276039463032750258),(1088,1761484),(1090,98416962224275),(1092,131954280636463),(1093,118210386387095),(1094,1090000867967975594),(1095,869297544769151130),(1096,1094495120404332698),(1097,1657393389933256752),(1098,3449191),(1099,118209782210714),(1100,136352328261805),(1103,131953543487662),(1104,10671472667),(1105,12953518253),(1107,16980476117),(1112,138554170097787),(1113,139104597442794),(1114,6973675491067398676618),(1115,1094498968359362743),(1117,1139547611030438092),(1118,986391685037965471),(1119,13356005721448725102666),(1120,2040012),(1121,1974484),(1122,8966135536155247419546),(1123,8966176068551893532811),(1124,139101174431901),(1125,106115154436265),(1126,132504104657065),(1128,1139544862251368652),(1129,139104530301141),(1130,954866487176437900),(1132,118211594018951),(1133,117661570228383),(1134,87421711712395),(1135,1053941280395296874),(1136,1022417731398590602),(1138,10671472663),(1139,12953452601),(1140,132504104698025),(1141,1053955574985613390),(1142,134156727500883),(1144,130870573684138420438614038),(1145,1941716),(1147,869297544366366874),(1148,282281160218219458583758716934),(1149,1053937981860438159),(1150,13208413754460270772294),(1152,1139535513248047272),(1153,139104933011692),(1156,1117012566570098778),(1157,129207314825421),(1158,1139516821147566234),(1161,1139547611231641815),(1162,1117026312949178570),(1164,299615645461887275586459992086),(1165,124806650757288),(1166,1089975025887764626),(1167,73146911988722182323912850),(1168,8929066404872709161106),(1169,1089991520709935306),(1170,1090000317138518221),(1171,1974487),(1173,1094477526137757862),(1174,8929264565456209174663),(1175,626468692609219500911581560987),(1176,76473745618639724662497469),(1177,139103993028781),(1178,113261912113215),(1179,8929070911221921120426),(1180,133055605555412),(1182,986391685037899935),(1183,1121523863249158325),(1185,1094478076094898330),(1187,824252750724522122),(1189,128655343992955),(1190,846779544618852499),(1191,1139547061408850132),(1192,851282596369686674),(1194,133055538421906),(1196,896375582879170236882296061994),(1197,136904835604649),(1198,1540294300586926102),(1200,13577380165530571038768),(1201,136905439797450),(1203,134703127953589),(1204,128106058154153),(1205,139104529907893),(1206,2974031),(1208,9298280542513306992820),(1209,1117021365079072888),(1210,6715331001493094449206),(1213,8929066404873044705419),(1215,819754099772031030),(1216,1139531114798727325),(1217,8966158069548157419667),(1218,16309305557),(1219,119861130453138),(1222,102815008792718),(1224,1094478076094881962),(1225,139101174423733),(1226,106115221594269),(1227,7121294492848293650486),(1228,103366643761299),(1229,918820645982339210),(1231,131951998935087),(1232,139101174456501),(1233,15975159617400802197518),(1234,120410952949907),(1235,98416425255046),(1237,8486470663288824971398),(1238,73450582456316567458594962),(1239,118208171581587),(1241,1040432681274695830),(1242,118208171458695),(1244,264937908971150434294726705166),(1245,8966099522201434030248),(1249,11437499272096421175334),(1251,1085473625619234989),(1255,117659959222411),(1256,828762947891486858),(1257,11585118260682304167978),(1259,139101979771053),(1263,120406859178123),(1265,139104597401805),(1266,113260301246479),(1268,106115221545129),(1269,102815008792726),(1270,1657393389933265000),(1272,7121253958802984001682),(1274,6863008549519725232191),(1275,986391134678106271),(1276,112712559599764),(1277,96217938968711),(1278,9298194954321929101383),(1279,837768498281513018),(1280,98967590600862),(1282,105565197271208),(1283,9298276039463032791218),(1284,864787346394071183),(1286,1035945574924935239),(1287,102816753819818),(1288,76473487157030168680571050),(1290,73450730012249808406995078),(1291,7933045820878834753671),(1294,9150639029324163661929),(1298,968389380350853254),(1299,7932924197847889428614),(1300,968374537145409671),(1301,1121502422503882887),(1303,1139547611231781052),(1304,106115422920874),(1305,1139516821147680944),(1307,133055537987707),(1308,9150688559029829476539),(1310,1121516168144322706),(1312,138550948642939),(1313,1094478076094898346),(1314,139104932602037),(1316,134704335896755),(1317,16107872462),(1319,9298212923638247186507),(1320,136902151209143),(1321,986403780873633931),(1322,1139516820946280621),(1323,8929061902373466046630),(1324,869298643206914205),(1326,1121502422503882910),(1328,9187532497135450030186),(1329,6936818041062713122950),(1330,12655335695821208166504),(1333,106115557032094),(1334,100615985537171),(1335,109412398910643651826434090),(1338,75264635363083714307678358),(1339,1116991675178483832),(1345,9187568552321285021865),(1346,1035941174596788295),(1347,15503442026),(1348,9298280542513239957673),(1349,9187577554575019221164),(1350,11437499272096421175318),(1351,8855491099955487432747),(1353,927840490828922958),(1354,8486430115490425069607),(1356,1139547611231748280),(1358,136905372475561),(1359,1139547610761625785),(1360,139104395731117),(1362,128655343706227),(1363,8633913996085943459883),(1365,1035926881885814886),(1366,1117021357562339383),(1368,9150620988537844391975),(1369,133605361377434),(1370,8966176069101918019757),(1371,767558489956276409755230191635),(1372,1135043457754038391),(1373,1121502422369714342),(1376,8634112112688173015079),(1377,747786514375139103323181146126),(1380,16645005526),(1381,124806113878154),(1382,13872528070710125060152),(1383,37783396502000237560561704),(1384,123617129618052973334986786),(1387,1121530463808970936),(1389,1080966169043017775),(1390,8966135553199758000274),(1393,1080977165501472815),(1394,139104933011644),(1396,113643491687329515422146616),(1399,138554706968699),(1403,247607957310063223079140941863),(1404,869295894427844765),(1405,93696215663658443332698134),(1406,1117024661198004336),(1408,981883686357368922),(1409,8855473044873370263623),(1410,9334921798841533825192),(1415,981897974504611855),(1419,8929075414271926919334),(1421,8965959893569615552647),(1422,136355684073591),(1425,9298212957725321977899),(1426,981897980947685454),(1438,1094495120403980427),(1450,1117005965338992655),(1452,1099011915513651410),(1455,9335133471322756522158),(1457,1053939631262097546),(1459,118209849516191),(1460,316946806048848149575624949774),(1464,8855491099951259574315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b611681ed0f9d 0x17e40718087014d 0x84c11685d70176 0x175a043c1ed0026) (w 0x7b4009808704d2 0x122c33140138d0e 0x7d449f40878d82 0x7b62c084e08177)) (q (w 0xfac27284df0b61 0x1d2a116c4a50427 0x28bc32145578196 0x13222c5c17102f6) (w 0x153428d446f88de 0x2b5a2d8c2f30b1f 0xfdc38845b388ea 0x59e0b38a0f104e))) (q (q (w 0x181a1fbc4a509bd 0x200c0cd45b98fd6 0x4b4329419b8aea 0x2dc40c9464d80d6) (w 0x12b4344464f8322 0x1cec42446a38d22 0x1af633484e70cc2 0x16f6258858f0b79)) (q (w 0xa5c14a813d1089 0xac42d0851a8d83 0x1b1617680d68b43 0x1b7603584af09bd) (w 0xa5a373c8a30001 0x12ac2d046ef84d6 0x401685108df7 0x7b60f683da8dfb)))) (q (q (q (w 0xf6e1c08161123d 0x1412383c1d90d81 0x734290470b91e2 0x13545374521890a) (w 0x294414882988e1b 0x120426042918466 0x18be31784288e1f 0x1c46066875506d9)) (q (w 0x132a389c07b1299 0x132238bc2a907f2 0x1d3443587170676 0x12de12984af096e) (w 0x96c46488270d81 0x1b0238bc0b704e6 0x176238ec29503de 0xeec36886a30e2e))) (q (q (w 0xeee51b8253095a 0x1b20acc37f02b1 0x1bec300406d9506 0x203c30285f90bfe) (w 0x180a256c02d0002 0x5bc35446a38856 0x1aac35a86b10d5e 0xcb235ac80f0776)) (q (w 0x12b42fb432d866e 0x1b4624184c0895b 0x294237dc2110531 0x2742f986fb0bda) (w 0x16fc34346fb826a 0x9c44eb45bf8d22 0x10de17384368e2f 0xd4c157860b01f5))))) (q (q (q (q (w 0x17dc19a845d021e 0x11041d183a5095a 0x1024405840d087a 0x1bf427085970e36) (w 0x271c2078001005e 0x17fc318870f02d2 0x200430483b5078e 0x74c0e289710b66)) (q (w 0x17d42f482110116 0x77430281850bfa 0x9bc02340fb87fe 0x18c437d80fb018e) (w 0x8440ee8971078e 0x1ffc1a1404783a6 0x1ad42eb810f8b42 0xb428587950b32))) (q (q (w 0x203c1548a53081a 0x11c1ab83f50002 0xcb4063808b038a 0x284207806d03b6) (w 0x16cc37d840901f6 0xffc0ee821103a6 0x4016851a808f 0x3ee3dc86fa80db)) (q (w 0x8440e9888f0c61 0x10720e9c6fb018e 0x11c148826b14c6 0xc0e98627018e) (w 0x2840ee838d0df6 0x37c284841c83a7 0x1ad2157c0c7085a 0xb428585a10b32)))) (q (q (q (w 0x1a2c36880010776 0x22c07d81d30142 0x802196c1c503ba 0x1c04016820189be) (w 0xcb420c868f0002 0xabc1da83bb0da2 0x11c05080fb03a6 0x77410882150df6)) (q (w 0x28407d81d30d0e 0x1b43d185be808f 0xa4207dc3bb0fb6 0x11c0b080fb121a) (w 0x31c050808b03ba 0x277c07240478df6 0x1dd437d80c7008e 0x11e0ed86fb0006))) (q (q (w 0x3ee33b84a90dd5 0x74e09b84bb14ad 0x294210ac23307e1 0x1e0c32c42af83fa) (w 0x4e4413852e865b 0x10b60488344866b 0x12b603084f70e9d 0x13de0ff841b1269)) (q (w 0xa3427b812d0c71 0x19c227bc06b03fe 0x294414c85ed0c96 0x134c00a823300d6) (w 0x294413582908b67 0x19342d9802c8523 0x121c10944f789ee 0x26ac35c86b10d52)))))) (q (q (q (q (q (w 0x105420d86b30d5e 0x295414984f904be 0x7cc52486310372 0x26cc08e812308ae) (w 0x13dc10d821914ea 0xa62091c0150466 0x7ce00a82330372 0x47409282af1525)) (q (w 0x4960f980150466 0x1f44f882e314a1 0x49414c80151576 0x106c09180150466) (w 0x49632580148247 0x7ce14c813707e1 0xbb42a980ab01ad 0x1aa425486af090e))) (q (q (w 0x111435c82850766 0xd5c1aa88c10112 0x77c2508a99004e 0x2c5c0bb813f0436) (w 0x29441f881f304be 0x48c09286710466 0x1f9444f81c5002a 0x2aea092c123002a)) (q (w 0x54119812503e6 0x139c53b41238246 0x4740f941259062 0x25a454c41df8462) (w 0x8c408281df14ae 0x84e1c986b283bf 0x77c157c3570f06 0x234c52b41df8246)))) (q (q (q (w 0x1e340f984050f06 0x106c238841316ce 0x8c40ef843b0672 0x77e09181050206) (w 0xce44c987771061 0x139c3bb8a7685c7 0x48c19c899305c6 0x8cc37342e383be)) (q (w 0x101601885e08727 0x20c209dc13b07e1 0x77c0918393080a 0x77c1f8439385c6) (w 0x2a4a202c2e30466 0x106c1198a55148a 0x101617181df080a 0x16ce11986e70c69))) (q (q (w 0x10142d980310bcd 0x77c171839309ca 0x138c31a41238246 0x48a171ca7703bf) (w 0x264c5494393881a 0xe4c09188cd1542 0x16ce27186b6880b 0x6fc54945bf802a)) (q (w 0x23345288299074e 0x101435c85bf0466 0x10ea091c3930246 0x48c14880150836) (w 0x494499811a8727 0xce45af826b0462 0xce41358295002a 0x46e1c98123002a))))) (q (q (q (q (w 0x2aec1c9c0470435 0xa4408d44058466 0xa44091411b8246 0x9940ef836a8877) (w 0x2a4a0efc2e310b6 0x77c4c9836b881a 0x48c00a88cd0fba 0x80a08dc43b0236)) (q (w 0x2c6a091c1dd100e 0x5cc38941df8042 0x46c34242038b9a 0x188c0b983348877) (w 0x16fe153899a866b 0x1fc1018acb116d 0x250a101c0090b9a 0x77410c821d066a))) (q (q (w 0x13ac1d6806e866b 0x80c10e8335075e 0x1a12101c1dd000a 0x46c1d683890826) (w 0x174a2e6c1dd043a 0x11340fc800704de 0x77410e82190272 0x10740ee83ce84df)) (q (w 0x49c003826f156a 0x11340fc821d0272 0x1a1209cc1dd0432 0x4e4037826f882e) (w 0x1be2e681230236 0x1bc09cc1810f01 0x46c2f1406f8236 0x1736101811b0eda)))) (q (q (q (w 0x5741c483cf0839 0x173431180f5118e 0x9bc0ee81230406 0x21e456e41238236) (w 0x104c20b83890ab2 0x80c0ee811b0876 0x48c05181390006 0x1a22037c06f0236)) (q (w 0x1a2c343869102de 0x48e1dd880f0d1a 0x1a2c34882b702b1 0x132a09cc0010d1a) (w 0x1834154836f05d2 0x5664a1857507ea 0x2842137c0cb0571 0x3340ad42b9820e))) (q (q (w 0x23441c2825c819b 0xdb41b780d1008a 0xe4c10b4045819e 0x33600480cc81a3) (w 0x21ac1fa826b056d 0x17404e80e882b7 0x8d406843938196 0x33c3d243cf823e)) (q (w 0x564066841d11be 0x144c237819d026e 0x5420282ef07fe 0xfd42ba84cd0236) (w 0x56c12984ab10d6 0xa449c40cd856e 0x1b0449b41598676 0xfd44398967033b))))))) (q (q (q (q (q (q (w 0x12ac34680cd02b6 0x174a066c86b04a6 0x3042f3415b84d6 0x19b4259868c856f) (w 0x11a4190844e87eb 0x10ee39988b1019a 0x10ec39289150551 0x33433e8733019a)) (q (w 0x30412c443b9162 0x23ca0adc15b04e6 0x56c26484cb08d2 0x1a320adc43b019a) (w 0x56e0ad82418482 0x9ac23689a10d81 0x171a0adc43b02b6 0x9ce12c80c10196))) (q (q (w 0x179a234c2690bbd 0x9a40ad8469094a 0x56c1dc82730876 0x56c34a42738876) (w 0x1294346415b84e6 0x1daa0adc27302b6 0xa22139c00f094a 0x118c2254289818e)) (q (w 0xde615383788877 0x1caa225c5b70001 0x1ac4dc4469851a 0x156623c883c8957) (w 0xb5216dc7f705b5 0x12c40d342d58006 0x13de48c84f6834f 0x16322bac2d3125d)))) (q (q (q (w 0x1ac2e0458d88f6 0x3b607681528b6f 0x59a0a9c4870b41 0x5dc2c54167820e) (w 0x5be258816e8b17 0xf6a012c4e70049 0xb409c43db8012 0x126e016849a8273)) (q (w 0x8d410d80270765 0x9e1e28121082e 0x2012225c44b0671 0x128c2ac44b188f6) (w 0x1636273858c8ab3 0x21821f2c28d07c9 0x12040b745a18912 0x33e06789de82df))) (q (q (w 0x16f20d2c3550349 0x14c1d045bd890e 0x17061e283888743 0x12ce34f84b30cdd) (w 0xd3c06282bd01f1 0x17361918b3d1566 0x46c17784090ca1 0x5419c88c3054e)) (q (w 0xc2419b81c88baf 0xe1410b41c99186 0x8c446584c503e6 0x292c09282eb0f26) (w 0x1ddc4c981c90616 0x175c00a811b05de 0x1b4c27186d483e7 0xbd41e186ba8463))))) (q (q (q (q (w 0x9dc4b543858802 0x46c02985688787 0x1ecc092440189a6 0x14c4c9802f1196) (w 0x46c26984010672 0xc942f34401802a 0x19fc2718680864b 0xc9619280148baf)) (q (w 0x172a2f1c7f51542 0x178c46683251326 0x16dc2e282e2864b 0xb0c200811b002a) (w 0x7cc19280311602 0x520f9c5e3119a 0xdc06d42c385c6 0x10240f988de81b7))) (q (q (w 0x2334192803113fe 0x2c1416141f38bc6 0x178c192803103e6 0x1ddc09241f3919a) (w 0x9f414b8295027a 0x7cc00a83391326 0x19ec273867e8587 0x54161848e864b)) (q (w 0x8cc0e9401583e6 0x8a20e9c105002a 0x5411983c51532 0x3ce079801483e7) (w 0x3cc0e9c1f303a5 0x5411982991326 0x179c27285e08453 0x8a407980310587)))) (q (q (q (w 0xa4414c86e7026e 0x28ba200c0150466 0x295452b829308e6 0x8cc083810304f6) (w 0x10141148015080a 0xd12149c0150802 0x27f41bd85c58f5a 0x139436486eb00a6)) (q (w 0x17122f1c4cf05de 0x14c2e2c37b0562 0x9c2f186c30dca 0x12840178355088a) (w 0x133c08d813f1196 0x86c0458abb09a6 0xb0c0188a570532 0x8cc20084050526))) (q (q (w 0x1b9c0794401802a 0xa4c16180310802 0x3ca018c0150466 0x8cc14c81770276) (w 0x214209dc01514a2 0xa4e00a823311ba 0x100608d81530bfe 0x1874458890b1181)) (q (w 0x100414985f8880b 0x224524876f080a 0x9c1ab810500fa 0x2aec09f84a1088a) (w 0x4dc10d808b06e2 0x4ec1aa82330532 0xc601880150522 0x19cc02984870b89)))))) (q (q (q (q (q (w 0x1ac01842938cee 0x22c22280270526 0xd5455d821b0942 0x4dc1b8813f0a86) (w 0xa4414c813b1196 0xc600a82330236 0x7a208dc7e50029 0x74c11080f314aa)) (q (w 0xa4400a8233040a 0x4ee00a80310236 0x520f4c2910029 0xc40f481d3042a) (w 0x74c52a822883a7 0xc400a823303d2 0x9ec0f980f283a7 0x74c28981991466))) (q (q (w 0x5411980310276 0x121c2c7837a8063 0x3cc1d38a508277 0x5408d81bf0382) (w 0xc62e980158062 0x19aa079c0150be5 0x89c278411b894e 0x191c262419988fe)) (q (w 0x7a652786d483a7 0x181a0f9c2c90b61 0x11da102c5ff103a 0x5fc48142158676) (w 0x25b4179417f95ca 0x1f3a114c3d50443 0x46c40d423384fa 0x182208dc35f022a)))) (q (q (q (w 0x9fa148c5fb094e 0xac41a0427f88d6 0xbac28782408527 0xcee39983b91102) (w 0xdc606480c50ed9 0x23021d3cb030d65 0x100606683bb124a 0xd4c1c582d30635)) (q (w 0x3341dd84010822 0x12dc577431b95de 0x14c20a802e8717 0x1982200c8b109b2) (w 0x101614983430122 0x19c2222c30d0685 0xdec20083b18762 0x1354149855b0eb6))) (q (q (w 0x3ec1d8890b061a 0x22c430e84131182 0xd4a200c8b10822 0x1004009825505a6) (w 0xb4e458861d0636 0x10062e884a90bcd 0x2a641e382eb1175 0x56c1bb86311206)) (q (w 0xf1e18d82d302fe 0x8d41f180bd0501 0xddc31883c70472 0x2b940bf873302b6) (w 0xb0205ec2d30636 0x1dc05e417f802a 0x2f618d82d31206 0xa06359849f0dc9))))) (q (q (q (q (w 0x1b4a169ca850681 0xc6e05e867f096a 0x914019816b01d9 0x5945214033848e) (w 0x3043a540ed8082 0x17e40ca815282d7 0xedc5b443c7830a 0x14c0d9849e88d7)) (q (w 0x1a2c4b0869288ef 0xbda25bc0010d1e 0xb2426cc4e10eb6 0xb2417945138482) (w 0xac41bf88fc8b63 0x17a61f589ec8b8b 0xeec00085950335 0x5342be419b8da2))) (q (q (w 0x17b600a82328b2b 0xb04347858d0d15 0x17e60fc85ec8beb 0x1b92302c7171181) (w 0x1bd436786ed02de 0x1814429460b8d86 0x1b2a302c1d3020e 0x1b4c36686bb0b8a)) (q (w 0x3d451784bc8b8b 0x290c020820302ea 0x10600a82710c0a 0x173a0bac0150259) (w 0x224a018c2270062 0x190225ec68f1112 0x285439a460583f2 0x1c1c12d460d963a)))) (q (q (q (w 0x8dc3e9425984b2 0x52c02a83e48c4f 0x24e0498ab680ab 0x18e633c837f0ced) (w 0x2222320c14d08d1 0x1e9c0c886478812 0xbd408a802d0a9e 0x144c34646518562)) (q (w 0xb4000835b0ca2 0x166c2f945138562 0x194601f824107ea 0x1f3419480c505ad) (w 0x121c26c46738d0a 0xb4000868b141a 0x1e5414944d98d0e 0x283424382f70a92))) (q (q (w 0xb1418684110d16 0x1a1c025836f06da 0x409d467d8ce6 0xfb4348c02d0d0e) (w 0x2aca354c6730096 0x1ad619188d906e2 0x11ac1f6467d8cfa 0x1a4c204868f1112)) (q (w 0x32c02e80bd005e 0x1a1c354867d06e2 0x402586730d6a 0xfe4481446b805a) (w 0x147c1db8693147a 0x19543478889022a 0x129c0ef8695069a 0x41e6804b0582)))))))) (q (q (q (q (q (q (q (w 0x1a2400284110d16 0x11ac016805d005e 0x191c2bd41df91b2 0x104434580010096) (w 0x77c02e802d005e 0x17d41aa869283bf 0x274410f802d0812 0xc0ef86550a2a)) (q (w 0x11ac0108411003e 0x1454160869083bf 0x1a1c24385130caa 0x1f34344802f03be) (w 0xb4025846b00ba 0x1044345801f000a 0x23620efc5f30042 0xb2426c434d8646))) (q (q (w 0x11ae344868d0482 0xe0c2b78ad10b21 0x1366270871b074a 0x15f2289c2651321) (w 0x21ca2a9c55315ee 0x1e8c1a145f588c6 0x56c0ee83f48c8f 0xaea339c015019a)) (q (w 0x1fc19a40a38146 0x77445b8add0106 0xaee177806e8107 0xaee15d84130199) (w 0xaec00a841307e9 0x19f6252851a8577 0x11e42738031092d 0x137c2cf403188b2)))) (q (q (q (w 0x179423c84e70062 0x24c454540318946 0x278c26481d30712 0x23041ab84630a62) (w 0x1824291860283a7 0x27c04c85a888b3 0x31406589ac88f3 0x11e224bcab30b9a)) (q (w 0x1cec23f8497167a 0x122c00984850982 0x104439d449783fe 0x143431944e783fe) (w 0x122c00980e708f2 0x1a4a298c47f03fe 0x16dc1f4867f0a1e 0xbc16481b30452))) (q (q (w 0x137420b84190d6e 0x125c484873b09aa 0x11fc27386f103fe 0x16a2287c5310096) (w 0x17c02d84791306 0x18bc1e8853e80b7 0x16402fc02f0366 0xf4602584dd099e)) (q (w 0x133c287841900bd 0x1adc164804b09ba 0x130439d853100b6 0x1bc42458013090a) (w 0x125c484847f09ce 0x102c57e405f83fe 0x17e0ff873b00be 0x143e24589270025))))) (q (q (q (q (w 0xa8c03383190bd5 0x17a402e83c10b52 0x162401785510af2 0x15b428384790ac6) (w 0x151c3f381b70366 0x16c4317810907a2 0x143c37b83eb0452 0x1adc164805f1572)) (q (w 0x1bc4298804b00b6 0x1cec24b890909ce 0x135426e84cf0c0e 0x122c009848908fe) (w 0x16e24284c103fe 0x122c02fc3550025 0x1cea114c05b036f 0x1ac20dbc1ff036e))) (q (q (w 0x3c443342a380a6 0x12240a6870d13a6 0x20542c984fd090a 0x9e400643198b12) (w 0x17430a400d84ea 0x19321e0c0e50a12 0xb400a812d0e32 0x125e2a2842a87a3)) (q (w 0x27d403586210ba1 0x541e88239046e 0x98c2e84237805a 0x1ac11b802d07a2) (w 0x544f489f484c7 0x13041b185d08983 0xb41e8823704c6 0x26542e8423780d6)))) (q (q (q (w 0x6ec0dc89ff00d6 0xa6403583d1005a 0x106433b4263805a 0x244207867b09ee) (w 0x98c10f81290026 0x1ac32982370cfe 0xf440168015030a 0x4a60168015025a)) (q (w 0x152a0c2c3650efd 0xb5c1dd4237877a 0x21c43604263819a 0x30606088f686cb) (w 0x135c1e8c25f08c9 0x63c0c88af70aa6 0x82a232c5050f4e 0xa6412f821f0aa6))) (q (q (w 0x14b423281ab052e 0x2d428444658a0a 0x543ea88968983 0x5420c863a89bb) (w 0x125e24b82f489ef 0xd0a2a2c0151115 0x13c43d1845711da 0x56c000847d00da)) (q (w 0x1514343454b8822 0xb410f82110a96 0x84600a86930116 0x64c00d807109d9) (w 0x1e8c3d383450686 0x5342b5806d0a0a 0x10442d7868d07ea 0x185c016800103fe)))))) (q (q (q (q (q (w 0x4c427b83970d06 0x105c00a86870cda 0x1a1c23e802b0116 0x85c0e280150142) (w 0x84449580f313a2 0x6e09080150d26 0x48411a80af042d 0x39200dc01b004e)) (q (w 0x5425e402b81b6 0x1a242d785b080e3 0x9c3468685008a 0x102c03886950162) (w 0x14ec2c4806d0a9a 0x4129802d09ee 0x3341c686870fb6 0x1cf2013c0150d1a))) (q (q (w 0x102c2d780459112 0x14143d380270cda 0x13dc01680010fb6 0x9e06680150d1a) (w 0x13e1298323009d 0x832038c58f10ed 0x64428c875f05fa 0x2c61bf8426815f)) (q (w 0x6ec0dc896b1609 0x2c1206dc26b0dde 0x9ac14b81bb1342 0x8440aa82b88423) (w 0x1f3a06dc01501b6 0x5414a82970b16 0x672108c10704d6 0x109413580150bea)))) (q (q (q (w 0xd9412b419d84d6 0x5b20cec26b033a 0x36c135816d802a 0x59c3e74217833a) (w 0x9ac00a8217052a 0x19920b3c19d01b6 0x2141b6419d8122 0x56c1bb81e30102)) (q (w 0x18fc37642178e66 0x72620681c88573 0x454158831d0415 0x4c048840b0dc6) (w 0x89c20689270d62 0x5433184d3099e 0x60415c87570002 0x59c00042b98dda))) (q (q (w 0x237c53087d285fb 0x138c3788a9d0fba 0x1bb415c82fd0de6 0xd5446d42b98002) (w 0x2a410642fd81be 0x73426984cf1386 0x2b0c08a85190ebe 0x14c12982fd0dc6)) (q (w 0x237c09b813f1532 0xa64373829504ee 0x1ac400a86630c32 0x1bcc20f84510c96) (w 0x2a7a09bc00109ca 0x9ec14b82fd88e6 0x180409b823914c2 0x40b386790302))))) (q (q (q (q (w 0x1394379841f08a2 0x102c33b41378572 0x153c296820b022a 0x14c11380910b62) (w 0x103433884d3099e 0x72433a89270026 0x3944e782608573 0x29a130c01501c6)) (q (w 0x9843a9872300f6 0xae4192431d802a 0x5455381810eae 0xae609b814d0002) (w 0x19d42d887ad12b9 0x240c04882531246 0x1c9402982eb0026 0x19c4525830b06aa))) (q (q (w 0x2a9c15c83ff0c96 0x4dc0a68001002a 0x4f41088b048573 0xa5414b864303b2) (w 0x5415c826b08da 0xce20ecc1450002 0x8460ec8355124e 0x189215cca310001)) (q (w 0xc963f786eb00a6 0x1adc5aa86250dd1 0x94c118832509c6 0x1e3419b89850596) (w 0x102c1c4840d1186 0x8c60098339083e 0xbbc33280530501 0x178c048866a8503)))) (q (q (q (w 0x400a801309ca 0x400a80130502 0x22406e82c28503 0x99c14b81791332) (w 0xd5c11c863f0b6a 0x410882b90462 0xdaa044c14503b2 0x140c2058aab0b4a)) (q (w 0x4c15c82c3153a 0x5140ec80150422 0x9a414c81ab0dce 0x3760008089052a) (w 0x37419c81c105c5 0xae404482990dce 0x2260ec81450002 0x199206ec5b30d71))) (q (q (w 0x400a866b09ca 0x139431f867a8423 0x7640448b230bae 0x1b82044c137029a) (w 0x180a09bc6db09ca 0x2aaa0ecc60909ca 0x7bc281840b10f6 0x5426984cf043e)) (q (w 0x7040d581c50112 0x19a20f7c001037e 0xa52118c66b09c6 0xce20f7c00103de) (w 0x22141f142b986aa 0x822165c01507f6 0x1464272875f033a 0x14c29f818f03d2))))))) (q (q (q (q (q (q (w 0x4c165893d055e 0x112c0b881d90572 0x134c2678295043e 0x8440d581c5002a) (w 0x7bc19c80010112 0x2b9444f81e4864b 0x6042388001002a 0x1f3a0f7c32503de)) (q (w 0x59c0f7436b802a 0xb2a0f7c3250002 0x40f7829502ce 0xa5c00041ef864a) (w 0xaa20f7c1ef064b 0x139437243778d8a 0x7415f43e38dd6 0x99c165401d8286))) (q (q (w 0x410782990b6a 0x7bc0ec833903e2 0x2a642e0843a8287 0x18c41078470857f) (w 0x254403e808101c6 0x540a1826b04f6 0x50e0f781f10002 0x38c31882bf08e1)) (q (w 0x79403e8081010a 0x7c400a826b12a2 0x50c0bb8001051e 0x1f5c1bb42bf83de) (w 0x25443b7808100f2 0xdde0f88001002a 0xddc1fdc2690585 0x50c14782bf0672)))) (q (q (q (w 0x18fc0a1c1ef0002 0xafe07185b8851f 0x99c4a8807d0102 0x7c4000801505c6) (w 0x1f121bbc28f03de 0x20404280790b7e 0x544a882850012 0x102c1c4810303e2)) (q (w 0x5411840798002 0x249c05342318002 0x16e407180e5003e 0x5403c824f03c2) (w 0x50c000837703de 0x1f415f4079851e 0x1e40f281e7049e 0x7c40008015051e))) (q (q (w 0x1f42d3407983de 0x9ac4a8808104fa 0x1e4000801503de 0x11a42e189c280f3) (w 0x14d4299877d0ebe 0x426681cd048a 0x281c1294143822a 0x224118814303cb)) (q (w 0x18fc1cb838900f2 0x8e4393414384be 0x40fa81430bae 0x172a0a1c0010532) (w 0x99413382690472 0x7be00081430532 0x39c06581410709 0x16e406e872301c6))))) (q (q (q (q (w 0x1d7c2a6820b0116 0x281c0c985190a3a 0x45420680dd00a6 0xa6410f81ef0462) (w 0x133c1cb83890286 0x2240c0800109a6 0x138c374414380f2 0x7d620581ef8dd6)) (q (w 0x7d2142c0530b61 0x50e192863f0286 0x7d6493837b0025 0x7d2147c45504a5) (w 0x153420680dd00a6 0x6ac0f784690a3a 0x18fc0a182310112 0x59c18e40dd8816))) (q (q (w 0x17dc0c589270392 0x3740c08001081a 0x7be47480008287 0x7d6266822107b1) (w 0xdfc0c9857f07ad 0x88626984cd022a 0xc9406e842f0995 0x9ec13b85ca8463)) (q (w 0x37411882bf84fa 0x249c18e42318002 0x12e40fa431d8002 0x60418e80530c02) (w 0x9ac0a182ef0112 0x13141f4800104fa 0x229c461414381ba 0x72406e81430986)))) (q (q (q (w 0x94a06ec23103de 0x5411d414395ca 0x7e424e813d0002 0x419284c9052a) (w 0x4225829483df 0x139437641f581ba 0x127419c41f98de6 0x406e81ef052a)) (q (w 0x82408688428463 0x674159c2b30416 0x400a84d3099e 0xc7633d82f500be) (w 0xae400980910565 0xc7427282f50d02 0xce426984cf053a 0xace06e81370422))) (q (q (w 0x3740fc82f3059a 0x884210867a8573 0x454129831f1386 0x105c1c483e3089a) (w 0x87c11882b90426 0x5a40b88257052a 0x1d7c44a854d03ea 0x6ac0c785190a3a)) (q (w 0x1e404484d3099e 0x7bc0fc80010422 0x7d6000829701ba 0x23e2110c3fb0001) (w 0x88433d81cd0396 0x84408a811301d6 0x19ea0e5c2cd0d42 0xf5c0e5824507f6)))))) (q (q (q (q (q (w 0x22400084cd07b2 0x1d9c10981f904be 0x8820e5c0dd10ca 0xd44ac422181ba) (w 0x13bc42181cd0a0e 0x19ec4e98249048a 0x1be40e583ef0442 0x97c04484cd0d42)) (q (w 0x3ac0fc813703ea 0xf8c20b8113021a 0x1d9c06e8211022a 0x1d34161403590ca) (w 0x924055874a826f 0x6cc29f81e9026e 0x13343b3803509ca 0x7d412f808909a6))) (q (q (w 0x4541f184170426 0xaca01ac0dd0422 0x7e4166800111ce 0x6b417983fb01ba) (w 0x14942a3818f0356 0x426980350a2e 0x105c10981f50112 0x374108811507c6)) (q (w 0x7a427286ce806b 0xa3a09bc1f90592 0x72e186837d0872 0x4da0f4c0910421) (w 0x84c18682f306d2 0xd5c32587250686 0xd540098339099e 0x7a402f41378672)))) (q (q (q (w 0x14743ca854d026e 0x134c01a81930a32 0xd606e83390112 0x17e3f1808f1531) (w 0x42c0d5801d01bd 0x762698193031e 0x133412281cd0b9d 0x23e1298001002a)) (q (w 0x19d429f82c512c5 0x19c4048895d15b6 0x1d9c3ca808f0ca6 0x4c00e85170a32) (w 0x8e402f835504a6 0x1e4044801509a6 0x9f4135825f01ba 0x105c00081f5006a))) (q (q (w 0x37c15582f4803b 0x12ac29a810b0eb6 0x1f8c12981cd048a 0x24044bf88df1526) (w 0x133420b801d13fe 0x97c03c8089002a 0xd413b827b04d6 0x12aa00ec00103ea)) (q (w 0x237c55581cd022a 0x125209bc9ff12fe 0x134c0c9818f0366 0x3740448001002a) (w 0xf5c21085a08327 0x19e432986390cee 0x219444a808f0cf6 0x64c28b85190ece))))) (q (q (q (q (w 0x741c487e304a6 0x1e40448015099a 0x9f4135825f01ba 0x7600081f5006a) (w 0x1f8c129895b026d 0x97c03c80150712 0xd413b827b04d6 0x23e00e800103ea)) (q (w 0x7404783c50b95 0xd413b827b04fa 0x9f4247800103ea 0x37400081f5006a) (w 0xce40c5848e803b 0xa5201ac0dd0002 0x23e01a80010472 0x34a09bc64b13c9))) (q (q (w 0x62c02f826b02b2 0x14c157405f8002 0x39c4e7805f01a7 0xd5409b84ff01ca) (w 0x1e400a813f0942 0x8e400e804b01ba 0x23c14c80350002 0x17e01a80010472)) (q (w 0xd40008a451401 0x23e06e81d900be 0x4de000844b07e1 0x1d7c546821f07e1) (w 0x94c0e6824b0a66 0x27fc4bf891b0fc6 0x22c09b8a45160a 0x23c07280e70156)))) (q (q (q (w 0x400a84cd00be 0x37403c80890302 0x17e01a801d0096 0x34c000827b00d1) (w 0x7406e80011146 0xbf200ec05f006a 0x9dc0924035827a 0x1efa02fc00104f6)) (q (w 0x127c1f1406989fe 0xa5c02981ab0822 0x84400e800104f2 0x104c109844b0586) (w 0x10441404079803a 0x84c03c82990356 0x74000833f0826 0x171a03cc3550026))) (q (q (w 0x132c21b827d02c6 0x4bc0c088c102ce 0x1dc03c8001003a 0xa5a03bc079003a) (w 0x1dc13d88a3006a 0x102400080790302 0x102419c4035803a 0xc9203bc01d006a)) (q (w 0x7203cc00104ee 0xc3432340898812 0x604044889e811f 0x1f3a03cc07700f2) (w 0x5401a807900be 0x17e00e84090002 0x8ec02f86e705c5 0xd4000801500f2))))))))) (q (q (q (q (q (q (q (q (w 0x1e604f80e280bf 0x2044c18102d9 0x41403b848f0bda 0x74204803500be) (w 0xbc0dd85ca803b 0x9f413d84d3003a 0xd600081ef04ee 0x17e00082bf03dd)) (q (w 0x402f8035041d 0x9f4207848e806b 0x74017803503de 0xb0a01ac00109a6) (w 0x6e42da844b132a 0x7401781bd0376 0x17e01a800109a6 0x112c31080350585))) (q (q (w 0x134c00e802f0532 0x15a2000c0350002 0x17c00084d3003a 0x5402986588003) (w 0xd60638606803b 0x28a42d4809b0c19 0x1cec58e873503ba 0x1de0c084f680bf)) (q (w 0x106c01a841900bd 0x1dc02d8668806b 0x1cec3118b1c80bf 0x7ca01ac03500be) (w 0x437886d312e6 0x1de284860680bf 0x1d04303805d01c9 0x1a4a03bc25d00ee)))) (q (q (q (w 0x1dc48e809b802a 0x1b1a069c25b000a 0x2144d3816f144a 0x94c37480d30b52) (w 0xd4285859900ee 0x1b4a01ac001038a 0x214378803506da 0xd620a80d30b52)) (q (w 0xeec2c389810bc9 0x76c0968077006a 0x25ea01ac0d30b52 0x97403b80350136) (w 0xc9a01ac15f0832 0xd601a860700ba 0x17a03bc1750d25 0x54334805b0c3e))) (q (q (w 0x16435b85a90d26 0xd4025806100ba 0x1d04066403580ee 0x1de004800502b6) (w 0x80204dca5d15f1 0x5dc46a40d38002 0x287437640dd82f2 0x4963ce82f2820b)) (q (w 0xa5c0d5884b01c9 0x4de0298670825f 0x162c1b5815f84d6 0x4dc14a813d160a) (w 0x186a09bc01502be 0x122c009413d80a6 0x4045809f09ae 0x95c0e2813d01ce))))) (q (q (q (q (w 0x12c12c80c3018e 0xee414a821f051a 0x4f600a8937127a 0x4f20afc0531525) (w 0x1c2a09ec01d108a 0x148424281cd0312 0x4f20b1c001051a 0x2794133823f026e)) (q (w 0x14c54a413782be 0x5be02986b282bf 0x43442188a10ad5 0x19c4475814d0ae6) (w 0x1a5c14689e50096 0x13402886b10d5a 0x6ac02981370002 0x41c00e81690206))) (q (q (w 0x2b94081813c826f 0x4dc298848504a6 0x27940258107003a 0x4340c6410382ee) (w 0xa342c983190f4e 0x40c3388893029a 0x5a40d586b10d72 0x12141298ae502de)) (q (w 0x12c00e81370a62 0x14c0df817713ca 0x2ac04581628207 0x4de02580e501ce) (w 0x95c33882231085 0x57c106820b038a 0xa340b480150822 0x13402886ad0d2e)))) (q (q (q (w 0x4f626583b0809b 0x2c3c0b1c4a70d71 0x5dc0b8893d02ce 0x141409e805313ca) (w 0xa340bb817b0a5a 0x4f60008053003a 0x12c09e88e50099 0x279400e817702e2)) (q (w 0xfca026c0530206 0x40c029804d0822 0xc8c129404d802a 0x4f60eb82528207) (w 0x94a0b4c44d04a5 0x114c1294171889e 0x5de1c3825282eb 0x94a0bcc4330719))) (q (q (w 0x110c129417b8892 0x6f621981e68327 0x12620dfc46304a5 0xc8412941d78002) (w 0x76e194825283b3 0x10a20f3c44704a5 0x425f41e98002 0x7760ee825283df)) (q (w 0x10aa0f0c1e104a5 0x10cc3ed41f38002 0x7e6448825283eb 0x135a100c8b704a5) (w 0x240c12942118002 0x88628a82528427 0x94a118c00109b5 0x1914129423f86f2)))))) (q (q (q (q (q (w 0x92e00084de848b 0x141212dc00109e1 0x428542778002 0xabe00085108503) (w 0x1382159c0010a35 0x411542b98002 0xafe219892c8457 0x248a161c91304a5)) (q (w 0x18ac12942e38866 0xc66219892485fb 0x253a18ec0011021 0x26b4129431f8866) (w 0xc8e23382528643 0x94a192c0010a71 0x21fc12943278fc6 0xce649582528653))) (q (q (w 0x94a19fca2f04a5 0x438a43778ee2 0xdfe0008acc86f3 0x94a1c2c4331511) (w 0x94a1b0c00106c2 0x2acc1294387918a 0xe5e2198474871b 0x15c21d8c4331119)) (q (w 0x2b7412943c58002 0xf8e000857287b3 0x15ea1c8c0010721 0x42be43f38002) (w 0x1086219880e87f7 0x2c72212c0010b09 0x41d044298866 0x10ae5ac82528743)))) (q (q (q (w 0x1ed2217c43315dd 0x42c844398866 0x50621981408887 0x68a0e8c43303a1) (w 0x10cc01441a38866 0xb5616a82528053 0x131a1d7c3af04a5 0x41f244478866)) (q (w 0x95612a825287cb 0x94a224c0010935 0xd9c129444b8922 0x113625d825286cf) (w 0x37a227c0010a3d 0x188c12940df8866 0xb7e21982de88a3 0x24da229c9bb04a5))) (q (q (w 0x40a744558866 0x10ee21d8252829f 0x18ba0a9c00102a5 0x40f644638002) (w 0xf6e21983da83db 0xfda233c0010db9 0x42de43f78002 0x4219810e88db)) (q (w 0x1be0378252821f 0x4e2091c4330245 0xcd412941398866 0x11c600086a2866b) (w 0x248221bc433086d 0x10cc4aa44738866 0x566219815888eb 0x3321ddc4330775))))) (q (q (q (q (w 0x80c12940cd8866 0x4ee000813a8407 0x66a247c4330c15 0xf0c129419b8866) (w 0x9fe13f82528787 0x94a12cc25904a5 0x41e340ed81da 0x1246000856a878f)) (q (w 0x662102c0010409 0x10cc1c541998002 0x15600080548717 0x165224cc51304a5) (w 0x42a9449b8002 0x77e0ef8252893f 0x11920c2c0010309 0xb6412944658002))) (q (q (w 0x98e219826285b3 0x19f2041c08304a5 0x74c12944ab8002 0xd361a6825283a7) (w 0x125a25cc00109b1 0x6c12944978002 0x9e21980268037 0x124a000c00100e1)) (q (w 0x1744da40718e02 0x9ac38e87c684a7 0x9bc3b44433921a 0x8442a681c50b62) (w 0x89c007861b0566 0x22c308827308fe 0x18401a812d054a 0x394071804b00b2)))) (q (q (q (w 0x10cc20a801504a6 0xd6129828906aa 0x1db202cc2530511 0x14241528253006a) (w 0x160415c403580b2 0x19540e6813880b3 0x168432a406190b2 0x1242096c68b0d1a)) (q (w 0xd5418f4139839a 0xcdc171426f854e 0xbb403a427386d2 0x273c4cd42e38552) (w 0xb8c1538351067a 0x12218fc0b901c6 0x364070817d006e 0x211c32c404981ae))) (q (q (w 0x2ac4ba84fb058e 0x64045808d0092 0x1e8c2b283410686 0x111c009822b0622) (w 0xd5c1a8833d0cd2 0x183c32f82a70662 0x173c18f865d0c9a 0x1e5414040198bde)) (q (w 0x4c024c48312ba 0x37a046c08b013e 0x34c33080d7876a 0x5040098483063a) (w 0x84011802f0366 0x230c33280e700ba 0x23400c87830cb2 0x193418f865d12ea))))))) (q (q (q (q (q (q (w 0x6417185ef0b9e 0xeea00cc5cf0bde 0x173c00c838b02d6 0x132424e85f88033) (w 0x173c32a88c904fa 0x3661648462811b 0x198a070c1c502e1 0x19ac09586bd0822)) (q (w 0x16b42cf8589011a 0x230c19b81708257 0x7bc22b812b0cca 0x16b400c808d0cd6) (w 0xdec21586608257 0x103c31b8053154e 0x13f44cd80ab0492 0xacc13b88dd0a9a))) (q (q (w 0x2b2432c833d066e 0x103446180130e72 0x6432689270612 0x265c10782690ca6) (w 0x1974253829704be 0x23433585cf063e 0x8da00cc5ef0caa 0xfac2f488930aaa)) (q (w 0xdcc35e84110cc6 0x167c2d6812b06ea 0x195c307865f0b12 0xc7c32e84a70caa) (w 0x4c4046866b0b9e 0x26d2095c5ef0cd2 0xb8c29e89750096 0x104439c8351082e)))) (q (q (q (w 0x4ac33087e70496 0x19a400c86650b1a 0x87c10786530596 0xa6412f899704d2) (w 0x129c32a864d052e 0x173c2f7831f0cba 0x198200cc08d0cd6 0x19a43268025082e)) (q (w 0x23433580a50cb2 0x104401286608257 0x194c31b812b0cc6 0x1f3c4cb82690376) (w 0x1974253864d0cd2 0x19ac2e785ef063e 0x140c33281ab011a 0x1982012c6550032))) (q (q (w 0x29409d86630822 0x6ec3298637003a 0xb8c196897f016e 0xd5c325801301ba) (w 0x140c332802506aa 0xc7c32e84a70032 0x19ac32685ef0caa 0xe200cc5cf011a)) (q (w 0x265400ec1f713f2 0x6408385cf04ea 0x2e43a540198caa 0x101c20c802e804b) (w 0x23613482588073 0x109206ec05307e5 0x4240f6412b8156 0x5e60bc83b28213))))) (q (q (q (q (w 0x5f61dd81df0481 0xbd41cf80df0d15 0x1e9c2a683b500e2 0xb413b82b301a6) (w 0x7de31d841f1112 0x7d444b80cb0281 0x8ae00f80210442 0x28141e78411096d)) (q (w 0x1f9c49e858904e2 0xb1429f82f3028a 0x32c34a882706de 0x7dc1dd80cd0946) (w 0x12c01682210456 0x22240108023003e 0x1f34504863b083e 0x7c2a0817c83ef))) (q (q (w 0x5ec43480d282fb 0xd341b687490f3e 0x8c001802d0196 0xfcc34581df0042) (w 0x2224025865502fa 0xe504863b083e 0x16c43ad82290571 0x77c34680030d12)) (q (w 0x19543e6804b005a 0x35c069400382fa 0xfcc3458003090a 0x12c016865502fa) (w 0x107c44480210046 0x86a001ca090c76 0x7c010800303ee 0x7a41f483b08007)))) (q (q (q (w 0x92c3458589004e 0x1a1c0fa83bb0276 0xb426e845101aa 0x1a32011c7d505de) (w 0x7a417983d30822 0x1e9c2c4854d031e 0xb413b824b0566 0x9e31d841f1112)) (q (w 0x9a069c4110ca1 0x8c32a80d30452 0xfc01e841f1112 0x282431d80030eda) (w 0x1942013c04b0f9a 0x11cc4d586930896 0x2bc1db808b04ba 0x4541f986870892))) (q (q (w 0x9c345848908ee 0xf444480230caa 0xc3b687d5007e 0x28243e6863b05de) (w 0xe025802d083e 0x8e19083af0719 0x1342013c45701c1 0x12436a86d3044e)) (q (w 0xa02016c3bb0122 0x32430a40af8b32 0x7f43b740d3818a 0xeec02440d5852a) (w 0x386134829681af 0x5a20bec3470565 0x7342ac41f5838a 0x9dc0af89a283ef)))))) (q (q (q (q (q (w 0xa9c461415f87c6 0x86e0488afa83fb 0x8a612f80ab0935 0x7b2092c12505e9) (w 0xa8414e8543029a 0x19bc03583cd0966 0xa84257884c83db 0x2be25780af053e)) (q (w 0xa74115c05305ed 0x4541d485770a9a 0x122414d82a10c7a 0x1a5a11bc40b0d3a) (w 0x8de2078237081a 0x926150829b0a6d 0x96614e829b0455 0x21941ea83e90989))) (q (q (w 0xa740df82590a8e 0x92212cc6970542 0x1a7c208869d0912 0x15244328895117e) (w 0x1a84150829d0a8e 0x129402c4271846e 0x1a7434f8489117e 0xa8414e84170826)) (q (w 0x16611b86a1051a 0x9c402c822b0d2d 0x8aa02cc29d0536 0xa7e15c82718eb6) (w 0x1a0c02c81670d4d 0x29435340598c7a 0x19bc208869f04b2 0x121423f86a505de)))) (q (q (q (w 0x1a8402c84d5036e 0xa7a12cc63d046e 0xa7414d869b096a 0x15dc2a6822a853f) (w 0x8c0bb869d0492 0x7fc14e829b053e 0x1a7c337863d051a 0x2bc02c825903da)) (q (w 0x19bc31e828d04b2 0xa6c216417780b2 0x156a115c6990916 0xa6c0bb822b04e2) (w 0x1a7a0bbc63d053a 0x1a5c02c81ed0826 0xd5434c405982ee 0x1640bbc48b00b6))) (q (q (w 0x8aa0f6c41b00b3 0x2f435288fd0fe6 0x8dc35082a10536 0x2be03580ae8457) (w 0xa6c15c875b05e1 0x1ac0f68697053a 0x926081818680d7 0x12cc25a869b0456)) (q (w 0x1a7433780af00d6 0xa6c2a682f080d7 0x2be0f68697053a 0x22fc34f841500b1) (w 0x8dc35082a1053a 0x1a0a057c0af0b06 0x1ac05786a701b6 0x106402c406b80b2))))) (q (q (q (q (w 0x1a0a02cc17700d6 0x16602c8657002a 0x10ba035c19b0d0d 0x2be1dd84a3056e) (w 0x2bc25180e30c11 0x36e00a8694815f 0x60c23941778946 0xadc1dd8177085e)) (q (w 0x5de25183bb085e 0x2bc04f80990ed5 0x10bc0bb81610c12 0x3da057c4a3019a) (w 0xd3c04082bd0086 0xcec0ad8103071a 0x20600a868e8087 0x180a0adc3b703ad))) (q (q (w 0x20fc3614161818a 0xdb20bbc1610906 0x5de0b0817703b6 0x60e0ed816106d9) (w 0x269c0cdc0e30c05 0x76e0b080050012 0x66e03f81610335 0xae43be812f0d1d)) (q (w 0xf1412f818304c6 0x5840cd82d70dda 0x180c094802f02ee 0x2a3c0408665039a) (w 0x66c16b8183005e 0x4be094867b02c2 0x180c09781610e9d 0x2060408664825f)))) (q (q (q (w 0x178409781db0181 0x22f430140c18d1e 0x9a42f0412f83b6 0x180a097c12f0d1e) (w 0x27a4006419b906e 0x844347821f052a 0x5dc0b080e30116 0x66c33281cd0352)) (q (w 0x180c0c1812f0cf6 0x392006c5e10252 0x24002812f80c6 0x3430180c102c2) (w 0x1acc2d886ec801b 0xacc2a681248183 0x65c2f041258252 0xb3c283810882c3))) (q (q (w 0x6b437684ef1086 0x44c086818f0822 0x71c57b8495022a 0x18b454682090416) (w 0x14b43d386650db6 0x16409484b504ee 0x89c32586f68213 0x394017804b0212)) (q (w 0x122c00686cf095a 0x25c33280990d86 0x4a40b0808b00f6 0xd0c187812480f7) (w 0x1e8c35986db0c5a 0x4a436784b50566 0x1b0c0ce80e50096 0x1ec0068067135e)))))))) (q (q (q (q (q (q (q (w 0x1b0a006c1ff0166 0x204006848b135e 0xc9c1bb823c801b 0x3600685e080cf) (w 0x1ee09481150435 0x27ac03e88f70d1d 0x3433d80c30bc2 0x205c0b382dc801b)) (q (w 0x2ce09481908103 0x632084c129031d 0x4a410541138252 0x5860948206824b) (w 0x13420bbc1290419 0x4a410841838252 0x63e0948230831b 0x96a0c8c1290495))) (q (q (w 0x4a413b41978252 0x67609482808337 0xaca0d4c129055d 0x4a415c41ad8252) (w 0x76e02c84f2838f 0x7ea0f6c05909d1 0x4a418e41fb80b2 0xbe094802e840f)) (q (w 0xc92104c1290a45 0x4a41bc420b8252 0x8460948360841b 0x210a115c1290ac1) (w 0x16457b423180b2 0x8f609483e2846f 0xe82125c1290b19 0x1643bf42598252)))) (q (q (q (w 0x9c6094844284b7 0x193a13bc129089d 0x4a40a942818252 0x8b6094822c82a7) (w 0x11b2146c12907ed 0x4a4087429b8252 0x4ee094813a821f 0x24a0ccc1290331)) (q (w 0x16424f40938252 0x4a402c8184853b 0xa7e0948458830b 0x1192018c1290061) (w 0x12aa02cc0590252 0x4a425c42a18252 0x17e094805e855f 0x1c2000c1290001))) (q (q (w 0x4a40af40718252 0xe6094803882bf 0x20ca0bec12902f9 0x4a401642b38252) (w 0x86e094821a805b 0x1aa024c1290091 0x4a406b406b8252 0x180c0ea85e081af)) (q (w 0x65c013818c8253 0xade045834b004f 0x285a094c1290d1d 0x121c14940a38146) (w 0xae623d8ae88527 0x10b2049c48b0125 0x11f410d42c588fa 0x35e1ad80d68437))))) (q (q (q (q (w 0xbe2163c0150ab9 0x121409c42cb802a 0x1ee23d807a8273 0xb4a15ac0150569) (w 0x20ac10242cf8a52 0xb4e2948404840b 0x1bfa16bc01505fd 0x12040c842dd9126)) (q (w 0x10d432342f78776 0x2440cc818d035a 0xb340a842f9844e 0xb3611386b682a3) (w 0xb120f6c1ed09dd 0x192433242ff874e 0xdac13585d0861f 0xc762ec83c3096a))) (q (q (w 0x12144e180a902ed 0xf440c640a9839a 0xc8624281cd084a 0x44a192c6050bd9) (w 0x4540a681b30f4e 0x17742ef85e10336 0x105c209840d036e 0x1641aa805a8227)) (q (w 0x176c08985d500a6 0x174425a80e70116 0x2d401d80c90bb2 0xee00a80190156) (w 0x176411384b5056d 0xb8c02d85e50ba2 0x38c0fc835106aa 0x6401d80e5007e)))) (q (q (q (w 0xd542f2403f802a 0x7340c682270193 0x6424285d1095e 0xd4403a4113802a) (w 0x38c045803f0226 0xee01d80e5006e 0x177a01fc2270495 0xfcc05285dd0822)) (q (w 0x14c0d984010bce 0xc7422b81988227 0x7e62f28255098a 0x73413783c50bbd) (w 0xbac12f811303f2 0x2204392805b02da 0x292c2ea818106aa 0x174400a8019083e))) (q (q (w 0x249c2f041138f16 0x117c12d41138226 0x1a040fcc67b08c2 0x12c05980eb053a) (w 0xfc40d580fd136a 0x6442c481810532 0x3ae30e819b0f4e 0xfec0a3814b0461)) (q (w 0x91e0cd84fd048e 0x1a043098adb03f1 0x4c407e8011048e 0xe440cc80eb0476) (w 0x6040b6825f002a 0x18740c8859f0b12 0x4c412340eb80b6 0x19fc36f8a770022)))))) (q (q (q (q (q (w 0x9e430e80eb0b52 0x2ac12f827d04ea 0x16c0fe82e302da 0xd441aa8881063e) (w 0x44c4d78181002a 0x4600a80190076 0x6cc0cc84610309 0x129c23f83730b92)) (q (w 0x17240d9825a8077 0xec0f7846108be 0x129c0c885ad0b12 0x176400a801908fe) (w 0x9ac2f385e104be 0x604246816d04d2 0x1e4097403b8022 0x155c493803a80f3))) (q (q (w 0x18a01dc0c90022 0x9a4218878b0056 0x60401d898d016e 0x6ac11540118022) (w 0x8ec31a88df0532 0x40407e83e70bda 0x94c2ce80f901ea 0x16c0fe82eb05ce)) (q (w 0x26bc00a83551102 0x1782015c6210982 0x7ec0f440318062 0xefc1de80ef08be) (w 0x9c40c681990b12 0x1a400581eb0322 0x642f2822700b6 0xbea005c5e1002a)))) (q (q (q (w 0x6e4115800b082a 0xb5c27c81ab0376 0x5400c805b0bce 0x22c07284ff0bc2) (w 0xc8415b400b81ce 0x27c0058415042e 0x39407380ab0116 0x89c02d80350ba2)) (q (w 0x6401583550bca 0xc24008802f002a 0x115c262400b9102 0x5420a82170332) (w 0x67c16b403b806a 0x1794175800b0076 0x6401583551102 0x440178035002a))) (q (q (w 0x6ec00e8a008017 0x463108297052a 0x17fc2fd8039150d 0x854301824b009e) (w 0x60c27e8581124e 0x16c10f819b038e 0x6ec10782990c0e 0x9f413a85f11482)) (q (w 0x97c134875914b2 0x171c3c585f70022 0x4600580150032 0x7623487090249) (w 0xbcc2ff83d3150d 0x17dc125810903d2 0x15343d38603133e 0x6440d6819b0b12))))) (q (q (q (q (w 0xe6113847f13ca 0x5411980290785 0x9542fd403b86aa 0xec30480af094e) (w 0x220417386070072 0x171c3c5892706aa 0x640058011005e 0xc42f3400b802a)) (q (w 0x3e407b83288023 0xe61fe86c08063 0x10a01dc475069d 0x9c434940438822) (w 0x37c1aa83b5065e 0x6424280e70042 0x13e04f82bd0016 0x38c10e824f0361))) (q (q (w 0xec0278127057e 0x13e15e809f000a 0x2dc49380030bc1 0x1400580e701c6) (w 0x16dc3464069813e 0x12c3e6866d0d12 0x174493802f1112 0x27c002800b01ce)) (q (w 0x40c20880c980d2 0x13c04f82bd069e 0x2bc0d280cc809f 0xaf402780430076) (w 0xeea021c09f000a 0x10da027c0af034a 0x249c4448109028a 0x12c027819b0f4e)))) (q (q (q (w 0x28a027c00b1102 0x12c04f814f03a2 0x33402e802f0042 0x27c49388890a82) (w 0x13c066819b0f4e 0xd54214805d005e 0x39c0a080430016 0xfcc3454021813e)) (q (w 0xf9a027c0190b5e 0x4240bd80c9028a 0x39c293804b11b2 0x10c0cd87a7009e) (w 0x95403482c105d6 0xbc444830b05ce 0x8404f878b124e 0x2264141404f8016))) (q (q (w 0x1d4c1aa88d5098a 0x38c46c813d03ce 0x645b380e70a4e 0x292c021804f036e) (w 0x95403482eb05da 0x1e2c493830b05ce 0x27ec010800b013e 0x2c2f94021813e)) (q (w 0x1db2010c0210087 0x174a027c0210016 0xc7c2e940698016 0xdc400580e30142) (w 0x13a005c0210016 0x249c2804021935e 0x1edc2868037009f 0x1a40108037816a))))))) (q (w 0x7140c640218086 0xc608080308087 0xee2034c3f90425 0xba051c73302ce) (w 0x7140e540af82aa 0x32608a843f02ee 0x196432e82070cc1 0xb6016801881bf)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4501537037571139952710),(1,7084391984855759577201),(3,98967590600839),(5,14698602655),(6,131952066846832),(7,1053922586415644778),(8,1135043461646614643),(9,1753174),(10,1581239),(11,11585037196439035723823),(12,1490998),(13,1040432130579161202),(14,2393579365805980731013944823824406),(16,215),(17,8338914727845095194738),(18,14698143901),(19,519971693202001514917123252246),(20,16980303987),(21,7932969242641128726583),(22,9298276025716184080471),(23,1425454),(24,9298275986130812846194),(25,427414925729817454208058675220165660360744),(26,118210050777247),(27,118208171581579),(28,7121280980950302679199),(29,8043748798918967836787),(31,549505682576826423),(32,139100771770541),(33,6604483882417503264790),(34,91282754682809839562121230),(35,1121499123834839191),(36,549502382565416982),(38,7600927850414807048207),(39,7933027780640057278604),(42,36876037883342183842832395),(44,32070100144466815531399702016981909518),(45,16643973175),(47,74962034874184202285867022),(48,70730646814520904912887867),(51,76472896883739457244954738),(52,1139547610694656114),(53,70730204191755526925606938),(54,235308374245494),(55,102816619053134),(56,11142698207314119540750),(57,11142315349115366932527),(58,954850542714306700),(59,128655411011707),(60,7933027788886528704650),(61,11437526317885521584175),(64,1080983770289365104),(65,8338910223695779127410),(67,1053959972763656298),(68,1117024661936767023),(70,869297542957056114),(71,1932160246538231830),(73,11437373171306787553299),(77,9187347838004714782877),(81,128657491763323),(82,4612194984014454939695),(84,1396179110363324454),(86,747786513489713465412932730927),(87,102815948431406),(88,896306371617738378730550288463),(89,1360113478899384334),(93,136904768463029),(94,16711630971),(96,100954161428932486692036622),(100,59489240650537099651588922201820487702),(102,15704481907),(103,120409073770635),(104,1121499123901980838),(105,8080511661237051899962),(106,9298262501173675622556),(107,63228026216470),(108,34156139382768388658298894),(109,16912932988),(110,4501469468181150433327),(111,69521278336098901424791606),(112,106115422879901),(118,70729097265501268822294642),(121,1499294),(122,94018043199622),(125,1135033562417815654),(126,92918531571846),(127,95117554827398),(130,9150666053128802877545),(132,1360113478899417102),(135,6937153602757901265955672476475414),(140,12953452605),(141,76170813119880326979903527),(145,916146359718113035517862764594),(146,11437512781245968597014),(148,16107659376),(149,698121168188039223),(150,886435798775146797732618633263),(154,842273747645841542),(155,48059302853181891257163791),(156,36876480731300742438445082),(157,549495785227149326),(160,981902925864427635),(161,139104932561010),(167,6125867125761287662359525789655054),(168,109412288162616966941990923),(169,549495785227149334),(171,819742553758810166),(172,139104664379507),(173,13872496543863264829496),(175,569514684466149426715318149162),(176,11437512781245968695334),(177,1135020364050161742),(178,1053937981860438154),(179,16980123835),(180,134155586650226),(181,14698373277),(183,1080977167783157775),(184,134154512908402),(186,1099002567986659442),(187,11437512780695877238806),(188,8634121188616502034547),(190,4501537026575419621398),(191,119859251175547),(193,68727597850680),(195,129207314866386),(197,139103925969053),(198,4501537009531177287702),(199,549505680831602738),(200,27716960374),(201,134705409843314),(202,117659959279639),(203,549505682912477240),(204,67078330417207),(205,28992028790),(206,28186722422),(209,102265185591411),(210,139103993290967),(211,13355924648408021327914),(212,27918286966),(214,28723593334),(219,15436013623),(222,819754100241612915),(223,139104933027954),(227,28455157878),(228,1974491),(231,7084373970457250087050),(233,9335174017465378676850),(234,106115422740637),(235,1693419988264484920),(236,120410819158130),(237,1841990940500246534),(238,102816619585650),(239,1058451475146006642),(240,102816350888050),(241,837769598330101906),(242,9298276030114432434290),(244,202317723697200),(246,247603725516224686323537100806),(249,202317723664432),(250,134155586125875),(251,111830250545370408382062647),(256,1017928977057505394),(257,102816619323506),(258,113648177664750485859344440),(260,563014832191529064),(261,517972787932479526),(262,544992735355396134),(263,136902151110825),(264,440744437271403397362414485530),(267,1139539361068925051),(269,1396182410777255974),(272,842273746773524594),(274,950361788171845811),(276,57127464016958111372238895),(277,563014832191529008),(278,4612217506962676211772),(280,247605841542286926641138581510),(281,9335169500119708369053),(283,30225322453892447301099559),(286,4501537005132593840166),(287,1139542662825287794),(288,128657491755131),(290,1139534964968824946),(292,129207314866290),(293,549505682576826424),(294,136355549724878),(297,118209245339783),(298,120410953302130),(300,4501514517924540964911),(304,7896134311185476739226),(305,945869731537051763),(313,120410886193267),(315,4169432561411038691342),(319,139100368904306),(320,91282754872004453815599118),(322,1504261105521385519),(323,76169411027718040785748122),(324,102815008776326),(325,11437814574651831443511),(326,227057540710507),(327,124258908258418),(328,138553096126587),(329,1540287703248683087),(333,481941791085092943),(334,2474746155720134506863633103118362),(335,9298239963929521250408),(336,235303877918827),(337,1053955569616281615),(338,118210050646163),(342,297137346941367964621597106216),(343,1360510173384383140847044703991299177045082146),(345,11142315338119445266446),(346,1116993322700849286),(348,13872496542763753201720),(349,13893034107),(352,119859653853307),(353,1139547609620996210),(354,1540297598853234743),(355,106115355795602),(357,963876433800839302),(358,1117005962520502327),(359,103371644007166290231484498),(360,120410953343179),(361,12618608874393025790031),(362,7932942225441410867314),(363,9298276011972557668508),(364,139103926083698),(365,120410617774219),(366,111230473680517719556710448),(367,579422134970316159343226077299),(369,116558904139930),(370,101167351980167),(376,183623744045126),(378,183623744012302),(379,227063781810279),(380,4501550554418946695223),(382,9003029041347177382002),(383,846823530906807067739085791287),(384,15200986377993126289512),(385,1053968769527734371),(386,118211392823431),(391,8855274924974552252467),(393,14631461015),(395,109411771653779054783848495),(396,1058466323318284403),(397,119859250684024),(399,120408738357405),(401,1121520564580032626),(402,1139547058120106141),(403,1139547610090455154),(407,136352328237113),(410,842273745968218226),(412,842274297670320242),(413,128657491943547),(415,1139547610761625714),(417,1540295949585891350),(418,1540295949585793046),(420,856730678146176996341057290266),(425,16711868620),(430,940906974040123966614305194044),(431,1135033564565299302),(433,136902151151773),(434,136902151209131),(435,70729060313450380912541810),(437,136352395395252),(445,1504258906229694478),(447,1693419988130127928),(448,1058448728715944075),(449,194621209395299),(450,9298280536463375671411),(451,8338770595064497520754),(452,15705358563),(454,120410952908914),(456,206716307161189),(457,8080516178032161185927),(459,138554908246131),(460,1035945575865385031),(462,76170813065839330475040839),(476,138554170359931),(477,14630740083),(480,6862977012776253407290),(481,139101174407282),(483,7896026205549476241487),(484,8634098644228005576842),(485,13355929156955920621615),(492,8338910223695174844530),(493,71031291804385585078034547),(494,15906685155),(498,4501469454986473979918),(502,15772156006),(505,4501469454986541129742),(506,128655746875515),(509,4501537011730468913178),(511,16980582641),(513,136902151102633),(515,896306371543924372040243961903),(528,126458199466099),(531,109412398870107956041179215),(535,138550948356211),(539,129206374973555),(540,7505115550093174195750185911320626),(541,1139547610090717298),(543,108202661326189092844003375),(546,1540347078956998678),(548,8855301903688946540582),(550,76473745650164368942637170),(553,8043744285425212391538),(554,6936818044912748806259),(563,227057070923835),(565,70730646931632092510543886),(567,139104932561077),(568,1657456614871728176),(569,6899902032168378056819),(571,4169428079254035685423),(572,9150553421901131235448),(583,7505085835300621971024521898885170),(587,4169432578455012507662),(588,869297544567799922),(589,36876591411765734720004122),(600,13208413754460270542886),(606,13577884607722304659503),(608,96217939026059),(622,968376736504078470),(627,136355213402167),(629,1859759),(634,62266321312731439733334087),(635,15503646766),(638,3547451),(646,87421711663243),(647,16174211127),(659,8486326530506415587471),(662,3547447),(663,98967590625448),(678,3514703),(683,14698373279),(684,13651153631026661179442),(689,3416411),(691,1035908187906162790),(698,76473229078273864857125019),(704,3481963),(715,3416435),(716,3449203),(717,120410080764063),(718,1080944184179867760),(721,828762946549137542),(724,1116972981198831736),(725,16711901299),(727,113262582947855),(728,1504261105521385486),(731,32342123337929554938683406),(733,1080990361251618863),(738,59487983428382150590640564383324520527),(741,98967590600860),(781,927821796849270862),(782,138553096355963),(783,14698143891),(784,106114617548957),(787,136902151200949),(794,1135006073687965820),(799,2040049),(800,91277847448039477437923375),(803,1932109117167124502),(805,2040015),(813,126458199982199),(819,105565330792471),(825,15704973435),(863,136355549864150),(897,120408268595339),(898,963870386486984850),(904,1053962721878720659),(916,1135039059975954544),(922,136354878636151),(925,136354878374007),(926,11142315338119512449038),(932,8633918497494601515146),(933,1794202),(937,981886983818403975),(938,1053958323832209555),(939,9150639005139001606187),(941,3481935),(943,3449143),(946,119859250970747),(948,981864992377716826),(949,1134987379708313724),(950,105562915291270),(955,16980123821),(958,3481903),(962,14228652110),(966,16644751565),(968,108202698242195238399959087),(970,3449175),(971,3383639),(973,1728719),(975,117660630564983),(976,117659959279735),(977,3514711),(979,3547439),(980,12953493680),(987,113810125070475),(988,113812004135051),(997,986391133402873998),(1000,842269348257251467),(1002,864793943463911558),(1004,136352328237175),(1006,132504104689837),(1020,8486484121853924925523),(1035,1135039062123438192),(1036,9298240005716868702286),(1037,8486484158686758821927),(1048,1080962878159519856),(1056,105565599522931),(1068,126456051982451),(1070,16980476085),(1074,3416427),(1088,1761484),(1092,131954280636463),(1097,1657393389933256752),(1098,3449191),(1107,16980476117),(1112,138554170097787),(1113,139104597442794),(1114,6973675491067398676618),(1118,986391685037965471),(1120,2040012),(1121,1974484),(1124,139101174431901),(1135,1053941280395296874),(1136,1022417731398590602),(1149,1053937981860438159),(1152,1139535513248047272),(1157,129207314825421),(1171,1974487),(1187,824252750724522122),(1189,128655343992955),(1219,119861130453138),(1222,102815008792718),(1231,131951998935087),(1234,120410952949907),(1235,98416425255046),(1242,118208171458695),(1249,11437499272096421175334),(1255,117659959222411),(1265,139104597401805),(1266,113260301246479),(1272,7121253958802984001682),(1275,986391134678106271),(1277,96217938968711),(1282,105565197271208),(1284,864787346394071183),(1299,7932924197847889428614),(1301,1121502422503882887),(1308,9150688559029829476539),(1312,138550948642939),(1317,16107872462),(1330,12655335695821208166504),(1333,106115557032094),(1334,100615985537171),(1349,9187577554575019221164),(1350,11437499272096421175318),(1353,927840490828922958),(1362,128655343706227),(1365,1035926881885814886),(1366,1117021357562339383),(1368,9150620988537844391975),(1376,8634112112688173015079),(1380,16645005526),(1383,37783396502000237560561704),(1389,1080966169043017775),(1393,1080977165501472815),(1408,981883686357368922),(1426,981897980947685454),(1457,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xba047c08f004d 0x28c12040eb882a 0x35c08786aa81df 0x674048879501af) (w 0x54a06fc3bb01be 0x9ec0a140f78122 0x40612f812a81f3 0x6a42cb830f091d)) (q (w 0x15ba066c0cd0842 0x1aaa081c38303b6 0xe4436f410f82c6 0x49e20c802e8227) (w 0x22ca095c24302ed 0x952097c1c902b2 0xfbc1eb413d85a2 0x7cc37641438292))) (q (q (w 0x103c0174149820a 0x278c0c9857482ab 0x19fc25486fe82c7 0x58e0b1890a82db) (w 0x237c58080011525 0x5ee03483528003 0x40a0c2c2171161 0x4ac1f240f181e2)) (q (w 0xf840ba4103822a 0xb6c1b488b50257 0xd6426484c503b2 0x5d63c6874b1592) (w 0x1abc35b82cd02b5 0x9fc119415b8d66 0x89c0eb4193802a 0x45410d867e833f)))) (q (q (q (w 0x19ec01f867e8363 0xa2c14a41bb8cee 0x5c055825f01c6 0x38a00bc1cd0272) (w 0x87c04582950202 0x4060e689c302ee 0xc9c21d8085058d 0x3941148296810b)) (q (w 0xacc11e804b0356 0x4e60a6819b0f4e 0x72623c89fb0b51 0x4020a0c1411369) (w 0x14b400a86751036 0x72e24283bb0336 0x26941e0825301a5 0x157c296807a81a7))) (q (q (w 0x2404226820e83a3 0x75e04283dd067e 0x3c404a80c902f9 0xac421f80550126) (w 0x66c29683cd022a 0x2a2a0ecc19d112a 0x6fc0eb83ab01f2 0xf1c2ff4085810a)) (q (w 0x3e600a894b0bee 0x2ca0ebc1150271 0x177402981b3022a 0x10ea059c5d50bc2) (w 0xc6a0edc327044a 0x464019419f833e 0x116c08a81110356 0x89c10289c308e2))))) (q (q (q (q (w 0x16242cf852d09fa 0x68c0e684670336 0xf342f885fd036e 0x181c30185ff076e) (w 0x44612481748067 0x89c08887650495 0x180c2ff80330326 0xedc18040338c0e)) (q (w 0x17fc00a81850322 0x180c3038033036e 0x44619288c88067 0x56426283df04e5) (w 0x167c169815a8233 0x72c188801505ee 0x6dc1dd81ad0f46 0x56417c86e882b3))) (q (q (w 0x104c01781190776 0x6dc0148013082a 0x6642f241198066 0x6cc029827682b3) (w 0x68e1db820c82eb 0x229c19b812b06d1 0x58c0f182a91592 0xf0c3a58777018a)) (q (w 0x12c417f40c5802a 0x105401781150bca 0x167c44a815b0562 0x6b40c8819d0f46) (w 0x67a095c013036e 0xb141db87970b3e 0x204592831b0562 0x4ae00981b70256)))) (q (q (q (w 0x4020b1c12f05b1 0x13f429680171582 0x6140cfc1bb0336 0xcc20d802f036e) (w 0x67a0e5c2d9002a 0xc44169419f836e 0x4c066815b0b8a 0x6b43d1812f0052)) (q (w 0x67444a81910b3e 0x72c0db8015030a 0x4e415182808053 0x1bc2066c19b0f4e) (w 0x1e3415441e3858a 0x267c4f283f283cf 0x17fc32581eb81d6 0xc6403441ef817a))) (q (q (w 0xe2034c1a50616 0xfe421b885d082a 0x74c0f784130616 0xe6209835500d2) (w 0x4c0db801501bd 0x192c1aa8085025e 0x104c0f540398072 0x962034c5ff1482)) (q (w 0x19c401781a5876e 0x19ec06986770cfe 0xc340c340d3885e 0x45455886eb0ab2) (w 0x7340808415005e 0x66c296801501a6 0x6dc217819d0b32 0x1e420c3c0690826)))))) (q (q (q (q (q (w 0x19dc33f8671076e 0x63c55841d38cf6 0xbc0e981cd0202 0x540c38013082a) (w 0x67444a819b0a5a 0x1a420981b7085e 0x74e1db81f2830f 0x6ac2f281eb85fe)) (q (w 0x1e8c009802505ae 0x6dc0c88589035a 0x1a420981870492 0x1ca453282c4830f) (w 0x6442c481d283f3 0x1fe40fb86ea83a7 0x1bb20fbc6770dd2 0x45409c86f103a6))) (q (q (w 0x17fc01f860683f7 0xfe00a81850c06 0x1bb408281af055d 0x4e40fd86290de2) (w 0x16ec1154105822a 0x41437286e30dd6 0xbc0cf81bb0226 0x6442cf803f0836)) (q (w 0xfe0db8015030a 0x181c30083b7053d 0x332082c6030bfe 0x8240074113822a) (w 0x72412983b70ed6 0x73401784390e06 0x8c4d280d3033e 0x4140ce85990712)))) (q (q (q (w 0x6dc00a8185007e 0x1bdc11586fe8047 0x9416b81ab03d6 0x4c0ad82b103c6) (w 0x16240d687a30046 0xfc08281910b3e 0x8e0db8015030a 0x414011831f0bb9)) (q (w 0x1a02011c1b7002a 0x13042f040d38412 0xb720cfc00d0b3a 0x6ac0a4819f03a6) (w 0x1624129802b05ae 0x540c281050322 0x44c017402b836e 0xfc08281bb0056))) (q (q (w 0xae00a8185036e 0x8ac1df81b5159d 0x1bac1808199084e 0x1ba436586af0dc6) (w 0x21940c8802b0dca 0x540c2803f0352 0x932011c023036e 0x372011c023007e)) (q (w 0x404015c67115b6 0x14b420a802f022a 0x6dc05e84130336 0x244092403f83de) (w 0x2ac029805881bb 0x98401780910293 0x8c20cfc4150026 0x51c0a580510446))))) (q (q (q (q (w 0x57c1f9812502ee 0x7643568ae30122 0x45401583550026 0x5401f8415005e) (w 0x2f4209819b0a5a 0xd540cf402b836e 0xac33b86d70d5e 0x2f40db81ef0826)) (q (w 0xa5c1078a6a8057 0x1804301822b0356 0xfe0db802b0c12 0x352028c015063d) (w 0x187c1638169093a 0xac02885ab0712 0x4542ee40d5807e 0x109c1cd82f0828f))) (q (q (w 0x19c433c80d30592 0x34e33d86810cea 0x100c1b186210001 0xd8c201862109ea) (w 0x3943a982ca8003 0x52c025837a8297 0x44c01780010baa 0x153406983550026)) (q (w 0xac0d48865035a 0x35401f81b7017a 0x100c55540018c96 0x177401783630c42) (w 0x1abc37186eb080e 0x433b86e50d96 0x6a443280d50c96 0x60db80bd0056)))) (q (q (q (w 0x1bc2069c0f70ce1 0x34c0eb807b80f6 0xbc0db819b0a5a 0x249c1e340d3881e) (w 0x6142ff840d0bee 0x89c09240d5802a 0x12c0c480e70116 0x6ac0af814f0eae)) (q (w 0x103c028802f05ae 0x10340cd852d0f4e 0x6dc00a818501aa 0x6c409c807a80a3) (w 0x5540cd852d022a 0x6140db89270026 0x9a03dc0d5002a 0x4c0ca8113888a))) (q (q (w 0x18241138183027a 0x6140d687a302c6 0x267c0564125802a 0x49420c80ad805e) (w 0x6140cd87a70c0e 0x49a092c05b002a 0x153430085b100a6 0x105c2fb85fb035a)) (q (w 0x540c2805b024a 0x47608e802e80a7 0x18a02ec05d005d 0x6040b240638302) (w 0x4f60ae802e824b 0x10720a5c1a1005d 0x106c017414f8302 0x58e0dc802e82bb))))))) (q (q (q (q (q (q (w 0xba0b2c1810385 0x6043aa416989d6 0x60e4f8802e82ef 0xba0c4ca09005d) (w 0x60447d419f8c42 0x6be3e8802e8343 0xd9a0d8c1810e91 0x60429341b58302)) (q (w 0x70e0c087108373 0xba0e4c18116c5 0x60407641d38726 0x75e260802e81db) (w 0x1c20f1c18104c1 0xd401740718302 0x7ae4fd802e806b 0xba03cc18100f1))) (q (q (w 0x604056402f8806 0x6060108012815b 0x122c080811503ed 0x15c081805883df) (w 0x10fc1c780f1012a 0x24c0ce889500aa 0x122c0cd852d022a 0x16640cd852d03de)) (q (w 0x156245861d033a 0x1cf202bc5bb02bd 0x84382404d809a 0x103420b81ca80b3) (w 0x8a049c4130c96 0x24c20b840d0002 0x102401940938826 0x102403440338822)))) (q (q (q (w 0xe2019c0330822 0x1a601983ff0822 0x1a4208863f007d 0x4ac2ee40338066) (w 0x46406281930126 0x177201fc0210066 0xcc01f8187004a 0x86c11b805680d3)) (q (w 0x15436b86e9031e 0x1a40dd815b01d6 0x6440cd859f0a5a 0x139c1e68093002a) (w 0xce01f81810066 0xe740b683b703f1 0xfc019872901f6 0x10240c084e70126))) (q (q (w 0x18fc01540338822 0xc4404883428057 0x1e8c33a83550026 0xfe05e8485035a) (w 0xae01984110055 0xac014823f03cd 0x4442ee40298042 0x24c01480f901a6)) (q (w 0x8400a802b030a 0x2b3c0cc40298302 0xc5c0d3810d07de 0x1b2c375814d0272) (w 0x19dc37486e30d5e 0x14406a807b02aa 0x6a443280930046 0x54015818500b6))))) (q (q (q (q (w 0xa609380238052 0x7cc15583b502f1 0x1ac437682f50366 0x42c0148137002e) (w 0x6442c480930202 0x13f429681ad0a9a 0x540c2805b0336 0xce015802300a6)) (q (w 0xbac262845702b1 0x614049818b0616 0x8c20580150056 0x19ec56d822a80a3) (w 0x19e402d8055824e 0xac01180510d02 0x5c2019c03300af 0x71422b8343061a))) (q (q (w 0x4c0c7837f0122 0x6b43d181910b3e 0x97c055829c80d3 0xbb40668089009e) (w 0x1b6401480571102 0x16c3788aad00d2 0x24c0198015030a 0x177c015802300a6)) (q (w 0xdc03c40338056 0x97c24d80ab03c6 0x6ac03940378112 0xcc01b85d505ae) (w 0x24c02980570052 0x61402d819b0f4e 0x14401180150056 0xb0a011c0230816)))) (q (q (q (w 0x71c2fd87a1090a 0x27944cf877d0b6e 0x8c00a8185015a 0x17dc01586010be2) (w 0xfa014c1270126 0xac0118085025e 0x1b3404880488067 0xdc00b8126806f)) (q (w 0x4c29684fd0066 0x121409783550336 0x61401c8029010a 0x5e01180150056) (w 0x294017819f0135 0x182430186010b8e 0xac04985f10bee 0x152014c023002e))) (q (q (w 0x19e41aa80130916 0x5c000802b0d02 0x1340b240338046 0x49c0a481e2806f) (w 0xd5400980870122 0x61404986b10db2 0x5c00080150056 0xe601980290046)) (q (w 0xa540d58239006d 0x2ac1fd825f052e 0x1e9c093814d03c6 0xd54009848b0336) (w 0x401480330072 0xac0c28093002e 0x8c31f8023002a 0x17cc000c0150032)))))) (q (q (q (q (q (w 0x58422b81f4802f 0x167c15c89c30047 0xdf40cd852d0322 0x22541db8115074a) (w 0x1a2c347832f033a 0xe64162402983fe 0x249c33380128057 0x92410680128067)) (q (w 0xb044208115076e 0xde000868b0d1e 0x6dc00080290cd9 0x3ac01b840901d6) (w 0x434940298812 0xe3c21e40298052 0x7643424037872a 0x6dc000866d0d16))) (q (q (w 0x19b201cc029017a 0x454054403f8002 0x66c29680010d16 0x3ac01f80bd036e) (w 0x192c014404d8052 0x13401c80ea8053 0x8a014c0290302 0x8e0cd81970a5a)) (q (w 0x48a014c4110051 0xa4000866d039a 0x2a940ce8599025e 0xe601084850052) (w 0xc54099811703d9 0x110422e820b0746 0x1841cc814302a2 0x1a54342868d0606)))) (q (q (q (w 0x22540ff86170d16 0x73401b81a910ca 0x574242819d0b32 0x840c08039007e) (w 0xde0148aa50002 0x4b432084230795 0x1a2c347868d0606 0x1e9c000866d03fe)) (q (w 0x21940ce88950336 0xa455284850352 0x199c0244037806e 0x40c0812f0d12) (w 0x1260148aa503fe 0x30201bc127006d 0x12f434a404d82de 0x6442c480010d1a))) (q (q (w 0xa45528485006e 0x7c423740378092 0x7fc024c32703b6 0x6cc039404f806e) (w 0x1a2c197824a80a3 0x1a3c0ff8693024e 0x14e000802907ea 0x9600080250ba5)) (q (w 0x1b3a02ac6470359 0x49c1c4404d809a 0x13e0298029009e 0x16c2012c025002d) (w 0x94344889300ca 0x16242a6864b0d0a 0x1a3434a8191035a 0x60424580010d1e))))) (q (q (q (q (w 0x14c014804f1162 0x8fc0288784809f 0x1a34347803f006e 0x41fa819b0f4e) (w 0xa402781810916 0xfe2c484bc806f 0x174a028c48b0322 0x14434a40538002)) (q (w 0x434683f5006e 0xde014804f0302 0xe2434581150045 0x7fc0198a8c8047) (w 0xda027c19b0a5a 0x199c0894051924e 0xcbc02780510026 0xfd4349806d0f46))) (q (q (w 0x401481ff0cda 0x122027c0370a1e 0xa40ff83890072 0xe601b840b009e) (w 0x249c34281530025 0xdc0ff803302ba 0xa401c88b10d16 0x10342d740338002)) (q (w 0x1a34345814d07ca 0x22c401b80010cda 0x102c01980290072 0x432a8029806e) (w 0xde02580448067 0x25c3b687b70ba5 0x1a3401b80e7013a 0x1cd40cd87a70cda)))) (q (q (q (w 0x104c2f982bb0042 0x1034019800102ba 0x16da019c64b082e 0x1a1433688890b5e) (w 0xb8a01bc0010066 0xe605c830b054e 0x29b40eb8189039d 0x7aa022c0010ba6)) (q (w 0x75c15a8049813a 0xa6c009404f94da 0x289c3b4861b0ace 0x29b40eb8049001e) (w 0xe7c17a400f8066 0x9241cc404980e2 0x96424b84af07ea 0x1a4c1db88890b5e))) (q (q (w 0x19b434786850d16 0x962028c0330002 0x692024c5af0092 0x1a1434586930582) (w 0x15e01980010d1e 0x1a3c34280490d15 0x1a32024c0330002 0xde0008689006e)) (q (w 0x62028c05100ad 0x14400b8029008a 0x104401c8036808b 0x14601980010ba6) (w 0x6400b804509ee 0xb942d140458052 0xc2c1768075016a 0x3a02bca4b14da)))))))) (q (q (q (q (q (q (q (w 0xa400c800f81d6 0x1d6c3be804880c3 0x2f40c08483038e 0x5c01c8061008a) (w 0x4ec34540498066 0x12c01980010d0a 0x8422980ff0a1a 0x8bc11a80bd0302)) (q (w 0xe40248a6d00ae 0x6402280170066 0xdc00740458052 0x6400b80330072) (w 0x77c073400f8052 0x1240078045013a 0xa400c80170002 0x3c0288126801f))) (q (q (w 0x3e00085d3002e 0xde0d687a301ad 0x11f4036854d0b61 0x1a4c344868d0b5e) (w 0x60401980010d0a 0x1024012817f009e 0x3c0148019002e 0x261c21d400180a6)) (q (w 0x3c31f8000802f 0x2007c2650003 0x32c000402584da 0xce06380008053) (w 0x201cc24f0001 0x2dc0004045817e 0x14606180008093 0x2029c2690001)))) (q (q (q (w 0x974000405784ae 0x1960ee800080c3 0x2034c0af0001 0x9ac000406d827a) (w 0x1ce133800080e3 0x203ac1e10001 0x804000407984a2 0x216110800080f7)) (q (w 0x2043c7dd0001 0x2634000409382ee 0x25e1918000812b 0x204dc7d50001) (w 0x28e400040a5854a 0x2b619c80008153 0x2057c3870001 0x6bc00040b5819e))) (q (q (w 0x2e61448000816f 0x205ec2870001 0x6c400040bf83aa 0x30e0da80008183) (w 0x2062c4550001 0x166c00040c78702 0x3362ab80008197 0x2067c1c30001)) (q (w 0x1bc00040d387b6 0x3560e9800080df 0x2068c0d10001 0xcd40004047808e) (w 0x3c6239800081af 0x207cc8bd0001 0x10400040fb8406 0x3b607680008083))))) (q (q (q (q (w 0x2080c16b0001 0x20c00041038932 0x4360b380008107 0x203bc0770001) (w 0x1374000411185aa 0x45e31380008227 0x208cc9f70001 0xd4000408d811a)) (q (w 0x48e3dc8000806b 0x2001c0030001 0x4d400040e181c2 0x4b63e580008257) (w 0x342000c1290001 0x15a08ec235023a 0x1dc00b412984be 0x34200bc3bb0676))) (q (q (w 0x1a40a5852f045e 0x129c37f4069823a 0x17407440778da6 0x11ac342405d813a) (w 0x5e00b83b881a3 0x1b403489470259 0x11c05b812a823b 0x35408e8119008f)) (q (w 0x1a44a380e8816f 0x434082406980da 0x17cc075873b02aa 0xe40c1829680db) (w 0xd54167801281ab 0x40608085c681d3 0x6541dd815d006d 0x8432d81810202)))) (q (q (q (w 0x17cc0c18298820b 0xc3424e828f00ea 0x1e8c1ab80e905fa 0x25c0808017035a) (w 0x4140ae80eb02d2 0x1b603680210cb6 0x159a04bc0350499 0x1a4a074c61b01ee)) (q (w 0x57404b402b8056 0x18d204bc15500da 0x237c4188a930162 0xa5a058cb011556) (w 0x2c6058807302c6 0x160405880d507b1 0xbc0aa815d038e 0xd432d810d022e))) (q (q (w 0x1b4014801700a2 0xbe04b80eb0712 0x4a058c0cd00d9 0xa3c045865b006e) (w 0x38c02c807d00fe 0x5c0ae806d006a 0x25c07583890162 0x12401785d2802f)) (q (w 0x3cc00bc06d002e 0xde0ae806a805f 0xbc00a804f0ba5 0x1a4030404f802e) (w 0x1a60178017009e 0x13c0178047002d 0x5c017805d00d2 0x11c0558036808f)))))) (q (q (q (q (q (w 0x2dc07583890106 0x540178035009e 0x10a00bc127002e 0xe5c250402f843e) (w 0x71c3be8108806b 0x10e24282f8806f 0x312022c0450391 0x171c029804786ca)) (q (w 0x13e2f98015022e 0x5400c80430301 0x17cc08686090946 0x3c2021c04f0c0e) (w 0xaf401d404f81ea 0x6f408381248077 0x57a02ec0c101e2 0xc3474069828a))) (q (q (w 0x10c069804e8007 0x1ae4d380c0809f 0x27c02880290075 0x33c05a82de8077) (w 0x17401e80f080db 0x340d98036807b 0x5140f18263060e 0x1f400980610906)) (q (w 0x5c02780a500fe 0x39400f804b002a 0xf2006c04301c6 0x39400a80170132) (w 0xde006804301c6 0x29c4e7807d0181 0x5400b800d006e 0x10c07180e5003e)))) (q (q (q (w 0x242048002801b 0x39400f801700c6 0xde006804301c6 0x251c00c83e507d9) (w 0x48c4d38061028a 0xdc3cd8263003e 0x34072804b01c6 0xa01bc0170086)) (q (w 0x38c00f80630012 0x10c00680e5002e 0x2420580d08013 0x5c01b806d0096) (w 0x34010804301ca 0x39400f806a8013 0x10c004812301c6 0x1a3a004c017006e))) (q (q (w 0x1954342868b08ee 0x2402485d2801b 0xec0ab40378086 0x120c42c84850026) (w 0xf608680368077 0x541aa80df0025 0x1c0398046809f 0x2e408b804f070a)) (q (w 0xa401e80150076 0xee02180370012 0xec00a802d0025 0x24014803d006e) (w 0xa405c81410086 0xd92016c0430012 0x3f42e5403b80f2 0x144024803301fe))))) (q (q (q (q (w 0xd2023c0430012 0x1c14c813f022e 0x11c06280731456 0x2401d8117002a) (w 0xb201ac03d006e 0xf401a8011081a 0x2602180090092 0x4634581d10055)) (q (w 0x2814090801b0109 0xa41c6401b804a 0x16bc25383f2804b 0x5ec34486951112) (w 0x242048017004a 0x4a015c4110d16 0x1024208802b001a 0x3632a85f3002e))) (q (q (w 0x16bc06580d90d11 0x13141f482e91112 0x1a3434281bf1182 0xae00b80090d1e) (w 0xac34a828d007d 0x322016c68d002e 0x6740be852d112a 0xffc34a84a50336)) (q (w 0xb4205868b0732 0xd54009879f0cce 0x1a142f9800d0d1a 0x1122006c655002e) (w 0x10443458115076e 0x1954342868f002e 0x4a016c00d0d26 0x102401640118022)))) (q (q (q (w 0x6b42a68284805b 0x5c012833b0d12 0xcaa01ac68d0012 0x33407780270126) (w 0x5c01a8009047e 0x23c15040278d0a 0x199c0138695094a 0x17cc00480350026)) (q (w 0x1f6419786550d0a 0xb4346800d0d26 0xe2412288c2804f 0x8a01ac0090816) (w 0x5c01a8695094a 0x1a3434987d90caa 0x102c00880090816 0xcbc349802d004e))) (q (q (w 0x3600b8655001a 0xa408c894701ad 0x792008c00900ca 0x1408f83c900ce) (w 0x28408980850432 0x174a002c0650222 0x3ec2048003012a 0xeac05740238012)) (q (w 0xa407c80bd0176 0x26c05e402780ca 0x214056809d045e 0x2540138083075a) (w 0x5c015814f0006 0x8c00480fb00ca 0x1122001c63f06aa 0x5c05080850216))))))) (q (q (q (q (q (q (w 0x104434583b70d0a 0x1a4c00484090d1e 0x6e407340238006 0x1044011808311c2) (w 0x19400b80c70022 0x6c07640118012 0x2400b8041029e 0x6e2f9800d0022)) (q (w 0x1a3400d84bd01b5 0x1a1c23e81910b12 0xc3498009000a 0x342f980110ce6) (w 0xc3403d401b802e 0x102c34583890526 0x11f40d687a30036 0x4433980050d0e))) (q (q (w 0x1a1400680030d26 0x682001c5f30012 0x46407c80e502e6 0x4540d140058052) (w 0x1954347868b0d26 0x5c206864b082e 0x2400182ef00de 0x1d402c40038302)) (q (w 0x1600b8029000a 0xc03883c306d5 0x11dc040400d8012 0x78c014835f021e) (w 0x10241aa810d0026 0xc20880170826 0x1dc1db81748023 0xd7c08d810f0102)))) (q (q (q (w 0x9400684130812 0x242088015002e 0x104c0f1400d8006 0x6e00180170052) (w 0xd1418382b1021d 0x14ac1db87a3102e 0x1dc048821b041a 0x4c00d835f0236)) (q (w 0x1044008800d021a 0xc26a8015002e 0x460948210801b 0x196c0e3877d0165) (w 0x1044209840906aa 0xc05f8015002e 0x5c01481e28037 0x8e0018355082e))) (q (q (w 0x3944e7801f0185 0x54004801701c6 0xab435c401f8006 0x15a012c22d03e6) (w 0x92013c295005e 0x115c098820f0356 0x97c0398a8b000e 0xd1402a8333004e)) (q (w 0x6442c48117091a 0xeac245819d0f2a 0x105c2058017009a 0x9624581c70eb6) (w 0x941a4801106b9 0x9c12f803907b2 0x230417085df0122 0x2ac02880b90076))))) (q (q (q (q (w 0x16b42b18023003e 0x4c24581910352 0x102c20b8355021a 0x6c0048003017e) (w 0xe404880268023 0xa4028803b07b2 0xd54009865b003e 0x5400d80110712)) (q (w 0x17a008c0030012 0x7140c682cd044e 0x22c189804b02e2 0x6e02d80e301ca) (w 0x8e36a81b30455 0x16c440c8ae303d1 0x39c02585df0046 0x2a400d80b9013e))) (q (q (w 0x2c1a8808900e2 0x104420584170002 0x6442c480bf002e 0xc00481c70eb6) (w 0x2ca000c01100b6 0x2fc00b84130812 0x16c00181c70efa 0x53a005c0010022)) (q (w 0xb6200dc017124e 0xc1401840238012 0x2c00d81230046 0x4400480a50002) (w 0x2e20586be8003 0x6e00880010499 0xa5c08181ab00d1 0x54004801706d6)))) (q (q (q (w 0x51c06e40238006 0x1c0e08299043e 0x6c0438023001e 0x78c019805101d2) (w 0x4c00b819d0ebe 0x405f805b0016 0x104c000c0030022 0x4e01c83d8800f)) (q (w 0x14c1b28291004d 0x122c08681010b8e 0x840ca80190302 0x7200dc003002a) (w 0xa540d58145043e 0x2400787a90206 0x840ca81810916 0xc00a8019022a))) (q (q (w 0x14c1b585ff002e 0x6c00184110b8e 0x3840228026801f 0x5c2e38053011a) (w 0x640c0848b0012 0x28c00a8021032a 0x3e00780030202 0x5400c800d000d)) (q (w 0x12003c00f0006 0x3c00180150012 0x4c0444005800e 0x7c206838900a2) (w 0x28c00880010016 0x640078007000a 0x5c00180150042 0x12)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  intro h8 h12 h16 h95 h97 h110 h111 h112 h114 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R (R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R u108 (R u104 (R u98 Z1836 98) 104) 108)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1343,Z2794,(R Z3976 u15 15)⟩,⟨(R u65 Z449 65),Z1547,(R u63 Z3029 63),Z4064⟩,⟨(R u82 Z903 82),(R u119 Z1996 119),Z3445,(R u82 Z903 82)⟩,⟨Z1129,Z2511,Z3806,Z1129⟩⟩,⟨⟨(R u65 Z126 65),Z1398,Z2870,Z3997⟩,⟨Z557,(R u34 (R u1 Z1669 1) 34),(R (R Z3119 u123 123) u128 128),Z4095⟩,⟨Z952,Z2096,Z3553,Z952⟩,⟨Z1167,Z2614,Z3860,Z1167⟩⟩,⟨⟨(R u65 Z237 65),Z1452,Z2938,Z4023⟩,⟨Z654,(R (R Z1795 u97 97) u100 100),Z3201,Z4119⟩,⟨(R u82 Z1011 82),(R Z2191 u44 44),Z3641,(R u82 Z1011 82)⟩,⟨Z1226,Z2671,Z3884,Z1226⟩⟩,⟨⟨Z346,Z1507,Z2978,Z4044⟩,⟨(R (R Z772 u80 80) u111 111),Z1905,(R u63 (R Z3247 u55 55) 63),Z4151⟩,⟨Z1069,Z2299,Z3733,Z1069⟩,⟨Z1280,Z2732,(R Z3957 u14 14),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1364,(R u127 (R u119 Z2834 119) 127),(R Z3980 u15 15)⟩,⟨(R (R Z509 u66 66) u76 76),(R u63 Z1566 63),(R u63 Z3036 63),(R Z4069 u32 32)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u112 (R u104 Z2051 104) 112),Z3496,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1141,(R (R Z2537 u97 97) u114 114),Z3826,Z1141⟩⟩,⟨⟨(R u65 Z130 65),(R u12 Z1410 12),(R (R Z2883 u40 40) u55 55),Z4007⟩,⟨(R u16 (R u12 Z571 12) 16),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R u63 Z3128 63),Z4103⟩,⟨Z964,Z2109,Z3577,Z964⟩,⟨(R Z1176 u95 95),(R Z2620 u55 55),Z3866,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1471,Z2958,Z4029⟩,⟨Z659,Z1866,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4123⟩,⟨Z1032,(R u108 Z2198 108),Z3683,Z1032⟩,⟨Z1242,(R (R Z2696 u100 100) u114 114),(R Z3941 u14 14),Z1242⟩⟩,⟨⟨(R u1 Z417 1),Z1529,Z2997,Z4048⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1937 98),Z3317,Z4156⟩,⟨Z1076,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3763,Z1076⟩,⟨Z1286,Z2753,(R Z3961 u15 15),Z1286⟩⟩⟩,⟨⟨⟨Z88,Z1370,(R u127 (R u119 Z2843 119) 127),Z3984⟩,⟨(R u12 Z522 12),(R (R Z1653 u80 80) u95 95),Z3086,(R Z4076 u32 32)⟩,⟨Z926,Z2076,Z3506,Z926⟩,⟨(R Z1154 u55 55),(R u34 (R u18 Z2557 18) 34),Z3830,(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1425,(R u104 Z2901 104),Z4012⟩,⟨(R (R Z639 u14 14) u15 15),Z1763,(R u63 Z3138 63),Z4109⟩,⟨Z970,Z2117,Z3591,Z970⟩,⟨Z1189,(R u119 Z2639 119),Z3875,Z1189⟩⟩,⟨⟨(R u8 Z306 8),Z1481,(R Z2962 u123 123),Z4033⟩,⟨Z665,Z1880,(R u63 Z3235 63),Z4130⟩,⟨Z1043,(R u112 (R u108 Z2250 108) 112),Z3704,Z1043⟩,⟨Z1259,Z2707,(R Z3945 u14 14),Z1259⟩⟩,⟨⟨(R u1 Z424 1),Z1535,(R Z3013 u114 114),Z4053⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1979 u40 40) u55 55),Z3325,Z4160⟩,⟨(R u82 Z1103 82),(R (R Z2328 u111 111) u125 125),Z3784,(R u82 Z1103 82)⟩,⟨(R u82 Z1319 82),Z2767,(R Z3965 u15 15),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2850 119) 127),(R Z3988 u32 32)⟩,⟨Z551,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3096 u44 44),Z4081⟩,⟨Z938,Z2088,Z3539,Z938⟩,⟨(R u119 Z1159 119),Z2596,Z3837,(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1438,Z2932,Z4018⟩,⟨Z648,Z1789,Z3196,Z4113⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3613,(R u82 Z998 82)⟩,⟨Z1210,Z2654,Z3880,Z1210⟩⟩,⟨⟨Z340,(R (R Z1496 u95 95) u125 125),Z2966,Z4038⟩,⟨(R (R Z720 u80 80) u110 110),Z1893,(R u63 Z3240 63),Z4143⟩,⟨Z1057,(R u108 (R (R Z2273 u76 76) u100 100) 108),Z3719,Z1057⟩,⟨Z1268,(R Z2724 u55 55),(R Z3951 u14 14),Z1268⟩⟩,⟨⟨(R u65 Z440 65),Z1540,(R u63 Z3019 63),Z4060⟩,⟨(R u82 (R u65 Z866 65) 82),(R u119 (R u104 Z1987 104) 119),Z3335,Z4164⟩,⟨(R u82 Z1114 82),(R u63 Z2396 63),Z3793,(R u82 Z1114 82)⟩,⟨(R u82 Z1329 82),Z2787,(R Z3970 u15 15),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1344,Z2799,(R Z3977 u15 15)⟩,⟨(R u65 Z450 65),Z1548,(R u63 Z3030 63),(R Z4065 u32 32)⟩,⟨(R u82 Z906 82),(R u119 Z2000 119),Z3488,(R u82 Z906 82)⟩,⟨Z1130,Z2512,Z3808,Z1130⟩⟩,⟨⟨(R u65 Z127 65),(R u12 Z1402 12),Z2872,Z3998⟩,⟨Z558,(R u34 Z1720 34),(R u63 Z3125 63),Z4097⟩,⟨Z960,Z2102,Z3572,Z960⟩,⟨(R u119 Z1168 119),(R Z2615 u55 55),Z3861,(R u119 Z1168 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1464,Z2946,Z4024⟩,⟨Z656,(R u34 Z1802 34),Z3221,Z4120⟩,⟨Z1021,(R Z2193 u44 44),Z3649,Z1021⟩,⟨(R Z1231 u72 72),Z2678,Z3885,(R Z1231 u72 72)⟩⟩,⟨⟨(R Z349 u72 72),Z1509,Z2992,Z4045⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 Z1911 34),(R u63 Z3265 63),Z4153⟩,⟨Z1070,Z2300,Z3735,Z1070⟩,⟨Z1282,(R u119 Z2738 119),(R Z3958 u14 14),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1366,(R u127 (R u119 Z2837 119) 127),Z3981⟩,⟨Z512,(R u63 Z1568 63),(R u63 Z3037 63),(R Z4073 u32 32)⟩,⟨Z917,(R u104 (R (R Z2060 u72 72) u100 100) 104),Z3498,Z917⟩,⟨Z1146,(R (R Z2538 u97 97) u114 114),Z3827,Z1146⟩⟩,⟨⟨Z194,(R u12 Z1414 12),(R (R Z2884 u40 40) u55 55),Z4008⟩,⟨Z618,Z1746,(R u63 Z3135 63),Z4104⟩,⟨Z966,(R Z2112 u97 97),Z3578,Z966⟩,⟨Z1182,(R u119 Z2621 119),Z3868,Z1182⟩⟩,⟨⟨Z300,Z1473,(R (R Z2959 u123 123) u125 125),Z4030⟩,⟨Z660,Z1867,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4127⟩,⟨Z1037,(R u108 Z2200 108),Z3684,Z1037⟩,⟨Z1247,(R (R Z2699 u100 100) u114 114),(R Z3942 u14 14),Z1247⟩⟩,⟨⟨(R u1 Z420 1),Z1530,Z2998,Z4049⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 (R u98 Z1943 98) 104),Z3318,Z4157⟩,⟨(R u18 Z1077 18),(R (R Z2324 u110 110) u111 111),Z3765,(R u18 Z1077 18)⟩,⟨Z1288,Z2755,(R Z3962 u15 15),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1375,(R u127 (R u119 Z2846 119) 127),Z3985⟩,⟨Z528,(R (R Z1654 u95 95) u128 128),(R Z3092 u44 44),(R Z4077 u32 32)⟩,⟨Z934,Z2077,Z3521,Z934⟩,⟨(R Z1155 u55 55),(R u34 (R u18 Z2560 18) 34),Z3832,(R Z1155 u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1427,Z2912,Z4014⟩,⟨Z645,Z1764,(R u63 Z3139 63),Z4110⟩,⟨(R u18 Z974 18),(R u34 Z2122 34),Z3593,(R u18 Z974 18)⟩,⟨(R u8 Z1192 8),(R Z2644 u123 123),Z3876,(R u8 Z1192 8)⟩⟩,⟨⟨(R u8 Z310 8),Z1490,(R Z2963 u125 125),Z4034⟩,⟨Z669,Z1886,(R u63 Z3236 63),Z4131⟩,⟨Z1046,(R u108 Z2252 108),Z3706,Z1046⟩,⟨Z1262,Z2710,(R (R Z3946 u14 14) u32 32),Z1262⟩⟩,⟨⟨(R u1 Z426 1),Z1536,(R Z3015 u114 114),Z4054⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1982 u40 40) u55 55),Z3327,Z4161⟩,⟨(R u82 Z1107 82),Z2335,Z3787,(R u82 Z1107 82)⟩,⟨(R u82 Z1323 82),Z2768,(R (R Z3966 u15 15) u32 32),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2852 119) 127),Z3994⟩,⟨Z554,(R u34 (R u1 Z1663 1) 34),(R Z3097 u44 44),Z4083⟩,⟨Z941,Z2089,Z3540,Z941⟩,⟨Z1161,Z2597,Z3840,Z1161⟩⟩,⟨⟨(R u65 Z231 65),(R Z1444 u76 76),Z2933,(R Z4019 u32 32)⟩,⟨Z650,Z1790,Z3198,Z4114⟩,⟨(R u82 Z1000 82),(R u108 (R u98 Z2157 98) 108),Z3620,(R u82 Z1000 82)⟩,⟨Z1213,Z2656,Z3881,Z1213⟩⟩,⟨⟨Z341,(R (R Z1497 u95 95) u125 125),Z2969,Z4039⟩,⟨(R (R Z721 u80 80) u110 110),Z1898,(R u63 Z3242 63),Z4145⟩,⟨Z1058,Z2276,Z3721,Z1058⟩,⟨Z1273,(R Z2726 u55 55),(R Z3953 u14 14),Z1273⟩⟩,⟨⟨(R u65 Z443 65),Z1541,(R u63 Z3023 63),Z4061⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 Z1988 104),Z3337,Z4165⟩,⟨(R u82 Z1115 82),(R u63 Z2399 63),Z3799,(R u82 Z1115 82)⟩,⟨(R u82 Z1331 82),Z2788,(R Z3971 u15 15),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1356,(R Z2802 u114 114),(R Z3978 u15 15)⟩,⟨(R u65 Z452 65),Z1551,(R u63 Z3031 63),(R Z4067 u32 32)⟩,⟨(R u82 Z907 82),(R u112 (R u104 Z2039 104) 112),Z3491,(R u82 Z907 82)⟩,⟨Z1134,Z2513,Z3809,Z1134⟩⟩,⟨⟨(R u65 Z128 65),Z1403,(R (R Z2880 u40 40) u55 55),Z4005⟩,⟨(R Z560 u76 76),(R u34 (R Z1729 u2 2) 34),(R u63 Z3126 63),Z4099⟩,⟨Z961,Z2103,Z3574,Z961⟩,⟨(R u119 Z1171 119),(R Z2616 u55 55),Z3862,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1469,Z2947,Z4026⟩,⟨Z657,Z1852,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4121⟩,⟨Z1023,(R Z2195 u44 44),Z3680,Z1023⟩,⟨Z1235,Z2682,Z3886,Z1235⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z1527,Z2994,Z4046⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1922 34),(R u63 Z3266 63),Z4154⟩,⟨Z1072,Z2302,Z3739,Z1072⟩,⟨Z1283,(R u119 Z2739 119),(R Z3959 u14 14),Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1367,(R u127 (R u119 Z2840 119) 127),Z3982⟩,⟨(R u12 Z516 12),(R u63 Z1571 63),Z3071,(R Z4074 u32 32)⟩,⟨Z922,Z2064,Z3500,Z922⟩,⟨(R Z1151 u55 55),(R (R Z2539 u97 97) u114 114),Z3828,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1421,(R u119 (R u104 Z2888 104) 119),Z4009⟩,⟨Z637,Z1751,(R u63 Z3136 63),Z4106⟩,⟨Z967,(R Z2114 u97 97),Z3579,Z967⟩,⟨(R u8 Z1185 8),(R u119 Z2633 119),Z3873,(R u8 Z1185 8)⟩⟩,⟨⟨(R u8 Z303 8),Z1478,(R (R Z2960 u123 123) u125 125),Z4031⟩,⟨Z663,Z1868,(R u63 Z3232 63),Z4128⟩,⟨Z1038,(R u108 Z2205 108),Z3686,Z1038⟩,⟨Z1248,Z2700,(R Z3943 u14 14),Z1248⟩⟩,⟨⟨(R u1 Z421 1),Z1533,Z3003,(R Z4050 u32 32)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 (R u98 Z1944 98) 104),Z3319,Z4158⟩,⟨(R u18 Z1087 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3773,(R u18 Z1087 18)⟩,⟨(R u18 Z1290 18),Z2757,(R Z3963 u15 15),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1381,(R u127 (R u119 Z2847 119) 127),Z3986⟩,⟨Z532,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3093,(R Z4078 u32 32)⟩,⟨Z935,Z2080,Z3536,Z935⟩,⟨Z1156,(R u34 (R u18 Z2561 18) 34),Z3833,Z1156⟩⟩,⟨⟨(R u1 Z212 1),Z1429,Z2922,Z4016⟩,⟨Z646,Z1765,(R u63 Z3140 63),Z4111⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3594,(R u18 Z983 18)⟩,⟨(R u8 Z1198 8),Z2647,Z3877,(R u8 Z1198 8)⟩⟩,⟨⟨Z316,(R Z1494 u95 95),(R (R Z2964 u123 123) u125 125),(R Z4035 u32 32)⟩,⟨Z670,Z1887,(R u63 Z3237 63),Z4132⟩,⟨Z1051,(R u112 (R u108 Z2255 108) 112),Z3716,Z1051⟩,⟨Z1264,(R Z2721 u55 55),(R Z3949 u14 14),Z1264⟩⟩,⟨⟨(R u65 Z434 65),Z1538,(R Z3016 u114 114),Z4055⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1983 u40 40) u55 55),Z3328,Z4162⟩,⟨(R u82 Z1109 82),Z2337,Z3789,(R u82 Z1109 82)⟩,⟨(R u82 Z1325 82),Z2779,(R Z3967 u15 15),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1393 u95 95) u123 123),(R u119 Z2855 119),Z3995⟩,⟨Z555,(R u34 (R u1 Z1666 1) 34),(R u108 Z3113 108),Z4091⟩,⟨Z948,Z2091,Z3542,Z948⟩,⟨(R u119 Z1162 119),Z2598,Z3854,(R u119 Z1162 119)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1446 u76 76),Z2934,Z4020⟩,⟨Z651,Z1792,Z3199,Z4116⟩,⟨(R u82 Z1007 82),(R u108 (R u98 Z2158 98) 108),Z3632,(R u82 Z1007 82)⟩,⟨Z1217,Z2664,Z3882,Z1217⟩⟩,⟨⟨Z343,(R (R Z1499 u95 95) u125 125),Z2972,Z4040⟩,⟨(R (R Z723 u80 80) u110 110),(R Z1900 u97 97),(R u63 Z3243 63),Z4147⟩,⟨Z1063,Z2285,Z3722,Z1063⟩,⟨Z1274,(R u119 Z2727 119),(R Z3955 u14 14),Z1274⟩⟩,⟨⟨(R u65 Z446 65),Z1542,(R u63 Z3024 63),Z4062⟩,⟨(R u82 Z901 82),(R u104 Z1991 104),Z3339,Z4166⟩,⟨(R u82 Z1119 82),Z2488,Z3801,(R u82 Z1119 82)⟩,⟨(R u82 Z1332 82),Z2789,(R Z3973 u15 15),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1363,(R Z2805 u114 114),(R Z3979 u15 15)⟩,⟨Z491,Z1552,(R u63 Z3035 63),(R Z4068 u32 32)⟩,⟨(R u82 Z910 82),(R u112 (R u104 Z2045 104) 112),Z3495,(R u82 Z910 82)⟩,⟨Z1140,Z2525,Z3817,Z1140⟩⟩,⟨⟨(R u65 Z129 65),(R u12 Z1404 12),(R Z2881 u55 55),Z4006⟩,⟨(R Z562 u76 76),(R u98 Z1739 98),(R u63 Z3127 63),Z4101⟩,⟨Z963,Z2106,Z3575,Z963⟩,⟨(R u119 Z1174 119),(R Z2619 u55 55),Z3864,(R u119 Z1174 119)⟩⟩,⟨⟨Z281,Z1470,Z2948,Z4028⟩,⟨Z658,Z1854,(R (R Z3225 u125 125) u128 128),Z4122⟩,⟨Z1025,Z2196,Z3682,Z1025⟩,⟨Z1236,Z2691,(R (R Z3940 u14 14) u15 15),Z1236⟩⟩,⟨⟨Z406,Z1528,Z2995,Z4047⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u104 (R u98 Z1932 98) 104),(R u63 Z3269 63),Z4155⟩,⟨Z1074,Z2320,Z3756,Z1074⟩,⟨Z1285,(R Z2751 u125 125),(R Z3960 u14 14),Z1285⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1369,(R u127 (R u119 Z2841 119) 127),Z3983⟩,⟨(R u12 Z521 12),Z1643,Z3073,(R Z4075 u32 32)⟩,⟨Z924,Z2065,Z3505,Z924⟩,⟨(R Z1153 u55 55),(R u34 (R u18 Z2551 18) 34),Z3829,(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1424,(R u119 Z2889 119),Z4010⟩,⟨Z638,Z1752,(R u63 Z3137 63),Z4108⟩,⟨Z969,(R Z2115 u97 97),Z3589,Z969⟩,⟨Z1186,Z2636,Z3874,Z1186⟩⟩,⟨⟨(R u8 Z304 8),Z1479,(R (R Z2961 u123 123) u125 125),Z4032⟩,⟨Z664,Z1872,(R u63 Z3233 63),Z4129⟩,⟨Z1039,(R (R Z2222 u111 111) u123 123),Z3688,Z1039⟩,⟨Z1254,Z2706,(R Z3944 u14 14),Z1254⟩⟩,⟨⟨(R u1 Z423 1),Z1534,Z3004,Z4051⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z3321,Z4159⟩,⟨(R u18 Z1094 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3774,(R u18 Z1094 18)⟩,⟨(R u82 Z1316 82),Z2762,(R Z3964 u15 15),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2849 119) 127),(R Z3987 u32 32)⟩,⟨Z550,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3094 u44 44),Z4079⟩,⟨Z937,Z2086,Z3538,Z937⟩,⟨Z1158,Z2594,Z3835,Z1158⟩⟩,⟨⟨(R u65 Z221 65),Z1433,Z2929,Z4017⟩,⟨Z647,Z1769,Z3177,Z4112⟩,⟨(R u82 Z997 82),(R u108 (R u98 Z2145 98) 108),Z3596,(R u82 Z997 82)⟩,⟨(R u8 Z1201 8),Z2652,Z3879,(R u8 Z1201 8)⟩⟩,⟨⟨Z319,(R (R Z1495 u95 95) u125 125),Z2965,Z4036⟩,⟨(R (R Z719 u80 80) u110 110),Z1892,(R u63 Z3239 63),Z4141⟩,⟨Z1052,(R u112 (R u108 Z2261 108) 112),Z3718,Z1052⟩,⟨Z1265,(R Z2722 u55 55),(R Z3950 u14 14),Z1265⟩⟩,⟨⟨(R u65 Z437 65),Z1539,(R Z3017 u114 114),Z4059⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u55 55),Z3333,Z4163⟩,⟨(R u82 Z1113 82),(R u63 Z2394 63),Z3791,(R u82 Z1113 82)⟩,⟨(R u82 Z1328 82),Z2781,(R Z3969 u15 15),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1394,Z2859,Z3996⟩,⟨Z556,(R u34 (R u1 Z1668 1) 34),(R u108 Z3117 108),Z4093⟩,⟨Z951,Z2093,Z3543,Z951⟩,⟨(R u119 Z1165 119),Z2604,Z3858,(R u119 Z1165 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1447,Z2935,Z4022⟩,⟨Z652,(R (R Z1794 u97 97) u100 100),Z3200,Z4118⟩,⟨(R u82 Z1009 82),Z2170,Z3639,(R u82 Z1009 82)⟩,⟨Z1223,Z2665,Z3883,Z1223⟩⟩,⟨⟨Z344,Z1500,Z2977,Z4042⟩,⟨(R (R Z771 u80 80) u95 95),(R Z1901 u97 97),(R u63 Z3246 63),Z4149⟩,⟨Z1064,Z2289,Z3724,Z1064⟩,⟨Z1277,(R u119 Z2729 119),(R Z3956 u14 14),Z1277⟩⟩,⟨⟨(R u65 Z447 65),Z1545,(R u63 Z3025 63),Z4063⟩,⟨(R u82 Z902 82),(R u119 (R u104 Z1994 104) 119),Z3341,Z4167⟩,⟨(R u82 Z1120 82),Z2499,Z3803,(R u82 Z1120 82)⟩,⟨Z1341,Z2793,(R Z3975 u15 15),Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
